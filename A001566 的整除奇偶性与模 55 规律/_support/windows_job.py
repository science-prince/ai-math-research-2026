"""Run a Windows subprocess tree with an execution deadline and crash cleanup."""
import _winapi
import ctypes
from ctypes import wintypes
import msvcrt
import os
import subprocess
import time


class BasicLimits(ctypes.Structure):
    _fields_ = [
        ('PerProcessUserTimeLimit', ctypes.c_longlong),
        ('PerJobUserTimeLimit', ctypes.c_longlong),
        ('LimitFlags', wintypes.DWORD),
        ('MinimumWorkingSetSize', ctypes.c_size_t),
        ('MaximumWorkingSetSize', ctypes.c_size_t),
        ('ActiveProcessLimit', wintypes.DWORD),
        ('Affinity', ctypes.c_size_t),
        ('PriorityClass', wintypes.DWORD),
        ('SchedulingClass', wintypes.DWORD),
    ]


class ExtendedLimits(ctypes.Structure):
    _fields_ = [
        ('BasicLimitInformation', BasicLimits),
        ('IoInfo', ctypes.c_ulonglong * 6),
        ('ProcessMemoryLimit', ctypes.c_size_t),
        ('JobMemoryLimit', ctypes.c_size_t),
        ('PeakProcessMemoryUsed', ctypes.c_size_t),
        ('PeakJobMemoryUsed', ctypes.c_size_t),
    ]


class Accounting(ctypes.Structure):
    _fields_ = [
        ('Times', ctypes.c_longlong * 4),
        ('TotalPageFaultCount', wintypes.DWORD),
        ('TotalProcesses', wintypes.DWORD),
        ('ActiveProcesses', wintypes.DWORD),
        ('TotalTerminatedProcesses', wintypes.DWORD),
    ]


kernel = ctypes.WinDLL('kernel32', use_last_error=True)
kernel.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
kernel.CreateJobObjectW.restype = wintypes.HANDLE
kernel.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
kernel.QueryInformationJobObject.argtypes = [
    wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD, ctypes.c_void_p,
]
kernel.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
kernel.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
kernel.ResumeThread.argtypes = [wintypes.HANDLE]
kernel.ResumeThread.restype = wintypes.DWORD

CREATE_SUSPENDED = 0x00000004
KILL_ON_JOB_CLOSE = 0x00002000
JOB_BASIC_ACCOUNTING = 1
JOB_EXTENDED_LIMITS = 9


def check(success):
    if not success:
        raise ctypes.WinError(ctypes.get_last_error())


def active_processes(job):
    info = Accounting()
    check(kernel.QueryInformationJobObject(
        job, JOB_BASIC_ACCOUNTING, ctypes.byref(info), ctypes.sizeof(info), None,
    ))
    return info.ActiveProcesses


def start_suspended(command, cwd, env, output):
    """Allow only the log and null input handles into the subprocess."""
    current = _winapi.GetCurrentProcess()
    inherited = []
    with open(os.devnull, 'rb') as null_input:
        try:
            for stream in (null_input, output):
                handle = _winapi.DuplicateHandle(
                    current, msvcrt.get_osfhandle(stream.fileno()), current,
                    0, True, _winapi.DUPLICATE_SAME_ACCESS,
                )
                inherited.append(handle)
            startup = subprocess.STARTUPINFO(
                dwFlags=subprocess.STARTF_USESTDHANDLES,
                hStdInput=inherited[0], hStdOutput=inherited[1], hStdError=inherited[1],
                lpAttributeList={'handle_list': inherited},
            )
            return _winapi.CreateProcess(
                command[0], subprocess.list2cmdline(command), None, None,
                True, CREATE_SUSPENDED | subprocess.CREATE_NO_WINDOW, env, str(cwd), startup,
            )[:2]
        finally:
            for handle in inherited:
                _winapi.CloseHandle(handle)


def run_job(command, cwd, env, output, timeout):
    """Wait for the whole tree, including children left alive by the root."""
    job = kernel.CreateJobObjectW(None, None)
    check(job)
    process = thread = None
    assigned = False
    try:
        limits = ExtendedLimits()
        limits.BasicLimitInformation.LimitFlags = KILL_ON_JOB_CLOSE
        check(kernel.SetInformationJobObject(
            job, JOB_EXTENDED_LIMITS, ctypes.byref(limits), ctypes.sizeof(limits),
        ))
        process, thread = start_suspended(command, cwd, env, output)
        check(kernel.AssignProcessToJobObject(job, process))
        assigned = True
        check(kernel.ResumeThread(thread) != 0xffffffff)

        deadline = time.monotonic() + timeout
        while active_processes(job):
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError(f'Compilation exceeded {timeout} seconds')
            time.sleep(min(0.1, remaining))
        return _winapi.GetExitCodeProcess(process)
    finally:
        try:
            if assigned and active_processes(job):
                check(kernel.TerminateJobObject(job, 124))
                deadline = time.monotonic() + 15
                while active_processes(job):
                    if time.monotonic() >= deadline:
                        raise RuntimeError('Timed out confirming that the compilation process tree exited')
                    time.sleep(0.05)
            elif process is not None and not assigned:
                # Assignment failed, so the primary thread is still suspended.
                _winapi.TerminateProcess(process, 1)
                _winapi.WaitForSingleObject(process, 15000)
        finally:
            for handle in (thread, process, job):
                if handle is not None:
                    _winapi.CloseHandle(handle)
