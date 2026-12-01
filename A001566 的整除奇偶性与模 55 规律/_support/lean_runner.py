"""Serialize local Lean/Lake checks and supervise the processes they start."""
import argparse
from contextlib import contextmanager, nullcontext
import ctypes
from ctypes import wintypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
from windows_job import check, kernel, run_job

MUTEX_NAME = r'Local\AI4MATHSmallProblemsLeanCompiler'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LAKE = 'D:/elan/bin/lake.exe'
LEAN_ROOT = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')

ACQUIRED = (0, 0x80)
TEMPORARY_FAILURE = 75

kernel.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
kernel.CreateMutexW.restype = wintypes.HANDLE
kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
kernel.WaitForSingleObject.restype = wintypes.DWORD
kernel.ReleaseMutex.argtypes = [wintypes.HANDLE]
kernel.CloseHandle.argtypes = [wintypes.HANDLE]


@contextmanager
def mutex(name, wait_seconds):
    handle = kernel.CreateMutexW(None, False, name)
    check(handle)
    state = None
    try:
        state = kernel.WaitForSingleObject(handle, wait_seconds * 1000)
        check(state != 0xffffffff)
        yield state
    finally:
        try:
            if state in ACQUIRED:
                check(kernel.ReleaseMutex(handle))
        finally:
            kernel.CloseHandle(handle)


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def write_status(path, record):
    temp = path.with_name(f'{path.name}.{os.getpid()}.tmp')
    try:
        temp.write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8', newline='\n')
        os.replace(temp, path)
    except OSError as error:
        # Timeline output is diagnostic. It must not invalidate a Lean result.
        print(f'Could not write compilation timeline: {error}', file=sys.stderr, flush=True)
    finally:
        try:
            temp.unlink(missing_ok=True)
        except OSError:
            pass


def compile_task(command, cwd, log, env, timeout, wait_timeout, dedupe_key=None, *, lock_name=MUTEX_NAME):
    key_mutex = nullcontext(0)
    if dedupe_key:
        digest = hashlib.sha256(dedupe_key.encode('utf-8')).hexdigest()
        key_mutex = mutex(f'{lock_name}.request.{digest}', 0)

    with key_mutex as key_state:
        if key_state not in ACQUIRED:
            print('Identical check already queued or running (exit 75).', flush=True)
            return TEMPORARY_FAILURE

        submitted_at = utc_now()
        submitted = time.monotonic()
        print(f'Waiting for the shared Lean compilation slot (up to {wait_timeout} seconds).', flush=True)
        with mutex(lock_name, wait_timeout) as state:
            waited = round(time.monotonic() - submitted, 3)
            if state not in ACQUIRED:
                print(f'Compilation slot unavailable: {state} after {waited:.3f}s; Lean was not started.',
                      file=sys.stderr, flush=True)
                return 1

            if state == 0x80:
                print('Acquired a slot abandoned by a previous runner.', flush=True)

            started = time.monotonic()
            log.parent.mkdir(parents=True, exist_ok=True)
            status_path = log.with_name(log.name + '.run.json')
            record = {
                'runner_pid': os.getpid(), 'submitted_at': submitted_at, 'acquired_at': utc_now(),
                'wait_seconds': waited, 'state': 'running',
            }
            write_status(status_path, record)
            print(f'Acquired Lean slot after {waited:.3f}s; running {Path(command[0]).name} in {cwd}.', flush=True)
            try:
                with log.open('wb') as output:
                    result = run_job(command, cwd, env, output, timeout)
                record.update(state='finished', exit_code=result)
            except TimeoutError as error:
                print(f'{error}; compilation process tree stopped.', file=sys.stderr, flush=True)
                result = 124
                record.update(state='timeout', exit_code=result)
            except KeyboardInterrupt:
                result = 130
                record.update(state='cancelled', exit_code=result)
            except OSError as error:
                print(f'Could not run compilation: {error}', file=sys.stderr, flush=True)
                result = 1
                record.update(state='runner_error', exit_code=result)
            except Exception:
                record.update(state='runner_error')
                raise
            finally:
                record.update(finished_at=utc_now(), hold_seconds=round(time.monotonic() - started, 3))
                write_status(status_path, record)
            print(f'Lean exit code: {result}; held for {record["hold_seconds"]:.3f}s; log: {log}', flush=True)
            return result


def main(default_wait=1800):
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError(f'Run with {PYTHON.as_posix()}')
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    sys.stderr.reconfigure(encoding='utf-8', errors='replace')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cwd', required=True, type=Path)
    parser.add_argument('--log', required=True, type=Path)
    parser.add_argument('--timeout', type=int, default=1200, help='execution limit in seconds')
    parser.add_argument('--wait-timeout', type=int, default=default_wait, help='lock wait limit in seconds')
    parser.add_argument('--dedupe-key', help='skip an identical outstanding request with exit code 75')
    parser.add_argument('--lean', action='store_true', help='run pinned Lean directly; use the caller’s LEAN_PATH')
    parser.add_argument('args', nargs=argparse.REMAINDER)
    options = parser.parse_args()
    args = options.args[1:] if options.args[:1] == ['--'] else options.args
    if not args:
        parser.error('Supply Lean or Lake arguments after --')
    if options.timeout <= 0 or not 0 <= options.wait_timeout * 1000 < 0xffffffff:
        parser.error('Execution time must be positive and lock wait must fit a Windows timeout')

    env = os.environ | {'ELAN_HOME': 'D:/elan', 'LEAN_NUM_THREADS': '1', 'PYTHONUTF8': '1'}
    bins = ['D:/elan/bin']
    executable = LAKE
    if options.lean:
        executable = str(LEAN_ROOT / 'bin/lean.exe')
        env['LEAN_SYSROOT'] = str(LEAN_ROOT)
        bins = [str(LEAN_ROOT / 'bin'), str(LEAN_ROOT / 'lib/lean'), *bins]
    env['PATH'] = os.pathsep.join([*bins, env.get('PATH', '')])
    return compile_task(
        [executable, *args], options.cwd.resolve(strict=True), options.log.resolve(), env,
        options.timeout, options.wait_timeout, options.dedupe_key,
    )


if __name__ == '__main__':
    sys.exit(main())
