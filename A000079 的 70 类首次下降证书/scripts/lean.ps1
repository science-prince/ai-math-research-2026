param(
    [Parameter(Mandatory=$true)][string]$Source,
    [string]$Output = '',
    [int]$TimeoutSeconds = 900,
    [switch]$Library
)
$ErrorActionPreference = 'Stop'
$taskRoot = Split-Path -Parent $PSScriptRoot
$leanRoot = 'D:\elan\toolchains\leanprover--lean4---v4.33.1'
$packages = 'D:\LeanShared\lefttosolve-v4.33.1\packages'
$mathlibPin = '0df444a360eaa60ab8c11dca51a86af692955474'
if ((& git --no-optional-locks -C (Join-Path $packages 'mathlib') rev-parse HEAD) -ne $mathlibPin) {
    throw 'Unexpected shared Mathlib revision'
}
$build = Join-Path $taskRoot 'build'
$paths = @($build)
$native = @((Join-Path $leanRoot 'bin'), (Join-Path $leanRoot 'lib\lean'))
foreach ($package in Get-ChildItem -LiteralPath $packages -Directory) {
    $paths += Join-Path $package.FullName '.lake\build\lib\lean'
    $native += Join-Path $package.FullName '.lake\build\lib'
    $native += Join-Path $package.FullName '.lake\build\bin'
}
$env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
$env:LEAN_SYSROOT = $leanRoot
$env:LEAN_NUM_THREADS = '1'
$env:PATH = ($native -join [IO.Path]::PathSeparator) + [IO.Path]::PathSeparator + $env:PATH
$src = [IO.Path]::GetFullPath((Join-Path $taskRoot $Source))
if (-not $src.StartsWith($taskRoot + '\', [StringComparison]::OrdinalIgnoreCase)) { throw 'Source outside topic15' }
$name = [IO.Path]::GetFileNameWithoutExtension($src)
$log = Join-Path $taskRoot ('verification\' + $name + '.log')
$metadata = Join-Path $taskRoot ('verification\' + $name + '.json')
$digest = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant()
$mutex = [Threading.Mutex]::new($false, 'Local\AI4MATHSmallProblemsLeanCompiler')
$held = $false
$process = $null
$watch = [Diagnostics.Stopwatch]::new()
try {
    while (-not $held) {
        try { $held = $mutex.WaitOne([TimeSpan]::FromSeconds(45)) }
        catch [Threading.AbandonedMutexException] { $held = $true }
        if (-not $held) { Write-Host 'Waiting for the shared Lean compiler slot' }
    }
    $digest = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant()
    $process = [Diagnostics.Process]::new()
    $process.StartInfo.FileName = Join-Path $leanRoot 'bin\lean.exe'
    $process.StartInfo.WorkingDirectory = $taskRoot
    $process.StartInfo.UseShellExecute = $false
    $process.StartInfo.CreateNoWindow = $true
    $process.StartInfo.RedirectStandardOutput = $true
    $process.StartInfo.RedirectStandardError = $true
    foreach ($arg in @('-j', '1', '-M', '7000')) { $process.StartInfo.ArgumentList.Add($arg) }
    if ($Library) {
        $process.StartInfo.ArgumentList.Add('--root=' + (Join-Path $taskRoot 'libsrc'))
        $process.StartInfo.ArgumentList.Add('-Dwarn.sorry=false')
    } else {
        $process.StartInfo.ArgumentList.Add('--root=' + $taskRoot)
        $process.StartInfo.ArgumentList.Add('-DautoImplicit=false')
        $process.StartInfo.ArgumentList.Add('-DrelaxedAutoImplicit=false')
    }
    if ($Output) {
        $out = [IO.Path]::GetFullPath((Join-Path $taskRoot $Output))
        if (-not $out.StartsWith($taskRoot + '\', [StringComparison]::OrdinalIgnoreCase)) { throw 'Output outside topic15' }
        New-Item -ItemType Directory -Path (Split-Path -Parent $out) -Force | Out-Null
        $process.StartInfo.ArgumentList.Add('-o')
        $process.StartInfo.ArgumentList.Add($out)
    }
    $process.StartInfo.ArgumentList.Add($src)
    Write-Host "Compiling $Source"
    $watch.Start()
    [void]$process.Start()
    $stdout = $process.StandardOutput.ReadToEndAsync()
    $stderr = $process.StandardError.ReadToEndAsync()
    while (-not $process.WaitForExit(3000)) {
        if ($watch.Elapsed.TotalSeconds -gt $TimeoutSeconds) {
            $process.Kill($true)
            $process.WaitForExit()
            throw 'Lean timeout'
        }
    }
    $text = $stdout.GetAwaiter().GetResult() + $stderr.GetAwaiter().GetResult()
    [IO.File]::WriteAllText($log, $text, [Text.UTF8Encoding]::new($false))
    Write-Host $text
    $rc = $process.ExitCode
    $report = [ordered]@{source=$Source;sha256=$digest;exit_code=$rc;seconds=$watch.Elapsed.TotalSeconds;lean='4.33.1';mathlib=$mathlibPin;checked_at=[DateTimeOffset]::Now.ToString('o')}
    $report | ConvertTo-Json | Set-Content -LiteralPath $metadata -Encoding utf8
    if ((Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant() -ne $digest) { throw 'Source changed during compilation' }
    Write-Host "Lean exit=$rc; elapsed=$([math]::Round($watch.Elapsed.TotalSeconds,2))s"
    if ($rc -ne 0) { exit $rc }
} finally {
    if ($process) {
        if ($process.Id -and -not $process.HasExited) { $process.Kill($true); $process.WaitForExit() }
        $process.Dispose()
    }
    if ($held) { $mutex.ReleaseMutex() }
    $mutex.Dispose()
}
