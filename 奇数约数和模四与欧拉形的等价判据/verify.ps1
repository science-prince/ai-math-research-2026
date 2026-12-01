param(
  [string]$SharedRoot = 'E:\我的文件（Vibe Coding）\AI4MATH\小题狂练'
)
$ErrorActionPreference = 'Stop'
$env:AI4MATH_SHARED_ROOT = $SharedRoot
$env:PYTHONUTF8 = '1'
$taskPython = 'D:\Anaconda3\envs\selfcontrol\python.exe'
& $taskPython -X utf8 "$PSScriptRoot\run_local.py" import
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& $taskPython -X utf8 "$PSScriptRoot\run_local.py" Proof.lean module-proof --emit
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& $taskPython -X utf8 "$PSScriptRoot\run_local.py" ExactAudit.lean module-exact
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
Write-Output 'Original import, proof module, expanded root guards and axiom prints passed.'
