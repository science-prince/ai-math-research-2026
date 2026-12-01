param([switch]$UseOriginalWorkspaceCache)
$ErrorActionPreference = 'Stop'
Set-Location -LiteralPath $PSScriptRoot
$managerRunner = Join-Path (Split-Path (Split-Path $PSScriptRoot -Parent) -Parent) '_manager/lean_runner.py'
if ($UseOriginalWorkspaceCache -or (Test-Path -LiteralPath $managerRunner)) {
    & 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B ./verify_local.py
    exit $LASTEXITCODE
}
$env:LEAN_NUM_THREADS = '1'
& lake exe cache get
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& node scripts/check-evidence.mjs --pins
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& lake env lean -j1 -DmaxHeartbeats=1000000 ExactAudit.lean | Tee-Object verification/axioms.log
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& node scripts/check-evidence.mjs --axioms verification/axioms.log
exit $LASTEXITCODE
