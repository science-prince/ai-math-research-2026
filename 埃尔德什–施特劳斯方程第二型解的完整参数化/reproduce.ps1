param(
  [string]$FormalConjectures = 'E:\我的文件（Vibe Coding）\AI4MATH\小题狂练\_manager\fc',
  [string]$Packages = 'D:\LeanShared\lefttosolve-v4.33.1\packages',
  [string]$UtilOverlay = 'E:\我的文件（Vibe Coding）\AI4MATH\小题狂练\_manager2\util-overlay',
  [string]$Runner = 'E:\我的文件（Vibe Coding）\AI4MATH\小题狂练\_manager\lean_runner.py'
)
$ErrorActionPreference = 'Stop'
$taskCase = $PSScriptRoot
$pythonExe = 'D:\Anaconda3\envs\selfcontrol\python.exe'
$taskOut = Join-Path $taskCase 'verification'
$taskOleans = Join-Path $taskOut 'oleans'
$targetObject = Join-Path $taskOleans 'FormalConjectures\ErdosProblems\242.olean'
if ((git -C $FormalConjectures rev-parse HEAD).Trim() -ne '9097e2f90e66d2f6244209cb1c07f7120d17ec53') { throw 'Wrong Formal Conjectures pin' }
if ((git -C (Join-Path $Packages 'mathlib') rev-parse HEAD).Trim() -ne '0df444a360eaa60ab8c11dca51a86af692955474') { throw 'Wrong Mathlib pin' }
$paths = @($taskOleans, $UtilOverlay, (Join-Path $FormalConjectures '.lake\build\lib\lean'))
$paths += Get-ChildItem -LiteralPath $Packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
$env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
$env:LEAN_NUM_THREADS = '1'
New-Item -ItemType Directory -Force -Path (Split-Path -Parent $targetObject) | Out-Null
if (-not (Test-Path -LiteralPath $targetObject)) {
  & $pythonExe -X utf8 -B $Runner --cwd $taskCase --log (Join-Path $taskOut 'reproduce-module.log') --timeout 300 --wait-timeout 5400 --dedupe-key "$taskCase-original-242" --lean -- -j1 "--root=$FormalConjectures" -Dwarn.sorry=false -o $targetObject (Join-Path $FormalConjectures 'FormalConjectures\ErdosProblems\242.lean')
  if ($LASTEXITCODE -ne 0) { throw 'Original module did not compile' }
}
$proofText = [IO.File]::ReadAllText((Join-Path $taskCase 'Proof.lean'))
$auditText = [IO.File]::ReadAllText((Join-Path $taskCase 'ExactAudit.lean')).Replace("import Proof`n", '').Replace('/-!', '/-')
$combined = Join-Path $taskCase 'ExactCombined.lean'
[IO.File]::WriteAllText($combined, $proofText + "`n" + $auditText, [Text.UTF8Encoding]::new($false))
$digest = (Get-FileHash -LiteralPath $combined -Algorithm SHA256).Hash.ToLowerInvariant()
$log = Join-Path $taskOut "reproduce-$digest.log"
& $pythonExe -X utf8 -B $Runner --cwd $taskCase --log $log --timeout 300 --wait-timeout 5400 --dedupe-key "$taskCase-$digest" --lean -- -j1 $combined
if ($LASTEXITCODE -ne 0) { throw 'Exact proof did not compile' }
Push-Location -LiteralPath $taskCase
try {
  node scripts/check-evidence.mjs --axioms $log
  if ($LASTEXITCODE -ne 0) { throw 'Source or axiom audit failed' }
} finally { Pop-Location }
