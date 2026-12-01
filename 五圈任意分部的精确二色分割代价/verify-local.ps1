param([string]$Stage = 'proof')
$ErrorActionPreference = 'Stop'
$caseRoot = $PSScriptRoot
$sharedRoot = 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager'
$runner = "$sharedRoot/lean_runner.py"
$paths = @("$caseRoot/verification/overlay", $caseRoot,
  'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager2/util-overlay',
  "$sharedRoot/fc/.lake/build/lib/lean")
$paths += Get-ChildItem -LiteralPath 'D:/LeanShared/lefttosolve-v4.33.1/packages' -Directory |
  ForEach-Object { $_.FullName + '/.lake/build/lib/lean' }
$env:LEAN_PATH = $paths -join ';'
$stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
if ($Stage -eq 'proof') {
  $inputFile = Join-Path $caseRoot 'Proof.lean'
  $hash = (Get-FileHash -LiteralPath $inputFile -Algorithm SHA256).Hash.ToLower()
  & 'D:/Anaconda3/envs/selfcontrol/python.exe' $runner --cwd $caseRoot --log "$caseRoot/verification/proof-$stamp.log" --timeout 400 --wait-timeout 5400 --dedupe-key "admin4-015-proof-$hash" --lean -- '-DmaxRecDepth=2048' -o "$caseRoot/Proof.olean" $inputFile
} elseif ($Stage -eq 'audit') {
  $inputFile = Join-Path $caseRoot 'ExactAudit.lean'
  $hash = (Get-FileHash -LiteralPath $inputFile -Algorithm SHA256).Hash.ToLower()
  $proofHash = (Get-FileHash -LiteralPath "$caseRoot/Proof.lean" -Algorithm SHA256).Hash.ToLower()
  & 'D:/Anaconda3/envs/selfcontrol/python.exe' $runner --cwd $caseRoot --log "$caseRoot/verification/audit-$stamp.log" --timeout 300 --wait-timeout 5400 --dedupe-key "admin4-015-audit-$hash-$proofHash" --lean -- $inputFile
} else {
  throw 'Stage must be proof or audit.'
}
exit $LASTEXITCODE
