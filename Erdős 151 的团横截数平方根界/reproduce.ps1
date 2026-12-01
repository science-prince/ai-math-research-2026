param(
  [string]$SmallProblemsRoot = 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练',
  [string]$PackageRoot = 'D:/LeanShared/lefttosolve-v4.33.1/packages',
  [int]$TimeoutSeconds = 300,
  [int]$WaitSeconds = 5400
)
$ErrorActionPreference = 'Stop'
$python = 'D:/Anaconda3/envs/selfcontrol/python.exe'
$fc = Join-Path $SmallProblemsRoot '_manager/fc'
$runner = Join-Path $SmallProblemsRoot '_manager/lean_runner.py'
$util = Join-Path $SmallProblemsRoot '_manager2/util-overlay'
$pin = (& git -C $fc rev-parse HEAD).Trim()
if ($pin -ne '9097e2f90e66d2f6244209cb1c07f7120d17ec53') { throw 'Wrong Formal Conjectures pin' }
& git -C $fc diff --exit-code HEAD -- FormalConjectures FormalConjecturesForMathlib FormalConjecturesUtil lean-toolchain lake-manifest.json
if ($LASTEXITCODE -ne 0) { throw 'Pinned shared sources have changed' }
$out = Join-Path $PSScriptRoot 'recheck-output'
New-Item -ItemType Directory -Force -Path $out | Out-Null
$overlay = Join-Path $out 'lean'
$obj = Join-Path $overlay 'FormalConjectures/ErdosProblems/151.olean'
New-Item -ItemType Directory -Force -Path (Split-Path $obj) | Out-Null
$paths = @($overlay,$util,(Join-Path $fc '.lake/build/lib/lean'))
Get-ChildItem -LiteralPath $PackageRoot -Directory | ForEach-Object { $paths += Join-Path $_.FullName '.lake/build/lib/lean' }
$oldLeanPath = $env:LEAN_PATH
try {
  $env:LEAN_PATH = $paths -join ';'
  $src = Join-Path $fc 'FormalConjectures/ErdosProblems/151.lean'
  & $python -B -X utf8 $runner --lean --cwd $out --log (Join-Path $out 'import.log') --timeout $TimeoutSeconds --wait-timeout $WaitSeconds -- -j 1 "--root=$fc" -DautoImplicit=false -DrelaxedAutoImplicit=false -Dwarn.sorry=false -o $obj $src
  if ($LASTEXITCODE -ne 0) { throw 'Original import compilation failed' }
  $proof = Join-Path $PSScriptRoot 'proofs/Erdos151.erdos_151.variants.sqrt_bound.lean'
  $payload = [IO.File]::ReadAllText($proof)
  $guard = "`nexample : type_of% @_root_.Erdos151.erdos_151.variants.sqrt_bound := _root_.OMA.solution`n#print axioms OMA.solution`n"
  $audit = Join-Path $out 'Audit.lean'
  [IO.File]::WriteAllText($audit,$payload+$guard,[Text.UTF8Encoding]::new($false))
  & $python -B -X utf8 $runner --lean --cwd $out --log (Join-Path $out 'audit.log') --timeout $TimeoutSeconds --wait-timeout $WaitSeconds -- -j 1 $audit
  if ($LASTEXITCODE -ne 0) { throw 'Exact target compilation failed' }
  $log = [IO.File]::ReadAllText((Join-Path $out 'audit.log'))
  $match = [regex]::Match($log,"'OMA.solution' depends on axioms: \[(.*?)\]",[Text.RegularExpressions.RegexOptions]::Singleline)
  if (-not $match.Success) { throw 'Axiom report missing' }
  $axioms = @($match.Groups[1].Value -split ',' | ForEach-Object {$_.Trim()})
  $bad = @($axioms | Where-Object {$_ -notin @('propext','Classical.choice','Quot.sound')})
  if ($bad.Count -ne 0) { throw "Forbidden axioms: $bad" }
  [ordered]@{problem='Erdos151.erdos_151.variants.sqrt_bound';verdict='accepted';proof_sha256=(Get-FileHash -Algorithm SHA256 -LiteralPath $proof).Hash.ToLower();axioms=$axioms;checked_at=(Get-Date -Format o)} | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $out 'verdict.json') -Encoding utf8
  Write-Output 'Exact original-import target and standard axiom audit passed.'
} finally { $env:LEAN_PATH=$oldLeanPath }
