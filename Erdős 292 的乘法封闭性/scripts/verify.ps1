$ErrorActionPreference = 'Stop'
$previousThreads = $env:LEAN_NUM_THREADS
try {
    $env:LEAN_NUM_THREADS = '1'
    Push-Location -LiteralPath (Split-Path $PSScriptRoot -Parent)
    try {
        & lake build
        if ($LASTEXITCODE -ne 0) { throw 'Lean package build failed.' }
        & lake env lean -j 1 scripts/Audit.lean 2>&1 | Tee-Object -FilePath verification/axioms.log
        if ($LASTEXITCODE -ne 0) { throw 'Axiom audit failed.' }
        $log = Get-Content -LiteralPath verification/axioms.log -Raw
        if (!$log.Contains("'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]")) {
            throw 'The axiom report differs from the verified result.'
        }
    } finally { Pop-Location }
} finally { $env:LEAN_NUM_THREADS = $previousThreads }
