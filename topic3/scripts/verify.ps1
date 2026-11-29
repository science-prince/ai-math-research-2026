param(
    [switch] $AuditOnly,
    [string] $Lake = 'lake'
)

$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot
$previousThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $repoRoot
try {
    $env:LEAN_NUM_THREADS = '1'
    $proofPath = Join-Path $repoRoot 'Proofs/Erdos1171MonoK.lean'
    $provenancePath = Join-Path $repoRoot 'verification/provenance.json'
    $provenance = [IO.File]::ReadAllText($provenancePath) | ConvertFrom-Json
    $actualHash = (Get-FileHash -LiteralPath $proofPath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actualHash -ne $provenance.proofSha256) { throw 'Proof bytes do not match the recorded upstream submission.' }

    if ($AuditOnly) {
        & $Lake build --no-build Proofs
    } else {
        & $Lake build Proofs
    }
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed.' }

    $auditDirectory = Join-Path $repoRoot '.lake'
    [IO.Directory]::CreateDirectory($auditDirectory) | Out-Null
    $auditPath = Join-Path $auditDirectory 'ProofAudit.lean'
    $auditSource = @'
import Proofs.Erdos1171MonoK

/-! Audit the exact upstream target and the proof's transitive axioms. -/

example : type_of% @_root_.Erdos1171.erdos_1171.variants.mono_k := _root_.OMA.solution
#print axioms OMA.solution
'@
    [IO.File]::WriteAllText($auditPath, $auditSource, [Text.UTF8Encoding]::new($false))
    $auditOutput = & $Lake env lean -j 1 $auditPath 2>&1
    $auditExit = $LASTEXITCODE
    $auditLog = ($auditOutput | ForEach-Object { $_.ToString() }) -join "`n"
    [IO.File]::WriteAllText((Join-Path $repoRoot 'verification/axioms.log'), $auditLog, [Text.UTF8Encoding]::new($false))
    Write-Output $auditLog
    if ($auditExit -ne 0 -or $auditLog -match '(?:^|:)\d+:\d+: error') { throw 'Exact-target compilation failed.' }
    if ($auditLog -match "'OMA\.solution' does not depend on any axioms") {
        Write-Output 'PASS: exact upstream target; no axioms.'
    } else {
        $match = [regex]::Match($auditLog, "'OMA\.solution' depends on axioms: \[(.*?)\]", [Text.RegularExpressions.RegexOptions]::Singleline)
        if (!$match.Success) { throw 'No axiom report for OMA.solution.' }
        $allowed = @('propext', 'Classical.choice', 'Quot.sound')
        $bad = @($match.Groups[1].Value.Split(',') | ForEach-Object { $_.Trim() } | Where-Object { $_ -notin $allowed })
        if ($bad.Count -gt 0) { throw ('Unexpected axioms: ' + ($bad -join ', ')) }
        Write-Output 'PASS: exact upstream target; allowed axioms only.'
    }
} finally {
    $env:LEAN_NUM_THREADS = $previousThreads
    Pop-Location
}
