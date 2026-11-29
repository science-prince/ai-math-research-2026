$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath (Join-Path $PSScriptRoot '..')
try {
    & lake build NisanSensitivity
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }
    $report = & lake env lean verification/AxiomAudit.lean 2>&1
    if ($LASTEXITCODE -ne 0) { throw ($report -join [Environment]::NewLine) }
    $output = $report -join [Environment]::NewLine
    Write-Output $output
    $match = [regex]::Match($output, "'OMA.solution' depends on axioms: \[(.*?)\]")
    if (!$match.Success) { throw 'Missing axiom report for OMA.solution.' }
    $allowed = @('propext', 'Classical.choice', 'Quot.sound')
    $unexpected = @($match.Groups[1].Value.Split(',').Trim() | Where-Object { $_ -notin $allowed })
    if ($unexpected.Count -gt 0) { throw ('Forbidden axioms: ' + ($unexpected -join ', ')) }
    Write-Output 'PASS: standalone proof compiles and uses only the three permitted axioms.'
} finally {
    Pop-Location
}
