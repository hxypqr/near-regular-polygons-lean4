# Rebuild and check the entire formalization from a PowerShell session.
[CmdletBinding()]
param([int]$Jobs = 8, [switch]$FetchCache, [switch]$Replay, [string]$Packages = "")
$ErrorActionPreference = "Stop"
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($Jobs -lt 1) { throw "The number of threads must be positive." }
    $env:LEAN_NUM_THREADS = "$Jobs"
    $opts = @()
    if ($Packages) { $opts = @("--packages=$Packages") }
    if ($FetchCache) {
        & lake @opts exe cache get
        if ($LASTEXITCODE -ne 0) { throw "Cache retrieval failed." }
    }
    & lake @opts build
    if ($LASTEXITCODE -ne 0) { throw "Build failed." }
    & lake @opts env lean "-j$Jobs" CheckMain.lean
    if ($LASTEXITCODE -ne 0) { throw "Quantified conclusion checks failed." }
    & lake @opts env lean "-j$Jobs" Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Statement or axiom audit failed." }
    & lake @opts env lean "-j$Jobs" --run Dependencies.lean
    if ($LASTEXITCODE -ne 0) { throw "Dependency check failed." }
    if ($Replay) {
        & lake @opts env lean "-j$Jobs" --run Replay.lean
        if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed." }
    }
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $previous
}
