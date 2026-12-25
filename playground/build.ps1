param(
  [string]$OutDir = "",
  [string]$ProbatioIreBin = ""
)

$ErrorActionPreference = "Stop"

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = (Resolve-Path (Join-Path $scriptDir "..")).Path
if ([string]::IsNullOrWhiteSpace($OutDir)) {
  $OutDir = Join-Path $scriptDir "wasm"
}

New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

$tmpBinDir = $null
try {
  if (-not [string]::IsNullOrWhiteSpace($ProbatioIreBin)) {
    $ireBin = $ProbatioIreBin
  } elseif (-not [string]::IsNullOrWhiteSpace($env:PROBATIO_IRE_BIN)) {
    $ireBin = $env:PROBATIO_IRE_BIN
  } else {
    $tmpBinDir = Join-Path ([System.IO.Path]::GetTempPath()) ("probatio-ire-pg-" + [System.Guid]::NewGuid().ToString("N"))
    New-Item -ItemType Directory -Force -Path $tmpBinDir | Out-Null
    $ireBin = Join-Path $tmpBinDir "probatio-ire.exe"
    Push-Location $repoRoot
    try {
      go build -o $ireBin ./cmd/probatio-ire
      if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    } finally {
      Pop-Location
    }
  }

  & $ireBin build --target wasm --js-namespace ProbatioLedger `
    -o (Join-Path $OutDir "pure_ledger.wasm") (Join-Path $repoRoot "examples/pure_ledger")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

  & $ireBin build --target wasm --js-namespace ProbatioDungeon --no-wasm-exec `
    -o (Join-Path $OutDir "dungeon_escape.wasm") (Join-Path $repoRoot "examples/dungeon_escape")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

  & $ireBin build --target wasm --js-namespace ProbatioAgentGate --no-wasm-exec `
    -o (Join-Path $OutDir "agent_gate.wasm") (Join-Path $repoRoot "examples/agent_gate")
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

  Write-Output "Built WASM assets into $OutDir"
} finally {
  if ($tmpBinDir -and (Test-Path $tmpBinDir)) {
    Remove-Item -Recurse -Force -Path $tmpBinDir -ErrorAction SilentlyContinue
  }
}
