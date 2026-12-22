param(
    [string]$Version = '',
    [switch]$NoModifyPath,
    [switch]$Uninstall,
    [switch]$Help
)

$ErrorActionPreference = 'Stop'
$Repo = 'DovahkiinYuzuko/probatio-ire'
$MarkerFile = '.probatio-ire-installed'
$IsFileInvocation = [bool]$MyInvocation.MyCommand.Path

function Write-Info {
    param([string]$Message)
    Write-Host "[probatio-ire] $Message"
}

function Fail-Install {
    param([string]$Message)
    Write-Host "[probatio-ire] FAILURE: $Message" -ForegroundColor Red
    if ($IsFileInvocation) {
        exit 1
    }
    throw $Message
}

function Show-Usage {
    @"
Usage: install.ps1 [options]

Options:
  -Version <tag>   Install a specific release tag (e.g. v0.1.0).
  -NoModifyPath    Do not edit the user PATH environment variable.
  -Uninstall       Remove the installed directory and PATH entry.
  -Help            Show this help message.

Environment variables:
  PROBATIO_IRE_HOME            Install root (default: `$HOME\.probatio\probatio-ire)
  PROBATIO_IRE_VERSION         Default version tag when -Version is omitted
  PROBATIO_IRE_NO_MODIFY_PATH  Set to 1/true/yes to skip PATH modification
  PROBATIO_IRE_DOWNLOAD_BASE   Override release download base URL (for mirrors/tests)
"@ | Write-Host
}

function Test-Truthy {
    param([string]$Value)
    if ([string]::IsNullOrWhiteSpace($Value)) {
        return $false
    }
    return @('1', 'true', 'yes') -contains $Value.Trim().ToLowerInvariant()
}

function Enable-Tls12 {
    if ($PSVersionTable.PSVersion.Major -lt 6) {
        [System.Net.ServicePointManager]::SecurityProtocol = `
            [System.Net.ServicePointManager]::SecurityProtocol -bor `
            [System.Net.SecurityProtocolType]::Tls12
    }
}

function Get-HomeDir {
    if (-not [string]::IsNullOrWhiteSpace($env:HOME)) {
        return $env:HOME
    }
    if (-not [string]::IsNullOrWhiteSpace($env:USERPROFILE)) {
        return $env:USERPROFILE
    }
    $profileDir = [System.Environment]::GetFolderPath('UserProfile')
    if (-not [string]::IsNullOrWhiteSpace($profileDir)) {
        return $profileDir
    }
    Fail-Install 'Could not determine user home directory (HOME / USERPROFILE not set).'
}

function Normalize-PathString {
    param([string]$PathValue)
    $full = [System.IO.Path]::GetFullPath($PathValue)
    $root = [System.IO.Path]::GetPathRoot($full)
    if ($full -eq $root) {
        return $full
    }
    return $full.TrimEnd('\', '/')
}

function Validate-Tag {
    param([string]$Tag)
    if ([string]::IsNullOrWhiteSpace($Tag)) {
        Fail-Install 'Release tag is empty.'
    }
    if ($Tag -eq '.' -or $Tag -eq '..' -or $Tag -notmatch '^[A-Za-z0-9._+-]+$') {
        Fail-Install "Invalid release tag: $Tag"
    }
}

function Get-TargetArch {
    try {
        $osArch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString()
    } catch {
        $osArch = ''
    }
    if ([string]::IsNullOrWhiteSpace($osArch)) {
        $osArch = if (-not [string]::IsNullOrWhiteSpace($env:PROCESSOR_ARCHITEW6432)) {
            $env:PROCESSOR_ARCHITEW6432
        } else {
            $env:PROCESSOR_ARCHITECTURE
        }
    }
    switch ($osArch.ToUpperInvariant()) {
        'X64'   { return 'amd64' }
        'AMD64' { return 'amd64' }
        'ARM64' { return 'arm64' }
        default { Fail-Install "Unsupported CPU architecture: $osArch" }
    }
}

function Resolve-LatestTag {
    $latestUrl = "https://github.com/$Repo/releases/latest"
    Write-Info "Resolving latest release from $latestUrl"
    $request = [System.Net.HttpWebRequest]::Create($latestUrl)
    $request.Method = 'HEAD'
    $request.AllowAutoRedirect = $false
    $request.UserAgent = 'probatio-ire-installer'

    $response = $null
    try {
        $response = $request.GetResponse()
    } catch [System.Net.WebException] {
        if ($_.Exception.Response) {
            $response = $_.Exception.Response
        } else {
            Fail-Install "Failed to resolve latest release: $($_.Exception.Message)"
        }
    }

    try {
        $statusCode = [int]$response.StatusCode
        $location = $response.Headers['Location']
    } finally {
        if ($response) {
            $response.Close()
        }
    }

    if ($statusCode -lt 300 -or $statusCode -ge 400 -or [string]::IsNullOrWhiteSpace($location)) {
        Fail-Install "Unexpected response from releases/latest (HTTP $statusCode)."
    }

    if ($location -notmatch '^https?://') {
        $baseUri = [System.Uri]$latestUrl
        $location = ([System.Uri]::new($baseUri, $location)).AbsoluteUri
    }

    if ($location -notmatch '/releases/tag/([^/?#]+)$') {
        Fail-Install "Unexpected latest release redirect URL: $location"
    }

    $tag = [System.Uri]::UnescapeDataString($Matches[1])
    Validate-Tag $tag
    return $tag
}

function Invoke-Download {
    param(
        [string]$Url,
        [string]$OutFile
    )
    Write-Info "Downloading $Url"
    try {
        Invoke-WebRequest -Uri $Url -OutFile $OutFile -UseBasicParsing -ErrorAction Stop
    } catch {
        Fail-Install "Failed to download ${Url}: $($_.Exception.Message)"
    }
}

function Verify-Checksum {
    param(
        [string]$ArchivePath,
        [string]$ArchiveName,
        [string]$ChecksumsPath
    )
    Write-Info "Verifying SHA-256 checksum for $ArchiveName"
    $lines = [System.IO.File]::ReadAllLines($ChecksumsPath)
    $matched = @()
    foreach ($line in $lines) {
        $trimmed = $line.Trim()
        if ([string]::IsNullOrWhiteSpace($trimmed)) {
            continue
        }
        if ($trimmed -match '^([0-9a-fA-F]{64})\s+\*?(.+)$') {
            $digest = $Matches[1].ToLowerInvariant()
            $fileName = $Matches[2].Trim()
            if ($fileName -ceq $ArchiveName) {
                $matched += $digest
            }
        }
    }
    if ($matched.Count -ne 1) {
        Fail-Install "Checksum entry missing or duplicated for $ArchiveName in checksums.txt (matches: $($matched.Count))."
    }

    $expected = $matched[0]
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    $stream = [System.IO.File]::OpenRead($ArchivePath)
    try {
        $hashBytes = $sha256.ComputeHash($stream)
    } finally {
        $stream.Dispose()
        $sha256.Dispose()
    }
    $actual = ([System.BitConverter]::ToString($hashBytes)).Replace('-', '').ToLowerInvariant()
    if ($actual -ne $expected) {
        Fail-Install "SHA-256 mismatch for ${ArchiveName}: expected $expected, got $actual."
    }
    Write-Info "SUCCESS: SHA-256 verified ($actual)."
}

function Assert-SafeZipAndExtract {
    param(
        [string]$ArchivePath,
        [string]$DestDir
    )
    Add-Type -AssemblyName System.IO.Compression.FileSystem
    $fullDest = [System.IO.Path]::GetFullPath($DestDir)
    $destPrefix = if ($fullDest.EndsWith([System.IO.Path]::DirectorySeparatorChar)) {
        $fullDest
    } else {
        $fullDest + [System.IO.Path]::DirectorySeparatorChar
    }

    $zip = [System.IO.Compression.ZipFile]::OpenRead($ArchivePath)
    try {
        foreach ($entry in $zip.Entries) {
            $name = $entry.FullName
            if ($name.StartsWith('/') -or $name.StartsWith('\') -or $name -match '^[A-Za-z]:') {
                Fail-Install "Archive contains absolute path entry: $name"
            }
            $segments = $name -split '[\\/]'
            if ($segments -contains '..') {
                Fail-Install "Archive contains parent traversal entry: $name"
            }
            $resolved = [System.IO.Path]::GetFullPath((Join-Path $fullDest $name))
            if (-not $resolved.StartsWith($destPrefix, [System.StringComparison]::OrdinalIgnoreCase) -and $resolved -ne $fullDest) {
                Fail-Install "Archive entry escapes destination directory: $name"
            }
        }
        [System.IO.Compression.ZipFileExtensions]::ExtractToDirectory($zip, $fullDest)
    } finally {
        $zip.Dispose()
    }
}

function Test-ReparsePoint {
    param([string]$PathValue)
    if (-not (Test-Path -LiteralPath $PathValue)) {
        return $false
    }
    $item = Get-Item -LiteralPath $PathValue -Force
    return [bool]($item.Attributes -band [System.IO.FileAttributes]::ReparsePoint)
}

function Normalize-StageLayout {
    param([string]$StageDir)
    $stageBin = Join-Path $StageDir 'bin'
    $legacyExe = Join-Path $StageDir 'probatio-ire.exe'
    $layout = ''

    if (Test-Path -LiteralPath $stageBin -PathType Container) {
        $layout = 'bin-dir'
    } elseif (Test-Path -LiteralPath $legacyExe -PathType Leaf) {
        $layout = 'legacy-flat'
        Write-Info 'Detected legacy flat archive layout; placing binaries into bin\'
        New-Item -ItemType Directory -Path $stageBin -Force | Out-Null
        foreach ($tool in @('probatio-ire.exe', 'probatio-apply.exe', 'probatio-verify.exe')) {
            $src = Join-Path $StageDir $tool
            if (Test-Path -LiteralPath $src -PathType Leaf) {
                Move-Item -LiteralPath $src -Destination (Join-Path $stageBin $tool) -Force
            }
        }
    } else {
        Fail-Install 'Archive layout is unrecognized: neither bin\ nor probatio-ire.exe found.'
    }

    $mainBin = Join-Path $stageBin 'probatio-ire.exe'
    if (-not (Test-Path -LiteralPath $mainBin -PathType Leaf)) {
        Fail-Install 'Expected binary not found after extraction: bin\probatio-ire.exe'
    }
    return $layout
}

function Update-UserPath {
    param(
        [string]$BinDir,
        [switch]$Remove
    )
    $targetNorm = Normalize-PathString $BinDir
    $currentUserPath = [System.Environment]::GetEnvironmentVariable('Path', 'User')
    $entries = @()
    if (-not [string]::IsNullOrEmpty($currentUserPath)) {
        $entries = @($currentUserPath -split ';' | Where-Object { -not [string]::IsNullOrWhiteSpace($_) })
    }

    $kept = @()
    $found = $false
    foreach ($entry in $entries) {
        $matchesTarget = $false
        try {
            $matchesTarget = ((Normalize-PathString $entry).Equals($targetNorm, [System.StringComparison]::OrdinalIgnoreCase))
        } catch {
            $matchesTarget = $false
        }
        if ($matchesTarget) {
            $found = $true
            if (-not $Remove) {
                $kept += $entry
            }
        } else {
            $kept += $entry
        }
    }

    if ($Remove) {
        if ($found) {
            [System.Environment]::SetEnvironmentVariable('Path', ($kept -join ';'), 'User')
            Write-Info "Removed $targetNorm from user PATH."
        }
        if (-not [string]::IsNullOrEmpty($env:Path)) {
            $sessionKept = @()
            foreach ($entry in ($env:Path -split ';')) {
                if ([string]::IsNullOrWhiteSpace($entry)) {
                    continue
                }
                $matchesSession = $false
                try {
                    $matchesSession = ((Normalize-PathString $entry).Equals($targetNorm, [System.StringComparison]::OrdinalIgnoreCase))
                } catch {
                    $matchesSession = $false
                }
                if (-not $matchesSession) {
                    $sessionKept += $entry
                }
            }
            $env:Path = $sessionKept -join ';'
        }
        return
    }

    if (-not $found) {
        $kept += $targetNorm
        [System.Environment]::SetEnvironmentVariable('Path', ($kept -join ';'), 'User')
        Write-Info "SUCCESS: Added $targetNorm to user PATH."
    } else {
        Write-Info "User PATH already contains $targetNorm."
    }

    $inSession = $false
    if (-not [string]::IsNullOrEmpty($env:Path)) {
        foreach ($entry in ($env:Path -split ';')) {
            if ([string]::IsNullOrWhiteSpace($entry)) {
                continue
            }
            try {
                if ((Normalize-PathString $entry).Equals($targetNorm, [System.StringComparison]::OrdinalIgnoreCase)) {
                    $inSession = $true
                    break
                }
            } catch {
            }
        }
    }
    if (-not $inSession) {
        $env:Path = if ([string]::IsNullOrEmpty($env:Path)) { $targetNorm } else { "$targetNorm;$env:Path" }
    }
}

function Assert-SafeUninstallTarget {
    param([string]$InstallDir)
    if ([string]::IsNullOrWhiteSpace($InstallDir)) {
        Fail-Install 'Install directory is empty.'
    }
    $norm = Normalize-PathString $InstallDir
    $root = [System.IO.Path]::GetPathRoot($norm)
    if ($norm.Equals($root, [System.StringComparison]::OrdinalIgnoreCase)) {
        Fail-Install "Refusing to uninstall root directory: $norm"
    }

    $homeNorm = Normalize-PathString (Get-HomeDir)
    if ($norm.Equals($homeNorm, [System.StringComparison]::OrdinalIgnoreCase)) {
        Fail-Install "Refusing to uninstall user home directory: $norm"
    }
    $homeParent = [System.IO.Path]::GetDirectoryName($homeNorm)
    if (-not [string]::IsNullOrWhiteSpace($homeParent) -and $norm.Equals((Normalize-PathString $homeParent), [System.StringComparison]::OrdinalIgnoreCase)) {
        Fail-Install "Refusing to uninstall parent of user home directory: $norm"
    }

    $protected = @($env:SystemRoot, $env:ProgramFiles, ${env:ProgramFiles(x86)}, $env:ProgramData) |
        Where-Object { -not [string]::IsNullOrWhiteSpace($_) } |
        ForEach-Object { Normalize-PathString $_ }
    foreach ($p in $protected) {
        if ($norm.Equals($p, [System.StringComparison]::OrdinalIgnoreCase)) {
            Fail-Install "Refusing to uninstall protected system directory: $norm"
        }
    }

    if (Test-ReparsePoint $norm) {
        Fail-Install "Refusing to uninstall reparse point / symlink path: $norm"
    }

    if (Test-Path -LiteralPath $norm) {
        if (-not (Test-Path -LiteralPath $norm -PathType Container)) {
            Fail-Install "Install path exists and is not a directory: $norm"
        }
        $mainBin = Join-Path (Join-Path $norm 'bin') 'probatio-ire.exe'
        $marker = Join-Path $norm $MarkerFile
        if (-not (Test-Path -LiteralPath $mainBin -PathType Leaf) -and -not (Test-Path -LiteralPath $marker -PathType Leaf)) {
            Fail-Install "Refusing to remove directory without probatio-ire installation marker: $norm"
        }
    }
}

function Invoke-Main {
    if ($Help) {
        Show-Usage
        return
    }

    Enable-Tls12

    $effectiveVersion = if (-not [string]::IsNullOrWhiteSpace($Version)) {
        $Version
    } else {
        $env:PROBATIO_IRE_VERSION
    }
    $skipPath = $NoModifyPath.IsPresent -or (Test-Truthy $env:PROBATIO_IRE_NO_MODIFY_PATH)

    $homeDir = Get-HomeDir
    $installDirRaw = if (-not [string]::IsNullOrWhiteSpace($env:PROBATIO_IRE_HOME)) {
        $env:PROBATIO_IRE_HOME
    } else {
        Join-Path (Join-Path $homeDir '.probatio') 'probatio-ire'
    }
    $installDir = Normalize-PathString $installDirRaw
    $binDir = Join-Path $installDir 'bin'

    if ($Uninstall) {
        Write-Info "Starting uninstall for $installDir"
        Assert-SafeUninstallTarget $installDir

        if (-not $skipPath) {
            Update-UserPath -BinDir $binDir -Remove
        } else {
            Write-Info 'Skipping PATH removal (-NoModifyPath).'
        }

        if (Test-Path -LiteralPath $installDir -PathType Container) {
            Remove-Item -LiteralPath $installDir -Recurse -Force
            Write-Info "SUCCESS: Removed $installDir"
        } else {
            Write-Info "Install directory does not exist (nothing to remove): $installDir"
        }
        return
    }

    $arch = Get-TargetArch
    if (-not [string]::IsNullOrWhiteSpace($env:PROBATIO_IRE_DOWNLOAD_BASE)) {
        if ([string]::IsNullOrWhiteSpace($effectiveVersion)) {
            Fail-Install '-Version (or PROBATIO_IRE_VERSION) is required when PROBATIO_IRE_DOWNLOAD_BASE is set.'
        }
        $downloadBase = $env:PROBATIO_IRE_DOWNLOAD_BASE.TrimEnd('/')
        Validate-Tag $effectiveVersion
        $tag = $effectiveVersion
    } else {
        $downloadBase = "https://github.com/$Repo/releases/download"
        if (-not [string]::IsNullOrWhiteSpace($effectiveVersion)) {
            Validate-Tag $effectiveVersion
            $tag = $effectiveVersion
        } else {
            $tag = Resolve-LatestTag
        }
    }

    $archiveName = "probatio-ire-$tag-windows-$arch.zip"
    $archiveUrl = "$downloadBase/$tag/$archiveName"
    $checksumsUrl = "$downloadBase/$tag/checksums.txt"

    $parentDir = [System.IO.Path]::GetDirectoryName($installDir)
    if ([string]::IsNullOrWhiteSpace($parentDir)) {
        Fail-Install "Cannot determine parent directory for: $installDir"
    }
    New-Item -ItemType Directory -Path $parentDir -Force | Out-Null

    $tmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("probatio-ire-dl-" + [System.Guid]::NewGuid().ToString('N'))
    $stageDir = Join-Path $parentDir (".probatio-ire-stage-" + [System.Guid]::NewGuid().ToString('N'))
    $backupDir = Join-Path $parentDir (".probatio-ire-backup-" + [System.Guid]::NewGuid().ToString('N'))

    New-Item -ItemType Directory -Path $tmpDir -Force | Out-Null
    try {
        $archivePath = Join-Path $tmpDir $archiveName
        $checksumsPath = Join-Path $tmpDir 'checksums.txt'

        Write-Info "Starting install: tag=$tag, target=windows/$arch, dest=$installDir"
        Invoke-Download -Url $archiveUrl -OutFile $archivePath
        Invoke-Download -Url $checksumsUrl -OutFile $checksumsPath
        Verify-Checksum -ArchivePath $archivePath -ArchiveName $archiveName -ChecksumsPath $checksumsPath

        New-Item -ItemType Directory -Path $stageDir -Force | Out-Null
        Assert-SafeZipAndExtract -ArchivePath $archivePath -DestDir $stageDir
        $layout = Normalize-StageLayout -StageDir $stageDir

        $markerContent = "version=$tag`nlayout=$layout`ntarget=windows/$arch`n"
        [System.IO.File]::WriteAllText((Join-Path $stageDir $MarkerFile), $markerContent, [System.Text.UTF8Encoding]::new($false))

        if (Test-Path -LiteralPath $installDir) {
            if (Test-ReparsePoint $installDir) {
                Fail-Install "Install path is a reparse point / symlink; refusing to replace: $installDir"
            }
            Move-Item -LiteralPath $installDir -Destination $backupDir -Force
        }

        try {
            Move-Item -LiteralPath $stageDir -Destination $installDir -Force
        } catch {
            if (Test-Path -LiteralPath $backupDir) {
                try {
                    Move-Item -LiteralPath $backupDir -Destination $installDir -Force
                } catch {
                    Write-Host "[probatio-ire] FAILURE: Rollback failed; backup remains at $backupDir" -ForegroundColor Red
                }
            }
            Fail-Install "Failed to commit installation to ${installDir}: $($_.Exception.Message)"
        }

        if (Test-Path -LiteralPath $backupDir) {
            Remove-Item -LiteralPath $backupDir -Recurse -Force
        }

        Write-Info "SUCCESS: Installed probatio-ire $tag to $installDir (binaries in $binDir)"

        if ($skipPath) {
            Write-Info 'Skipped PATH modification (-NoModifyPath).'
            Write-Info "Add this directory to your PATH to run probatio-ire directly:"
            Write-Host "  $binDir"
        } else {
            Update-UserPath -BinDir $binDir
            Write-Info 'Open a new terminal if existing windows do not yet see the updated PATH.'
        }
    } finally {
        if (Test-Path -LiteralPath $tmpDir) {
            Remove-Item -LiteralPath $tmpDir -Recurse -Force -ErrorAction SilentlyContinue
        }
        if (Test-Path -LiteralPath $stageDir) {
            Remove-Item -LiteralPath $stageDir -Recurse -Force -ErrorAction SilentlyContinue
        }
    }
}

Invoke-Main
