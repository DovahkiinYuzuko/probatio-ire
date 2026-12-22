#!/bin/sh
set -eu

REPO="DovahkiinYuzuko/probatio-ire"
MARKER_FILE=".probatio-ire-installed"
PATH_BLOCK_START="# >>> probatio-ire >>>"
PATH_BLOCK_END="# <<< probatio-ire <<<"

log_info() {
  printf '%s\n' "[probatio-ire] $1"
}

log_err() {
  printf '%s\n' "[probatio-ire] FAILURE: $1" >&2
}

die() {
  log_err "$1"
  exit 1
}

usage() {
  cat <<'EOF'
Usage: install.sh [options]

Options:
  --version <tag>     Install a specific release tag (e.g. v0.1.0).
  --no-modify-path    Do not edit shell profile files to add bin/ to PATH.
  --uninstall         Remove the installed directory and PATH block.
  -h, --help          Show this help message.

Environment variables:
  PROBATIO_IRE_HOME            Install root (default: $HOME/.probatio/probatio-ire)
  PROBATIO_IRE_VERSION         Default version tag when --version is omitted
  PROBATIO_IRE_NO_MODIFY_PATH  Set to 1/true/yes to skip PATH modification
  PROBATIO_IRE_DOWNLOAD_BASE   Override release download base URL (for mirrors/tests)
EOF
}

is_truthy() {
  case "${1:-}" in
    1|true|TRUE|True|yes|YES|Yes) return 0 ;;
    *) return 1 ;;
  esac
}

trim_trailing_slashes() {
  p="$1"
  while [ "$p" != "/" ] && [ "${p%/}" != "$p" ]; do
    p="${p%/}"
  done
  printf '%s' "$p"
}

validate_tag() {
  tag="$1"
  [ -n "$tag" ] || die "Release tag is empty."
  case "$tag" in
    .|..) die "Invalid release tag: $tag" ;;
    *[!A-Za-z0-9._+-]*) die "Invalid characters in release tag: $tag" ;;
  esac
}

detect_os() {
  os_raw="$(uname -s)"
  case "$os_raw" in
    Linux) printf 'linux' ;;
    Darwin) printf 'darwin' ;;
    *) die "Unsupported operating system: $os_raw" ;;
  esac
}

detect_arch() {
  arch_raw="$(uname -m)"
  case "$arch_raw" in
    x86_64|amd64) printf 'amd64' ;;
    aarch64|arm64) printf 'arm64' ;;
    *) die "Unsupported CPU architecture: $arch_raw" ;;
  esac
}

require_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "Required command not found: $1"
}

resolve_latest_tag() {
  latest_url="https://github.com/${REPO}/releases/latest"
  log_info "Resolving latest release from ${latest_url}" >&2
  effective_url="$(curl -fsSLI -o /dev/null -w '%{url_effective}' "$latest_url")" \
    || die "Failed to resolve latest release URL."
  tag="${effective_url##*/}"
  case "$effective_url" in
    */releases/tag/*) ;;
    *) die "Unexpected latest release redirect URL: $effective_url" ;;
  esac
  validate_tag "$tag"
  RESOLVED_TAG="$tag"
}

compute_sha256() {
  file_path="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$file_path" | awk '{print tolower($1)}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$file_path" | awk '{print tolower($1)}'
  else
    die "Neither sha256sum nor shasum is available for checksum verification."
  fi
}

verify_checksum() {
  archive_path="$1"
  archive_name="$2"
  checksums_path="$3"

  log_info "Verifying SHA-256 checksum for ${archive_name}"
  expected="$(tr -d '\r' < "$checksums_path" | awk -v name="$archive_name" '
    NF >= 2 {
      f = $2
      sub(/^\*/, "", f)
      if (f == name) {
        val = tolower($1)
        count++
      }
    }
    END {
      if (count != 1) {
        exit 2
      }
      print val
    }
  ')" || die "Checksum entry missing or duplicated for ${archive_name} in checksums.txt."

  case "$expected" in
    *[!0-9a-f]*) die "Invalid SHA-256 digest format for ${archive_name}." ;;
  esac
  [ "${#expected}" -eq 64 ] || die "Invalid SHA-256 digest length for ${archive_name}."

  actual="$(compute_sha256 "$archive_path")"
  [ "$actual" = "$expected" ] || die "SHA-256 mismatch for ${archive_name}: expected ${expected}, got ${actual}."
  log_info "SUCCESS: SHA-256 verified (${actual})."
}

validate_tar_paths() {
  archive_path="$1"
  entries_file="$2"
  tar -tzf "$archive_path" > "$entries_file" || die "Failed to inspect archive contents: ${archive_path}"
  while IFS= read -r entry; do
    [ -n "$entry" ] || continue
    case "$entry" in
      /*) die "Archive contains absolute path entry: $entry" ;;
      ..|../*|*/../*|*/..) die "Archive contains parent traversal entry: $entry" ;;
    esac
  done < "$entries_file"
}

escape_single_quotes() {
  printf '%s' "$1" | sed "s/'/'\\\\''/g"
}

detect_rc_file() {
  shell_name="$(basename "${SHELL:-sh}")"
  case "$shell_name" in
    zsh)
      printf '%s/.zshrc' "${ZDOTDIR:-$HOME}"
      ;;
    bash)
      if [ "$(uname -s)" = "Darwin" ] && [ ! -f "$HOME/.bashrc" ] && [ -f "$HOME/.bash_profile" ]; then
        printf '%s/.bash_profile' "$HOME"
      else
        printf '%s/.bashrc' "$HOME"
      fi
      ;;
    fish)
      printf '%s/fish/config.fish' "${XDG_CONFIG_HOME:-$HOME/.config}"
      ;;
    *)
      printf '%s/.profile' "$HOME"
      ;;
  esac
}

remove_path_block_from_file() {
  target_file="$1"
  [ -f "$target_file" ] || return 0
  if ! grep -Fq "$PATH_BLOCK_START" "$target_file"; then
    return 0
  fi

  tmp_rc="$(mktemp "${target_file}.tmp.XXXXXX")" || die "Failed to create temporary file for ${target_file}."
  awk -v start="$PATH_BLOCK_START" -v end="$PATH_BLOCK_END" '
    $0 == start { skip = 1; next }
    $0 == end { skip = 0; next }
    !skip { print }
  ' "$target_file" > "$tmp_rc" || {
    rm -f "$tmp_rc"
    die "Failed to update ${target_file}."
  }
  mv "$tmp_rc" "$target_file"
  log_info "Removed PATH block from ${target_file}"
}

append_path_block() {
  bin_dir="$1"
  rc_file="$(detect_rc_file)"
  rc_dir="$(dirname "$rc_file")"
  mkdir -p "$rc_dir"

  remove_path_block_from_file "$rc_file"

  escaped_bin="$(escape_single_quotes "$bin_dir")"
  case "$rc_file" in
    */config.fish)
      {
        printf '\n%s\n' "$PATH_BLOCK_START"
        printf "fish_add_path -- '%s'\n" "$escaped_bin"
        printf '%s\n' "$PATH_BLOCK_END"
      } >> "$rc_file"
      ;;
    *)
      {
        printf '\n%s\n' "$PATH_BLOCK_START"
        printf "case \":\$PATH:\" in\n"
        printf "  *:'%s':*) ;;\n" "$escaped_bin"
        printf "  *) export PATH='%s':\"\$PATH\" ;;\n" "$escaped_bin"
        printf "esac\n"
        printf '%s\n' "$PATH_BLOCK_END"
      } >> "$rc_file"
      ;;
  esac
  log_info "SUCCESS: Updated PATH in ${rc_file}"
}

print_manual_path_hint() {
  bin_dir="$1"
  escaped_bin="$(escape_single_quotes "$bin_dir")"
  log_info "Add this directory to your PATH to run probatio-ire directly:"
  printf "  export PATH='%s':\"\$PATH\"\n" "$escaped_bin"
}

validate_uninstall_target() {
  target="$1"
  [ -n "$target" ] || die "Install directory is empty."
  case "$target" in
    /) die "Refusing to uninstall root directory." ;;
    /usr|/bin|/sbin|/etc|/var|/opt|/tmp|/home|/Users|/root|/lib|/lib64)
      die "Refusing to uninstall protected system directory: $target"
      ;;
  esac

  home_norm="$(trim_trailing_slashes "${HOME:-}")"
  if [ -n "$home_norm" ]; then
    [ "$target" != "$home_norm" ] || die "Refusing to uninstall HOME directory: $target"
    home_parent="$(dirname "$home_norm")"
    [ "$target" != "$home_parent" ] || die "Refusing to uninstall parent of HOME directory: $target"
  fi

  [ ! -L "$target" ] || die "Refusing to uninstall symlink path: $target"

  if [ -d "$target" ]; then
    if [ ! -f "$target/bin/probatio-ire" ] && [ ! -f "$target/$MARKER_FILE" ]; then
      die "Refusing to remove directory without probatio-ire installation marker: $target"
    fi
  elif [ -e "$target" ]; then
    die "Install path exists and is not a directory: $target"
  fi
}

do_uninstall() {
  install_dir="$1"
  no_modify_path="$2"

  log_info "Starting uninstall for ${install_dir}"
  validate_uninstall_target "$install_dir"

  if [ "$no_modify_path" -eq 0 ]; then
    for candidate in \
      "${ZDOTDIR:-$HOME}/.zshrc" \
      "$HOME/.bashrc" \
      "$HOME/.bash_profile" \
      "${XDG_CONFIG_HOME:-$HOME/.config}/fish/config.fish" \
      "$HOME/.profile"; do
      if [ -n "$candidate" ]; then
        remove_path_block_from_file "$candidate"
      fi
    done
  else
    log_info "Skipping PATH removal (--no-modify-path)."
  fi

  if [ -d "$install_dir" ]; then
    rm -rf "$install_dir"
    log_info "SUCCESS: Removed ${install_dir}"
  else
    log_info "Install directory does not exist (nothing to remove): ${install_dir}"
  fi
}

normalize_stage_layout() {
  stage_dir="$1"
  if [ -d "$stage_dir/bin" ]; then
    ARCHIVE_LAYOUT="bin-dir"
  elif [ -f "$stage_dir/probatio-ire" ]; then
    ARCHIVE_LAYOUT="legacy-flat"
    log_info "Detected legacy flat archive layout; placing binaries into bin/"
    mkdir -p "$stage_dir/bin"
    for tool in probatio-ire probatio-apply probatio-verify; do
      if [ -f "$stage_dir/$tool" ]; then
        mv "$stage_dir/$tool" "$stage_dir/bin/$tool"
      fi
    done
  else
    die "Archive layout is unrecognized: neither bin/ nor probatio-ire found."
  fi

  [ -f "$stage_dir/bin/probatio-ire" ] || die "Expected binary not found after extraction: bin/probatio-ire"
  for tool in probatio-ire probatio-apply probatio-verify; do
    if [ -f "$stage_dir/bin/$tool" ]; then
      chmod 0755 "$stage_dir/bin/$tool"
    fi
  done
}

main() {
  version="${PROBATIO_IRE_VERSION:-}"
  no_modify_path=0
  if is_truthy "${PROBATIO_IRE_NO_MODIFY_PATH:-}"; then
    no_modify_path=1
  fi
  uninstall=0

  while [ "$#" -gt 0 ]; do
    case "$1" in
      --version)
        [ "$#" -ge 2 ] || die "--version requires a value."
        version="$2"
        shift 2
        ;;
      --version=*)
        version="${1#--version=}"
        shift
        ;;
      --no-modify-path)
        no_modify_path=1
        shift
        ;;
      --uninstall)
        uninstall=1
        shift
        ;;
      -h|--help)
        usage
        exit 0
        ;;
      *)
        die "Unknown option: $1 (use --help for usage)"
        ;;
    esac
  done

  [ -n "${HOME:-}" ] || die "HOME environment variable is not set."
  install_dir_raw="${PROBATIO_IRE_HOME:-$HOME/.probatio/probatio-ire}"
  install_dir="$(trim_trailing_slashes "$install_dir_raw")"

  if [ "$uninstall" -eq 1 ]; then
    do_uninstall "$install_dir" "$no_modify_path"
    exit 0
  fi

  require_cmd curl
  require_cmd tar
  require_cmd awk

  os="$(detect_os)"
  arch="$(detect_arch)"

  if [ -n "${PROBATIO_IRE_DOWNLOAD_BASE:-}" ]; then
    [ -n "$version" ] || die "--version (or PROBATIO_IRE_VERSION) is required when PROBATIO_IRE_DOWNLOAD_BASE is set."
    download_base="$(trim_trailing_slashes "$PROBATIO_IRE_DOWNLOAD_BASE")"
    validate_tag "$version"
    tag="$version"
  else
    download_base="https://github.com/${REPO}/releases/download"
    if [ -n "$version" ]; then
      validate_tag "$version"
      tag="$version"
    else
      RESOLVED_TAG=""
      resolve_latest_tag
      tag="$RESOLVED_TAG"
    fi
  fi

  archive_name="probatio-ire-${tag}-${os}-${arch}.tar.gz"
  archive_url="${download_base}/${tag}/${archive_name}"
  checksums_url="${download_base}/${tag}/checksums.txt"

  parent_dir="$(dirname "$install_dir")"
  mkdir -p "$parent_dir"

  tmp_dir="$(mktemp -d)" || die "Failed to create temporary directory."
  stage_dir="${parent_dir}/.probatio-ire-stage.$$"
  backup_dir="${parent_dir}/.probatio-ire-backup.$$"

  cleanup() {
    rm -rf "$tmp_dir" "$stage_dir"
  }
  trap cleanup EXIT INT TERM

  archive_path="${tmp_dir}/${archive_name}"
  checksums_path="${tmp_dir}/checksums.txt"

  log_info "Starting install: tag=${tag}, target=${os}/${arch}, dest=${install_dir}"
  log_info "Downloading ${archive_url}"
  curl -fsSL -o "$archive_path" "$archive_url" || die "Failed to download ${archive_url}"

  log_info "Downloading ${checksums_url}"
  curl -fsSL -o "$checksums_path" "$checksums_url" || die "Failed to download ${checksums_url}"

  verify_checksum "$archive_path" "$archive_name" "$checksums_path"

  validate_tar_paths "$archive_path" "${tmp_dir}/tar-entries.txt"
  rm -rf "$stage_dir"
  mkdir -p "$stage_dir"
  tar -xzf "$archive_path" -C "$stage_dir" || die "Failed to extract ${archive_name}"

  ARCHIVE_LAYOUT=""
  normalize_stage_layout "$stage_dir"
  layout="$ARCHIVE_LAYOUT"
  printf 'version=%s\nlayout=%s\ntarget=%s/%s\n' "$tag" "$layout" "$os" "$arch" > "$stage_dir/$MARKER_FILE"

  rm -rf "$backup_dir"
  if [ -e "$install_dir" ]; then
    [ ! -L "$install_dir" ] || die "Install path is a symlink; refusing to replace: $install_dir"
    mv "$install_dir" "$backup_dir" || die "Failed to back up existing installation."
  fi

  if mv "$stage_dir" "$install_dir"; then
    rm -rf "$backup_dir"
  else
    if [ -e "$backup_dir" ]; then
      mv "$backup_dir" "$install_dir" || log_err "Rollback failed; backup remains at ${backup_dir}"
    fi
    die "Failed to commit installation to ${install_dir}"
  fi

  bin_dir="${install_dir}/bin"
  log_info "SUCCESS: Installed probatio-ire ${tag} to ${install_dir} (binaries in ${bin_dir})"

  if [ "$no_modify_path" -eq 1 ]; then
    log_info "Skipped PATH modification (--no-modify-path)."
    print_manual_path_hint "$bin_dir"
  else
    append_path_block "$bin_dir"
    log_info "Restart your shell or source your profile file to pick up the updated PATH."
  fi
}

main "$@"
