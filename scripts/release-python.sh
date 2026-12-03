#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
PYTHON_DIR="$PROJECT_ROOT/python"
RUST_DIR="$PROJECT_ROOT/rust"

DRY_RUN=false
VERSION=""

usage() {
    cat <<EOF
Usage: $(basename "$0") [--dry-run] <version>

Release libpetri Python wheels to PyPI.

Commits the version, pushes it, waits for that commit's Wheels workflow
(.github/workflows/wheels.yml) and downloads its artifacts: one cp311-abi3 wheel
per platform plus the sdist. Checks the set is complete, smoke-tests this
machine's wheel, uploads the set to PyPI from here (no PyPI token in CI), tags
python/v<version>, creates the GitHub release. Resyncs Cargo.lock at the end
(mirrors release-rust.sh gotcha).

Prerequisites:
  - python3, maturin, twine
  - PyPI credentials via ~/.pypirc or TWINE_USERNAME/TWINE_PASSWORD
  - gh CLI authenticated, with an active account that can create releases
    here, and git able to push to origin (both checked before publishing)

Arguments:
  version       Release version (e.g. 2.6.0)

Options:
  --dry-run     Push nothing: build this machine's wheel and smoke-test it,
                then download and check the newest green Wheels run on main
  -h, --help    Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --dry-run) DRY_RUN=true; shift ;;
        -h|--help) usage; exit 0 ;;
        -*) echo "Unknown option: $1" >&2; usage >&2; exit 1 ;;
        *) VERSION="$1"; shift ;;
    esac
done

if [[ -z "$VERSION" ]]; then
    echo "Error: version argument required" >&2
    usage >&2
    exit 1
fi

info()  { echo "==> $*"; }
error() { echo "Error: $*" >&2; exit 1; }

WHEELS_WORKFLOW=wheels.yml
# One wheel per platform the Wheels workflow builds: a glob for each platform tag.
WHEEL_PLATFORMS=(
    "manylinux_*_x86_64"
    "manylinux_*_aarch64"
    "musllinux_*_x86_64"
    "macosx_*_x86_64"
    "macosx_*_arm64"
    "win_amd64"
)

# Download every artifact of Wheels run $1 into directory $2, flat. The staging
# directory sits under python/dist, which every run deletes first, so an
# interrupted download leaves nothing behind that a later run does not clear.
download_wheels_run() {
    local run_id="$1" dest="$2" tmp
    tmp="$PYTHON_DIR/dist/.download"
    rm -rf "$tmp"
    gh run download "$run_id" --repo "$GH_REPO" --dir "$tmp" --pattern 'wheels-*'
    gh run download "$run_id" --repo "$GH_REPO" --dir "$tmp" --name sdist
    mkdir -p "$dest"
    command find "$tmp" -type f \( -name '*.whl' -o -name '*.tar.gz' \) -exec mv {} "$dest/" \;
    rm -rf "$tmp"
}

# The release set in directory $1 for version $2: exactly one cp311-abi3 wheel
# per platform in WHEEL_PLATFORMS, and the sdist, nothing else.
check_release_set() {
    local dir="$1" version="$2" platform matches
    local -a all
    for platform in "${WHEEL_PLATFORMS[@]}"; do
        # shellcheck disable=SC2206
        matches=( $dir/libpetri-"$version"-cp311-abi3-$platform.whl )
        [[ ${#matches[@]} -eq 1 && -f "${matches[0]}" ]] \
            || error "expected one libpetri-$version-cp311-abi3-$platform.whl in $dir, found: ${matches[*]}"
    done
    [[ -f "$dir/libpetri-$version.tar.gz" ]] || error "sdist libpetri-$version.tar.gz missing from $dir"
    all=( "$dir"/* )
    [[ ${#all[@]} -eq $(( ${#WHEEL_PLATFORMS[@]} + 1 )) ]] \
        || error "unexpected files in $dir: $(ls "$dir")"
    python3 -m twine check --strict "$dir"/*
}

# Install the wheel of directory $1 that fits this machine into a fresh venv and
# run the full test suite against it.
smoke_test() {
    local dir="$1"
    python3 -m venv .release-venv
    # shellcheck disable=SC1091
    source .release-venv/bin/activate
    python -m pip install --upgrade pip
    python -m pip install --no-index --only-binary libpetri --find-links "$dir" libpetri
    python -m pip install pytest pytest-asyncio
    # `pytest`, not `python -m pytest`: the -m form prepends the cwd to sys.path,
    # and the cwd here is python/, which contains the libpetri source package. That
    # shadows the wheel we just installed, so the smoke test silently exercised the
    # source tree against whatever stale `python/libpetri/_libpetri*.so` a previous
    # `maturin develop` left behind — gitignored, so invisible in `git status`. It
    # failed 37 tests against a perfectly good 3.0.1 wheel before this was fixed.
    # The console script does not touch sys.path, so the import resolves to
    # site-packages and the test covers what actually ships.
    pytest tests
    deactivate
    rm -rf .release-venv
}

# Extract the CHANGELOG.md section for the given version. Matches a `## ` header
# that contains the version as a space-delimited token, so it works with the
# coordinated multi-language headers (e.g. `## Java 4.0.0 / Python 3.1.0 — …`)
# as well as a bare `## 3.1.0`. Prints empty string if no section matches.
changelog_section() {
    awk -v v="$1" '
        BEGIN { gsub(/\./, "\\.", v); re = " " v " " }
        # Any heading ends the section we are in — checked before the start rule,
        # because a version token can appear in more than one coordinated heading
        # (Rust 4.1.0 and a later Java 4.1.0, say) and matching the second one
        # would otherwise restart the capture instead of ending it.
        /^## / { if (p) exit; if ($0 ~ re) { p = 1 } ; next }
        p
    ' "$PROJECT_ROOT/CHANGELOG.md"
}

have_pypi_auth() {
    if [[ -n "${TWINE_USERNAME:-}" && -n "${TWINE_PASSWORD:-}" ]]; then
        return 0
    fi
    [[ -f ~/.pypirc ]] && grep -q '^\[pypi\]' ~/.pypirc
}

cleanup() {
    rm -rf "$PYTHON_DIR/.release-venv"
}
trap cleanup EXIT

info "Validating prerequisites"

if ! git -C "$PROJECT_ROOT" diff --quiet || ! git -C "$PROJECT_ROOT" diff --cached --quiet; then
    error "Working tree has uncommitted changes. Commit or stash first."
fi

command -v python3 >/dev/null 2>&1 || error "python3 not found in PATH"
command -v maturin >/dev/null 2>&1 || error "maturin not found in PATH"
python3 -m twine --version >/dev/null 2>&1 || error "twine not available"

if ! gh auth status >/dev/null 2>&1; then
    error "GitHub CLI not authenticated. Run 'gh auth login' first."
fi
GH_REPO=$(cd "$PROJECT_ROOT" && gh repo view --json nameWithOwner --jq .nameWithOwner) \
    || error "gh cannot resolve this repository"

# Publishing cannot be undone, so prove the steps after it (push, GitHub
# release) are allowed before it runs. With several gh accounts the active one
# may lack push rights to this repository.
if [[ "$DRY_RUN" == false ]]; then
    git -C "$PROJECT_ROOT" push --dry-run --quiet origin HEAD 2>/dev/null \
        || error "git cannot push to origin. Check the credentials git uses (with several gh accounts: 'gh auth switch')."
    [[ "$(cd "$PROJECT_ROOT" && gh repo view --json viewerPermission --jq .viewerPermission 2>/dev/null)" =~ ^(ADMIN|MAINTAIN|WRITE)$ ]] \
        || error "The active gh account cannot create releases here. Run 'gh auth switch'."
fi

if [[ "$DRY_RUN" == false ]] && ! have_pypi_auth; then
    error "No PyPI credentials. Configure ~/.pypirc or TWINE_USERNAME/TWINE_PASSWORD."
fi

if [[ "$DRY_RUN" == false ]]; then
    if git -C "$PROJECT_ROOT" rev-parse "python/v${VERSION}" >/dev/null 2>&1; then
        error "Tag python/v${VERSION} already exists."
    fi
fi

info "Setting libpetri-py (Python wheel) version to ${VERSION}"
cd "$RUST_DIR"
# Python is versioned independently of the Rust crates: bump only the
# libpetri-py package version (maturin reads it via the dynamic version),
# never the shared workspace version of the published Rust crates.
sed -i "s/^version = \".*\"/version = \"$VERSION\"/" libpetri-py/Cargo.toml

# Sync Cargo.lock so the maturin `--locked` build below doesn't reject the
# now-stale lockfile.
cargo update --workspace --offline >/dev/null

cd "$PROJECT_ROOT"
git add rust/libpetri-py/Cargo.toml rust/Cargo.lock
git diff --cached --quiet || git commit -m "release: python ${VERSION}"

cd "$PYTHON_DIR"
rm -rf dist

if [[ "$DRY_RUN" == true ]]; then
    info "Building this machine's wheel"
    maturin build --release --locked --out dist/local
    info "Smoke-testing it in a virtual environment"
    smoke_test dist/local

    info "Checking the newest green ${WHEELS_WORKFLOW} run on main"
    RUN_ID=$(gh run list --repo "$GH_REPO" --workflow "$WHEELS_WORKFLOW" --branch main \
        --event push --status success --limit 1 --json databaseId --jq '.[0].databaseId')
    [[ -n "$RUN_ID" ]] || error "no successful ${WHEELS_WORKFLOW} run on main"
    RUN_SHA=$(gh run view "$RUN_ID" --repo "$GH_REPO" --json headSha --jq .headSha)
    RUN_VERSION=$(git -C "$PROJECT_ROOT" show "$RUN_SHA:rust/libpetri-py/Cargo.toml" \
        | sed -n 's/^version = "\(.*\)"/\1/p' | head -1)
    download_wheels_run "$RUN_ID" dist/ci
    check_release_set dist/ci "$RUN_VERSION"

    info "Dry run complete. Run $RUN_ID (${RUN_SHA:0:12}, version $RUN_VERSION) holds a complete set; local wheel in python/dist/local."
    info "Note: version commit created. Run 'git reset HEAD~1' to undo if needed."
    exit 0
fi

# The wheels come from CI, built from the pushed release commit. Pushing before
# the upload makes a failed run retryable: rerunning with the same version finds
# nothing to commit and nothing to push, and waits for the same run again.
info "Pushing the release commit"
cd "$PROJECT_ROOT"
git push origin HEAD
SHA=$(git rev-parse HEAD)

info "Waiting for the ${WHEELS_WORKFLOW} run of ${SHA:0:12}"
RUN_ID=""
for _ in $(seq 1 40); do
    RUN_ID=$(gh run list --repo "$GH_REPO" --workflow "$WHEELS_WORKFLOW" --commit "$SHA" \
        --event push --limit 1 --json databaseId --jq '.[0].databaseId // empty')
    [[ -n "$RUN_ID" ]] && break
    sleep 15
done
[[ -n "$RUN_ID" ]] || error "no ${WHEELS_WORKFLOW} run started for $SHA within 10 minutes"
gh run watch "$RUN_ID" --repo "$GH_REPO" --exit-status --interval 30 >/dev/null \
    || error "${WHEELS_WORKFLOW} run $RUN_ID failed: gh run view $RUN_ID --repo $GH_REPO --log-failed"

info "Downloading the release set of run $RUN_ID"
cd "$PYTHON_DIR"
download_wheels_run "$RUN_ID" dist
check_release_set dist "$VERSION"

info "Smoke-testing this machine's wheel in a virtual environment"
smoke_test dist

info "Uploading wheels and sdist to PyPI"
python3 -m twine upload dist/*

cd "$PROJECT_ROOT"
info "Creating tag python/v${VERSION}"
git tag -a "python/v${VERSION}" -m "Release python ${VERSION}"

info "Pushing tag"
git push origin "python/v${VERSION}"

info "Creating GitHub release"
NOTES=$(changelog_section "$VERSION")
if [[ -z "${NOTES// }" ]]; then
    gh release create "python/v${VERSION}" \
        --title "Python v${VERSION}" \
        --generate-notes
else
    gh release create "python/v${VERSION}" \
        --title "Python v${VERSION}" \
        --notes "$NOTES"
fi

# Resync Cargo.lock if maturin/cargo touched it. Mirrors the documented
# release-rust.sh gotcha: lockfile updates after a workspace version bump
# need a separate commit so subsequent CI runs use the bumped version.
info "Checking for Cargo.lock drift"
cd "$RUST_DIR"
if ! git -C "$PROJECT_ROOT" diff --quiet rust/Cargo.lock; then
    cd "$PROJECT_ROOT"
    git add rust/Cargo.lock
    git commit -m "chore: sync rust Cargo.lock to ${VERSION}"
    git push origin HEAD
fi

info "Released Python v${VERSION} to PyPI and GitHub."
