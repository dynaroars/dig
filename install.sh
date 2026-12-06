#!/bin/sh
set -eu

REPO="dynaroars/dig"
BRANCH="${DIG_BRANCH:-dev}"
PYTHON_VERSION="${DIG_PYTHON:-3.15}"
INSTALL_DIR="${DIG_INSTALL_DIR:-$HOME/.local/bin}"
DIG_HOME="${DIG_HOME:-$HOME/.local/share/dig}"
WITH_LLM="${DIG_LLM:-0}"
FORCE_REMOTE=0

usage() {
    cat <<EOF
Install DIG (as 'dig-inv') using Python ${PYTHON_VERSION} and uv.

Usage:
  curl -fsSL https://raw.githubusercontent.com/${REPO}/${BRANCH}/install.sh | sh
  curl -fsSL https://raw.githubusercontent.com/${REPO}/${BRANCH}/install.sh | sh -s -- --llm
  ./install.sh [--llm] [--remote]

Options:
  --llm       Also install optional LLM dependencies (google-genai) for 'dig-inv -llm'
  --remote    Install from GitHub into \$DIG_HOME instead of the local checkout
  -h, --help  Show this help

Environment variables:
  DIG_INSTALL_DIR  Where to put the 'dig-inv' launcher (default: ~/.local/bin)
  DIG_HOME         Where remote installs store DIG (default: ~/.local/share/dig)
  DIG_BRANCH       Git branch to install in remote mode (default: dev)
  DIG_PYTHON       Python version for uv (default: 3.15)
  DIG_LLM          Set to 1 to install optional LLM dependencies
EOF
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        --llm)
            WITH_LLM=1
            ;;
        --remote)
            FORCE_REMOTE=1
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "dig-inv: unknown option: $1" >&2
            usage >&2
            exit 1
            ;;
    esac
    shift
done

SCRIPT_DIR=""
if [ -f "$0" ]; then
    SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
fi

find_uv() {
    if command -v uv >/dev/null 2>&1; then
        command -v uv
        return 0
    fi
    for candidate in "$HOME/.local/bin/uv" "$HOME/.cargo/bin/uv"; do
        if [ -x "$candidate" ]; then
            printf '%s\n' "$candidate"
            return 0
        fi
    done
    return 1
}

if ! UV_BIN="$(find_uv)"; then
    echo "Installing uv (manages Python ${PYTHON_VERSION} and dependencies, no root required)..."
    curl -fsSL https://astral.sh/uv/install.sh | sh
    if ! UV_BIN="$(find_uv)"; then
        echo "dig-inv: uv was installed but could not be found; add ~/.local/bin to PATH and retry." >&2
        exit 1
    fi
fi

if [ "$FORCE_REMOTE" -eq 0 ] \
    && [ -n "$SCRIPT_DIR" ] \
    && [ -f "${SCRIPT_DIR}/pyproject.toml" ] \
    && [ -f "${SCRIPT_DIR}/src/dig.py" ] \
    && grep -q '^name = "dig"' "${SCRIPT_DIR}/pyproject.toml"; then
    DIG_ROOT="$SCRIPT_DIR"
    echo "Installing dig-inv from local checkout: ${DIG_ROOT}"
else
    DIG_ROOT="$DIG_HOME"
    mkdir -p "$(dirname "$DIG_ROOT")"
    if command -v git >/dev/null 2>&1; then
        if [ -d "${DIG_ROOT}/.git" ]; then
            echo "Updating DIG in ${DIG_ROOT} (${REPO}@${BRANCH})..."
            git -C "$DIG_ROOT" fetch --depth 1 origin "$BRANCH"
            git -C "$DIG_ROOT" checkout -q -B "$BRANCH" FETCH_HEAD
        else
            if [ -e "$DIG_ROOT" ]; then
                rm -rf "$DIG_ROOT"
            fi
            echo "Cloning DIG into ${DIG_ROOT} (${REPO}@${BRANCH})..."
            git clone --depth 1 --branch "$BRANCH" "https://github.com/${REPO}.git" "$DIG_ROOT"
        fi
    else
        echo "Downloading DIG tarball into ${DIG_ROOT} (${REPO}@${BRANCH})..."
        TMP_TAR="$(mktemp)"
        TMP_EXTRACT="$(mktemp -d)"
        trap 'rm -rf "$TMP_TAR" "$TMP_EXTRACT"' EXIT
        curl -fsSL "https://github.com/${REPO}/archive/refs/heads/${BRANCH}.tar.gz" -o "$TMP_TAR"
        tar -xzf "$TMP_TAR" -C "$TMP_EXTRACT"
        rm -rf "$DIG_ROOT"
        mv "${TMP_EXTRACT}/dig-${BRANCH}" "$DIG_ROOT"
        rm -rf "$TMP_TAR" "$TMP_EXTRACT"
        trap - EXIT
    fi
fi

VENV_DIR="${DIG_ROOT}/.venv"
echo "Setting up Python ${PYTHON_VERSION} virtual environment in ${VENV_DIR}..."
"$UV_BIN" venv --allow-existing --python "$PYTHON_VERSION" "$VENV_DIR"

if [ "$WITH_LLM" = "1" ]; then
    echo "Installing DIG dependencies (+ optional LLM support)..."
    "$UV_BIN" pip install --python "${VENV_DIR}/bin/python" -r "${DIG_ROOT}/pyproject.toml" --extra llm
else
    echo "Installing DIG dependencies..."
    "$UV_BIN" pip install --python "${VENV_DIR}/bin/python" -r "${DIG_ROOT}/pyproject.toml"
fi

mkdir -p "$INSTALL_DIR"
TMP_LAUNCHER="${INSTALL_DIR}/.dig-inv.install.$$"
trap 'rm -f "$TMP_LAUNCHER"' EXIT

cat > "$TMP_LAUNCHER" <<EOF
#!/bin/sh
exec "${VENV_DIR}/bin/python" -O "${DIG_ROOT}/src/dig.py" "\$@"
EOF

chmod +x "$TMP_LAUNCHER"
mv "$TMP_LAUNCHER" "${INSTALL_DIR}/dig-inv"
trap - EXIT

echo "Installed dig-inv to ${INSTALL_DIR}/dig-inv"
"${VENV_DIR}/bin/python" --version

if ! command -v gcc >/dev/null 2>&1; then
    echo ""
    echo "Note: 'gcc' was not found on PATH."
    echo "  - Trace analysis (.csv) works as-is."
    echo "  - Analyzing C programs (.c) requires a C compiler (gcc)."
fi

if [ "$WITH_LLM" != "1" ]; then
    echo ""
    echo "Tip: re-run with '--llm' (or DIG_LLM=1) to enable LLM-assisted invariant discovery (-llm)."
fi

case ":${PATH}:" in
    *":${INSTALL_DIR}:"*)
        ;;
    *)
        echo ""
        echo "Add ${INSTALL_DIR} to your PATH to run 'dig-inv' directly:"
        echo "  bash/zsh: export PATH=\"${INSTALL_DIR}:\$PATH\""
        echo "  fish:     fish_add_path ${INSTALL_DIR}"
        ;;
esac

cat <<EOF

Try it out:
  # Infer invariants from a trace file (.csv)
  dig-inv "${DIG_ROOT}/examples/traces/cohendiv.csv" -log 3

  # Infer degree-2 equalities from a C program (fast)
  dig-inv "${DIG_ROOT}/examples/cohendiv.c" -maxdeg 2 -types eqt -log 3

  # Infer all invariant types (equalities, inequalities, minmax, congruences)
  dig-inv "${DIG_ROOT}/examples/cohendiv.c" -log 3

  # Show all CLI options
  dig-inv --help

More examples & docs: https://github.com/${REPO}
Live web demo:        https://dig.roars.dev/
EOF
