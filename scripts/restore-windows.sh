#!/usr/bin/env bash
set -euo pipefail

# Usage: DOTNET=/path/to/dotnet ./scripts/restore-windows.sh [input-root] [output-root] [--discover-only]
repository=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
exec python3 "$repository/scripts/restore-windows.py" "$@"
