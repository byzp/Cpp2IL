#!/usr/bin/env bash
set -euo pipefail
shopt -s nullglob

# Usage: DOTNET=/path/to/dotnet ./scripts/restore-windows.sh [input-root] [output-root]
repository=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
input_root=$(realpath -- "${1:-$repository/..}")
output_root=$(realpath -m -- "${2:-$input_root/restored-windows}")
dotnet_command=${DOTNET:-dotnet}
export DOTNET_PROCESSOR_COUNT=${DOTNET_PROCESSOR_COUNT:-4}

"$dotnet_command" build "$repository/Cpp2IL/Cpp2IL.csproj" -c Release -f net10.0 -m:1 -nr:false
inputs=("$input_root"/windows*)
if ((${#inputs[@]} == 0)); then
    echo "No windows* input directories found in $input_root" >&2
    exit 1
fi

mkdir -p -- "$output_root"
rg --files --hidden --no-ignore -0 -g GameAssembly.dll "${inputs[@]}" > "$output_root/inputs.bin"
count=0
while IFS= read -r -d '' binary; do
    game=$(dirname -- "$binary")
    relative=${game#"$input_root"/}
    destination="$output_root/$relative"
    mkdir -p -- "$destination"
    echo "Recovering $relative"
    "$dotnet_command" "$repository/Cpp2IL/bin/Release/net10.0/Cpp2IL.dll" \
        --game-path "$game" --output-as cs-recovery --output-to "$destination" --low-memory-mode \
        > "$destination/recovery.log" 2>&1
    "$dotnet_command" build "$destination/CSharp/Recovered.slnx" -c Release -m:1 -nr:false \
        > "$destination/recompile.log" 2>&1
    count=$((count + 1))
    echo "Validated $relative; reports: $destination"
done < "$output_root/inputs.bin"

if ((count == 0)); then
    echo "No GameAssembly.dll found under windows*" >&2
    exit 1
fi
echo "Recovered and compiled $count Windows project(s)."
