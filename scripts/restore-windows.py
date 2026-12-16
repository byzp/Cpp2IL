"""Discover and validate every distinct Windows IL2CPP input beneath a root."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return {"path": str(path), "size": path.stat().st_size, "sha256": value.hexdigest()}


def discover(input_root, output_root):
    result = subprocess.run(
        ["rg", "--files", "--hidden", "--no-ignore", "-0", "-g", "GameAssembly.dll", str(input_root)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if result.returncode not in (0, 1):
        raise RuntimeError(os.fsdecode(result.stderr).strip())
    candidates = []
    for name in result.stdout.split(b"\0"):
        if not name:
            continue
        binary = Path(os.fsdecode(name)).absolute()
        if binary.is_relative_to(output_root):
            continue
        game = binary.parent
        relative = game.relative_to(input_root)
        if not any(part.startswith("windows") for part in (input_root.name, *relative.parts)):
            continue
        candidates.append(game)

    # Prefer the shortest alias so an archive copy does not replace a direct input.
    candidates.sort(key=lambda game: (len(game.relative_to(input_root).parts), str(game)))
    builds, rejected, by_hash = [], [], {}
    for game in candidates:
        metadata = sorted(game.glob("*_Data/il2cpp_data/Metadata/global-metadata.dat"))
        player = game / "UnityPlayer.dll"
        if len(metadata) != 1 or not player.is_file():
            rejected.append({"game": str(game), "reason":
                f"Expected one metadata file and UnityPlayer.dll; found {len(metadata)} metadata files, player={player.is_file()}"})
            continue
        files = [digest(path) for path in (game / "GameAssembly.dll", metadata[0], player)]
        key = tuple(file["sha256"] for file in files)
        if key in by_hash:
            by_hash[key]["aliases"].append(str(game))
            continue
        build = {"game": str(game), "relative": str(game.relative_to(input_root)),
                 "files": files, "aliases": [], "status": "discovered"}
        by_hash[key] = build
        builds.append(build)
    return {"input_root": str(input_root), "output_root": str(output_root),
            "builds": builds, "rejected_candidates": rejected}


def save(manifest, path):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(manifest, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def run_logged(command, path, environment):
    with path.open("wb") as log:
        return subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, env=environment).returncode


def main():
    repository = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_root", nargs="?", type=Path, default=repository.parent)
    parser.add_argument("output_root", nargs="?", type=Path)
    parser.add_argument("--discover-only", action="store_true")
    args = parser.parse_args()
    input_root = args.input_root.resolve(strict=True)
    output_root = (args.output_root or input_root / "restored-windows").resolve()
    if input_root.is_relative_to(output_root):
        parser.error("The output root must not contain the input root")
    output_root.mkdir(parents=True, exist_ok=True)
    manifest_path = output_root / "inputs.json"
    manifest = discover(input_root, output_root)
    save(manifest, manifest_path)
    builds = manifest["builds"]
    print(f"Discovered {len(builds)} distinct Windows build(s); manifest: {manifest_path}", flush=True)
    for build in builds:
        print(f"  {build['relative']} ({len(build['aliases'])} duplicate alias(es))", flush=True)
    for rejected in manifest["rejected_candidates"]:
        print(f"Invalid input: {rejected['game']}: {rejected['reason']}", file=sys.stderr, flush=True)
    if not builds:
        return 1
    if args.discover_only:
        return int(bool(manifest["rejected_candidates"]))

    environment = os.environ.copy()
    environment.setdefault("DOTNET_PROCESSOR_COUNT", "2")
    dotnet = environment.get("DOTNET", "dotnet")
    build_result = run_logged([dotnet, "build", str(repository / "Cpp2IL/Cpp2IL.csproj"),
                              "-c", "Release", "-f", "net10.0", "-m:1", "-nr:false"],
                             output_root / "tool-build.log", environment)
    manifest["tool_build_exit_code"] = build_result
    save(manifest, manifest_path)
    if build_result:
        print(f"Cpp2IL build failed; see {output_root / 'tool-build.log'}", file=sys.stderr)
        return 1

    for build in builds:
        destination = output_root / build["relative"]
        if destination.is_dir() and any(destination.iterdir()):
            build["status"] = "existing_output"
            build["output"] = str(destination)
            save(manifest, manifest_path)
            print(f"{build['relative']}: existing_output; use a fresh output root", file=sys.stderr, flush=True)
            continue
        destination.mkdir(parents=True, exist_ok=True)
        build["output"] = str(destination)
        build["status"] = "recovering"
        save(manifest, manifest_path)
        print(f"Recovering {build['relative']}", flush=True)
        recovery = run_logged([dotnet, str(repository / "Cpp2IL/bin/Release/net10.0/Cpp2IL.dll"),
                               "--game-path", build["game"], "--output-as", "cs-recovery",
                               "--output-to", str(destination), "--low-memory-mode"],
                              destination / "recovery.log", environment)
        build["recovery_exit_code"] = recovery
        solution = destination / "CSharp/Recovered.slnx"
        if recovery or not solution.is_file():
            build["status"] = "recovery_failed"
        else:
            build["status"] = "recompiling"
            save(manifest, manifest_path)
            compilation = run_logged([dotnet, "build", str(solution), "-c", "Release", "-m:1", "-nr:false"],
                                     destination / "recompile.log", environment)
            build["recompile_exit_code"] = compilation
            build["status"] = "compiled" if compilation == 0 else "recompile_failed"
        save(manifest, manifest_path)
        print(f"{build['relative']}: {build['status']}; reports: {destination}", flush=True)

    compiled = sum(build["status"] == "compiled" for build in builds)
    print(f"Recovered and compiled {compiled}/{len(builds)} distinct Windows build(s).", flush=True)
    return int(compiled != len(builds) or bool(manifest["rejected_candidates"]))


if __name__ == "__main__":
    sys.exit(main())
