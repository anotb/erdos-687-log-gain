"""Run from a built mathlib project with: lake env python /path/to/replay.py"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    here = Path(__file__).resolve().parent
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Run in the pinned Lean/mathlib environment described in README.md")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"Expected Lean 4.19.0, found {version}")
    audit = {}
    with tempfile.TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = os.pathsep.join([scratch, *paths])
        for name in ("LogGain", "PrimeMass", "Combined", "Explicit"):
            source = here / f"{name}.lean"
            shutil.copy2(source, scratch)
            result = subprocess.run([lean, "-o", f"{name}.olean", source.name],
                                    cwd=scratch, env=env, check=True, capture_output=True, text=True)
            if "sorryAx" in result.stdout or "sorryAx" in result.stderr:
                raise ValueError(f"{name} depends on a placeholder")
            audit[name] = {"sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                           "stdout": result.stdout.strip(), "stderr": result.stderr.strip()}
    print(json.dumps({"lean": version, "checks": audit}, indent=2))


if __name__ == "__main__":
    main()
