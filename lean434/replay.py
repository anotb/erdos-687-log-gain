"""Run with 'lake env python replay.py' in the pinned OpenAI math Lean project."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


UPSTREAM = "fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = ("Mathlib", "OAI", "PrimeNumberTheoremAnd", "StrongPNT", "AbsorptionCutoff")


def dependencies(root, targets):
    """Read local imports in the source closure of the named targets."""
    found = {}

    def visit(module):
        if module in found:
            return
        text = (root / f"{module}.lean").read_text(encoding="utf-8-sig")
        imports = re.findall(r"^(?:public |private |meta )*import (?:all )?([\w.]+)", text, re.M)
        found[module] = {dep for dep in imports if dep.split(".")[0] not in EXTERNAL}
        for dep in found[module]:
            visit(dep)

    for mod in targets:
        visit(mod)
    return found


def run_lean(exe, args, directory, env):
    completed = subprocess.run(
        [exe, *args], cwd=directory, env=env, text=True, encoding="utf-8",
        capture_output=True,
    )
    if completed.returncode:
        raise RuntimeError(completed.stdout + completed.stderr)
    return completed.stdout.strip(), completed.stderr.strip()


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-source", type=Path, default=Path.cwd(),
                        help="Path inside the pinned openai/math source checkout.")
    parser.add_argument("--jobs", type=int, default=1, help="Parallel local module builds; default 1.")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    repo = Path(subprocess.check_output(
        ["git", "-C", options.upstream_source, "rev-parse", "--show-toplevel"],
        text=True, encoding="utf-8").strip())
    commit = subprocess.check_output(
        ["git", "-C", repo, "rev-parse", "HEAD"], text=True, encoding="utf-8").strip()
    if commit != UPSTREAM:
        raise SystemExit(f"Expected openai/math at {UPSTREAM}; source checkout is {commit}.")
    subprocess.run(["git", "-C", repo, "diff", "--quiet", "HEAD", "--",
                    "lean/OAI/NumberTheory/Jacobsthal", "lean/lake-manifest.json"], check=True)
    manifest = json.loads((repo/"lean/lake-manifest.json").read_bytes())
    if not any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in manifest["packages"]):
        raise SystemExit("Unexpected mathlib revision in the upstream package manifest.")
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Use the pinned Lean 4.34.1 environment described in README.md.")
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True, encoding="utf-8").strip()
    checker = shutil.which("leanchecker", path=str(Path(prefix)/"bin"))
    if checker is None:
        raise SystemExit("The pinned Lean toolchain must include leanchecker.")
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if "version 4.34.1," not in version:
        raise SystemExit(f"Expected Lean 4.34.1; found {version}")

    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    checks = {}
    targets = json.loads((here / "targets.json").read_bytes())
    if not targets or any(not names for names in targets.values()):
        raise ValueError("No theorem declarations in targets.json.")
    graph = dependencies(here, targets)
    started = time.perf_counter()
    with tempfile.TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = os.pathsep.join([scratch, *paths])
        env.setdefault("LEAN_NUM_THREADS", "1")
        def compile_one(name):
            source = here / f"{name}.lean"
            shutil.copyfile(source, Path(scratch)/source.name)
            before = time.perf_counter()
            stdout, stderr = run_lean(
                lean, ["-DautoImplicit=false", "-o", f"{name}.olean", source.name], scratch, env
            )
            if "sorryAx" in stdout + stderr or "uses 'sorry'" in stdout + stderr:
                raise ValueError(f"{name} contains a placeholder.")
            return {"sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                    "elapsed_seconds": round(time.perf_counter()-before, 2),
                    "stdout": stdout, "stderr": stderr}

        remaining = set(graph)
        active = {}
        with ThreadPoolExecutor(max_workers=options.jobs) as pool:
            while remaining or active:
                ready = sorted(m for m in remaining if graph[m] <= checks.keys())
                for m in ready[:options.jobs-len(active)]:
                    remaining.remove(m)
                    active[pool.submit(compile_one, m)] = m
                if not active:
                    raise RuntimeError("Cyclic or missing local dependency")
                finished, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in finished:
                    checks[active.pop(task)] = task.result()
        audit = Path(scratch)/"FreshImport.lean"
        source = [f"import {module}" for module in targets]
        statements = [name for names in targets.values() for name in names]
        for statement in statements:
            source += [f"#check {statement}", f"#print axioms {statement}"]
        audit.write_text("\n".join(source) + "\n",encoding="utf-8")
        stdout, stderr = run_lean(lean, [audit.name], scratch, env)
        for statement in statements:
            match = re.search(r"'" + re.escape(statement) + r"' depends on axioms:\s*\[([^\]]*)\]",stdout)
            if not match or set(map(str.strip, match.group(1).split(","))) != EXPECTED_AXIOMS:
                raise RuntimeError(f"Unexpected axiom report for {statement}:\n{stdout}\n{stderr}")
        kernel = {module: run_lean(checker, ["-v", module], scratch, env) for module in targets}
    print(json.dumps({"lean": version, "upstream_source": commit, "mathlib_manifest": MATHLIB, "checks": checks,
                      "fresh_import": stdout, "leanchecker": kernel,
                      "elapsed_seconds": round(time.perf_counter()-started, 2),
                      "parallel_builds": options.jobs}, indent=2))


if __name__ == "__main__":
    main()
