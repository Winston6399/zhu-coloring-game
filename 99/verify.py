"""Run the independent checks and build all Lean dependencies in an empty directory."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DATA = ["99.edges", "exact7.txt", "exact3.txt", "exact4.txt", "exact5.txt"]
SCRIPTS = ["graph.py", "cycle_check.py", "lower.py", "check.py"]


def run_lean(work):
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Install Lean 4.24.0 or set LEAN to its executable")
    env = dict(os.environ, LEAN_PATH=str(work))
    version = subprocess.check_output([lean, "--version"], cwd=work, env=env, text=True)
    print(version.strip(), flush=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0")
    built = set()

    def compile_module(name):
        if name in built:
            return
        src = Path("Lean", name + ".lean")
        code = (ROOT / src).read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import Lean\.(\w+)$", code, re.M):
            compile_module(dep)
        if re.search(r"\b(sorry|admit|axiom|unsafe)\b", code):
            raise RuntimeError(f"Check declarations in {src}")
        shutil.copyfile(ROOT / src, work / src)
        print("Checking", src, flush=True)
        subprocess.run([lean, "-j3", "-DwarningAsError=true", "-o", str(src.with_suffix(".olean")),
                        str(src)], cwd=work, env=env, check=True)
        built.add(name)

    (work / "Lean").mkdir()
    compile_module("Audit")
    compile_module("Cover")
    print(f"Lean checked {len(built)} modules, including Zhu.witness, Zhu.Audit.checked and Zhu.NewBound.sharp.")


def run_python(work):
    for script in SCRIPTS:
        shutil.copyfile(ROOT / script, work / script)
    for args in [["graph.py"], ["cycle_check.py"], ["lower.py"]] + [
        ["check.py", str(k)] for k in [3, 4, 5, 7]
    ]:
        print("Checking", *args, flush=True)
        subprocess.run([sys.executable, "-E", *args], cwd=work, check=True)
    if (work / "99.edges").read_text() != (ROOT / "99.edges").read_text():
        raise RuntimeError("Generated edge list differs from 99.edges")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["python", "lean"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="zhu99-") as tmp:
        work = Path(tmp)
        for item in DATA + ["lean-toolchain"]:
            shutil.copyfile(ROOT / item, work / item)
        if args.only != "python":
            run_lean(work)
        if args.only != "lean":
            run_python(work)
    print("All requested checks passed.")
