"""Rebuild a published graph and check the immediate-stop theorem on that same build."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GRAPHS = {"107": "107", "157": "five/157", "1025": "five/1025"}


def check_rules(lean, work, n):
    small = n != "107"
    env = dict(os.environ, LEAN_PATH=str(work))
    # Each graph uses the namespace Zhu. Isolate their import graphs.
    (work / "Verified.lean").write_text(
        "import " + ("Five" if small else "Lean") + ".Main\n", encoding="utf8"
    )
    for name in ("Verified", "Rules", "AtFive" if small else "AtSix"):
        src = name + ".lean"
        if name != "Verified":
            shutil.copyfile(HERE / src, work / src)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",
                     (work / src).read_text(encoding="utf8")):
            raise RuntimeError(f"Review {src}")
        result = subprocess.run(
            [lean, "-j3", "-DwarningAsError=true", "-o", name + ".olean", src],
            cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        report = result.stdout.decode("utf8")
        print(report, end="", flush=True)
        result.check_returncode()
        if "sorryAx" in report or (name.startswith("At") and "Zhu.Audit.checked" not in report):
            raise RuntimeError(f"Unexpected axiom report from {src}")


def check(n):
    root = HERE.parent / GRAPHS[n]
    spec = importlib.util.spec_from_file_location("verify_" + n, root / "verify.py")
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Install Lean 4.24.0 or set LEAN to the executable")
    print(f"Checking graph of order {n}", flush=True)
    with tempfile.TemporaryDirectory(prefix=f"audit-{n}-") as tmp:
        work = Path(tmp)
        for f in original.DATA + ["lean-toolchain"]:
            shutil.copyfile(root / f, work / f)
        original.run_lean(work)
        check_rules(lean, work, n)
        original.run_python(work)
    print(f"Graph {n} passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", choices=[*GRAPHS, "all"], nargs="?", default="all")
    selected = parser.parse_args().order
    for n in (GRAPHS if selected == "all" else [selected]):
        check(n)
