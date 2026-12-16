"""Recheck the independent policy, the general obstruction and its 107-vertex instance."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXAMPLE = ROOT.parent / "107"


def recheck(work):
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Set LEAN to your Lean 4.24.0 executable")
    env = dict(os.environ, LEAN_PATH=str(work))
    for item in ["pair.txt", "lean-toolchain", "check.py"]:
        shutil.copyfile(ROOT / item, work / item)
    shutil.copyfile(EXAMPLE / "107.edges", work / "107.edges")
    subprocess.run([sys.executable, "-E", "check.py"], cwd=work, check=True)
    version = subprocess.check_output([lean, "--version"], cwd=work, env=env, text=True)
    print(version.strip(), flush=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0")
    built = set()

    def build(name):
        if name in built:
            return
        src = Path(*name.split(".")).with_suffix(".lean")
        origin = ROOT if name.startswith("Pair.") else EXAMPLE
        code = (origin / src).read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import ((?:Lean|Pair)\.\w+)$", code, re.M):
            build(dep)
        if re.search(r"\b(sorry|admit|axiom|unsafe)\b", code):
            raise RuntimeError(f"Check declarations in {src}")
        shutil.copyfile(origin / src, work / src)
        print("Checking", src, flush=True)
        subprocess.run([lean, "-j3", "-DwarningAsError=true", "-o",
                        str(src.with_suffix(".olean")), str(src)],
                       cwd=work, env=env, check=True)
        built.add(name)

    for folder in ["Pair", "Lean"]:
        (work / folder).mkdir()
    build("Pair.Main")
    print(f"General theorem verified in {len(built)} modules.", flush=True)
    build("Pair.Instance")
    print(f"All checks passed in {len(built)} modules including the instance.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="pair-") as tmp:
        recheck(Path(tmp))
