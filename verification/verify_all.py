"""Run from either the repository root or this directory, with Python and Node.js."""
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
paper = (here.parent / "LaTeX" / "StrictHolroydTalbotSpiders.tex").read_text("utf-8")
js_file = here / "verify_coefficients.js"
inline = paper.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
if inline.strip() != js_file.read_text("utf-8").strip():
    raise ValueError("The JavaScript file and the manuscript differ")
node = shutil.which("node")
if not node:
    raise RuntimeError("Node.js is required to run the manuscript's verifier")


def run(*args):
    return subprocess.check_output(args, cwd=here, text=True, encoding="utf-8").strip()


js = run(node, str(js_file))
# Node prints BigInt literals with a trailing n.
rows = [[int(v.removesuffix('n')) for v in line.split()] for line in js.splitlines()]
py = run(sys.executable, "-B", "verify_coefficients.py")
if rows != [list(map(int, line.split())) for line in py.splitlines()]:
    raise ArithmeticError("The two calculations disagree")
print("JavaScript matches the TeX source. Both arithmetic checks agree.")
print("range polynomial nonzero minimum")
print(py)
print(run(sys.executable, "-B", "verify_traces.py"))
print("All finite checks passed.")
