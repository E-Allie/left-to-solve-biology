"""Build a standalone Lean source from its local module dependency graph."""

import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ID = "glucose-insulin-sdm-global-stability"
NS = "Bio." + ID.replace("-", "_")
TARGET = "Full.Contract"
BASE = f"import Mathlib\nimport Statements.«{ID}»\n"
INTRO = """
/-!
# Global stability of the single-delay glucose-insulin model

The theorem proof has the exact type of the proposed biology statement
in PR 40 by dreadloop. PR 120 by brightburrow gives an earlier proof at
the fitted delays. Here the fitted result follows from two closed intervals
covering every delay up to and including the first imaginary-root delay.
The parameters are the decimals in Li et al. (2012), PMC4332817,
Figures 1 to 5. The subject numbers refer to those fitted models.

Principal results in this file

* stability_through_crossing includes the first-crossing calculation,
  Lyapunov stability, convergence and well-posedness for each positive
  continuous history. The zero-delay case is included.
* stretch_goal covers the two half-open intervals from the problem.
  at_crossing handles both upper endpoints. precise_delays gives
  rational enclosures of width 10^(-12) minutes.
* transfer6, transfer8 and transfer13 give the delay-independent results.
  all_five_at_fits and all_five_at_zero collect the five complete claims.

Argument

Reduce to bounded entire solutions by time translations. Iterations of
one-sided integral bounds confine all such solutions. On these regions
exclude nonconstant solutions by a quadratic form applied to six signals
and their derivatives. Its integral cannot be negative by Plancherel and
a cutoff estimate. Its pointwise value is strictly negative off the zero
state. No periodicity, differentiability of initial histories, or prior
attraction is needed. Fit 27 also uses a short-delay frequency margin.

Three real symmetric forms are specified by decimal free entries and
exact corrections. At the critical frequency the Gram determinant and
its first derivative vanish exactly. The remaining signs are certified
by interval polynomials. In one variable use substitutions on intervals
and the unbounded ray. In two variables use weighted sums of squares and
a coefficient error bound that vanishes to fourth order at the origin.
The integer comparisons use kernel reduction. All sign checks and their
connection to the continuous equations are in the proof.

The section headings match the modular sources in the review package.
-/
"""


def collect(*targets):
    modules = {}
    visiting = set()

    def visit(name):
        if name in modules:
            return
        if name in visiting:
            raise ValueError(f"Cyclic import at {name}")
        if not re.fullmatch(r"(SDM|Full|Extension)\.[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError(f"Unexpected local module {name}")
        visiting.add(name)
        path = (ROOT / name.replace(".", "/")).with_suffix(".lean")
        lines = []
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                imported = line[7:].strip()
                if imported not in ("Mathlib", f"Statements.«{ID}»"):
                    visit(imported)
            else:
                lines.append(line.rstrip())
        modules[name] = "\n".join(lines).strip()
        visiting.remove(name)

    for target in targets:
        visit(target)
    return modules


def section(name, body):
    # All local namespaces have the same root. Open it once, and scope
    # each source file's imports, options and open commands to a section.
    lines = []
    for line in body.splitlines():
        if line in (f"namespace {NS}", f"end {NS}"):
            continue
        for word in ("namespace", "end"):
            if line.startswith(f"{word} {NS}."):
                line = f"{word} " + line[len(word) + len(NS) + 2 :]
        if line.startswith("noncomputable def "):
            line = line[len("noncomputable ") :]
        lines.append(line)
    # Block documentation remains in the readable modules. All Lean
    # declarations and proof steps are retained in dependency order.
    text = re.sub(r"/-[\s\S]*?-/", "", "\n".join(lines))
    text = re.sub(r"\n\n\n+", "\n\n", text)
    return f"-- {name}\nsection\n{text.strip()}\nend"


def assemble():
    modules = collect(TARGET)
    sections = [section(k, v) for k, v in modules.items()]
    return (
        BASE
        + INTRO
        + "\nnoncomputable section\nnamespace "
        + NS
        + "\n\n"
        + "\n\n".join(sections)
        + "\n\nend "
        + NS
        + "\nend\n"
    )


def unabridged(*targets):
    # Independent build layout retaining the full module text and comments.
    modules = collect(*targets)
    return BASE + "".join(f"\nsection\n{body}\nend\n" for body in modules.values())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--check", action="store_true", help="Fail if the assembled file is stale"
    )
    args = ap.parse_args()
    dest = ROOT / "proofs" / (ID + ".lean")
    code = assemble().encode("utf-8")
    if len(code) > 500_000:
        raise ValueError(f"Proof exceeds the biology limit: {len(code)} bytes")
    if args.check:
        if dest.read_bytes() != code:
            raise ValueError("The proof does not match its modular sources")
    else:
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(code)
    print(dest.relative_to(ROOT), len(code), "bytes")
    print("SHA-256", hashlib.sha256(code).hexdigest())


if __name__ == "__main__":
    main()
