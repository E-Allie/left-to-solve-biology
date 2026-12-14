"""Build the standalone proof and check the axioms of its main results."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from assemble import ID, NS, TARGET, assemble, unabridged

GUARD = "398f1b8cabbe94e3b27a992ac33f0bed991af4dcfa1a197569f19c9b537afe22"
STATEMENT = "9ddc466b91a47932756aaa4816ae624fb647b0ffa40461945ad674bc591f4f60"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "proof",
    "fitted_from_crossing",
    "all_five_at_fits",
    "all_five_at_zero",
    "transfer6",
    "transfer8",
    "transfer13",
    "Model.exists_solution",
    "Model.future_unique",
    "Model.complete_nonneg",
    "Model.zero_solution",
    "Model.zero_comparison",
    "Model.zero_unique",
    "Model.gas_of_trivial_orbits",
    "balanced7",
    "balanced27",
    "crossings",
    "precise_delays",
    "Grid.curveRange7",
    "Grid.curveRange27",
    "Grid.midRange27",
    "stretch_from_matrices",
    "Freq.spectrum7",
    "Freq.spectrum27m",
    "Freq.spectrum27",
    "Touch.double_zero",
    "Pack.compare_sound",
    "Pack.residual_ok",
    "Jet.on_region",
    "state7",
    "state27m",
    "state27",
    "verified7",
    "verified27",
    "stability_through_crossing",
    "stretch_goal",
    "at_crossing",
]
SUPPLEMENT = [
    "fitted_complete",
    "Model.gas_of_slope",
    "Grid.short_pair",
    "critical_delay_bounds",
    "kernel_minutes",
    "Model.gas_of_ceiling",
    "Model.Corridor.stable",
    "box7_19",
    "box27_19",
    "box6_19",
    "box8_19",
    "box13_10",
    "robust_five",
    "Scale.strength_eq",
    "Scale.first_physical",
    "Scale.simple",
    "Scale.positive_root",
    "Scale.left_of_crossing",
    "Scale.right_half_plane",
    "periodic_solution",
    "both_models",
    "Scale.vertical",
    "Weighted.rigid",
    "OneBreak.limit",
    "Weighted.uniform_gap",
    "Weighted.threshold",
    "Scale.unstable_of_root",
    "Scale.unstable_after",
    "exact_stability_ranges",
    "every_delay_classified",
    "Sector.Pass.nonneg",
    "Spectral.separation_with_primitive",
    "Sector.identity",
    "Sector.spectral",
    "Sector.Motion.trivial",
    "Model.sector_constant",
    "Model.sector_stability",
    "Model.chamber7",
    "Model.chamber27",
    "UnitOrbit.necessary",
    "UnitOrbit.cell_sound",
    "UnitOrbit.Tree.sound",
    "UnitOrbit.partition_pass",
    "UnitOrbit.Family.bound",
    "Sector.RhoPass.nonneg",
    "Model.chamber13",
    "box7_30",
    "box27_30",
    "box6_30",
    "box8_30",
    "box13_30",
    "robust_four",
    "robust_five_30",
    "Secant.above",
    "Secant.below",
    "Scale.collapse",
    "Scale.unit_gain",
    "Scale.delay_independent_iff",
    "all_delays_iff",
    "comparison_gains",
    "Scale.excess",
    "Scale.outside",
    "Examples.unstable7",
    "Examples.unstable13",
    "Examples.unstable27",
    "Examples.failure7",
    "Examples.failure13",
    "Examples.failure27",
    "robustness_limits",
]


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def run(cmd, project, env):
    p = subprocess.run(
        cmd,
        cwd=project,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    if p.returncode:
        print(p.stdout[:4000])
        if len(p.stdout) > 4000:
            print(p.stdout[4000:8000])
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--project", type=Path, help="Prepared Lake project with the matching statement"
    )
    ap.add_argument(
        "--official",
        action="store_true",
        help="Run the official biology guard in the separately prepared biology checkout",
    )
    ap.add_argument(
        "--all",
        action="store_true",
        help="Compile all modules together with the supplementary proof",
    )
    ap.add_argument(
        "--replay",
        action="store_true",
        help="Run LeanChecker on the new declarations after the audit",
    )
    args = ap.parse_args()
    if args.official and (args.all or args.replay):
        ap.error("--official checks only the submission file")
    names = TARGETS + (SUPPLEMENT if args.all else [])
    project = (
        args.project
        or (ROOT / "biology" if (ROOT / "biology/.lake").is_dir() else ROOT)
    ).resolve()
    proof = ROOT / "proofs" / f"{ID}.lean"
    statement = Path("Statements") / f"{ID}.lean"
    for directory in {ROOT, project}:
        check(
            hashlib.sha256((directory / statement).read_bytes()).hexdigest()
            == STATEMENT,
            "The statement differs from PR 40. Recheck the translation before using this proof.",
        )
        deps = json.loads((directory / "lake-manifest.json").read_text())["packages"]
        check(
            any(d.get("name") == "mathlib" and d["rev"] == MATHLIB for d in deps),
            "Mathlib pin mismatch",
        )
    check(
        proof.read_text() == assemble(),
        "The single file differs from its modular sources",
    )
    check(
        len(proof.read_bytes()) <= 500000, "Submission file exceeds the biology limit"
    )
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    bindir = ROOT / ".deps/lean-4.33.1-linux/bin"
    if bindir.is_dir():
        env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env["LEAN_NUM_THREADS"] = "2"
    check(
        "version 4.33.1," in run(["lean", "--version"], project, env),
        "Lean 4.33.1 required",
    )
    print("Statement SHA-256", STATEMENT, flush=True)
    print("Proof SHA-256", hashlib.sha256(proof.read_bytes()).hexdigest(), flush=True)
    print(
        run(["lake", "build", f"Statements.«{ID}»"], project, env).strip(), flush=True
    )
    if args.official:
        guard = project / "tools/guard.py"
        check(
            guard.is_file()
            and hashlib.sha256(guard.read_bytes()).hexdigest() == GUARD
            and (project / "proofs" / proof.name).read_bytes() == proof.read_bytes(),
            "Use --official only with the matching biology checkout and proof file",
        )
        verdict = json.loads(
            run(
                [sys.executable, "-I", str(guard), str(Path("proofs") / proof.name)],
                project,
                env,
            )
        )
        check(verdict.get("verdict") == "accepted", str(verdict))
        print(verdict["reason"])
        return
    audit = "\nexample : type_of% @" + NS + ".statement := @" + NS + ".proof\n"
    audit += "\n".join("#print axioms " + NS + "." + name for name in names) + "\n"
    audit += (
        "\n".join(
            "#check " + NS + "." + s
            for s in [
                "all_five_at_fits",
                "stability_through_crossing",
                "stretch_goal",
                "at_crossing",
                "precise_delays",
            ]
        )
        + "\n"
    )
    if args.all:
        audit += "#check " + NS + ".robust_five\n#check " + NS + ".both_models\n"
        audit += "#check " + NS + ".every_delay_classified\n"
        audit += "#check " + NS + ".robust_five_30\n"
        audit += "#check " + NS + ".all_delays_iff\n"
        audit += "#check " + NS + ".robustness_limits\n"
    body = (
        unabridged(TARGET, "SDM.Additional", "Extension.Complete")
        if args.all
        else proof.read_text()
    )
    print(
        "Checking",
        "the full development" if args.all else "the submitted proof format",
        flush=True,
    )
    print(
        "Checked source SHA-256", hashlib.sha256(body.encode()).hexdigest(), flush=True
    )
    with tempfile.TemporaryDirectory(prefix="sdm_", dir=project) as scratch:
        candidate = Path(scratch) / "SdmProof.lean"
        candidate.write_text(body + audit)
        build = ["-R", str(scratch)]
        if args.replay:
            build += ["-o", str(candidate.with_suffix(".olean"))]
        log = run(
            [
                "lake",
                "env",
                "lean",
                "--json",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                *build,
                str(candidate),
            ],
            project,
            env,
        )
        if args.replay:
            print("Replaying the proof declarations with LeanChecker", flush=True)
            paths = run(["lake", "env", "printenv", "LEAN_PATH"], project, env).strip()
            env["LEAN_PATH"] = str(scratch) + os.pathsep + paths
            replay = run(["leanchecker", "-v", "SdmProof"], project, env)
            check("replaying SdmProof" in replay, "Missing LeanChecker replay")
            print(replay.strip(), flush=True)
    messages = [json.loads(line) for line in log.splitlines() if line.startswith("{")]
    reports = {}
    for msg in messages:
        text = msg.get("data", "")
        check(msg.get("severity") != "error", text)
        found = re.fullmatch(
            r"'([^']+)' depends on axioms: \[(.*?)\]", text.strip(), re.DOTALL
        )
        if found:
            axioms = {s.strip() for s in found[2].split(",")}
            check(
                axioms <= ALLOWED, f"{found[1]}: unexpected axioms {axioms - ALLOWED}"
            )
            reports[found[1]] = axioms
        else:
            print(text.strip())
    for name in names:
        check(NS + "." + name in reports, f"Missing axiom report for {name}")
    print(f"PASS. Checked the exact target and audited {len(names)} declarations.")
    print("The two complete delay intervals have no matrix or numerical assumptions.")


if __name__ == "__main__":
    main()
