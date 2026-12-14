# Global stability of the glucose–insulin single-delay model

**Review branch for [the Left to Solve problem](https://lefttosolve.com/biology/p/glucose-insulin-sdm-global-stability).** This branch contains the modular Lean development and the scripts for checking it. The [candidate branch](https://github.com/E-Allie/left-to-solve-biology/tree/oma/biology-glucose-insulin-sdm-global-stability-e-allie-proofs) adds just the [single-file proof](../proofs/glucose-insulin-sdm-global-stability.lean) to the biology repository.

For the exact printed coefficients in [Li et al. (2012), Figures 1–5](https://pmc.ncbi.nlm.nih.gov/articles/PMC4332817/), global asymptotic stability includes Lyapunov stability and attraction from every strictly positive continuous history. The proof also constructs the unique positive global solution. The numbers below are in minutes.

| Subject | Fitted delay | Delays with global asymptotic stability |
|---|---:|---|
| 7 | 10.1688 | Zero through the first imaginary-root delay, enclosed in [74.882090140508, 74.882090140509] |
| 27 | 21.25 | Zero through the first imaginary-root delay, enclosed in [254.561173659448, 254.561173659449] |
| 6, 8, 13 | 8.25, 6.24999, 18 respectively | Every nonnegative delay |

Both finite upper endpoints are included. The supplement proves that for each larger delay the corresponding nonlinear equilibrium is Lyapunov unstable. The formal statement in [biology PR 40](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/40) asks for global asymptotic stability at the two fitted delays only. These results are for mathematical models, with no clinical inference.

## Reproduce the proofs

Use Lean 4.33.1, the repository's pinned Mathlib, and Python 3.11 or newer. Run these commands at the root of this branch. The first downloads the Mathlib cache for a fresh checkout.

~~~sh
lake exe cache get
python3 -I -B assemble.py --check
python3 -I -B check_lean.py --official
python3 -I -B check_lean.py --all --replay
~~~

The [proposed statement](../Statements/glucose-insulin-sdm-global-stability.lean) is unchanged from [dreadloop's commit](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/b96d82fa9fc555e05255df7bc7f08f2b0a5df94c/Statements/glucose-insulin-sdm-global-stability.lean). Its one placeholder belongs to the proposed target. The proof uses the type of that declaration and has no dependency on its placeholder.

The assembly check reproduces the 495,487-byte candidate from 139 modules. The official guard checks the candidate against the pinned statement. The last command assembles all 205 modules, compiles the combined source, checks the exact target, audits 106 declarations and replays the proof with LeanChecker. The combined run used about 15 GiB of peak memory here. Its only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. These are local checks. Independent review and project acceptance are separate steps.

| Input | SHA-256 |
|---|---|
| Proposed statement | `9ddc466b91a47932756aaa4816ae624fb647b0ffa40461945ad674bc591f4f60` |
| Candidate proof | `766dcf76ce09b7308362fade777cb8f7490d75669bd5f2a9c99db74fb40c1133` |
| Combined Lean source before audit commands | `ec1f5eed767b025bc599cf75562ed822febfe3884a27a675a61c5fa3525d68d8` |

## Where to start

* [Contract](../Full/Contract.lean) derives the fitted result from [the closed delay intervals](../Full/Stability.lean). [Minutes](../Full/Minutes.lean) encloses each first crossing by exact rationals.
* [Reduction](../SDM/Reduction.lean) reduces the global problem to bounded complete trajectories. [Separation](../SDM/Separation.lean) uses cutoff estimates and Plancherel. [Spectrum](../Full/Spectrum.lean) and [the state estimates](../Full/Actual.lean) prove the two required signs. They include exact contact at the critical frequency and rigorous bounds for all approximations.
* [Results](Results.lean) treats the physical characteristic equation. [Instability](Instability.lean) proves the nonlinear converse and collects all five delay classifications in `every_delay_classified`.
* [AllDelays](AllDelays.lean) proves a general equivalence. For positive coefficients with Hill exponent above one, stability at every nonnegative delay holds if and only if the equilibrium gain is at most one. [Secants](Secants.lean) and [UnitGain](UnitGain.lean) cover equality.
* [Complete](Complete.lean) proves `robust_five_30`. Independently change each of the seven coefficients by up to 30% and choose a delay between zero and 130% of the fitted delay. Hold those choices fixed. Every resulting model is globally asymptotically stable. [Limits](Limits.lean) gives explicit unstable examples at widths of 41.7% for fit 7, 51.5% for fit 13 and 59% for fit 27. These upper bounds do not identify the smallest destabilizing changes.

## Optional arithmetic checks

The first four scripts reproduce Lean certificate data. The last tests all 640 corners of the five 30% boxes at their maximum delays. The continuum result is proved in Lean without relying on a grid or on any Python computation.

~~~sh
python3 -I -B verification/frequency_anchors.py
python3 -I -B verification/frequency_tables.py
python3 -I -B verification/box13.py
python3 -I -B verification/limits.py
python3 -I -B verification/transfer.py --corners
~~~

The [parameter checker](../verification/transfer.py) also accepts `--parameters a b c d e alpha gamma tau` for a new tuple in the same units. It can return an inconclusive result. A subcritical delay alone is insufficient for a global conclusion.

## Credit

Prepared by E-Allie with Codex (GPT-6). The model and fitted data are from [Li et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4332817/), following [Palumbo, Panunzi and De Gaetano](https://doi.org/10.3934/dcdsb.2007.7.399). The formal statement is by dreadloop in [PR 40](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/40). [PR 120 by brightburrow](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/120) supplied an earlier fitted proof, also used in [PR 446](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/446). This development derives the fitted result from the full closed intervals.
