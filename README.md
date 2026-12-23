# DytBoNT — Machine-Checked Cervical Musculoskeletal Inverse Identifiability, Minimax Needle-EMG Placement, and Safety-Constrained Virtual-Weakening Bounds (Lean `v4.36.0`)

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**License:** MIT (Lean 4 formalization repository)  
**Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`0` `sorry` in `Solution`, `0` `native_decide`, `0` `Float`, exact standard axioms `[propext, Quot.sound, Classical.choice]`).

## Pre-Clinical Computational Biomechanics Scope & Disclaimer

This package is strictly an **open pre-clinical computational biomechanics benchmark** derived from the public 72-muscle-actuator Mortensen–Vasavada–Merryweather (2018) HYOID OpenSim head–neck musculoskeletal model (`Mortensen2018.osim`, PLOS ONE `doi:10.1371/journal.pone.0199912`, MIT mirror `mjhmilla/kinematicPassengerModel`, SHA-256 `f85b25349a0132938769c18a9f1e6c3049b6e1395c12ffb693e03f38e51acf0b`; third-party XML files are cited by URL/DOI and SHA-256 rather than redistributed here).

All biomechanical arrays in `Challenge.lean` and `DytBoNT/Data.lean` are integer-quantized (`mN·m`, `0.1 N`, `0.1 U`) externally from `Mortensen2018.osim` under idealized static linear force-capacity mechanics ($f_i = F_{\max,i} a_i$, $a_i \in [0,1]$) with 52 cervical postural actuators grouped into 28 uniform-activation bilateral motor pools (`Fin 28`) acting across 6 COL-CAP degrees of freedom (`Fin 6`) and 20 hyoid actuators excluded. Static linear moment-arm mechanics **cannot** predict full Hill/Millard muscle-tendon dynamics, biological botulinum toxin diffusion across fascial planes, formulation-specific clinical unit conversions, neuromuscular uptake, immunogenicity, or central sensorimotor adaptation, and **must not** be used for clinical dosing without prospective validation by movement-disorder neurologists.

## Flagship Exported Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

`Comparator` mechanically verifies agreement of all ten exported theorem statements (and permitted axioms `[propext, Quot.sound, Classical.choice]`) between isolated `Challenge.lean` and `Solution.lean` builds:

1. `DytBoNT.lp_farkas_identifiability_soundness_thm` — General single-state Farkas duality and pairwise post-observation ambiguity weak LP duality over `ℚ` (arbitrary dimensions `m, n`).
2. `DytBoNT.hitting_set_minimax_emg_lower_bound_soundness_thm` — General combinatorial hitting-set minimax `k`-sensor lower-bound soundness over `ℚ`.
3. `DytBoNT.post_weakening_antigravity_and_safety_soundness_thm` — General bidirectional linearization equivalence (`↔` via `v_i = (1 - w_i) u_i`) of post-weakening static equilibrium and weak LP duality for `L1`-residual Pareto walls over `ℚ`.
4. `DytBoNT.hyoid_model_exact_anatomical_invariants_thm` — Quantized force-capacity sums (`forceCap10.sum = 47626`, `forceCap10.sum + hyoidForceCap10 = 62330` in `0.1 N` units), strict positivity across all 28 pools, full row rank 6 of `M0` via an explicit `Fin 28 → Fin 6 → ℚ` right-inverse, caput/collis decoupling signs on column 9 (`ObliquusCapInf_R`) and column 3 (`LevatorScapulae_R`), and baseline `Flex_20deg` extensor capacities (`extCapFlexP1.sum = 53898`, `extCapFlexP2.sum = 42982` `mN·m`).
5. `DytBoNT.torticollis_and_anterocollis_farkas_identifiability_thm` — Effort-bounded Farkas activation bounds in `R_Torticollis` (`a_9 ≥ 79/100`, `a_5 ≥ 92/100`, `28/100 ≤ a_26 ≤ 40/100`) and `Anterocollis` (`a_4, a_5 ≥ 54/100`, `12/100 ≤ a_10, a_11 ≤ 20/100`), contrasted with an unconstrained `Anterocollis` feasible pair having `aHi_11 - aLo_11 ≥ 66/100` (`SCM_R`).
6. `DytBoNT.superficial_emg_identifiability_barrier_thm` — Superficial 8-pool EMG barrier (`sup8Idx`) on `Mixed_Torti_Latero`, exhibiting agreeing feasible activations with weighted ambiguity `≥ 2400 mN·m` (`2.40 N·m`) on index 18 (`SemispinalisCervicis_L`).
7. `DytBoNT.laterocollis_k2_exact_minimax_emg_optimality_thm` — Two-sided minimax bracket `[2060, 2080] mN·m` (`[2.06, 2.08] N·m`) for `k ≤ 2` EMG subsets of `emgSafeIdx` (`24` candidate pools; all `276` pairs and smaller subsets) on `R_Laterocollis_Shoulder` (attained `≤ 2080 mN·m` by `latOpt2Idx = [3, 10]`), strictly beating the greedy `k = 2` witness (`latGreedy2Idx = [21, 23]`, `≥ 2480 mN·m`) and the illustrative 4-pool comparator witness (`latClin4Idx = [3, 11, 21, 27]`, `≥ 2330 mN·m`).
8. `DytBoNT.torticollis_k3_beats_all8_superficial_emg_thm` — Three-pool EMG panel `tortiOpt3Idx = [12, 14, 26]` on `R_Torticollis` (`≤ 750 mN·m` across all 28 pools) strictly outperforming all 8 superficial pools simultaneously (`sup8Idx`, `≥ 1420 mN·m` on index 14, `ScalenusMedPost_L`).
9. `DytBoNT.certified_safe_bont_allocations_four_phenotypes_thm` — Existence of feasible sparse rational virtual-weakening allocations satisfying `CertifiedSafeBoNT` (per-muscle `0 ≤ w_i ≤ 7/10`, sparsity `≤ 4`, total dose `≤ 1500`, anterior exposure `≤ 400`, `Flex_20deg` caput/collis extensor reserves `≥ 75%`, and exact 5-posture static equilibrium) with `L1Residual` upper bounds `≤ 5700` (`Retrocollis`), `≤ 5425` (`Anterocollis`), `≤ 2020` (`R_Torticollis`), and `≤ 4450 mN·m` (`Mixed_Torti_Latero`); certifies feasibility and residual bounds, not MILP global optimality.
10. `DytBoNT.unsafe_bont_failure_witnesses_and_pareto_wall_thm` — Benchmark constraint-violation witnesses when safety guards are omitted (`Retrocollis`: `Flex_20deg` collis extensor reserve `< 53%`, omitting sparsity/equilibrium guards; `Anterocollis`: anterior exposure `≥ 1970` in `0.1 U` units with sparsity `≤ 4` and dose `≤ 1500`, omitting equilibrium guards), plus the universal LP-duality `Anterocollis` anterior-exposure Pareto wall proving `L1Residual ≥ 5422 mN·m` (implying relief `≤ 578/6000 < 9.64%` against baseline `6000 mN·m`) for every `w ∈ [0, 7/10]^28` with `dotQ dysCost10 w ≤ 400`, regardless of dose budget or sparsity.

## Build & Verification

```bash
lake --wfail build Solution
```

All `9/9` `.lean` files (`Challenge.lean`, `Solution.lean`, `DytBoNT.lean`, and `DytBoNT/{Certs,Data,Defs,Farkas,Theorems,Verify}.lean`), `LICENSE`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` are `100%` SHA-256 byte-identical to audited RC6, verified across four kernel runs (`lake`, `leanchecker --fresh`, `nanoda_bin`, `con-ron --verified --jobs=2`) and local `lake comparator`.
