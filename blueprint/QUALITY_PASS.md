# Quality pass (Tau Ceti filters)

Final pass (2026-12-23) on the finished formalization, with the criteria Q1–Q6 of `GUIDE_quality.md`, in three parts: Sections 3 and 4 (M01–M06), Section 5 (M07, M08, M10–M13) and
unique continuation (M09). The files in `CarlesonLS/BL` had their own pass in MR2956935, and were not reviewed again.

## Mechanical checks on the final tree
* `scripts/lbuild CarlesonLS CLSChallenge CLSSolution`: success; the only warnings are the 12 intended `sorry`s of `CLSChallenge`.
* `#lint in CarlesonLS` (14 linters): 916 declarations plus 580 generated ones, no error.
* Axioms of all the 1496 constants of the project modules: `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: the 49 constants of `CLSChallenge.lean` are equal to those of the project. `lake comparator`: see `comparator/last_run.log`.
* `workers/NatBinders.lean` on the comparator list: the only natural numbers are the number of families in Theorem 4.6 and the dimension in `weylConstant`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `CarlesonLS/`. 45 files, about 19200 lines, of which 9300 are the vendored files of `BL/`.
* `scripts/check_statements.py` was used at every merge. In this pass only private and auxiliary lemmas changed.
* Not run: `linter.flexible`.

## Q1–Q6
* **Q1, library duplicates: changed.** `LinearMap.trace` in place of a trace in coordinates, `TauCeti.deriv_deriv_nonpos_of_isLocalMax`, `Real.one_add_pow_mul_norm_fourier_le`, the lemmas `notMem_tsupport` for the gradient and the Laplacian.
  `joined_of_riemannianEDist_lt_top` for the connectedness of `M`, and the change of variables with the Jacobian. The search was by name and keyword.
* **Q2, project duplicates: changed.** One copy of the facts on flat functions (`ZeroSet`), of the connectedness of `M` (`AdaptedChart`), of the bounds of the trace (`UniqueContinuation/Data`). Also of the integrals over cylinders (`SubMean`), of the continuity of the charts (`AdaptedChart`) and of the lower bound of the volume (`Sufficiency`). Kept: `Extension.lean` has private copies of the Fourier expansion
  and of Parseval's identity, because those of `BL` need `BorelSpace M` and the statements here only `OpensMeasurableSpace M`.
* **Q3, hypotheses and imports: changed.** Unused hypotheses and instances removed (`0 ≤ s` and `s ≤ 1` in the identities of the frequency function, smoothness in `gradNorm_eq`). Imports were read, not checked with a tool. The referee rv3 (F8) lists hypotheses
  of the main theorems that are not necessary (`m ≥ 1`, measurability of `A_L`); they were kept, because they are in the paper.
* **Q4, proofs: changed.** No proof has more than 100 lines. Before, 17 had. No argument was replaced by another one, and no `maxHeartbeats` is needed.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included. The auxiliary lemmas of M09 are in the namespace `CLS.UniqueContinuation`.
* **Q6, blueprint: changed.** M02–M14 end with "Implementation notes". The plans above them are the original ones and may name helpers that were not used.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name.

| Name | File | Statement |
|---|---|---|
| `eventually_eq_zero_of_isFlatAt` | UniqueContinuation | strong unique continuation for `div(A∇u) + Vu = 0`, `A` smooth, by the frequency function |
| `isFlatAt_iff_iteratedFDeriv_eq_zero` | ZeroSet | a smooth function is `O(|y-x|^n)` for every `n` iff all its derivatives vanish at `x` |
| `ae_isFlatAt` | ZeroSet | a smooth function vanishes to infinite order at almost every zero |
| `volume_zeros_eq_zero` | ZeroSet | the zeros of a real analytic function `≠ 0` in a connected open set are a null set |
| `nonempty_adaptedChart` | AdaptedChart | coordinates at `p` with the Euclidean metric at `p` and distances distorted by a factor `2` |
| `exists_isCutoffAt` | Cutoff | cut-offs of balls of radius `ρ ≤ 1` with `|∇η| ≤ C/ρ`, `|Δη| ≤ C/ρ²`, uniformly in the centre |
| `mgradient_eq_zero_of_isLocalMax` (p) | GradientEstimate | the gradient vanishes at a local maximum |
| `exists_bounds_of_chart` (p) | Cutoff | bounds of the derivatives in a chart give bounds of `∇f` and `Δf` |
| `lintegral_setLIntegral_dist_lt_le` (p) | Carleson | Tonelli, when the balls of radius `r` have measure at most `b` |
| `exists_norm_fourier_le`, `exists_cos_representation` (p) | Necessity | decay of the Fourier transform of a `C^k` function with compact support; cosine transform of an even one |
| `hasDerivAt_max_zero_pow`, `integral_vdiv_eq_zero`, `vdiv_smul` | UniqueContinuation/Weights | derivative of `max(t,0)^k`; divergence theorem for differentiable fields with compact support |
| `harmonicOnNhd_of_tendsto` | HarmonicLimit | limits of solutions of `div(A^n∇H_n) = 0`, `A^n → 1`, are harmonic |
| `integral_mul_fderiv_of_tsupport_subset` (p) | HarmonicLimit | integration by parts in an open set, one function with compact support in it |
| `exists_le_smul_volume` | ZeroSet | `ν(B(a,s)) ≤ C s^m` for all balls gives `ν ≤ C' · volume` |
| `BlowUp.exists_tendstoUniformlyOn_subseq` | BlowUp/Tools | Arzelà–Ascoli for sequences with a local Lipschitz bound |
| `integral_average_ball_le`, `exists_measureReal_abs_le_le` (p) | Sufficiency | averages over balls; if `{g = 0}` is null, `{|g| ≤ η}` has small measure for small `η` |
