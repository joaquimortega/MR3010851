# Formalization of Ortega-Cerdà and Pridhnani, *Carleson measures and Logvinenko–Sereda sets on compact manifolds* (2013)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, B. Pridhnani, *Carleson measures and Logvinenko–Sereda sets on compact manifolds*, Forum Math. **25** (2013), 151–172. [doi:10.1515/form.2011.110](https://doi.org/10.1515/form.2011.110). MR3010851.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `M` be a compact Riemannian manifold of dimension `m` and let `E_L` be the space spanned by the eigenfunctions of the Laplacian with eigenvalue `-λ`, `λ ≤ L`. The paper characterizes the sequences of measures `μ_L` with `∫|f|²dμ_L ≤ C∫|f|²dV` for `f ∈ E_L` (Carleson measures), and the sequences of
sets `A_L` with `∫_M|f|²dV ≤ C∫_{A_L}|f|²dV` (Logvinenko–Sereda sets), with constants that do not depend on `L`. Both conditions are geometric, at the scale `1/√L`.

## What is proved

All the numbered results of the paper, except the classical Theorems 5.1 and 5.2, which are only quoted there, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. What the paper quotes and uses is proved too, in the form that is needed: the asymptotics of the kernel (with the error `o(L^{m/2})`), the gradient estimate of Schoen and Yau for the harmonic extensions, the submean value inequality, the decay of the Riesz kernels (with a smaller exponent), and that the zeros of a real analytic function are a null set (in place of a theorem of Federer).

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 (= 5.6): Logvinenko–Sereda sets | `CLS.Final.theorem11` | `Final.lean` |
| Theorem 1.2, Theorem 4.2: Carleson measures | `CLS.Final.theorem12`, `CLS.Final.theorem42` | `Final.lean` |
| Lemma 4.4, Theorem 4.6 (Plancherel–Pólya) | `CLS.Final.lemma44`, `CLS.Final.theorem46` | `Final.lean` |
| Corollary 3.3, Proposition 3.4 (Bernstein inequalities) | `CLS.Final.corollary33`, `CLS.Final.proposition34` | `Final.lean` |
| Conjecture after (3.4): `‖∇f‖_∞ ≲ √L‖f‖_∞` on `E_L` | `CLS.Final.bernstein_sup` | `Final.lean` |
| `L²` Bernstein inequality of p. 157 | `CLS.integral_norm_mgradient_sq_le` | `SubMean.lean` |
| Proposition 5.7 | `CLS.Final.proposition57` | `Final.lean` |
| Zeros of `f ∈ E_L`, `f ≠ 0` (needed for Theorem 1.1, see below) | `CLS.Final.measure_zeros` | `Final.lean` |
| The Riemannian volume of p. 151 exists and is unique | `CLS.Final.existsUnique_isVolume` | `Final.lean` |
| Section 2, (2), (3) | `CLS.kernel_diag_asymptotic`, `CLS.Final.tendsto_finrank` | `Remarks.lean`, `Final.lean` |
| Proposition 3.1, (3.1), (3.3), Lemma 3.5 | `CLS.proposition31`, `CLS.exists_sq_le_cylinder`, `CLS.exists_energy_le`, `CLS.lemma35` | `Extension.lean`, `SubMean.lean`, `GradientEstimate.lean` |
| Remarks 4.3, 4.7 | `CLS.remark43`, `CLS.remark47` | `Carleson.lean` |
| (5.1), Proposition 5.8 | `CLS.exists_abs_rieszKernel_le`, `CLS.proposition58` | `Necessity.lean` |
| Lemma 5.9, Remark 5.10 (weak form, and Euclidean limit) | `CLS.lemma59`, `CLS.integral_mul_divForm_transpose_eq_zero_of_tendsto`, `CLS.harmonicOnNhd_of_tendsto` | `HarmonicLimit.lean` |
| Proposition 5.11, estimate (5.4) | `CLS.proposition511`, `CLS.exists_local_estimate` | `Sufficiency.lean`, `BlowUp.lean` |
| Remark 5.5 and the example after it (corrected), Remark 5.12 | `CLS.remark55`, `CLS.isRelativelyDense_compl_balls`, `CLS.remark512_integral`, `CLS.remark512_not_isRelativelyDense` | `Remarks.lean` |

**The main correction.** The proof of Proposition 5.11 uses tacitly that `L_n → ∞`. For bounded `L` the theorem contains a unique continuation statement: a nonzero function of `E_L` does not vanish on a set of positive measure. We prove it (`UniqueContinuation.lean`, `AdaptedChart.lean`) with a frequency function. Remark 5.5 and the example after it are false as they are printed. All the
corrections are in [`NOTEBOOK.md`](NOTEBOOK.md), and in the corrected paper [`fixed/carleson_ls_fixed.pdf`](fixed/carleson_ls_fixed.pdf).

Not proved: the inequality of Donnelly and Fefferman (Section 1), Hörmander's error terms `O(L^{(m-1)/2})` and the bound of `K_L` off the diagonal (Section 2), and the classical Theorems 5.1 and 5.2, which the paper only mentions; the theorem of Schoen and Yau for general manifolds, (5.1) with the exponent `N+1`, Federer's theorem, and the regularity of the limit in Remark 5.10 for a general limit metric, which are not needed.

## Statements

- `M` is a compact connected manifold without boundary of dimension `m ≥ 1`, with a smooth Riemannian metric and its distance. The paper has `m ≥ 2`.
- The final statements are in [`CarlesonLS/Final.lean`](CarlesonLS/Final.lean). They use only definitions of Mathlib and of this project: the Laplacian and the volume of p. 151 are written in coordinates in [`CarlesonLS/BL/Coordinates.lean`](CarlesonLS/BL/Coordinates.lean). `CarlesonLS/BL/Manifold/Bridge.lean` compares them with `laplaceBeltrami` and `riemannianVolume` of Tau Ceti, which are used in the proofs.
- `CLS.spectralSpace I M L` is `E_L`: the span of the smooth functions `u` with `Δu = -l u`, `0 ≤ l ≤ L`. No basis is chosen. `L ≥ 1` is a real parameter; `CLS.theorem56_on` has Theorem 5.6 for `L` in any subset of `[1, ∞)`.
- The definitions of the paper are in [`CarlesonLS/Defs.lean`](CarlesonLS/Defs.lean). The measures `μ_L` are arbitrary (also infinite) Borel measures. The sets `A_L` are measurable.
- The functions are real valued; `Remarks.lean` has the inequalities for complex values.
- The proofs work with the frequencies `√λ`: inside, `E_L` is `S.E (√L)` for a spectral system `S`.

## Repository

| Path | Content |
|---|---|
| `CarlesonLS/` | the formalization |
| `CarlesonLS/BL/` | files copied from the formalization of *Beurling–Landau's density on compact manifolds* by the same authors; see [`VENDORED.md`](VENDORED.md) |
| `CLSChallenge.lean`, `CLSSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per module |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2), final statements (rv3) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build CarlesonLS`: no errors, no warnings (Mathlib standard linter set), and `#lint` finds nothing.
- Axioms of all the 1496 constants of the project: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 12 theorems of `CarlesonLS/Final.lean` against `CLSChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).
- `blueprint/QUALITY_PASS.md` has the details, and a list of general lemmas that could go to a library.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it). The two commands work only with access to that library.

```sh
lake exe cache get
lake build CarlesonLS
```
