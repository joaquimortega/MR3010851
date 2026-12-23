# rv3 — final statements against the printed paper

Reviewed at `3a673d0`: `CLSChallenge.lean`, the statements of the results in the table of `README.md`, `README.md`, `comparator/README.md`, `NOTEBOOK.md`. Source: the printed paper (all pages).
Method: reading. No Lean was run (the comparator had the lock). By script: the 12 statements of `CLSChallenge.lean` are textually those of `CarlesonLS/Final.lean`, its definitions are those of `Defs.lean`, `BL/Defs.lean`, `BL/Coordinates.lean`, and every Lean name in the README exists in the file given there.
That the proofs are complete was not rechecked: I only looked at `scratch/axioms.log` (1384 constants, the three axioms) and searched for `sorry` (none in `CarlesonLS/`). The comparator run was not finished.

**Result: no blocker. No finding against a Lean statement above minor. Two majors, both in the documentation (F1, F2).**

## 1. Definitions of `CLSChallenge.lean`

| Definition | Verdict |
|---|---|
| `coordVector`, `metricMatrix`, `density` | Correct. The inner product is that of `RiemannianBundle`, not one of `E`. With `I.Boundaryless` the target of the chart is open, so `mfderiv` and `fderiv` are true derivatives there; the Gram matrix is positive definite, so `⁻¹` is not the junk inverse. |
| `laplacian` | The formula of p. 151, in the chart at `x`, evaluated at its centre. For smooth `f` all the derivatives exist. Used only for smooth functions. |
| `IsVolume` | Correct: `∫⁻` of `|g|^{1/2}` for the Lebesgue measure of the same basis `finBasis`. It fixes `μ` on the measurable subsets of each chart domain, and countably many cover `M`: existence and uniqueness are `existsUnique_isVolume`. Not vacuous. In dimension 0 it is the counting measure of the points. |
| `gradNorm` | `(g^{ij}∂_if∂_jf)^{1/2}`, correct; the radicand is `≥ 0`. |
| `spectralSpace` | The `E_L` of p. 152 (`λ ≤ L`, constants included). Finite dimensional and of dimension `≥ 1` for `L ≥ 0`, `M ≠ ∅`, so `finrank` and the divisions by `k_L` are not junk. |
| `IsCarleson`, `BallCondition` | `∫⁻` on the left, so infinite measures are treated correctly. The right sides are finite and `≥ 0`, so `ENNReal.ofReal` loses nothing. |
| `IsLogvinenkoSereda` | Bochner integrals of continuous functions on a compact space with a finite measure: no junk. |
| `IsRelativelyDense` | Definition 5.4. The balls have positive finite volume. If the quotient were `0/0 = 0` the condition would fail, so there is no loophole. |
| `TriangularFamily`, `IsFiniteUnionSeparated`, `PlancherelPolya` | Definition 4.5 and (4.2). One `ε` for the `N` colours is equivalent to one for each. `m_L → ∞` dropped, repeated points allowed (NOTEBOOK B.6, B.12). |
| `weylConstant` | `σ_m/(2π)^m` with the `σ_m` of p. 154. For `m = 0` it is `0` (junk), excluded by `hm`. |

The type class hypotheses are those of a compact Riemannian manifold with its Riemannian distance. `MetricSpace` and `IsRiemannianManifold` make the Riemannian distance finite, so `M` is connected.

## 2. The 12 theorems

| Theorem | Verdict |
|---|---|
| `existsUnique_isVolume` | True. The distance is not used, correctly omitted. |
| `theorem11` (1.1 = 5.6) | Faithful, true for all `L ≥ 1`. |
| `theorem12` (1.2) | Faithful. |
| `theorem42` (4.2) | Faithful. |
| `lemma44` (4.4) | Faithful; for each `c ∈ (0,1)`, which contains the printed "there exists `c`". No volume needed. |
| `theorem46` (4.6) | Faithful; `N` does not depend on `L`. |
| `proposition34` (3.4) | Faithful; `C` before `L`, `f`, `z`. |
| `corollary33` (3.3) | Faithful; `l = 0` included and true. |
| `bernstein_sup` | The conjecture of p. 157, faithful. |
| `proposition57` (5.7) | Faithful; `R₀`, `C₁` depend on `ε` only, chosen before `ξ`, `L`. |
| `tendsto_finrank` ((3) of Section 2) | True, with `o(L^{m/2})` as said. `hm` is necessary here. |
| `measure_zeros` | True. It needs `M` connected, and `IsRiemannianManifold` is kept: correct. |

Unnecessary hypotheses (harmless, F8).

## 3. The other results of the table

| Result | Verdict |
|---|---|
| `kernel_diag_asymptotic` | Faithful with `o`, uniform in `z`. |
| `proposition31` | (3.2) with the printed constants, for every spectral system. |
| `exists_sq_le_cylinder` (3.1), `lemma35` | Faithful; `Λ = √L`, exponents `m+1`, `m+3` correct; every `r > 0`. |
| `exists_energy_le` (3.3) | Only for the extensions `∑ a_iφ_ie^{s_it}`, at the centre of a cylinder. Correct, and it is what is used; not the theorem of Schoen and Yau of p. 156 (F1). |
| `remark43`, `remark47` | Faithful. The normalized kernels are divided by a norm that is not 0. |
| `exists_abs_rieszKernel_le` (5.1) | Exponent `j ≤ N-4` in place of `N+1`; said in the README. |
| `proposition58`, `proposition511` | Faithful. |
| `lemma59` | Faithful, a little more general (no uniform bounds). |
| `integral_mul_divForm_transpose_eq_zero_of_tendsto` (5.10) | True, but weaker than the remark: see F1. |
| `exists_local_estimate` (5.4) | True, for `L` large and `D` of radius `64r`; said. |
| `remark55`, `isRelativelyDense_compl_balls` | Correct versions of false statements. `s ≤ diam M` is enough. |
| `remark512_integral`, `remark512_not_isRelativelyDense` | Correct (`q = 1, 2` in the paper). That `az^n+bz̄^n` are the eigenfunctions of `𝕊¹` is not in the statement. |
| `theorem56_on`, `IsLogvinenkoSereda.complex`, `IsCarleson.complex` | Correct. |

**Remark 5.5 and the example are false as printed: confirmed.** Remark 5.5: `A_L = ∅` for `L < L₀`, `A_L = M` for `L ≥ L₀`. Example: take `s > 10 diam M`, one point for `1 ≤ L < L₀`, and for `L ≥ L₀`, `L₀` large, families with separation `s/√L` and `m_L → ∞`. This satisfies Definition 4.5, and `A_1 = ∅`.
**A.1 (bounded `L`) confirmed**, with the example given there.

## 4. Findings

### Major (documentation)

**F1. README, "All the numbered results of the paper, with complete proofs".** Not true as written, and the README contradicts it later: Theorems 5.1 and 5.2 are numbered and not proved. Also not proved, and not in the list of what is not proved:
 * Remark 5.10 in full: the Lean theorem says that the limit is a *weak* solution for the limit matrix. The paper says that it is harmonic for the limit metric; that is proved only for the Euclidean limit (`harmonicOnNhd_of_tendsto`).
 * the theorem of Schoen and Yau for general manifolds; (5.1) with the exponent `N+1`;
 * Federer's Theorem 3.4.8. The paper quotes it and uses it in Step 5, so "What the paper quotes and uses is proved too" is not exact either. The proof uses only that the zero set is null.

*Fix.* First sentence: "All the numbered results of the paper, except the classical Theorems 5.1 and 5.2, which are only quoted there, with complete proofs: …". Then "What the paper quotes and uses is proved too, in the form that is needed: … , and that the zeros of a real analytic function are a null set (in place of Federer's theorem)." Table: "Remark 5.10 (weak form, and Euclidean limit)" with `CLS.harmonicOnNhd_of_tendsto` added.
Last paragraph: "Not proved: the inequality of Donnelly and Fefferman (Section 1), Hörmander's error terms `O(L^{(m-1)/2})` and the bound of `K_L` off the diagonal (Section 2), and the classical Theorems 5.1 and 5.2, which the paper only mentions; the theorem of Schoen and Yau for general manifolds, (5.1) with the exponent `N+1`, Federer's theorem, and the regularity of the limit in Remark 5.10 for a general limit metric, which are not needed."

**F2. NOTEBOOK A.6 (Proposition 3.1) reports a mistake that is not in the paper.** The page has only the inequality of the integrals, `∫_{I_r}e^{2√λ_i t}dt ≤ ∫_{I_r}e^{2√L t}dt`, and this is true: with `x = √(λ_i/L) ∈ [0,1]` the left side is `sinh(2rx)/(x√L)`, increasing in `x`. The pointwise bound, false for `t < 0`, is not written there. (3.2) follows, since `sinh(2r) ≤ 2re^{2r}`. (rv0, finding 6, had the computation and still called it an error.)
*Fix.* Delete A.6 and add to B: "*Proposition 3.1, p. 156.* `∫_{I_r}e^{2√λ_i t}dt ≤ ∫_{I_r}e^{2√L t}dt` is true because `I_r` is symmetric and `sinh(ax)/x` is increasing; it is not true for the integrands when `t<0`. More simply, `e^{-2r}≤e^{2√λ_i t}≤e^{2r}` gives (3.2)." Update the reference A.6 in Part D. In `fixed/` the new text is correct and can stay as a simplification, but the reasons of corrections 7 and 8 must be changed.

### Minor

**F3. `comparator/README.md`, the command with parts fails.** `run_comparator.sh` adds the prefix `CLS.`, and the names in `config.json` are `CLS.Final.…`; `theorem11` stops at the `assert` (checked with the same test in Python). *Fix:* `scripts/run_comparator.sh Final.theorem11 Final.theorem12,Final.theorem42`.

**F4. `CLSChallenge.lean`, docstring of `BL.PlancherelPolya`:** "The upper inequality (5) of Theorem 3" is the numbering of the other paper (MR2956935); here it is (4.2) of Theorem 4.6. *Fix* in `BL/Defs.lean`, and generate again: "The inequality (4.2) of Theorem 4.6 (in MR2956935, the upper inequality (5) of Theorem 3): …".

**F5. NOTEBOOK A.11** is in the list of mistakes, but in (1) of p. 154 the paper writes "uniformly" only for (2). *Fix:* move it to B, "the constant in (1) depends on `z`, `w`; it is uniform for `d(z,w) ≥ δ`".

**F6. NOTEBOOK A.4**, "`s` can be as large as we want": only if the generations with more than one point allow it. *Fix:* "If there is only one point for small `L`, the separation constant `s` can be larger than `10 diam(M)`, and `B(z,s/(10√L))` can be all of `M`."

**F7. NOTEBOOK B.12**, "The radii of Section 3 are arbitrary, not smaller than the injectivity radius" can be read as a lower bound. *Fix:* "The radii of Section 3 are arbitrary; they need not be smaller than the injectivity radius."

**F8. Hypotheses that are not needed.** `hm` in all the theorems of `Final` except `tendsto_finrank` (for `m = 0`, `M` is a point and they are trivial); `hA` in `theorem11` (`V.restrict A` and `V(A ∩ B)` do not change if `A` is replaced by `toMeasurable V A`); `hc1` in `lemma44`; `hL` in `measure_zeros` (`E_L = 0` for `L < 0`). They exclude nothing that is in the paper. *Fix:* none necessary. I would not touch the frozen statements for this.

**F9. README, small additions.** (a) `existsUnique_isVolume` is one of the 12 theorems of the comparator and is not in the table. (b) The `L²` Bernstein inequality of p. 157 is proved (`CLS.integral_norm_mgradient_sq_le`, `SubMean.lean`) and not mentioned. (c) "Building": AnalysisToolkit is private, so the two commands work only for people with access to it; say it.

**F10. Old references in docstrings of the vendored files.** `BL/Coordinates.lean`: "The main theorems are stated with these definitions in `CarlesonLS.BL.Final`", a file that does not exist here. *Fix:* "`CarlesonLS.Final`".

**F11. `comparator/last_run.log`** is described in `comparator/README.md` and is not in the repository yet. *Fix:* commit it when the run is finished and correct.

## 5. Claims checked and correct
README: "no hypothesis taken from the literature" (the statements of `Final` have none; those for `S` have `S.IsLaplace I`, and such an `S` exists by `BL.exists_isLaplace`), the versions and commits of "Building", the description of the statements, the main correction. `comparator/README.md`, except F3 and F11. NOTEBOOK: A.1–A.3, A.5, A.7–A.10, B.1–B.11, C and D against the pages cited.

## 6. Answer of the coordinator
F1–F7, F9 and F10 applied. F2: the referee is right, the erratum was withdrawn (now B.13) and the printed formula restored in `fixed/`. F8: no change. F11: the log of the last run is committed with the final version.
