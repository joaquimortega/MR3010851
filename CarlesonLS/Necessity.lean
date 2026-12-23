/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import CarlesonLS.BL.Manifold.Localized
public import CarlesonLS.BL.Estimates

/-!
# The Riesz kernels and Proposition 5.7

The Riesz kernel of index `N` is `S_L^N(z, ξ) = ∑ (1 - λ_i/L)^N φ_i(z) φ_i(ξ)`. The paper quotes the
estimate (5.1), with the decay `(1 + √L d(z, ξ))^{-(N+1)}`. Here it is proved with a smaller
exponent `j`, `j + 4 ≤ N`; this is enough, because `N` is chosen large. With them we construct
functions of `E_L` that are concentrated in a ball of radius `R₀/√L`, and prove that the
Logvinenko–Sereda sequences are relatively dense (Proposition 5.8).

## Implementation notes

* The paper's exponent `N + 1` in (5.1) is replaced by `j ≤ N - 4`; only large `N` is needed.
* The integral of `f²` outside the ball is bounded with `exists_integral_decay_le` instead of the
  distribution function.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The multiplier `(1 - x²)_+^N` of the Riesz kernel, as a function of the frequency `x`. -/
noncomputable def rieszMultiplier (N : ℕ) (x : ℝ) : ℝ := max (1 - x ^ 2) 0 ^ N

/-- The derivative of `y ↦ max(y, 0)^{n+2}`. -/
private theorem hasDerivAt_max_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ (n + 2)) (((n : ℝ) + 2) * max x 0 ^ (n + 1)) x := by
  have key : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (fun y : ℝ ↦ max y 0 ^ (n + 2)) (((n : ℝ) + 2) * max y 0 ^ (n + 1)) y := by
    intro y hy
    rcases hy.lt_or_gt with hy | hy
    · have : (fun z : ℝ ↦ max z 0 ^ (n + 2)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds hy] with z hz
        rw [max_eq_right hz.le, zero_pow (Nat.succ_ne_zero _)]
      rw [max_eq_right hy.le, zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this
    · have : (fun z : ℝ ↦ max z 0 ^ (n + 2)) =ᶠ[𝓝 y] fun z ↦ z ^ (n + 2) := by
        filter_upwards [lt_mem_nhds hy] with z hz
        rw [max_eq_left hz.le]
      rw [max_eq_left hy.le]
      have h := (hasDerivAt_pow (n + 2) y).congr_of_eventuallyEq this
      push_cast at h
      exact h
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_of_hasDerivAt_of_ne key (by fun_prop) (by fun_prop)
  · exact key x hx

/-- `y ↦ max(y, 0)^{n+1}` is of class `C^n`. -/
private theorem contDiff_max_pow (n : ℕ) : ContDiff ℝ n (fun y : ℝ ↦ max y 0 ^ (n + 1)) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_max_pow n x).differentiableAt, by simp, ?_⟩
    have e : deriv (fun y : ℝ ↦ max y 0 ^ (n + 1 + 1)) =
        fun y ↦ ((n : ℝ) + 2) * max y 0 ^ (n + 1) :=
      funext fun x ↦ (hasDerivAt_max_pow n x).deriv
    rw [e]
    exact contDiff_const.mul ih

/-- The Fourier transform of a compactly supported function of class `C^k` is `O(|x|^{-k})`. -/
private theorem exists_norm_fourier_le {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖FourierTransform.fourier f x‖ ≤ C / (1 + |2 * Real.pi * x|) ^ k := by
  have hint : ∀ n ≤ k, Integrable (iteratedDeriv n f) := by
    intro n hn
    refine (hf.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      ?_
    rw [iteratedDeriv_eq_iterate]
    clear hn
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv
  set D : ℝ := (∫ v, ‖f v‖) + ((2 * Real.pi) ^ k)⁻¹ * ∫ v, ‖iteratedDeriv k f v‖
  have : 0 ≤ D := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  refine ⟨(4 * Real.pi) ^ k * D + 1, by positivity, fun x ↦ ?_⟩
  have h1 : (1 + |x| ^ k) * ‖FourierTransform.fourier f x‖ ≤ D :=
    Real.one_add_pow_mul_norm_fourier_le hf hint x
  have h2 : (1 + |x|) ^ k ≤ 2 ^ k * (1 + |x| ^ k) := by
    have h3 := add_pow_le zero_le_one (abs_nonneg x) k
    rw [one_pow] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)) (by positivity))
  have h4 : (1 + |2 * Real.pi * x|) ^ k ≤ (4 * Real.pi) ^ k * (1 + |x| ^ k) := by
    have h5 : 1 + |2 * Real.pi * x| ≤ 2 * Real.pi * (1 + |x|) := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_one_add]
      linarith [Real.pi_gt_three]
    refine (pow_le_pow_left₀ (by positivity) h5 k).trans ?_
    rw [mul_pow, show (4 : ℝ) * Real.pi = 2 * Real.pi * 2 by ring, mul_pow (2 * Real.pi) 2,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc ‖FourierTransform.fourier f x‖ * (1 + |2 * Real.pi * x|) ^ k
      ≤ ‖FourierTransform.fourier f x‖ * ((4 * Real.pi) ^ k * (1 + |x| ^ k)) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = (4 * Real.pi) ^ k * ((1 + |x| ^ k) * ‖FourierTransform.fourier f x‖) := by ring
    _ ≤ (4 * Real.pi) ^ k * D := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (4 * Real.pi) ^ k * D + 1 := le_add_of_nonneg_right zero_le_one

/-- The Fourier transform of an even real function is its cosine transform. -/
private theorem fourier_ofReal_eq_integral_cos {G : ℝ → ℝ} (hint : Integrable G)
    (heven : ∀ t, G (-t) = G t) (ξ : ℝ) :
    FourierTransform.fourier (fun t ↦ (G t : ℂ)) ξ =
      ((∫ s, G s * Real.cos (s * (2 * Real.pi * ξ)) : ℝ) : ℂ) := by
  set F : ℝ → ℂ := FourierTransform.fourier (fun t ↦ (G t : ℂ)) with hF
  have hFe : ∀ ξ : ℝ, F ξ = ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * G v := by
    intro ξ
    rw [hF, Real.fourier_real_eq_integral_exp_smul]
    rfl
  have hFint : ∀ ξ : ℝ,
      Integrable (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * G v) := by
    intro ξ
    refine (hint.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hre : ∀ x : ℝ, ∫ t, G t * Real.cos (t * x) = (F (x / (2 * Real.pi))).re := by
    intro x
    rw [hFe, ← RCLike.re_to_complex, ← integral_re (hFint _)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    have : -2 * Real.pi * v * (x / (2 * Real.pi)) = -(v * x) := by
      field_simp
    rw [this, Real.cos_neg, mul_comm]
  have e : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by field_simp
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, hre, e]
  · rw [Complex.ofReal_im, hFe, ← RCLike.im_to_complex, ← integral_im (hFint _)]
    have him : ∀ v : ℝ,
        (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (G v : ℂ)).im
          = Real.sin (-2 * Real.pi * v * ξ) * G v := by
      intro v
      rw [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    simp only [RCLike.im_to_complex, him]
    have h1 := integral_neg_eq_self
      (fun v : ℝ ↦ Real.sin (-2 * Real.pi * v * ξ) * G v) volume
    have h2 : ∀ v : ℝ, Real.sin (-2 * Real.pi * -v * ξ) * G (-v)
        = -(Real.sin (-2 * Real.pi * v * ξ) * G v) := by
      intro v
      rw [heven, show -2 * Real.pi * -v * ξ = -(-2 * Real.pi * v * ξ) by ring, Real.sin_neg,
        neg_mul]
    simp only [h2, integral_neg] at h1
    linarith

/-- An even function of class `C^k`, `k ≥ 2`, with compact support, is the cosine transform of a
continuous function that decays like `|t|^{-k}`. -/
private theorem exists_cos_representation {G : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hG : ContDiff ℝ k G) (hc : HasCompactSupport G) (heven : ∀ t, G (-t) = G t) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∃ C : ℝ, 0 < C ∧ ∀ t, |g t| ≤ C / (1 + |t|) ^ k) ∧
      ∀ x, G x = ∫ t, g t * Real.cos (t * x) := by
  set f : ℝ → ℂ := fun t ↦ (G t : ℂ)
  have hfc : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
  have hfs : ContDiff ℝ k f := Complex.ofRealCLM.contDiff.comp hG
  have hint : Integrable G := hG.continuous.integrable_of_hasCompactSupport hc
  have hfi : Integrable f := hint.ofReal
  set F : ℝ → ℂ := FourierTransform.fourier f
  have hpi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hFr : ∀ ξ : ℝ, F ξ = ((∫ s, G s * Real.cos (s * (2 * Real.pi * ξ)) : ℝ) : ℂ) :=
    fourier_ofReal_eq_integral_cos hint heven
  set T : ℝ → ℝ := fun t ↦ ∫ s, G s * Real.cos (s * t)
  have hTF : ∀ t, T t = (F (t / (2 * Real.pi))).re := fun t ↦ by
    rw [hFr, Complex.ofReal_re, mul_div_cancel₀ t hpi0.ne']
  have hFcont : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hfi
  obtain ⟨C, hC, hdec⟩ := exists_norm_fourier_le hfs hfc
  have hTdec : ∀ t, |T t| ≤ C / (1 + |t|) ^ k := by
    intro t
    have e : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    have := hdec (t / (2 * Real.pi))
    rw [e] at this
    rw [hTF]
    exact (Complex.abs_re_le_norm _).trans this
  have hFi : Integrable F := by
    refine Integrable.mono' (g := fun x ↦ C * (1 + x ^ 2)⁻¹)
      (integrable_inv_one_add_sq.const_mul C) hFcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hdec x).trans ?_)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC.le
    have h1 : |x| ≤ |2 * Real.pi * x| := by
      rw [abs_mul, abs_of_pos hpi0]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    calc 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      _ ≤ (1 + |2 * Real.pi * x|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (1 + |2 * Real.pi * x|) ^ k :=
        pow_le_pow_right₀ (by linarith [abs_nonneg (2 * Real.pi * x)]) hk
  refine ⟨fun t ↦ (2 * Real.pi)⁻¹ * T t, ?_, ?_, fun x ↦ ?_⟩
  · simp only [hTF]
    exact continuous_const.mul
      (Complex.continuous_re.comp (hFcont.comp (continuous_id.div_const _)))
  · have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    refine ⟨(2 * Real.pi)⁻¹ * C, mul_pos hp hC, fun t ↦ ?_⟩
    rw [abs_mul, abs_of_pos hp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hTdec t) hp.le
  · have h1 : (G x : ℂ)
        = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * F ξ := by
      have hinv : FourierTransform.fourierInv F = f :=
        hfs.continuous.fourierInv_fourier_eq hfi hFi
      have : f x = (G x : ℂ) := rfl
      rw [← this, ← hinv, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 3
      push_cast
      ring
    have hFi' : Integrable
        (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * F ξ) := by
      refine hFi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : G x = ∫ ξ : ℝ, T (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ξ * x) := by
      have := congrArg Complex.re h1
      rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hFi'] at this
      rw [this]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [hFr, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
      rw [mul_comm]
    rw [h2, Measure.integral_comp_mul_left (fun t ↦ T t * Real.cos (t * x)) (2 * Real.pi),
      abs_of_pos (inv_pos.2 hpi0), smul_eq_mul, ← integral_const_mul]
    simp only [mul_assoc]

/-- The Riesz multiplier vanishes outside `[-1, 1]`. -/
private theorem rieszMultiplier_eq_zero {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : 1 ≤ |x|) :
    rieszMultiplier N x = 0 := by
  have : 1 - x ^ 2 ≤ 0 := by
    have := one_le_sq_iff_one_le_abs x |>.2 hx
    linarith
  rw [rieszMultiplier, max_eq_right this, zero_pow hN]

/-- The Riesz multiplier has a Fourier representation with tails of order `T^{-j}`, `j + 4 ≤ N`. -/
theorem hasFourierTail_rieszMultiplier {N j : ℕ} (h : j + 4 ≤ N) :
    BL.HasFourierTail (rieszMultiplier N) j := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨η, Φ, hΦ⟩ := BL.exists_isLocalizer
  set G : ℝ → ℝ := fun x ↦ rieszMultiplier (k + 1) x / Φ x ^ 2 with hG
  have hz : ∀ x : ℝ, 1 ≤ |x| → rieszMultiplier (k + 1) x = 0 := fun x hx ↦
    rieszMultiplier_eq_zero (Nat.succ_ne_zero k) hx
  have hGz : ∀ x, 1 ≤ |x| → G x = 0 := fun x hx ↦ by simp only [hG, hz x hx, zero_div]
  have hHs : ContDiff ℝ k (rieszMultiplier (k + 1)) :=
    (contDiff_max_pow k).comp (contDiff_const.sub (contDiff_id.pow 2))
  have hGs : ContDiff ℝ k G := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    rcases le_or_gt |x| 1 with hx | hx
    · exact hHs.contDiffAt.div ((hΦ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)).pow 2)
        (pow_ne_zero _ (hΦ.pos x hx).ne')
    · have : G =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
        exact hGz y (le_of_lt hy)
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ hGz x ?_
    by_contra hlt
    exact hx (abs_le.1 (not_le.1 hlt).le)
  have hGe : ∀ x, G (-x) = G x := fun x ↦ by simp only [hG, rieszMultiplier, neg_sq, hΦ.even]
  obtain ⟨g, hgc, ⟨C, hC, hg⟩, hrep⟩ := exists_cos_representation (k := k) (by omega) hGs hGc hGe
  refine BL.hasFourierTail_of_decay hΦ hgc hC (fun t ↦ (hg t).trans
    (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)))) fun x ↦ ?_
  rw [← hrep]
  rcases le_or_gt |x| 1 with hx | hx
  · have := (hΦ.pos x hx).ne'
    simp only [hG]
    field_simp
  · rw [hz x hx.le, hGz x hx.le, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The Riesz kernel `S_L^N(z, ξ)`, `Λ = √L`. -/
noncomputable def rieszKernel (S : BL.SpectralSystem M (riemannianVolume I M)) (N : ℕ) (Λ : ℝ)
    (z ξ : M) : ℝ :=
  S.kernel (rieszMultiplier N) Λ z ξ

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The Riesz kernel is `∑ (1 - λ_i/L)^N φ_i(z) φ_i(ξ)`, with `λ_i = s_i²` and `L = Λ²`. -/
theorem rieszKernel_eq (S : BL.SpectralSystem M (riemannianVolume I M)) (N : ℕ) {Λ : ℝ}
    (hΛ : 0 < Λ) (z ξ : M) :
    rieszKernel S N Λ z ξ =
      ∑ i ∈ S.idx Λ, (1 - S.lam i ^ 2 / Λ ^ 2) ^ N * S.φ i z * S.φ i ξ := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : (S.lam i / Λ) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (S.lam_nonneg i) hΛ.le) ((div_le_one hΛ).2 (S.mem_idx.1 hi))
  rw [rieszMultiplier, max_eq_left (by linarith), div_pow]

omit [Nonempty M] in
/-- The estimate (5.1) with a smaller exponent. -/
theorem exists_abs_rieszKernel_le (h : S.IsLaplace I) {N j : ℕ} (hN : j + 4 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ z ξ : M,
      |rieszKernel S N Λ z ξ| ≤ C * Λ ^ finrank ℝ E / (1 + Λ * dist z ξ) ^ j := by
  obtain ⟨c, hc, hprop⟩ := h.exists_hasPropagation
  exact BL.SpectralSystem.kernel_decay_of_hasFourierTail hc h.complete hprop (h.hasSupBound)
    (fun x hx ↦ rieszMultiplier_eq_zero (by omega) hx) (hasFourierTail_rieszMultiplier hN)

/-- `c L^{m/2} ≤ ‖S_L^N(·, ξ)‖² ≤ C L^{m/2}`. -/
theorem exists_integral_rieszKernel_sq_bounds (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ ξ : M,
      c * Λ ^ finrank ℝ E ≤ ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M ∧
      ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M ≤ C * Λ ^ finrank ℝ E := by
  have hl := h.isLocalized hm
  obtain ⟨c, C, hc, hC, hd⟩ := hl.exists_diag_bounds
  obtain ⟨c₁, hc₁, hpos⟩ := hl.diag_pos
  set m := finrank ℝ E
  have hsqrt : (0 : ℝ) < √2 := by positivity
  have hsqrt1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  set c₂ : ℝ := min (c / √2 ^ m) (c₁ / √2 ^ m)
  have hc₂0 : 0 < c₂ := lt_min (by positivity) (by positivity)
  refine ⟨(1 / 4) ^ N * c₂, C, mul_pos (by positivity) hc₂0, hC, fun Λ hΛ ξ ↦ ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have e : ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M =
      ∑ i ∈ S.idx Λ, rieszMultiplier N (S.lam i / Λ) ^ 2 * S.φ i ξ * S.φ i ξ := by
    have : ∀ z, rieszKernel S N Λ z ξ = S.kernel (rieszMultiplier N) Λ ξ z :=
      fun z ↦ S.kernel_comm _ _ _ _
    simp only [this]
    exact S.integral_kernel_sq _ _ _
  rw [e]
  have h01 : ∀ x, 0 ≤ rieszMultiplier N x ∧ rieszMultiplier N x ≤ 1 := fun x ↦
    ⟨pow_nonneg (le_max_right _ _) _, pow_le_one₀ (le_max_right _ _)
      (max_le (by linarith [sq_nonneg x]) zero_le_one)⟩
  refine ⟨?_, ?_⟩
  · have hK : c₂ * Λ ^ m ≤ S.K (Λ / √2) ξ ξ := by
      rcases le_or_gt √2 Λ with h2 | h2
      · refine le_trans ?_ (hd (Λ / √2) ((one_le_div hsqrt).2 h2) ξ).1
        calc c₂ * Λ ^ m ≤ c / √2 ^ m * Λ ^ m :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hΛ0.le _)
          _ = c * (Λ / √2) ^ m := by
              rw [div_pow]
              ring
      · refine le_trans ?_ (hpos (Λ / √2) (by positivity) ξ)
        calc c₂ * Λ ^ m ≤ c₁ / √2 ^ m * √2 ^ m :=
              mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hΛ0.le h2.le _) (by positivity)
                (by positivity)
          _ = c₁ := div_mul_cancel₀ _ (by positivity)
    have hsub : S.idx (Λ / √2) ⊆ S.idx Λ := fun i hi ↦
      S.mem_idx.2 ((S.mem_idx.1 hi).trans (div_le_self hΛ0.le hsqrt1))
    calc (1 / 4) ^ N * c₂ * Λ ^ m = (1 / 4) ^ N * (c₂ * Λ ^ m) := by ring
      _ ≤ (1 / 4) ^ N * S.K (Λ / √2) ξ ξ := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = ∑ i ∈ S.idx (Λ / √2), (1 / 4) ^ N * (S.φ i ξ * S.φ i ξ) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S.idx (Λ / √2),
            rieszMultiplier N (S.lam i / Λ) ^ 2 * S.φ i ξ * S.φ i ξ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_assoc (rieszMultiplier N (S.lam i / Λ) ^ 2)]
          refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
          have h1 : S.lam i / Λ ≤ 1 / √2 := by
            rw [div_le_div_iff₀ hΛ0 hsqrt, one_mul]
            exact (le_div_iff₀ hsqrt).1 (S.mem_idx.1 hi)
          have h2 : (S.lam i / Λ) ^ 2 ≤ 1 / 2 := by
            have := pow_le_pow_left₀ (div_nonneg (S.lam_nonneg i) hΛ0.le) h1 2
            rwa [div_pow 1, one_pow, Real.sq_sqrt zero_le_two] at this
          have h3 : (1 / 2 : ℝ) ^ N ≤ rieszMultiplier N (S.lam i / Λ) :=
            pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith)) _
          calc (1 / 4 : ℝ) ^ N = ((1 / 2) ^ N) ^ 2 := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
            _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by
          rw [mul_assoc]
          exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hd Λ hΛ ξ).2
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_self_nonneg _) (pow_le_one₀ (h01 _).1 (h01 _).2)

/-- The concentrated functions of Proposition 5.7: the Riesz kernels of index `m + 5`,
`m = dim M`, divided by their norms, with their decay away from the centre. -/
private theorem exists_normalized_rieszKernel (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (ξ : M) (Λ : ℝ), 1 ≤ Λ → ∃ f ∈ S.E Λ,
      ∫ x, f x ^ 2 ∂riemannianVolume I M = 1 ∧
      ∀ z, f z ^ 2 ≤
        C₂ * (Λ ^ finrank ℝ E / (1 + Λ * dist z ξ) ^ (2 * (finrank ℝ E + 1))) := by
  set m := finrank ℝ E
  set j := m + 1
  set N := j + 4
  obtain ⟨C₃, hC₃, hdec⟩ := exists_abs_rieszKernel_le h (N := N) (j := j) le_rfl
  obtain ⟨c, _, hc, -, hbd⟩ := exists_integral_rieszKernel_sq_bounds h hm N
  refine ⟨C₃ ^ 2 / c, by positivity, fun ξ Λ hΛ ↦ ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  set I₂ : ℝ := ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M with hI₂
  have hI₂l : c * Λ ^ m ≤ I₂ := (hbd Λ hΛ ξ).1
  have hI₂0 : 0 < I₂ := lt_of_lt_of_le (by positivity) hI₂l
  set f : M → ℝ := fun z ↦ (√I₂)⁻¹ * rieszKernel S N Λ z ξ with hf
  have hfE : f ∈ S.E Λ := by
    have : f = (√I₂)⁻¹ • S.kernel (rieszMultiplier N) Λ ξ := by
      funext z
      simp only [hf, rieszKernel, Pi.smul_apply, smul_eq_mul, S.kernel_comm _ _ z ξ]
    rw [this]
    exact Submodule.smul_mem _ _ (S.kernel_mem_E _ _ _)
  have hfsq : ∀ z, f z ^ 2 = rieszKernel S N Λ z ξ ^ 2 / I₂ := fun z ↦ by
    rw [hf]
    simp only
    rw [mul_pow, inv_pow, Real.sq_sqrt hI₂0.le, inv_mul_eq_div]
  refine ⟨f, hfE, ?_, fun z ↦ ?_⟩
  · simp only [hfsq]
    rw [integral_div, ← hI₂, div_self hI₂0.ne']
  have : 0 < (1 + Λ * dist z ξ) ^ j :=
    pow_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hΛ0.le dist_nonneg)) _
  have h1 : rieszKernel S N Λ z ξ ^ 2 ≤ (C₃ * Λ ^ m / (1 + Λ * dist z ξ) ^ j) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdec Λ hΛ z ξ) 2
  rw [hfsq]
  refine (div_le_div₀ (sq_nonneg _) h1 (by positivity) hI₂l).trans_eq ?_
  rw [mul_comm 2 j, pow_mul]
  field_simp

/-- **Proposition 5.7.** For `ε > 0` there are `R₀` and `C₁` such that for all `ξ ∈ M` and `L ≥ 1`
there is `f ∈ E_L` with `‖f‖₂ = 1`, `∫_{M ∖ B(ξ, R₀/√L)} |f|² < ε`, and, for every measurable `A`,
`∫_A |f|² ≤ C₁ vol(A ∩ B(ξ, R₀/√L)) / vol(B(ξ, R₀/√L)) + ε`. The constants do not depend on `ξ`, `L`
and `f`. -/
theorem proposition57 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ C₁ : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ ∀ (ξ : M) (Λ : ℝ), 1 ≤ Λ → ∃ f ∈ S.E Λ,
      ∫ x, f x ^ 2 ∂riemannianVolume I M = 1 ∧
      ∫ x in (Metric.ball ξ (R₀ / Λ))ᶜ, f x ^ 2 ∂riemannianVolume I M < ε ∧
      ∀ A : Set M, MeasurableSet A → ∫ x in A, f x ^ 2 ∂riemannianVolume I M ≤
        C₁ * ((riemannianVolume I M).real (A ∩ Metric.ball ξ (R₀ / Λ)) /
          (riemannianVolume I M).real (Metric.ball ξ (R₀ / Λ))) + ε := by
  have hl := h.isLocalized hm
  set m := finrank ℝ E
  set j := m + 1
  obtain ⟨C₂, hC₂0, hf⟩ := exists_normalized_rieszKernel h hm
  obtain ⟨C₄, hC₄, htail⟩ := hl.exists_integral_decay_le (N := 2 * j) (by omega)
  obtain ⟨Cv, hCv, hvol⟩ := hl.exists_volume_le
  obtain ⟨cv, hcv, hlow⟩ := hl.exists_le_volume
  set R₀ : ℝ := C₂ * C₄ / ε + 1 with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨R₀, C₂ * Cv * R₀ ^ m, hR₀0, by positivity, fun ξ Λ hΛ ↦ ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨f, hfE, hf1, hfdec⟩ := hf ξ Λ hΛ
  have hfcont : Continuous fun z ↦ f z ^ 2 := (S.continuous_of_mem_E hfE).pow 2
  have hfint : Integrable (fun z ↦ f z ^ 2) (riemannianVolume I M) :=
    BL.integrable_of_continuous_compact hfcont
  have htailf : ∫ x in (Metric.ball ξ (R₀ / Λ))ᶜ, f x ^ 2 ∂riemannianVolume I M < ε := by
    have hset : (Metric.ball ξ (R₀ / Λ))ᶜ = {z | R₀ / Λ ≤ dist z ξ} := by
      ext z
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, Set.mem_ofPred_eq]
    have hgint : Integrable (fun z ↦ C₂ * (Λ ^ m / (1 + Λ * dist z ξ) ^ (2 * j)))
        (riemannianVolume I M) :=
      BL.integrable_of_continuous_compact (continuous_const.mul
        (BL.continuous_decay_dist hΛ0.le _ _ continuous_id continuous_const))
    have h1 : ∫ x in (Metric.ball ξ (R₀ / Λ))ᶜ, f x ^ 2 ∂riemannianVolume I M ≤
        C₂ * (C₄ / (1 + R₀) ^ (2 * j - m)) := by
      refine (setIntegral_mono hfint.integrableOn hgint.integrableOn hfdec).trans ?_
      rw [integral_const_mul, hset]
      exact mul_le_mul_of_nonneg_left (htail Λ hΛ R₀ hR₀0.le ξ) hC₂0.le
    have h2 : C₄ / (1 + R₀) ^ (2 * j - m) ≤ C₄ / (1 + R₀) :=
      div_le_div_of_nonneg_left hC₄.le (by positivity)
        (le_self_pow₀ (by linarith) (by omega))
    refine lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2 hC₂0.le)) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : ε * R₀ = C₂ * C₄ + ε := by
      rw [hR₀]
      field_simp
    linarith
  refine ⟨f, hfE, hf1, htailf, fun A _ ↦ ?_⟩
  set B := Metric.ball ξ (R₀ / Λ)
  have hVB : 0 < (riemannianVolume I M).real B := by
    have hr : 0 < min (R₀ / Λ) 1 := lt_min (div_pos hR₀0 hΛ0) one_pos
    refine lt_of_lt_of_le (mul_pos hcv (pow_pos hr m))
      ((hlow _ hr (min_le_right _ _) ξ).trans ?_)
    exact measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))
  have hsplit := integral_inter_add_sdiff (μ := riemannianVolume I M) (s := A)
    (t := B) (f := fun z ↦ f z ^ 2) measurableSet_ball hfint.integrableOn
  have hdiff : ∫ x in A \ B, f x ^ 2 ∂riemannianVolume I M ≤ ε := by
    refine le_trans ?_ htailf.le
    exact setIntegral_mono_set hfint.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hx.2)
  have hbound : ∀ z, f z ^ 2 ≤ C₂ * Λ ^ m := fun z ↦
    (hfdec z).trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hΛ0.le dist_nonneg)))) hC₂0.le)
  have hinter : ∫ x in A ∩ B, f x ^ 2 ∂riemannianVolume I M ≤
      C₂ * Λ ^ m * (riemannianVolume I M).real (A ∩ B) := by
    refine (setIntegral_mono hfint.integrableOn (integrable_const (C₂ * Λ ^ m)).integrableOn
      hbound).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hΛB : Λ ^ m * (riemannianVolume I M).real B ≤ Cv * R₀ ^ m := by
    refine (mul_le_mul_of_nonneg_left (hvol _ (div_pos hR₀0 hΛ0) ξ)
      (pow_nonneg hΛ0.le m)).trans_eq ?_
    rw [div_pow]
    field_simp
  have hmain : C₂ * Λ ^ m * (riemannianVolume I M).real (A ∩ B) ≤
      C₂ * Cv * R₀ ^ m *
        ((riemannianVolume I M).real (A ∩ B) / (riemannianVolume I M).real B) := by
    rw [mul_div_assoc', le_div_iff₀ hVB]
    calc C₂ * Λ ^ m * (riemannianVolume I M).real (A ∩ B) * (riemannianVolume I M).real B
        = C₂ * (Λ ^ m * (riemannianVolume I M).real B) *
            (riemannianVolume I M).real (A ∩ B) := by ring
      _ ≤ C₂ * (Cv * R₀ ^ m) * (riemannianVolume I M).real (A ∩ B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛB hC₂0.le)
            measureReal_nonneg
      _ = _ := by ring
  rw [← hsplit]
  exact add_le_add (hinter.trans hmain) hdiff

/-- **Proposition 5.8.** A Logvinenko–Sereda sequence is relatively dense. -/
theorem proposition58 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L))
    (hLS : IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A) :
    IsRelativelyDense (riemannianVolume I M) A := by
  obtain ⟨C, hC, hLS⟩ := hLS
  have hε : (0 : ℝ) < (2 * C)⁻¹ := by positivity
  obtain ⟨R₀, C₁, hR₀, hC₁, h57⟩ := proposition57 h hm hε
  refine ⟨R₀, hR₀, (2 * C * C₁)⁻¹, by positivity, fun L hL z ↦ ?_⟩
  have hΛ : 1 ≤ √L := Real.one_le_sqrt.2 hL
  obtain ⟨f, hfE, hf1, -, hfA⟩ := h57 z (√L) hΛ
  have h1 := hLS L hL f hfE
  rw [hf1] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hfA (A L) (hA L)) hC.le)
  set q := (riemannianVolume I M).real (A L ∩ Metric.ball z (R₀ / √L)) /
    (riemannianVolume I M).real (Metric.ball z (R₀ / √L))
  have h3 : C * (C₁ * q + (2 * C)⁻¹) = C * C₁ * q + 1 / 2 := by field_simp
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

end CLS
