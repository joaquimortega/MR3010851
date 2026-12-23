/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import CarlesonLS.BL.Manifold.Localized

/-!
# The harmonic extension (Section 3)

For a finite combination `f = ∑ a_i φ_i` of eigenfunctions `Δ φ_i = -s_i² φ_i` the function
`h(z, t) = ∑ a_i φ_i(z) e^{s_i t}` is harmonic in `M × ℝ` and `h(z, 0) = f(z)`. Proposition 3.1
compares the norms of `f` and `h`.

The frequency `s_i` is the square root of the eigenvalue. In this file and in the next ones the
bound of the frequencies is `Λ = √L`, so that `S.E Λ` is the space `E_L` of the paper.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

section System

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {μ : Measure M}

/-- The function `h(z, t) = ∑_{i ∈ F} a_i φ_i(z) e^{s_i t}`. The first argument is `t`. -/
noncomputable def ext (S : BL.SpectralSystem M μ) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    ℝ :=
  ∑ i ∈ F, a i * Real.exp (S.lam i * t) * S.φ i z

/-- The harmonic extension of `f ∈ E_L`, `Λ = √L`. -/
noncomputable def harmonicExt (S : BL.SpectralSystem M μ) (Λ : ℝ) (f : M → ℝ) : ℝ → M → ℝ :=
  ext S (S.idx Λ) (S.coef f)

variable (S : BL.SpectralSystem M μ)

/-- Orthonormality: the integral of a combination of the `φ_j` against `φ_i`. -/
private theorem integral_sum_mul_φ [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ]
    (s : Finset S.ι) (c : S.ι → ℝ) (i : S.ι) :
    ∫ x, (∑ j ∈ s, c j * S.φ j x) * S.φ i x ∂μ = if i ∈ s then c i else 0 := by
  have e : ∀ x, (∑ j ∈ s, c j * S.φ j x) * S.φ i x = ∑ j ∈ s, c j * (S.φ j x * S.φ i x) :=
    fun x ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ ↦ (BL.integrable_of_continuous_compact
    (f := fun x ↦ S.φ j x * S.φ i x) ((S.continuous_φ j).mul (S.continuous_φ i))).const_mul _]
  simp only [integral_const_mul, S.integral_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- Parseval's identity for a finite combination of the `φ_j`. -/
private theorem integral_sum_sq [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ]
    (s : Finset S.ι) (c : S.ι → ℝ) :
    ∫ x, (∑ j ∈ s, c j * S.φ j x) ^ 2 ∂μ = ∑ i ∈ s, c i ^ 2 := by
  have hc : Continuous fun x ↦ ∑ j ∈ s, c j * S.φ j x :=
    continuous_finsetSum _ fun j _ ↦ (S.continuous_φ j).const_smul (c j)
  have e : ∀ x, (∑ j ∈ s, c j * S.φ j x) ^ 2 =
      ∑ i ∈ s, c i * ((∑ j ∈ s, c j * S.φ j x) * S.φ i x) := fun x ↦ by
    rw [sq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ (BL.integrable_of_continuous_compact
    (f := fun x ↦ (∑ j ∈ s, c j * S.φ j x) * S.φ i x) (hc.mul (S.continuous_φ i))).const_mul _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul, integral_sum_mul_φ S, ite_eq_left hi, sq]

/-- A function of `E_L` is the sum of its Fourier series. -/
private theorem eq_sum_coef' [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] {L : ℝ}
    {f : M → ℝ} (hf : f ∈ S.E L) : f = fun z ↦ ∑ i ∈ S.idx L, S.coef f i * S.φ i z := by
  have hE : S.E L = Submodule.span ℝ (Set.range fun i : S.idx L ↦ S.φ i) := by
    rw [BL.SpectralSystem.E, Set.image_eq_range]
    congr 1
    ext g
    simp [BL.SpectralSystem.idx]
  rw [hE, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨d, hd⟩ := hf
  classical
  let c : S.ι → ℝ := fun i ↦ if h : i ∈ S.idx L then d ⟨i, h⟩ else 0
  have e : f = fun z ↦ ∑ i ∈ S.idx L, c i * S.φ i z := by
    funext z
    rw [← hd, Finset.sum_apply, ← Finset.sum_coe_sort (S.idx L)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show c i = d i from dite_eq_left i.property]; rfl
  have hcoef : ∀ i ∈ S.idx L, S.coef (μ := μ) f i = c i := fun i hi ↦ by
    rw [BL.SpectralSystem.coef, e, integral_sum_mul_φ S, ite_eq_left hi]
  refine e.trans (funext fun z ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [hcoef i hi]

/-- `h(z, 0) = f(z)`. -/
theorem harmonicExt_zero [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] {Λ : ℝ}
    {f : M → ℝ} (hf : f ∈ S.E Λ) (z : M) : harmonicExt S Λ f 0 z = f z := by
  conv_rhs => rw [eq_sum_coef' S hf]
  simp [harmonicExt, ext]

/-- The extension is continuous on `ℝ × M`. -/
theorem continuous_ext (F : Finset S.ι) (a : S.ι → ℝ) :
    Continuous fun p : ℝ × M ↦ ext S F a p.1 p.2 := by
  unfold ext
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have := S.continuous_φ i
  fun_prop

/-- `∂h/∂t` is a function of the same form, with coefficients `s_i a_i`. -/
theorem hasDerivAt_ext (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦ ext S F a t z) (ext S F (fun i ↦ S.lam i * a i) t z) t := by
  unfold ext
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h := ((((hasDerivAt_id t).const_mul (S.lam i)).exp).const_mul (a i)).mul_const (S.φ i z)
  simp only [id_eq, mul_one] at h
  exact h.congr_deriv (by ring)

/-- **Proposition 3.1**, (3.2):
`2r e^{-2r} ‖f‖² ≤ √L ‖h‖²_{L²(M × I_r)} ≤ 2r e^{2r} ‖f‖²`, `I_r = (-r/√L, r/√L)`. -/
theorem proposition31 [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] {Λ r : ℝ}
    (hΛ : 0 < Λ) (hr : 0 < r) {f : M → ℝ} (hf : f ∈ S.E Λ) :
    2 * r * Real.exp (-2 * r) * ∫ x, f x ^ 2 ∂μ ≤
      Λ * ∫ t in Set.Ioo (-(r / Λ)) (r / Λ), ∫ x, harmonicExt S Λ f t x ^ 2 ∂μ ∧
    Λ * ∫ t in Set.Ioo (-(r / Λ)) (r / Λ), ∫ x, harmonicExt S Λ f t x ^ 2 ∂μ ≤
      2 * r * Real.exp (2 * r) * ∫ x, f x ^ 2 ∂μ := by
  set N : ℝ := ∑ i ∈ S.idx Λ, S.coef f i ^ 2 with hN
  have hf2 : ∫ x, f x ^ 2 ∂μ = N := by
    conv_lhs => rw [eq_sum_coef' S hf]
    exact integral_sum_sq S _ _
  set g : ℝ → ℝ := fun t ↦ ∑ i ∈ S.idx Λ, (S.coef f i * Real.exp (S.lam i * t)) ^ 2 with hg
  have hgt : ∀ t, ∫ x, harmonicExt S Λ f t x ^ 2 ∂μ = g t := fun t ↦
    integral_sum_sq S _ _
  have hbound : ∀ t ∈ Set.Ioo (-(r / Λ)) (r / Λ),
      Real.exp (-2 * r) * N ≤ g t ∧ g t ≤ Real.exp (2 * r) * N := by
    intro t ht
    have hi : ∀ i ∈ S.idx Λ, |S.lam i * t| ≤ r := fun i hi ↦ by
      have h1 : S.lam i ≤ Λ := by simpa [BL.SpectralSystem.idx] using hi
      rw [abs_mul, abs_of_nonneg (S.lam_nonneg i)]
      calc S.lam i * |t| ≤ Λ * (r / Λ) :=
            mul_le_mul h1 (abs_lt.2 ht).le (abs_nonneg t) hΛ.le
        _ = r := by field_simp
    have hsq : ∀ i, (S.coef f i * Real.exp (S.lam i * t)) ^ 2 =
        Real.exp (2 * (S.lam i * t)) * S.coef f i ^ 2 := fun i ↦ by
      rw [mul_pow, mul_comm, ← Real.exp_natCast_mul]
      norm_num
    rw [hN, Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun i h ↦ ?_ <;> rw [hsq i] <;>
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _) <;>
      linarith [(abs_le.1 (hi i h)).1, (abs_le.1 (hi i h)).2]
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hgi : IntegrableOn g (Set.Ioo (-(r / Λ)) (r / Λ)) :=
    hgc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hrΛ : 0 < r / Λ := div_pos hr hΛ
  have hvol : volume.real (Set.Ioo (-(r / Λ)) (r / Λ)) = 2 * (r / Λ) := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hc : ∀ c : ℝ, Λ * ∫ _ in Set.Ioo (-(r / Λ)) (r / Λ), c * N = 2 * r * c * N := fun c ↦ by
    rw [setIntegral_const, hvol, smul_eq_mul]
    field_simp
  have hci : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c * N) (Set.Ioo (-(r / Λ)) (r / Λ)) := fun c ↦
    integrableOn_const (by simp)
  simp only [hgt, hf2]
  rw [← hc, ← hc]
  exact ⟨mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hci _) hgi measurableSet_Ioo fun t ht ↦ (hbound t ht).1) hΛ.le,
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hgi (hci _) measurableSet_Ioo fun t ht ↦ (hbound t ht).2) hΛ.le⟩

end System

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The extension is smooth on `M` for each `t`. -/
theorem contMDiff_ext (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (ext S F a t) :=
  ContMDiff.sum fun i _ ↦ contMDiff_const.mul (h.contMDiff i)

/-- The extension is harmonic: `Δ_M h + ∂²h/∂t² = 0` (use `hasDerivAt_ext` twice). -/
theorem laplaceBeltrami_ext (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    laplaceBeltrami I (ext S F a t) z = -ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z := by
  have e : ext S F a t = fun z ↦ ∑ i ∈ F, (a i * Real.exp (S.lam i * t)) * S.φ i z := rfl
  rw [e, h.laplaceBeltrami_sum_mul, ext, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end CLS
