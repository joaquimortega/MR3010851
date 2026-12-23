/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.AdaptedChart
public import CarlesonLS.HarmonicLimit
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Tools for the blow-up argument

Rescaled coordinates in `ℝ^{m+1} = EuclideanSpace ℝ (ι ⊕ Unit)`, the equation of a rescaled
harmonic extension, the convergence of the rescaled coefficients and the Arzelà–Ascoli theorem.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace CLS.BlowUp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spatial part `x` of a point `X = (x, s)` of `ℝ^{m+1}`. -/
noncomputable def spatial : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ X (Sum.inl i)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The time part `s` of a point `X = (x, s)`. -/
noncomputable def time : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr ())

/-- The embedding `x ↦ (x, 0)`. -/
noncomputable def embed : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim x fun _ ↦ 0)
      map_add' := fun _ _ ↦ by ext (i | i) <;> simp
      map_smul' := fun _ _ ↦ by ext (i | i) <;> simp }

omit [DecidableEq ι] in
/-- The coordinates of the spatial part. -/
@[simp]
lemma spatial_apply (X : EuclideanSpace ℝ (ι ⊕ Unit)) (i : ι) : spatial X i = X (Sum.inl i) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The time part is the last coordinate. -/
@[simp]
lemma time_apply (X : EuclideanSpace ℝ (ι ⊕ Unit)) : time X = X (Sum.inr ()) := rfl

omit [DecidableEq ι] in
/-- The spatial coordinates of `(x, 0)` are those of `x`. -/
@[simp]
lemma embed_inl (x : EuclideanSpace ℝ ι) (i : ι) : embed x (Sum.inl i) = x i := rfl

omit [DecidableEq ι] in
/-- The time coordinate of `(x, 0)` vanishes. -/
@[simp]
lemma embed_inr (x : EuclideanSpace ℝ ι) (i : Unit) : embed x (Sum.inr i) = 0 := rfl

omit [DecidableEq ι] in
/-- The spatial part of `(x, 0)` is `x`. -/
lemma spatial_embed (x : EuclideanSpace ℝ ι) : spatial (embed x) = x := by
  ext i; simp

omit [DecidableEq ι] in
/-- Pythagoras' theorem for the decomposition `X = (x, s)`. -/
lemma norm_sq_split (X : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ‖X‖ ^ 2 = ‖spatial X‖ ^ 2 + ‖time X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp

omit [DecidableEq ι] in
/-- The spatial part is not longer than the vector. -/
lemma norm_spatial_le (X : EuclideanSpace ℝ (ι ⊕ Unit)) : ‖spatial X‖ ≤ ‖X‖ :=
  le_of_sq_le_sq (by rw [norm_sq_split X]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

omit [DecidableEq ι] in
/-- The time part is bounded by the norm. -/
lemma abs_time_le (X : EuclideanSpace ℝ (ι ⊕ Unit)) : |time X| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [norm_sq_split X]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

omit [DecidableEq ι] in
/-- The embedding `x ↦ (x, 0)` is an isometry. -/
lemma norm_embed (x : EuclideanSpace ℝ ι) : ‖embed x‖ = ‖x‖ := by
  have h := norm_sq_split (embed x)
  rw [spatial_embed, time_apply, embed_inr, norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h]; ring)

/-- The spatial part of a spatial basis vector. -/
lemma spatial_single_inl (i : ι) :
    spatial (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) = EuclideanSpace.single i 1 := by
  ext j; simp

/-- The time basis vector has no spatial part. -/
lemma spatial_single_inr :
    spatial (EuclideanSpace.single (Sum.inr ()) (1 : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit)) = 0 := by
  ext j; simp

omit [Fintype ι] in
/-- A spatial basis vector has no time part. -/
lemma time_single_inl (i : ι) : time (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) = 0 := by
  simp

omit [Fintype ι] in
/-- The time part of the time basis vector is `1`. -/
lemma time_single_inr :
    time (EuclideanSpace.single (Sum.inr ()) (1 : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit)) = 1 := by
  simp

/-- A point of the ball of radius `T`, rescaled by `ρ` and translated by `a`, has norm at most
`‖a‖ + ρ T`. -/
lemma norm_add_smul_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (a : V) {y : V}
    {ρ T : ℝ} (hρ : 0 ≤ ρ) (hy : ‖y‖ ≤ T) : ‖a + ρ • y‖ ≤ ‖a‖ + ρ * T := by
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left hy hρ

/-- The matrix `diag(A, J)` in the rescaled variables `y = a + ρ x`. -/
noncomputable def blockMatrix (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι → ℝ) (a : EuclideanSpace ℝ ι) (ρ : ℝ)
    (X : EuclideanSpace ℝ (ι ⊕ Unit)) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (A (a + ρ • spatial X)) 0 0 (Matrix.of fun _ _ ↦ J (a + ρ • spatial X))

/-- A combination `∑ b_i e^{λ_i ρ s} ψ_i(a + ρ x)`. -/
noncomputable def rescaled {κ : Type*} (F : Finset κ) (b lam : κ → ℝ)
    (ψ : κ → EuclideanSpace ℝ ι → ℝ) (a : EuclideanSpace ℝ ι) (ρ : ℝ)
    (X : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  ∑ k ∈ F, b k * Real.exp (lam k * ρ * time X) * ψ k (a + ρ • spatial X)

omit [DecidableEq ι] in
/-- The derivative of the rescaled variable `(x, s) ↦ a + ρ x`. -/
lemma hasFDerivAt_affine (a : EuclideanSpace ℝ ι) (ρ : ℝ) (X : EuclideanSpace ℝ (ι ⊕ Unit)) :
    HasFDerivAt (fun X ↦ a + ρ • spatial X) (ρ • spatial) X :=
  (spatial.hasFDerivAt.const_smul ρ).const_add a

omit [DecidableEq ι] in
/-- The rescaled variable `(x, s) ↦ a + ρ x` is smooth. -/
lemma contDiff_affine (a : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ContDiff ℝ ∞ (fun X : EuclideanSpace ℝ (ι ⊕ Unit) ↦ a + ρ • spatial X) := by
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- The derivative of `(x, s) ↦ e^{l s}`. -/
lemma hasFDerivAt_exp_time [Finite ι] (l : ℝ) (X : EuclideanSpace ℝ (ι ⊕ Unit)) :
    HasFDerivAt (fun X ↦ Real.exp (l * time X)) (Real.exp (l * time X) • (l • time)) X := by
  have := Fintype.ofFinite ι
  exact (time.hasFDerivAt.const_mul l).exp

omit [DecidableEq ι] in
/-- A combination `∑ b_i e^{λ_i ρ s} ψ_i(a + ρ x)` with smooth `ψ_i` is smooth. -/
lemma contDiffOn_rescaled {κ : Type*} (F : Finset κ) (b lam : κ → ℝ)
    {ψ : κ → EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)}
    (hψ : ∀ k, ContDiffOn ℝ ∞ (ψ k) U) (a : EuclideanSpace ℝ ι) (ρ : ℝ)
    {V : Set (EuclideanSpace ℝ (ι ⊕ Unit))} (hV : Set.MapsTo (fun X ↦ a + ρ • spatial X) V U) :
    ContDiffOn ℝ ∞ (rescaled F b lam ψ a ρ) V := by
  unfold rescaled
  refine ContDiffOn.sum fun k _ ↦ ContDiffOn.mul (ContDiff.contDiffOn ?_) ?_
  · fun_prop
  · exact (hψ k).comp (contDiff_affine a ρ).contDiffOn hV

section Equation

variable {κ : Type*} (F : Finset κ) (b lam : κ → ℝ) {ψ : κ → EuclideanSpace ℝ ι → ℝ}
  (a : EuclideanSpace ℝ ι) (ρ : ℝ) {X : EuclideanSpace ℝ (ι ⊕ Unit)}

omit [DecidableEq ι] in
/-- The derivative of a rescaled combination. -/
private lemma hasFDerivAt_rescaled (hψ : ∀ k, DifferentiableAt ℝ (ψ k) (a + ρ • spatial X)) :
    HasFDerivAt (rescaled F b lam ψ a ρ)
      (∑ k ∈ F, ((b k * Real.exp (lam k * ρ * time X)) •
          (fderiv ℝ (ψ k) (a + ρ • spatial X)).comp (ρ • spatial)
        + ψ k (a + ρ • spatial X) •
          (b k • (Real.exp (lam k * ρ * time X) • ((lam k * ρ) • time))))) X := by
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  exact ((hasFDerivAt_exp_time (lam k * ρ) X).const_mul (b k)).mul
    ((hψ k).hasFDerivAt.comp X (hasFDerivAt_affine a ρ X))

/-- The spatial partial derivatives of a rescaled combination. -/
private lemma fderiv_rescaled_single_inl
    (hψ : ∀ k, DifferentiableAt ℝ (ψ k) (a + ρ • spatial X)) (j : ι) :
    fderiv ℝ (rescaled F b lam ψ a ρ) X (EuclideanSpace.single (Sum.inl j) 1) =
      ∑ k ∈ F, b k * Real.exp (lam k * ρ * time X) * ρ *
        fderiv ℝ (ψ k) (a + ρ • spatial X) (EuclideanSpace.single j 1) := by
  rw [(hasFDerivAt_rescaled F b lam a ρ hψ).fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, spatial_single_inl,
    time_single_inl, map_smul, smul_eq_mul]
  ring

/-- The time derivative of a rescaled combination. -/
private lemma fderiv_rescaled_single_inr
    (hψ : ∀ k, DifferentiableAt ℝ (ψ k) (a + ρ • spatial X)) :
    fderiv ℝ (rescaled F b lam ψ a ρ) X (EuclideanSpace.single (Sum.inr ()) 1) =
      ∑ k ∈ F, b k * Real.exp (lam k * ρ * time X) * (lam k * ρ) * ψ k (a + ρ • spatial X) := by
  rw [(hasFDerivAt_rescaled F b lam a ρ hψ).fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, spatial_single_inr,
    time_single_inr, map_zero, smul_zero, smul_eq_mul]
  ring

/-- The `i`-th component `∑_j A_{ij} ∂_j u` of the flux of `u`. -/
private noncomputable def flux (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)

/-- A spatial component of the flux for `diag(A, J)` of a rescaled combination. -/
private lemma sum_blockMatrix_inl_mul (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι → ℝ) (hψ : ∀ k, DifferentiableAt ℝ (ψ k) (a + ρ • spatial X))
    (i : ι) :
    (∑ l, blockMatrix A J a ρ X (Sum.inl i) l *
        fderiv ℝ (rescaled F b lam ψ a ρ) X (EuclideanSpace.single l 1)) =
      ∑ k ∈ F, b k * ρ *
        (Real.exp (lam k * ρ * time X) * flux A (ψ k) i (a + ρ • spatial X)) := by
  rw [Fintype.sum_sum_type]
  simp only [blockMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [flux, Finset.mul_sum, fderiv_rescaled_single_inl F b lam a ρ hψ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The time component of the flux for `diag(A, J)` of a rescaled combination. -/
private lemma sum_blockMatrix_inr_mul (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι → ℝ) (hψ : ∀ k, DifferentiableAt ℝ (ψ k) (a + ρ • spatial X)) :
    (∑ l, blockMatrix A J a ρ X (Sum.inr ()) l *
        fderiv ℝ (rescaled F b lam ψ a ρ) X (EuclideanSpace.single l 1)) =
      ∑ k ∈ F, b k * (lam k * ρ) * (Real.exp (lam k * ρ * time X) *
        (J (a + ρ • spatial X) * ψ k (a + ρ • spatial X))) := by
  rw [Fintype.sum_sum_type]
  simp only [blockMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [fderiv_rescaled_single_inr F b lam a ρ hψ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The spatial derivative of the combination `∑ c_k e^{λ_k ρ s} v_k(a + ρ x)`. -/
private lemma fderiv_sum_exp_mul_comp_single_inl (c : κ → ℝ) {v : κ → EuclideanSpace ℝ ι → ℝ}
    (hv : ∀ k, DifferentiableAt ℝ (v k) (a + ρ • spatial X)) (i : ι) :
    fderiv ℝ (fun Y ↦ ∑ k ∈ F, c k * (Real.exp (lam k * ρ * time Y) * v k (a + ρ • spatial Y)))
        X (EuclideanSpace.single (Sum.inl i) 1) =
      ∑ k ∈ F, c k * ρ * Real.exp (lam k * ρ * time X) *
        fderiv ℝ (v k) (a + ρ • spatial X) (EuclideanSpace.single i 1) := by
  have h : HasFDerivAt
      (fun Y ↦ ∑ k ∈ F, c k * (Real.exp (lam k * ρ * time Y) * v k (a + ρ • spatial Y)))
      (∑ k ∈ F, c k • (Real.exp (lam k * ρ * time X) •
            (fderiv ℝ (v k) (a + ρ • spatial X)).comp (ρ • spatial)
          + v k (a + ρ • spatial X) •
            (Real.exp (lam k * ρ * time X) • ((lam k * ρ) • time)))) X := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasFDerivAt_exp_time (lam k * ρ) X).mul
      ((hv k).hasFDerivAt.comp X (hasFDerivAt_affine a ρ X))).const_mul _
  rw [h.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, spatial_single_inl,
    time_single_inl, map_smul, smul_eq_mul]
  ring

/-- The time derivative of the combination `∑ c_k e^{λ_k ρ s} v_k(a + ρ x)`. -/
private lemma fderiv_sum_exp_mul_comp_single_inr (c : κ → ℝ) {v : κ → EuclideanSpace ℝ ι → ℝ}
    (hv : ∀ k, DifferentiableAt ℝ (v k) (a + ρ • spatial X)) :
    fderiv ℝ (fun Y ↦ ∑ k ∈ F, c k * (Real.exp (lam k * ρ * time Y) * v k (a + ρ • spatial Y)))
        X (EuclideanSpace.single (Sum.inr ()) 1) =
      ∑ k ∈ F, c k * (lam k * ρ) * Real.exp (lam k * ρ * time X) * v k (a + ρ • spatial X) := by
  have h : HasFDerivAt
      (fun Y ↦ ∑ k ∈ F, c k * (Real.exp (lam k * ρ * time Y) * v k (a + ρ • spatial Y)))
      (∑ k ∈ F, c k • (Real.exp (lam k * ρ * time X) •
            (fderiv ℝ (v k) (a + ρ • spatial X)).comp (ρ • spatial)
          + v k (a + ρ • spatial X) •
            (Real.exp (lam k * ρ * time X) • ((lam k * ρ) • time)))) X := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasFDerivAt_exp_time (lam k * ρ) X).mul
      ((hv k).hasFDerivAt.comp X (hasFDerivAt_affine a ρ X))).const_mul _
  rw [h.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, spatial_single_inr,
    time_single_inr, map_zero, smul_zero, smul_eq_mul]
  ring

end Equation

/-- The equation of the rescaled harmonic extension: if `divForm A ψ_i = -λ_i² J ψ_i`, then
`divForm (diag(A, J)) (∑ b_i e^{λ_i ρ s} ψ_i(a + ρ x)) = 0`. -/
theorem divForm_rescaled {κ : Type*} (F : Finset κ) (b lam : κ → ℝ)
    {ψ : κ → EuclideanSpace ℝ ι → ℝ} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hψ : ∀ k, ContDiffOn ℝ ∞ (ψ k) U) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hJ : ContDiffOn ℝ ∞ J U)
    (heq : ∀ k, ∀ x ∈ U, divForm A (ψ k) x = -lam k ^ 2 * (J x * ψ k x))
    (a : EuclideanSpace ℝ ι) (ρ : ℝ) (X : EuclideanSpace ℝ (ι ⊕ Unit))
    (hX : a + ρ • spatial X ∈ U) :
    divForm (blockMatrix A J a ρ) (rescaled F b lam ψ a ρ) X = 0 := by
  have hV : IsOpen ((fun Y ↦ a + ρ • spatial Y) ⁻¹' U) :=
    hU.preimage (contDiff_affine a ρ).continuous
  have hdψ (k : κ) (x) (hx : x ∈ U) : DifferentiableAt ℝ (ψ k) x :=
    ((hψ k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdW (k : κ) (i : ι) : DifferentiableAt ℝ (flux A (ψ k) i) (a + ρ • spatial X) := by
    refine ContDiffAt.differentiableAt (n := 1) ?_ (by simp)
    refine ContDiffAt.sum fun j _ ↦ ContDiffAt.mul ?_ ?_
    · exact ((hA i j).contDiffAt (hU.mem_nhds hX)).of_le (by exact_mod_cast le_top)
    · exact (((hψ k).contDiffAt (hU.mem_nhds hX)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).clm_apply contDiffAt_const
  have hdJ : DifferentiableAt ℝ J (a + ρ • spatial X) :=
    (hJ.contDiffAt (hU.mem_nhds hX)).differentiableAt (by simp)
  have hD (i : ι) : fderiv ℝ (fun Y ↦ ∑ l, blockMatrix A J a ρ Y (Sum.inl i) l *
        fderiv ℝ (rescaled F b lam ψ a ρ) Y (EuclideanSpace.single l 1)) X
        (EuclideanSpace.single (Sum.inl i) 1) =
      ∑ k ∈ F, b k * ρ * ρ * Real.exp (lam k * ρ * time X) *
        fderiv ℝ (flux A (ψ k) i) (a + ρ • spatial X) (EuclideanSpace.single i 1) := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hX) fun Y hY ↦
      sum_blockMatrix_inl_mul F b lam a ρ A J (fun k ↦ hdψ k _ hY) i)]
    exact fderiv_sum_exp_mul_comp_single_inl F lam a ρ (fun k ↦ b k * ρ) (fun k ↦ hdW k i) i
  have hD' : fderiv ℝ (fun Y ↦ ∑ l, blockMatrix A J a ρ Y (Sum.inr ()) l *
        fderiv ℝ (rescaled F b lam ψ a ρ) Y (EuclideanSpace.single l 1)) X
        (EuclideanSpace.single (Sum.inr ()) 1) =
      ∑ k ∈ F, b k * (lam k * ρ) * (lam k * ρ) * Real.exp (lam k * ρ * time X) *
        (J (a + ρ • spatial X) * ψ k (a + ρ • spatial X)) := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hX) fun Y hY ↦
      sum_blockMatrix_inr_mul F b lam a ρ A J (fun k ↦ hdψ k _ hY))]
    exact fderiv_sum_exp_mul_comp_single_inr F lam a ρ (fun k ↦ b k * (lam k * ρ))
      (v := fun k x ↦ J x * ψ k x) fun k ↦ hdJ.mul (hdψ k _ hX)
  have hsum : (∑ i : ι, ∑ k ∈ F, b k * ρ * ρ * Real.exp (lam k * ρ * time X) *
        fderiv ℝ (flux A (ψ k) i) (a + ρ • spatial X) (EuclideanSpace.single i 1)) =
      ∑ k ∈ F, -(b k * (lam k * ρ) * (lam k * ρ) * Real.exp (lam k * ρ * time X) *
        (J (a + ρ • spatial X) * ψ k (a + ρ • spatial X))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (∑ i : ι, fderiv ℝ (flux A (ψ k) i) (a + ρ • spatial X)
        (EuclideanSpace.single i 1)) =
        -lam k ^ 2 * (J (a + ρ • spatial X) * ψ k (a + ρ • spatial X)) := heq k _ hX
    rw [← Finset.mul_sum, h1]
    ring
  unfold divForm
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [Finset.sum_congr rfl fun i _ ↦ hD i, hD', hsum, Finset.sum_neg_distrib, neg_add_cancel]

omit [DecidableEq ι] in
/-- A smooth function in the rescaled variables `a_n + ρ_n x`, `a_n → 0`, `ρ_n → 0`, converges
uniformly to its value at `0`, and its derivative to `0`. -/
theorem tendstoUniformlyOn_rescaled_coeff {q : EuclideanSpace ℝ ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hq : ContDiffOn ℝ ∞ q (Metric.ball 0 R)) {a : ℕ → EuclideanSpace ℝ ι} {ρ : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ0 : ∀ n, 0 ≤ ρ n) (T : ℝ) :
    TendstoUniformlyOn (fun n (X : EuclideanSpace ℝ (ι ⊕ Unit)) ↦ q (a n + ρ n • spatial X))
        (fun _ ↦ q 0) atTop (Metric.ball 0 T) ∧
      TendstoUniformlyOn (fun n (X : EuclideanSpace ℝ (ι ⊕ Unit)) ↦
          fderiv ℝ (fun Y ↦ q (a n + ρ n • spatial Y)) X)
        (fun _ ↦ 0) atTop (Metric.ball 0 T) := by
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hs : Tendsto (fun n ↦ ‖a n‖ + ρ n * T) atTop (𝓝 0) := by
    simpa using ha.norm.add (hρ.mul_const T)
  have hbound (n : ℕ) (X : EuclideanSpace ℝ (ι ⊕ Unit)) (hX : X ∈ Metric.ball 0 T) :
      ‖a n + ρ n • spatial X‖ ≤ ‖a n‖ + ρ n * T :=
    norm_add_smul_le (a n) (hρ0 n) ((norm_spatial_le X).trans (mem_ball_zero_iff.1 hX).le)
  have hcq : ContinuousAt q 0 := hq.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0)
  have hcdq : ContinuousAt (fderiv ℝ q) 0 :=
    (hq.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds h0)
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨δ, hδ, hδq⟩ := Metric.continuousAt_iff.1 hcq η hη
    filter_upwards [hs.eventually_lt_const hδ] with n hn X hX
    rw [dist_comm]
    exact hδq (by rw [dist_zero_right]; exact (hbound n X hX).trans_lt hn)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    set K := ‖fderiv ℝ q 0‖ + 1 with hK
    have : 0 < K := by positivity
    obtain ⟨δ, hδ, hδq⟩ := Metric.continuousAt_iff.1 hcdq 1 one_pos
    set P : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ ι := spatial
    have hlim : Tendsto (fun n ↦ ρ n * (K * ‖P‖)) atTop (𝓝 0) := by
      simpa using hρ.mul_const (K * ‖P‖)
    filter_upwards [hs.eventually_lt_const (lt_min hδ hR), hlim.eventually_lt_const hη]
      with n hn hn' X hX
    have hz : ‖a n + ρ n • P X‖ < min δ R := (hbound n X hX).trans_lt hn
    have hzR : a n + ρ n • P X ∈ Metric.ball 0 R :=
      mem_ball_zero_iff.2 (hz.trans_le (min_le_right _ _))
    have hd : HasFDerivAt (fun Y ↦ q (a n + ρ n • P Y))
        ((fderiv ℝ q (a n + ρ n • P X)).comp (ρ n • P)) X := by
      refine HasFDerivAt.comp X ?_ (hasFDerivAt_affine (a n) (ρ n) X)
      exact ((hq.contDiffAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : ‖fderiv ℝ q (a n + ρ n • P X)‖ ≤ K := by
      have h2 := hδq (x := a n + ρ n • P X)
        (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at h2
      have h3 := norm_le_norm_add_norm_sub' (fderiv ℝ q (a n + ρ n • P X)) (fderiv ℝ q 0)
      rw [hK]
      linarith
    rw [dist_zero_left, hd.fderiv]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    rw [norm_smul, Real.norm_of_nonneg (hρ0 n)]
    refine lt_of_le_of_lt ?_ hn'
    calc ‖fderiv ℝ q (a n + ρ n • P X)‖ * (ρ n * ‖P‖) ≤ K * (ρ n * ‖P‖) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hρ0 n) (norm_nonneg _))
      _ = ρ n * (K * ‖P‖) := by ring

/-- **Arzelà–Ascoli**: a uniformly bounded sequence of functions that are uniformly Lipschitz at
small scales on a compact set has a uniformly convergent subsequence. -/
theorem exists_tendstoUniformlyOn_subseq {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {G : ℕ → X → ℝ} {B L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hB : ∀ n, ∀ x ∈ K, |G n x| ≤ B)
    (hlip : ∀ n, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ → |G n x - G n y| ≤ L * dist x y) :
    ∃ (G₀ : X → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ ContinuousOn G₀ K ∧
      TendstoUniformlyOn (fun n ↦ G (σ n)) G₀ atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont (n : ℕ) : Continuous fun x : K ↦ G n x := by
    refine Metric.continuous_iff.2 fun y η hη ↦ ⟨min δ (η / (L + 1)), lt_min hδ (by positivity),
      fun x hx ↦ ?_⟩
    have h1 := hlip n x x.property y y.property (hx.le.trans (min_le_left _ _))
    rw [Real.dist_eq]
    refine h1.trans_lt ?_
    have h2 : dist (x : X) y < η / (L + 1) := hx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ dist (x : X) y := dist_nonneg
    nlinarith
  set g : ℕ → BoundedContinuousFunction K ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ G n x, hcont n⟩
  have hcpt : IsCompact (closure (Set.range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc _ ?_ ?_
    · rintro f x ⟨n, rfl⟩
      exact abs_le.1 (hB n x x.property)
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro η hη
      refine ⟨min δ (η / (L + 1)), lt_min hδ (by positivity), fun x hx ↦ ?_⟩
      rintro ⟨_, n, rfl⟩
      have h1 := hlip n x₀ x₀.property x x.property
        (by rw [dist_comm]; exact hx.le.trans (min_le_left _ _))
      change dist (G n x₀) (G n x) < η
      rw [Real.dist_eq]
      refine h1.trans_lt ?_
      have h2 : dist x x₀ < η / (L + 1) := hx.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity), Subtype.dist_eq, dist_comm] at h2
      have h3 : 0 ≤ dist (x₀ : X) x := dist_nonneg
      nlinarith
  obtain ⟨g₀, -, σ, hσ, hlim⟩ := hcpt.tendsto_subseq (x := g)
    fun n ↦ subset_closure (Set.mem_range_self n)
  refine ⟨fun x ↦ if hx : x ∈ K then g₀ ⟨x, hx⟩ else 0, σ, hσ, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact g₀.continuous.congr fun x ↦ by simp
  · rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hlim
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    intro u hu
    filter_upwards [hlim u hu] with n hn x
    have h1 : (if hx : (x : X) ∈ K then g₀ ⟨x, hx⟩ else 0) = g₀ x := by simp
    rw [Function.comp_apply, h1]
    exact hn x

end CLS.BlowUp
