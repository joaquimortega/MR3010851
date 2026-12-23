/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation.Data
public import CarlesonLS.HarmonicLimit
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The reduction to globally smooth coefficients

The coefficients and the solution are multiplied by a smooth cut-off function which is `1` near the
origin.
-/

@[expose] public section

open MeasureTheory Filter Metric Set Matrix
open scoped ContDiff Topology RealInnerProductSpace Gradient

namespace CLS.UniqueContinuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation:max "ℝ^" ι:max => EuclideanSpace ℝ ι

/-- A matrix as an operator of `ℝ^d` depends smoothly on its entries. -/
private lemma contDiffOn_toEuclideanCLM {A : ℝ^ι → Matrix ι ι ℝ} {S : Set ℝ^ι}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) S) :
    ContDiffOn ℝ ∞ (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (A x)) S := by
  have h : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (A x))
      = fun x ↦ ∑ i, ∑ j, A x i j • toEuclideanCLM (𝕜 := ℝ) (single i j (1 : ℝ)) := by
    funext x
    conv_lhs => rw [matrix_eq_sum_single (A x)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [h]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hA i j).smul contDiffOn_const

omit [DecidableEq ι] in
/-- A smooth function on a ball times a cut-off function is smooth. -/
private lemma contDiff_bump_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : ContDiffBump (0 : ℝ^ι)) {R : ℝ} (hR : χ.rOut < R) {f : ℝ^ι → F}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) : ContDiff ℝ ∞ fun x ↦ χ x • f x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ tsupport fun y ↦ χ y • f y
  swap
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)
  have h1 : x ∈ closedBall (0 : ℝ^ι) χ.rOut :=
    χ.tsupport_eq ▸ tsupport_smul_subset_left (⇑χ) f hx
  exact χ.contDiff.contDiffAt.smul
    (hf.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR h1)))

omit [DecidableEq ι] in
/-- A continuous function is bounded on the unit ball. -/
private lemma exists_norm_le_unit_ball {F : Type*} [SeminormedAddCommGroup F] {f : ℝ^ι → F}
    (hf : Continuous f) : ∃ B, 0 ≤ B ∧ ∀ x : ℝ^ι, ‖x‖ < 1 → ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^ι) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x hx ↦
    (hB x (mem_closedBall_zero_iff.2 hx.le)).trans (le_max_left _ _)⟩

/-- Globally smooth data satisfy the hypotheses of the reduced problem on a small ball. -/
private lemma exists_reduced_of_contDiff {M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι} {V u : ℝ^ι → ℝ}
    (hM : ContDiff ℝ ∞ M)
    (hV : Continuous V) (hu : ContDiff ℝ ∞ u) (hs : ∀ x v w, ⟪M x v, w⟫ = ⟪v, M x w⟫)
    (hM0 : M 0 = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (heq : ∀ x, ‖x‖ < ρ → vdiv (fun y ↦ M y (∇ u y)) x + V x * u x = 0) :
    ∃ r C, Reduced M V u r C := by
  have hg := contDiff_gradient hu
  obtain ⟨B₁, h10, h1⟩ := exists_norm_le_unit_ball (hM.continuous_fderiv (by simp))
  obtain ⟨B₂, h20, h2⟩ := exists_norm_le_unit_ball hV
  obtain ⟨B₃, h30, h3⟩ := exists_norm_le_unit_ball hu.continuous
  obtain ⟨B₄, h40, h4⟩ := exists_norm_le_unit_ball hg.continuous
  obtain ⟨B₅, h50, h5⟩ := exists_norm_le_unit_ball (hg.continuous_fderiv (by simp))
  set C := B₁ + B₂ + B₃ + B₄ + B₅
  have hC0 : 0 ≤ C := by positivity
  set r := min (min ρ 1) (1 / (2 * C + 2))
  have hr0 : 0 < r := lt_min (lt_min hρ one_pos) (by positivity)
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hCr : C * r ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hb : ∀ x : ℝ^ι, ‖x‖ < r → ‖x‖ < 1 := fun x hx ↦ hx.trans_le hr1
  have hDM : ∀ x : ℝ^ι, ‖x‖ < 1 → ‖fderiv ℝ M x‖ ≤ C := fun x hx ↦ (h1 x hx).trans (by linarith)
  refine ⟨r, C, ⟨hr0, hr1, hC0, hCr, hM, hV, hu, hs, hM0,
    fun x hx ↦ heq x (hx.trans_le hrρ), fun x hx ↦ ?_, fun x hx ↦ hDM x (hb x hx),
    fun x hx ↦ (h2 x (hb x hx)).trans (by linarith),
    fun x hx ↦ (h3 x (hb x hx)).trans (by linarith),
    fun x hx ↦ (h4 x (hb x hx)).trans (by linarith),
    fun x hx ↦ (h5 x (hb x hx)).trans (by linarith)⟩⟩
  have hmv := (convex_ball (0 : ℝ^ι) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := M)
    (fun y _ ↦ (hM.differentiable (by simp)) y)
    (fun y hy ↦ hDM y (mem_ball_zero_iff.1 hy)) (mem_ball_self one_pos)
    (mem_ball_zero_iff.2 (hb x hx))
  rwa [hM0, sub_zero] at hmv

/-- A local solution agrees near `0` with a solution of a reduced problem. -/
lemma exists_reduced {R : ℝ} (hR : 0 < R) {A : ℝ^ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (ball 0 R))
    (hAs : ∀ x ∈ ball (0 : ℝ^ι) R, (A x).IsSymm) (hA0 : A 0 = 1)
    {V : ℝ^ι → ℝ} (hV : ContDiffOn ℝ ∞ V (ball 0 R))
    {u : ℝ^ι → ℝ} (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (heq : ∀ x ∈ ball (0 : ℝ^ι) R, divForm A u x + V x * u x = 0) :
    ∃ (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (V' u' : ℝ^ι → ℝ) (r C : ℝ),
      Reduced M V' u' r C ∧ u' =ᶠ[𝓝 0] u := by
  let χ : ContDiffBump (0 : ℝ^ι) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχR : χ.rOut < R := half_lt_self hR
  set T : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι := fun x ↦ toEuclideanCLM (𝕜 := ℝ) (A x) with hT
  set M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι := fun x ↦ 1 + χ x • (T x - 1) with hMdef
  set V' : ℝ^ι → ℝ := fun x ↦ χ x • V x with hV'def
  set u' : ℝ^ι → ℝ := fun x ↦ χ x • u x with hu'def
  have hM : ContDiff ℝ ∞ M := contDiff_const.add
    (contDiff_bump_smul χ hχR ((contDiffOn_toEuclideanCLM hA).sub contDiffOn_const))
  have hV' : ContDiff ℝ ∞ V' := contDiff_bump_smul χ hχR hV
  have hu' : ContDiff ℝ ∞ u' := contDiff_bump_smul χ hχR hu
  have hχ1 : ∀ x : ℝ^ι, ‖x‖ < R / 4 → χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx.le)
  have hsym : ∀ x v w, ⟪M x v, w⟫ = ⟪v, M x w⟫ := by
    intro x v w
    by_cases hx : ‖x‖ < R
    · have hTs : ⟪T x v, w⟫ = ⟪v, T x w⟫ := by
        have h1 : (A x).IsHermitian := by
          rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
          exact hAs x (mem_ball_zero_iff.2 hx)
        exact isSymmetric_toEuclideanLin_iff.2 h1 v w
      simp only [hMdef, add_apply, one_apply_eq_self, smul_apply, sub_apply, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        inner_sub_right, hTs]
    · have h0 : χ x = 0 := by
        refine χ.zero_of_le_dist ?_
        rw [dist_zero_right]
        exact hχR.le.trans (not_lt.1 hx)
      simp [hMdef, h0]
  have hM0 : M 0 = 1 := by
    have h1 : T 0 = 1 := by simp only [hT, hA0, map_one]
    simp [hMdef, h1]
  have hnear : ∀ x : ℝ^ι, ‖x‖ < R / 4 → M =ᶠ[𝓝 x] T ∧ u' =ᶠ[𝓝 x] u := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, χ y = 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      exact hχ1 y (mem_ball_zero_iff.1 hy)
    constructor
    · filter_upwards [h1] with y hy
      simp [hMdef, hy]
    · filter_upwards [h1] with y hy
      simp [hu'def, hy]
  have heq' : ∀ x : ℝ^ι, ‖x‖ < R / 4 → vdiv (fun y ↦ M y (∇ u' y)) x + V' x * u' x = 0 := by
    intro x hx
    have hxR : x ∈ ball (0 : ℝ^ι) R := mem_ball_zero_iff.2 (by linarith)
    have hd : DifferentiableAt ℝ (fun y ↦ M y (∇ u' y)) x :=
      ((hM.differentiable (by simp)) x).clm_apply
        (((contDiff_gradient hu').differentiable (by simp)) x)
    have hdiv : vdiv (fun y ↦ M y (∇ u' y)) x = divForm A u x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt
      have hev : (fun y ↦ ∑ j, A y i j * fderiv ℝ u y (EuclideanSpace.single j 1))
          =ᶠ[𝓝 x] (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ M y (∇ u' y) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
        have hy' := hnear y (mem_ball_zero_iff.1 hy)
        have h2 : ∀ j, ∇ u' y j = fderiv ℝ u y (EuclideanSpace.single j 1) := fun j ↦ by
          rw [← hy'.2.fderiv_eq, ← inner_gradient_left, EuclideanSpace.inner_single_right]
          simp
        rw [Function.comp_apply, hy'.1.eq_of_nhds]
        simp [hT, mulVec, dotProduct, h2]
      rw [(hp.congr_of_eventuallyEq hev).fderiv]
      rfl
    have h1 : V' x = V x := by simp [hV'def, hχ1 x hx]
    rw [hdiv, h1, (hnear x hx).2.eq_of_nhds]
    exact heq x hxR
  obtain ⟨r, C, h⟩ := exists_reduced_of_contDiff hM hV'.continuous hu' hsym hM0
    (by positivity : 0 < R / 4) heq'
  exact ⟨M, V', u', r, C, h, (hnear 0 (by rw [norm_zero]; positivity)).2⟩

end CLS.UniqueContinuation
