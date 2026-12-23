/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation
public import CarlesonLS.BL.Manifold.Localized
public import CarlesonLS.BL.Manifold.Bridge
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Coordinates adapted to a point

At each point `p` of `M` there are coordinates `Θ`, defined on a ball of `ℝ^m`, with `Θ(0) = p`, in
which the metric at `p` is the Euclidean one and distances are distorted at most by a factor `2`.
They replace the exponential map of the paper: in the proof of Proposition 5.11 the centres `w_n`
vary, and one chart around their limit is used for all of them.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold Asymptotics
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Coordinates `Θ` around `p`, defined on the ball `B(0, R)` of `ℝ^m`. `J` is the density of the
volume and `A = J g^{-1}` the matrix of the Laplacian in divergence form. -/
structure AdaptedChart (p : M) where
  /-- The parametrization. -/
  Θ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M
  /-- The radius of the ball in which it is defined. -/
  R : ℝ
  /-- The density of the volume. -/
  J : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ
  /-- The matrix `J g^{ij}`. -/
  A : EuclideanSpace ℝ (Fin (finrank ℝ E)) → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ
  /-- The radius is positive. -/
  R_pos : 0 < R
  /-- The centre of the ball is sent to `p`. -/
  map_zero : Θ 0 = p
  /-- Smooth functions are smooth in the coordinates. -/
  contDiffOn_comp : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ContDiffOn ℝ ∞ (u ∘ Θ) (Metric.ball 0 R)
  /-- `Θ` is Lipschitz with constant `2`. -/
  dist_le : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R, dist (Θ x) (Θ y) ≤ 2 * ‖x - y‖
  /-- The inverse of `Θ` is Lipschitz with constant `2`. -/
  le_dist : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R, ‖x - y‖ ≤ 2 * dist (Θ x) (Θ y)
  /-- The image of the ball contains `B(p, R / 2)`. -/
  ball_subset : Metric.ball p (R / 2) ⊆ Θ '' Metric.ball 0 R
  /-- The volume has density `J` in the coordinates. -/
  measure_image : ∀ s ⊆ Metric.ball 0 R, MeasurableSet s →
    riemannianVolume I M (Θ '' s) = ∫⁻ x in s, ENNReal.ofReal (J x)
  /-- The density is smooth. -/
  contDiffOn_J : ContDiffOn ℝ ∞ J (Metric.ball 0 R)
  /-- The density is positive. -/
  J_pos : ∀ x ∈ Metric.ball 0 R, 0 < J x
  /-- The density is `1` at the centre. -/
  J_zero : J 0 = 1
  /-- The coefficients are smooth. -/
  contDiffOn_A : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (Metric.ball 0 R)
  /-- The coefficient matrix is symmetric. -/
  isSymm_A : ∀ x ∈ Metric.ball 0 R, (A x).IsSymm
  /-- The coefficient matrix is `1` at the centre. -/
  A_zero : A 0 = 1
  /-- The Laplacian in divergence form in the coordinates. -/
  divForm_comp : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ∀ x ∈ Metric.ball 0 R,
    divForm A (u ∘ Θ) x = J x * laplaceBeltrami I u (Θ x)

/-! ### The construction of the chart -/

/-- A vector of the model space, read as a tangent vector at `p`: the identity, used to select the
Riemannian norm of `T_p M` rather than the norm of `E`. -/
private def tang (p : M) (v : E) : TangentSpace I p := v

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The matrix of the metric at the centre of a chart is the Gram matrix of the basis of `E`. -/
private theorem chartGramMatrix_self (p : M) (a b : Fin (finrank ℝ E)) :
    Riemannian.Tensor.chartGramMatrix (I := I) p p a b =
      inner ℝ (tang I p (finBasis ℝ E a)) (tang I p (finBasis ℝ E b)) := by
  have h (k) : Riemannian.Tensor.chartLocalFrame (I := I) p k p =
      tang I p (finBasis ℝ E k) := by
    have hmem : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' p
    rw [Riemannian.Tensor.chartLocalFrame_def,
      (trivializationAt E (TangentSpace I) p).localFrame_apply_of_mem_baseSet _ hmem,
      Trivialization.basisAt, Basis.map_apply]
    rw [Trivialization.linearEquivAt_symm_apply, ← Trivialization.symmL_apply (R := ℝ) _ hmem]
    exact symmL_trivializationAt_self (I := I) p (finBasis ℝ E k)
  rw [Riemannian.Tensor.chartGramMatrix_apply, h, h]

/-- If `Pᵀ G P = 1`, then `G⁻¹ = P Pᵀ`. -/
private theorem inv_eq_of_transpose_mul_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P G : Matrix n n ℝ} (h : P.transpose * G * P = 1) : G⁻¹ = P * P.transpose := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact h)

/-- The volume of `finBasis` is `|det|` times the volume of the basis `B`. -/
private theorem addHaar_eq_smul_addHaar [MeasurableSpace E] [BorelSpace E]
    (b B : Basis (Fin (finrank ℝ E)) ℝ E) :
    b.addHaar = ENNReal.ofReal |(b.toMatrix B).det| • B.addHaar := by
  change b.addHaar = Real.toNNReal |(b.toMatrix B).det| • B.addHaar
  rw [b.addHaar_eq_iff, smul_apply, ENNReal.smul_def, smul_eq_mul, Basis.coe_parallelepiped,
    Measure.addHaar_parallelepiped, ← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_mul (abs_nonneg _),
    Basis.det_apply, ← abs_mul, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
    Matrix.det_one, abs_one,
    ENNReal.ofReal_one]

/-- The algebra of the divergence form in linear coordinates. -/
private theorem sum_fderiv_linear_change {m : ℕ} {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X → Y) (L : X →L[ℝ] Y)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1) (e : Fin m → X) (f : Basis (Fin m) ℝ Y)
    (hL : ∀ i, L (e i) = ∑ c, P c i • f c) (d : ℝ) (F : Fin m → Y → ℝ) {x : X}
    (hT : HasFDerivAt T L x) (hF : ∀ a, DifferentiableAt ℝ (F a) (T x)) :
    ∑ i, fderiv ℝ (fun z ↦ d * ∑ a, Q i a * F a (T z)) x (e i) =
      d * ∑ a, fderiv ℝ (F a) (T x) (f a) := by
  have h (i) : fderiv ℝ (fun z ↦ d * ∑ a, Q i a * F a (T z)) x (e i) =
      d * ∑ a, ∑ c, P c i * Q i a * fderiv ℝ (F a) (T x) (f c) := by
    have h1 : HasFDerivAt (fun z ↦ d * ∑ a, Q i a * F a (T z))
        (d • ∑ a, Q i a • (fderiv ℝ (F a) (T x)).comp L) x :=
      (HasFDerivAt.fun_sum fun a _ ↦
        ((hF a).hasFDerivAt.comp x hT).const_mul (Q i a)).const_mul d
    rw [h1.fderiv]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, hL,
      map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have h2 (c) : ∑ i, P c i * Q i a * fderiv ℝ (F a) (T x) (f c) =
      (1 : Matrix (Fin m) (Fin m) ℝ) c a * fderiv ℝ (F a) (T x) (f c) := by
    rw [← Finset.sum_mul, ← hPQ, Matrix.mul_apply]
  simp only [h2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The matrix `√|g| g⁻¹` in the chart at `p`, at the point with coordinates `y`. -/
private noncomputable def chartCoeff (p : M) (y : E) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm y) •
    (Riemannian.Tensor.chartGramMatrix (I := I) p ((extChartAt I p).symm y))⁻¹

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The entries of `√|g| g⁻¹` are the volume density times the inverse Gram matrix. -/
private theorem chartCoeff_apply (p : M) (y : E) (a c : Fin (finrank ℝ E)) :
    chartCoeff I p y a c = chartVolumeDensity (I := I) p ((extChartAt I p).symm y) *
      Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm y) a c := by
  simp only [chartCoeff, Matrix.smul_apply, smul_eq_mul,
    Riemannian.Tensor.chartInvGramMatrix_def]

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The entries of `√|g| g⁻¹` are smooth in the chart. -/
private theorem contDiffOn_chartCoeff (p : M) (a c : Fin (finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y ↦ chartCoeff I p y a c) (extChartAt I p).target :=
  (BL.contDiffOn_chartVolumeDensity_mul_chartInvGramMatrix (I := I) p a c).congr
    fun y _ ↦ chartCoeff_apply I p y a c

/-- The volume of the image of a set under the chart composed with linear coordinates. -/
private theorem riemannianVolume_image_chart (p : M)
    (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E) (B : Basis (Fin (finrank ℝ E)) ℝ E)
    (hLe : ∀ i, L (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ i) = B i)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hsm : MeasurableSet s)
    (hs : ∀ x ∈ s, extChartAt I p p + L x ∈ (extChartAt I p).target) :
    riemannianVolume I M ((fun x ↦ (extChartAt I p).symm (extChartAt I p p + L x)) '' s) =
      ∫⁻ x in s, ENNReal.ofReal (|((finBasis ℝ E).toMatrix B).det| *
        chartVolumeDensity (I := I) p ((extChartAt I p).symm (extChartAt I p p + L x))) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set ψ := extChartAt I p
  set T : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E := fun x ↦ ψ p + L x
  set Θ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := fun x ↦ ψ.symm (T x)
  set e₀ := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  have hTc : Continuous T := continuous_const.add L.continuous
  have hTs' : T '' s ⊆ ψ.target := Set.image_subset_iff.2 hs
  have hΘT : Θ '' s = ψ.symm '' (T '' s) := by rw [Set.image_image]
  have hψ : ψ '' (Θ '' s) = T '' s := by
    rw [hΘT, ψ.image_symm_image_of_subset_target hTs']
  have hsrc : Θ '' s ⊆ (chartAt H p).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact extChartAt_symm_mem_chart_source (hs x hx)
  have hΘs : ContinuousOn Θ s :=
    (continuousOn_extChartAt_symm p).comp hTc.continuousOn hs
  have hinj : Set.InjOn Θ s := by
    intro x hx y hy hxy
    exact L.injective (add_left_cancel (ψ.symm.injOn (hs x hx) (hs y hy) hxy))
  have hm : MeasurableSet (Θ '' s) := hsm.image_of_continuousOn_injOn hΘs hinj
  have hvol := (BL.isVolume_iff (I := I) (μ := riemannianVolume I M)).2 rfl p _ hm hsrc
  have hmp : MeasurePreserving T volume B.addHaar := by
    have hL : MeasurePreserving L volume B.addHaar := by
      refine ⟨L.continuous.measurable, ?_⟩
      rw [← e₀.addHaar_eq_volume, Basis.map_addHaar]
      congr 1
      exact DFunLike.ext _ _ fun i ↦ by
        rw [Basis.map_apply, e₀.coe_toBasis]
        exact hLe i
    exact (measurePreserving_add_left B.addHaar (ψ p)).comp hL
  have hTemb : MeasurableEmbedding T :=
    (MeasurableEquiv.addLeft (ψ p)).measurableEmbedding.comp L.toHomeomorph.measurableEmbedding
  rw [hvol, hψ, addHaar_eq_smul_addHaar (finBasis ℝ E) B, Measure.restrict_smul,
    lintegral_smul_measure, ← hmp.setLIntegral_comp_emb hTemb, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hsm fun x hx ↦ ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), BL.density_eq p (show T x ∈ ψ.target from hs x hx)]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian in divergence form in linear coordinates of the chart at `p`. -/
private theorem divForm_chart (p : M)
    (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E)
    (P Q : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) (hPQ : P * Q = 1)
    (hLP : ∀ i, L (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ i) =
      ∑ c, P c i • finBasis ℝ E c) (d : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hU : IsOpen U)
    (hUt : ∀ x ∈ U, extChartAt I p p + L x ∈ (extChartAt I p).target)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {x : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hx : x ∈ U) :
    divForm (fun x ↦ d • (Q * chartCoeff I p (extChartAt I p p + L x) * Q.transpose))
        (u ∘ fun x ↦ (extChartAt I p).symm (extChartAt I p p + L x)) x =
      d * chartVolumeDensity (I := I) p ((extChartAt I p).symm (extChartAt I p p + L x)) *
        laplaceBeltrami I u ((extChartAt I p).symm (extChartAt I p p + L x)) := by
  set ψ := extChartAt I p
  set bs := finBasis ℝ E
  set e₀ := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  set T : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E := fun x ↦ ψ p + L x
  set Θ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := fun x ↦ ψ.symm (T x)
  have hopen : IsOpen ψ.target := isOpen_extChartAt_target p
  have hTd (z) : HasFDerivAt T (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) z :=
    (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E).hasFDerivAt.const_add (ψ p)
  have hsingle (i) : EuclideanSpace.single i (1 : ℝ) = e₀ i :=
    (EuclideanSpace.basisFun_apply _ _ _).symm
  set v := u ∘ ψ.symm with hv
  have hvs : ContDiffOn ℝ ∞ v ψ.target :=
    (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  set D : Fin (finrank ℝ E) → E → ℝ := fun c y ↦ fderiv ℝ v y (bs c) with hD
  set F : Fin (finrank ℝ E) → E → ℝ := fun a y ↦ ∑ c, chartCoeff I p y a c * D c y with hF
  have hDs (c) : ContDiffOn ℝ ∞ (D c) ψ.target :=
    (hvs.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  have hKD (a c) : ContDiffOn ℝ ∞ (fun y ↦ chartCoeff I p y a c * D c y) ψ.target :=
    (contDiffOn_chartCoeff I p a c).mul (hDs c)
  have hFs (a) : ContDiffOn ℝ ∞ (F a) ψ.target := ContDiffOn.sum fun c _ ↦ hKD a c
  have hFd (a) : DifferentiableAt ℝ (F a) (T x) :=
    ((hFs a).contDiffAt (hopen.mem_nhds (hUt x hx))).differentiableAt (by simp)
  have hflux (i) : (fun z ↦ ∑ j, (d • (Q * chartCoeff I p (T z) * Q.transpose)) i j *
      fderiv ℝ (u ∘ Θ) z (EuclideanSpace.single j 1))
      =ᶠ[𝓝 x] fun z ↦ d * ∑ a, Q i a * F a (T z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hdw : (fun j ↦ fderiv ℝ (u ∘ Θ) z (EuclideanSpace.single j 1)) =
        P.transpose.mulVec fun c ↦ D c (T z) := by
      funext j
      have hcomp : HasFDerivAt (u ∘ Θ) ((fderiv ℝ v (T z)).comp
          (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)) z :=
        ((hvs.contDiffAt (hopen.mem_nhds (hUt z hz))).differentiableAt
          (by simp)).hasFDerivAt.comp z (hTd z)
      rw [hcomp.fderiv, hsingle, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hLP, map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hD,
        bs]
    have hQtPt : Q.transpose * P.transpose = 1 := by
      rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    have hmv : (d • (Q * chartCoeff I p (T z) * Q.transpose)).mulVec
        (fun j ↦ fderiv ℝ (u ∘ Θ) z (EuclideanSpace.single j 1)) =
        d • Q.mulVec (fun a ↦ F a (T z)) := by
      rw [hdw, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (Q * chartCoeff I p (T z)), hQtPt, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      rfl
    exact congrFun hmv i
  have hmain := sum_fderiv_linear_change T
    (L : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) P Q hPQ
    (fun i ↦ EuclideanSpace.single i 1) bs
    (fun i ↦ (congrArg L (hsingle i)).trans (hLP i)) d F (hTd x) hFd
  have hdiv := BL.sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix (I := I) p (hUt x hx)
    (f := u) ((hu _).of_le (WithTop.coe_le_coe.2 le_top))
  have hF' (a) : fderiv ℝ (F a) (T x) (bs a) =
      ∑ c, fderiv ℝ (fun y ↦ chartCoeff I p y a c * D c y) (T x) (bs a) := by
    rw [hF, fderiv_fun_sum (A := fun c y ↦ chartCoeff I p y a c * D c y) fun c _ ↦
      ((hKD a c).contDiffAt (hopen.mem_nhds (hUt x hx))).differentiableAt (by simp), sum_apply]
  have hsum : ∑ a, fderiv ℝ (F a) (T x) (bs a) =
      chartVolumeDensity (I := I) p (Θ x) * laplaceBeltrami I u (Θ x) := by
    simp only [hF']
    refine Eq.trans ?_ hdiv
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [chartCoeff_apply, hD, hv, bs, ψ]
    rfl
  calc divForm (fun x ↦ d • (Q * chartCoeff I p (T x) * Q.transpose)) (u ∘ Θ) x
      = ∑ i, fderiv ℝ (fun z ↦ d * ∑ a, Q i a * F a (T z)) x (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [(hflux i).fderiv_eq]
    _ = d * chartVolumeDensity (I := I) p (Θ x) * laplaceBeltrami I u (Θ x) := by
        rw [hmain, hsum, mul_assoc]

/-- An orthonormal basis of `T_p M`, indexed by the dimension of the model space. -/
private noncomputable def tangentOrtho (p : M) :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I p) :=
  (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr rfl)

/-- The orthonormal basis of `T_p M`, read as a basis of the model space. -/
private noncomputable def orthoBasis (p : M) : Basis (Fin (finrank ℝ E)) ℝ E :=
  (tangentOrtho I p).toBasis

/-- The linear coordinates `ℝ^m ≃ E` in which the metric at `p` is the Euclidean one. -/
private noncomputable def linearCoords (p : M) :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.equiv (orthoBasis I p)
    (Equiv.refl _)).toContinuousLinearEquiv

omit [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The linear coordinates send the canonical basis to the orthonormal basis of `T_p M`. -/
private theorem linearCoords_basisFun (p : M) (i : Fin (finrank ℝ E)) :
    linearCoords I p (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ i) = orthoBasis I p i := by
  set e₀ := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  change e₀.toBasis.equiv (orthoBasis I p) (Equiv.refl _) (e₀ i) = orthoBasis I p i
  rw [← e₀.coe_toBasis, Basis.equiv_apply, Equiv.refl_apply]

omit [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The linear coordinates are an isometry onto `T_p M`. -/
private theorem norm_tang_linearCoords (p : M) (x : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    ‖tang I p (linearCoords I p x)‖ = ‖x‖ := by
  set o := tangentOrtho I p
  set e₀ := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  have : tang I p (linearCoords I p x) = o.repr.symm x := by
    have hx : x = ∑ i, x i • e₀ i := by
      conv_lhs => rw [← e₀.sum_repr x]
      simp [e₀]
    have h1 : linearCoords I p x = ∑ i, x i • orthoBasis I p i := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (linearCoords_basisFun I p i)
    rw [h1, ← o.sum_repr_symm]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (congrFun o.coe_toBasis i)
  rw [this, LinearIsometryEquiv.norm_map]

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The metric at `p` is the identity in the orthonormal basis: `Pᵀ g(p) P = 1`. -/
private theorem transpose_mul_chartGramMatrix_mul (p : M) :
    ((finBasis ℝ E).toMatrix (orthoBasis I p)).transpose *
      Riemannian.Tensor.chartGramMatrix (I := I) p p *
        (finBasis ℝ E).toMatrix (orthoBasis I p) = 1 := by
  set o := tangentOrtho I p
  set bs := finBasis ℝ E
  set P := bs.toMatrix (orthoBasis I p)
  ext i j
  have hsum (k) : ∑ a, P a k • tang I p (bs a) = o k :=
    (bs.sum_toMatrix_smul_self (orthoBasis I p) k).trans (congrFun o.coe_toBasis k)
  have : (P.transpose * Riemannian.Tensor.chartGramMatrix (I := I) p p * P) i j =
      inner ℝ (o i) (o j) := by
    rw [← hsum i, ← hsum j, sum_inner, Matrix.mul_apply]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, chartGramMatrix_self]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [this, o.inner_eq_ite, Matrix.one_apply]

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The volume density at `p`, in the orthonormal coordinates, is `1`. -/
private theorem abs_det_mul_chartVolumeDensity (p : M) :
    |((finBasis ℝ E).toMatrix (orthoBasis I p)).det| * chartVolumeDensity (I := I) p p = 1 := by
  have h := congrArg Matrix.det (transpose_mul_chartGramMatrix_mul I p)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h' : ((finBasis ℝ E).toMatrix (orthoBasis I p)).det ^ 2 *
      (Riemannian.Tensor.chartGramMatrix (I := I) p p).det = 1 := by rw [← h]; ring
  rw [chartVolumeDensity_def p p, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), h',
    Real.sqrt_one]

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The matrix `√|g| g⁻¹` is symmetric. -/
private theorem isSymm_chartCoeff (p : M) (y : E) : (chartCoeff I p y).IsSymm := by
  have hgs : (Riemannian.Tensor.chartGramMatrix (I := I) p ((extChartAt I p).symm y)).IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    simp only [Riemannian.Tensor.chartGramMatrix_apply]
    exact real_inner_comm _ _
  simp only [Matrix.IsSymm, chartCoeff, Matrix.transpose_smul, Matrix.transpose_nonsing_inv]
  exact congrArg
    (fun G ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm y) • G⁻¹) hgs

omit [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- At the centre, `√|g| g⁻¹ = √|g(p)| P Pᵀ`. -/
private theorem chartCoeff_center (p : M) :
    chartCoeff I p (extChartAt I p p) = chartVolumeDensity (I := I) p p •
      ((finBasis ℝ E).toMatrix (orthoBasis I p) *
        ((finBasis ℝ E).toMatrix (orthoBasis I p)).transpose) := by
  simp only [chartCoeff, show (extChartAt I p).symm (extChartAt I p p) = p from
    extChartAt_to_inv p]
  exact congrArg (chartVolumeDensity (I := I) p p • ·)
    (inv_eq_of_transpose_mul_mul_eq_one (transpose_mul_chartGramMatrix_mul I p))

/-- The parametrization `x ↦ φ⁻¹(φ(p) + L x)`, `φ` the chart at `p` and `L` the linear
coordinates. -/
private noncomputable def chartParam (p : M) (x : EuclideanSpace ℝ (Fin (finrank ℝ E))) : M :=
  (extChartAt I p).symm (extChartAt I p p + linearCoords I p x)

omit [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The parametrization sends the origin to `p`. -/
private theorem chartParam_zero (p : M) : chartParam I p 0 = p := by
  rw [chartParam, map_zero, add_zero]
  exact extChartAt_to_inv p

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Near the origin, the parametrization is defined and distorts distances at most by a
factor `2`. -/
private theorem exists_radius_dist_chartParam [IsRiemannianManifold I M] (p : M) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ x ∈ Metric.ball 0 R₀, extChartAt I p p + linearCoords I p x ∈ (extChartAt I p).target) ∧
      ∀ x ∈ Metric.ball 0 R₀, ∀ y ∈ Metric.ball 0 R₀,
        dist (chartParam I p x) (chartParam I p y) ≤ 2 * ‖x - y‖ ∧
          ‖x - y‖ ≤ 2 * dist (chartParam I p x) (chartParam I p y) := by
  set ψ := extChartAt I p
  set L := linearCoords I p
  set T : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E := fun x ↦ ψ p + L x with hTdef
  set Θ := chartParam I p
  have hT0 : T 0 = ψ p := by simp [hTdef]
  have hΘ0 : Θ 0 = p := chartParam_zero I p
  have hTc : Continuous T := continuous_const.add L.continuous
  have hΘc : ContinuousAt Θ 0 := by
    refine ContinuousAt.comp (g := ψ.symm) (f := T) ?_ hTc.continuousAt
    rw [hT0]
    exact continuousAt_extChartAt_symm p
  obtain ⟨U₁, hU₁, hpU₁, h₁⟩ := exists_open_lipschitzOnWith_extChartAt_tangentSpace
    (I := I) p (r := 2) one_lt_two
  obtain ⟨U₂, hU₂, hpU₂, h₂⟩ := exists_open_edist_le_mul_edist_extChartAt_tangentSpace
    (I := I) p (r := 2) one_lt_two
  have hev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))),
      T x ∈ ψ.target ∧ Θ x ∈ U₁ ∩ U₂ := by
    refine Filter.Eventually.and ?_ ?_
    · refine hTc.continuousAt.preimage_mem_nhds ?_
      rw [hT0]
      exact extChartAt_target_mem_nhds p
    · refine hΘc.preimage_mem_nhds ?_
      rw [hΘ0]
      exact (hU₁.inter hU₂).mem_nhds ⟨hpU₁, hpU₂⟩
  obtain ⟨R₀, hR₀, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨R₀, hR₀, fun x hx ↦ (hsub x hx).1, fun x hx y hy ↦ ?_⟩
  have hc (z) (hz : z ∈ Metric.ball 0 R₀) :
      (trivializationAt E (fun w : M ↦ TangentSpace I w) p).symmL ℝ p (ψ (Θ z)) =
        tang I p (T z) := by
    rw [symmL_trivializationAt_self (I := I) p]
    exact ψ.right_inv (hsub z hz).1
  have hn : dist (tang I p (T x)) (tang I p (T y)) = ‖x - y‖ := by
    rw [dist_eq_norm, ← norm_tang_linearCoords I p, map_sub]
    congr 1
    exact add_sub_add_left_eq_sub (tang I p (L x)) (tang I p (L y)) (tang I p (ψ p))
  constructor
  · have := h₂ _ (hsub x hx).2.2 _ (hsub y hy).2.2
    rw [hc x hx, hc y hy, edist_dist, edist_dist, hn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    simpa using this
  · have := h₁.dist_le_mul _ (hsub x hx).2.1 _ (hsub y hy).2.1
    rw [hc x hx, hc y hy, hn] at this
    simpa using this

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The radius of the previous lemma can be chosen so that the image of `B(0, R)` contains
`B(p, R / 2)`. -/
private theorem exists_radius_chartParam [IsRiemannianManifold I M] (p : M) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ Metric.ball 0 R, extChartAt I p p + linearCoords I p x ∈ (extChartAt I p).target) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
        dist (chartParam I p x) (chartParam I p y) ≤ 2 * ‖x - y‖ ∧
          ‖x - y‖ ≤ 2 * dist (chartParam I p x) (chartParam I p y)) ∧
      Metric.ball p (R / 2) ⊆ chartParam I p '' Metric.ball 0 R := by
  obtain ⟨R₀, hR₀, htar, hdist⟩ := exists_radius_dist_chartParam I p
  set ψ := extChartAt I p
  set L := linearCoords I p
  -- the image of a ball is a neighbourhood of `p`
  have hnhds : ∀ᶠ q in 𝓝 p, q ∈ ψ.source ∧ L.symm (ψ q - ψ p) ∈ Metric.ball 0 R₀ := by
    refine Filter.Eventually.and (extChartAt_source_mem_nhds p) ?_
    have : ContinuousAt (fun q ↦ L.symm (ψ q - ψ p)) p :=
      L.symm.continuous.continuousAt.comp ((continuousAt_extChartAt p).sub continuousAt_const)
    refine this.preimage_mem_nhds ?_
    rw [sub_self, map_zero]
    exact Metric.ball_mem_nhds _ hR₀
  obtain ⟨t, ht, htsub⟩ := Metric.eventually_nhds_iff_ball.1 hnhds
  set R := min R₀ (2 * t)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR₀ : Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) R ⊆ Metric.ball 0 R₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨R, hR, fun x hx ↦ htar x (hRR₀ hx), fun x hx y hy ↦ hdist x (hRR₀ hx) y (hRR₀ hy),
    fun q hq ↦ ?_⟩
  have hqt : q ∈ Metric.ball p t := by
    refine Metric.ball_subset_ball ?_ hq
    have : R ≤ 2 * t := min_le_right _ _
    linarith
  obtain ⟨hqs, hqR⟩ := htsub q hqt
  set x := L.symm (ψ q - ψ p) with hx
  have hΘx : chartParam I p x = q := by
    have hTx : ψ p + L x = ψ q := by simp [hx]
    change ψ.symm (ψ p + L x) = q
    rw [hTx]
    exact ψ.left_inv hqs
  refine ⟨x, ?_, hΘx⟩
  have := (hdist x hqR 0 (Metric.mem_ball_self hR₀)).2
  rw [sub_zero, hΘx, chartParam_zero] at this
  rw [mem_ball_zero_iff]
  rw [Metric.mem_ball] at hq
  linarith

/-- Adapted coordinates exist at each point. -/
theorem nonempty_adaptedChart [IsRiemannianManifold I M] (p : M) : Nonempty (AdaptedChart I p) := by
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  obtain ⟨R, hR, hTt, hdist, hball⟩ := exists_radius_chartParam I p
  set bs := finBasis ℝ E
  set B := orthoBasis I p
  set L := linearCoords I p
  set P : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := bs.toMatrix B
  set Q : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := B.toMatrix bs
  have hPQ : P * Q = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hQP : Q * P = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hdetP : P.det ≠ 0 := left_ne_zero_of_mul_eq_one (b := Q.det) (by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one])
  have hLP (i) : L (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ i) = ∑ c, P c i • bs c := by
    rw [linearCoords_basisFun]
    exact (bs.sum_toMatrix_smul_self B i).symm
  set ψ := extChartAt I p
  set T : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E := fun x ↦ ψ p + L x with hTdef
  have hTs : ContDiff ℝ ∞ T := contDiff_const.add L.contDiff
  have hρpos (x) (hx : x ∈ Metric.ball 0 R) :
      0 < chartVolumeDensity (I := I) p (chartParam I p x) :=
    chartVolumeDensity_pos (I := I) p (BL.extChartAt_symm_mem_baseSet p (hTt x hx))
  have hJ0 : |P.det| * chartVolumeDensity (I := I) p p = 1 :=
    abs_det_mul_chartVolumeDensity I p
  -- the coefficients of the operator
  set A : EuclideanSpace ℝ (Fin (finrank ℝ E)) →
      Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun x ↦ |P.det| • (Q * chartCoeff I p (T x) * Q.transpose) with hA
  have hKT (a c) : ContDiffOn ℝ ∞ (fun x ↦ chartCoeff I p (T x) a c) (Metric.ball 0 R) :=
    (contDiffOn_chartCoeff I p a c).comp hTs.contDiffOn hTt
  exact ⟨
    { Θ := chartParam I p
      R := R
      J := fun x ↦ |P.det| * chartVolumeDensity (I := I) p (chartParam I p x)
      A := A
      R_pos := hR
      map_zero := chartParam_zero I p
      contDiffOn_comp := by
        intro u hu
        have hv : ContDiffOn ℝ ∞ (u ∘ ψ.symm) ψ.target :=
          (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
        exact hv.comp hTs.contDiffOn hTt
      dist_le := fun x hx y hy ↦ (hdist x hx y hy).1
      le_dist := fun x hx y hy ↦ (hdist x hx y hy).2
      ball_subset := hball
      measure_image := fun s hs hsm ↦
        riemannianVolume_image_chart I p L B (linearCoords_basisFun I p) hsm
          fun x hx ↦ hTt x (hs hx)
      contDiffOn_J := by
        have hρs : ContDiffOn ℝ ∞ (chartVolumeDensity (I := I) p ∘ ψ.symm) ψ.target :=
          ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp
            (contMDiffOn_extChartAt_symm p)
            fun y hy ↦ BL.extChartAt_symm_mem_baseSet p hy).contDiffOn
        exact contDiffOn_const.mul (hρs.comp hTs.contDiffOn hTt)
      J_pos := fun x hx ↦ mul_pos (abs_pos.2 hdetP) (hρpos x hx)
      J_zero := by rw [chartParam_zero]; exact hJ0
      contDiffOn_A := by
        intro i j
        simp only [hA, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul]
        exact contDiffOn_const.mul (ContDiffOn.sum fun c _ ↦ ContDiffOn.sum fun a _ ↦
          (contDiffOn_const.mul (hKT a c)).mul contDiffOn_const)
      isSymm_A := by
        intro x _
        simp only [hA, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose, (isSymm_chartCoeff I p (T x)).eq, Matrix.mul_assoc]
      A_zero := by
        have hT0 : T 0 = ψ p := by simp [hTdef]
        have hK0 : chartCoeff I p (T 0) = chartVolumeDensity (I := I) p p • (P * P.transpose) := by
          rw [hT0]
          exact chartCoeff_center I p
        have hQQ : Q * (P * P.transpose) * Q.transpose = 1 := by
          rw [← Matrix.mul_assoc, hQP, Matrix.one_mul, ← Matrix.transpose_mul, hQP,
            Matrix.transpose_one]
        simp only [hA, hK0, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hJ0, one_smul, hQQ]
      divForm_comp := fun u hu x hx ↦
        divForm_chart I p L P Q hPQ hLP |P.det| Metric.isOpen_ball hTt hu hx }⟩

/-! ### Flatness on the manifold and zeros of the functions of `E_L` -/

/-- `f` vanishes to infinite order at `p`, in terms of the distance. -/
private def FlatM (f : M → ℝ) (p : M) : Prop := ∀ n : ℕ, f =O[𝓝 p] fun q ↦ dist q p ^ n

namespace AdaptedChart

variable {I} {p : M} (c : AdaptedChart I p)

omit [I.Boundaryless] in
/-- The parametrization of an adapted chart is continuous on the ball, being Lipschitz there. -/
theorem continuousOn_Θ : ContinuousOn c.Θ (Metric.ball 0 c.R) :=
  (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy ↦ by
    simpa [dist_eq_norm] using c.dist_le x hx y hy).continuousOn

omit [I.Boundaryless] in
/-- The parametrization is continuous at each point of the ball. -/
private theorem continuousAt_Θ {x : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hx : x ∈ Metric.ball 0 c.R) : ContinuousAt c.Θ x :=
  c.continuousOn_Θ.continuousAt (Metric.isOpen_ball.mem_nhds hx)

omit [I.Boundaryless] in
/-- The centre of the ball belongs to it. -/
private theorem zero_mem : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈ Metric.ball 0 c.R :=
  Metric.mem_ball_self c.R_pos

omit [I.Boundaryless] in
/-- A function that is flat on `M` is flat in the coordinates. -/
private theorem isFlatAt_comp {f : M → ℝ} {x : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hx : x ∈ Metric.ball 0 c.R) (h : FlatM f (c.Θ x)) : IsFlatAt (f ∘ c.Θ) x := by
  intro n
  refine ((h n).comp_tendsto (c.continuousAt_Θ hx)).trans (IsBigO.of_bound (2 ^ n) ?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  rw [Function.comp_apply, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (c.dist_le y hy x hx) n

omit [I.Boundaryless] in
/-- A function that is flat in the coordinates, not far from the centre, is flat on `M`. -/
private theorem flatM_of_isFlatAt {f : M → ℝ} {x : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hx : ‖x‖ < c.R / 8) (h : IsFlatAt (f ∘ c.Θ) x) : FlatM f (c.Θ x) := by
  have hR := c.R_pos
  have hxR : x ∈ Metric.ball 0 c.R := by
    rw [mem_ball_zero_iff]
    linarith
  have hxp : dist (c.Θ x) p < c.R / 4 := by
    have := c.dist_le x hxR 0 c.zero_mem
    rw [c.map_zero, sub_zero] at this
    linarith
  intro n
  obtain ⟨C, hC, hCb⟩ := (h n).exists_pos
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hCb.bound
  refine IsBigO.of_bound (C * 2 ^ n) ?_
  filter_upwards [Metric.ball_mem_nhds (c.Θ x) (lt_min (by positivity : 0 < c.R / 4)
    (by positivity : 0 < δ / 2))] with q hq
  rw [Metric.mem_ball, lt_min_iff] at hq
  have hqp : q ∈ Metric.ball p (c.R / 2) := by
    rw [Metric.mem_ball]
    linarith [dist_triangle q (c.Θ x) p]
  obtain ⟨y, hy, rfl⟩ := c.ball_subset hqp
  have hxy : ‖y - x‖ ≤ 2 * dist (c.Θ y) (c.Θ x) := c.le_dist y hy x hxR
  have hyδ : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hq.2]
  refine (hsub y hyδ).trans ?_
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc,
    ← mul_pow]
  gcongr

omit [I.Boundaryless] in
/-- A function that is flat in the coordinates at the centre is flat at `p`. -/
private theorem flatM_of_isFlatAt_zero {f : M → ℝ} (h : IsFlatAt (f ∘ c.Θ) 0) : FlatM f p := by
  have := c.flatM_of_isFlatAt (f := f) (x := 0) (by simpa using c.R_pos) h
  rwa [c.map_zero] at this

end AdaptedChart

variable {I} [IsRiemannianManifold I M]

/-- The Laplacian of a smooth flat function is flat. -/
private theorem FlatM.laplaceBeltrami {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {p : M}
    (h : FlatM u p) : FlatM (TauCeti.Manifold.laplaceBeltrami I u) p := by
  obtain ⟨c⟩ := nonempty_adaptedChart I p
  refine c.flatM_of_isFlatAt_zero fun n ↦ ?_
  set v := u ∘ c.Θ with hv
  have h0 := c.zero_mem
  have hΩ : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) c.R) :=
    Metric.isOpen_ball
  have hvs : ContDiffOn ℝ ∞ v (Metric.ball 0 c.R) := c.contDiffOn_comp u hu
  have hvf : IsFlatAt v 0 := c.isFlatAt_comp h0 (by rwa [c.map_zero])
  have hdv (j : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) (Metric.ball 0 c.R) :=
    (hvs.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hflux (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun y ↦ ∑ j, c.A y i j * fderiv ℝ v y (EuclideanSpace.single j 1)) (Metric.ball 0 c.R) :=
    ContDiffOn.sum fun j _ ↦ (c.contDiffOn_A i j).mul (hdv j)
  have hfluxf (i : Fin (finrank ℝ E)) :
      IsFlatAt (fun y ↦ ∑ j, c.A y i j * fderiv ℝ v y (EuclideanSpace.single j 1)) 0 := by
    intro m
    refine IsBigO.fun_sum fun j _ ↦ ?_
    have hA : (fun y ↦ c.A y i j) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      ((c.contDiffOn_A i j).continuousOn.continuousAt (hΩ.mem_nhds h0)).isBigO_one ℝ
    simpa only [one_mul] using hA.mul (hvf.fderiv_apply (hvs.contDiffAt (hΩ.mem_nhds h0))
      (EuclideanSpace.single j 1) m)
  have hdiv : divForm c.A v =O[𝓝 0] fun y ↦ ‖y - 0‖ ^ n := by
    unfold divForm
    exact IsBigO.fun_sum fun i _ ↦
      (hfluxf i).fderiv_apply ((hflux i).contDiffAt (hΩ.mem_nhds h0))
        (EuclideanSpace.single i 1) n
  have hJ : (fun y ↦ (c.J y)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((c.contDiffOn_J.continuousOn.continuousAt (hΩ.mem_nhds h0)).inv₀
      (c.J_pos 0 h0).ne').isBigO_one ℝ
  refine (hJ.mul hdiv).congr' ?_ (Eventually.of_forall fun y ↦ one_mul _)
  filter_upwards [hΩ.mem_nhds h0] with y hy
  rw [Function.comp_apply, hv, c.divForm_comp u hu y hy,
    inv_mul_cancel_left₀ (c.J_pos y hy).ne']

/-- An eigenfunction that is flat at `p` vanishes near `p`. -/
private theorem eventually_eq_zero_of_flatM {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {l : ℝ}
    (heq : ∀ x, TauCeti.Manifold.laplaceBeltrami I u x = -l * u x) {p : M} (h : FlatM u p) :
    ∀ᶠ q in 𝓝 p, u q = 0 := by
  obtain ⟨c⟩ := nonempty_adaptedChart I p
  have h0 := c.zero_mem
  have hv := eventually_eq_zero_of_isFlatAt (ι := Fin (finrank ℝ E)) c.R_pos c.contDiffOn_A
    c.isSymm_A c.A_zero (V := fun x ↦ l * c.J x) (contDiffOn_const.mul c.contDiffOn_J)
    (c.contDiffOn_comp u hu) (fun x hx ↦ by
      rw [c.divForm_comp u hu x hx, heq, Function.comp_apply]
      ring) (c.isFlatAt_comp h0 (by rwa [c.map_zero]))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hv
  have hR := c.R_pos
  filter_upwards [Metric.ball_mem_nhds p (lt_min (by positivity : 0 < c.R / 2)
    (by positivity : 0 < δ / 2))] with q hq
  rw [Metric.mem_ball, lt_min_iff] at hq
  obtain ⟨x, hx, rfl⟩ := c.ball_subset (Metric.mem_ball.2 hq.1)
  refine hsub x ?_
  have := c.le_dist x hx 0 h0
  rw [c.map_zero, sub_zero] at this
  rw [mem_ball_zero_iff]
  linarith [hq.2]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
variable (I M) in
include I in
/-- A Riemannian manifold with its (finite) distance is connected. -/
theorem preconnectedSpace_of_isRiemannianManifold : PreconnectedSpace M := by
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  refine ⟨isPreconnected_of_forall_pair fun p _ q _ ↦ ?_⟩
  have hpq : Manifold.riemannianEDist I p q < ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_lt_top p q
  obtain ⟨γ⟩ := joined_of_riemannianEDist_lt_top hpq
  exact ⟨Set.range γ, Set.subset_univ _, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
    isPreconnected_range γ.continuous⟩

/-- An eigenfunction that is flat at a point vanishes identically. -/
private theorem eq_zero_of_flatM {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {l : ℝ}
    (heq : ∀ x, TauCeti.Manifold.laplaceBeltrami I u x = -l * u x) {p : M} (h : FlatM u p) :
    u = 0 := by
  have := preconnectedSpace_of_isRiemannianManifold I M
  set Z : Set M := {q | ∀ᶠ z in 𝓝 q, u z = 0}
  have hopen : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed Z := by
    refine isClosed_of_closure_subset fun q hq ↦ ?_
    refine eventually_eq_zero_of_flatM hu heq ?_
    obtain ⟨c⟩ := nonempty_adaptedChart I q
    have h0 := c.zero_mem
    have hR := c.R_pos
    have hΩ : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) c.R) :=
      Metric.isOpen_ball
    set v := u ∘ c.Θ
    have hvs : ContDiffOn ℝ ∞ v (Metric.ball 0 c.R) := c.contDiffOn_comp u hu
    refine c.flatM_of_isFlatAt_zero (isFlatAt_of_iteratedFDeriv_eq_zero
      (hvs.contDiffAt (hΩ.mem_nhds h0)) fun k ↦ ?_)
    have hcont : ContinuousAt (iteratedFDeriv ℝ k v) 0 :=
      ((hvs.contDiffAt (hΩ.mem_nhds h0)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).continuousAt
    have hcl : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈
        closure {x | iteratedFDeriv ℝ k v x = 0} := by
      refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
      obtain ⟨z, hz, hzq⟩ := Metric.mem_closure_iff.1 hq (min (c.R / 2) (ε / 2))
        (lt_min (by positivity) (by positivity))
      rw [dist_comm, lt_min_iff] at hzq
      obtain ⟨x, hx, rfl⟩ := c.ball_subset (Metric.mem_ball.2 hzq.1)
      have hx0 := c.le_dist x hx 0 h0
      rw [c.map_zero, sub_zero] at hx0
      refine ⟨x, ?_, ?_⟩
      · have hvx : v =ᶠ[𝓝 x] 0 := (c.continuousAt_Θ hx).eventually hz
        have := (hvx.iteratedFDeriv ℝ k).eq_of_nhds
        simpa using this
      · rw [dist_zero_left]
        linarith [hzq.2]
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := mem_closure_iff_nhds.1 hcl _ (hcont.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hne))
    exact hx hx0
  have hZu : Z = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p, eventually_eq_zero_of_flatM hu heq h⟩
  funext q
  have : q ∈ Z := hZu ▸ Set.mem_univ q
  exact this.self_of_nhds

/-- A sum of eigenfunctions with distinct eigenvalues is flat at `p` only if each of them is. -/
private theorem flatM_of_flatM_sum {p : M} (s : Finset ℝ) (u : ℝ → M → ℝ)
    (hu : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (u l))
    (heq : ∀ l ∈ s, ∀ x, TauCeti.Manifold.laplaceBeltrami I (u l) x = -l * u l x)
    (h : FlatM (fun x ↦ ∑ l ∈ s, u l x) p) : ∀ l ∈ s, FlatM (u l) p := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | insert k s hk ih =>
    set g : M → ℝ := fun x ↦ ∑ l ∈ insert k s, u l x with hg
    have hgs : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_finsetSum fun l _ ↦ hu l
    have hΔ (x : M) : TauCeti.Manifold.laplaceBeltrami I g x + k * g x =
        ∑ l ∈ s, (k - l) * u l x := by
      have h1 := BL.laplaceBeltrami_sum_mul (I := I) (insert k s) (fun _ ↦ 1) (f := u)
        (fun l ↦ (hu l).of_le h2) x
      simp only [one_mul] at h1
      rw [hg, h1, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun l hl ↦ show
          TauCeti.Manifold.laplaceBeltrami I (u l) x + k * u l x = (k - l) * u l x by
            rw [heq l hl]; ring,
        Finset.sum_insert hk, sub_self, zero_mul, zero_add]
    have hflat : FlatM (fun x ↦ ∑ l ∈ s, (k - l) * u l x) p := fun n ↦
      ((h.laplaceBeltrami hgs n).add ((h n).const_mul_left k)).congr_left hΔ
    have hs : ∀ l ∈ s, FlatM (u l) p := by
      intro l hl n
      have hkl : k - l ≠ 0 := sub_ne_zero.2 fun e ↦ hk (e ▸ hl)
      have := ih (fun l x ↦ (k - l) * u l x)
        (fun l ↦ (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := k - l)).smul (hu l))
        (fun m hm x ↦ by
          have h1 := TauCeti.Manifold.laplaceBeltrami_smul I (k - m) ((hu m).of_le h2) x
          rw [show (fun y ↦ (k - m) * u m y) = (k - m) • u m from rfl, h1,
            heq m (Finset.mem_insert_of_mem hm)]
          ring) hflat l hl n
      exact (this.const_mul_left (k - l)⁻¹).congr_left fun x ↦ inv_mul_cancel_left₀ hkl _
    intro l hl n
    rcases Finset.mem_insert.1 hl with rfl | hl'
    · refine ((h n).sub (IsBigO.fun_sum (s := s) fun m hm ↦ hs m hm n)).congr_left fun x ↦ ?_
      simp only [g, Finset.sum_insert hk, add_sub_cancel_right]
    · exact hs l hl' n

variable [Nonempty M] {S : BL.SpectralSystem M (riemannianVolume I M)}

omit [Nonempty M] in
/-- A function of `E_L` that is flat at a point vanishes identically. -/
private theorem eq_zero_of_mem_of_flatM (h : S.IsLaplace I) {Λ : ℝ} {f : M → ℝ} (hf : f ∈ S.E Λ)
    {p : M} (hflat : FlatM f p) : f = 0 := by
  set s : Finset ℝ := (S.idx Λ).image fun i ↦ S.lam i ^ 2
  set u : ℝ → M → ℝ := fun l x ↦
    ∑ i ∈ (S.idx Λ).filter (fun i ↦ S.lam i ^ 2 = l), S.coef f i * S.φ i x with hu
  have hus (l) : ContMDiff I 𝓘(ℝ) ∞ (u l) := contMDiff_finsetSum fun i _ ↦
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := S.coef f i)).smul (h.contMDiff i)
  have heq (l) (x : M) : TauCeti.Manifold.laplaceBeltrami I (u l) x = -l * u l x := by
    rw [hu, h.laplaceBeltrami_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.1 hi).2]
    ring
  have hfu : f = fun x ↦ ∑ l ∈ s, u l x := by
    funext x
    rw [S.eq_sum_coef hf x]
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem _ hi) _).symm
  have hul (l) (hl : l ∈ s) : u l = 0 :=
    eq_zero_of_flatM (hus l) (heq l)
      (flatM_of_flatM_sum s u hus (fun l _ ↦ heq l) (hfu ▸ hflat) l hl)
  rw [hfu]
  funext x
  exact Finset.sum_eq_zero fun l hl ↦ congrFun (hul l hl) x

omit [Nonempty M] in
/-- The zero set of a function of `E_L`, `f ≠ 0`, is a null set. -/
theorem volume_zeros_of_mem (h : S.IsLaplace I) {Λ : ℝ} {f : M → ℝ} (hf : f ∈ S.E Λ)
    (hf0 : f ≠ 0) : riemannianVolume I M {x | f x = 0} = 0 := by
  by_contra hne
  have hfs := h.contMDiff_of_mem hf
  have c (p : M) : AdaptedChart I p := Classical.choice (nonempty_adaptedChart I p)
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover
    (fun p ↦ Metric.ball p ((c p).R / 16))
    fun p _ ↦ Metric.ball_mem_nhds p (by linarith [(c p).R_pos])
  obtain ⟨p, hp⟩ : ∃ p, riemannianVolume I M
      ({x | f x = 0} ∩ Metric.ball p ((c p).R / 16)) ≠ 0 := by
    by_contra! hall
    refine hne (measure_mono_null (fun x hx ↦ ?_)
      ((measure_biUnion_null_iff t.countable_toSet).2 fun p _ ↦ hall p))
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Set.mem_iUnion₂.2 ⟨p, hp, hx, hxp⟩
  have hR := (c p).R_pos
  set v := f ∘ (c p).Θ
  have hΩ : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (c p).R) :=
    Metric.isOpen_ball
  have hvs : ContDiffOn ℝ ∞ v (Metric.ball 0 (c p).R) := (c p).contDiffOn_comp f hfs
  have h8 : Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ((c p).R / 8) ⊆
      Metric.ball 0 (c p).R := Metric.ball_subset_ball (by linarith)
  set s := Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ((c p).R / 8) ∩ v ⁻¹' {0}
  have hsm : MeasurableSet s := by
    classical
    have : s = Metric.ball 0 ((c p).R / 8) ∩
        (Metric.ball 0 ((c p).R / 8)).piecewise v 1 ⁻¹' {0} := by
      ext x
      refine and_congr_right fun hx ↦ ?_
      rw [Set.mem_preimage, Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hx]
    rw [this]
    exact measurableSet_ball.inter (((hvs.continuousOn.mono h8).measurable_piecewise
      continuousOn_const measurableSet_ball) (measurableSet_singleton 0))
  have hsub : {x | f x = 0} ∩ Metric.ball p ((c p).R / 16) ⊆ (c p).Θ '' s := by
    rintro q ⟨hq0, hqp⟩
    rw [Metric.mem_ball] at hqp
    obtain ⟨x, hx, rfl⟩ := (c p).ball_subset
      (Metric.mem_ball.2 (hqp.trans (by linarith)))
    refine ⟨x, ⟨?_, hq0⟩, rfl⟩
    have := (c p).le_dist x hx 0 (c p).zero_mem
    rw [(c p).map_zero, sub_zero] at this
    rw [mem_ball_zero_iff]
    linarith
  have hvol : volume s ≠ 0 := by
    intro h0
    refine hp (measure_mono_null hsub ?_)
    rw [(c p).measure_image s (Set.inter_subset_left.trans h8) hsm]
    exact setLIntegral_measure_zero _ _ h0
  obtain ⟨x, hxs, hxflat⟩ : ∃ x ∈ s, IsFlatAt v x := by
    by_contra! hall
    refine hvol (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_isFlatAt hΩ hvs)))
    exact fun hflat ↦ hall x hx (hflat (h8 hx.1) hx.2)
  refine hf0 (eq_zero_of_mem_of_flatM h hf ((c p).flatM_of_isFlatAt ?_ hxflat))
  exact mem_ball_zero_iff.1 hxs.1

end CLS
