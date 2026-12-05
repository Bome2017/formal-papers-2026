module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12256.AlgebraicStructure
public import Papers.arxiv_2606_12256.DiscreteSpaces
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Formulation of the N-Phase NSCH Mixture Model

Skew-symmetric convective trilinear form `c_skw`, boundary conditions (A)--(D), variational
formulation `eq: var form`, strong-to-variational consistency, structure-preserving conservation
and energy-dissipation laws, and mixture-aware variational hierarchy reductions
(`arXiv:2606.12256`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Notation alignment: in the paper, `\mathbf{g} = \mathbf{b} = -g \mathbf{j}` so
`-\langle \rho \mathbf{g}, w \rangle = +\langle \rho g \mathbf{j}, w \rangle`, and the strong
momentum equation retains `(1/2) (\partial_t \rho) v + \rho \partial_t v` consistently with
`eq:ID: mom`, the variational form, and the discrete scheme.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Spatial velocity gradient and skew-symmetric convective trilinear forms -/

section SpatialAndConvection
variable {d : ℕ}

/-- Spatial Jacobian matrix `(∂_j u_i)_{i,j}` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
def spatialVelGrad (u : Euc d → Euc d) (x : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1)
theorem spatialVelGrad_def (u : Euc d → Euc d) (x : Euc d) :
    spatialVelGrad u x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem spatialVelGrad_apply (u : Euc d → Euc d) (x : Euc d) (i j : Fin d) :
    spatialVelGrad u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by rfl

/-- Matrix trace of `spatialVelGrad u x` equals `divVec u x` when `u` is differentiable at `x`. -/
theorem trace_spatialVelGrad {u : Euc d → Euc d} {x : Euc d} (hu : DifferentiableAt ℝ u x) :
    Matrix.trace (spatialVelGrad u x) = TauCeti.PDE.divVec u x := by
  rw [TauCeti.PDE.divVec_eq_sum_single hu]; simp [Matrix.trace, Matrix.diag]

/-- Row-wise divergence `(∑_j ∂_j M_{ij})_i` of a matrix-valued field on `ℝ^d`. -/
def rowDivMatrix (M : Euc d → Matrix (Fin d) (Fin d) ℝ) (x : Euc d) : Euc d :=
  WithLp.toLp 2 fun i ↦ TauCeti.PDE.divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x
theorem rowDivMatrix_def (M : Euc d → Matrix (Fin d) (Fin d) ℝ) (x : Euc d) :
    rowDivMatrix M x =
      WithLp.toLp 2 fun i ↦ TauCeti.PDE.divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x := by
  rfl
@[simp] theorem rowDivMatrix_apply (M : Euc d → Matrix (Fin d) (Fin d) ℝ) (x : Euc d)
    (i : Fin d) :
    rowDivMatrix M x i = TauCeti.PDE.divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x := by rfl

/-- Action `(A u)_i = ∑_j A_{ij} u_j` of a `d × d` real matrix on `EuclideanSpace ℝ (Fin d)`. -/
def matVecEuc (A : Matrix (Fin d) (Fin d) ℝ) (u : Euc d) : Euc d :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, A i j * u j
theorem matVecEuc_def (A : Matrix (Fin d) (Fin d) ℝ) (u : Euc d) :
    matVecEuc A u = WithLp.toLp 2 fun i ↦ ∑ j : Fin d, A i j * u j := by rfl
@[simp] theorem matVecEuc_apply (A : Matrix (Fin d) (Fin d) ℝ) (u : Euc d) (i : Fin d) :
    matVecEuc A u i = ∑ j : Fin d, A i j * u j := by rfl

section GenericCSkw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E) (Ω : Set E)

/-- Skew-symmetric convective trilinear form
`c_skw(u, v, w) = (1/2) ∫_Ω ⟨(u · ∇) v, w⟩ - (1/2) ∫_Ω ⟨(u · ∇) w, v⟩`. -/
def cSkw (u v w : E → E) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u v w -
    (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u w v
theorem cSkw_def : cSkw μ Ω = fun u v w ↦
    (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u v w -
      (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u w v := by rfl
@[simp] theorem cSkw_apply (u v w : E → E) : cSkw μ Ω u v w =
    (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u v w -
      (1 / 2 : ℝ) * TauCeti.PDE.convectiveTrilinear μ Ω u w v := by rfl

/-- Skew-symmetry of `cSkw` in its second and third arguments. -/
theorem cSkw_skew (u v w : E → E) : cSkw μ Ω u v w = -cSkw μ Ω u w v := by
  simp only [cSkw_apply]; ring

/-- Exact self-orthogonality `c_skw(u, v, v) = 0` for arbitrary transporting field `u`. -/
theorem cSkw_self (u v : E → E) : cSkw μ Ω u v v = 0 := by rw [cSkw_apply, sub_self]
theorem cSkw_zero_left (v w : E → E) : cSkw μ Ω 0 v w = 0 := by simp [cSkw_apply]
theorem cSkw_zero_middle (u w : E → E) : cSkw μ Ω u 0 w = 0 := by simp [cSkw_apply]
theorem cSkw_zero_right (u v : E → E) : cSkw μ Ω u v 0 = 0 := by simp [cSkw_apply]

end GenericCSkw

private theorem inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪gradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv]

private theorem int_bdd {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private theorem int_add {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x in Ω, f x + g x) = (∫ x in Ω, f x) + ∫ x in Ω, g x :=
  integral_add (int_bdd hbdd hf) (int_bdd hbdd hg)

private theorem int_sub {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x in Ω, f x - g x) = (∫ x in Ω, f x) - ∫ x in Ω, g x :=
  integral_sub (int_bdd hbdd hf) (int_bdd hbdd hg)

private theorem int_sum {ι : Type*} (s : Finset ι) {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (closure Ω)) :
    (∫ x in Ω, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Ω, f i x :=
  integral_finsetSum s fun i hi ↦ int_bdd hbdd (hf i hi)

private theorem diffAt_coord {a : Euc d → Euc d} {x : Euc d} (ha : DifferentiableAt ℝ a x)
    (i : Fin d) : DifferentiableAt ℝ (fun y ↦ a y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x ha

private theorem contDiff_coord {n : ℕ∞} {a : Euc d → Euc d} (ha : ContDiff ℝ n a) (i : Fin d) :
    ContDiff ℝ n (fun y ↦ a y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha

private theorem cont_dirConv {u v : Euc d → Euc d} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (TauCeti.PDE.directionalConvection u v) := by
  have heq : TauCeti.PDE.directionalConvection u v = fun x ↦ fderiv ℝ v x (u x) :=
    funext fun x ↦ TauCeti.PDE.directionalConvection_apply u v x
  rw [heq]; exact (hv.continuous_fderiv (by simp)).clm_apply hu.continuous

private theorem contDiff_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {ι : Type*} (s : Finset ι)
    {f : ι → E → F} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (0 : F))
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem cSkw_int_split {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {r : Euc d → ℝ} {v w : Euc d → Euc d}
    (hr : ContDiff ℝ 1 r) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    (∫ x in Ω, ⟪w x, (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ r y • v y) x • v x +
        r x • TauCeti.PDE.directionalConvection v v x⟫_ℝ) =
      cSkw volume Ω (fun y ↦ r y • v y) v w +
        (1 / 2 : ℝ) * ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ ⟪v y, w y⟫_ℝ • (r y • v y)) x := by
  let u := fun y ↦ r y • v y
  have hu : ContDiff ℝ 1 u := hr.smul hv
  let F := fun y ↦ ⟪v y, w y⟫_ℝ • u y
  have hF : ContDiff ℝ 1 F := (hv.inner ℝ hw).smul hu
  have hpt : ∀ x, ⟪w x, (1 / 2 : ℝ) • TauCeti.PDE.divVec u x • v x +
      r x • TauCeti.PDE.directionalConvection v v x⟫_ℝ =
      ((1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ) +
        (1 / 2 : ℝ) * TauCeti.PDE.divVec F x := fun x ↦ by
    have hrv : DifferentiableAt ℝ (fun y ↦ r y • v y) x :=
      (hr.differentiable (by simp) x).smul (hv.differentiable (by simp) x)
    have hvw := (hv.differentiable (by simp) x).hasFDerivAt.inner ℝ
      (hw.differentiable (by simp) x).hasFDerivAt
    rw [TauCeti.PDE.divVec_smul_fun hvw.differentiableAt hrv,
      inner_grad hvw.differentiableAt (r x • v x), hvw.fderiv]
    dsimp only [u]
    simp only [TauCeti.PDE.directionalConvection_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, map_smul, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (v x), smul_eq_mul]
    rw [real_inner_comm (fderiv ℝ v x (v x)) (w x)]; ring
  have hc1 : Continuous (fun x ↦
      (1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ) :=
    continuous_const.mul ((cont_dirConv hu hv).inner hw.continuous)
  have hc2 : Continuous (fun x ↦
      (1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ) :=
    continuous_const.mul ((cont_dirConv hu hw).inner hv.continuous)
  have hc3 : Continuous (fun x ↦ (1 / 2 : ℝ) * TauCeti.PDE.divVec F x) :=
    continuous_const.mul (TauCeti.PDE.continuous_divVec hF)
  rw [integral_congr_ae (Eventually.of_forall hpt),
    int_add hbdd (f := fun x ↦ (1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ -
      (1 / 2 : ℝ) * ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ)
      (hc1.continuousOn.sub hc2.continuousOn) hc3.continuousOn,
    int_sub hbdd hc1.continuousOn hc2.continuousOn,
    integral_const_mul, integral_const_mul, integral_const_mul,
    cSkw_apply, TauCeti.PDE.convectiveTrilinear_apply, TauCeti.PDE.convectiveTrilinear_apply]

/-- Smooth-domain integration-by-parts identity relating the alternative momentum convection term
`⟨w, (1/2) div(r v) v + r (v · ∇) v⟩` to `c_skw(r v, v, w)` plus the boundary integral on
`frontier Ω` (`∇ρDef` is the inward unit normal). -/
theorem cSkw_eq_momentum_convection_of_smoothDomain (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {r : Euc d → ℝ} {v w : Euc d → Euc d}
    (hr : ContDiff ℝ 1 r) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    ∫ x in Ω, ⟪w x, (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ r y • v y) x • v x +
        r x • TauCeti.PDE.directionalConvection v v x⟫_ℝ =
      cSkw volume Ω (fun y ↦ r y • v y) v w -
        (1 / 2 : ℝ) * ∫ x, ⟪v x, w x⟫_ℝ * ⟪r x • v x, gradient ρDef x⟫_ℝ
          ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hF : ContDiff ℝ 1 (fun y ↦ ⟪v y, w y⟫_ℝ • (r y • v y)) := (hv.inner ℝ hw).smul (hr.smul hv)
  rw [cSkw_int_split hΩ.isBounded hr hv hw,
    TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF]
  have hsurf : (∫ x, ⟪⟪v x, w x⟫_ℝ • (r x • v x), gradient ρDef x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure Ω) =
      ∫ x, ⟪v x, w x⟫_ℝ * ⟪r x • v x, gradient ρDef x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hsurf]; ring

/-- When `v` has vanishing normal component on `frontier Ω`, the alternative momentum convection
pairing equals `c_skw(r v, v, w)`. -/
theorem momentum_convection_eq_cSkw_of_zeroNormalFlux (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {r : Euc d → ℝ} {v w : Euc d → Euc d}
    (hr : ContDiff ℝ 1 r) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hflux : ∀ x ∈ frontier Ω, ⟪v x, gradient ρDef x⟫_ℝ = 0) :
    ∫ x in Ω, ⟪w x, (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ r y • v y) x • v x +
        r x • TauCeti.PDE.directionalConvection v v x⟫_ℝ =
      cSkw volume Ω (fun y ↦ r y • v y) v w := by
  rw [cSkw_eq_momentum_convection_of_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hr hv hw]
  have h0 : ∫ x, ⟪v x, w x⟫_ℝ * ⟪r x • v x, gradient ρDef x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure Ω = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change ⟪v x, w x⟫_ℝ * ⟪r x • v x, gradient ρDef x⟫_ℝ = 0
    rw [real_inner_smul_left, hflux x hx, mul_zero, mul_zero]
  rw [h0, mul_zero, sub_zero]

/-- Periodic hypercube `(0, L)^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def periodicBox (d : ℕ) (L : ℝ) : Set (Euc d) := {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) L}
theorem periodicBox_def (d : ℕ) (L : ℝ) :
    periodicBox d L = {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) L} := by rfl
@[simp] theorem mem_periodicBox_iff {L : ℝ} {x : Euc d} :
    x ∈ periodicBox d L ↔ ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) L := Iff.rfl

/-- Coordinatewise `L`-periodicity on `EuclideanSpace ℝ (Fin d)`. -/
def BoxPeriodic {α : Type*} (L : ℝ) (f : Euc d → α) : Prop :=
  ∀ i : Fin d, Function.Periodic f (EuclideanSpace.single i L)
@[simp] theorem boxPeriodic_iff {α : Type*} {L : ℝ} {f : Euc d → α} :
    BoxPeriodic L f ↔ ∀ i : Fin d, Function.Periodic f (EuclideanSpace.single i L) := Iff.rfl

theorem isOpen_periodicBox (d : ℕ) (L : ℝ) : IsOpen (periodicBox d L) := by
  have heq : periodicBox d L = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (0 : ℝ) L := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem isBounded_periodicBox (d : ℕ) (L : ℝ) : Bornology.IsBounded (periodicBox d L) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d * |L|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, |L| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi := mem_periodicBox_iff.mp hx i
    simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by
      simpa using abs_le.mpr ⟨by linarith [abs_nonneg L, le_abs_self L, hi.1],
        by linarith [le_abs_self L, hi.2]⟩)
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, |L| ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * |L| := by
        simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]

/-- On the periodic box `(0, L)^d`, `∫ divVec F = 0` for any `C¹` `L`-periodic vector field `F`.
-/
theorem integral_divVec_periodicBox_eq_zero {L : ℝ} (hL : 0 < L)
    {F : Euc d → Euc d} (hF : ContDiff ℝ 1 F) (hF_per : BoxPeriodic L F) :
    ∫ x in periodicBox d L, TauCeti.PDE.divVec F x = 0 := by
  simpa [periodicBox_def] using ibp_zeroNormalFlux_of_periodic_euclidean hL hF
    (contDiff_const (c := (1 : ℝ))) (boxPeriodic_iff.mp hF_per) (fun _ _ ↦ rfl)

/-- On the periodic box `(0, L)^d`, the alternative momentum convection pairing equals
`c_skw(r v, v, w)` for `C¹` `L`-periodic fields `(r, v, w)`. -/
theorem momentum_convection_eq_cSkw_of_periodic {L : ℝ} (hL : 0 < L)
    {r : Euc d → ℝ} {v w : Euc d → Euc d} (hr : ContDiff ℝ 1 r) (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hr_per : BoxPeriodic L r) (hv_per : BoxPeriodic L v)
    (hw_per : BoxPeriodic L w) :
    ∫ x in periodicBox d L, ⟪w x, (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ r y • v y) x • v x +
        r x • TauCeti.PDE.directionalConvection v v x⟫_ℝ =
      cSkw volume (periodicBox d L) (fun y ↦ r y • v y) v w := by
  have hF : ContDiff ℝ 1 (fun y ↦ ⟪v y, w y⟫_ℝ • (r y • v y)) := (hv.inner ℝ hw).smul (hr.smul hv)
  have hF_per : BoxPeriodic L (fun y ↦ ⟪v y, w y⟫_ℝ • (r y • v y)) :=
    boxPeriodic_iff.mpr fun i x ↦ by
      simp [boxPeriodic_iff.mp hr_per i x, boxPeriodic_iff.mp hv_per i x,
        boxPeriodic_iff.mp hw_per i x]
  rw [cSkw_int_split (isBounded_periodicBox d L) hr hv hw,
    integral_divVec_periodicBox_eq_zero hL hF hF_per, mul_zero, add_zero]

private theorem boxPeriodic_const {α : Type*} (L : ℝ) (c : α) :
    BoxPeriodic L (fun _ : Euc d ↦ c) :=
  boxPeriodic_iff.mpr fun _ _ ↦ rfl

private theorem boxPeriodic_smul {α β : Type*} [SMul α β] {L : ℝ} {c : Euc d → α}
    {f : Euc d → β} (hc : BoxPeriodic L c) (hf : BoxPeriodic L f) :
    BoxPeriodic L (fun x ↦ c x • f x) :=
  boxPeriodic_iff.mpr fun i x ↦ by
    simp only [boxPeriodic_iff.mp hc i x, boxPeriodic_iff.mp hf i x]

private theorem boxPeriodic_mul {α : Type*} [Mul α] {L : ℝ} {f g : Euc d → α}
    (hf : BoxPeriodic L f) (hg : BoxPeriodic L g) : BoxPeriodic L (fun x ↦ f x * g x) :=
  boxPeriodic_iff.mpr fun i x ↦ by
    simp only [boxPeriodic_iff.mp hf i x, boxPeriodic_iff.mp hg i x]

private theorem boxPeriodic_sum {ι α : Type*} [AddCommMonoid α] (s : Finset ι) {L : ℝ}
    {f : ι → Euc d → α} (hf : ∀ a ∈ s, BoxPeriodic L (f a)) :
    BoxPeriodic L (fun x ↦ ∑ a ∈ s, f a x) :=
  boxPeriodic_iff.mpr fun i x ↦ Finset.sum_congr rfl fun a ha ↦ boxPeriodic_iff.mp (hf a ha) i x

private theorem boxPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ} {f : Euc d → F} (hf : ContDiff ℝ 1 f) (hf_per : BoxPeriodic L f) :
    BoxPeriodic L (fderiv ℝ f) :=
  boxPeriodic_iff.mpr fun i x ↦ by
    have hd : HasFDerivAt (fun y ↦ f (y + EuclideanSpace.single i L))
        (fderiv ℝ f (x + EuclideanSpace.single i L)) x :=
      (hf.differentiable (by simp) (x + EuclideanSpace.single i L)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (EuclideanSpace.single i L))
    rw [show (fun y ↦ f (y + EuclideanSpace.single i L)) = f from
      funext fun y ↦ boxPeriodic_iff.mp hf_per i y] at hd
    exact hd.fderiv.symm

private theorem boxPeriodic_gradient {L : ℝ} {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_per : BoxPeriodic L f) : BoxPeriodic L (gradient f) :=
  boxPeriodic_iff.mpr fun i x ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_grad (hf.differentiable (by simp) _),
      inner_grad (hf.differentiable (by simp) _),
      boxPeriodic_iff.mp (boxPeriodic_fderiv hf hf_per) i x]

private theorem boxPeriodic_spatialVelGrad {L : ℝ} {u : Euc d → Euc d} (hu : ContDiff ℝ 1 u)
    (hu_per : BoxPeriodic L u) (i j : Fin d) :
    BoxPeriodic L (fun x ↦ spatialVelGrad u x i j) :=
  boxPeriodic_iff.mpr fun k x ↦ by
    simp only [spatialVelGrad_apply]
    have hfd := boxPeriodic_iff.mp (boxPeriodic_fderiv (contDiff_coord hu i)
      (boxPeriodic_iff.mpr fun a y ↦ congr_arg (fun w : Euc d ↦ w i)
        (boxPeriodic_iff.mp hu_per a y))) k x
    exact DFunLike.congr_fun hfd _

private theorem setInt_div_mul_neg_grad_periodic {L : ℝ} (hL : 0 < L) {F : Euc d → Euc d}
    {η : Euc d → ℝ} (hF : ContDiff ℝ 1 F) (hη : ContDiff ℝ 1 η) (hF_per : BoxPeriodic L F)
    (hη_per : BoxPeriodic L η) :
    ∫ x in periodicBox d L, TauCeti.PDE.divVec F x * η x =
      -(∫ x in periodicBox d L, ⟪F x, gradient η x⟫_ℝ) := by
  have hηF : ContDiff ℝ 1 (fun y ↦ η y • F y) := hη.smul hF
  have hgg := integral_divVec_periodicBox_eq_zero hL hηF (boxPeriodic_smul hη_per hF_per)
  have hpt : ∀ x, TauCeti.PDE.divVec (fun y ↦ η y • F y) x =
      ⟪F x, gradient η x⟫_ℝ + TauCeti.PDE.divVec F x * η x := fun x ↦ by
    rw [TauCeti.PDE.divVec_smul_fun (hη.differentiable (by simp) x)
      (hF.differentiable (by simp) x), real_inner_comm, mul_comm (η x)]
  simp_rw [hpt] at hgg
  have hηg := hη.continuous_gradient (by simp)
  rw [int_add (isBounded_periodicBox d L) (f := fun x ↦ ⟪F x, gradient η x⟫_ℝ)
      (g := fun x ↦ TauCeti.PDE.divVec F x * η x)
      (hF.continuous.inner hηg).continuousOn
    ((TauCeti.PDE.continuous_divVec hF).mul hη.continuous).continuousOn] at hgg
  linarith

/-- Weak `H¹` skew-symmetric convective trilinear form on `SobolevH1Vec Ω`. -/
def cSkwSobolev (Ω : Opens (Euc d)) (u : Euc d → Euc d)
    (v w : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
      u x j * TauCeti.PDE.w1pPartialDerivL j (v i) x * TauCeti.W1p.value (w i) x) -
    (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
      u x j * TauCeti.PDE.w1pPartialDerivL j (w i) x * TauCeti.W1p.value (v i) x)
theorem cSkwSobolev_def (Ω : Opens (Euc d)) : cSkwSobolev Ω = fun u v w ↦
    (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
        u x j * TauCeti.PDE.w1pPartialDerivL j (v i) x * TauCeti.W1p.value (w i) x) -
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
        u x j * TauCeti.PDE.w1pPartialDerivL j (w i) x * TauCeti.W1p.value (v i) x) := by rfl
@[simp] theorem cSkwSobolev_apply (Ω : Opens (Euc d)) (u : Euc d → Euc d)
    (v w : TauCeti.PDE.SobolevH1Vec Ω) : cSkwSobolev Ω u v w =
    (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
        u x j * TauCeti.PDE.w1pPartialDerivL j (v i) x * TauCeti.W1p.value (w i) x) -
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (Euc d)), ∑ i : Fin d, ∑ j : Fin d,
        u x j * TauCeti.PDE.w1pPartialDerivL j (w i) x * TauCeti.W1p.value (v i) x) := by rfl

theorem cSkwSobolev_skew (Ω : Opens (Euc d)) (u : Euc d → Euc d)
    (v w : TauCeti.PDE.SobolevH1Vec Ω) : cSkwSobolev Ω u v w = -cSkwSobolev Ω u w v := by
  simp only [cSkwSobolev_apply]; ring

theorem cSkwSobolev_self (Ω : Opens (Euc d)) (u : Euc d → Euc d)
    (v : TauCeti.PDE.SobolevH1Vec Ω) : cSkwSobolev Ω u v v = 0 := by
  rw [cSkwSobolev_apply, sub_self]

/-- Agreement of `cSkwSobolev` with `cSkw` when `v, w ∈ H¹(Ω)^d` represent differentiable vector
fields `v₀, w₀` on `Ω`. -/
theorem cSkwSobolev_eq_cSkw (Ω : Opens (Euc d)) (u : Euc d → Euc d)
    {v w : TauCeti.PDE.SobolevH1Vec Ω} {v₀ w₀ : Euc d → Euc d}
    (hv₀ : ∀ x ∈ (Ω : Set (Euc d)), DifferentiableAt ℝ v₀ x)
    (hw₀ : ∀ x ∈ (Ω : Set (Euc d)), DifferentiableAt ℝ w₀ x)
    (hv_val : ∀ i : Fin d, (TauCeti.W1p.value (v i) : Euc d → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Euc d))] fun x ↦ v₀ x i)
    (hv_grad : ∀ i : Fin d, (TauCeti.W1p.gradient (v i) : Euc d → Euc d)
      =ᵐ[volume.restrict (Ω : Set (Euc d))] gradient (fun x ↦ v₀ x i))
    (hw_val : ∀ i : Fin d, (TauCeti.W1p.value (w i) : Euc d → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Euc d))] fun x ↦ w₀ x i)
    (hw_grad : ∀ i : Fin d, (TauCeti.W1p.gradient (w i) : Euc d → Euc d)
      =ᵐ[volume.restrict (Ω : Set (Euc d))] gradient (fun x ↦ w₀ x i)) :
    cSkwSobolev Ω u v w = cSkw volume (Ω : Set (Euc d)) u v₀ w₀ := by
  have hint_side : ∀ {a b : TauCeti.PDE.SobolevH1Vec Ω} {a₀ b₀ : Euc d → Euc d},
      (∀ x ∈ (Ω : Set (Euc d)), DifferentiableAt ℝ a₀ x) →
      (∀ i : Fin d, (TauCeti.W1p.gradient (a i) : Euc d → Euc d)
        =ᵐ[volume.restrict (Ω : Set (Euc d))] gradient (fun x ↦ a₀ x i)) →
      (∀ i : Fin d, (TauCeti.W1p.value (b i) : Euc d → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Euc d))] fun x ↦ b₀ x i) →
      (∫ x in (Ω : Set _), ∑ i : Fin d, ∑ j : Fin d,
        u x j * TauCeti.PDE.w1pPartialDerivL j (a i) x * TauCeti.W1p.value (b i) x) =
        TauCeti.PDE.convectiveTrilinear volume (Ω : Set _) u a₀ b₀ := by
    intro a b a₀ b₀ ha₀ hag hbv
    rw [TauCeti.PDE.convectiveTrilinear_apply]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.mpr hag,
      ae_all_iff.mpr hbv, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr
        fun j ↦ TauCeti.PDE.w1pPartialDerivL_apply_ae j (a i)] with x hx hga hvb hpd
    have hu_sum : u x = ∑ j : Fin d, u x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hcomp_i : ∀ i : Fin d, (∑ j : Fin d, u x j *
        ⟪gradient (fun y ↦ a₀ y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
        (TauCeti.PDE.directionalConvection u a₀ x) i := fun i ↦ by
      have hlin : ∀ j : Fin d, ⟪gradient (fun y ↦ a₀ y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          (fderiv ℝ a₀ x (EuclideanSpace.single j (1 : ℝ))) i := fun j ↦ by
        rw [inner_grad (diffAt_coord (ha₀ x hx) i)]
        exact DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          (ha₀ x hx).hasFDerivAt).fderiv (EuclideanSpace.single j (1 : ℝ))
      simp_rw [hlin]; rw [TauCeti.PDE.directionalConvection_apply, show fderiv ℝ a₀ x (u x) =
          ∑ j : Fin d, u x j • fderiv ℝ a₀ x (EuclideanSpace.single j (1 : ℝ)) by
        conv_lhs => rw [hu_sum]
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _]
      simp [Finset.sum_apply]
    calc (∑ i : Fin d, ∑ j : Fin d,
          u x j * TauCeti.PDE.w1pPartialDerivL j (a i) x * TauCeti.W1p.value (b i) x)
        = ∑ i : Fin d, (∑ j : Fin d, u x j *
            ⟪gradient (fun y ↦ a₀ y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) * b₀ x i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hpd i j, hga i, hvb i]
      _ = ∑ i : Fin d, (TauCeti.PDE.directionalConvection u a₀ x) i * b₀ x i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcomp_i i]
      _ = ⟪TauCeti.PDE.directionalConvection u a₀ x, b₀ x⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
  rw [cSkwSobolev_apply, cSkw_apply, hint_side hv₀ hv_grad hw_val, hint_side hw₀ hw_grad hv_val]

end SpatialAndConvection


/-! ### 2. Boundary conditions, variational formulation, and strong-to-variational consistency -/

section VariationalDefinitions
variable {d N : ℕ}

/-- Partial derivative `∂_{φ_α} Ψ(φ, ∇φ)` of a Helmholtz free-energy density `Ψ`. -/
def partialPhiPsi (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) : ℝ :=
  fderiv ℝ (fun p ↦ Ψ p gφ) φ (Pi.single α 1)
theorem partialPhiPsi_def (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) :
    partialPhiPsi Ψ φ gφ = fun α ↦ fderiv ℝ (fun p ↦ Ψ p gφ) φ (Pi.single α 1) := by rfl
@[simp] theorem partialPhiPsi_apply (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) :
    partialPhiPsi Ψ φ gφ α = fderiv ℝ (fun p ↦ Ψ p gφ) φ (Pi.single α 1) := by rfl

/-- Gradient partial derivative `∂_{∇φ_α} Ψ(φ, ∇φ)` of a Helmholtz free-energy density `Ψ`. -/
def partialGradPsi (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) : Euc d :=
  gradient (fun q ↦ Ψ φ (Function.update gφ α q)) (gφ α)
theorem partialGradPsi_def (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) :
    partialGradPsi Ψ φ gφ = fun α ↦ gradient (fun q ↦ Ψ φ (Function.update gφ α q)) (gφ α) := by
  rfl
@[simp] theorem partialGradPsi_apply (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) :
    partialGradPsi Ψ φ gφ α = gradient (fun q ↦ Ψ φ (Function.update gφ α q)) (gφ α) := by rfl

/-- Cahn--Hilliard Helmholtz free-energy density `ψ₀(φ) + (ε₀ / 2) ∑_{α,β} κ_{αβ} ⟨∇φ_α, ∇φ_β⟩`. -/
def cahnHilliardHelmholtz (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) : ℝ := ψ₀ φ + gradientEnergy ε₀ κ gφ
theorem cahnHilliardHelmholtz_def (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) :
    cahnHilliardHelmholtz (d := d) ψ₀ ε₀ κ = fun φ gφ ↦ ψ₀ φ + gradientEnergy ε₀ κ gφ := by rfl
@[simp] theorem cahnHilliardHelmholtz_apply (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (gφ : Fin N → Euc d) :
    cahnHilliardHelmholtz ψ₀ ε₀ κ φ gφ = ψ₀ φ + gradientEnergy ε₀ κ gφ := by rfl

theorem partialPhiPsi_cahnHilliardHelmholtz (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) {φ : Fin N → ℝ} (hψ₀ : DifferentiableAt ℝ ψ₀ φ)
    (gφ : Fin N → Euc d) (α : Fin N) :
    partialPhiPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ) φ gφ α = fderiv ℝ ψ₀ φ (Pi.single α 1) := by
  simp only [partialPhiPsi_apply, cahnHilliardHelmholtz_apply]
  have hfd : HasFDerivAt (fun p ↦ ψ₀ p + gradientEnergy ε₀ κ gφ) (fderiv ℝ ψ₀ φ) φ := by
    simpa using hψ₀.hasFDerivAt.add_const (gradientEnergy ε₀ κ gφ)
  rw [hfd.fderiv]

theorem partialGradPsi_cahnHilliardHelmholtz (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    {κ : Fin N → Fin N → ℝ} (hκ : ∀ α β, κ α β = κ β α)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) :
    partialGradPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ) φ gφ α =
      ε₀ • ∑ β : Fin N, κ α β • gφ β := by
  simp only [partialGradPsi_apply, cahnHilliardHelmholtz_apply, gradientEnergy_apply]
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have hu : ∀ β : Fin N, HasFDerivAt (fun q : Euc d ↦ Function.update gφ α q β)
      (if β = α then ContinuousLinearMap.id ℝ (Euc d) else 0) (gφ α) := fun β ↦ by
    by_cases hβα : β = α
    · subst hβα
      have hs : (fun q ↦ Function.update gφ β q β) = fun q ↦ q :=
        funext fun q ↦ Function.update_self β q gφ
      rw [hs]; simp only [↓reduceIte]; exact hasFDerivAt_id (gφ β)
    · have hc : (fun q ↦ Function.update gφ α q β) = fun _ ↦ gφ β :=
        funext fun q ↦ Function.update_of_ne hβα q gφ
      rw [hc]; simpa [hβα] using hasFDerivAt_const (gφ β) (gφ α)
  have hsum : HasFDerivAt
      (fun q ↦ ∑ β : Fin N, ∑ γ : Fin N,
        κ β γ * ⟪Function.update gφ α q β, Function.update gφ α q γ⟫_ℝ)
      (∑ β : Fin N, ∑ γ : Fin N, κ β γ •
        (fderivInnerCLM ℝ (Function.update gφ α (gφ α) β, Function.update gφ α (gφ α) γ) ∘L
          ((if β = α then ContinuousLinearMap.id ℝ _ else 0).prod
            (if γ = α then ContinuousLinearMap.id ℝ _ else 0)))) (gφ α) :=
    HasFDerivAt.fun_sum fun β _ ↦ HasFDerivAt.fun_sum fun γ _ ↦ by
      simpa [smul_eq_mul] using ((hu β).inner ℝ (hu γ)).const_mul (κ β γ)
  refine ((hsum.const_mul (ε₀ / 2)).const_add (ψ₀ φ)).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    Function.update_eq_self, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hsplit : ∀ β γ : Fin N, κ β γ *
      (⟪gφ β, (if γ = α then ContinuousLinearMap.id ℝ _ else 0) h⟫_ℝ +
        ⟪(if β = α then ContinuousLinearMap.id ℝ _ else 0) h, gφ γ⟫_ℝ) =
      (if γ = α then κ β α * ⟪gφ β, h⟫_ℝ else 0) +
        (if β = α then κ α γ * ⟪gφ γ, h⟫_ℝ else 0) := fun β γ ↦ by
    by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp [hβ, hγ, real_inner_comm h]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have ha : (∑ β : Fin N, ∑ γ : Fin N, if γ = α then κ β α * ⟪gφ β, h⟫_ℝ else 0) =
      ∑ β : Fin N, κ α β * ⟪gφ β, h⟫_ℝ :=
    Finset.sum_congr rfl fun β _ ↦ by rw [Finset.sum_ite_eq' Finset.univ α]; simp [hκ β α]
  have hb : (∑ β : Fin N, ∑ γ : Fin N, if β = α then κ α γ * ⟪gφ γ, h⟫_ℝ else 0) =
      ∑ γ : Fin N, κ α γ * ⟪gφ γ, h⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.sum_ite_eq' Finset.univ α]; simp
  rw [ha, hb, real_inner_smul_left, sum_inner]; simp only [real_inner_smul_left]; ring

/-- Homogeneous capillarity Neumann boundary condition `∑_β κ_{αβ} ⟨∇φ_β, n⟩ = 0` on `frontier Ω`.
-/
def PhaseNeumannBC (Ω : Set (Euc d)) (nVec : Euc d → Euc d) (κ : Fin N → Fin N → ℝ)
    (φ : Fin N → Euc d → ℝ) : Prop :=
  ∀ (α : Fin N), ∀ x ∈ frontier Ω, ∑ β : Fin N, κ α β * ⟪gradient (φ β) x, nVec x⟫_ℝ = 0
@[simp] theorem phaseNeumannBC_iff {Ω : Set (Euc d)} {nVec : Euc d → Euc d}
    {κ : Fin N → Fin N → ℝ} {φ : Fin N → Euc d → ℝ} : PhaseNeumannBC Ω nVec κ φ ↔
    ∀ (α : Fin N), ∀ x ∈ frontier Ω, ∑ β : Fin N, κ α β * ⟪gradient (φ β) x, nVec x⟫_ℝ = 0 :=
  Iff.rfl

/-- Homogeneous diffusive-flux Neumann boundary condition `∑_β M_{αβ}(φ) ⟨∇g_β, n⟩ = 0` on
`frontier Ω`. -/
def ChemNeumannBC (Ω : Set (Euc d)) (nVec : Euc d → Euc d) (m : Fin N → Fin N → ℝ)
    (φ gPot : Fin N → Euc d → ℝ) : Prop :=
  ∀ (α : Fin N), ∀ x ∈ frontier Ω,
    ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ x) α β * ⟪gradient (gPot β) x, nVec x⟫_ℝ = 0
@[simp] theorem chemNeumannBC_iff {Ω : Set (Euc d)} {nVec : Euc d → Euc d}
    {m : Fin N → Fin N → ℝ} {φ gPot : Fin N → Euc d → ℝ} : ChemNeumannBC Ω nVec m φ gPot ↔
    ∀ (α : Fin N), ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ x) α β * ⟪gradient (gPot β) x, nVec x⟫_ℝ = 0 :=
  Iff.rfl

/-- Mixed no-slip / no-penetration velocity boundary condition on a partition
`frontier Ω = Γ₁ ∪ Γ₂`: `v = 0` on `Γ₁` and `⟨v, n⟩ = 0` on `Γ₂`. -/
def MixedVelocityBC (Ω Γ₁ Γ₂ : Set (Euc d)) (nVec v : Euc d → Euc d) : Prop :=
  frontier Ω = Γ₁ ∪ Γ₂ ∧ (∀ x ∈ Γ₁, v x = 0) ∧ (∀ x ∈ Γ₂, ⟪v x, nVec x⟫_ℝ = 0)
@[simp] theorem mixedVelocityBC_iff {Ω Γ₁ Γ₂ : Set (Euc d)} {nVec v : Euc d → Euc d} :
    MixedVelocityBC Ω Γ₁ Γ₂ nVec v ↔
      frontier Ω = Γ₁ ∪ Γ₂ ∧ (∀ x ∈ Γ₁, v x = 0) ∧ (∀ x ∈ Γ₂, ⟪v x, nVec x⟫_ℝ = 0) := Iff.rfl

/-- Any velocity field satisfying `MixedVelocityBC` has vanishing normal component everywhere on
`frontier Ω`. -/
theorem MixedVelocityBC.zeroNormalFlux {Ω Γ₁ Γ₂ : Set (Euc d)} {nVec v : Euc d → Euc d}
    (hv : MixedVelocityBC Ω Γ₁ Γ₂ nVec v) : ∀ x ∈ frontier Ω, ⟪v x, nVec x⟫_ℝ = 0 := by
  obtain ⟨hcov, h₁, h₂⟩ := mixedVelocityBC_iff.mp hv
  intro x hx; rw [hcov] at hx; rcases hx with hx₁ | hx₂
  · rw [h₁ x hx₁, inner_zero_left]
  · exact h₂ x hx₂

/-- Natural zero tangential shear-stress condition on the slip boundary part `Γ₂`: for every
tangential vector `u` (`⟨u, n⟩ = 0`), `⟨S n, u⟩ = 0`. Vacuously satisfied when `Γ₂ = ∅`. -/
def FreeSlipTractionBC (Γ₂ : Set (Euc d)) (nVec : Euc d → Euc d)
    (S : Euc d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ x ∈ Γ₂, ∀ u : Euc d, ⟪u, nVec x⟫_ℝ = 0 → ⟪matVecEuc (S x) (nVec x), u⟫_ℝ = 0
@[simp] theorem freeSlipTractionBC_iff {Γ₂ : Set (Euc d)} {nVec : Euc d → Euc d}
    {S : Euc d → Matrix (Fin d) (Fin d) ℝ} : FreeSlipTractionBC Γ₂ nVec S ↔
    ∀ x ∈ Γ₂, ∀ u : Euc d, ⟪u, nVec x⟫_ℝ = 0 → ⟪matVecEuc (S x) (nVec x), u⟫_ℝ = 0 := Iff.rfl
theorem freeSlipTractionBC_empty (nVec : Euc d → Euc d)
    (S : Euc d → Matrix (Fin d) (Fin d) ℝ) : FreeSlipTractionBC ∅ nVec S := by
  simp [freeSlipTractionBC_iff]

/-- Variational momentum balance equation at time `t` tested against `w`. -/
def VarMomentumEq (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (w : Euc d → Euc d) : Prop :=
  (∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ) +
    cSkw volume Ω (fun x ↦ totalDensity ρ (fun α ↦ φ α t x) • v t x) (v t) w +
    (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
        (spatialVelGrad w x)) -
    (∫ x in Ω, lam t x * TauCeti.PDE.divVec w x) +
    (∑ α : Fin N, ∫ x in Ω,
        φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ) +
    (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, w x⟫_ℝ) = 0
@[simp] theorem varMomentumEq_iff {Ω : Set (Euc d)} {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ}
    {jVec : Euc d} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {t : ℝ} {w : Euc d → Euc d} :
    VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w ↔
      (∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
            totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ) +
        cSkw volume Ω (fun x ↦ totalDensity ρ (fun α ↦ φ α t x) • v t x) (v t) w +
        (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
            (spatialVelGrad w x)) -
        (∫ x in Ω, lam t x * TauCeti.PDE.divVec w x) +
        (∑ α : Fin N, ∫ x in Ω,
            φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ) +
        (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, w x⟫_ℝ) = 0 := Iff.rfl

/-- Variational phase-transport equation for phase `α` at time `t` tested against `ψ`. -/
def VarPhaseEq (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (α : Fin N)
    (ψ : Euc d → ℝ) : Prop :=
  (∫ x in Ω, deriv (fun s ↦ φ α s x) t * ψ x) - (∫ x in Ω, φ α t x * ⟪v t x, gradient ψ x⟫_ℝ) +
    (ρ α)⁻¹ * ∑ β : Fin N, ∫ x in Ω,
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ = 0
@[simp] theorem varPhaseEq_iff {Ω : Set (Euc d)} {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {α : Fin N}
    {ψ : Euc d → ℝ} : VarPhaseEq Ω ρ m v φ gPot t α ψ ↔
      (∫ x in Ω, deriv (fun s ↦ φ α s x) t * ψ x) -
        (∫ x in Ω, φ α t x * ⟪v t x, gradient ψ x⟫_ℝ) +
        (ρ α)⁻¹ * ∑ β : Fin N, ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ = 0 :=
  Iff.rfl

/-- Variational quasi-incompressibility equation at time `t` tested against mean-free `q`. -/
def VarDivEq (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (q : Euc d → ℝ) : Prop :=
  (∫ x in Ω, TauCeti.PDE.divVec (v t) x * q x) +
    ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ = 0
@[simp] theorem varDivEq_iff {Ω : Set (Euc d)} {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {q : Euc d → ℝ} :
    VarDivEq Ω ρ m v φ gPot t q ↔ (∫ x in Ω, TauCeti.PDE.divVec (v t) x * q x) +
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ = 0 :=
  Iff.rfl

/-- Variational chemical-potential equation for phase `α` at time `t` tested against `ξ`. -/
def VarChemEq (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (gPot : Fin N → ℝ → Euc d → ℝ)
    (t : ℝ) (α : Fin N) (ξ : Euc d → ℝ) : Prop :=
  (∫ x in Ω, ρ α * gPot α t x * ξ x) -
    (∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
        gradient ξ x⟫_ℝ) -
    (∫ x in Ω, partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * ξ x) -
    (∫ x in Ω, lam t x * ξ x) = 0
@[simp] theorem varChemEq_iff {Ω : Set (Euc d)} {ρ : Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {t : ℝ} {α : Fin N} {ξ : Euc d → ℝ} :
    VarChemEq Ω ρ Ψ φ lam gPot t α ξ ↔ (∫ x in Ω, ρ α * gPot α t x * ξ x) -
      (∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
          gradient ξ x⟫_ℝ) -
      (∫ x in Ω, partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * ξ x) -
      (∫ x in Ω, lam t x * ξ x) = 0 := Iff.rfl

/-- Combined variational formulation at time `t` on a domain `Ω` with velocity boundary partition
`frontier Ω = Γ₁ ∪ Γ₂` and boundary normal `nVec`: holds for all `C¹` test functions `(ψ, ξ, w, q)`
with `w` satisfying `MixedVelocityBC` and `q` mean-free on `Ω`. -/
def SolvesVariationalNSCH (Ω Γ₁ Γ₂ : Set (Euc d)) (nVec : Euc d → Euc d) (ρ : Fin N → ℝ)
    (ν barLam gGrav : ℝ) (jVec : Euc d) (m : Fin N → Fin N → ℝ)
    (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (gPot : Fin N → ℝ → Euc d → ℝ)
    (t : ℝ) : Prop :=
  (∀ w, ContDiff ℝ 1 w → MixedVelocityBC Ω Γ₁ Γ₂ nVec w →
      VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w) ∧
    (∀ α ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) ∧
    (∀ q, ContDiff ℝ 1 q → (∫ x in Ω, q x) = 0 → VarDivEq Ω ρ m v φ gPot t q) ∧
    (∀ α ξ, ContDiff ℝ 1 ξ → VarChemEq Ω ρ Ψ φ lam gPot t α ξ)
@[simp] theorem solvesVariationalNSCH_iff {Ω Γ₁ Γ₂ : Set (Euc d)} {nVec : Euc d → Euc d}
    {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin N → Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} :
    SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec ρ ν barLam gGrav jVec m Ψ v φ lam gPot t ↔
      (∀ w, ContDiff ℝ 1 w → MixedVelocityBC Ω Γ₁ Γ₂ nVec w →
          VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w) ∧
        (∀ α ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) ∧
        (∀ q, ContDiff ℝ 1 q → (∫ x in Ω, q x) = 0 → VarDivEq Ω ρ m v φ gPot t q) ∧
        (∀ α ξ, ContDiff ℝ 1 ξ → VarChemEq Ω ρ Ψ φ lam gPot t α ξ) := Iff.rfl

/-- Periodic hypercube variational formulation at time `t` on `Ω = periodicBox d L` (`(0, L)^d`,
boundary condition (A)): holds for all `C¹`, coordinatewise `L`-periodic test functions
`(w, ψ, q, ξ)` with `q` mean-free on `(0, L)^d`. -/
def SolvesPeriodicVariationalNSCH (d : ℕ) (L : ℝ) (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ)
    (jVec : Euc d) (m : Fin N → Fin N → ℝ) (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : Prop :=
  (∀ w, ContDiff ℝ 1 w → BoxPeriodic L w →
      VarMomentumEq (periodicBox d L) ρ ν barLam gGrav jVec v φ lam gPot t w) ∧
    (∀ α ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) ∧
    (∀ q, ContDiff ℝ 1 q → BoxPeriodic L q → (∫ x in periodicBox d L, q x) = 0 →
      VarDivEq (periodicBox d L) ρ m v φ gPot t q) ∧
    (∀ α ξ, ContDiff ℝ 1 ξ → BoxPeriodic L ξ →
      VarChemEq (periodicBox d L) ρ Ψ φ lam gPot t α ξ)
@[simp] theorem solvesPeriodicVariationalNSCH_iff {d : ℕ} {L : ℝ} {ρ : Fin N → ℝ}
    {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin N → Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} :
    SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m Ψ v φ lam gPot t ↔
      (∀ w, ContDiff ℝ 1 w → BoxPeriodic L w →
        VarMomentumEq (periodicBox d L) ρ ν barLam gGrav jVec v φ lam gPot t w) ∧
      (∀ α ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
        VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) ∧
      (∀ q, ContDiff ℝ 1 q → BoxPeriodic L q → (∫ x in periodicBox d L, q x) = 0 →
        VarDivEq (periodicBox d L) ρ m v φ gPot t q) ∧
      (∀ α ξ, ContDiff ℝ 1 ξ → BoxPeriodic L ξ →
        VarChemEq (periodicBox d L) ρ Ψ φ lam gPot t α ξ) := Iff.rfl

end VariationalDefinitions

section StrongToVariational
variable {d N : ℕ}

private theorem setInt_div_mul_neg_grad (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {F : Euc d → Euc d} {η : Euc d → ℝ} (hF : ContDiff ℝ 1 F) (hη : ContDiff ℝ 1 η)
    (hflux : ∀ x ∈ frontier Ω, η x * ⟪F x, gradient ρDef x⟫_ℝ = 0) :
    ∫ x in Ω, TauCeti.PDE.divVec F x * η x = -(∫ x in Ω, ⟪F x, gradient η x⟫_ℝ) := by
  have hηF : ContDiff ℝ 1 (fun y ↦ η y • F y) := hη.smul hF
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hηF
  have hsurf : (∫ x, ⟪η x • F x, gradient ρDef x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change ⟪η x • F x, gradient ρDef x⟫_ℝ = 0
    rw [real_inner_smul_left, hflux x hx]
  rw [hsurf, neg_zero] at hgg
  have hpt : ∀ x, TauCeti.PDE.divVec (fun y ↦ η y • F y) x =
      ⟪F x, gradient η x⟫_ℝ + TauCeti.PDE.divVec F x * η x := fun x ↦ by
    rw [TauCeti.PDE.divVec_smul_fun (hη.differentiable (by simp) x)
      (hF.differentiable (by simp) x), real_inner_comm, mul_comm (η x)]
  simp_rw [hpt] at hgg
  have hηg := hη.continuous_gradient (by simp)
  rw [int_add hΩ.isBounded (f := fun x ↦ ⟪F x, gradient η x⟫_ℝ)
      (g := fun x ↦ TauCeti.PDE.divVec F x * η x)
      (hF.continuous.inner hηg).continuousOn
    ((TauCeti.PDE.continuous_divVec hF).mul hη.continuous).continuousOn] at hgg
  linarith

private theorem divVec_matTranspose_mul {S : Euc d → Matrix (Fin d) (Fin d) ℝ}
    {w : Euc d → Euc d} {x : Euc d} (hS : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hw : DifferentiableAt ℝ w x) :
    TauCeti.PDE.divVec (fun y ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, S y i j * w y i) x =
      ⟪rowDivMatrix S x, w x⟫_ℝ + frobeniusInner (S x) (spatialVelGrad w x) := by
  have hF_diff : DifferentiableAt ℝ
      (fun y : Euc d ↦ WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, S y i j * w y i) x := by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_differentiableAt_iff]
    refine differentiableAt_pi.mpr fun j ↦ ?_
    change DifferentiableAt ℝ (fun y ↦ ∑ i : Fin d, S y i j * w y i) x
    exact DifferentiableAt.fun_sum fun i _ ↦ (hS i j).fun_mul (diffAt_coord hw i)
  have hrow_diff : ∀ i : Fin d, DifferentiableAt ℝ
      (fun y : Euc d ↦ WithLp.toLp 2 fun j : Fin d ↦ S y i j) x := fun i ↦ by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_differentiableAt_iff]
    exact differentiableAt_pi.mpr fun j ↦ hS i j
  have hfd_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Euc d → ℝ) (v : Euc d),
      (∀ i ∈ s, DifferentiableAt ℝ (g i) x) →
      fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y) x v = ∑ i ∈ s, fderiv ℝ (g i) x v := by
    intro s g v hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun y ↦ ∑ i ∈ insert a s, g i y) = fun y ↦ g a y + ∑ i ∈ s, g i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [heq, fderiv_fun_add (hg a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
        add_apply, Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y : Euc d ↦ ∑ i : Fin d, S y i j * w y i) x (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j 1) * w x i +
          S x i j * fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1)) := fun j ↦ by
    rw [hfd_sum Finset.univ (fun i y ↦ S y i j * w y i) _
      (fun i _ ↦ (hS i j).fun_mul (diffAt_coord hw i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fun_mul (hS i j) (diffAt_coord hw i)]; simp [smul_eq_mul]; ring
  rw [TauCeti.PDE.divVec_eq_sum_single hF_diff]
  simp_rw [hterm]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [rowDivMatrix_apply, TauCeti.PDE.divVec_eq_sum_single (hrow_diff i), mul_comm]
  · simp only [frobeniusInner_apply, spatialVelGrad_apply]

private theorem contDiff_viscousStress_grad (ν barLam : ℝ) {u : Euc d → Euc d}
    (hu : ContDiff ℝ 2 u) (i j : Fin d) :
    ContDiff ℝ 1 (fun x ↦ viscousStress ν barLam (spatialVelGrad u x) i j) := by
  have hp : ∀ a b : Fin d, ContDiff ℝ 1 (fun x ↦ spatialVelGrad u x a b) := fun a b ↦
    ((contDiff_coord hu a).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := EuclideanSpace.single b (1 : ℝ)))
  simp only [viscousStress_apply, Matrix.trace, Matrix.diag]
  exact (contDiff_const (c := ν)).mul (((hp i j).add (hp j i)).add
    ((contDiff_const (c := barLam)).mul ((contDiff_sum Finset.univ fun k _ ↦ hp k k).mul
      (contDiff_const (c := if i = j then 1 else 0)))))

private theorem grad_linear_comb {c : ℝ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c * f y - g y) x = c • gradient f x - gradient g x := by
  have h1 : (fun y ↦ c * f y) = c • f := rfl
  rw [show (fun y ↦ c * f y - g y) = (fun y ↦ c * f y) - g from rfl,
    TauCeti.gradient_sub (hf.const_mul c) hg, h1, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial]

private theorem varMomentumEq_of_strong {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} {w : Euc d → Euc d}
    (hv_reg : ContDiff ℝ 2 (v t))
    (hdtv_cont : Continuous (fun x ↦ deriv (fun s ↦ v s x) t))
    (hφ_reg : ∀ α : Fin N, ContDiff ℝ 1 (φ α t))
    (hdtrho_cont : Continuous (fun x ↦ deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 2 (gPot α t))
    (hw : ContDiff ℝ 1 w)
    (hconv : ∫ x in Ω, ⟪w x,
        (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
          v t x +
        totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x⟫_ℝ =
      cSkw volume Ω (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) (v t) w)
    (hvisc : -(∫ x in Ω,
        ⟪rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)) x, w x⟫_ℝ) =
      ∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
        (spatialVelGrad w x))
    (hpress : (∫ x in Ω, ⟪gradient (lam t) x, w x⟫_ℝ) =
      -(∫ x in Ω, lam t x * TauCeti.PDE.divVec w x))
    (hmom : ∀ x ∈ Ω,
      (1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
        (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
          v t x +
        totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x +
        (∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
        (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x -
        rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)) x +
        (totalDensity ρ (fun α ↦ φ α t x) * gGrav) • jVec = 0) :
    VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w := by
  rw [varMomentumEq_iff]
  have hv_c1 : ContDiff ℝ 1 (v t) := hv_reg.of_le (by norm_num)
  have hrho_c1 : ContDiff ℝ 1 (fun x ↦ totalDensity ρ (fun α ↦ φ α t x)) := by
    simp only [totalDensity_apply]
    exact contDiff_sum Finset.univ fun α _ ↦ (contDiff_const (c := ρ α)).mul (hφ_reg α)
  have hg_c1 : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t) := fun α ↦ (hg_reg α).of_le (by norm_num)
  have hg_grad_c1 : ∀ α : Fin N, ContDiff ℝ 1 (gradient (gPot α t)) := fun α ↦
    (hg_reg α).gradient_right (by norm_num)
  have hlam_grad_c : Continuous (gradient (lam t)) := hlam_reg.continuous_gradient (by simp)
  let S := fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)
  have hS_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ S y i j) :=
    contDiff_viscousStress_grad ν barLam hv_reg
  have hrow_cont : Continuous (rowDivMatrix S) := by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuous_iff]
    refine continuous_pi fun i ↦ TauCeti.PDE.continuous_divVec ?_
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_contDiff_iff]
    exact contDiff_pi.mpr fun j ↦ hS_c1 i j
  have hgrad_diff : ∀ α x, gradient (fun y ↦ ρ α * gPot α t y - lam t y) x =
      ρ α • gradient (gPot α t) x - gradient (lam t) x := fun α x ↦
    grad_linear_comb ((hg_c1 α).differentiable (by simp) x)
      (hlam_reg.differentiable (by simp) x)
  let A1 := fun x ↦ ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
    totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ
  let A2 := fun x ↦ ⟪w x,
    (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
      v t x +
      totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x⟫_ℝ
  let A3 := fun x ↦ -⟪rowDivMatrix S x, w x⟫_ℝ
  let A4 := fun x ↦ ⟪gradient (lam t) x, w x⟫_ℝ
  let A5 := fun (α : Fin N) (x : Euc d) ↦
    φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, w x⟫_ℝ
  let A6 := fun x ↦ totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, w x⟫_ℝ
  have hsplit_pt : ∀ x,
      ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
          totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
          (1 / 2 : ℝ) •
            TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x +
          totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x +
          (∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
          (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x -
          rowDivMatrix S x +
          (totalDensity ρ (fun α ↦ φ α t x) * gGrav) • jVec, w x⟫_ℝ =
        ((((A1 x + A2 x) + A3 x) + A4 x) + ∑ α : Fin N, A5 α x) + A6 x := fun x ↦ by
    have hcp : ⟪(∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
        (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x, w x⟫_ℝ =
        A4 x + ∑ α : Fin N, A5 α x := by
      simp only [A4, A5, hgrad_diff, partialDensity_apply, inner_add_left, sum_inner,
        real_inner_smul_left, inner_sub_left, sub_mul, one_mul, Finset.sum_mul]
      have hs : (∑ α : Fin N, φ α t x * (ρ α * ⟪gradient (gPot α t) x, w x⟫_ℝ -
          ⟪gradient (lam t) x, w x⟫_ℝ)) =
          (∑ α : Fin N, ρ α * φ α t x * ⟪gradient (gPot α t) x, w x⟫_ℝ) -
            ∑ α : Fin N, φ α t x * ⟪gradient (lam t) x, w x⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hs]; ring
    have hc2 : ⟪(1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦
          totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x, w x⟫_ℝ +
        ⟪totalDensity ρ (fun α ↦ φ α t x) •
          TauCeti.PDE.directionalConvection (v t) (v t) x, w x⟫_ℝ = A2 x := by
      simp only [A2, inner_add_right, real_inner_comm (w x)]
    have hc1 : ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x,
          w x⟫_ℝ +
        ⟪totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, w x⟫_ℝ = A1 x := by
      simp only [A1, inner_add_left]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hcp hc2 hc1 ⊢
    dsimp only [A3, A4, A5, A6] at *; linarith
  have hzero_int : ∫ x in Ω,
      ((((A1 x + A2 x) + A3 x) + A4 x) + ∑ α : Fin N, A5 α x) + A6 x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [← hsplit_pt x, hmom x hx, inner_zero_left]
  have hrc := hrho_c1.continuous
  have hvc := hv_c1.continuous
  have hwc := hw.continuous
  have hφc : ∀ α, Continuous (φ α t) := fun α ↦ (hφ_reg α).continuous
  have hdv_rv := TauCeti.PDE.continuous_divVec (hrho_c1.smul hv_c1)
  have hdc := cont_dirConv hv_c1 hv_c1
  have hggc : ∀ α, Continuous (gradient (gPot α t)) := fun α ↦ (hg_grad_c1 α).continuous
  have hcA1 : Continuous A1 := by dsimp only [A1]; fun_prop
  have hcA2 : Continuous A2 := by dsimp only [A2]; fun_prop
  have hcA3 : Continuous A3 := (hrow_cont.inner hwc).neg
  have hcA4 : Continuous A4 := hlam_grad_c.inner hwc
  have hcontA5 : ∀ α : Fin N, Continuous (A5 α) := fun α ↦ by
    have hgc : Continuous (gradient (fun y ↦ ρ α * gPot α t y - lam t y)) := by
      rw [funext (hgrad_diff α)]; fun_prop
    dsimp only [A5]; fun_prop
  have hcA5 : Continuous (fun x ↦ ∑ α : Fin N, A5 α x) := by fun_prop
  have hcA6 : Continuous A6 := by dsimp only [A6]; fun_prop
  rw [int_add hbdd (f := fun x ↦ (((A1 x + A2 x) + A3 x) + A4 x) + ∑ α : Fin N, A5 α x)
        ((((hcA1.continuousOn.add hcA2.continuousOn).add hcA3.continuousOn).add
          hcA4.continuousOn).add hcA5.continuousOn) hcA6.continuousOn,
    int_add hbdd (f := fun x ↦ ((A1 x + A2 x) + A3 x) + A4 x)
      (((hcA1.continuousOn.add hcA2.continuousOn).add hcA3.continuousOn).add hcA4.continuousOn)
      hcA5.continuousOn,
    int_add hbdd (f := fun x ↦ (A1 x + A2 x) + A3 x)
      ((hcA1.continuousOn.add hcA2.continuousOn).add hcA3.continuousOn) hcA4.continuousOn,
    int_add hbdd (f := fun x ↦ A1 x + A2 x)
      (hcA1.continuousOn.add hcA2.continuousOn) hcA3.continuousOn,
    int_add hbdd hcA1.continuousOn hcA2.continuousOn,
    int_sum Finset.univ hbdd fun α _ ↦ (hcontA5 α).continuousOn] at hzero_int
  have hA3_eq : (∫ x in Ω, A3 x) = ∫ x in Ω, frobeniusInner (S x) (spatialVelGrad w x) := by
    dsimp only [A3, S]; rw [integral_neg]; exact hvisc
  rw [hconv, hA3_eq, hpress] at hzero_int; linarith

private theorem varPhaseEq_of_strong {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {α : Fin N} {ψ : Euc d → ℝ}
    (hv_c1 : ContDiff ℝ 1 (v t)) (hφ_reg : ContDiff ℝ 1 (φ α t))
    (hdtφ_cont : Continuous (fun x ↦ deriv (fun s ↦ φ α s x) t))
    (hJ_c1 : ContDiff ℝ 1
      (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α))
    (hψ : ContDiff ℝ 1 ψ)
    (hadv : (∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x * ψ x) =
      -(∫ x in Ω, φ α t x * ⟪v t x, gradient ψ x⟫_ℝ))
    (hibp_J : (∫ x in Ω, TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * ψ x) =
      ∑ β : Fin N, ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient ψ x⟫_ℝ)
    (hphase : ∀ x ∈ Ω,
      deriv (fun s ↦ φ α s x) t + TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x +
        (ρ α)⁻¹ * TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0) :
    VarPhaseEq Ω ρ m v φ gPot t α ψ := by
  rw [varPhaseEq_iff]
  have hF_adv : ContDiff ℝ 1 (fun y ↦ φ α t y • v t y) := hφ_reg.smul hv_c1
  have hzero_int : ∫ x in Ω, (deriv (fun s ↦ φ α s x) t +
      TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x +
      (ρ α)⁻¹ * TauCeti.PDE.divVec (fun y ↦ diffusiveFlux m
        (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x) * ψ x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hphase x hx, zero_mul]
  simp_rw [add_mul, mul_assoc] at hzero_int
  have hc1 : Continuous (fun x ↦ deriv (fun s ↦ φ α s x) t * ψ x) := hdtφ_cont.mul hψ.continuous
  have hc2 : Continuous (fun x ↦ TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x * ψ x) :=
    (TauCeti.PDE.continuous_divVec hF_adv).mul hψ.continuous
  have hc3 : Continuous (fun x ↦ (ρ α)⁻¹ * (TauCeti.PDE.divVec (fun y ↦ diffusiveFlux m
      (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * ψ x)) :=
    continuous_const.mul ((TauCeti.PDE.continuous_divVec hJ_c1).mul hψ.continuous)
  rw [int_add hbdd (f := fun x ↦ deriv (fun s ↦ φ α s x) t * ψ x +
        TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x * ψ x)
      (hc1.continuousOn.add hc2.continuousOn) hc3.continuousOn,
    int_add hbdd hc1.continuousOn hc2.continuousOn,
    integral_const_mul, hadv, hibp_J] at hzero_int; linarith

private theorem varDivEq_of_strong {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {q : Euc d → ℝ}
    (hv_c1 : ContDiff ℝ 1 (v t))
    (hJ_c1 : ∀ α : Fin N, ContDiff ℝ 1
      (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α))
    (hq : ContDiff ℝ 1 q)
    (hibp_J : ∀ α : Fin N, (∫ x in Ω, TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * q x) =
      ∑ β : Fin N, ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ)
    (hdiv : ∀ x ∈ Ω,
      TauCeti.PDE.divVec (v t) x + ∑ α : Fin N, (ρ α)⁻¹ * TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0) :
    VarDivEq Ω ρ m v φ gPot t q := by
  rw [varDivEq_iff]
  have hzero_int : ∫ x in Ω, (TauCeti.PDE.divVec (v t) x +
      ∑ α : Fin N, (ρ α)⁻¹ * TauCeti.PDE.divVec (fun y ↦ diffusiveFlux m
        (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x) * q x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hdiv x hx, zero_mul]
  simp_rw [add_mul, Finset.sum_mul, mul_assoc] at hzero_int
  have hc1 : Continuous (fun x ↦ TauCeti.PDE.divVec (v t) x * q x) :=
    (TauCeti.PDE.continuous_divVec hv_c1).mul hq.continuous
  have hcont2 : ∀ α : Fin N, Continuous (fun x ↦ (ρ α)⁻¹ * (TauCeti.PDE.divVec
      (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * q x)) :=
    fun α ↦ continuous_const.mul ((TauCeti.PDE.continuous_divVec (hJ_c1 α)).mul hq.continuous)
  have hc2_sum : Continuous (fun x ↦ ∑ α : Fin N, (ρ α)⁻¹ * (TauCeti.PDE.divVec
      (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * q x)) :=
    by fun_prop
  rw [int_add hbdd hc1.continuousOn hc2_sum.continuousOn,
    int_sum Finset.univ hbdd fun α _ ↦ (hcont2 α).continuousOn] at hzero_int
  have hsum_eq : (∑ α : Fin N, ∫ x in Ω, (ρ α)⁻¹ * (TauCeti.PDE.divVec (fun y ↦ diffusiveFlux m
        (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * q x)) =
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ :=
    Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, hibp_J α, Finset.mul_sum]
  rw [hsum_eq] at hzero_int; exact hzero_int

private theorem varChemEq_of_strong {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {ρ : Fin N → ℝ} {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ} {α : Fin N} {ξ : Euc d → ℝ}
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ContDiff ℝ 2 (gPot α t))
    (hdPsiPhi_cont : Continuous
      (fun x ↦ partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hdPsiGrad_reg : ContDiff ℝ 1
      (fun x ↦ partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hξ : ContDiff ℝ 1 ξ)
    (hcap : (∫ x in Ω, TauCeti.PDE.divVec
        (fun y ↦ partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) x * ξ x) =
      -(∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
        gradient ξ x⟫_ℝ))
    (hchem : ∀ x ∈ Ω,
      ρ α * gPot α t x -
        partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α +
        TauCeti.PDE.divVec
          (fun y ↦ partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) x -
        lam t x = 0) :
    VarChemEq Ω ρ Ψ φ lam gPot t α ξ := by
  rw [varChemEq_iff]
  let Pα := fun y ↦ partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α
  have hzero_int : ∫ x in Ω, (ρ α * gPot α t x -
      partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α +
      TauCeti.PDE.divVec Pα x - lam t x) * ξ x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hchem x hx, zero_mul]
  simp_rw [sub_mul, add_mul, sub_mul] at hzero_int
  have hc1 : Continuous (fun x ↦ ρ α * gPot α t x * ξ x) :=
    (continuous_const.mul hg_reg.continuous).mul hξ.continuous
  have hc2 : Continuous (fun x ↦
      partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * ξ x) :=
    hdPsiPhi_cont.mul hξ.continuous
  have hc3 : Continuous (fun x ↦ TauCeti.PDE.divVec Pα x * ξ x) :=
    (TauCeti.PDE.continuous_divVec hdPsiGrad_reg).mul hξ.continuous
  have hc4 : Continuous (fun x ↦ lam t x * ξ x) := hlam_reg.continuous.mul hξ.continuous
  rw [int_sub hbdd (f := fun x ↦ ρ α * gPot α t x * ξ x -
        partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * ξ x +
        TauCeti.PDE.divVec Pα x * ξ x)
      ((hc1.continuousOn.sub hc2.continuousOn).add hc3.continuousOn) hc4.continuousOn,
    int_add hbdd (f := fun x ↦ ρ α * gPot α t x * ξ x -
        partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * ξ x)
      (hc1.continuousOn.sub hc2.continuousOn) hc3.continuousOn,
    int_sub hbdd hc1.continuousOn hc2.continuousOn, hcap] at hzero_int
  linarith

private theorem contDiff_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → Euc d → ℝ}
    (hφ : ∀ α, ContDiff ℝ 1 (φ α)) : ContDiff ℝ 1 (fun x ↦ totalDensity ρ (fun α ↦ φ α x)) := by
  simp only [totalDensity_apply]
  exact contDiff_sum Finset.univ fun α _ ↦ (contDiff_const (c := ρ α)).mul (hφ α)

private theorem contDiff_mobilityMatrix (m : Fin N → Fin N → ℝ) {φ : Fin N → Euc d → ℝ}
    (hφ : ∀ α, ContDiff ℝ 1 (φ α)) (α β : Fin N) :
    ContDiff ℝ 1 (fun y ↦ mobilityMatrix m (fun γ ↦ φ γ y) α β) := by
  simp only [mobilityMatrix_apply]
  by_cases hαβ : α = β <;> simp only [hαβ, ↓reduceIte]
  · exact (hφ β).mul (contDiff_sum _ fun γ _ ↦ (contDiff_const (c := m β γ)).mul (hφ γ))
  · exact ((contDiff_const (c := -m α β)).mul (hφ α)).mul (hφ β)

private theorem contDiff_diffusiveFlux (m : Fin N → Fin N → ℝ) {φ g : Fin N → Euc d → ℝ}
    (hφ : ∀ α, ContDiff ℝ 1 (φ α)) (hg : ∀ α, ContDiff ℝ 2 (g α)) (α : Fin N) :
    ContDiff ℝ 1 (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ y) (fun β ↦ gradient (g β) y) α) := by
  have hg_g : ∀ β : Fin N, ContDiff ℝ 1 (gradient (g β)) :=
    fun β ↦ (hg β).gradient_right (by norm_num)
  simp only [diffusiveFlux_eq]
  exact (contDiff_sum Finset.univ fun β _ ↦ (contDiff_mobilityMatrix m hφ α β).smul (hg_g β)).neg

private theorem hibp_diffusiveFlux {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    (m : Fin N → Fin N → ℝ) {φ g : Fin N → Euc d → ℝ} {η : Euc d → ℝ}
    (hφ : ∀ α, ContDiff ℝ 1 (φ α)) (hg : ∀ α, ContDiff ℝ 2 (g α)) (hη : ContDiff ℝ 1 η) (α : Fin N)
    (hneg : (∫ x in Ω, TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ y) (fun β ↦ gradient (g β) y) α) x * η x) =
      -(∫ x in Ω, ⟪diffusiveFlux m (fun γ ↦ φ γ x) (fun β ↦ gradient (g β) x) α,
        gradient η x⟫_ℝ)) :
    (∫ x in Ω, TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ y) (fun β ↦ gradient (g β) y) α) x * η x) =
      ∑ β : Fin N, ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ x) α β * ⟪gradient (g β) x, gradient η x⟫_ℝ := by
  rw [hneg, ← integral_neg]
  have hpt : ∀ x, -⟪diffusiveFlux m (fun γ ↦ φ γ x) (fun β ↦ gradient (g β) x) α,
      gradient η x⟫_ℝ = ∑ β : Fin N,
        mobilityMatrix m (fun γ ↦ φ γ x) α β * ⟪gradient (g β) x, gradient η x⟫_ℝ := fun x ↦ by
    rw [diffusiveFlux_eq, inner_neg_left, neg_neg, sum_inner]; simp only [real_inner_smul_left]
  simp_rw [hpt]
  exact integral_finsetSum Finset.univ fun β _ ↦ int_bdd hbdd
    ((contDiff_mobilityMatrix m hφ α β).continuous.mul
      (((hg β).continuous_gradient (by norm_num)).inner
        (hη.continuous_gradient (by simp)))).continuousOn

private theorem contDiff_FSw (ν barLam : ℝ) {u w : Euc d → Euc d} (hu : ContDiff ℝ 2 u)
    (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (fun y ↦ WithLp.toLp 2 fun j : Fin d ↦
      ∑ i : Fin d, viscousStress ν barLam (spatialVelGrad u y) i j * w y i) := by
  rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_contDiff_iff]
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ 1
    (fun y ↦ ∑ i : Fin d, viscousStress ν barLam (spatialVelGrad u y) i j * w y i)
  exact contDiff_sum Finset.univ fun i _ ↦
    (contDiff_viscousStress_grad ν barLam hu i j).mul (contDiff_coord hw i)

private theorem viscous_ibp_of_div_FSw_zero {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    (ν barLam : ℝ) {u w : Euc d → Euc d} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w)
    (hgg : ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ WithLp.toLp 2 fun j : Fin d ↦
      ∑ i : Fin d, viscousStress ν barLam (spatialVelGrad u y) i j * w y i) x = 0) :
    -(∫ x in Ω, ⟪rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad u y)) x,
        w x⟫_ℝ) =
      ∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad u x))
        (spatialVelGrad w x) := by
  let S := fun y ↦ viscousStress ν barLam (spatialVelGrad u y)
  have hS_c1 := contDiff_viscousStress_grad ν barLam hu
  have hrow_cont : Continuous (rowDivMatrix S) := by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuous_iff]
    refine continuous_pi fun i ↦ TauCeti.PDE.continuous_divVec ?_
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_contDiff_iff]
    exact contDiff_pi.mpr fun j ↦ hS_c1 i j
  have hpt : ∀ x, TauCeti.PDE.divVec
      (fun y ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, S y i j * w y i) x =
      ⟪rowDivMatrix S x, w x⟫_ℝ + frobeniusInner (S x) (spatialVelGrad w x) := fun x ↦
    divVec_matTranspose_mul (fun i j ↦ (hS_c1 i j).differentiable (by simp) x)
      (hw.differentiable (by simp) x)
  change (∫ x in Ω, TauCeti.PDE.divVec
    (fun y ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, S y i j * w y i) x) = 0 at hgg
  simp_rw [hpt] at hgg
  have hfrob_c : Continuous (fun x ↦ frobeniusInner (S x) (spatialVelGrad w x)) := by
    simp only [frobeniusInner_apply]
    have hp : ∀ i j : Fin d, Continuous (fun x ↦ spatialVelGrad w x i j) := fun i j ↦
      ((contDiff_coord hw i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hS_c : ∀ i j : Fin d, Continuous (fun x ↦ S x i j) := fun i j ↦ (hS_c1 i j).continuous
    fun_prop
  rw [int_add hbdd (hrow_cont.inner hw.continuous).continuousOn hfrob_c.continuousOn] at hgg
  linarith

private theorem press_ibp_of_div_neg {Ω : Set (Euc d)} {w : Euc d → Euc d} {q : Euc d → ℝ}
    (h : (∫ x in Ω, TauCeti.PDE.divVec w x * q x) = -(∫ x in Ω, ⟪w x, gradient q x⟫_ℝ)) :
    (∫ x in Ω, ⟪gradient q x, w x⟫_ℝ) = -(∫ x in Ω, q x * TauCeti.PDE.divVec w x) := by
  have hc1 : (∫ x in Ω, TauCeti.PDE.divVec w x * q x) = ∫ x in Ω, q x * TauCeti.PDE.divVec w x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hc2 : (∫ x in Ω, ⟪w x, gradient q x⟫_ℝ) = ∫ x in Ω, ⟪gradient q x, w x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  linarith

/-- **Strong-to-Variational Consistency** on smooth bounded domains (`d ≥ 2`, BCs (B)--(D)):
every smooth solution of the alternative strong `2N + 2` NSCH system satisfying natural
phase/chemical Neumann boundary conditions and mixed no-slip / free-slip velocity boundary
conditions satisfies `SolvesVariationalNSCH`. -/
theorem solvesVariationalNSCH_of_strongSys3 (hd : 2 ≤ d)
    {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin N → Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_reg : ContDiff ℝ 2 (v t))
    (hdtv_cont : Continuous (fun x ↦ deriv (fun s ↦ v s x) t))
    (hφ_reg : ∀ α : Fin N, ContDiff ℝ 1 (φ α t))
    (hdtφ_cont : ∀ α : Fin N, Continuous (fun x ↦ deriv (fun s ↦ φ α s x) t))
    (hdtrho_cont : Continuous (fun x ↦ deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 2 (gPot α t))
    (hdPsiPhi_cont : ∀ α : Fin N,
      Continuous (fun x ↦ partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hdPsiGrad_reg : ∀ α : Fin N,
      ContDiff ℝ 1 (fun x ↦ partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hbc_phase : ∀ α : Fin N, ∀ x ∈ frontier Ω,
      ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
        gradient ρDef x⟫_ℝ = 0)
    (hbc_chem : ChemNeumannBC Ω (gradient ρDef) m (fun α ↦ φ α t) (fun α ↦ gPot α t))
    (hbc_vel : MixedVelocityBC Ω Γ₁ Γ₂ (gradient ρDef) (v t))
    (hbc_trac : FreeSlipTractionBC Γ₂ (gradient ρDef)
      (fun x ↦ viscousStress ν barLam (spatialVelGrad (v t) x)))
    (hmom : ∀ x ∈ Ω,
      (1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
        (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
          v t x +
        totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x +
        (∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
        (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x -
        rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)) x +
        (totalDensity ρ (fun α ↦ φ α t x) * gGrav) • jVec = 0)
    (hphase : ∀ (α : Fin N), ∀ x ∈ Ω,
      deriv (fun s ↦ φ α s x) t + TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x +
        (ρ α)⁻¹ * TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hdiv : ∀ x ∈ Ω,
      TauCeti.PDE.divVec (v t) x + ∑ α : Fin N, (ρ α)⁻¹ * TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hchem : ∀ (α : Fin N), ∀ x ∈ Ω,
      ρ α * gPot α t x -
        partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α +
        TauCeti.PDE.divVec
          (fun y ↦ partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) x -
        lam t x = 0) :
    SolvesVariationalNSCH Ω Γ₁ Γ₂ (gradient ρDef) ρ ν barLam gGrav jVec m Ψ v φ lam gPot t := by
  have hv_c1 : ContDiff ℝ 1 (v t) := hv_reg.of_le (by norm_num)
  have hrho_c1 := contDiff_totalDensity ρ (fun α ↦ hφ_reg α)
  have hJ_c1 := contDiff_diffusiveFlux m (fun α ↦ hφ_reg α) (fun α ↦ hg_reg α)
  have hibp_J : ∀ (α : Fin N) {η : Euc d → ℝ}, ContDiff ℝ 1 η →
      (∫ x in Ω, TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * η x) =
        ∑ β : Fin N, ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient η x⟫_ℝ :=
    fun α _ hη ↦ hibp_diffusiveFlux hΩ.isBounded m (fun γ ↦ hφ_reg γ) (fun β ↦ hg_reg β) hη α
      (setInt_div_mul_neg_grad hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hJ_c1 α) hη fun x hx ↦ by
        simp only [diffusiveFlux_eq, inner_neg_left, sum_inner, real_inner_smul_left]
        rw [chemNeumannBC_iff.mp hbc_chem α x hx, neg_zero, mul_zero])
  rw [solvesVariationalNSCH_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hw_bc
    let S := fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)
    let FSw : Euc d → Euc d := fun y ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, S y i j * w y i
    have hgg := TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      (contDiff_FSw ν barLam hv_reg hw)
    have hsurf : (∫ x, ⟪FSw x, gradient ρDef x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      change ⟪FSw x, gradient ρDef x⟫_ℝ = 0
      have hFSw_eq : ⟪FSw x, gradient ρDef x⟫_ℝ = ⟪matVecEuc (S x) (gradient ρDef x), w x⟫_ℝ := by
        simp only [FSw, matVecEuc_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          star_trivial]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hFSw_eq]; obtain ⟨hcov, h₁, h₂⟩ := mixedVelocityBC_iff.mp hw_bc
      rw [hcov] at hx; rcases hx with hx₁ | hx₂
      · rw [h₁ x hx₁, inner_zero_right]
      · exact freeSlipTractionBC_iff.mp hbc_trac x hx₂ (w x) (h₂ x hx₂)
    rw [hsurf, neg_zero] at hgg
    have hvisc := viscous_ibp_of_div_FSw_zero hΩ.isBounded ν barLam hv_reg hw hgg
    have hpress := press_ibp_of_div_neg (setInt_div_mul_neg_grad hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hw hlam_reg fun x hx ↦ by rw [hw_bc.zeroNormalFlux x hx, mul_zero])
    have hconv := momentum_convection_eq_cSkw_of_zeroNormalFlux hd hΩ hρ_cd hρ_pos hρ_zero
      hρ_norm hrho_c1 hv_c1 hw hbc_vel.zeroNormalFlux
    exact varMomentumEq_of_strong hΩ.isBounded hv_reg hdtv_cont hφ_reg hdtrho_cont hlam_reg hg_reg
      hw hconv hvisc hpress hmom
  · intro α ψ hψ
    have hF_adv : ContDiff ℝ 1 (fun y ↦ φ α t y • v t y) := (hφ_reg α).smul hv_c1
    have hadv : (∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x * ψ x) =
        -(∫ x in Ω, φ α t x * ⟪v t x, gradient ψ x⟫_ℝ) := by
      rw [setInt_div_mul_neg_grad hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_adv hψ fun x hx ↦ by
        rw [real_inner_smul_left, hbc_vel.zeroNormalFlux x hx, mul_zero, mul_zero]]
      simp_rw [real_inner_smul_left]
    exact varPhaseEq_of_strong hΩ.isBounded hv_c1 (hφ_reg α) (hdtφ_cont α) (hJ_c1 α) hψ
      hadv (hibp_J α hψ) (hphase α)
  · intro q hq _
    exact varDivEq_of_strong hΩ.isBounded hv_c1 hJ_c1 hq (fun α ↦ hibp_J α hq) hdiv
  · intro α ξ hξ
    have hcap := setInt_div_mul_neg_grad hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hdPsiGrad_reg α) hξ
      (fun x hx ↦ by rw [hbc_phase α x hx, mul_zero])
    exact varChemEq_of_strong hΩ.isBounded hlam_reg (hg_reg α) (hdPsiPhi_cont α)
      (hdPsiGrad_reg α) hξ hcap (hchem α)

/-- Specialization of `solvesVariationalNSCH_of_strongSys3` to Cahn--Hilliard free energy and pure
no-slip velocity boundary condition (`Γ₁ = frontier Ω, Γ₂ = ∅`), requiring only `PhaseNeumannBC`,
`ChemNeumannBC`, and `v(t) = 0` on `frontier Ω`. -/
theorem solvesVariationalNSCH_of_strongSys3_noSlip (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {ρ : Fin N → ℝ} {ν barLam gGrav ε₀ : ℝ} {jVec : Euc d}
    {m κ : Fin N → Fin N → ℝ} (hκ_symm : ∀ α β, κ α β = κ β α)
    {ψ₀ : (Fin N → ℝ) → ℝ} (hψ₀ : ContDiff ℝ 1 ψ₀)
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_reg : ContDiff ℝ 2 (v t))
    (hdtv_cont : Continuous (fun x ↦ deriv (fun s ↦ v s x) t))
    (hφ_reg : ∀ α : Fin N, ContDiff ℝ 2 (φ α t))
    (hdtφ_cont : ∀ α : Fin N, Continuous (fun x ↦ deriv (fun s ↦ φ α s x) t))
    (hdtrho_cont : Continuous (fun x ↦ deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 2 (gPot α t))
    (hbc_phase : PhaseNeumannBC Ω (gradient ρDef) κ (fun α ↦ φ α t))
    (hbc_chem : ChemNeumannBC Ω (gradient ρDef) m (fun α ↦ φ α t) (fun α ↦ gPot α t))
    (hbc_noslip : ∀ x ∈ frontier Ω, v t x = 0)
    (hmom : ∀ x ∈ Ω,
      (1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
        (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
          v t x +
        totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x +
        (∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
        (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x -
        rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)) x +
        (totalDensity ρ (fun α ↦ φ α t x) * gGrav) • jVec = 0)
    (hphase : ∀ (α : Fin N), ∀ x ∈ Ω,
      deriv (fun s ↦ φ α s x) t + TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x +
        (ρ α)⁻¹ * TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hdiv : ∀ x ∈ Ω,
      TauCeti.PDE.divVec (v t) x + ∑ α : Fin N, (ρ α)⁻¹ * TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hchem : ∀ (α : Fin N), ∀ x ∈ Ω,
      ρ α * gPot α t x -
        partialPhiPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
          (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α +
        TauCeti.PDE.divVec
          (fun y ↦ partialGradPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
            (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) x -
        lam t x = 0) :
    SolvesVariationalNSCH Ω (frontier Ω) ∅ (gradient ρDef) ρ ν barLam gGrav jVec m
      (cahnHilliardHelmholtz ψ₀ ε₀ κ) v φ lam gPot t := by
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (φ α t) := fun α ↦ (hφ_reg α).of_le (by norm_num)
  have hφ_grad_c1 : ∀ α : Fin N, ContDiff ℝ 1 (gradient (φ α t)) := fun α ↦
    (hφ_reg α).gradient_right (by norm_num)
  have hdPsiPhi_cont : ∀ α : Fin N, Continuous (fun x ↦
      partialPhiPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
        (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) := fun α ↦ by
    have heq : (fun x ↦ partialPhiPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
        (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) =
        fun x ↦ fderiv ℝ ψ₀ (fun β ↦ φ β t x) (Pi.single α 1) :=
      funext fun x ↦ partialPhiPsi_cahnHilliardHelmholtz ψ₀ ε₀ κ
        (hψ₀.differentiable (by simp) _) _ α
    rw [heq]
    exact ((hψ₀.continuous_fderiv (by simp)).comp
      (continuous_pi fun β ↦ (hφ_c1 β).continuous)).clm_apply continuous_const
  have hdPsiGrad_reg : ∀ α : Fin N, ContDiff ℝ 1 (fun x ↦
      partialGradPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
        (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) := fun α ↦ by
    have heq : (fun x ↦ partialGradPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
        (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) =
        fun x ↦ ε₀ • ∑ β : Fin N, κ α β • gradient (φ β t) x :=
      funext fun x ↦ partialGradPsi_cahnHilliardHelmholtz ψ₀ ε₀ hκ_symm _ _ α
    rw [heq]
    exact (contDiff_const (c := ε₀)).smul
      (contDiff_sum Finset.univ fun β _ ↦ (contDiff_const (c := κ α β)).smul (hφ_grad_c1 β))
  have hbc_p : ∀ α : Fin N, ∀ x ∈ frontier Ω,
      ⟪partialGradPsi (cahnHilliardHelmholtz ψ₀ ε₀ κ)
        (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α, gradient ρDef x⟫_ℝ = 0 := by
    intro α x hx
    rw [partialGradPsi_cahnHilliardHelmholtz ψ₀ ε₀ hκ_symm, real_inner_smul_left, sum_inner]
    simp only [real_inner_smul_left]
    rw [phaseNeumannBC_iff.mp hbc_phase α x hx, mul_zero]
  exact solvesVariationalNSCH_of_strongSys3 hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hv_reg hdtv_cont hφ_c1 hdtφ_cont hdtrho_cont hlam_reg hg_reg hdPsiPhi_cont hdPsiGrad_reg
    hbc_p hbc_chem ⟨(Set.union_empty _).symm, hbc_noslip, by simp⟩
    (freeSlipTractionBC_empty _ _) hmom hphase hdiv hchem

/-- **Strong-to-Variational Consistency** on periodic hypercubes `(0, L)^d` (BC (A)): every smooth
`L`-periodic solution of the alternative strong `2N + 2` NSCH system satisfies
`SolvesPeriodicVariationalNSCH`. -/
theorem solvesPeriodicVariationalNSCH_of_strongSys3 {L : ℝ} (hL : 0 < L)
    {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin N → Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_reg : ContDiff ℝ 2 (v t)) (hv_per : BoxPeriodic L (v t))
    (hdtv_cont : Continuous (fun x ↦ deriv (fun s ↦ v s x) t))
    (hφ_reg : ∀ α : Fin N, ContDiff ℝ 1 (φ α t)) (hφ_per : ∀ α : Fin N, BoxPeriodic L (φ α t))
    (hdtφ_cont : ∀ α : Fin N, Continuous (fun x ↦ deriv (fun s ↦ φ α s x) t))
    (hdtrho_cont : Continuous (fun x ↦ deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hlam_per : BoxPeriodic L (lam t))
    (hg_reg : ∀ α : Fin N, ContDiff ℝ 2 (gPot α t)) (hg_per : ∀ α : Fin N, BoxPeriodic L (gPot α t))
    (hdPsiPhi_cont : ∀ α : Fin N,
      Continuous (fun x ↦ partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hdPsiGrad_reg : ∀ α : Fin N,
      ContDiff ℝ 1 (fun x ↦ partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α))
    (hmom : ∀ x ∈ periodicBox d L,
      (1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
        (1 / 2 : ℝ) • TauCeti.PDE.divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x •
          v t x +
        totalDensity ρ (fun α ↦ φ α t x) • TauCeti.PDE.directionalConvection (v t) (v t) x +
        (∑ α : Fin N, partialDensity ρ (fun β ↦ φ β t x) α • gradient (gPot α t) x) +
        (1 - ∑ α : Fin N, φ α t x) • gradient (lam t) x -
        rowDivMatrix (fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)) x +
        (totalDensity ρ (fun α ↦ φ α t x) * gGrav) • jVec = 0)
    (hphase : ∀ (α : Fin N), ∀ x ∈ periodicBox d L,
      deriv (fun s ↦ φ α s x) t + TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x +
        (ρ α)⁻¹ * TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hdiv : ∀ x ∈ periodicBox d L,
      TauCeti.PDE.divVec (v t) x + ∑ α : Fin N, (ρ α)⁻¹ * TauCeti.PDE.divVec
        (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x = 0)
    (hchem : ∀ (α : Fin N), ∀ x ∈ periodicBox d L,
      ρ α * gPot α t x -
        partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α +
        TauCeti.PDE.divVec
          (fun y ↦ partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) x -
        lam t x = 0) :
    SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m Ψ v φ lam gPot t := by
  have hbdd := isBounded_periodicBox d L
  have hv_c1 : ContDiff ℝ 1 (v t) := hv_reg.of_le (by norm_num)
  have hrho_c1 := contDiff_totalDensity ρ (fun α ↦ hφ_reg α)
  have hrho_per : BoxPeriodic L (fun x ↦ totalDensity ρ (fun α ↦ φ α t x)) := by
    simp only [totalDensity_apply]
    exact boxPeriodic_sum Finset.univ fun α _ ↦
      boxPeriodic_mul (boxPeriodic_const L (ρ α)) (hφ_per α)
  have hg_c1 : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t) := fun α ↦ (hg_reg α).of_le (by norm_num)
  have hJ_c1 := contDiff_diffusiveFlux m (fun α ↦ hφ_reg α) (fun α ↦ hg_reg α)
  have hJ_per : ∀ α : Fin N, BoxPeriodic L (fun y ↦
      diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) := fun α ↦
    boxPeriodic_iff.mpr fun k x ↦ by
      have hφ_sh : (fun γ ↦ φ γ t (x + EuclideanSpace.single k L)) = fun γ ↦ φ γ t x :=
        funext fun γ ↦ boxPeriodic_iff.mp (hφ_per γ) k x
      have hg_sh : (fun β ↦ gradient (gPot β t) (x + EuclideanSpace.single k L)) =
          fun β ↦ gradient (gPot β t) x :=
        funext fun β ↦ boxPeriodic_iff.mp (boxPeriodic_gradient (hg_c1 β) (hg_per β)) k x
      simp only [diffusiveFlux_eq, hφ_sh, hg_sh]
  have hibp_J : ∀ (α : Fin N) {η : Euc d → ℝ}, ContDiff ℝ 1 η → BoxPeriodic L η →
      (∫ x in periodicBox d L, TauCeti.PDE.divVec
          (fun y ↦ diffusiveFlux m (fun γ ↦ φ γ t y) (fun β ↦ gradient (gPot β t) y) α) x * η x) =
        ∑ β : Fin N, ∫ x in periodicBox d L,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient η x⟫_ℝ :=
    fun α _ hη hη_per ↦ hibp_diffusiveFlux hbdd m (fun γ ↦ hφ_reg γ) (fun β ↦ hg_reg β) hη α
      (setInt_div_mul_neg_grad_periodic hL (hJ_c1 α) hη (hJ_per α) hη_per)
  rw [solvesPeriodicVariationalNSCH_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hw_per
    let S := fun y ↦ viscousStress ν barLam (spatialVelGrad (v t) y)
    have hFSw_per : BoxPeriodic L (fun y ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, S y i j * w y i) :=
      boxPeriodic_iff.mpr fun k x ↦ by
        have hS_eq : S (x + EuclideanSpace.single k L) = S x := by
          ext a b; simp only [S, viscousStress_apply, Matrix.trace, Matrix.diag]
          simp_rw [fun p q ↦ boxPeriodic_iff.mp (boxPeriodic_spatialVelGrad hv_c1 hv_per p q) k x]
        simp only [hS_eq, boxPeriodic_iff.mp hw_per k x]
    have hvisc := viscous_ibp_of_div_FSw_zero hbdd ν barLam hv_reg hw
      (integral_divVec_periodicBox_eq_zero hL (contDiff_FSw ν barLam hv_reg hw) hFSw_per)
    have hpress := press_ibp_of_div_neg
      (setInt_div_mul_neg_grad_periodic hL hw hlam_reg hw_per hlam_per)
    have hconv := momentum_convection_eq_cSkw_of_periodic hL hrho_c1 hv_c1 hw hrho_per hv_per hw_per
    exact varMomentumEq_of_strong hbdd hv_reg hdtv_cont hφ_reg hdtrho_cont hlam_reg hg_reg hw
      hconv hvisc hpress hmom
  · intro α ψ hψ hψ_per
    have hF_adv : ContDiff ℝ 1 (fun y ↦ φ α t y • v t y) := (hφ_reg α).smul hv_c1
    have hF_per : BoxPeriodic L (fun y ↦ φ α t y • v t y) := boxPeriodic_smul (hφ_per α) hv_per
    have hadv : (∫ x in periodicBox d L,
          TauCeti.PDE.divVec (fun y ↦ φ α t y • v t y) x * ψ x) =
        -(∫ x in periodicBox d L, φ α t x * ⟪v t x, gradient ψ x⟫_ℝ) := by
      rw [setInt_div_mul_neg_grad_periodic hL hF_adv hψ hF_per hψ_per]
      simp_rw [real_inner_smul_left]
    exact varPhaseEq_of_strong hbdd hv_c1 (hφ_reg α) (hdtφ_cont α) (hJ_c1 α) hψ
      hadv (hibp_J α hψ hψ_per) (hphase α)
  · intro q hq hq_per _
    exact varDivEq_of_strong hbdd hv_c1 hJ_c1 hq (fun α ↦ hibp_J α hq hq_per) hdiv
  · intro α ξ hξ hξ_per
    have hP_per : BoxPeriodic L (fun y ↦
        partialGradPsi Ψ (fun β ↦ φ β t y) (fun β ↦ gradient (φ β t) y) α) :=
      boxPeriodic_iff.mpr fun k x ↦ by
        have hφ_sh : (fun β ↦ φ β t (x + EuclideanSpace.single k L)) = fun β ↦ φ β t x :=
          funext fun β ↦ boxPeriodic_iff.mp (hφ_per β) k x
        have hg_sh : (fun β ↦ gradient (φ β t) (x + EuclideanSpace.single k L)) =
            fun β ↦ gradient (φ β t) x :=
          funext fun β ↦ boxPeriodic_iff.mp (boxPeriodic_gradient (hφ_reg β) (hφ_per β)) k x
        simp only [hφ_sh, hg_sh]
    have hcap := setInt_div_mul_neg_grad_periodic hL (hdPsiGrad_reg α) hξ hP_per hξ_per
    exact varChemEq_of_strong hbdd hlam_reg (hg_reg α) (hdPsiPhi_cont α)
      (hdPsiGrad_reg α) hξ hcap (hchem α)

end StrongToVariational

end Papers.arxiv_2606_12256
