module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.ProjectiveCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed Continuous 2-Friezes and Projective Equivalence Classes of Closed Curves

This module formalizes Section 4 (lines 328–345 and 428–472) of Serge Tabachnikov's *On continuous
2-frieze patterns* (`arXiv:2603.19872`), establishing the duality, symmetry, positivity, and
one-to-one correspondence between closed (and positive closed) continuous 2-frieze patterns of
period $T$ and $\mathrm{SL}_3(\mathbb{R})$-equivalence classes of closed locally convex (and
convex) projective curves in $\mathbb{RP}^2$. All results are proved unconditionally under
standard Lean axioms.

## Main declarations

* `IsClosedUnimodularLift3`, `periodic_ode_solutions_of_isClosedUnimodularLift3`,
  `not_antiperiodic_of_isLocallyConvexLift3`, `IsClosedLocallyConvexProjCurve3`,
  `projCurve3OfClosedLift`, `existsUnique_closedUnimodularLift3_of_projCurve`,
  `closedUnimodularLift3Of`, `dualProjCurve3`, `dualProjCurve3_sl3_smul`,
  `dualProjCurve3_dualProjCurve3`.
* `isClosedContinuousTwoFrieze_tilingFromCurves_iff`,
  `isClosedContinuousTwoFrieze_tilingFromCurves_proj_iff`,
  `IsClosedContinuousTwoFrieze.exists_closedUnimodularLift3`,
  `existsUnique_sl3_of_closedTwoFrieze_eq`, `IsClosedContinuousTwoFrieze.eq_swap`.
* `zeroMultiplicity3`, `IsConvexUnimodularLift3`,
  `isConvexUnimodularLift3_iff_sum_zeroMultiplicity3_le_two`, `IsConvexProjCurve3`,
  `isConvexProjCurve3_iff_exists_lift`,
  `isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff`.
* `SL3ProjCurveSetoid`, `SL3ConvexProjCurveSetoid`, `closedTwoFriezeCurveEquiv`,
  `positiveClosedTwoFriezeCurveEquiv`.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff LinearAlgebra.Projectivization Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Closed Unimodular Lifts and Closed Locally Convex Projective Curves -/

private lemma periodic_deriv_vec {T : ℝ} {σ : ℝ → Fin 3 → ℝ} (hσ : Function.Periodic σ T) :
    Function.Periodic (deriv σ) T := fun x ↦ by
  rw [← deriv_comp_add_const σ T x]; exact congrArg (fun f ↦ deriv f x) (funext hσ)

private lemma contDiff_dot_const (c : Fin 3 → ℝ) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (fun t ↦ c ⬝ᵥ Γ t) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_pi.mp hΓ) i)

private lemma deriv_dot_const (c : Fin 3 → ℝ) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    deriv (fun t ↦ c ⬝ᵥ Γ t) x = c ⬝ᵥ deriv Γ x := by
  have hd := hasDerivAt_pi.mp (hΓ.differentiable (by simp) x).hasDerivAt
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hd i).const_mul (c i)).deriv

private lemma deriv_deriv_dot_const (c : Fin 3 → ℝ) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    deriv (deriv (fun t ↦ c ⬝ᵥ Γ t)) x = c ⬝ᵥ deriv (deriv Γ) x := by
  rw [funext (deriv_dot_const c hΓ)]; exact deriv_dot_const c (by simpa using hΓ.iterate_deriv 1) x
private lemma deriv_deriv_deriv_dot_const (c : Fin 3 → ℝ) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    deriv (deriv (deriv (fun t ↦ c ⬝ᵥ Γ t))) x = c ⬝ᵥ deriv (deriv (deriv Γ)) x := by
  rw [funext (deriv_deriv_dot_const c hΓ)]
  exact deriv_dot_const c (by simpa using hΓ.iterate_deriv 2) x

private lemma solve_frame3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ)
    {v : Fin 3 → ℝ} (h0 : Γ x ⬝ᵥ v = 0) (h1 : deriv Γ x ⬝ᵥ v = 0)
    (h2 : deriv (deriv Γ) x ⬝ᵥ v = 0) : v = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![Γ x, deriv Γ x, deriv (deriv Γ) x]
  have hM : IsUnit M.det := by rw [← det3_def, hΓ.det3_eq_one x]; exact isUnit_one
  have hmul : M *ᵥ v = 0 := by ext i; fin_cases i <;> simp [M, mulVec, h0, h1, h2]
  have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec, mulVec_zero] at hinv

/-- A closed unimodular lift of period $T > 0$ in $\mathbb{R}^3$: a smooth $T$-periodic curve
$\Gamma : \mathbb{R} \to \mathbb{R}^3$ satisfying $\det(\Gamma, \Gamma', \Gamma'') = 1$. -/
def IsClosedUnimodularLift3 (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) : Prop :=
  0 < T ∧ IsUnimodularLift3 Γ ∧ Function.Periodic Γ T

/-- Unfolding equivalence for `IsClosedUnimodularLift3`. -/
@[simp, grind =]
theorem isClosedUnimodularLift3_iff (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) :
    IsClosedUnimodularLift3 T Γ ↔
      0 < T ∧ IsUnimodularLift3 Γ ∧ Function.Periodic Γ T := Iff.rfl

/-- Period positivity of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.period_pos {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) : 0 < T := h.1
/-- Underlying `IsUnimodularLift3` of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.isUnimodularLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) : IsUnimodularLift3 Γ := h.2.1
/-- Periodicity of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.periodic {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) : Function.Periodic Γ T := h.2.2
/-- Smoothness of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.contDiff {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) : ContDiff ℝ ∞ Γ := h.2.1.contDiff
/-- Unit Wronskian determinant of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.det3_eq_one {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) (x : ℝ) :
    det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1 := h.2.1.det3_eq_one x
/-- Nowhere-vanishing property of a closed unimodular lift. -/
theorem IsClosedUnimodularLift3.ne_zero {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) (x : ℝ) : Γ x ≠ 0 := h.2.1.ne_zero x

/-- $\mathrm{SL}_3(\mathbb{R})$ action preserves `IsClosedUnimodularLift3`. -/
theorem IsClosedUnimodularLift3.sl3_smul (g : SL(3, ℝ)) {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) : IsClosedUnimodularLift3 T (fun x ↦ g • Γ x) :=
  ⟨h.1, h.2.1.sl3_smul g, fun x ↦ by dsimp only; rw [h.periodic x]⟩

/-- The dual lift $\Gamma^* = \Gamma \times \Gamma'$ of a closed unimodular lift is a closed
unimodular lift of the same period. -/
theorem IsClosedUnimodularLift3.dualLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) :
    IsClosedUnimodularLift3 T (Papers.arxiv_2603_19872.dualLift3 Γ) :=
  ⟨h.1, h.2.1.dualLift3, fun x ↦ by
    rw [dualLift3_def, dualLift3_def, h.periodic x, periodic_deriv_vec h.periodic x]⟩

/-- Involution $(\Gamma^*)^* = \Gamma$ for closed unimodular lifts. -/
theorem IsClosedUnimodularLift3.dualLift3_dualLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsClosedUnimodularLift3 T Γ) :
    Papers.arxiv_2603_19872.dualLift3 (Papers.arxiv_2603_19872.dualLift3 Γ) = Γ :=
  h.2.1.dualLift3_dualLift3

/-- If $\Gamma$ is a $T$-periodic unimodular lift, then the coefficients $q, r$ of
$y''' + q y' + r y = 0$ are $T$-periodic and every $C^3$ solution $y : \mathbb{R} \to \mathbb{R}$
is $T$-periodic. -/
theorem periodic_ode_solutions_of_isClosedUnimodularLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) :
    Function.Periodic (odeCoeffQ3 Γ) T ∧ Function.Periodic (odeCoeffR3 Γ) T ∧
      ∀ y : ℝ → ℝ, ContDiff ℝ 3 y →
        (∀ x : ℝ, deriv (deriv (deriv y)) x + odeCoeffQ3 Γ x * deriv y x +
          odeCoeffR3 Γ x * y x = 0) →
        Function.Periodic y T := by
  have hp1 := periodic_deriv_vec hΓ.periodic
  have hp2 := periodic_deriv_vec hp1
  have hp3 := periodic_deriv_vec hp2
  refine ⟨fun x ↦ by rw [odeCoeffQ3_def, odeCoeffQ3_def, hΓ.periodic x, hp2 x, hp3 x],
    fun x ↦ by rw [odeCoeffR3_def, odeCoeffR3_def, hp1 x, hp2 x, hp3 x], fun y hy hode ↦ ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![Γ 0, deriv Γ 0, deriv (deriv Γ) 0]
  have hM : IsUnit M.det := by rw [← det3_def, hΓ.det3_eq_one 0]; exact isUnit_one
  let c : Fin 3 → ℝ := M⁻¹ *ᵥ ![y 0, deriv y 0, deriv (deriv y) 0]
  have hMc : M *ᵥ c = ![y 0, deriv y 0, deriv (deriv y) 0] := by
    dsimp [c]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM, one_mulVec]
  let φ : ℝ → ℝ := fun t ↦ c ⬝ᵥ Γ t
  let u : ℝ → ℝ := fun x ↦ y x - φ x
  have hφ_sm := contDiff_dot_const c hΓ.contDiff
  have hy2 : ContDiff ℝ 2 y := hy.of_le (by norm_num)
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 u := hy.sub (hφ_sm.of_le (by simp))
  have hu_d1 : deriv u = fun x ↦ deriv y x - deriv φ x :=
    funext fun x ↦ deriv_fun_sub (hy1.differentiable one_ne_zero x)
      (hφ_sm.differentiable (by simp) x)
  have hu_d2 : deriv (deriv u) = fun x ↦ deriv (deriv y) x - deriv (deriv φ) x :=
    funext fun x ↦ by
      rw [hu_d1]
      exact deriv_fun_sub (hy2.differentiable_deriv_two x)
        ((hφ_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two x)
  have hode_u : ∀ x, deriv (deriv (deriv u)) x + odeCoeffQ3 Γ x * deriv u x +
      odeCoeffR3 Γ x * u x = 0 := fun x ↦ by
    have hΓx : c ⬝ᵥ (deriv (deriv (deriv Γ)) x + odeCoeffQ3 Γ x • deriv Γ x +
        odeCoeffR3 Γ x • Γ x) = 0 := by rw [hΓ.isUnimodularLift3.ode_eq_zero x, dotProduct_zero]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at hΓx
    have hy2' : ContDiff ℝ 2 (deriv y) := hy.deriv'
    have hu_d3 : deriv (deriv (deriv u)) x =
        deriv (deriv (deriv y)) x - deriv (deriv (deriv φ)) x := by
      rw [hu_d2]
      exact deriv_fun_sub (hy2'.differentiable_deriv_two x)
        ((hφ_sm.iterate_deriv 2).differentiable (by simp) x)
    rw [hu_d3, hu_d1]; dsimp only [u, φ]
    rw [deriv_deriv_deriv_dot_const c hΓ.contDiff x, deriv_dot_const c hΓ.contDiff x]
    linear_combination hode x - hΓx
  have h0 : u 0 = 0 := by
    have h : Γ 0 ⬝ᵥ c = y 0 := by simpa [M, mulVec] using congrFun hMc 0
    dsimp [u, φ]; rw [dotProduct_comm, h, sub_self]
  have h1 : deriv u 0 = 0 := by
    have h : deriv Γ 0 ⬝ᵥ c = deriv y 0 := by simpa [M, mulVec] using congrFun hMc 1
    rw [hu_d1]; dsimp only [φ]; rw [deriv_dot_const c hΓ.contDiff 0, dotProduct_comm, h, sub_self]
  have h2 : deriv (deriv u) 0 = 0 := by
    have h : deriv (deriv Γ) 0 ⬝ᵥ c = deriv (deriv y) 0 := by
      simpa [M, mulVec] using congrFun hMc 2
    rw [hu_d2]; dsimp only [φ]
    rw [deriv_deriv_dot_const c hΓ.contDiff 0, dotProduct_comm, h, sub_self]
  have hy_eq : ∀ x, y x = φ x := fun x ↦ sub_eq_zero.mp <|
    ode3_unique hu3 (contDiff_odeCoeffQ3 hΓ.contDiff).continuous
      (contDiff_odeCoeffR3 hΓ.contDiff).continuous hode_u h0 h1 h2 x
  intro x; rw [hy_eq (x + T), hy_eq x]; dsimp [φ]; rw [hΓ.periodic x]

/-- No smooth antiperiodic lift $\sigma(x + T) = -\sigma(x)$ in $\mathbb{R}^3$ can be locally
convex: $\det(\sigma, \sigma', \sigma'')$ reverses sign over a period and therefore vanishes. -/
theorem not_antiperiodic_of_isLocallyConvexLift3 {T : ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hT : 0 < T) (hσ : ContDiff ℝ ∞ σ) (hanti : ∀ x : ℝ, σ (x + T) = -σ x) :
    ¬ IsLocallyConvexLift3 σ := by
  intro hloc
  obtain ⟨-, hW⟩ := (isLocallyConvexLift3_iff σ).mp hloc
  have hd1 : ∀ x, deriv σ (x + T) = -deriv σ x := fun x ↦ by
    rw [← deriv_comp_add_const σ T x, funext hanti, deriv.fun_neg]
  have hd2 : ∀ x, deriv (deriv σ) (x + T) = -deriv (deriv σ) x := fun x ↦ by
    rw [← deriv_comp_add_const (deriv σ) T x, funext hd1, deriv.fun_neg]
  let W : ℝ → ℝ := fun x ↦ det3 (σ x) (deriv σ x) (deriv (deriv σ) x)
  have hWT : W T = -W 0 := by
    dsimp [W]
    have h0 := hanti 0; have h1 := hd1 0; have h2 := hd2 0; rw [zero_add] at h0 h1 h2
    rw [h0, h1, h2, show -σ 0 = (-1 : ℝ) • σ 0 by simp,
      show -deriv σ 0 = (-1 : ℝ) • deriv σ 0 by simp,
      show -deriv (deriv σ) 0 = (-1 : ℝ) • deriv (deriv σ) 0 by simp,
      det3_smul_left, det3_smul_mid, det3_smul_right]; ring
  have hW_cont : Continuous W := by
    rw [show W = fun x ↦ σ x ⬝ᵥ (deriv σ x ⨯₃ deriv (deriv σ) x) from
      funext fun x ↦ det3_eq_dot_cross _ _ _]
    have h0 := contDiff_pi.mp hσ; have h1 := contDiff_pi.mp (hσ.iterate_deriv 1)
    have h2 := contDiff_pi.mp (hσ.iterate_deriv 2)
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2
    have hcross : ContDiff ℝ ∞ (fun x ↦ deriv σ x ⨯₃ deriv (deriv σ) x) :=
      contDiff_pi.mpr fun
        | 0 => by simp only [cross_apply]; exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
        | 1 => by simp only [cross_apply]; exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
        | 2 => by simp only [cross_apply]; exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
    exact (ContDiff.sum fun i _ ↦ (h0 i).mul ((contDiff_pi.mp hcross) i)).continuous
  rcases lt_or_gt_of_ne (hW 0) with hlt | hgt
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc hT.le hW_cont.continuousOn ⟨hlt.le, by linarith⟩
    exact hW x hx
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc' hT.le hW_cont.continuousOn ⟨by linarith, hgt.le⟩
    exact hW x hx

/-- A closed locally convex projective curve of period $T > 0$ in $\mathbb{RP}^2$ is a curve
$\gamma : \mathrm{AddCircle}\, T \to \mathbb{RP}^2$ admitting a smooth locally convex lift
$\sigma : \mathbb{R} \to \mathbb{R}^3$. -/
def IsClosedLocallyConvexProjCurve3 (T : ℝ) (γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  0 < T ∧ ∃ σ : ℝ → Fin 3 → ℝ, ∃ hσ : IsLocallyConvexLift3 σ,
    ∀ x : ℝ, Projectivization.mk ℝ (σ x) (hσ.ne_zero x) = γ (x : AddCircle T)

/-- Unfolding equivalence for `IsClosedLocallyConvexProjCurve3`. -/
@[simp, grind =]
theorem isClosedLocallyConvexProjCurve3_iff (T : ℝ) (γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)) :
    IsClosedLocallyConvexProjCurve3 T γ ↔
      0 < T ∧ ∃ σ : ℝ → Fin 3 → ℝ, ∃ hσ : IsLocallyConvexLift3 σ,
        ∀ x : ℝ, Projectivization.mk ℝ (σ x) (hσ.ne_zero x) = γ (x : AddCircle T) := Iff.rfl

/-- Descent of a closed unimodular lift $\Gamma$ of period $T$ to a projective curve on
`AddCircle T`. -/
def projCurve3OfClosedLift (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) (hΓ : IsClosedUnimodularLift3 T Γ) :
    AddCircle T → ℙ ℝ (Fin 3 → ℝ) :=
  Quotient.lift (fun x : ℝ ↦ Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x)) fun x y hxy ↦ by
    change QuotientAddGroup.leftRel (AddSubgroup.zmultiples T) x y at hxy
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hxy
    have hyx : y = x + k * T := by
      have h : -x + y = k • T := hk.symm; rw [zsmul_eq_mul] at h; linarith
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hyx]; exact hΓ.periodic.int_mul k x⟩

/-- Evaluation of `projCurve3OfClosedLift` on `(x : AddCircle T)`. -/
@[simp, grind =]
theorem projCurve3OfClosedLift_coe {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (x : ℝ) :
    projCurve3OfClosedLift T Γ hΓ (x : AddCircle T) =
      Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x) := by rfl

/-- `projCurve3OfClosedLift` produces a closed locally convex projective curve. -/
theorem isClosedLocallyConvexProjCurve3_projCurve3OfClosedLift {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) :
    IsClosedLocallyConvexProjCurve3 T (projCurve3OfClosedLift T Γ hΓ) :=
  ⟨hΓ.period_pos, Γ, hΓ.isUnimodularLift3.isLocallyConvexLift3, fun _ ↦ rfl⟩

/-- Every closed locally convex projective curve $\gamma : \mathrm{AddCircle}\, T \to
\mathbb{RP}^2$ admits a unique closed unimodular lift $\Gamma : \mathbb{R} \to \mathbb{R}^3$. -/
theorem existsUnique_closedUnimodularLift3_of_projCurve {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    ∃! Γ : ℝ → Fin 3 → ℝ, ∃ hΓ : IsClosedUnimodularLift3 T Γ,
      ∀ x : ℝ, Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x) = γ (x : AddCircle T) := by
  obtain ⟨hT, σ, hσ, hlift⟩ := hγ
  let Γ := unimodularNormalize3 σ
  have hΓu : IsUnimodularLift3 Γ := isUnimodularLift3_unimodularNormalize3 hσ
  have hΓproj : ∀ x : ℝ, Projectivization.mk ℝ (Γ x) (hΓu.ne_zero x) = γ (x : AddCircle T) :=
    fun x ↦ (proj_unimodularNormalize3 hσ x).trans (hlift x)
  have hΓT_unim : IsUnimodularLift3 (fun x ↦ Γ (x + T)) := by
    rw [isUnimodularLift3_iff]
    refine ⟨hΓu.contDiff.comp (contDiff_id.add contDiff_const), fun x ↦ ?_⟩
    have hd1 : deriv (fun t ↦ Γ (t + T)) = fun t ↦ deriv Γ (t + T) :=
      funext fun t ↦ deriv_comp_add_const Γ T t
    have hd2 : deriv (deriv (fun t ↦ Γ (t + T))) x = deriv (deriv Γ) (x + T) := by
      rw [hd1]; exact deriv_comp_add_const (deriv Γ) T x
    rw [hd2, congrFun hd1 x]; exact hΓu.det3_eq_one (x + T)
  have hper_eq : (fun x ↦ Γ (x + T)) = Γ :=
    unimodularLift3_unique hΓT_unim hΓu fun x ↦ by
      rw [hΓproj (x + T), hΓproj x, AddCircle.coe_add_period]
  refine ⟨Γ, ⟨⟨hT, hΓu, fun x ↦ congrFun hper_eq x⟩, hΓproj⟩, ?_⟩
  rintro Γ' ⟨hΓ'c, hΓ'proj⟩
  exact unimodularLift3_unique hΓ'c.isUnimodularLift3 hΓu fun x ↦
    (hΓ'proj x).trans (hΓproj x).symm

/-- Canonical closed unimodular lift associated to a closed locally convex projective curve. -/
def closedUnimodularLift3Of {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) : ℝ → Fin 3 → ℝ :=
  (existsUnique_closedUnimodularLift3_of_projCurve hγ).choose

/-- `closedUnimodularLift3Of hγ` is a closed unimodular lift of period `T`. -/
theorem isClosedUnimodularLift3_closedUnimodularLift3Of {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    IsClosedUnimodularLift3 T (closedUnimodularLift3Of hγ) :=
  (existsUnique_closedUnimodularLift3_of_projCurve hγ).choose_spec.1.1

/-- `closedUnimodularLift3Of hγ` projects back to `γ` on `AddCircle T`. -/
theorem proj_closedUnimodularLift3Of {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) (x : ℝ) :
    Projectivization.mk ℝ (closedUnimodularLift3Of hγ x)
        ((isClosedUnimodularLift3_closedUnimodularLift3Of hγ).ne_zero x) =
      γ (x : AddCircle T) :=
  (existsUnique_closedUnimodularLift3_of_projCurve hγ).choose_spec.1.2 x

/-- Uniqueness characterization of `closedUnimodularLift3Of`. -/
theorem closedUnimodularLift3Of_eq_of_proj {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ)
    (hproj : ∀ x : ℝ, Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x) = γ (x : AddCircle T)) :
    closedUnimodularLift3Of hγ = Γ :=
  ((existsUnique_closedUnimodularLift3_of_projCurve hγ).choose_spec.2 Γ ⟨hΓ, hproj⟩).symm

/-- $\mathrm{SL}_3(\mathbb{R})$ action preserves `IsClosedLocallyConvexProjCurve3`. -/
theorem IsClosedLocallyConvexProjCurve3.sl3_smul (g : SL(3, ℝ)) {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    IsClosedLocallyConvexProjCurve3 T (fun t ↦ g • γ t) := by
  have hΓ := isClosedUnimodularLift3_closedUnimodularLift3Of hγ
  refine ⟨hγ.1, fun x ↦ g • closedUnimodularLift3Of hγ x,
    (hΓ.sl3_smul g).isUnimodularLift3.isLocallyConvexLift3, fun x ↦ ?_⟩
  rw [← Projectivization.smul_mk g (hΓ.ne_zero x), proj_closedUnimodularLift3Of hγ x]

/-- Equivariance of `closedUnimodularLift3Of` under $\mathrm{SL}_3(\mathbb{R})$. -/
theorem closedUnimodularLift3Of_sl3_smul (g : SL(3, ℝ)) {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    closedUnimodularLift3Of (hγ.sl3_smul g) = fun x ↦ g • closedUnimodularLift3Of hγ x := by
  let hΓ := isClosedUnimodularLift3_closedUnimodularLift3Of hγ
  refine closedUnimodularLift3Of_eq_of_proj (hγ.sl3_smul g) (hΓ.sl3_smul g) fun x ↦ ?_
  rw [← Projectivization.smul_mk g (hΓ.ne_zero x), proj_closedUnimodularLift3Of hγ x]

/-- Projective dual curve $\gamma^* : \mathrm{AddCircle}\, T \to \mathbb{RP}^2$ of a closed
locally convex projective curve $\gamma$. -/
def dualProjCurve3 {T : ℝ} (γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ))
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) : AddCircle T → ℙ ℝ (Fin 3 → ℝ) :=
  projCurve3OfClosedLift T (dualLift3 (closedUnimodularLift3Of hγ))
    (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).dualLift3

/-- Evaluation of `dualProjCurve3` on `(x : AddCircle T)`. -/
@[simp, grind =]
theorem dualProjCurve3_coe {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) (x : ℝ) :
    dualProjCurve3 γ hγ (x : AddCircle T) =
      Projectivization.mk ℝ (dualLift3 (closedUnimodularLift3Of hγ) x)
        ((isClosedUnimodularLift3_closedUnimodularLift3Of hγ).dualLift3.ne_zero x) := by rfl

/-- The projective dual of a closed locally convex projective curve is again closed and locally
convex. -/
theorem isClosedLocallyConvexProjCurve3_dualProjCurve3 {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    IsClosedLocallyConvexProjCurve3 T (dualProjCurve3 γ hγ) :=
  isClosedLocallyConvexProjCurve3_projCurve3OfClosedLift
    (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).dualLift3

/-- Contragredient $\mathrm{SL}_3(\mathbb{R})$ equivariance of `dualProjCurve3`:
$(g \cdot \gamma)^* = (g^{-1})^{\mathsf{T}} \cdot \gamma^*$. -/
theorem dualProjCurve3_sl3_smul (g : SL(3, ℝ)) {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    dualProjCurve3 (fun t ↦ g • γ t) (hγ.sl3_smul g) =
      fun t ↦ dualSL3Act g • dualProjCurve3 γ hγ t := by
  funext t; refine Quotient.inductionOn t fun x ↦ ?_
  change dualProjCurve3 _ _ (x : AddCircle T) =
    dualSL3Act g • dualProjCurve3 γ hγ (x : AddCircle T)
  rw [dualProjCurve3_coe, dualProjCurve3_coe, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, closedUnimodularLift3Of_sl3_smul g hγ,
    dualLift3_sl3_smul g (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).contDiff x]⟩

/-- Projective duality is an involution on closed locally convex projective curves:
$(\gamma^*)^* = \gamma$. -/
theorem dualProjCurve3_dualProjCurve3 {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    dualProjCurve3 (dualProjCurve3 γ hγ) (isClosedLocallyConvexProjCurve3_dualProjCurve3 hγ) =
      γ := by
  have hlift_dual : closedUnimodularLift3Of (isClosedLocallyConvexProjCurve3_dualProjCurve3 hγ) =
      dualLift3 (closedUnimodularLift3Of hγ) :=
    closedUnimodularLift3Of_eq_of_proj _
      (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).dualLift3 fun _ ↦ rfl
  funext t; refine Quotient.inductionOn t fun x ↦ ?_
  change dualProjCurve3 _ _ (x : AddCircle T) = γ (x : AddCircle T)
  rw [dualProjCurve3_coe, ← proj_closedUnimodularLift3Of hγ x, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, hlift_dual,
    (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).dualLift3_dualLift3]⟩

/-! ### 2. Duality and Symmetry of Closed Continuous 2-Friezes -/

private lemma hasTwoFriezeBoundary_tilingFromCurves_dual {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    HasTwoFriezeBoundary (tilingFromCurves Γ (dualLift3 Γ)) := by
  have hΓs := hΓ.dualLift3
  rw [hasTwoFriezeBoundary_iff]; intro x
  have p10 := iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff 1 0 (x, x)
  have p01 := iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff 0 1 (x, x)
  have p20 := iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff 2 0 (x, x)
  have p02 := iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff 0 2 (x, x)
  have p11 := iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff 1 1 (x, x)
  simp only [iterPartial_zero_zero, iterPartial_succ_left, iterPartial_zero_succ,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq] at p10 p01 p20 p02 p11
  rw [p10, p01, p20, p02, p11, tilingFromCurves_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct_comm]; exact dualLift3_dot_self Γ x
  · rw [dotProduct_comm]; exact dualLift3_dot_deriv Γ x
  · rw [deriv_dualLift3 hΓ.contDiff x, dot_self_cross]
  · rw [dotProduct_comm]; exact hΓ.dualLift3_dot_deriv_deriv x
  · rw [deriv_deriv_dualLift3 hΓ.contDiff x, dotProduct_add, ← det3_eq_dot_cross,
      hΓ.det3_eq_one x, dot_self_cross, add_zero]
  · rw [deriv_dualLift3 hΓ.contDiff x, ← det3_eq_dot_cross, det3_swap_left, hΓ.det3_eq_one x]

private lemma isDoublyPeriodic_tilingFromCurves {T : ℝ} {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : Function.Periodic Γ T) (hΔ : Function.Periodic Δ T) :
    IsDoublyPeriodic T (tilingFromCurves Γ Δ) := by
  rw [isDoublyPeriodic_iff]
  exact fun x y ↦ ⟨by simp [tilingFromCurves_apply, hΓ x], by simp [tilingFromCurves_apply, hΔ y]⟩

/-- The continuous 2-frieze generated by closed unimodular lifts $(\Gamma, \Delta)$ is closed if
and only if $\Delta = \Gamma^*$. -/
theorem isClosedContinuousTwoFrieze_tilingFromCurves_iff {T : ℝ} {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hΔ : IsClosedUnimodularLift3 T Δ) :
    IsClosedContinuousTwoFrieze T (tilingFromCurves Γ Δ)
        (twoFriezePartner (tilingFromCurves Γ Δ)) ↔
      Δ = dualLift3 Γ := by
  constructor
  · intro hcl
    obtain ⟨-, -, hFb, -, -, -⟩ := (isClosedContinuousTwoFrieze_iff _ _ _).mp hcl
    funext x
    obtain ⟨h0, hx, -, hxx, -, -⟩ := (hasTwoFriezeBoundary_iff _).mp hFb x
    have p10 := iterPartial_tilingFromCurves hΓ.contDiff hΔ.contDiff 1 0 (x, x)
    have p20 := iterPartial_tilingFromCurves hΓ.contDiff hΔ.contDiff 2 0 (x, x)
    simp only [iterPartial_zero_zero, iterPartial_succ_left, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq] at p10 p20
    rw [tilingFromCurves_apply] at h0; rw [p10] at hx; rw [p20] at hxx
    have hdiff := solve_frame3 hΓ.isUnimodularLift3 x (v := Δ x - dualLift3 Γ x)
      (by rw [dotProduct_sub, h0, dotProduct_comm, dualLift3_dot_self, sub_self])
      (by rw [dotProduct_sub, hx, dotProduct_comm, dualLift3_dot_deriv, sub_self])
      (by rw [dotProduct_sub, hxx, dotProduct_comm,
            hΓ.isUnimodularLift3.dualLift3_dot_deriv_deriv, sub_self])
    exact sub_eq_zero.mp hdiff
  · rintro rfl
    have hpartner : twoFriezePartner (tilingFromCurves Γ (dualLift3 Γ)) =
        tilingFromCurves (dualLift3 Γ) Γ := by
      rw [twoFriezePartner_tilingFromCurves hΓ.isUnimodularLift3 hΓ.dualLift3.isUnimodularLift3,
        hΓ.dualLift3_dualLift3]
    rw [hpartner, isClosedContinuousTwoFrieze_iff]
    refine ⟨hΓ.period_pos, ?_, hasTwoFriezeBoundary_tilingFromCurves_dual hΓ.isUnimodularLift3,
      ?_, isDoublyPeriodic_tilingFromCurves hΓ.periodic hΓ.dualLift3.periodic,
      isDoublyPeriodic_tilingFromCurves hΓ.dualLift3.periodic hΓ.periodic⟩
    · have htf := isContinuousTwoFrieze_tilingFromCurves hΓ.isUnimodularLift3
        hΓ.dualLift3.isUnimodularLift3
      rwa [hΓ.dualLift3_dualLift3] at htf
    · have hb := hasTwoFriezeBoundary_tilingFromCurves_dual hΓ.dualLift3.isUnimodularLift3
      rwa [hΓ.dualLift3_dualLift3] at hb

/-- Projective curve formulation of the closed duality criterion: the continuous 2-frieze of
closed unimodular lifts $(\Gamma, \Delta)$ is closed if and only if $\Delta$ and $\Gamma^*$
define the same closed projective curve. -/
theorem isClosedContinuousTwoFrieze_tilingFromCurves_proj_iff {T : ℝ} {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hΔ : IsClosedUnimodularLift3 T Δ) :
    IsClosedContinuousTwoFrieze T (tilingFromCurves Γ Δ)
        (twoFriezePartner (tilingFromCurves Γ Δ)) ↔
      ∀ y : ℝ, Projectivization.mk ℝ (Δ y) (hΔ.ne_zero y) =
        Projectivization.mk ℝ (dualLift3 Γ y) (hΓ.dualLift3.ne_zero y) := by
  rw [isClosedContinuousTwoFrieze_tilingFromCurves_iff hΓ hΔ]
  exact ⟨fun h y ↦ by rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, h]⟩,
    unimodularLift3_unique hΔ.isUnimodularLift3 hΓ.dualLift3.isUnimodularLift3⟩

/-- Every closed continuous 2-frieze $(F, G)$ of period $T$ arises from a closed unimodular lift
$\Gamma$ of period $T$ via $F = \Gamma \cdot \Gamma^*$ and $G = \Gamma^* \cdot \Gamma$. -/
theorem IsClosedContinuousTwoFrieze.exists_closedUnimodularLift3 {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) :
    ∃ Γ : ℝ → Fin 3 → ℝ, IsClosedUnimodularLift3 T Γ ∧
      F = tilingFromCurves Γ (dualLift3 Γ) ∧ G = tilingFromCurves (dualLift3 Γ) Γ := by
  obtain ⟨Γ, Δ, hΓu, hΔu, hF_eq⟩ := hFG.isContinuousSL3Tiling_left.exists_tilingFromCurves
  obtain ⟨hT, htf, -, -, hFper, -⟩ := (isClosedContinuousTwoFrieze_iff T F G).mp hFG
  have hG_eq : G = twoFriezePartner F := funext (isContinuousTwoFrieze_iff F G |>.mp htf).2.2.1
  have hΓ_per : Function.Periodic Γ T := fun x ↦ by
    let V : Matrix (Fin 3) (Fin 3) ℝ := ![Δ 0, deriv Δ 0, deriv (deriv Δ) 0]
    have hV : IsUnit V.det := by rw [← det3_def, hΔu.det3_eq_one 0]; exact isUnit_one
    have hmul : V *ᵥ Γ (x + T) = V *ᵥ Γ x := by
      ext j
      have hj : ∀ z, (V *ᵥ Γ z) j = iterPartial 0 j.1 F (z, 0) := fun z ↦ by
        rw [hF_eq, iterPartial_tilingFromCurves hΓu.contDiff hΔu.contDiff 0 j.1 (z, 0)]
        fin_cases j <;> simp [V, mulVec, dotProduct_comm]
      rw [hj (x + T), hj x]
      exact ((isDoublyPeriodic_iff T _).mp (hFper.iterPartial 0 j.1) x 0).1
    have hinv := congrArg (V⁻¹ *ᵥ ·) hmul
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul V hV,
      one_mulVec, one_mulVec] at hinv
  have hΔ_per : Function.Periodic Δ T := fun y ↦ by
    let U : Matrix (Fin 3) (Fin 3) ℝ := ![Γ 0, deriv Γ 0, deriv (deriv Γ) 0]
    have hU : IsUnit U.det := by rw [← det3_def, hΓu.det3_eq_one 0]; exact isUnit_one
    have hmul : U *ᵥ Δ (y + T) = U *ᵥ Δ y := by
      ext i
      have hi : ∀ z, (U *ᵥ Δ z) i = iterPartial i.1 0 F (0, z) := fun z ↦ by
        rw [hF_eq, iterPartial_tilingFromCurves hΓu.contDiff hΔu.contDiff i.1 0 (0, z)]
        fin_cases i <;> simp [U, mulVec]
      rw [hi (y + T), hi y]
      exact ((isDoublyPeriodic_iff T _).mp (hFper.iterPartial i.1 0) 0 y).2
    have hinv := congrArg (U⁻¹ *ᵥ ·) hmul
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul U hU,
      one_mulVec, one_mulVec] at hinv
  have hΓc : IsClosedUnimodularLift3 T Γ := ⟨hT, hΓu, hΓ_per⟩
  have hΔc : IsClosedUnimodularLift3 T Δ := ⟨hT, hΔu, hΔ_per⟩
  have hcl' : IsClosedContinuousTwoFrieze T (tilingFromCurves Γ Δ)
      (twoFriezePartner (tilingFromCurves Γ Δ)) := by rw [← hF_eq, ← hG_eq]; exact hFG
  have hΔ_eq : Δ = dualLift3 Γ :=
    (isClosedContinuousTwoFrieze_tilingFromCurves_iff hΓc hΔc).mp hcl'
  subst hΔ_eq
  refine ⟨Γ, hΓc, hF_eq, ?_⟩
  rw [hG_eq, hF_eq, twoFriezePartner_tilingFromCurves hΓu hΓc.dualLift3.isUnimodularLift3,
    hΓc.dualLift3_dualLift3]

/-- Uniqueness up to $\mathrm{SL}_3(\mathbb{R})$ of the closed unimodular lift representing a
closed continuous 2-frieze. -/
theorem existsUnique_sl3_of_closedTwoFrieze_eq {T : ℝ} {Γ₁ Γ₂ : ℝ → Fin 3 → ℝ}
    (hΓ₁ : IsClosedUnimodularLift3 T Γ₁) (hΓ₂ : IsClosedUnimodularLift3 T Γ₂)
    (heq : tilingFromCurves Γ₁ (dualLift3 Γ₁) = tilingFromCurves Γ₂ (dualLift3 Γ₂)) :
    ∃! g : SL(3, ℝ), ∀ x : ℝ, Γ₂ x = g • Γ₁ x := by
  obtain ⟨g, ⟨hg, -⟩, huniq⟩ := existsUnique_sl3_of_tilingFromCurves_eq
    hΓ₁.isUnimodularLift3 hΓ₁.dualLift3.isUnimodularLift3
    hΓ₂.isUnimodularLift3 hΓ₂.dualLift3.isUnimodularLift3 heq
  refine ⟨g, hg, fun g' hg' ↦ huniq g' ⟨hg', fun y ↦ ?_⟩⟩
  rw [funext hg', dualLift3_sl3_smul g' hΓ₁.contDiff y]

/-- Symmetry of closed continuous 2-friezes: every closed continuous 2-frieze $(F, G)$ satisfies
$G(x, y) = F(y, x)$. -/
theorem IsClosedContinuousTwoFrieze.eq_swap {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) (x y : ℝ) : G (x, y) = F (y, x) := by
  obtain ⟨Γ, -, rfl, rfl⟩ := hFG.exists_closedUnimodularLift3
  simp [tilingFromCurves_apply, dotProduct_comm]

/-! ### 3. Convex Closed Projective Curves and Positivity Equivalence -/

/-- Truncated zero multiplicity (up to order `3`) of a real scalar function $f$ at $x$:
`0` if $f(x) \ne 0$, `1` if $f(x) = 0$ and $f'(x) \ne 0$, `2` if $f(x) = f'(x) = 0$ and
$f''(x) \ne 0$, and `3` if $f(x) = f'(x) = f''(x) = 0$. -/
def zeroMultiplicity3 (f : ℝ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact if f x ≠ 0 then 0 else if deriv f x ≠ 0 then 1 else if deriv (deriv f) x ≠ 0 then 2 else 3

/-- `zeroMultiplicity3 f x = 0` iff `f x ≠ 0`. -/
@[simp] theorem zeroMultiplicity3_eq_zero_iff (f : ℝ → ℝ) (x : ℝ) :
    zeroMultiplicity3 f x = 0 ↔ f x ≠ 0 := by
  classical simp only [zeroMultiplicity3]; split_ifs <;> simp_all

/-- `1 ≤ zeroMultiplicity3 f x` iff `f x = 0`. -/
theorem one_le_zeroMultiplicity3_iff (f : ℝ → ℝ) (x : ℝ) :
    1 ≤ zeroMultiplicity3 f x ↔ f x = 0 := by
  classical simp only [zeroMultiplicity3]; split_ifs <;> simp_all

/-- `zeroMultiplicity3 f x = 1` iff `f x = 0 ∧ deriv f x ≠ 0`. -/
theorem zeroMultiplicity3_eq_one_iff (f : ℝ → ℝ) (x : ℝ) :
    zeroMultiplicity3 f x = 1 ↔ f x = 0 ∧ deriv f x ≠ 0 := by
  classical simp only [zeroMultiplicity3]; split_ifs <;> simp_all

/-- `2 ≤ zeroMultiplicity3 f x` iff `f x = 0 ∧ deriv f x = 0`. -/
theorem two_le_zeroMultiplicity3_iff (f : ℝ → ℝ) (x : ℝ) :
    2 ≤ zeroMultiplicity3 f x ↔ f x = 0 ∧ deriv f x = 0 := by
  classical simp only [zeroMultiplicity3]; split_ifs <;> simp_all

private lemma zeroMultiplicity3_dot_le_two {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ)
    {ℓ : Fin 3 → ℝ} (hℓ : ℓ ≠ 0) (x : ℝ) :
    zeroMultiplicity3 (fun t ↦ ℓ ⬝ᵥ Γ t) x ≤ 2 := by
  classical
  simp only [zeroMultiplicity3]; split_ifs with h0 h1 h2
  · omega
  · omega
  · omega
  · push Not at h0 h1 h2
    rw [deriv_dot_const ℓ hΓ.contDiff x] at h1; rw [deriv_deriv_dot_const ℓ hΓ.contDiff x] at h2
    exact False.elim (hℓ (solve_frame3 hΓ x
      (by rw [dotProduct_comm]; exact h0)
      (by rw [dotProduct_comm]; exact h1)
      (by rw [dotProduct_comm]; exact h2)))

/-- A closed unimodular lift $\Gamma$ of period $T$ is convex if every nonzero linear functional
$\ell \in (\mathbb{R}^3)^*$ intersects $\Gamma$ at most twice (counting multiplicity) on every
half-open period interval $[x_0, x_0 + T)$. -/
def IsConvexUnimodularLift3 (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) : Prop :=
  IsClosedUnimodularLift3 T Γ ∧ ∀ (x₀ : ℝ) (ℓ : Fin 3 → ℝ), ℓ ≠ 0 →
    (∀ x₁ x₂ x₃, x₀ ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₀ + T →
      ℓ ⬝ᵥ Γ x₁ = 0 → ℓ ⬝ᵥ Γ x₂ = 0 → ℓ ⬝ᵥ Γ x₃ = 0 → False) ∧
    (∀ x₁ x₂, x₀ ≤ x₁ → x₁ < x₂ → x₂ < x₀ + T →
      ℓ ⬝ᵥ Γ x₁ = 0 → ℓ ⬝ᵥ Γ x₂ = 0 →
      ℓ ⬝ᵥ deriv Γ x₁ ≠ 0 ∧ ℓ ⬝ᵥ deriv Γ x₂ ≠ 0)

/-- Unfolding equivalence for `IsConvexUnimodularLift3`. -/
@[simp, grind =]
theorem isConvexUnimodularLift3_iff (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) :
    IsConvexUnimodularLift3 T Γ ↔
      IsClosedUnimodularLift3 T Γ ∧ ∀ (x₀ : ℝ) (ℓ : Fin 3 → ℝ), ℓ ≠ 0 →
        (∀ x₁ x₂ x₃, x₀ ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₀ + T →
          ℓ ⬝ᵥ Γ x₁ = 0 → ℓ ⬝ᵥ Γ x₂ = 0 → ℓ ⬝ᵥ Γ x₃ = 0 → False) ∧
        (∀ x₁ x₂, x₀ ≤ x₁ → x₁ < x₂ → x₂ < x₀ + T →
          ℓ ⬝ᵥ Γ x₁ = 0 → ℓ ⬝ᵥ Γ x₂ = 0 →
          ℓ ⬝ᵥ deriv Γ x₁ ≠ 0 ∧ ℓ ⬝ᵥ deriv Γ x₂ ≠ 0) := Iff.rfl

/-- Underlying `IsClosedUnimodularLift3` of a convex unimodular lift. -/
theorem IsConvexUnimodularLift3.isClosedUnimodularLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (h : IsConvexUnimodularLift3 T Γ) : IsClosedUnimodularLift3 T Γ := h.1

/-- $\mathrm{SL}_3(\mathbb{R})$ action preserves `IsConvexUnimodularLift3`. -/
theorem IsConvexUnimodularLift3.sl3_smul (g : SL(3, ℝ)) {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsConvexUnimodularLift3 T Γ) : IsConvexUnimodularLift3 T (fun x ↦ g • Γ x) := by
  refine ⟨hΓ.1.sl3_smul g, fun x₀ ℓ hℓ ↦ ?_⟩
  let ℓ' : Fin 3 → ℝ := dualSL3Act g⁻¹ • ℓ
  have hℓ' : ℓ' ≠ 0 := fun h0 ↦ hℓ (by
    have h1 := congrArg (dualSL3Act g • ·) h0; dsimp [ℓ'] at h1
    rwa [← mul_smul, ← dualSL3Act_mul, mul_inv_cancel, dualSL3Act_one, one_smul, smul_zero] at h1)
  have hpair : ∀ v : Fin 3 → ℝ, ℓ ⬝ᵥ (g • v) = ℓ' ⬝ᵥ v := fun v ↦ by
    simpa [ℓ', dotProduct_comm] using (dotProduct_sl3_dual g⁻¹ (g • v) ℓ).symm
  have hd_smul : ∀ x, deriv (fun t ↦ g • Γ t) x = g • deriv Γ x := fun x ↦ by
    have hd := hasDerivAt_pi.mp (hΓ.1.contDiff.differentiable (by simp) x).hasDerivAt
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    rw [show (fun t ↦ (g • Γ t) i) = fun t ↦ ∑ j : Fin 3, (g : Matrix _ _ ℝ) i j * Γ t j from
      funext fun t ↦ by simp [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, mulVec,
        dotProduct]]
    simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hd j).const_mul ((g : Matrix _ _ ℝ) i j)
  obtain ⟨h3, h2⟩ := hΓ.2 x₀ ℓ' hℓ'
  refine ⟨fun x₁ x₂ x₃ hx₀ h12 h23 hxT z1 z2 z3 ↦ ?_, fun x₁ x₂ hx₀ h12 hxT z1 z2 ↦ ?_⟩
  · rw [hpair] at z1 z2 z3; exact h3 x₁ x₂ x₃ hx₀ h12 h23 hxT z1 z2 z3
  · rw [hpair] at z1 z2; rw [hd_smul x₁, hd_smul x₂, hpair, hpair]
    exact h2 x₁ x₂ hx₀ h12 hxT z1 z2

/-- Equivalence between `IsConvexUnimodularLift3` and the finitary multiplicity-sum bound
$\sum_{x \in Z} \mathrm{mult}(\ell \cdot \Gamma, x) \le 2$ for every finite subset
$Z \subseteq [x_0, x_0 + T)$ and every $\ell \ne 0$. -/
theorem isConvexUnimodularLift3_iff_sum_zeroMultiplicity3_le_two (T : ℝ) (Γ : ℝ → Fin 3 → ℝ) :
    IsConvexUnimodularLift3 T Γ ↔
      IsClosedUnimodularLift3 T Γ ∧
        ∀ (x₀ : ℝ) (ℓ : Fin 3 → ℝ), ℓ ≠ 0 →
          ∀ Z : Finset ℝ, (∀ x ∈ Z, x ∈ Ico x₀ (x₀ + T)) →
            ∑ x ∈ Z, zeroMultiplicity3 (fun t ↦ ℓ ⬝ᵥ Γ t) x ≤ 2 := by
  classical
  constructor
  · rintro ⟨hΓ, hconv⟩
    refine ⟨hΓ, fun x₀ ℓ hℓ Z hZ ↦ ?_⟩
    let f : ℝ → ℝ := fun t ↦ ℓ ⬝ᵥ Γ t
    let S := Z.filter fun x ↦ f x = 0
    have hsum_eq : ∑ x ∈ Z, zeroMultiplicity3 f x = ∑ x ∈ S, zeroMultiplicity3 f x :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun x hxZ hxS ↦
        (zeroMultiplicity3_eq_zero_iff f x).mpr fun h0 ↦ hxS (Finset.mem_filter.mpr ⟨hxZ, h0⟩)).symm
    rw [hsum_eq]; obtain ⟨hno3, htan⟩ := hconv x₀ ℓ hℓ
    by_cases hcard : S.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.sum_singleton]; exact zeroMultiplicity3_dot_le_two hΓ.isUnimodularLift3 hℓ a
    · push Not at hcard
      by_cases hcard2 : S.card = 2
      · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard2
        rw [hS, Finset.sum_pair hab]
        have haS := Finset.mem_filter.mp (hS ▸ by simp : a ∈ S)
        have hbS := Finset.mem_filter.mp (hS ▸ by simp : b ∈ S)
        have hne : deriv f a ≠ 0 ∧ deriv f b ≠ 0 := by
          dsimp only [f]; rw [deriv_dot_const ℓ hΓ.contDiff a, deriv_dot_const ℓ hΓ.contDiff b]
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact htan a b (hZ a haS.1).1 hlt (hZ b hbS.1).2 haS.2 hbS.2
          · exact (htan b a (hZ b hbS.1).1 hgt (hZ a haS.1).2 hbS.2 haS.2).symm
        rw [(zeroMultiplicity3_eq_one_iff f a).mpr ⟨haS.2, hne.1⟩,
            (zeroMultiplicity3_eq_one_iff f b).mpr ⟨hbS.2, hne.2⟩]
      · exfalso
        obtain ⟨A, hAS, hA3⟩ := Finset.exists_subset_card_eq (show 2 < S.card by omega)
        obtain ⟨a, B, haB, hAB, hB2⟩ := Finset.card_eq_succ.mp hA3
        obtain ⟨b, c, hbc, hBC⟩ := Finset.card_eq_two.mp hB2
        have hab : a ≠ b := fun h ↦ haB (hBC ▸ by simp [h])
        have hac : a ≠ c := fun h ↦ haB (hBC ▸ by simp [h])
        have memS : ∀ u ∈ ({a, b, c} : Finset ℝ), x₀ ≤ u ∧ u < x₀ + T ∧ f u = 0 := fun u hu ↦ by
          rw [← hBC, hAB] at hu; have hu' := Finset.mem_filter.mp (hAS hu)
          exact ⟨(hZ u hu'.1).1, (hZ u hu'.1).2, hu'.2⟩
        obtain ⟨ha0, haT, fa⟩ := memS a (by simp)
        obtain ⟨hb0, hbT, fb⟩ := memS b (by simp)
        obtain ⟨hc0, hcT, fc⟩ := memS c (by simp)
        rcases lt_or_gt_of_ne hab with h_ab | h_ba <;>
          rcases lt_or_gt_of_ne hac with h_ac | h_ca <;>
          rcases lt_or_gt_of_ne hbc with h_bc | h_cb
        · exact hno3 a b c ha0 h_ab h_bc hcT fa fb fc
        · exact hno3 a c b ha0 h_ac h_cb hbT fa fc fb
        · linarith
        · exact hno3 c a b hc0 h_ca h_ab hbT fc fa fb
        · exact hno3 b a c hb0 h_ba h_ac hcT fb fa fc
        · linarith
        · exact hno3 b c a hb0 h_bc h_ca haT fb fc fa
        · exact hno3 c b a hc0 h_cb h_ba haT fc fb fa
  · rintro ⟨hΓ, hsum⟩
    refine ⟨hΓ, fun x₀ ℓ hℓ ↦ ⟨fun x₁ x₂ x₃ hx₀ h12 h23 hxT z1 z2 z3 ↦ ?_,
      fun x₁ x₂ hx₀ h12 hxT z1 z2 ↦ ?_⟩⟩
    · let Z : Finset ℝ := {x₁, x₂, x₃}
      have hs := hsum x₀ ℓ hℓ Z fun x hx ↦ by
        simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hm1 := (one_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₁).mpr z1
      have hm2 := (one_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₂).mpr z2
      have hm3 := (one_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₃).mpr z3
      rw [Finset.sum_insert (by simp [h12.ne, (h12.trans h23).ne]), Finset.sum_pair h23.ne] at hs
      omega
    · let Z : Finset ℝ := {x₁, x₂}
      have hs := hsum x₀ ℓ hℓ Z fun x hx ↦ by
        simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      rw [Finset.sum_pair h12.ne] at hs
      have hm1 := (one_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₁).mpr z1
      have hm2 := (one_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₂).mpr z2
      refine ⟨fun hd1 ↦ ?_, fun hd2 ↦ ?_⟩
      · have := (two_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₁).mpr
          ⟨z1, (deriv_dot_const ℓ hΓ.contDiff x₁).trans hd1⟩; omega
      · have := (two_le_zeroMultiplicity3_iff (fun t ↦ ℓ ⬝ᵥ Γ t) x₂).mpr
          ⟨z2, (deriv_dot_const ℓ hΓ.contDiff x₂).trans hd2⟩; omega

/-- A closed locally convex projective curve $\gamma : \mathrm{AddCircle}\, T \to \mathbb{RP}^2$
is convex if its canonical closed unimodular lift is convex. -/
def IsConvexProjCurve3 (T : ℝ) (γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  ∃ hγ : IsClosedLocallyConvexProjCurve3 T γ,
    IsConvexUnimodularLift3 T (closedUnimodularLift3Of hγ)

/-- Equivalence of `IsConvexProjCurve3` with the existence of a convex closed unimodular lift. -/
theorem isConvexProjCurve3_iff_exists_lift (T : ℝ) (γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)) :
    IsConvexProjCurve3 T γ ↔
      ∃ Γ : ℝ → Fin 3 → ℝ, ∃ hΓ : IsConvexUnimodularLift3 T Γ,
        ∀ x : ℝ, Projectivization.mk ℝ (Γ x) (hΓ.isClosedUnimodularLift3.ne_zero x) =
          γ (x : AddCircle T) := by
  constructor
  · rintro ⟨hγ, hconv⟩
    exact ⟨closedUnimodularLift3Of hγ, hconv, proj_closedUnimodularLift3Of hγ⟩
  · rintro ⟨Γ, hconv, hproj⟩
    have hγ : IsClosedLocallyConvexProjCurve3 T γ :=
      ⟨hconv.1.period_pos, Γ, hconv.1.isUnimodularLift3.isLocallyConvexLift3, hproj⟩
    refine ⟨hγ, ?_⟩
    rwa [closedUnimodularLift3Of_eq_of_proj hγ hconv.1 hproj]

/-- $\mathrm{SL}_3(\mathbb{R})$ action preserves `IsConvexProjCurve3`. -/
theorem IsConvexProjCurve3.sl3_smul (g : SL(3, ℝ)) {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsConvexProjCurve3 T γ) :
    IsConvexProjCurve3 T (fun t ↦ g • γ t) := by
  obtain ⟨hγ_cl, hconv⟩ := hγ
  refine ⟨hγ_cl.sl3_smul g, ?_⟩
  rw [closedUnimodularLift3Of_sl3_smul g hγ_cl]
  exact hconv.sl3_smul g

private lemma strict_pos_near_zero_of_double_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) (h2 : 0 < deriv (deriv f) 0) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → 0 < f t := by
  have hcont : ContinuousAt (deriv (deriv f)) 0 := (hf.iterate_deriv 2).continuous.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (deriv (deriv f) 0 / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht0 htδ ↦ ?_⟩
  have hdiff1 := hf.differentiable (by simp)
  have hdiff2 := (hf.iterate_deriv 1).differentiable (by simp)
  obtain ⟨c₁, hc₁, m1⟩ := exists_deriv_eq_slope f ht0 hdiff1.continuous.continuousOn
    hdiff1.differentiableOn
  obtain ⟨c₂, hc₂, m2⟩ := exists_deriv_eq_slope (deriv f) hc₁.1 hdiff2.continuous.continuousOn
    hdiff2.differentiableOn
  have hc₂_δ : |c₂| < δ := by
    rw [abs_lt]; exact ⟨by linarith [hc₂.1], by linarith [hc₁.2, hc₂.2]⟩
  have hb := hball (x := c₂) (by simpa [Real.dist_eq] using hc₂_δ)
  rw [Real.dist_eq, abs_lt] at hb
  rw [h1, sub_zero, sub_zero] at m2; rw [h0, sub_zero, sub_zero] at m1
  have hdc₁ : 0 < deriv f c₁ := (div_pos_iff_of_pos_right hc₁.1).mp (m2 ▸ by linarith)
  exact (div_pos_iff_of_pos_right ht0).mp (m1 ▸ hdc₁)

private lemma convex_imp_positive {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) :
    ∀ x y : ℝ, x < y → y < x + T → 0 < tilingFromCurves Γ (dualLift3 Γ) (x, y) := by
  have hΓ := hconv.1
  have hno_zero : ∀ y t : ℝ, y < t → t < y + T → dualLift3 Γ y ⬝ᵥ Γ t ≠ 0 := by
    intro y t hyt htT hz
    obtain ⟨-, htan⟩ := hconv.2 y (dualLift3 Γ y) (hΓ.dualLift3.ne_zero y)
    exact (htan y t le_rfl hyt htT (dualLift3_dot_self Γ y) hz).1 (dualLift3_dot_deriv Γ y)
  have hpos_yx : ∀ y t : ℝ, y < t → t < y + T → 0 < dualLift3 Γ y ⬝ᵥ Γ t := by
    intro y t hyt htT
    let φ : ℝ → ℝ := fun h ↦ dualLift3 Γ y ⬝ᵥ Γ (h + y)
    have hφ_sm : ContDiff ℝ ∞ φ :=
      (contDiff_dot_const (dualLift3 Γ y) hΓ.contDiff).comp (contDiff_id.add contDiff_const)
    have hd1 : deriv φ = fun h ↦ dualLift3 Γ y ⬝ᵥ deriv Γ (h + y) := funext fun h ↦ by
      dsimp [φ]; rw [deriv_comp_add_const (fun u ↦ dualLift3 Γ y ⬝ᵥ Γ u) y h,
        deriv_dot_const _ hΓ.contDiff (h + y)]
    have hd2 : deriv (deriv φ) 0 = 1 := by
      rw [hd1, deriv_comp_add_const (fun u ↦ dualLift3 Γ y ⬝ᵥ deriv Γ u) y 0, zero_add]
      have h1 : ContDiff ℝ ∞ (deriv Γ) := by simpa using hΓ.contDiff.iterate_deriv 1
      rw [deriv_dot_const _ h1 y]; exact hΓ.isUnimodularLift3.dualLift3_dot_deriv_deriv y
    obtain ⟨δ, hδ, hloc⟩ := strict_pos_near_zero_of_double_zero hφ_sm
      (by dsimp [φ]; rw [zero_add]; exact dualLift3_dot_self Γ y)
      (by rw [hd1]; dsimp only; rw [zero_add]; exact dualLift3_dot_deriv Γ y)
      (by rw [hd2]; exact zero_lt_one)
    let ε := min (δ / 2) ((t - y) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hφ_ε : 0 < φ ε := hloc ε hε_pos hε_δ
    by_contra hle; push Not at hle
    have hφ_neg : φ (t - y) < 0 := lt_of_le_of_ne
      (by dsimp [φ]; rw [sub_add_cancel]; exact hle)
      (by dsimp [φ]; rw [sub_add_cancel]; exact hno_zero y t hyt htT)
    have hε_le : ε ≤ t - y := le_trans (min_le_right _ _) (by linarith)
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc' hε_le hφ_sm.continuous.continuousOn
      ⟨hφ_neg.le, hφ_ε.le⟩
    exact hno_zero y (s + y) (by linarith [hs.1]) (by linarith [hs.2]) hφs
  intro x y hxy hyT
  rw [tilingFromCurves_apply, dotProduct_comm, ← hΓ.periodic x]
  exact hpos_yx y (x + T) hyT (by linarith)

private lemma u_tendsto_bounds {T : ℝ} {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ)
    (hper : Function.Periodic Γ T) :
    (∀ M : ℝ, ∀ b > 0, ∃ t ∈ Ioo 0 b,
      det3 (Γ t) (Γ 0) (deriv (deriv Γ) 0) / det3 (Γ t) (Γ 0) (deriv Γ 0) < M) ∧
    (∀ M : ℝ, ∀ a < T, ∃ t ∈ Ioo a T,
      M < det3 (Γ t) (Γ 0) (deriv (deriv Γ) 0) / det3 (Γ t) (Γ 0) (deriv Γ 0)) := by
  let d : ℝ → ℝ := fun t ↦ det3 (Γ t) (Γ 0) (deriv Γ 0)
  let n : ℝ → ℝ := fun t ↦ det3 (Γ t) (Γ 0) (deriv (deriv Γ) 0)
  have hd_eq : d = fun t ↦ dualLift3 Γ 0 ⬝ᵥ Γ t := funext fun t ↦ by
    dsimp [d]; rw [det3_eq_dot_cross, dotProduct_comm, dualLift3_def]
  have hn_eq : n = fun t ↦ deriv (dualLift3 Γ) 0 ⬝ᵥ Γ t := funext fun t ↦ by
    dsimp [n]; rw [det3_eq_dot_cross, dotProduct_comm, deriv_dualLift3 hΓ.contDiff 0]
  have hd_sm : ContDiff ℝ ∞ d := hd_eq ▸ contDiff_dot_const _ hΓ.contDiff
  have hn_sm : ContDiff ℝ ∞ n := hn_eq ▸ contDiff_dot_const _ hΓ.contDiff
  have hd0 : d 0 = 0 := by dsimp [d]; exact det3_self_left _ _
  have hd'0 : deriv d 0 = 0 := by
    rw [hd_eq, deriv_dot_const _ hΓ.contDiff 0]; exact dualLift3_dot_deriv Γ 0
  have hd''0 : deriv (deriv d) 0 = 1 := by
    rw [hd_eq, deriv_deriv_dot_const _ hΓ.contDiff 0]; exact hΓ.dualLift3_dot_deriv_deriv 0
  have hn0 : n 0 = 0 := by dsimp [n]; exact det3_self_left _ _
  have hn'0 : deriv n 0 = -1 := by
    rw [hn_eq, deriv_dot_const _ hΓ.contDiff 0, deriv_dualLift3 hΓ.contDiff 0,
      dotProduct_comm, ← det3_eq_dot_cross, det3_swap_left, hΓ.det3_eq_one 0]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    (hd_sm.iterate_deriv 2).continuous.continuousAt 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    (hn_sm.iterate_deriv 1).continuous.continuousAt (1 / 2) (by norm_num)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hd_pos_bound : ∀ s, 0 < s → s < δ → 0 < d s ∧ d s ≤ 2 * s ^ 2 := fun s hs0 hsδ ↦ by
    have hd1 := hd_sm.differentiable (by simp)
    have hd2 := (hd_sm.iterate_deriv 1).differentiable (by simp)
    obtain ⟨c₁, hc₁, m1⟩ := exists_deriv_eq_slope d hs0
      hd1.continuous.continuousOn hd1.differentiableOn
    obtain ⟨c₂, hc₂, m2⟩ := exists_deriv_eq_slope (deriv d) hc₁.1
      hd2.continuous.continuousOn hd2.differentiableOn
    have hc₂_lt : dist c₂ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc₂.1]
      exact lt_of_lt_of_le (by linarith [hc₁.2, hc₂.2]) (min_le_left _ _)
    have hb : dist (deriv (deriv d) c₂) (deriv (deriv d) 0) < 1 := hb₁ hc₂_lt
    rw [Real.dist_eq, hd''0, abs_lt] at hb
    rw [hd0, sub_zero, sub_zero] at m1; rw [hd'0, sub_zero, sub_zero] at m2
    have h_dc₁ : deriv d c₁ = c₁ * deriv (deriv d) c₂ := by
      field_simp [hc₁.1.ne'] at m2; linarith
    have h_ds : d s = s * deriv d c₁ := by field_simp [hs0.ne'] at m1; linarith
    have hc₁_bd : deriv d c₁ ≤ 2 * s := by rw [h_dc₁]; nlinarith [hc₁.1, hc₁.2]
    exact ⟨by rw [h_ds]; exact mul_pos hs0 (by rw [h_dc₁]; exact mul_pos hc₁.1 (by linarith)),
      by rw [h_ds]; nlinarith [mul_le_mul_of_nonneg_left hc₁_bd hs0.le]⟩
  have hd_neg_bound : ∀ s, 0 < s → s < δ → 0 < d (-s) ∧ d (-s) ≤ 2 * s ^ 2 := fun s hs0 hsδ ↦ by
    have hd1 := hd_sm.differentiable (by simp)
    have hd2 := (hd_sm.iterate_deriv 1).differentiable (by simp)
    obtain ⟨c₁, hc₁, m1⟩ := exists_deriv_eq_slope d (neg_lt_zero.mpr hs0)
      hd1.continuous.continuousOn hd1.differentiableOn
    obtain ⟨c₂, hc₂, m2⟩ := exists_deriv_eq_slope (deriv d) hc₁.2
      hd2.continuous.continuousOn hd2.differentiableOn
    have hc₂_lt : dist c₂ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc₂.2]
      exact lt_of_lt_of_le (by linarith [hc₁.1, hc₂.1]) (min_le_left _ _)
    have hb : dist (deriv (deriv d) c₂) (deriv (deriv d) 0) < 1 := hb₁ hc₂_lt
    rw [Real.dist_eq, hd''0, abs_lt] at hb
    rw [hd0, zero_sub, sub_neg_eq_add, zero_add] at m1; rw [hd'0, zero_sub] at m2
    have h_dc₁ : deriv d c₁ = c₁ * deriv (deriv d) c₂ := by
      field_simp [neg_ne_zero.mpr hc₁.2.ne] at m2; linarith
    have h_ds : d (-s) = -s * deriv d c₁ := by field_simp [hs0.ne'] at m1; linarith
    have hc₁_neg : deriv d c₁ < 0 := h_dc₁ ▸ mul_neg_of_neg_of_pos hc₁.2 (by linarith)
    have hc₁_bd : -deriv d c₁ ≤ 2 * s := by rw [h_dc₁]; nlinarith [hc₁.1, hc₁.2]
    exact ⟨h_ds ▸ mul_pos_of_neg_of_neg (by linarith) hc₁_neg,
      by rw [h_ds]; nlinarith [mul_le_mul_of_nonneg_left hc₁_bd hs0.le]⟩
  have hn_bound : ∀ s, 0 < s → s < δ → n s < -(s / 2) ∧ s / 2 < n (-s) := fun s hs0 hsδ ↦ by
    have hn1 := hn_sm.differentiable (by simp)
    obtain ⟨c₁, hc₁, m1⟩ := exists_deriv_eq_slope n hs0
      hn1.continuous.continuousOn hn1.differentiableOn
    obtain ⟨c₂, hc₂, m2⟩ := exists_deriv_eq_slope n (neg_lt_zero.mpr hs0)
      hn1.continuous.continuousOn hn1.differentiableOn
    have hb_r : dist (deriv n c₁) (deriv n 0) < 1 / 2 := hb₂ (lt_of_lt_of_le
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hc₁.1]; linarith [hc₁.2]) (min_le_right _ _))
    have hb_l : dist (deriv n c₂) (deriv n 0) < 1 / 2 := hb₂ (lt_of_lt_of_le
      (by rw [Real.dist_eq, sub_zero, abs_of_neg hc₂.2]; linarith [hc₂.1]) (min_le_right _ _))
    rw [Real.dist_eq, hn'0, abs_lt] at hb_r hb_l
    rw [hn0, sub_zero, sub_zero] at m1; rw [hn0, zero_sub, sub_neg_eq_add, zero_add] at m2
    have hns : n s = s * deriv n c₁ := by field_simp [hs0.ne'] at m1; linarith
    have hnms : n (-s) = -s * deriv n c₂ := by field_simp [hs0.ne'] at m2; linarith
    exact ⟨by rw [hns]; nlinarith, by rw [hnms]; nlinarith⟩
  constructor
  · intro M b hb
    let K := max 1 (-M + 1)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let s := min (δ / 2) (min (b / 2) (1 / (8 * K)))
    have hs_pos : 0 < s := lt_min (by linarith) (lt_min (by linarith) (by positivity))
    have hs_b : s < b :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have hs_K : s ≤ 1 / (8 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨hdp, hdu⟩ := hd_pos_bound s hs_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    obtain ⟨hnn, -⟩ := hn_bound s hs_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨s, ⟨hs_pos, hs_b⟩, (div_lt_iff₀ hdp).mpr ?_⟩
    have hKs : K * s ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hs_K hK.le).trans_eq
      (by field_simp [hK.ne'])
    have hMK : -K < M := by have := le_max_right 1 (-M + 1); linarith
    nlinarith [mul_le_mul_of_nonneg_right hMK.le hdp.le]
  · intro M a haT
    let K := max 1 (M + 1)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let s := min (δ / 2) (min ((T - a) / 2) (1 / (8 * K)))
    have hs_pos : 0 < s := lt_min (by linarith) (lt_min (by linarith) (by positivity))
    have hs_a : a < T - s := by
      have : s ≤ (T - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
    have hs_K : s ≤ 1 / (8 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨hdp, hdu⟩ := hd_neg_bound s hs_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    obtain ⟨-, hnp⟩ := hn_bound s hs_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hd_per : d (T - s) = d (-s) := by dsimp [d]; rw [show T - s = -s + T by ring, hper (-s)]
    have hn_per : n (T - s) = n (-s) := by dsimp [n]; rw [show T - s = -s + T by ring, hper (-s)]
    refine ⟨T - s, ⟨hs_a, by linarith⟩, ?_⟩
    change M < n (T - s) / d (T - s); rw [hd_per, hn_per, lt_div_iff₀ hdp]
    have hKs : K * s ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hs_K hK.le).trans_eq
      (by field_simp [hK.ne'])
    have hMK : M < K := by have := le_max_right 1 (M + 1); linarith
    nlinarith [mul_le_mul_of_nonneg_right hMK.le hdp.le]

private lemma no_three_zeros_on_open_period {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ)
    (hpos : ∀ x y : ℝ, x < y → y < x + T → 0 < tilingFromCurves Γ (dualLift3 Γ) (x, y))
    {ℓ : Fin 3 → ℝ} (hℓ : ℓ ≠ 0) {t₁ t₂ t₃ : ℝ}
    (ht0 : 0 < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (htT : t₃ < T)
    (z1 : ℓ ⬝ᵥ Γ t₁ = 0) (z2 : ℓ ⬝ᵥ Γ t₂ = 0) (z3 : ℓ ⬝ᵥ Γ t₃ = 0) : False := by
  have hpos_yx : ∀ x y : ℝ, y < x → x < y + T → 0 < dualLift3 Γ y ⬝ᵥ Γ x := fun x y hyx hxT ↦ by
    have hp := hpos x (y + T) hxT (by linarith)
    rwa [tilingFromCurves_apply, hΓ.dualLift3.periodic y, dotProduct_comm] at hp
  let d : ℝ → ℝ := fun t ↦ det3 (Γ t) (Γ 0) (deriv Γ 0)
  let n : ℝ → ℝ := fun t ↦ det3 (Γ t) (Γ 0) (deriv (deriv Γ) 0)
  let m : ℝ → ℝ := fun t ↦ det3 (Γ t) (deriv Γ 0) (deriv (deriv Γ) 0)
  have hd_pos : ∀ t ∈ Ioo 0 T, 0 < d t := fun t ht ↦ by
    dsimp [d]; rw [det3_eq_dot_cross, dotProduct_comm, ← dualLift3_def]
    exact hpos_yx t 0 ht.1 (by linarith [ht.2])
  have hcramer : ∀ t : ℝ,
      Γ t = m t • Γ 0 - n t • deriv Γ 0 + d t • deriv (deriv Γ) 0 := fun t ↦ by
    have hp := det3_plucker4 (Γ 0) (deriv Γ 0) (deriv (deriv Γ) 0) (Γ t)
    rw [hΓ.det3_eq_one 0, one_smul] at hp
    have hd_s : det3 (Γ 0) (deriv Γ 0) (Γ t) = d t := by dsimp [d]; rw [det3_cycle, det3_cycle]
    have hn_s : det3 (Γ 0) (deriv (deriv Γ) 0) (Γ t) = n t := by
      dsimp [n]; rw [det3_cycle, det3_cycle]
    have hm_s : det3 (deriv Γ 0) (deriv (deriv Γ) 0) (Γ t) = m t := by
      dsimp [m]; rw [det3_cycle, det3_cycle]
    rw [hd_s, hn_s, hm_s] at hp
    ext i; have hi := congrFun hp i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hd_sm : ContDiff ℝ ∞ d :=
    (show d = fun t ↦ (Γ 0 ⨯₃ deriv Γ 0) ⬝ᵥ Γ t from
      funext fun t ↦ by dsimp [d]; rw [det3_eq_dot_cross, dotProduct_comm]) ▸
      contDiff_dot_const _ hΓ.contDiff
  have hn_sm : ContDiff ℝ ∞ n :=
    (show n = fun t ↦ (Γ 0 ⨯₃ deriv (deriv Γ) 0) ⬝ᵥ Γ t from
      funext fun t ↦ by dsimp [n]; rw [det3_eq_dot_cross, dotProduct_comm]) ▸
      contDiff_dot_const _ hΓ.contDiff
  have hm_sm : ContDiff ℝ ∞ m :=
    (show m = fun t ↦ (deriv Γ 0 ⨯₃ deriv (deriv Γ) 0) ⬝ᵥ Γ t from
      funext fun t ↦ by dsimp [m]; rw [det3_eq_dot_cross, dotProduct_comm]) ▸
      contDiff_dot_const _ hΓ.contDiff
  let u : ℝ → ℝ := fun t ↦ n t / d t
  let v : ℝ → ℝ := fun t ↦ m t / d t
  let Nu : ℝ → ℝ := fun t ↦ deriv n t * d t - n t * deriv d t
  let Nv : ℝ → ℝ := fun t ↦ deriv m t * d t - m t * deriv d t
  have hNu_sm : ContDiff ℝ ∞ Nu :=
    ((hn_sm.iterate_deriv 1).mul hd_sm).sub (hn_sm.mul (hd_sm.iterate_deriv 1))
  have hNv_sm : ContDiff ℝ ∞ Nv :=
    ((hm_sm.iterate_deriv 1).mul hd_sm).sub (hm_sm.mul (hd_sm.iterate_deriv 1))
  have hNu_der : ∀ t, deriv Nu t = deriv (deriv n) t * d t - n t * deriv (deriv d) t := fun t ↦ by
    have dn : HasDerivAt n (deriv n t) t := (hn_sm.differentiable (by simp) t).hasDerivAt
    have dn' : HasDerivAt (deriv n) (deriv (deriv n) t) t :=
      ((hn_sm.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
    have dd : HasDerivAt d (deriv d t) t := (hd_sm.differentiable (by simp) t).hasDerivAt
    have dd' : HasDerivAt (deriv d) (deriv (deriv d) t) t :=
      ((hd_sm.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
    rw [show Nu = fun s ↦ deriv n s * d s - n s * deriv d s from rfl,
      ((dn'.fun_mul dd).fun_sub (dn.fun_mul dd')).deriv]; ring
  have hNv_der : ∀ t, deriv Nv t = deriv (deriv m) t * d t - m t * deriv (deriv d) t := fun t ↦ by
    have dm : HasDerivAt m (deriv m t) t := (hm_sm.differentiable (by simp) t).hasDerivAt
    have dm' : HasDerivAt (deriv m) (deriv (deriv m) t) t :=
      ((hm_sm.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
    have dd : HasDerivAt d (deriv d t) t := (hd_sm.differentiable (by simp) t).hasDerivAt
    have dd' : HasDerivAt (deriv d) (deriv (deriv d) t) t :=
      ((hd_sm.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
    rw [show Nv = fun s ↦ deriv m s * d s - m s * deriv d s from rfl,
      ((dm'.fun_mul dd).fun_sub (dm.fun_mul dd')).deriv]; ring
  have hW_poly : ∀ t : ℝ, Nu t * deriv Nv t - Nv t * deriv Nu t = d t := fun t ↦ by
    have hlin_der : ∀ {a b c : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
        ∀ s, deriv (fun r ↦ a r • Γ 0 - b r • deriv Γ 0 + c r • deriv (deriv Γ) 0) s =
          deriv a s • Γ 0 - deriv b s • deriv Γ 0 + deriv c s • deriv (deriv Γ) 0 := by
      intro a b c ha hb hc s
      rw [deriv_pi]
      · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact ((((ha.differentiable (by simp) s).hasDerivAt.mul_const _).sub
          ((hb.differentiable (by simp) s).hasDerivAt.mul_const _)).add
          ((hc.differentiable (by simp) s).hasDerivAt.mul_const _)).deriv
      · intro i
        exact ((((ha.mul contDiff_const).sub (hb.mul contDiff_const)).add
          (hc.mul contDiff_const)).differentiable (by simp) s)
    have hc1 : ∀ s, deriv Γ s = deriv m s • Γ 0 - deriv n s • deriv Γ 0 +
        deriv d s • deriv (deriv Γ) 0 := fun s ↦ by
      conv_lhs => rw [funext hcramer]
      exact hlin_der hm_sm hn_sm hd_sm s
    have hc2 : deriv (deriv Γ) t = deriv (deriv m) t • Γ 0 - deriv (deriv n) t • deriv Γ 0 +
        deriv (deriv d) t • deriv (deriv Γ) 0 := by
      conv_lhs => rw [funext hc1]
      exact hlin_der (show ContDiff ℝ ∞ (deriv m) from hm_sm.iterate_deriv 1)
        (show ContDiff ℝ ∞ (deriv n) from hn_sm.iterate_deriv 1)
        (show ContDiff ℝ ∞ (deriv d) from hd_sm.iterate_deriv 1) t
    have hmat : Matrix.of ![Γ t, deriv Γ t, deriv (deriv Γ) t] =
        Matrix.of ![![m t, -n t, d t], ![deriv m t, -deriv n t, deriv d t],
          ![deriv (deriv m) t, -deriv (deriv n) t, deriv (deriv d) t]] *
        Matrix.of ![Γ 0, deriv Γ 0, deriv (deriv Γ) 0] := by
      ext i j; fin_cases i <;>
        simp [hcramer t, hc1 t, hc2, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hd1 : (Matrix.of ![Γ t, deriv Γ t, deriv (deriv Γ) t]).det = 1 :=
      (det3_def _ _ _).symm.trans (hΓ.det3_eq_one t)
    have hd0_det : (Matrix.of ![Γ 0, deriv Γ 0, deriv (deriv Γ) 0]).det = 1 :=
      (det3_def _ _ _).symm.trans (hΓ.det3_eq_one 0)
    rw [hmat, Matrix.det_mul, hd0_det, mul_one, Matrix.det_fin_three] at hd1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hd1
    dsimp only [Nu, Nv]; rw [hNu_der t, hNv_der t]; linear_combination d t * hd1
  have hu_sm : ∀ t ∈ Ioo 0 T, ContDiffAt ℝ ∞ u t := fun t ht ↦
    hn_sm.contDiffAt.div hd_sm.contDiffAt (hd_pos t ht).ne'
  have hv_sm : ∀ t ∈ Ioo 0 T, ContDiffAt ℝ ∞ v t := fun t ht ↦
    hm_sm.contDiffAt.div hd_sm.contDiffAt (hd_pos t ht).ne'
  have hdu_eq : ∀ t ∈ Ioo 0 T, deriv u t = Nu t / d t ^ 2 := fun t ht ↦
    deriv_div (hn_sm.differentiable (by simp) t) (hd_sm.differentiable (by simp) t)
      (hd_pos t ht).ne'
  have hdv_eq : ∀ t ∈ Ioo 0 T, deriv v t = Nv t / d t ^ 2 := fun t ht ↦
    deriv_div (hm_sm.differentiable (by simp) t) (hd_sm.differentiable (by simp) t)
      (hd_pos t ht).ne'
  have hu_contOn : ∀ a b, 0 < a → b < T → ContinuousOn u (Icc a b) := fun a b ha hb z hz ↦
    (hu_sm z ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩).continuousAt.continuousWithinAt
  have hu_diffOn : ∀ a b, 0 < a → b < T → DifferentiableOn ℝ u (Ioo a b) := fun a b ha hb z hz ↦
    ((hu_sm z ⟨lt_trans ha hz.1, lt_trans hz.2 hb⟩).differentiableAt
      (by simp)).differentiableWithinAt
  obtain ⟨hbound_lo, hbound_hi⟩ := u_tendsto_bounds hΓ.isUnimodularLift3 hΓ.periodic
  have hNu_ne : ∀ y ∈ Ioo 0 T, Nu y ≠ 0 := by
    intro y hy hNu0
    have hWy := hW_poly y; rw [hNu0, zero_mul, zero_sub] at hWy
    have hdy := hd_pos y hy
    have hNv_ne : Nv y ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hWy; linarith
    have hdNu_ne : deriv Nu y ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hWy; linarith
    let Ly := dualLift3 Γ y
    let α := Ly ⬝ᵥ deriv (deriv Γ) 0; let β := -(Ly ⬝ᵥ deriv Γ 0); let γc := Ly ⬝ᵥ Γ 0
    have hLy_eq : ∀ t ∈ Ioo 0 T, Ly ⬝ᵥ Γ t = d t * (α + β * u t + γc * v t) := fun t ht ↦ by
      have hdt := (hd_pos t ht).ne'
      rw [hcramer t, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [α, β, γc, u, v]; field_simp [hdt]; ring
    have hLy_y : α + β * u y + γc * v y = 0 :=
      (mul_eq_zero.mp (hLy_eq y hy ▸ dualLift3_dot_self Γ y)).resolve_left hdy.ne'
    have hγc_zero : γc = 0 := by
      have hev : (fun t ↦ Ly ⬝ᵥ Γ t) =ᶠ[𝓝 y] fun t ↦ d t * (α + β * u t + γc * v t) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun t ht ↦ hLy_eq t ht
      have hlhs : deriv (fun t ↦ Ly ⬝ᵥ Γ t) y = 0 := by
        rw [deriv_dot_const Ly hΓ.contDiff y]; exact dualLift3_dot_deriv Γ y
      have hd_aff : HasDerivAt (fun t ↦ α + β * u t + γc * v t)
          (0 + β * deriv u y + γc * deriv v y) y :=
        ((hasDerivAt_const y α).add (((hu_sm y hy).differentiableAt (by simp)).hasDerivAt.const_mul
          β)).add (((hv_sm y hy).differentiableAt (by simp)).hasDerivAt.const_mul γc)
      have hrhs : deriv (fun t ↦ d t * (α + β * u t + γc * v t)) y =
          deriv d y * (α + β * u y + γc * v y) + d y * (0 + β * deriv u y + γc * deriv v y) :=
        ((hd_sm.differentiable (by simp) y).hasDerivAt.fun_mul hd_aff).deriv
      rw [hev.deriv_eq, hrhs, hLy_y, mul_zero, zero_add, hdu_eq y hy, hdv_eq y hy, hNu0] at hlhs
      have hinner := (mul_eq_zero.mp hlhs).resolve_left hdy.ne'
      have hquot : (γc * Nv y) / d y ^ 2 = 0 := by linear_combination hinner
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hquot).resolve_right
        (pow_ne_zero 2 hdy.ne'))).resolve_right hNv_ne
    have hLy_y' : α + β * u y = 0 := by have h := hLy_y; rwa [hγc_zero, zero_mul, add_zero] at h
    have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
      have hα0 : α = 0 := by have h := hLy_y'; rwa [hβ0, zero_mul, add_zero] at h
      exact hΓ.dualLift3.ne_zero y (solve_frame3 hΓ.isUnimodularLift3 0
        (by rw [dotProduct_comm]; exact hγc_zero)
        (by rw [dotProduct_comm]; linarith)
        (by rw [dotProduct_comm]; exact hα0))
    have hu_inj : ∀ t ∈ Ioo 0 T, t ≠ y → u t ≠ u y := fun t ht hty hut ↦ by
      have hLy_t : Ly ⬝ᵥ Γ t = 0 := by
        rw [hLy_eq t ht, hγc_zero, zero_mul, add_zero, hut, hLy_y', mul_zero]
      rcases lt_or_gt_of_ne hty with hlt | hgt
      · have hp := hpos t y hlt (by linarith [ht.1, hy.2])
        rw [tilingFromCurves_apply, dotProduct_comm] at hp; linarith
      · linarith [hpos_yx t y hgt (by linarith [hy.1, ht.2])]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hNu_sm.iterate_deriv 1).continuous.continuousAt (|deriv Nu y| / 2)
      (half_pos (abs_pos.mpr hdNu_ne))
    have hNu_diff := hNu_sm.differentiable (by simp)
    rcases lt_or_gt_of_ne hdNu_ne with hneg2 | hpos2
    · let η := min (δ / 2) ((T - y) / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith [hy.2])
      have hyη_T : y + η < T := by have : η ≤ (T - y) / 2 := min_le_right _ _; linarith
      obtain ⟨c, hc, mvt⟩ := exists_deriv_eq_slope u (by linarith : y < y + η)
        (hu_contOn y (y + η) hy.1 hyη_T) (hu_diffOn y (y + η) hy.1 hyη_T)
      have hc_mem : c ∈ Ioo 0 T := ⟨by linarith [hy.1, hc.1], by linarith [hc.2]⟩
      obtain ⟨c', hc', mvt'⟩ := exists_deriv_eq_slope Nu hc.1
        hNu_diff.continuous.continuousOn hNu_diff.differentiableOn
      have hc'_dist : dist c' y < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc'.1)]
        have : η ≤ δ / 2 := min_le_left _ _; linarith [hc.2, hc'.2]
      have hb : dist (deriv Nu c') (deriv Nu y) < |deriv Nu y| / 2 := hball hc'_dist
      rw [Real.dist_eq, abs_of_neg hneg2, abs_lt] at hb
      rw [hNu0, sub_zero] at mvt'
      have hNuc : Nu c < 0 := by
        have : Nu c / (c - y) < 0 := mvt' ▸ by linarith
        by_contra hge; push Not at hge
        linarith [div_nonneg hge (by linarith [hc.1] : 0 ≤ c - y)]
      have hduc : deriv u c < 0 := by
        rw [hdu_eq c hc_mem]
        exact div_neg_of_neg_of_pos hNuc (sq_pos_of_ne_zero (hd_pos c hc_mem).ne')
      have hu_lt : u (y + η) < u y := by
        have : (u (y + η) - u y) / (y + η - y) < 0 := mvt ▸ hduc
        by_contra hge; push Not at hge
        linarith [div_nonneg (sub_nonneg.mpr hge) (by linarith : 0 ≤ y + η - y)]
      obtain ⟨t_hi, ht_hi, hu_hi⟩ := hbound_hi (u y) (y + η) hyη_T
      obtain ⟨z, hz, huz⟩ := intermediate_value_Icc ht_hi.1.le
        (hu_contOn (y + η) t_hi (by linarith [hy.1]) ht_hi.2) ⟨hu_lt.le, hu_hi.le⟩
      exact hu_inj z ⟨by linarith [hy.1, hz.1], lt_of_le_of_lt hz.2 ht_hi.2⟩
        (by linarith [hz.1]) huz
    · let η := min (δ / 2) (y / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith [hy.1])
      have hyη_0 : 0 < y - η := by have : η ≤ y / 2 := min_le_right _ _; linarith
      obtain ⟨c, hc, mvt⟩ := exists_deriv_eq_slope u (by linarith : y - η < y)
        (hu_contOn (y - η) y hyη_0 hy.2) (hu_diffOn (y - η) y hyη_0 hy.2)
      have hc_mem : c ∈ Ioo 0 T := ⟨by linarith [hc.1], by linarith [hy.2, hc.2]⟩
      obtain ⟨c', hc', mvt'⟩ := exists_deriv_eq_slope Nu hc.2
        hNu_diff.continuous.continuousOn hNu_diff.differentiableOn
      have hc'_dist : dist c' y < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc'.2)]
        have : η ≤ δ / 2 := min_le_left _ _; linarith [hc.1, hc'.1]
      have hb : dist (deriv Nu c') (deriv Nu y) < |deriv Nu y| / 2 := hball hc'_dist
      rw [Real.dist_eq, abs_of_pos hpos2, abs_lt] at hb
      rw [hNu0, zero_sub] at mvt'
      have hNuc : Nu c < 0 := by
        have : -Nu c / (y - c) > 0 := mvt' ▸ by linarith
        linarith [(div_pos_iff_of_pos_right (by linarith [hc.2] : 0 < y - c)).mp this]
      have hduc : deriv u c < 0 := by
        rw [hdu_eq c hc_mem]
        exact div_neg_of_neg_of_pos hNuc (sq_pos_of_ne_zero (hd_pos c hc_mem).ne')
      have hu_gt : u y < u (y - η) := by
        have : (u y - u (y - η)) / (y - (y - η)) < 0 := mvt ▸ hduc
        by_contra hge; push Not at hge
        linarith [div_nonneg (sub_nonneg.mpr hge) (by linarith : 0 ≤ y - (y - η))]
      obtain ⟨t_lo, ht_lo, hu_lo⟩ := hbound_lo (u y) (y - η) hyη_0
      obtain ⟨z, hz, huz⟩ := intermediate_value_Icc ht_lo.2.le
        (hu_contOn t_lo (y - η) ht_lo.1 (by linarith [hy.2])) ⟨hu_lo.le, hu_gt.le⟩
      exact hu_inj z ⟨lt_of_lt_of_le ht_lo.1 hz.1, by linarith [hz.2, hy.2]⟩
        (by linarith [hz.2]) huz
  have hNu_pos : ∀ y ∈ Ioo 0 T, 0 < Nu y := by
    obtain ⟨t_lo, ht_lo, hu_lo⟩ := hbound_lo 0 (T / 2) (by linarith [hΓ.period_pos])
    obtain ⟨t_hi, ht_hi, hu_hi⟩ := hbound_hi 0 (T / 2) (by linarith [hΓ.period_pos])
    have hlo_lt_hi : t_lo < t_hi := lt_trans ht_lo.2 ht_hi.1
    obtain ⟨c₀, hc₀, mvt₀⟩ := exists_deriv_eq_slope u hlo_lt_hi
      (hu_contOn t_lo t_hi ht_lo.1 ht_hi.2) (hu_diffOn t_lo t_hi ht_lo.1 ht_hi.2)
    have hc₀_mem : c₀ ∈ Ioo 0 T := ⟨lt_trans ht_lo.1 hc₀.1, lt_trans hc₀.2 ht_hi.2⟩
    have hc₀_pos : 0 < Nu c₀ := by
      have hduc₀ : 0 < deriv u c₀ := mvt₀ ▸ div_pos (by linarith) (sub_pos.mpr hlo_lt_hi)
      rw [hdu_eq c₀ hc₀_mem] at hduc₀
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (d c₀))]
    intro y hy; by_contra hle; push Not at hle
    have hy_neg : Nu y < 0 := lt_of_le_of_ne hle (hNu_ne y hy)
    rcases lt_trichotomy y c₀ with hlt | rfl | hgt
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hlt.le hNu_sm.continuous.continuousOn
        ⟨hy_neg.le, hc₀_pos.le⟩
      exact hNu_ne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hc₀_mem.2⟩ hz0
    · linarith
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hgt.le hNu_sm.continuous.continuousOn
        ⟨hy_neg.le, hc₀_pos.le⟩
      exact hNu_ne z ⟨lt_of_lt_of_le hc₀_mem.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hz0
  have hu_strictMono : StrictMonoOn u (Ioo 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 T)
      (fun z hz ↦ (hu_sm z hz).continuousAt.continuousWithinAt)
      (by rw [interior_Ioo]; intro z hz; rw [hdu_eq z hz]
          exact div_pos (hNu_pos z hz) (sq_pos_of_ne_zero (hd_pos z hz).ne'))
  let a := ℓ ⬝ᵥ deriv (deriv Γ) 0; let b := -(ℓ ⬝ᵥ deriv Γ 0); let c := ℓ ⬝ᵥ Γ 0
  have hℓ_eq : ∀ t ∈ Ioo 0 T, ℓ ⬝ᵥ Γ t = d t * (a + b * u t + c * v t) := fun t ht ↦ by
    have hdt := (hd_pos t ht).ne'
    rw [hcramer t, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [a, b, c, u, v]; field_simp [hdt]; ring
  have ht1_mem : t₁ ∈ Ioo 0 T := ⟨ht0, lt_trans h12 (lt_trans h23 htT)⟩
  have ht2_mem : t₂ ∈ Ioo 0 T := ⟨lt_trans ht0 h12, lt_trans h23 htT⟩
  have ht3_mem : t₃ ∈ Ioo 0 T := ⟨lt_trans ht0 (lt_trans h12 h23), htT⟩
  have hz1' : a + b * u t₁ + c * v t₁ = 0 :=
    (mul_eq_zero.mp (hℓ_eq t₁ ht1_mem ▸ z1)).resolve_left (hd_pos t₁ ht1_mem).ne'
  have hz2' : a + b * u t₂ + c * v t₂ = 0 :=
    (mul_eq_zero.mp (hℓ_eq t₂ ht2_mem ▸ z2)).resolve_left (hd_pos t₂ ht2_mem).ne'
  have hz3' : a + b * u t₃ + c * v t₃ = 0 :=
    (mul_eq_zero.mp (hℓ_eq t₃ ht3_mem ▸ z3)).resolve_left (hd_pos t₃ ht3_mem).ne'
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, add_zero] at hz1' hz2'
    have hbu : b * (u t₂ - u t₁) = 0 := by linear_combination hz2' - hz1'
    have hb0 : b = 0 := (mul_eq_zero.mp hbu).resolve_right
      (sub_ne_zero.mpr (hu_strictMono ht1_mem ht2_mem h12).ne')
    have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hz1'; exact hz1'
    exact hℓ (solve_frame3 hΓ.isUnimodularLift3 0 (by rw [dotProduct_comm]; exact hc0)
      (by rw [dotProduct_comm]; linarith) (by rw [dotProduct_comm]; exact ha0))
  · let ψ : ℝ → ℝ := fun t ↦ a / c + (b / c) * u t + v t
    have hψ_z : ∀ t, a + b * u t + c * v t = 0 → ψ t = 0 := fun t h ↦ by
      dsimp [ψ]; field_simp [hc0]; linarith
    have hψ_sm : ∀ t ∈ Ioo 0 T, ContDiffAt ℝ ∞ ψ t := fun t ht ↦
      (contDiffAt_const.add (contDiffAt_const.mul (hu_sm t ht))).add (hv_sm t ht)
    have hψ_d1 : ∀ t ∈ Ioo 0 T, deriv ψ t = ((b / c) * Nu t + Nv t) / d t ^ 2 := fun t ht ↦ by
      have du := ((hu_sm t ht).differentiableAt (by simp)).hasDerivAt
      have dv := ((hv_sm t ht).differentiableAt (by simp)).hasDerivAt
      have hd := (((hasDerivAt_const t (a / c)).fun_add (du.const_mul (b / c))).fun_add dv).deriv
      rw [hd, hdu_eq t ht, hdv_eq t ht]; ring
    obtain ⟨s₁, hs₁, hdψ₁⟩ := exists_deriv_eq_zero h12
      (fun z hz ↦ (hψ_sm z ⟨lt_of_lt_of_le ht1_mem.1 hz.1,
        lt_of_le_of_lt hz.2 ht2_mem.2⟩).continuousAt.continuousWithinAt)
      ((hψ_z t₁ hz1').trans (hψ_z t₂ hz2').symm)
    obtain ⟨s₂, hs₂, hdψ₂⟩ := exists_deriv_eq_zero h23
      (fun z hz ↦ (hψ_sm z ⟨lt_of_lt_of_le ht2_mem.1 hz.1,
        lt_of_le_of_lt hz.2 ht3_mem.2⟩).continuousAt.continuousWithinAt)
      ((hψ_z t₂ hz2').trans (hψ_z t₃ hz3').symm)
    have hs1_mem : s₁ ∈ Ioo 0 T := ⟨lt_trans ht1_mem.1 hs₁.1, lt_trans hs₁.2 ht2_mem.2⟩
    have hs2_mem : s₂ ∈ Ioo 0 T := ⟨lt_trans ht2_mem.1 hs₂.1, lt_trans hs₂.2 ht3_mem.2⟩
    let q : ℝ → ℝ := fun t ↦ (b / c) + Nv t / Nu t
    have hq_z : ∀ s ∈ Ioo 0 T, deriv ψ s = 0 → q s = 0 := fun s hs hds ↦ by
      rw [hψ_d1 s hs, div_eq_zero_iff] at hds
      have hnum := hds.resolve_right (pow_ne_zero 2 (hd_pos s hs).ne')
      rw [show q s = ((b / c) * Nu s + Nv s) / Nu s by dsimp [q]; field_simp [hNu_ne s hs],
        hnum, zero_div]
    have hq_cont : ContinuousOn q (Icc s₁ s₂) := fun z hz ↦
      (continuousAt_const.add (hNv_sm.continuous.continuousAt.div hNu_sm.continuous.continuousAt
        (hNu_ne z ⟨lt_of_lt_of_le hs1_mem.1 hz.1,
          lt_of_le_of_lt hz.2 hs2_mem.2⟩))).continuousWithinAt
    obtain ⟨ξ, hξ, hdq⟩ := exists_deriv_eq_zero (lt_trans hs₁.2 hs₂.1) hq_cont
      ((hq_z s₁ hs1_mem hdψ₁).trans (hq_z s₂ hs2_mem hdψ₂).symm)
    have hξ_mem : ξ ∈ Ioo 0 T := ⟨lt_trans hs1_mem.1 hξ.1, lt_trans hξ.2 hs2_mem.2⟩
    have hdq_val : deriv q ξ = d ξ / Nu ξ ^ 2 := by
      have hdiv := ((hNv_sm.differentiable (by simp) ξ).hasDerivAt.fun_div
        (hNu_sm.differentiable (by simp) ξ).hasDerivAt (hNu_ne ξ hξ_mem)).const_add (b / c)
      rw [hdiv.deriv, mul_comm (deriv Nv ξ) (Nu ξ), hW_poly ξ]
    have hdq_pos : 0 < deriv q ξ := by
      rw [hdq_val]; exact div_pos (hd_pos ξ hξ_mem) (sq_pos_of_ne_zero (hNu_ne ξ hξ_mem))
    linarith

/-- Positivity criterion for closed continuous 2-friezes: the closed continuous 2-frieze of a
closed unimodular lift $\Gamma$ is positive if and only if $\Gamma$ is convex. -/
theorem isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff {T : ℝ} {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) :
    IsPositiveClosedContinuousTwoFrieze T (tilingFromCurves Γ (dualLift3 Γ))
        (tilingFromCurves (dualLift3 Γ) Γ) ↔
      IsConvexUnimodularLift3 T Γ := by
  have hcl : IsClosedContinuousTwoFrieze T (tilingFromCurves Γ (dualLift3 Γ))
      (tilingFromCurves (dualLift3 Γ) Γ) := by
    have h := (isClosedContinuousTwoFrieze_tilingFromCurves_iff hΓ hΓ.dualLift3).mpr rfl
    rwa [twoFriezePartner_tilingFromCurves hΓ.isUnimodularLift3 hΓ.dualLift3.isUnimodularLift3,
      hΓ.dualLift3_dualLift3] at h
  constructor
  · intro hpos_fg
    obtain ⟨-, hposF, -⟩ := (isPositiveClosedContinuousTwoFrieze_iff _ _ _).mp hpos_fg
    have hpos_yx : ∀ x y : ℝ, y < x → x < y + T → 0 < dualLift3 Γ y ⬝ᵥ Γ x := fun x y hyx hxT ↦ by
      have hp := hposF x (y + T) hxT (by linarith)
      rwa [tilingFromCurves_apply, hΓ.dualLift3.periodic y, dotProduct_comm] at hp
    have no_tan : ∀ z w : ℝ, (z < w ∧ w < z + T ∨ w < z ∧ z < w + T) →
        ∀ ℓ : Fin 3 → ℝ, ℓ ≠ 0 → ℓ ⬝ᵥ Γ z = 0 → ℓ ⬝ᵥ Γ w = 0 → ℓ ⬝ᵥ deriv Γ z ≠ 0 := by
      intro z w hzw ℓ hℓ zz zw hdz
      let c := ℓ ⬝ᵥ deriv (deriv Γ) z
      have hℓ_eq : ℓ = c • dualLift3 Γ z := sub_eq_zero.mp <|
        solve_frame3 hΓ.isUnimodularLift3 z (v := ℓ - c • dualLift3 Γ z)
          (by rw [dotProduct_sub, dotProduct_smul, dotProduct_comm _ (dualLift3 Γ z),
                dualLift3_dot_self, smul_zero, dotProduct_comm, zz, sub_zero])
          (by rw [dotProduct_sub, dotProduct_smul, dotProduct_comm _ (dualLift3 Γ z),
                dualLift3_dot_deriv, smul_zero, dotProduct_comm, hdz, sub_zero])
          (by rw [dotProduct_sub, dotProduct_smul, dotProduct_comm _ (dualLift3 Γ z),
                hΓ.isUnimodularLift3.dualLift3_dot_deriv_deriv, smul_eq_mul, mul_one,
                dotProduct_comm, sub_self])
      have hc_ne : c ≠ 0 := fun hc0 ↦ hℓ (by rw [hℓ_eq, hc0, zero_smul])
      have hdot_w : dualLift3 Γ z ⬝ᵥ Γ w = 0 := by
        rw [hℓ_eq, smul_dotProduct, smul_eq_mul] at zw
        exact (mul_eq_zero.mp zw).resolve_left hc_ne
      rcases hzw with ⟨hlt, hltT⟩ | ⟨hgt, hgtT⟩
      · linarith [hpos_yx w z hlt hltT]
      · have hp := hposF w z hgt hgtT; rw [tilingFromCurves_apply, dotProduct_comm] at hp; linarith
    refine ⟨hΓ, fun x₀ ℓ hℓ ↦ ⟨?_, fun x₁ x₂ hx₀ h12 hxT z1 z2 ↦
      ⟨no_tan x₁ x₂ (Or.inl ⟨h12, by linarith⟩) ℓ hℓ z1 z2,
       no_tan x₂ x₁ (Or.inr ⟨h12, by linarith⟩) ℓ hℓ z2 z1⟩⟩⟩
    intro x₁ x₂ x₃ hx₀ h12 h23 hxT z1 z2 z3
    let p := ((x₃ - T) + x₁) / 2
    let Γp : ℝ → Fin 3 → ℝ := fun t ↦ Γ (t + p)
    have hΓp_d1 : deriv Γp = fun t ↦ deriv Γ (t + p) := funext fun t ↦ deriv_comp_add_const Γ p t
    have hΓp_d2 : deriv (deriv Γp) = fun t ↦ deriv (deriv Γ) (t + p) :=
      funext fun t ↦ by rw [hΓp_d1]; exact deriv_comp_add_const (deriv Γ) p t
    have hΓp : IsClosedUnimodularLift3 T Γp :=
      ⟨hΓ.period_pos, (isUnimodularLift3_iff _).mpr
        ⟨hΓ.contDiff.comp (contDiff_id.add contDiff_const), fun t ↦ by
          rw [hΓp_d2, hΓp_d1]; exact hΓ.det3_eq_one (t + p)⟩,
        fun t ↦ by dsimp [Γp]; rw [show t + T + p = (t + p) + T by ring, hΓ.periodic (t + p)]⟩
    have hdual_p : dualLift3 Γp = fun t ↦ dualLift3 Γ (t + p) :=
      funext fun t ↦ by rw [dualLift3_def, dualLift3_def, hΓp_d1]
    have hpos_p : ∀ a b : ℝ, a < b → b < a + T →
        0 < tilingFromCurves Γp (dualLift3 Γp) (a, b) := fun a b hab hbT ↦ by
      rw [tilingFromCurves_apply, hdual_p]
      simpa [tilingFromCurves_apply] using hposF (a + p) (b + p) (by linarith) (by linarith)
    exact no_three_zeros_on_open_period hΓp hpos_p hℓ
      (show 0 < x₁ - p by dsimp [p]; linarith)
      (by linarith : x₁ - p < x₂ - p) (by linarith : x₂ - p < x₃ - p)
      (show x₃ - p < T by dsimp [p]; linarith)
      (by dsimp [Γp]; rw [sub_add_cancel]; exact z1)
      (by dsimp [Γp]; rw [sub_add_cancel]; exact z2)
      (by dsimp [Γp]; rw [sub_add_cancel]; exact z3)
  · intro hconv
    have hposF := convex_imp_positive hconv
    rw [isPositiveClosedContinuousTwoFrieze_iff]
    refine ⟨hcl, hposF, fun x y hxy hyT ↦ ?_⟩
    rw [hcl.eq_swap x y]
    have hp := hposF y (x + T) hyT (by linarith)
    rw [tilingFromCurves_apply, hΓ.dualLift3.periodic x] at hp
    simpa [tilingFromCurves_apply, dotProduct_comm] using hp

/-! ### 4. One-to-One Correspondence Theorems -/

/-- $\mathrm{SL}_3(\mathbb{R})$-equivalence setoid on closed locally convex projective curves of
period $T$ in $\mathbb{RP}^2$. -/
def SL3ProjCurveSetoid (T : ℝ) :
    Setoid {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsClosedLocallyConvexProjCurve3 T γ} where
  r γ₁ γ₂ := ∃ g : SL(3, ℝ), ∀ t : AddCircle T, γ₂.1 t = g • γ₁.1 t
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun t ↦ by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun t ↦ by rw [hg t, inv_smul_smul]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, fun t ↦ by rw [hg₂ t, hg₁ t, mul_smul]⟩ }

/-- $\mathrm{SL}_3(\mathbb{R})$-equivalence setoid on convex closed projective curves of period
$T$ in $\mathbb{RP}^2$. -/
def SL3ConvexProjCurveSetoid (T : ℝ) :
    Setoid {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsConvexProjCurve3 T γ} where
  r γ₁ γ₂ := ∃ g : SL(3, ℝ), ∀ t : AddCircle T, γ₂.1 t = g • γ₁.1 t
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun t ↦ by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun t ↦ by rw [hg t, inv_smul_smul]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, fun t ↦ by rw [hg₂ t, hg₁ t, mul_smul]⟩ }

private def closedTwoFriezeOfCurve {T : ℝ}
    (γ : {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsClosedLocallyConvexProjCurve3 T γ}) :
    {fg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) // IsClosedContinuousTwoFrieze T fg.1 fg.2} :=
  let Γ := closedUnimodularLift3Of γ.2
  let hΓ := isClosedUnimodularLift3_closedUnimodularLift3Of γ.2
  ⟨(tilingFromCurves Γ (dualLift3 Γ), tilingFromCurves (dualLift3 Γ) Γ), by
    have h := (isClosedContinuousTwoFrieze_tilingFromCurves_iff hΓ hΓ.dualLift3).mpr rfl
    rwa [twoFriezePartner_tilingFromCurves hΓ.isUnimodularLift3 hΓ.dualLift3.isUnimodularLift3,
      hΓ.dualLift3_dualLift3] at h⟩

private lemma closedTwoFriezeOfCurve_eq_of_equiv {T : ℝ}
    {γ₁ γ₂ : {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsClosedLocallyConvexProjCurve3 T γ}}
    (h : (SL3ProjCurveSetoid T).r γ₁ γ₂) :
    closedTwoFriezeOfCurve γ₁ = closedTwoFriezeOfCurve γ₂ := by
  obtain ⟨g, hg⟩ := h
  have hΓ₁ := isClosedUnimodularLift3_closedUnimodularLift3Of γ₁.2
  have hlift : closedUnimodularLift3Of γ₂.2 = fun x ↦ g • closedUnimodularLift3Of γ₁.2 x := by
    refine closedUnimodularLift3Of_eq_of_proj γ₂.2 (hΓ₁.sl3_smul g) fun x ↦ ?_
    rw [← Projectivization.smul_mk g (hΓ₁.ne_zero x), proj_closedUnimodularLift3Of γ₁.2 x, hg]
  have hdual : dualLift3 (closedUnimodularLift3Of γ₂.2) =
      fun x ↦ dualSL3Act g • dualLift3 (closedUnimodularLift3Of γ₁.2) x := by
    funext x; rw [hlift, dualLift3_sl3_smul g hΓ₁.contDiff x]
  apply Subtype.ext; apply Prod.ext
  · change tilingFromCurves (closedUnimodularLift3Of γ₁.2) _ =
      tilingFromCurves (closedUnimodularLift3Of γ₂.2) _
    rw [hdual, hlift, tilingFromCurves_sl3_invariant]
  · change tilingFromCurves _ (closedUnimodularLift3Of γ₁.2) =
      tilingFromCurves _ (closedUnimodularLift3Of γ₂.2)
    rw [hdual, hlift]
    have hinv := tilingFromCurves_sl3_invariant (dualSL3Act g)
      (dualLift3 (closedUnimodularLift3Of γ₁.2)) (closedUnimodularLift3Of γ₁.2)
    rw [dualSL3Act_dualSL3Act] at hinv
    exact hinv.symm

private def curveOfClosedTwoFrieze {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) :
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsClosedLocallyConvexProjCurve3 T γ} :=
  let hΓ := hFG.exists_closedUnimodularLift3.choose_spec.1
  ⟨projCurve3OfClosedLift T hFG.exists_closedUnimodularLift3.choose hΓ,
    isClosedLocallyConvexProjCurve3_projCurve3OfClosedLift hΓ⟩

private lemma curveOfClosedTwoFrieze_left_inv {T : ℝ}
    (γ : {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsClosedLocallyConvexProjCurve3 T γ}) :
    (SL3ProjCurveSetoid T).r (curveOfClosedTwoFrieze (closedTwoFriezeOfCurve γ).2) γ := by
  let fg := closedTwoFriezeOfCurve γ
  let Γ₁ := fg.2.exists_closedUnimodularLift3.choose
  have hspec := fg.2.exists_closedUnimodularLift3.choose_spec
  let Γ₂ := closedUnimodularLift3Of γ.2
  have hΓ₂ := isClosedUnimodularLift3_closedUnimodularLift3Of γ.2
  obtain ⟨g, hg, -⟩ := existsUnique_sl3_of_closedTwoFrieze_eq hspec.1 hΓ₂ hspec.2.1.symm
  refine ⟨g, fun t ↦ Quotient.inductionOn t fun x ↦ ?_⟩
  change γ.1 (x : AddCircle T) = g • projCurve3OfClosedLift T Γ₁ hspec.1 (x : AddCircle T)
  rw [projCurve3OfClosedLift_coe, Projectivization.smul_mk, ← proj_closedUnimodularLift3Of γ.2 x,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul]; exact (hg x).symm⟩

private lemma closedTwoFriezeOfCurve_right_inv {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) :
    (closedTwoFriezeOfCurve (curveOfClosedTwoFrieze hFG)).1 = (F, G) := by
  let Γ := hFG.exists_closedUnimodularLift3.choose
  have hspec := hFG.exists_closedUnimodularLift3.choose_spec
  have hlift : closedUnimodularLift3Of (curveOfClosedTwoFrieze hFG).2 = Γ :=
    closedUnimodularLift3Of_eq_of_proj _ hspec.1 fun _ ↦ rfl
  apply Prod.ext
  · change tilingFromCurves (closedUnimodularLift3Of _) _ = F
    rw [hlift, ← hspec.2.1]
  · change tilingFromCurves _ (closedUnimodularLift3Of _) = G
    rw [hlift, ← hspec.2.2]

/-- Explicit one-to-one correspondence between $\mathrm{SL}_3(\mathbb{R})$-equivalence classes of
closed locally convex projective curves of period $T$ in $\mathbb{RP}^2$ and closed continuous
2-frieze patterns of period $T$. -/
def closedTwoFriezeCurveEquiv (T : ℝ) :
    Quotient (SL3ProjCurveSetoid T) ≃
      {fg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) // IsClosedContinuousTwoFrieze T fg.1 fg.2} where
  toFun := Quotient.lift closedTwoFriezeOfCurve fun _ _ h ↦ closedTwoFriezeOfCurve_eq_of_equiv h
  invFun fg := ⟦curveOfClosedTwoFrieze fg.2⟧
  left_inv q := Quotient.inductionOn q fun γ ↦ Quotient.sound (curveOfClosedTwoFrieze_left_inv γ)
  right_inv fg := Subtype.ext (closedTwoFriezeOfCurve_right_inv fg.2)

private def positiveTwoFriezeOfCurve {T : ℝ}
    (γ : {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsConvexProjCurve3 T γ}) :
    {fg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) // IsPositiveClosedContinuousTwoFrieze T fg.1 fg.2} :=
  ⟨(closedTwoFriezeOfCurve ⟨γ.1, γ.2.1⟩).1,
    (isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
      (isClosedUnimodularLift3_closedUnimodularLift3Of γ.2.1)).mpr γ.2.2⟩

private def curveOfPositiveTwoFrieze {T : ℝ}
    (fg : {fg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) // IsPositiveClosedContinuousTwoFrieze T fg.1 fg.2}) :
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ) // IsConvexProjCurve3 T γ} :=
  let hcl := fg.2.isClosedContinuousTwoFrieze
  let c := curveOfClosedTwoFrieze hcl
  let Γ := hcl.exists_closedUnimodularLift3.choose
  have hspec := hcl.exists_closedUnimodularLift3.choose_spec
  have hconv : IsConvexUnimodularLift3 T Γ := by
    refine (isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff hspec.1).mp ?_
    rw [← hspec.2.1, ← hspec.2.2]; exact fg.2
  have hlift : closedUnimodularLift3Of c.2 = Γ :=
    closedUnimodularLift3Of_eq_of_proj c.2 hspec.1 fun _ ↦ rfl
  ⟨c.1, ⟨c.2, hlift ▸ hconv⟩⟩

/-- Explicit one-to-one correspondence between $\mathrm{SL}_3(\mathbb{R})$-equivalence classes of
convex closed projective curves of period $T$ in $\mathbb{RP}^2$ and positive closed continuous
2-frieze patterns of period $T$. -/
def positiveClosedTwoFriezeCurveEquiv (T : ℝ) :
    Quotient (SL3ConvexProjCurveSetoid T) ≃
      {fg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) // IsPositiveClosedContinuousTwoFrieze T fg.1 fg.2} where
  toFun := Quotient.lift positiveTwoFriezeOfCurve fun γ₁ γ₂ h ↦
    Subtype.ext (by
      dsimp only [positiveTwoFriezeOfCurve]
      exact congrArg Subtype.val
        (closedTwoFriezeOfCurve_eq_of_equiv (γ₁ := ⟨γ₁.1, γ₁.2.1⟩) (γ₂ := ⟨γ₂.1, γ₂.2.1⟩) h))
  invFun fg := ⟦curveOfPositiveTwoFrieze fg⟧
  left_inv q := Quotient.inductionOn q fun γ ↦
    Quotient.sound (curveOfClosedTwoFrieze_left_inv ⟨γ.1, γ.2.1⟩)
  right_inv fg := Subtype.ext (closedTwoFriezeOfCurve_right_inv fg.2.isClosedContinuousTwoFrieze)

end Papers.arxiv_2603_19872
