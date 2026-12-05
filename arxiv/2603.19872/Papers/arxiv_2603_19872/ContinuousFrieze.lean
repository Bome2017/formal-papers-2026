module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.SymplecticCore
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Continuous Frieze Patterns and Convex Projective Curves in $\mathbb{RP}^1$

This module formalizes Section 2 (`\label{sect:mot}`, lines 148–175) of Serge Tabachnikov's *On
continuous 2-frieze patterns* (`arXiv:2603.19872`), establishing the Ovsienko–Tabachnikov
classification of closed continuous frieze patterns via $\mathrm{SL}_2(\mathbb{R})$-equivalence
classes of convex closed projective curves in $\mathbb{RP}^1$ and Hill operators, together with
the affine coordinate formula and the $\mathrm{Diff}_+(S^1)$ action via `TauCeti.Diff` (the
Kirillov–Virasoro continuous cluster limit `\label{thm:cfrsymp}` is formalized in
`FriezeSymplectic.lean`). All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `det2`: planar determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on `Fin 2 → ℝ`, with
  `SL(2, ℝ)`-invariance `det2_sl2_smul`.
* `IsFriezeCurveLift`, `exists_polarAngle_of_det2_deriv_pos`, `projCurveOfLift`,
  `isFriezeCurveLift_normalizeCurveLift`, `trigLift`, `reparamFriezeLift`: normalized unimodular
  antiperiodic lifts of convex closed projective curves on `AddCircle T → ℙ ℝ (Fin 2 → ℝ)`.
* `SL2LiftEquiv`, `sl2LiftSetoid`, `hillPotential`, `IsClosedAntiPeriodicHillPotential`,
  `friezeCurveEquiv`: the Hill differential equation and the explicit equivalence between
  $\mathrm{SL}_2(\mathbb{R})$-orbits of convex projective curves and closed continuous friezes.
* `affineFrieze`, `isContinuousFrieze_affineFrieze`, `IsOrientationPreservingCircleDiff`,
  `exists_isFriezeCurveLift_of_circleDiff`: the affine coordinate formula
  $(f(y) - f(x)) / \sqrt{f'(x) f'(y)}$ and the $\mathrm{Diff}_+(S^1)$ pullback action.

## Source correspondence

* `Draft5.tex`, Section 2 (`\label{sect:mot}`, lines 148–175):
  Theorem 1 (`\label{thm:cfrcurve}`), affine formula (line 172), and $\mathrm{Diff}_+(S^1)$
  action. (Theorem `\label{thm:cfrsymp}` is in `FriezeSymplectic.lean`.)
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set intervalIntegral
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Planar Determinant and `SL(2, ℝ)` Action -/

/-- Planar determinant $\det(u, v)$ of two vectors `u, v : Fin 2 → ℝ`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ := (Matrix.of ![u, v]).det
/-- Definitional unfolding of `det2`. -/
theorem det2_def (u v : Fin 2 → ℝ) : det2 u v = (Matrix.of ![u, v]).det := by rfl
/-- Coordinate expansion of `det2`: `det2 u v = u 0 * v 1 - u 1 * v 0`. -/
@[grind =] theorem det2_apply (u v : Fin 2 → ℝ) :
    det2 u v = u 0 * v 1 - u 1 * v 0 := by rw [det2_def, Matrix.det_fin_two]; rfl
/-- Alternating self-vanishing of `det2`. -/
@[simp] theorem det2_self (u : Fin 2 → ℝ) : det2 u u = 0 := by simp [det2_apply]; ring
/-- Left zero rule for `det2`. -/
@[simp] theorem det2_zero_left (v : Fin 2 → ℝ) : det2 0 v = 0 := by simp [det2_apply]
/-- Right zero rule for `det2`. -/
@[simp] theorem det2_zero_right (u : Fin 2 → ℝ) : det2 u 0 = 0 := by simp [det2_apply]
/-- Skew-symmetry of `det2`. -/
theorem det2_swap (u v : Fin 2 → ℝ) : det2 v u = -det2 u v := by simp [det2_apply]; ring
/-- Left negation rule for `det2`. -/
@[simp] theorem det2_neg_left (u v : Fin 2 → ℝ) : det2 (-u) v = -det2 u v := by
  simp [det2_apply]; ring
/-- Right negation rule for `det2`. -/
@[simp] theorem det2_neg_right (u v : Fin 2 → ℝ) : det2 u (-v) = -det2 u v := by
  simp [det2_apply]; ring
/-- Left scalar multiplication rule for `det2`. -/
@[simp] theorem det2_smul_left (c : ℝ) (u v : Fin 2 → ℝ) : det2 (c • u) v = c * det2 u v := by
  simp [det2_apply]; ring
/-- Right scalar multiplication rule for `det2`. -/
@[simp] theorem det2_smul_right (c : ℝ) (u v : Fin 2 → ℝ) : det2 u (c • v) = c * det2 u v := by
  simp [det2_apply]; ring
/-- Left additivity of `det2`. -/
theorem det2_add_left (u₁ u₂ v : Fin 2 → ℝ) :
    det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by simp [det2_apply]; ring
/-- Right additivity of `det2`. -/
theorem det2_add_right (u v₁ v₂ : Fin 2 → ℝ) :
    det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by simp [det2_apply]; ring
/-- Left subtraction rule for `det2`. -/
theorem det2_sub_left (u₁ u₂ v : Fin 2 → ℝ) :
    det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by simp [det2_apply]; ring
/-- Right subtraction rule for `det2`. -/
theorem det2_sub_right (u v₁ v₂ : Fin 2 → ℝ) :
    det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by simp [det2_apply]; ring

/-- Plücker identity for `det2`. -/
theorem det2_plucker (u₁ u₂ v₁ v₂ : Fin 2 → ℝ) :
    det2 u₁ v₁ * det2 u₂ v₂ - det2 u₂ v₁ * det2 u₁ v₂ = det2 u₁ u₂ * det2 v₁ v₂ := by
  simp [det2_apply]; ring

/-- Invariance of `det2` under the action of `Matrix.SpecialLinearGroup (Fin 2) ℝ`. -/
@[simp] theorem det2_sl2_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    det2 (g • u) (g • v) = det2 u v := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [Matrix.det_fin_two] at h
  have hs : ∀ w : Fin 2 → ℝ,
      (g • w) 0 = g 0 0 * w 0 + g 0 1 * w 1 ∧ (g • w) 1 = g 1 0 * w 0 + g 1 1 * w 1 := fun w ↦ by
    simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, and_self]
  rw [det2_apply, (hs u).1, (hs u).2, (hs v).1, (hs v).2, det2_apply]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hdet

/-- Two nonzero vectors in `ℝ²` represent the same point of `ℝℙ¹` iff `det2 u v = 0`. -/
theorem det2_eq_zero_iff_mk_eq {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv ↔ det2 u v = 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, det2_smul_left, det2_self, mul_zero], fun hdet ↦ ?_⟩
  rw [det2_apply] at hdet
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨u 0 / v 0, funext fun i ↦ ?_⟩
    fin_cases i
    · exact div_mul_cancel₀ _ hv0
    · dsimp; field_simp [hv0]; linarith
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨u 1 / v 1, funext fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [hv0, mul_zero, sub_zero] at hdet
      rw [hv0, mul_zero]; exact ((mul_eq_zero.mp hdet).resolve_right hv1).symm
    · exact div_mul_cancel₀ _ hv1

/-- Cramer's rule in `ℝ²`: if `det2 u v = 1`, any `w` expands in the basis `(u, v)`. -/
theorem eq_smul_add_smul_of_det2_eq_one {u v w : Fin 2 → ℝ} (huv : det2 u v = 1) :
    w = det2 w v • u + det2 u w • v := by
  ext i; rw [det2_apply] at huv; fin_cases i <;> simp [det2_apply]
  · linear_combination -w 0 * huv
  · linear_combination -w 1 * huv

/-- Bridge from `det2` to `planarWronskian`. -/
theorem det2_eq_planarWronskian (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    det2 ![y₁ x, y₂ x] ![deriv y₁ x, deriv y₂ x] = planarWronskian y₁ y₂ x := by
  rw [det2_apply, planarWronskian_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Derivative rule for `x ↦ det2 (f x) (g x)`. -/
theorem hasDerivAt_det2 {f g : ℝ → Fin 2 → ℝ} {f' g' : Fin 2 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ det2 (f t) (g t)) (det2 f' (g x) + det2 (f x) g') x := by
  have hd := (((hasDerivAt_pi.mp hf) 0).fun_mul ((hasDerivAt_pi.mp hg) 1)).fun_sub
    (((hasDerivAt_pi.mp hf) 1).fun_mul ((hasDerivAt_pi.mp hg) 0))
  rw [show (fun t ↦ f t 0 * g t 1 - f t 1 * g t 0) = fun t ↦ det2 (f t) (g t) from
    funext fun t ↦ (det2_apply (f t) (g t)).symm] at hd
  convert hd using 1; simp [det2_apply]; ring

/-- Smoothness preservation for `det2`. -/
theorem contDiff_det2 {n : WithTop ℕ∞} {f g : ℝ → Fin 2 → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t ↦ det2 (f t) (g t)) := by
  rw [show (fun t ↦ det2 (f t) (g t)) = fun t ↦ f t 0 * g t 1 - f t 1 * g t 0 from
    funext fun t ↦ det2_apply (f t) (g t)]
  exact ((contDiff_pi.mp hf 0).mul (contDiff_pi.mp hg 1)).sub
    ((contDiff_pi.mp hf 1).mul (contDiff_pi.mp hg 0))

private lemma contDiff_rpow_neg_half {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (fun x ↦ f x ^ (-(1 / 2 : ℝ))) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').comp x hf.contDiffAt

private lemma rpow_neg_half_mul_self {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
  rw [← Real.rpow_add ha, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]

private lemma deriv_sl2_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {Γ : ℝ → Fin 2 → ℝ} (hΓ : Differentiable ℝ Γ) (x : ℝ) :
    deriv (fun t ↦ g • Γ t) x = g • deriv Γ x :=
  (g.1.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hΓ x).hasDerivAt).deriv

private lemma deriv_coord_eq {Γ : ℝ → Fin 2 → ℝ} (hΓ : Differentiable ℝ Γ)
    (i : Fin 2) (x : ℝ) : deriv (fun t ↦ Γ t i) x = deriv Γ x i :=
  ((hasDerivAt_pi.mp (hΓ x).hasDerivAt) i).deriv

private lemma deriv_deriv_coord_eq {Γ : ℝ → Fin 2 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (i : Fin 2) (x : ℝ) : deriv (deriv (fun t ↦ Γ t i)) x = deriv (deriv Γ) x i := by
  rw [funext (deriv_coord_eq (hΓ.differentiable (by simp)) i)]
  exact deriv_coord_eq ((hΓ.iterate_deriv 1).differentiable (by simp)) i x

/-! ### 2. Normalized Unimodular Lifts and Convex Projective Curves in `ℝℙ¹` -/

/-- A normalized unimodular lift of a closed convex projective curve of period `T > 0` in
`ℝℙ¹`: smooth, unit Wronskian `det2 Γ Γ' = 1`, `T`-antiperiodic, and strictly positive on
`x < y < x + T`. -/
def IsFriezeCurveLift (T : ℝ) (Γ : ℝ → Fin 2 → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ Γ ∧
    (∀ x, det2 (Γ x) (deriv Γ x) = 1) ∧
    (∀ x, Γ (x + T) = -Γ x) ∧
    (∀ x y, x < y → y < x + T → 0 < det2 (Γ x) (Γ y))

/-- Unfolding equivalence for `IsFriezeCurveLift`. -/
theorem isFriezeCurveLift_iff (T : ℝ) (Γ : ℝ → Fin 2 → ℝ) :
    IsFriezeCurveLift T Γ ↔
      0 < T ∧ ContDiff ℝ ∞ Γ ∧ (∀ x, det2 (Γ x) (deriv Γ x) = 1) ∧
        (∀ x, Γ (x + T) = -Γ x) ∧ (∀ x y, x < y → y < x + T → 0 < det2 (Γ x) (Γ y)) := Iff.rfl

/-- Positivity of the period of an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.period_pos {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ) :
    0 < T := h.1
/-- Smoothness of an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.contDiff {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ) :
    ContDiff ℝ ∞ Γ := h.2.1
/-- Unit Wronskian condition of an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.det2_deriv {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    (x : ℝ) : det2 (Γ x) (deriv Γ x) = 1 := h.2.2.1 x
/-- Antiperiodicity of an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.antiperiodic {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    (x : ℝ) : Γ (x + T) = -Γ x := h.2.2.2.1 x
/-- Positivity on `(x, x + T)` for an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.pos {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    {x y : ℝ} (hxy : x < y) (hyT : y < x + T) : 0 < det2 (Γ x) (Γ y) := h.2.2.2.2 x y hxy hyT
/-- Nonvanishing of an `IsFriezeCurveLift`. -/
theorem IsFriezeCurveLift.ne_zero {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    (x : ℝ) : Γ x ≠ 0 := fun hx ↦ by
  have h1 := h.det2_deriv x; rw [hx, det2_apply] at h1; simp at h1

/-- Integer-shift antiperiodicity `Γ (x + k * T) = (-1)^k • Γ x`. -/
theorem IsFriezeCurveLift.add_int_mul {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    (x : ℝ) (k : ℤ) : Γ (x + (k : ℝ) * T) = ((-1 : ℝ) ^ k) • Γ x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (x + ((n : ℤ) : ℝ) * T) + T by push_cast; ring,
      h.antiperiodic, ih x, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_smul]; simp
  | pred n ih =>
    have hstep := h.antiperiodic (x + ((-n - 1 : ℤ) : ℝ) * T)
    rw [show x + ((-n - 1 : ℤ) : ℝ) * T + T = x + ((-n : ℤ) : ℝ) * T by push_cast; ring] at hstep
    have heq := congrArg Neg.neg hstep; rw [neg_neg, ih x] at heq
    rw [← heq, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; simp [div_eq_mul_inv, neg_smul]

/-- Left action of `SL(2, ℝ)` preserves `IsFriezeCurveLift T`. -/
theorem IsFriezeCurveLift.sl2_smul {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeCurveLift T Γ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : IsFriezeCurveLift T (fun x ↦ g • Γ x) :=
  ⟨h.period_pos, g.1.mulVecLin.toContinuousLinearMap.contDiff.comp h.contDiff,
    fun x ↦ by rw [deriv_sl2_smul g (h.contDiff.differentiable (by simp)) x, det2_sl2_smul,
      h.det2_deriv x],
    fun x ↦ by dsimp only; rw [h.antiperiodic x, smul_neg],
    fun x y hxy hyT ↦ by dsimp only; rw [det2_sl2_smul]; exact h.pos hxy hyT⟩

/-- Unimodular rescaling normalization of any positively oriented curve `σ : ℝ → Fin 2 → ℝ`. -/
def normalizeCurveLift (σ : ℝ → Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (det2 (σ x) (deriv σ x)) ^ (-(1 / 2 : ℝ)) • σ x
/-- Definitional unfolding of `normalizeCurveLift`. -/
theorem normalizeCurveLift_def (σ : ℝ → Fin 2 → ℝ) :
    normalizeCurveLift σ = fun x ↦ (det2 (σ x) (deriv σ x)) ^ (-(1 / 2 : ℝ)) • σ x := by rfl
/-- Pointwise evaluation of `normalizeCurveLift`. -/
@[simp, grind =] theorem normalizeCurveLift_apply (σ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    normalizeCurveLift σ x = (det2 (σ x) (deriv σ x)) ^ (-(1 / 2 : ℝ)) • σ x := by rfl

/-- **Polar angle representation** for any smooth positively oriented curve `σ : ℝ → ℝ²` with
`0 < det2 (σ x) (deriv σ x)` everywhere. -/
theorem exists_polarAngle_of_det2_deriv_pos {σ : ℝ → Fin 2 → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ x, 0 < det2 (σ x) (deriv σ x)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, deriv θ x = det2 (σ x) (deriv σ x) / (σ x 0 ^ 2 + σ x 1 ^ 2)) ∧
      (∀ x, 0 < deriv θ x) ∧ StrictMono θ ∧
      (∀ x, (σ x 0 : ℂ) + Complex.I * σ x 1 =
        Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Complex.exp (θ x * Complex.I)) ∧
      (∀ x, σ x 0 = Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.cos (θ x)) ∧
      (∀ x, σ x 1 = Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.sin (θ x)) ∧
      (∀ x y, det2 (σ x) (σ y) =
        Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.sqrt (σ y 0 ^ 2 + σ y 1 ^ 2) *
          Real.sin (θ y - θ x)) := by
  have hσ_ne : ∀ x, σ x 0 ^ 2 + σ x 1 ^ 2 ≠ 0 := fun x h0 ↦ by
    have h1 : σ x 0 = 0 := by nlinarith [sq_nonneg (σ x 0), sq_nonneg (σ x 1)]
    have h2 : σ x 1 = 0 := by nlinarith [sq_nonneg (σ x 0), sq_nonneg (σ x 1)]
    have hp := hpos x; rw [det2_apply, h1, h2] at hp; simp at hp
  have hσ_sq_pos : ∀ x, 0 < σ x 0 ^ 2 + σ x 1 ^ 2 := fun x ↦
    lt_of_le_of_ne (by positivity) (hσ_ne x).symm
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun x ↦ Real.sqrt_pos.mpr (hσ_sq_pos x)
  have hσ0 := contDiff_pi.mp hσ 0; have hσ1 := contDiff_pi.mp hσ 1
  have hdet_eq : ∀ x, det2 (σ x) (deriv σ x) =
      σ x 0 * deriv (fun t ↦ σ t 1) x - σ x 1 * deriv (fun t ↦ σ t 0) x := fun x ↦ by
    rw [det2_apply, deriv_coord_eq (hσ.differentiable (by simp)) 0 x,
      deriv_coord_eq (hσ.differentiable (by simp)) 1 x]
  let dθ : ℝ → ℝ := fun x ↦ det2 (σ x) (deriv σ x) / (σ x 0 ^ 2 + σ x 1 ^ 2)
  have hdθ_sm : ContDiff ℝ ∞ dθ :=
    (contDiff_det2 hσ (hσ.iterate_deriv 1)).div ((hσ0.pow 2).add (hσ1.pow 2)) hσ_ne
  let z0 : ℂ := (σ 0 0 : ℂ) + Complex.I * σ 0 1
  let θ₀ : ℝ := Complex.arg z0
  let θ : ℝ → ℝ := fun x ↦ θ₀ + ∫ t in (0 : ℝ)..x, dθ t
  have hθ_hd : ∀ x, HasDerivAt θ (dθ x) x := fun x ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hdθ_sm.continuous.intervalIntegrable 0 x)
      (hdθ_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hdθ_sm.continuous.continuousAt
    simpa [θ] using (hasDerivAt_const x θ₀).fun_add hi
  have hθ_sm : ContDiff ℝ ∞ θ := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hθ_hd x).differentiableAt, (funext fun x ↦ (hθ_hd x).deriv).symm ▸ hdθ_sm⟩
  have hθ_deriv : ∀ x, deriv θ x = dθ x := fun x ↦ (hθ_hd x).deriv
  have hθ_pos : ∀ x, 0 < deriv θ x := fun x ↦ hθ_deriv x ▸ div_pos (hpos x) (hσ_sq_pos x)
  have hr_deriv : ∀ x, HasDerivAt r
      ((σ x 0 * deriv (fun t ↦ σ t 0) x + σ x 1 * deriv (fun t ↦ σ t 1) x) / r x) x := fun x ↦ by
    refine ((((hσ0.differentiable (by simp) x).hasDerivAt.pow 2).fun_add
      ((hσ1.differentiable (by simp) x).hasDerivAt.pow 2)).sqrt (hσ_ne x)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    change (2 * σ x 0 * deriv (fun t ↦ σ t 0) x + 2 * σ x 1 * deriv (fun t ↦ σ t 1) x) /
      (2 * r x) = _; field_simp [(hr_pos x).ne']
  let u : ℝ → ℝ := fun x ↦ σ x 0 / r x; let v : ℝ → ℝ := fun x ↦ σ x 1 / r x
  have hu_d : ∀ x, HasDerivAt u (-dθ x * v x) x := fun x ↦
    ((hσ0.differentiable (by simp) x).hasDerivAt.fun_div (hr_deriv x) (hr_pos x).ne').congr_deriv
      (by dsimp [dθ, u, v]; rw [hdet_eq x]; field_simp [(hr_pos x).ne', hσ_ne x]
          rw [Real.sq_sqrt (hσ_sq_pos x).le]; ring)
  have hv_d : ∀ x, HasDerivAt v (dθ x * u x) x := fun x ↦
    ((hσ1.differentiable (by simp) x).hasDerivAt.fun_div (hr_deriv x) (hr_pos x).ne').congr_deriv
      (by dsimp [dθ, u, v]; rw [hdet_eq x]; field_simp [(hr_pos x).ne', hσ_ne x]
          rw [Real.sq_sqrt (hσ_sq_pos x).le]; ring)
  let E : ℝ → ℝ := fun x ↦ (u x - Real.cos (θ x)) ^ 2 + (v x - Real.sin (θ x)) ^ 2
  have hE_d : ∀ x, HasDerivAt E 0 x := fun x ↦ by
    refine ((((hu_d x).fun_sub ((Real.hasDerivAt_cos (θ x)).comp x (hθ_hd x))).pow 2).fun_add
      (((hv_d x).fun_sub ((Real.hasDerivAt_sin (θ x)).comp x (hθ_hd x))).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]; ring
  have hE0 : ∀ x, E x = 0 := fun x ↦ by
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hE_d t).differentiableAt)
      (fun t ↦ (hE_d t).deriv) x 0]
    have hzn : ‖z0‖ = r 0 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z0, r, sq]
    have hc0 : r 0 * Real.cos θ₀ = σ 0 0 := hzn ▸ (by simp [z0, θ₀])
    have hs0 : r 0 * Real.sin θ₀ = σ 0 1 := hzn ▸ (by simp [z0, θ₀])
    simp [E, θ, u, v, ← hc0, ← hs0, mul_div_cancel_left₀ _ (hr_pos 0).ne']
  have hcos : ∀ x, σ x 0 = r x * Real.cos (θ x) := fun x ↦
    ((div_eq_iff (hr_pos x).ne').mp (by
      have := hE0 x
      nlinarith [sq_nonneg (u x - Real.cos (θ x)), sq_nonneg (v x - Real.sin (θ x))])).trans
      (mul_comm _ _)
  have hsin : ∀ x, σ x 1 = r x * Real.sin (θ x) := fun x ↦
    ((div_eq_iff (hr_pos x).ne').mp (by
      have := hE0 x
      nlinarith [sq_nonneg (u x - Real.cos (θ x)), sq_nonneg (v x - Real.sin (θ x))])).trans
      (mul_comm _ _)
  refine ⟨θ, hθ_sm, hθ_deriv, hθ_pos, strictMono_of_deriv_pos hθ_pos, fun x ↦ ?_, hcos, hsin,
    fun x y ↦ ?_⟩
  · conv_lhs => rw [hcos x, hsin x]
    rw [Complex.exp_mul_I]; change _ = (r x : ℂ) * _; push_cast; ring
  · conv_lhs => rw [det2_apply, hcos x, hsin x, hcos y, hsin y]
    change _ = r x * r y * Real.sin (θ y - θ x); rw [Real.sin_sub]; ring

private lemma theta_period_eq_pi_of_inj {T : ℝ} (hT : 0 < T) {σ : ℝ → Fin 2 → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ x, 0 < det2 (σ x) (deriv σ x))
    (hper_det : ∀ x, det2 (σ x) (σ (x + T)) = 0)
    (hinj_det : ∀ y, 0 < y → y < T → det2 (σ 0) (σ y) ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ StrictMono θ ∧ (∀ x, θ (x + T) = θ x + Real.pi) ∧
      (∀ x, σ x 0 = Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.cos (θ x)) ∧
      (∀ x, σ x 1 = Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.sin (θ x)) ∧
      (∀ x y, det2 (σ x) (σ y) =
        Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) * Real.sqrt (σ y 0 ^ 2 + σ y 1 ^ 2) *
          Real.sin (θ y - θ x)) := by
  have hσ_ne : ∀ x, σ x ≠ 0 := fun x hx ↦ by
    have hp := hpos x; rw [hx, det2_apply] at hp; simp at hp
  obtain ⟨θ, hθ_sm, _, _, hθ_mono, _, hcos, hsin, hdet⟩ :=
    exists_polarAngle_of_det2_deriv_pos hσ hpos
  have hr_ne : ∀ x, Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2) ≠ 0 := fun x hz ↦ by
    have hc := hcos x; have hs := hsin x; rw [hz, zero_mul] at hc hs
    exact hσ_ne x (funext fun i ↦ by fin_cases i <;> assumption)
  have hk_all : ∀ x, ∃ k : ℤ, θ (x + T) - θ x = k * Real.pi := fun x ↦ by
    have hdet0 := hper_det x; rw [hdet x (x + T)] at hdet0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hdet0).resolve_left
      (mul_ne_zero (hr_ne x) (hr_ne (x + T))))
    exact ⟨k, hk.symm⟩
  have hdiff_c : Continuous (fun x ↦ θ (x + T) - θ x) :=
    (hθ_sm.continuous.comp (continuous_id.add continuous_const)).sub hθ_sm.continuous
  obtain ⟨k₀, hk₀⟩ := hk_all 0
  have hconst : ∀ x, θ (x + T) - θ x = k₀ * Real.pi := fun x ↦ by
    let S : Set ℝ := {y | θ (y + T) - θ y = k₀ * Real.pi}
    have hclopen : IsClopen S :=
      ⟨isClosed_eq hdiff_c continuous_const, isOpen_iff_mem_nhds.mpr fun y hy ↦
        Filter.mem_of_superset
          (IsOpen.mem_nhds
            ((isOpen_Ioo (a := k₀ * Real.pi - Real.pi / 2)
              (b := k₀ * Real.pi + Real.pi / 2)).preimage hdiff_c)
            (by
              dsimp [S] at hy; rw [mem_preimage, hy, mem_Ioo]
              constructor <;> linarith [Real.pi_pos]))
          fun z hz ↦ by
            obtain ⟨kz, hkz⟩ := hk_all z; rw [mem_preimage, hkz, mem_Ioo] at hz
            have h1 : k₀ - 1 < kz := by
              exact_mod_cast (by nlinarith [Real.pi_pos] : (k₀ : ℝ) - 1 < kz)
            have h2 : kz < k₀ + 1 := by
              exact_mod_cast (by nlinarith [Real.pi_pos] : (kz : ℝ) < k₀ + 1)
            dsimp [S]; rw [hkz, show kz = k₀ by omega]⟩
    exact (Set.ext_iff.mp (hclopen.eq_univ ⟨0, hk₀⟩) x).mpr (Set.mem_univ x)
  have hk_pos : 0 < k₀ := by
    have hlt := hθ_mono (by linarith : 0 < 0 + T)
    exact_mod_cast (by nlinarith [Real.pi_pos, hk₀] : (0 : ℝ) < k₀)
  have hk_le : k₀ ≤ 1 := by
    by_contra hgt
    have hk2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast (show (2 : ℤ) ≤ k₀ by omega)
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo (by linarith : 0 ≤ 0 + T)
      hθ_sm.continuous.continuousOn
      (show θ 0 + Real.pi ∈ Ioo (θ 0) (θ (0 + T)) from
        ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hk₀]⟩)
    have hdet_y := hdet 0 y; rw [hy_eq, add_sub_cancel_left, Real.sin_pi, mul_zero] at hdet_y
    exact hinj_det y hy_mem.1 (by linarith [hy_mem.2]) hdet_y
  refine ⟨θ, hθ_sm, hθ_mono, fun x ↦ ?_, hcos, hsin, hdet⟩
  have hx := hconst x; rw [show k₀ = 1 by omega, Int.cast_one, one_mul] at hx; linarith

/-- Descent of a normalized lift `Γ` to a map `AddCircle T → ℙ ℝ (Fin 2 → ℝ)`. -/
def projCurveOfLift (T : ℝ) (Γ : ℝ → Fin 2 → ℝ) (hΓ : IsFriezeCurveLift T Γ) :
    AddCircle T → ℙ ℝ (Fin 2 → ℝ) :=
  Quotient.lift (fun x ↦ Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x)) fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := (QuotientAddGroup.leftRel_apply (s := AddSubgroup.zmultiples T)).mp hxy
    have hyx : y = x + (k : ℝ) * T := by
      have h : -x + y = k • T := hk.symm; rw [zsmul_eq_mul] at h; linarith
    change Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x) = Projectivization.mk ℝ (Γ y) (hΓ.ne_zero y)
    rw [det2_eq_zero_iff_mk_eq, hyx, hΓ.add_int_mul x k, det2_smul_right, det2_self, mul_zero]

/-- Evaluation of `projCurveOfLift` on residue classes `(x : AddCircle T)`. -/
@[simp, grind =] theorem projCurveOfLift_coe {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (x : ℝ) :
    projCurveOfLift T Γ hΓ (x : AddCircle T) = Projectivization.mk ℝ (Γ x) (hΓ.ne_zero x) := by
  rfl

/-- Any `IsFriezeCurveLift T Γ` descends to a bijection `AddCircle T → ℙ ℝ (Fin 2 → ℝ)`. -/
theorem projCurveOfLift_bijective {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) :
    Function.Bijective (projCurveOfLift T Γ hΓ) := by
  have : Fact (0 < T) := ⟨hΓ.period_pos⟩
  obtain ⟨θ, hθ_sm, _, hperiod, hcos, hsin, _⟩ := theta_period_eq_pi_of_inj hΓ.period_pos
    hΓ.contDiff (fun x ↦ by rw [hΓ.det2_deriv x]; exact one_pos)
    (fun x ↦ by rw [hΓ.antiperiodic x, det2_neg_right, det2_self, neg_zero])
    (fun y hy hyT ↦ (hΓ.pos hy (by linarith)).ne')
  refine ⟨fun a b hab ↦ ?_, fun p ↦ Projectivization.ind (fun v hv ↦ ?_) p⟩
  · obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico a; obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico b
    rw [projCurveOfLift_coe, projCurveOfLift_coe,
      det2_eq_zero_iff_mk_eq (hΓ.ne_zero x) (hΓ.ne_zero y)] at hab
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · linarith [hΓ.pos hxy (by linarith [hx.1, hy.2])]
    · rfl
    · have h0 := hΓ.pos hyx (by linarith [hy.1, hx.2]); rw [det2_swap] at h0; linarith
  · let z : ℂ := (v 0 : ℂ) + Complex.I * v 1; let α : ℝ := Complex.arg z
    have hαc : ‖z‖ * Real.cos α = v 0 := by simp [z, α]
    have hαs : ‖z‖ * Real.sin α = v 1 := by simp [z, α]
    let m : ℤ := ⌈(θ 0 - α) / Real.pi⌉; let β : ℝ := α + (m : ℝ) * Real.pi
    have hβ_mem : β ∈ Icc (θ 0) (θ (0 + T)) :=
      ⟨by have := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil ((θ 0 - α) / Real.pi))
          dsimp [β]; linarith,
       by rw [hperiod 0]
          have := (lt_div_iff₀ Real.pi_pos).mp
            (by linarith [Int.ceil_lt_add_one ((θ 0 - α) / Real.pi)] :
              (m : ℝ) - 1 < (θ 0 - α) / Real.pi)
          dsimp [β]; linarith⟩
    obtain ⟨x, -, hx_eq⟩ := intermediate_value_Icc (by linarith [hΓ.period_pos] : 0 ≤ 0 + T)
      hθ_sm.continuous.continuousOn hβ_mem
    refine ⟨(x : AddCircle T), ?_⟩
    let r := Real.sqrt (Γ x 0 ^ 2 + Γ x 1 ^ 2)
    have hc : Γ x 0 = r * Real.cos (θ x) := hcos x
    have hs : Γ x 1 = r * Real.sin (θ x) := hsin x
    rw [projCurveOfLift_coe, det2_eq_zero_iff_mk_eq (hΓ.ne_zero x) hv, det2_apply, hc, hs,
      ← hαc, ← hαs]
    have hsin0 : Real.sin (α - θ x) = 0 := by
      rw [hx_eq]; dsimp [β]
      rw [show α - (α + (m : ℝ) * Real.pi) = -((m : ℝ) * Real.pi) by ring, Real.sin_neg,
        Real.sin_int_mul_pi, neg_zero]
    linear_combination r * ‖z‖ *
      ((by rw [Real.sin_sub]; ring :
        Real.cos (θ x) * Real.sin α - Real.sin (θ x) * Real.cos α = Real.sin (α - θ x)).trans hsin0)

/-- Normalization of a smooth positively oriented lift of an injective `T`-periodic curve
`γ : AddCircle T → ℝℙ¹` yields an `IsFriezeCurveLift T`. -/
theorem isFriezeCurveLift_normalizeCurveLift {T : ℝ} (hT : 0 < T)
    {γ : AddCircle T → ℙ ℝ (Fin 2 → ℝ)} (hγ : Function.Injective γ)
    {σ : ℝ → Fin 2 → ℝ} (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ x, 0 < det2 (σ x) (deriv σ x))
    (hlift : ∀ x (hx : σ x ≠ 0), Projectivization.mk ℝ (σ x) hx = γ (x : AddCircle T)) :
    IsFriezeCurveLift T (normalizeCurveLift σ) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hσ_ne : ∀ x, σ x ≠ 0 := fun x hx ↦ by
    have hp := hpos x; rw [hx, det2_apply] at hp; simp at hp
  let d : ℝ → ℝ := fun x ↦ det2 (σ x) (deriv σ x)
  let lam : ℝ → ℝ := fun x ↦ d x ^ (-(1 / 2 : ℝ))
  have hlam_sm : ContDiff ℝ ∞ lam :=
    contDiff_rpow_neg_half (contDiff_det2 hσ (hσ.iterate_deriv 1)) hpos
  have hlam_pos : ∀ x, 0 < lam x := fun x ↦ Real.rpow_pos_of_pos (hpos x) _
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (σ x 0 ^ 2 + σ x 1 ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun x ↦ Real.sqrt_pos.mpr
    (lt_of_le_of_ne (by positivity) fun h0 ↦ by
      have h1 : σ x 0 = 0 := by nlinarith [sq_nonneg (σ x 0), sq_nonneg (σ x 1)]
      have h2 : σ x 1 = 0 := by nlinarith [sq_nonneg (σ x 0), sq_nonneg (σ x 1)]
      exact hσ_ne x (funext fun i ↦ by fin_cases i <;> assumption))
  obtain ⟨θ, _, hθ_mono, hperiod, hcos, hsin, hdet⟩ := theta_period_eq_pi_of_inj hT hσ hpos
    (fun x ↦ (det2_eq_zero_iff_mk_eq (hσ_ne x) (hσ_ne (x + T))).mp
      (by rw [hlift x (hσ_ne x), hlift (x + T) (hσ_ne (x + T)), AddCircle.coe_add_period]))
    (fun y hy0 hyT hdet0 ↦ by
      have hmk := (det2_eq_zero_iff_mk_eq (hσ_ne 0) (hσ_ne y)).mpr hdet0
      rw [hlift 0 (hσ_ne 0), hlift y (hσ_ne y)] at hmk
      linarith [(AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hy0.le, hyT⟩).mp (hγ hmk).symm])
  refine ⟨hT, hlam_sm.smul hσ, fun x ↦ ?_, fun x ↦ ?_, fun x y hxy hyT ↦ ?_⟩
  · have hder : deriv (lam • σ) x = lam x • deriv σ x + deriv lam x • σ x :=
      ((hlam_sm.differentiable (by simp) x).hasDerivAt.smul
        (hσ.differentiable (by simp) x).hasDerivAt).deriv
    rw [normalizeCurveLift_apply, show normalizeCurveLift σ = lam • σ from rfl, hder]
    simp only [det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero, add_zero]
    rw [show lam x * (lam x * det2 (σ x) (deriv σ x)) = (lam x * lam x) * d x by ring,
      rpow_neg_half_mul_self (hpos x), inv_mul_cancel₀ (hpos x).ne']
  · have hratio : ∀ t, σ (t + T) = -(r (t + T) / r t) • σ t := fun t ↦ by
      ext i; fin_cases i <;> dsimp
      · rw [hcos (t + T), hcos t, hperiod t, Real.cos_add_pi]
        change r (t + T) * -Real.cos (θ t) = -(r (t + T) / r t) * (r t * Real.cos (θ t))
        field_simp [(hr_pos t).ne']
      · rw [hsin (t + T), hsin t, hperiod t, Real.sin_add_pi]
        change r (t + T) * -Real.sin (θ t) = -(r (t + T) / r t) * (r t * Real.sin (θ t))
        field_simp [(hr_pos t).ne']
    have hr_sm : ContDiff ℝ ∞ r := contDiff_iff_contDiffAt.mpr fun t ↦ by
      have hne : σ t 0 ^ 2 + σ t 1 ^ 2 ≠ 0 := fun h0 ↦ by have := hr_pos t; simp [r, h0] at this
      rw [show r = fun s ↦ (σ s 0 ^ 2 + σ s 1 ^ 2) ^ (1 / 2 : ℝ) from
        funext fun s ↦ Real.sqrt_eq_rpow _]
      exact (Real.contDiffAt_rpow_const_of_ne hne).comp t
        (((contDiff_pi.mp hσ 0).pow 2).add ((contDiff_pi.mp hσ 1).pow 2)).contDiffAt
    let ρ : ℝ → ℝ := fun t ↦ r (t + T) / r t
    have hρ_sm : ContDiff ℝ ∞ ρ :=
      (hr_sm.comp (contDiff_id.add contDiff_const)).div hr_sm (fun t ↦ (hr_pos t).ne')
    have hd_shift : d (x + T) = ρ x ^ 2 * d x := by
      have hd_eq : deriv σ (x + T) = (-ρ x) • deriv σ x + (-deriv ρ x) • σ x := by
        rw [← deriv_comp_add_const σ T x, show (fun t ↦ σ (t + T)) = (-ρ) • σ from funext hratio]
        exact ((hρ_sm.differentiable (by simp) x).hasDerivAt.neg.smul
          (hσ.differentiable (by simp) x).hasDerivAt).deriv
      change det2 (σ (x + T)) (deriv σ (x + T)) = _
      rw [hratio x, hd_eq]
      simp only [neg_smul, det2_neg_left, det2_add_right, det2_neg_right, det2_smul_left,
        det2_smul_right, det2_self, mul_zero]; dsimp [d]; ring
    have hlam_shift : lam (x + T) = (ρ x)⁻¹ * lam x := by
      change d (x + T) ^ (-(1 / 2 : ℝ)) = (ρ x)⁻¹ * d x ^ (-(1 / 2 : ℝ))
      rw [hd_shift, Real.mul_rpow (sq_nonneg (ρ x)) (hpos x).le, ← Real.rpow_natCast (ρ x) 2,
        ← Real.rpow_mul (div_pos (hr_pos (x + T)) (hr_pos x)).le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    change lam (x + T) • σ (x + T) = -(lam x • σ x)
    rw [hlam_shift, hratio x, smul_smul,
      show (ρ x)⁻¹ * lam x * -(r (x + T) / r x) = -lam x by
        dsimp [ρ]; field_simp [(hr_pos x).ne', (hr_pos (x + T)).ne'], neg_smul]
  · rw [normalizeCurveLift_apply, normalizeCurveLift_apply, det2_smul_left, det2_smul_right,
      hdet x y]
    have hsin_pos : 0 < Real.sin (θ y - θ x) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ_mono hxy))
        (by have := hθ_mono hyT; rw [hperiod x] at this; linarith)
    have := hlam_pos x; have := hlam_pos y; have := hr_pos x; have := hr_pos y; positivity

/-- Standard trigonometric lift of period `T`:
`Γ(x) = (T / π)^{1/2} (cos(π x / T), sin(π x / T))`. -/
def trigLift (T : ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (T / Real.pi) ^ (1 / 2 : ℝ) • ![Real.cos (Real.pi / T * x), Real.sin (Real.pi / T * x)]
/-- Definitional unfolding of `trigLift`. -/
theorem trigLift_def (T : ℝ) : trigLift T = fun x ↦
    (T / Real.pi) ^ (1 / 2 : ℝ) • ![Real.cos (Real.pi / T * x), Real.sin (Real.pi / T * x)] := by
  rfl
/-- Evaluation of `trigLift`. -/
@[simp, grind =] theorem trigLift_apply (T x : ℝ) : trigLift T x =
    (T / Real.pi) ^ (1 / 2 : ℝ) • ![Real.cos (Real.pi / T * x), Real.sin (Real.pi / T * x)] := by
  rfl

/-- `trigLift T` is an `IsFriezeCurveLift T` for any `0 < T`. -/
theorem isFriezeCurveLift_trigLift {T : ℝ} (hT : 0 < T) : IsFriezeCurveLift T (trigLift T) := by
  have hamp_pos : 0 < T / Real.pi := div_pos hT Real.pi_pos
  have htrig_sm : ContDiff ℝ ∞ (fun x ↦ ![Real.cos (Real.pi / T * x),
      Real.sin (Real.pi / T * x)]) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
      · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  refine ⟨hT, trigLift_def T ▸ (contDiff_const (c := (T / Real.pi) ^ (1 / 2 : ℝ))).smul htrig_sm,
    fun x ↦ ?_, fun x ↦ ?_, fun x y hxy hyT ↦ ?_⟩
  · have hlin : HasDerivAt (fun t ↦ Real.pi / T * t) (Real.pi / T) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi / T)
    have hd_vec : HasDerivAt (fun t ↦ ![Real.cos (Real.pi / T * t), Real.sin (Real.pi / T * t)])
        ![-Real.sin (Real.pi / T * x) * (Real.pi / T),
          Real.cos (Real.pi / T * x) * (Real.pi / T)] x :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact (Real.hasDerivAt_cos _).comp x hlin
        · exact (Real.hasDerivAt_sin _).comp x hlin
    change det2 (trigLift T x)
      (deriv ((T / Real.pi) ^ (1 / 2 : ℝ) •
        fun t ↦ ![Real.cos (Real.pi / T * t), Real.sin (Real.pi / T * t)]) x) = 1
    rw [trigLift_apply, (hd_vec.const_smul ((T / Real.pi) ^ (1 / 2 : ℝ))).deriv,
      det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (T / Real.pi) ^ (1 / 2 : ℝ) * (T / Real.pi) ^ (1 / 2 : ℝ) = T / Real.pi := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hamp_pos.le]
    have hcs := Real.cos_sq_add_sin_sq (Real.pi / T * x)
    calc (T / Real.pi) ^ (1 / 2 : ℝ) * ((T / Real.pi) ^ (1 / 2 : ℝ) *
          (Real.cos (Real.pi / T * x) * (Real.cos (Real.pi / T * x) * (Real.pi / T)) -
            Real.sin (Real.pi / T * x) * (-Real.sin (Real.pi / T * x) * (Real.pi / T))))
        = ((T / Real.pi) ^ (1 / 2 : ℝ) * (T / Real.pi) ^ (1 / 2 : ℝ)) * (Real.pi / T) *
            (Real.cos (Real.pi / T * x) ^ 2 + Real.sin (Real.pi / T * x) ^ 2) := by ring
      _ = 1 := by rw [hsq, hcs, mul_one, div_mul_div_cancel₀ Real.pi_ne_zero, div_self hT.ne']
  · ext i; fin_cases i <;>
      simp [trigLift_apply, mul_add, div_mul_cancel₀ _ hT.ne', Real.cos_add_pi, Real.sin_add_pi]
  · rw [trigLift_apply, trigLift_apply, det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.cos (Real.pi / T * x) * Real.sin (Real.pi / T * y) -
        Real.sin (Real.pi / T * x) * Real.cos (Real.pi / T * y) =
        Real.sin (Real.pi / T * y - Real.pi / T * x) by rw [Real.sin_sub]; ring]
    have hsin : 0 < Real.sin (Real.pi / T * y - Real.pi / T * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [div_pos Real.pi_pos hT])
        (by rw [show Real.pi / T * y - Real.pi / T * x = Real.pi / T * (y - x) by ring,
          div_mul_eq_mul_div, div_lt_iff₀ hT]; nlinarith [Real.pi_pos])
    have := Real.rpow_pos_of_pos hamp_pos (1 / 2 : ℝ); positivity

/-- Pullback of a normalized curve lift `Γ` by an orientation-preserving circle diffeomorphism
lift `Φ : ℝ → ℝ` (`Φ(x + T) = Φ x + T`, `0 < deriv Φ x`). -/
def reparamFriezeLift (Γ : ℝ → Fin 2 → ℝ) (Φ : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (deriv Φ x) ^ (-(1 / 2 : ℝ)) • Γ (Φ x)
/-- Definitional unfolding of `reparamFriezeLift`. -/
theorem reparamFriezeLift_def (Γ : ℝ → Fin 2 → ℝ) (Φ : ℝ → ℝ) :
    reparamFriezeLift Γ Φ = fun x ↦ (deriv Φ x) ^ (-(1 / 2 : ℝ)) • Γ (Φ x) := by rfl
/-- Evaluation of `reparamFriezeLift`. -/
@[simp, grind =] theorem reparamFriezeLift_apply (Γ : ℝ → Fin 2 → ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    reparamFriezeLift Γ Φ x = (deriv Φ x) ^ (-(1 / 2 : ℝ)) • Γ (Φ x) := by rfl

/-- Orientation-preserving circle diffeomorphism lifts preserve `IsFriezeCurveLift T`. -/
theorem IsFriezeCurveLift.reparam {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_per : ∀ x, Φ (x + T) = Φ x + T)
    (hΦ_pos : ∀ x, 0 < deriv Φ x) : IsFriezeCurveLift T (reparamFriezeLift Γ Φ) := by
  let w : ℝ → ℝ := fun x ↦ (deriv Φ x) ^ (-(1 / 2 : ℝ))
  have hw_sm : ContDiff ℝ ∞ w := contDiff_rpow_neg_half (hΦ.iterate_deriv 1) hΦ_pos
  have hd_per : ∀ x, deriv Φ (x + T) = deriv Φ x := fun x ↦ by
    rw [← deriv_comp_add_const Φ T, show (fun t ↦ Φ (t + T)) = fun t ↦ Φ t + T from
      funext hΦ_per, deriv_add_const]
  refine ⟨hΓ.period_pos, hw_sm.smul (hΓ.contDiff.comp hΦ), fun x ↦ ?_, fun x ↦ ?_,
    fun x y hxy hyT ↦ ?_⟩
  · have hd_prod : deriv (w • (Γ ∘ Φ)) x =
        w x • (deriv Φ x • deriv Γ (Φ x)) + deriv w x • Γ (Φ x) :=
      ((hw_sm.differentiable (by simp) x).hasDerivAt.smul
        ((hΓ.contDiff.differentiable (by simp) (Φ x)).hasDerivAt.scomp x
          (hΦ.differentiable (by simp) x).hasDerivAt)).deriv
    rw [show reparamFriezeLift Γ Φ x = w x • Γ (Φ x) from rfl,
      show deriv (reparamFriezeLift Γ Φ) x = deriv (w • (Γ ∘ Φ)) x from rfl, hd_prod]
    simp only [det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero, add_zero,
      hΓ.det2_deriv (Φ x), mul_one]
    rw [show w x * (deriv Φ x * w x) = (w x * w x) * deriv Φ x by ring,
      rpow_neg_half_mul_self (hΦ_pos x), inv_mul_cancel₀ (hΦ_pos x).ne']
  · simp only [reparamFriezeLift_apply, hΦ_per x, hd_per x, hΓ.antiperiodic, smul_neg]
  · rw [reparamFriezeLift_apply, reparamFriezeLift_apply, det2_smul_left, det2_smul_right]
    have hΦ_mono := strictMono_of_deriv_pos hΦ_pos
    have := hΓ.pos (hΦ_mono hxy) (by rw [← hΦ_per x]; exact hΦ_mono hyT)
    have := Real.rpow_pos_of_pos (hΦ_pos x) (-(1 / 2 : ℝ))
    have := Real.rpow_pos_of_pos (hΦ_pos y) (-(1 / 2 : ℝ)); positivity

/-! ### 3. Hill Equations, `SL(2, ℝ)` Equivalence, and Classification of Closed Friezes -/

/-- `SL(2, ℝ)`-equivalence relation on normalized unimodular curve lifts of period `T`. -/
def SL2LiftEquiv (T : ℝ) (Γ₁ Γ₂ : {Γ : ℝ → Fin 2 → ℝ // IsFriezeCurveLift T Γ}) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ x, Γ₂.1 x = g • Γ₁.1 x
/-- Unfolding equivalence for `SL2LiftEquiv`. -/
theorem sl2LiftEquiv_iff (T : ℝ) (Γ₁ Γ₂ : {Γ : ℝ → Fin 2 → ℝ // IsFriezeCurveLift T Γ}) :
    SL2LiftEquiv T Γ₁ Γ₂ ↔
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ x, Γ₂.1 x = g • Γ₁.1 x := Iff.rfl

/-- Setoid of `SL(2, ℝ)`-equivalence on normalized unimodular lifts of period `T`. -/
def sl2LiftSetoid (T : ℝ) : Setoid {Γ : ℝ → Fin 2 → ℝ // IsFriezeCurveLift T Γ} where
  r := SL2LiftEquiv T
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun x ↦ by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun x ↦ by rw [hg x, inv_smul_smul]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, fun x ↦ by rw [hg₂ x, hg₁ x, mul_smul]⟩ }

/-- Hill potential `k(x) = det(Γ'(x), Γ''(x))` associated to a unimodular curve lift `Γ`. -/
def hillPotential (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ := det2 (deriv Γ x) (deriv (deriv Γ) x)
/-- Definitional unfolding of `hillPotential`. -/
theorem hillPotential_def (Γ : ℝ → Fin 2 → ℝ) :
    hillPotential Γ = fun x ↦ det2 (deriv Γ x) (deriv (deriv Γ) x) := by rfl
/-- Evaluation of `hillPotential`. -/
@[simp, grind =] theorem hillPotential_apply (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    hillPotential Γ x = det2 (deriv Γ x) (deriv (deriv Γ) x) := by rfl

/-- Any `IsFriezeCurveLift T Γ` satisfies the Hill differential equation
`Γ''(x) = -k(x) Γ(x)` with `k = hillPotential Γ`. -/
theorem IsFriezeCurveLift.hillEquation {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (x : ℝ) : deriv (deriv Γ) x = -(hillPotential Γ x) • Γ x := by
  have h1 := (hΓ.contDiff.differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (deriv Γ) (deriv (deriv Γ) x) x :=
    ((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have hc : HasDerivAt (fun t ↦ det2 (Γ t) (deriv Γ t)) 0 x := by
    rw [show (fun t ↦ det2 (Γ t) (deriv Γ t)) = fun _ ↦ (1 : ℝ) from funext hΓ.det2_deriv]
    exact hasDerivAt_const x 1
  have hdet0 : det2 (Γ x) (deriv (deriv Γ) x) = 0 := by
    have hu := (hasDerivAt_det2 h1 h2).unique hc; rwa [det2_self, zero_add] at hu
  rw [eq_smul_add_smul_of_det2_eq_one (hΓ.det2_deriv x) (w := deriv (deriv Γ) x),
    hdet0, zero_smul, add_zero, det2_swap, hillPotential_apply, neg_smul]

/-- Smoothness of `hillPotential Γ` for smooth `Γ`. -/
theorem contDiff_hillPotential {Γ : ℝ → Fin 2 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (hillPotential Γ) :=
  hillPotential_def Γ ▸ contDiff_det2 (hΓ.iterate_deriv 1) (hΓ.iterate_deriv 2)

/-- `T`-periodicity of `hillPotential Γ` for an `IsFriezeCurveLift T Γ`. -/
theorem periodic_hillPotential {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) :
    Function.Periodic (hillPotential Γ) T := fun x ↦ by
  have h1 : ∀ t, deriv Γ (t + T) = -deriv Γ t := fun t ↦ by
    rw [← deriv_comp_add_const Γ T t, show (fun s ↦ Γ (s + T)) = fun s ↦ -Γ s from
      funext hΓ.antiperiodic, deriv.fun_neg]
  have h2 : deriv (deriv Γ) (x + T) = -deriv (deriv Γ) x := by
    rw [← deriv_comp_add_const (deriv Γ) T x, show (fun s ↦ deriv Γ (s + T)) = fun s ↦ -deriv Γ s
      from funext h1, deriv.fun_neg]
  rw [hillPotential_apply, hillPotential_apply, h1 x, h2, det2_neg_left, det2_neg_right, neg_neg]

/-- `SL(2, ℝ)` invariance of `hillPotential`. -/
theorem hillPotential_sl2_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {Γ : ℝ → Fin 2 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    hillPotential (fun t ↦ g • Γ t) x = hillPotential Γ x := by
  have hd1 : deriv (fun t ↦ g • Γ t) = fun t ↦ g • deriv Γ t :=
    funext (deriv_sl2_smul g (hΓ.differentiable (by simp)))
  have hd2 : deriv (fun t ↦ g • deriv Γ t) x = g • deriv (deriv Γ) x :=
    deriv_sl2_smul g ((hΓ.iterate_deriv 1).differentiable (by simp)) x
  rw [hillPotential_apply, hd1, hd2, det2_sl2_smul, hillPotential_apply]

/-- A closed convex antiperiodic Hill potential of period `T > 0`. -/
def IsClosedAntiPeriodicHillPotential (T : ℝ) (k : ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ k ∧ Function.Periodic k T ∧
    (∀ y : ℝ → ℝ, ContDiff ℝ ∞ y → (∀ x, deriv (deriv y) x = -k x * y x) →
      ∀ x, y (x + T) = -y x) ∧
    (∃ Γ₁ Γ₂ : ℝ → ℝ, ContDiff ℝ ∞ Γ₁ ∧ ContDiff ℝ ∞ Γ₂ ∧
      (∀ x, deriv (deriv Γ₁) x = -k x * Γ₁ x) ∧ (∀ x, deriv (deriv Γ₂) x = -k x * Γ₂ x) ∧
      (∀ x, planarWronskian Γ₁ Γ₂ x = 1) ∧
      (∀ x y, x < y → y < x + T → 0 < Γ₁ x * Γ₂ y - Γ₂ x * Γ₁ y))

/-- Unfolding equivalence for `IsClosedAntiPeriodicHillPotential`. -/
theorem isClosedAntiPeriodicHillPotential_iff (T : ℝ) (k : ℝ → ℝ) :
    IsClosedAntiPeriodicHillPotential T k ↔
      0 < T ∧ ContDiff ℝ ∞ k ∧ Function.Periodic k T ∧
        (∀ y : ℝ → ℝ, ContDiff ℝ ∞ y → (∀ x, deriv (deriv y) x = -k x * y x) →
          ∀ x, y (x + T) = -y x) ∧
        (∃ Γ₁ Γ₂ : ℝ → ℝ, ContDiff ℝ ∞ Γ₁ ∧ ContDiff ℝ ∞ Γ₂ ∧
          (∀ x, deriv (deriv Γ₁) x = -k x * Γ₁ x) ∧ (∀ x, deriv (deriv Γ₂) x = -k x * Γ₂ x) ∧
          (∀ x, planarWronskian Γ₁ Γ₂ x = 1) ∧
          (∀ x y, x < y → y < x + T → 0 < Γ₁ x * Γ₂ y - Γ₂ x * Γ₁ y)) := Iff.rfl

private lemma wronskian_const_of_hill_eq {k y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (h1 : ∀ x, deriv (deriv y₁) x = -k x * y₁ x)
    (h2 : ∀ x, deriv (deriv y₂) x = -k x * y₂ x) (x z : ℝ) :
    planarWronskian y₁ y₂ x = planarWronskian y₁ y₂ z :=
  is_const_of_deriv_eq_zero ((contDiff_planarWronskian hy₁ hy₂).differentiable (by simp))
    (fun t ↦ by
      rw [deriv_planarWronskian (hy₁.contDiffAt.of_le (by simp)) (hy₂.contDiffAt.of_le (by simp)),
        h1 t, h2 t]; ring) x z

/-- The Hill potential of any `IsFriezeCurveLift T Γ` belongs to
`IsClosedAntiPeriodicHillPotential T`. -/
theorem IsFriezeCurveLift.isClosedAntiPeriodicHillPotential {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) : IsClosedAntiPeriodicHillPotential T (hillPotential Γ) := by
  let Γ₀ : ℝ → ℝ := fun x ↦ Γ x 0; let Γ₁ : ℝ → ℝ := fun x ↦ Γ x 1
  have hΓ₀ := contDiff_pi.mp hΓ.contDiff 0; have hΓ₁ := contDiff_pi.mp hΓ.contDiff 1
  have hode0 : ∀ x, deriv (deriv Γ₀) x = -hillPotential Γ x * Γ₀ x := fun x ↦ by
    rw [deriv_deriv_coord_eq hΓ.contDiff 0 x, hΓ.hillEquation x]; rfl
  have hode1 : ∀ x, deriv (deriv Γ₁) x = -hillPotential Γ x * Γ₁ x := fun x ↦ by
    rw [deriv_deriv_coord_eq hΓ.contDiff 1 x, hΓ.hillEquation x]; rfl
  have hW : ∀ x, planarWronskian Γ₀ Γ₁ x = 1 := fun x ↦ by
    rw [planarWronskian_apply, deriv_coord_eq (hΓ.contDiff.differentiable (by simp)) 0 x,
      deriv_coord_eq (hΓ.contDiff.differentiable (by simp)) 1 x]
    have hd := hΓ.det2_deriv x; rw [det2_apply] at hd; dsimp [Γ₀, Γ₁]; linarith
  refine ⟨hΓ.period_pos, contDiff_hillPotential hΓ.contDiff, periodic_hillPotential hΓ, ?_,
    Γ₀, Γ₁, hΓ₀, hΓ₁, hode0, hode1, hW,
    fun x y hxy hyT ↦ by simpa [Γ₀, Γ₁, det2_apply] using hΓ.pos hxy hyT⟩
  intro y hy hy_ode x
  have hexp : ∀ z, y z = planarWronskian Γ₀ y 0 * Γ₁ z - planarWronskian Γ₁ y 0 * Γ₀ z := fun z ↦ by
    have hW0 := wronskian_const_of_hill_eq hΓ₀ hy hode0 hy_ode z 0
    have hW1 := wronskian_const_of_hill_eq hΓ₁ hy hode1 hy_ode z 0
    have hWz := hW z; rw [planarWronskian_apply] at hW0 hW1 hWz
    linear_combination Γ₁ z * hW0 - Γ₀ z * hW1 - y z * hWz
  rw [hexp (x + T), hexp x, show Γ₀ (x + T) = -Γ₀ x from congrFun (hΓ.antiperiodic x) 0,
    show Γ₁ (x + T) = -Γ₁ x from congrFun (hΓ.antiperiodic x) 1]; ring

/-- Converse correspondence: every `IsClosedAntiPeriodicHillPotential T k` arises from an
`IsFriezeCurveLift T Γ` with `hillPotential Γ = k`. -/
theorem exists_friezeCurveLift_of_isClosedAntiPeriodicHillPotential {T : ℝ} {k : ℝ → ℝ}
    (hk : IsClosedAntiPeriodicHillPotential T k) :
    ∃ Γ : ℝ → Fin 2 → ℝ, IsFriezeCurveLift T Γ ∧ ∀ x, hillPotential Γ x = k x := by
  rcases hk with ⟨hT, _, _, hanti, Γ₀, Γ₁, hΓ₀, hΓ₁, hode0, hode1, hW, hpos⟩
  let Γ : ℝ → Fin 2 → ℝ := fun x ↦ ![Γ₀ x, Γ₁ x]
  have hΓ_sm : ContDiff ℝ ∞ Γ := contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hd1 : ∀ x, deriv Γ x = ![deriv Γ₀ x, deriv Γ₁ x] := fun x ↦ by
    ext i; fin_cases i <;> rw [← deriv_coord_eq (hΓ_sm.differentiable (by simp)) _ x] <;> rfl
  have hd2 : ∀ x, deriv (deriv Γ) x = ![deriv (deriv Γ₀) x, deriv (deriv Γ₁) x] := fun x ↦ by
    ext i; fin_cases i <;> rw [← deriv_deriv_coord_eq hΓ_sm _ x] <;> rfl
  refine ⟨Γ, ⟨hT, hΓ_sm, fun x ↦ by rw [hd1 x]; dsimp [Γ]; rw [det2_eq_planarWronskian]; exact hW x,
    fun x ↦ by
      ext i; fin_cases i
      · exact hanti Γ₀ hΓ₀ hode0 x
      · exact hanti Γ₁ hΓ₁ hode1 x,
    fun x y hxy hyT ↦ by simpa [Γ, det2_apply] using hpos x y hxy hyT⟩, fun x ↦ ?_⟩
  rw [hillPotential_apply, hd1 x, hd2 x, det2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hode0 x, hode1 x]
  have hWx := hW x; rw [planarWronskian_apply] at hWx; linear_combination k x * hWx

private def sl2MatrixOfPair (u v : Fin 2 → ℝ) (h : det2 u v = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![u 0, v 0], ![u 1, v 1]], by
    rw [Matrix.det_fin_two]; have h' := h; rw [det2_apply] at h'; dsimp; linarith⟩

private lemma sl2MatrixOfPair_smul_basis {u v : Fin 2 → ℝ} (h : det2 u v = 1) :
    sl2MatrixOfPair u v h • ![1, 0] = u ∧ sl2MatrixOfPair u v h • ![0, 1] = v := by
  have hs : ∀ w : Fin 2 → ℝ,
      (sl2MatrixOfPair u v h • w) 0 = u 0 * w 0 + v 0 * w 1 ∧
      (sl2MatrixOfPair u v h • w) 1 = u 1 * w 0 + v 1 * w 1 := fun w ↦ by
    let g := sl2MatrixOfPair u v h
    have hg : (g • w) 0 = g 0 0 * w 0 + g 0 1 * w 1 ∧ (g • w) 1 = g 1 0 * w 0 + g 1 1 * w 1 := by
      simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, and_self]
    exact hg
  refine ⟨by ext i; fin_cases i
             · simpa using (hs ![1, 0]).1
             · simpa using (hs ![1, 0]).2,
          by ext i; fin_cases i
             · simpa using (hs ![0, 1]).1
             · simpa using (hs ![0, 1]).2⟩

private lemma exists_sl2_pair_eq {u₁ v₁ u₂ v₂ : Fin 2 → ℝ}
    (h₁ : det2 u₁ v₁ = 1) (h₂ : det2 u₂ v₂ = 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, g • u₁ = u₂ ∧ g • v₁ = v₂ := by
  let M₁ := sl2MatrixOfPair u₁ v₁ h₁; let M₂ := sl2MatrixOfPair u₂ v₂ h₂
  have hb₁ := sl2MatrixOfPair_smul_basis h₁; have hb₂ := sl2MatrixOfPair_smul_basis h₂
  exact ⟨M₂ * M₁⁻¹,
    by calc (M₂ * M₁⁻¹) • u₁ = (M₂ * M₁⁻¹) • (M₁ • ![1, 0]) := congrArg _ hb₁.1.symm
         _ = u₂ := by rw [mul_smul, inv_smul_smul, hb₂.1],
    by calc (M₂ * M₁⁻¹) • v₁ = (M₂ * M₁⁻¹) • (M₁ • ![0, 1]) := congrArg _ hb₁.2.symm
         _ = v₂ := by rw [mul_smul, inv_smul_smul, hb₂.2]⟩

/-- Two normalized lifts with equal Hill potentials are `SL(2, ℝ)`-equivalent. -/
theorem IsFriezeCurveLift.sl2LiftEquiv_of_hillPotential_eq {T : ℝ}
    {Γ₁ Γ₂ : ℝ → Fin 2 → ℝ} (hΓ₁ : IsFriezeCurveLift T Γ₁) (hΓ₂ : IsFriezeCurveLift T Γ₂)
    (hk : ∀ x, hillPotential Γ₁ x = hillPotential Γ₂ x) :
    SL2LiftEquiv T ⟨Γ₁, hΓ₁⟩ ⟨Γ₂, hΓ₂⟩ := by
  obtain ⟨g, hg0, hgd0⟩ := exists_sl2_pair_eq (hΓ₁.det2_deriv 0) (hΓ₂.det2_deriv 0)
  refine ⟨g, fun x ↦ ?_⟩
  let Λ : ℝ → Fin 2 → ℝ := fun t ↦ g • Γ₁ t
  have hΛ : IsFriezeCurveLift T Λ := hΓ₁.sl2_smul g
  have hdΛ0 : deriv Λ 0 = deriv Γ₂ 0 := by
    rw [deriv_sl2_smul g (hΓ₁.contDiff.differentiable (by simp)) 0, hgd0]
  change Γ₂ x = Λ x; ext i
  let y₀ : ℝ → ℝ := fun t ↦ Γ₂ t 0; let y₁ : ℝ → ℝ := fun t ↦ Γ₂ t 1
  let d : ℝ → ℝ := fun t ↦ Λ t i - Γ₂ t i
  have hΛi := contDiff_pi.mp hΛ.contDiff i; have hΓ₂i := contDiff_pi.mp hΓ₂.contDiff i
  have hd_sm : ContDiff ℝ ∞ d := hΛi.sub hΓ₂i
  have hode_y : ∀ j : Fin 2, ∀ t, deriv (deriv (fun s ↦ Γ₂ s j)) t = -hillPotential Γ₂ t * Γ₂ t j :=
    fun j t ↦ by rw [deriv_deriv_coord_eq hΓ₂.contDiff j t, hΓ₂.hillEquation t]; rfl
  have hode_d : ∀ t, deriv (deriv d) t = -hillPotential Γ₂ t * d t := fun t ↦ by
    have hd1 : deriv d = fun s ↦ deriv (fun u ↦ Λ u i) s - deriv (fun u ↦ Γ₂ u i) s :=
      funext fun s ↦ ((hΛi.differentiable (by simp) s).hasDerivAt.fun_sub
        (hΓ₂i.differentiable (by simp) s).hasDerivAt).deriv
    rw [show deriv (deriv d) t =
        deriv (deriv (fun u ↦ Λ u i)) t - deriv (deriv (fun u ↦ Γ₂ u i)) t from by
      rw [hd1]; exact (((hΛi.iterate_deriv 1).differentiable (by simp) t).hasDerivAt.fun_sub
        ((hΓ₂i.iterate_deriv 1).differentiable (by simp) t).hasDerivAt).deriv,
      deriv_deriv_coord_eq hΛ.contDiff i t, deriv_deriv_coord_eq hΓ₂.contDiff i t,
      hΛ.hillEquation t, hΓ₂.hillEquation t,
      (hillPotential_sl2_smul g hΓ₁.contDiff t).trans (hk t)]
    simp [d]; ring
  have hc0 := wronskian_const_of_hill_eq (contDiff_pi.mp hΓ₂.contDiff 0) hd_sm (hode_y 0) hode_d x 0
  have hc1 := wronskian_const_of_hill_eq (contDiff_pi.mp hΓ₂.contDiff 1) hd_sm (hode_y 1) hode_d x 0
  have hd0 : d 0 = 0 := by simp [d, Λ, hg0]
  have hdd0 : deriv d 0 = 0 := by
    rw [((hΛi.differentiable (by simp) 0).hasDerivAt.fun_sub
      (hΓ₂i.differentiable (by simp) 0).hasDerivAt).deriv,
      deriv_coord_eq (hΛ.contDiff.differentiable (by simp)) i 0,
      deriv_coord_eq (hΓ₂.contDiff.differentiable (by simp)) i 0, hdΛ0, sub_self]
  rw [planarWronskian_apply, planarWronskian_apply, hd0, hdd0, mul_zero, mul_zero,
    sub_zero] at hc0 hc1
  have hdet2 : y₀ x * deriv y₁ x - deriv y₀ x * y₁ x = 1 := by
    rw [deriv_coord_eq (hΓ₂.contDiff.differentiable (by simp)) 0 x,
      deriv_coord_eq (hΓ₂.contDiff.differentiable (by simp)) 1 x]
    have hd := hΓ₂.det2_deriv x; rw [det2_apply] at hd; dsimp [y₀, y₁]; linarith
  exact (eq_of_sub_eq_zero (by linear_combination y₁ x * hc0 - y₀ x * hc1 - d x * hdet2 :
    d x = 0)).symm

/-- Continuous frieze pattern `H(x, y) = det(Γ(x), Γ(y))` induced by a curve lift `Γ`. -/
def friezeOfLift (Γ : ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) : ℝ := det2 (Γ p.1) (Γ p.2)
/-- Definitional unfolding of `friezeOfLift`. -/
theorem friezeOfLift_def (Γ : ℝ → Fin 2 → ℝ) :
    friezeOfLift Γ = fun p ↦ det2 (Γ p.1) (Γ p.2) := by rfl
/-- Evaluation of `friezeOfLift`. -/
@[simp, grind =] theorem friezeOfLift_apply (Γ : ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    friezeOfLift Γ p = det2 (Γ p.1) (Γ p.2) := by rfl
/-- `SL(2, ℝ)`-invariance of `friezeOfLift`. -/
@[simp] theorem friezeOfLift_sl2_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Γ : ℝ → Fin 2 → ℝ) : friezeOfLift (fun x ↦ g • Γ x) = friezeOfLift Γ := by
  funext p; rw [friezeOfLift_apply, friezeOfLift_apply, det2_sl2_smul]

private lemma partialX_friezeOfLift {Γ : ℝ → Fin 2 → ℝ} (hΓ : Differentiable ℝ Γ) (p : ℝ × ℝ) :
    partialX (friezeOfLift Γ) p = det2 (deriv Γ p.1) (Γ p.2) := by
  rw [partialX_def]
  simpa [friezeOfLift_def] using (hasDerivAt_det2 (hΓ p.1).hasDerivAt
    (hasDerivAt_const p.1 (Γ p.2))).deriv

private lemma partialY_friezeOfLift {Γ : ℝ → Fin 2 → ℝ} (hΓ : Differentiable ℝ Γ) (p : ℝ × ℝ) :
    partialY (friezeOfLift Γ) p = det2 (Γ p.1) (deriv Γ p.2) := by
  rw [partialY_def]
  simpa [friezeOfLift_def] using (hasDerivAt_det2 (hasDerivAt_const p.2 (Γ p.1))
    (hΓ p.2).hasDerivAt).deriv

/-- Any smooth curve `Γ : ℝ → ℝ²` with unit Wronskian `det2 (Γ x) (deriv Γ x) = 1` produces a
local continuous frieze pattern `det2 (Γ x) (Γ y)`. -/
theorem isContinuousFrieze_friezeOfLift {Γ : ℝ → Fin 2 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (hdet : ∀ x, det2 (Γ x) (deriv Γ x) = 1) : IsContinuousFrieze (friezeOfLift Γ) := by
  have hd := hΓ.differentiable (by simp)
  have hsm : ContDiff ℝ ∞ (friezeOfLift Γ) := by
    rw [friezeOfLift_def, show (fun p : ℝ × ℝ ↦ det2 (Γ p.1) (Γ p.2)) =
      fun p : ℝ × ℝ ↦ (Γ ∘ Prod.fst) p 0 * (Γ ∘ Prod.snd) p 1 -
        (Γ ∘ Prod.fst) p 1 * (Γ ∘ Prod.snd) p 0 from funext fun p ↦ det2_apply (Γ p.1) (Γ p.2)]
    have h1 := hΓ.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := hΓ.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    exact ((contDiff_pi.mp h1 0).mul (contDiff_pi.mp h2 1)).sub
      ((contDiff_pi.mp h1 1).mul (contDiff_pi.mp h2 0))
  rw [isContinuousFrieze_iff]
  refine ⟨hsm, fun x y ↦ ?_, fun x ↦ ⟨by rw [friezeOfLift_apply, det2_self],
    by rw [partialY_friezeOfLift hd]; exact hdet x,
    by rw [partialX_friezeOfLift hd, det2_swap, hdet x]⟩⟩
  have hxy : partialX (partialY (friezeOfLift Γ)) (x, y) = det2 (deriv Γ x) (deriv Γ y) := by
    rw [partialX_def, show partialY (friezeOfLift Γ) = fun q ↦ det2 (Γ q.1) (deriv Γ q.2) from
      funext (partialY_friezeOfLift hd)]
    simpa using (hasDerivAt_det2 (hd x).hasDerivAt (hasDerivAt_const x (deriv Γ y))).deriv
  rw [friezeOfLift_apply, hxy, partialX_friezeOfLift hd, partialY_friezeOfLift hd, det2_plucker,
    hdet x, hdet y, mul_one]

/-- Forward direction of the curve-frieze correspondence: every `IsFriezeCurveLift T Γ` induces
a closed continuous frieze pattern `friezeOfLift Γ` of period `T`. -/
theorem IsFriezeCurveLift.isClosedContinuousFrieze {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) : IsClosedContinuousFrieze T (friezeOfLift Γ) := by
  obtain ⟨hsm, hode, hdiag⟩ :=
    (isContinuousFrieze_iff _).mp (isContinuousFrieze_friezeOfLift hΓ.contDiff hΓ.det2_deriv)
  exact (isClosedContinuousFrieze_iff T _).mpr ⟨hΓ.period_pos, hsm, hode, hdiag,
    fun x y hxy hyT ↦ hΓ.pos hxy hyT, fun x y ↦
      ⟨by rw [friezeOfLift_apply, friezeOfLift_apply, hΓ.antiperiodic x, det2_neg_left],
       by rw [friezeOfLift_apply, friezeOfLift_apply, hΓ.antiperiodic y, det2_neg_right]⟩⟩

/-- Canonical lift `Γ(x) = (H(x, 0), H_y(x, 0))` reconstructed from a continuous frieze `H`. -/
def liftOfFrieze (H : ℝ × ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ := ![H (x, 0), partialY H (x, 0)]
/-- Definitional unfolding of `liftOfFrieze`. -/
theorem liftOfFrieze_def (H : ℝ × ℝ → ℝ) :
    liftOfFrieze H = fun x ↦ ![H (x, 0), partialY H (x, 0)] := by rfl
/-- Evaluation of `liftOfFrieze`. -/
@[simp, grind =] theorem liftOfFrieze_apply (H : ℝ × ℝ → ℝ) (x : ℝ) :
    liftOfFrieze H x = ![H (x, 0), partialY H (x, 0)] := by rfl

private def friezeHillPotential2D (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iterPartial 2 1 H p * partialX H p - iterPartial 2 0 H p * iterPartial 1 1 H p

private lemma frieze_hill2D_eqs {H : ℝ × ℝ → ℝ} (hH : IsContinuousFrieze H) (p : ℝ × ℝ) :
    iterPartial 2 0 H p + friezeHillPotential2D H p * H p = 0 ∧
      iterPartial 2 1 H p + friezeHillPotential2D H p * partialY H p = 0 := by
  rcases p with ⟨x, y⟩; obtain ⟨hsm, hode, _⟩ := (isContinuousFrieze_iff H).mp hH
  have d00 := differentiable_iterPartial hsm 0 0 (x, y)
  have d11 := differentiable_iterPartial hsm 1 1 (x, y)
  have d10 := differentiable_iterPartial hsm 1 0 (x, y)
  have d01 := differentiable_iterPartial hsm 0 1 (x, y)
  have hdx := congrArg (fun f ↦ partialX f (x, y))
    (show (fun q ↦ iterPartial 0 0 H q * iterPartial 1 1 H q -
        iterPartial 1 0 H q * iterPartial 0 1 H q) = fun _ ↦ (1 : ℝ) from funext fun q ↦ by
      simpa [iterPartial_zero_zero, iterPartial_one_zero, iterPartial_zero_one,
        iterPartial_succ_left] using hode q.1 q.2)
  rw [partialX_sub (d00.fun_mul d11) (d10.fun_mul d01), partialX_mul d00 d11, partialX_mul d10 d01,
    partialX_iterPartial, partialX_iterPartial, partialX_iterPartial, partialX_iterPartial,
    partialX_const] at hdx
  simp only [friezeHillPotential2D, iterPartial_succ_left, iterPartial_zero_succ,
    iterPartial_zero_zero] at hdx ⊢
  have hx : H (x, y) * partialX (partialX (partialY H)) (x, y) -
      partialX (partialX H) (x, y) * partialY H (x, y) = 0 := by linarith
  exact ⟨by linear_combination partialX H (x, y) * hx - partialX (partialX H) (x, y) * hode x y,
    by linear_combination partialX (partialY H) (x, y) * hx -
      partialX (partialX (partialY H)) (x, y) * hode x y⟩

private lemma friezeHillPotential2D_eq_fst {H : ℝ × ℝ → ℝ} (hH : IsContinuousFrieze H) (x y : ℝ) :
    friezeHillPotential2D H (x, y) = friezeHillPotential2D H (x, 0) := by
  obtain ⟨hsm, hode, _⟩ := (isContinuousFrieze_iff H).mp hH
  have hk_sm : ContDiff ℝ ∞ (friezeHillPotential2D H) :=
    ((contDiff_iterPartial hsm 2 1).mul (contDiff_partialX hsm)).sub
      ((contDiff_iterPartial hsm 2 0).mul (contDiff_iterPartial hsm 1 1))
  have hpy_zero : ∀ p, partialY (friezeHillPotential2D H) p = 0 := fun p₀ ↦ by
    by_contra hne
    let O : Set (ℝ × ℝ) := {p | partialY (friezeHillPotential2D H) p ≠ 0}
    have hO : IsOpen O := isOpen_ne_fun (contDiff_partialY hk_sm).continuous continuous_const
    have hH_zero : ∀ p ∈ O, H p = 0 := fun p hp ↦ by
      have hdy := congrArg (fun f ↦ partialY f p)
        (show (fun q ↦ iterPartial 2 0 H q + friezeHillPotential2D H q * H q) = fun _ ↦ (0 : ℝ)
          from funext fun q ↦ (frieze_hill2D_eqs hH q).1)
      rw [partialY_add (differentiable_iterPartial hsm 2 0 p)
          ((hk_sm.differentiable (by simp) p).fun_mul (hsm.differentiable (by simp) p)),
        partialY_mul (hk_sm.differentiable (by simp) p) (hsm.differentiable (by simp) p),
        partialY_iterPartial hsm, partialY_const] at hdy
      exact (mul_eq_zero.mp (by linarith [(frieze_hill2D_eqs hH p).2] :
        partialY (friezeHillPotential2D H) p * H p = 0)).resolve_left hp
    have hX0 : partialX H p₀ = 0 := by
      rw [partialX_def]
      have hev : (fun t ↦ H (t, p₀.2)) =ᶠ[𝓝 p₀.1] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hO.mem_nhds hne)) fun t ht ↦ hH_zero _ ht
      rw [hev.deriv_eq, deriv_const]
    have h1 := hode p₀.1 p₀.2; rw [hH_zero p₀ hne, hX0] at h1; linarith
  have hdiff : Differentiable ℝ (fun s ↦ friezeHillPotential2D H (x, s)) :=
    (hk_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  exact is_const_of_deriv_eq_zero hdiff
    (fun t ↦ (partialY_def (friezeHillPotential2D H) (x, t)).symm.trans (hpy_zero (x, t))) y 0

/-- Any local continuous frieze `H` satisfies `H(x, y) = det(liftOfFrieze H x, liftOfFrieze H y)`
everywhere. -/
theorem friezeOfLift_liftOfFrieze {H : ℝ × ℝ → ℝ} (hH : IsContinuousFrieze H) (p : ℝ × ℝ) :
    friezeOfLift (liftOfFrieze H) p = H p := by
  rcases p with ⟨x, y⟩; obtain ⟨hsm, hode, hdiag⟩ := (isContinuousFrieze_iff H).mp hH
  let k : ℝ → ℝ := fun t ↦ friezeHillPotential2D H (t, 0)
  let y₀ : ℝ → ℝ := fun t ↦ H (t, 0); let y₁ : ℝ → ℝ := fun t ↦ partialY H (t, 0)
  let u : ℝ → ℝ := fun t ↦ H (t, y)
  have hds : ∀ (F : ℝ × ℝ → ℝ) (b t : ℝ), deriv (fun s ↦ F (s, b)) t = partialX F (t, b) :=
    fun F b t ↦ (partialX_def F (t, b)).symm
  have hdds : ∀ (F : ℝ × ℝ → ℝ) (b t : ℝ),
      deriv (deriv (fun s ↦ F (s, b))) t = partialX (partialX F) (t, b) := fun F b t ↦ by
    rw [funext (hds F b), hds (partialX F) b t]
  have hode0 : ∀ t, deriv (deriv y₀) t = -k t * y₀ t := fun t ↦ by
    rw [hdds H 0 t]; have h := (frieze_hill2D_eqs hH (t, 0)).1
    simp only [iterPartial_succ_left, iterPartial_zero_zero] at h; linarith
  have hode1 : ∀ t, deriv (deriv y₁) t = -k t * y₁ t := fun t ↦ by
    rw [hdds (partialY H) 0 t]; have h := (frieze_hill2D_eqs hH (t, 0)).2
    simp only [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero] at h; linarith
  have hodeu : ∀ t, deriv (deriv u) t = -k t * u t := fun t ↦ by
    rw [hdds H y t]; have h := (frieze_hill2D_eqs hH (t, y)).1
    simp only [iterPartial_succ_left, iterPartial_zero_zero] at h
    rw [friezeHillPotential2D_eq_fst hH t y] at h; linarith
  have hy₀_sm : ContDiff ℝ ∞ y₀ := hsm.comp (contDiff_id.prodMk contDiff_const)
  have hy₁_sm : ContDiff ℝ ∞ y₁ := (contDiff_partialY hsm).comp (contDiff_id.prodMk contDiff_const)
  have hu_sm : ContDiff ℝ ∞ u := hsm.comp (contDiff_id.prodMk contDiff_const)
  have hc0 := wronskian_const_of_hill_eq hy₀_sm hu_sm hode0 hodeu x y
  have hc1 := wronskian_const_of_hill_eq hy₁_sm hu_sm hode1 hodeu x y
  have huy : u y = 0 := (hdiag y).1
  have hduy : deriv u y = -1 := (hds H y y).trans (hdiag y).2.2
  rw [planarWronskian_apply, planarWronskian_apply, huy, hduy] at hc0 hc1
  have hW : y₀ x * deriv y₁ x - deriv y₀ x * y₁ x = 1 := by
    rw [hds (partialY H) 0 x, hds H 0 x]; have h := hode x 0; dsimp [y₀, y₁]; linarith
  have hdet_eq : u x = y₀ x * y₁ y - y₁ x * y₀ y := by
    linear_combination y₁ x * hc0 - y₀ x * hc1 - u x * hW
  simpa [friezeOfLift_apply, liftOfFrieze_apply, det2_apply, y₀, y₁, u] using hdet_eq.symm

/-- Backward direction of the curve-frieze correspondence: `liftOfFrieze H` is an
`IsFriezeCurveLift T` for any `IsClosedContinuousFrieze T H`. -/
theorem isFriezeCurveLift_liftOfFrieze {T : ℝ} {H : ℝ × ℝ → ℝ}
    (hH : IsClosedContinuousFrieze T H) : IsFriezeCurveLift T (liftOfFrieze H) := by
  obtain ⟨hT, hsm, hode, hdiag, hpos, hanti⟩ := (isClosedContinuousFrieze_iff T H).mp hH
  have hcf : IsContinuousFrieze H := (isContinuousFrieze_iff H).mpr ⟨hsm, hode, hdiag⟩
  have hΓ_sm : ContDiff ℝ ∞ (liftOfFrieze H) := by
    rw [liftOfFrieze_def, contDiff_pi]; intro i; fin_cases i
    · exact hsm.comp (contDiff_id.prodMk contDiff_const)
    · exact (contDiff_partialY hsm).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hT, hΓ_sm, fun x ↦ ?_, fun x ↦ ?_, fun x y hxy hyT ↦ ?_⟩
  · rw [det2_apply, (deriv_coord_eq (hΓ_sm.differentiable (by simp)) 0 x).symm.trans
      (partialX_def H (x, 0)).symm, (deriv_coord_eq (hΓ_sm.differentiable (by simp)) 1 x).symm.trans
      (partialX_def (partialY H) (x, 0)).symm, liftOfFrieze_apply]
    have h := hode x 0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · ext i; fin_cases i <;> dsimp [liftOfFrieze]
    · exact (hanti x 0).1
    · rw [partialY_def H (x + T, 0), partialY_def H (x, 0)]; dsimp only
      rw [show (fun t ↦ H (x + T, t)) = fun t ↦ -H (x, t) from funext fun t ↦ (hanti x t).1,
        deriv.fun_neg]
  · rw [← friezeOfLift_apply (liftOfFrieze H) (x, y), friezeOfLift_liftOfFrieze hcf]
    exact hpos x y hxy hyT

/-- Uniqueness up to `SL(2, ℝ)`: two `IsFriezeCurveLift T` generating the same continuous frieze
differ by a unique left `SL(2, ℝ)` action. -/
theorem sl2_unique_of_friezeOfLift_eq {T : ℝ} {Γ₁ Γ₂ : ℝ → Fin 2 → ℝ}
    (hΓ₁ : IsFriezeCurveLift T Γ₁) (hΓ₂ : IsFriezeCurveLift T Γ₂)
    (heq : ∀ x y, det2 (Γ₁ x) (Γ₁ y) = det2 (Γ₂ x) (Γ₂ y)) :
    SL2LiftEquiv T ⟨Γ₁, hΓ₁⟩ ⟨Γ₂, hΓ₂⟩ := by
  obtain ⟨g, hg0, hgd0⟩ := exists_sl2_pair_eq (hΓ₁.det2_deriv 0) (hΓ₂.det2_deriv 0)
  refine ⟨g, fun x ↦ ?_⟩
  let Λ : ℝ → Fin 2 → ℝ := fun t ↦ g • Γ₁ t; have hΛ := hΓ₁.sl2_smul g
  have hΛ_eq : ∀ u v, det2 (Λ u) (Λ v) = det2 (Γ₂ u) (Γ₂ v) := fun u v ↦ by
    dsimp [Λ]; rw [det2_sl2_smul]; exact heq u v
  have h0 : det2 (Γ₂ 0) (Λ x) = det2 (Γ₂ 0) (Γ₂ x) :=
    (by simp [Λ, hg0] : det2 (Γ₂ 0) (Λ x) = det2 (Λ 0) (Λ x)).trans (hΛ_eq 0 x)
  have h1 : det2 (Λ x) (deriv Γ₂ 0) = det2 (Γ₂ x) (deriv Γ₂ 0) := by
    have hdΛ : HasDerivAt (fun t ↦ det2 (Λ x) (Λ t)) (det2 (Λ x) (deriv Λ 0)) 0 := by
      simpa [det2_apply] using hasDerivAt_det2 (hasDerivAt_const 0 (Λ x))
        (hΛ.contDiff.differentiable (by simp) 0).hasDerivAt
    have hdΓ₂ : HasDerivAt (fun t ↦ det2 (Γ₂ x) (Γ₂ t)) (det2 (Γ₂ x) (deriv Γ₂ 0)) 0 := by
      simpa [det2_apply] using hasDerivAt_det2 (hasDerivAt_const 0 (Γ₂ x))
        (hΓ₂.contDiff.differentiable (by simp) 0).hasDerivAt
    rw [funext (hΛ_eq x), deriv_sl2_smul g (hΓ₁.contDiff.differentiable (by simp)) 0,
      hgd0] at hdΛ
    exact hdΛ.unique hdΓ₂
  change Γ₂ x = Λ x
  rw [eq_smul_add_smul_of_det2_eq_one (hΓ₂.det2_deriv 0) (w := Γ₂ x),
    eq_smul_add_smul_of_det2_eq_one (hΓ₂.det2_deriv 0) (w := Λ x), h0, h1]

/-- **Ovsienko–Tabachnikov correspondence**: explicit equivalence between `SL(2, ℝ)`-equivalence
classes of normalized convex closed projective curve lifts of period `T` and closed continuous
frieze patterns of period `T`. -/
def friezeCurveEquiv (T : ℝ) :
    Quotient (sl2LiftSetoid T) ≃ {H : ℝ × ℝ → ℝ // IsClosedContinuousFrieze T H} where
  toFun := Quotient.lift (fun s ↦ ⟨friezeOfLift s.1, s.2.isClosedContinuousFrieze⟩)
    fun s₁ s₂ ⟨g, hg⟩ ↦ Subtype.ext (funext fun p ↦ by
      change friezeOfLift s₁.1 p = friezeOfLift s₂.1 p
      rw [friezeOfLift_apply, friezeOfLift_apply, hg p.1, hg p.2, det2_sl2_smul])
  invFun H := ⟦⟨liftOfFrieze H.1, isFriezeCurveLift_liftOfFrieze H.2⟩⟧
  left_inv q := Quotient.inductionOn q fun ⟨Γ, hΓ⟩ ↦ Quotient.sound <|
    sl2_unique_of_friezeOfLift_eq (isFriezeCurveLift_liftOfFrieze hΓ.isClosedContinuousFrieze)
      hΓ fun x y ↦ friezeOfLift_liftOfFrieze hΓ.isClosedContinuousFrieze.isContinuousFrieze (x, y)
  right_inv H := Subtype.ext (funext fun p ↦ friezeOfLift_liftOfFrieze H.2.isContinuousFrieze p)

/-- Evaluation of `friezeCurveEquiv` on quotient classes. -/
@[simp, grind =] theorem friezeCurveEquiv_mk (T : ℝ)
    (s : {Γ : ℝ → Fin 2 → ℝ // IsFriezeCurveLift T Γ}) :
    (friezeCurveEquiv T ⟦s⟧).1 = friezeOfLift s.1 := by rfl

/-! ### 4. Affine Coordinate Formula and `Diff_+(S^1)` Action -/

/-- Affine coordinate frieze formula $(f(y) - f(x)) / \sqrt{f'(x) f'(y)}$. -/
def affineFrieze (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (f p.2 - f p.1) / Real.sqrt (deriv f p.1 * deriv f p.2)
/-- Definitional unfolding of `affineFrieze`. -/
theorem affineFrieze_def (f : ℝ → ℝ) :
    affineFrieze f = fun p ↦ (f p.2 - f p.1) / Real.sqrt (deriv f p.1 * deriv f p.2) := by rfl
/-- Evaluation of `affineFrieze`. -/
@[simp, grind =] theorem affineFrieze_apply (f : ℝ → ℝ) (p : ℝ × ℝ) :
    affineFrieze f p = (f p.2 - f p.1) / Real.sqrt (deriv f p.1 * deriv f p.2) := by rfl

/-- Normalized unimodular lift $\Gamma(x) = f'(x)^{-1/2} (1, f(x))$ in affine coordinates. -/
def affineCurveLift (f : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (deriv f x) ^ (-(1 / 2 : ℝ)) • ![1, f x]
/-- Definitional unfolding of `affineCurveLift`. -/
theorem affineCurveLift_def (f : ℝ → ℝ) :
    affineCurveLift f = fun x ↦ (deriv f x) ^ (-(1 / 2 : ℝ)) • ![1, f x] := by rfl
/-- Evaluation of `affineCurveLift`. -/
@[simp, grind =] theorem affineCurveLift_apply (f : ℝ → ℝ) (x : ℝ) :
    affineCurveLift f x = (deriv f x) ^ (-(1 / 2 : ℝ)) • ![1, f x] := by rfl

/-- Determinant of `affineCurveLift` equals `affineFrieze` when `0 < f'` at both points. -/
theorem det2_affineCurveLift {f : ℝ → ℝ} {x y : ℝ} (hx : 0 < deriv f x) (hy : 0 < deriv f y) :
    det2 (affineCurveLift f x) (affineCurveLift f y) = affineFrieze f (x, y) := by
  rw [affineCurveLift_apply, affineCurveLift_apply, affineFrieze_apply, det2_smul_left,
    det2_smul_right, det2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  rw [show deriv f x ^ (-(1 / 2 : ℝ)) * (deriv f y ^ (-(1 / 2 : ℝ)) * (f y - f x)) =
      (deriv f x ^ (-(1 / 2 : ℝ)) * deriv f y ^ (-(1 / 2 : ℝ))) * (f y - f x) by ring,
    ← Real.mul_rpow hx.le hy.le, Real.rpow_neg (mul_pos hx hy).le, ← Real.sqrt_eq_rpow,
    inv_mul_eq_div]

/-- `affineCurveLift f` has unit Wronskian when `f` is smooth with `0 < deriv f`. -/
theorem det2_deriv_affineCurveLift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_pos : ∀ x, 0 < deriv f x) (x : ℝ) :
    det2 (affineCurveLift f x) (deriv (affineCurveLift f) x) = 1 := by
  let w : ℝ → ℝ := fun t ↦ (deriv f t) ^ (-(1 / 2 : ℝ)); let v : ℝ → Fin 2 → ℝ := fun t ↦ ![1, f t]
  have hw_sm : ContDiff ℝ ∞ w := contDiff_rpow_neg_half (hf.iterate_deriv 1) hf_pos
  have hdv : HasDerivAt v ![0, deriv f x] x := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hasDerivAt_const x 1
    · exact (hf.differentiable (by simp) x).hasDerivAt
  have hd : deriv (w • v) x = w x • ![0, deriv f x] + deriv w x • v x :=
    ((hw_sm.differentiable (by simp) x).hasDerivAt.smul hdv).deriv
  rw [show affineCurveLift f x = w x • v x from rfl,
    show deriv (affineCurveLift f) x = deriv (w • v) x from rfl, hd]
  simp only [det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero, add_zero]
  rw [show det2 (v x) ![0, deriv f x] = deriv f x by dsimp [v]; rw [det2_apply]; simp,
    show w x * (w x * deriv f x) = (w x * w x) * deriv f x by ring,
    rpow_neg_half_mul_self (hf_pos x), inv_mul_cancel₀ (hf_pos x).ne']

/-- For any smooth `f : ℝ → ℝ` with `0 < deriv f x` everywhere, `affineFrieze f` is a local
continuous frieze pattern. -/
theorem isContinuousFrieze_affineFrieze {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_pos : ∀ x, 0 < deriv f x) : IsContinuousFrieze (affineFrieze f) := by
  have hΓ_sm : ContDiff ℝ ∞ (affineCurveLift f) :=
    (contDiff_rpow_neg_half (hf.iterate_deriv 1) hf_pos).smul (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact hf)
  have hcf := isContinuousFrieze_friezeOfLift hΓ_sm (det2_deriv_affineCurveLift hf hf_pos)
  rwa [show affineFrieze f = friezeOfLift (affineCurveLift f) from
    funext fun p ↦ (det2_affineCurveLift (hf_pos p.1) (hf_pos p.2)).symm]

/-- Specialization `f(x) = x` of the affine formula gives `y - x`. -/
theorem affineFrieze_id (x y : ℝ) : affineFrieze id (x, y) = y - x := by simp [affineFrieze_apply]

/-- Specialization `f(x) = tan x` on a positive-cosine branch recovers `sineFrieze`. -/
theorem affineFrieze_tan {x y : ℝ} (hx : 0 < Real.cos x) (hy : 0 < Real.cos y) :
    affineFrieze Real.tan (x, y) = sineFrieze (x, y) := tan_affine_frieze_eq_sineFrieze hx hy

/-- Nonvanishing of `affineCurveLift f x` whenever `0 < deriv f x`. -/
theorem affineCurveLift_ne_zero {f : ℝ → ℝ} {x : ℝ} (hx : 0 < deriv f x) :
    affineCurveLift f x ≠ 0 := fun h ↦ by
  have h0 : affineCurveLift f x 0 = (deriv f x) ^ (-(1 / 2 : ℝ)) := by simp [affineCurveLift_apply]
  exact (Real.rpow_pos_of_pos hx _).ne' (h0.symm.trans (congrFun h 0))

/-- Under the projective swap `J : GL(2, ℝ)`, `affineCurveLift f x` projects to
`OnePoint.equivProjectivization ℝ (f x)`. -/
theorem equivProjectivization_affineCurveLift {f : ℝ → ℝ} {x : ℝ} (hx : 0 < deriv f x) :
    let J : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    J • Projectivization.mk ℝ (affineCurveLift f x) (affineCurveLift_ne_zero hx) =
      OnePoint.equivProjectivization ℝ (f x) := by
  intro J
  have h1 : Projectivization.mk ℝ (affineCurveLift f x) (affineCurveLift_ne_zero hx) =
      Projectivization.mk ℝ ![1, f x] (by simp) := by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨(deriv f x) ^ (-(1 / 2 : ℝ)), rfl⟩
  rw [h1, Projectivization.smul_mk, OnePoint.equivProjectivization_apply_coe,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, by ext i; fin_cases i <;> simp [J, Units.smul_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]⟩

/-- Orientation-preserving smooth diffeomorphisms of `AddCircle T` (`Diff_+(S^1)`). -/
def IsOrientationPreservingCircleDiff {T : ℝ} [Fact (0 < T)]
    (φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞) : Prop :=
  ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ x : ℝ, φ (x : AddCircle T) = (Φ x : AddCircle T)) ∧
    (∀ x, Φ (x + T) = Φ x + T) ∧ ∀ x, 0 < deriv Φ x
/-- Unfolding equivalence for `IsOrientationPreservingCircleDiff`. -/
theorem isOrientationPreservingCircleDiff_iff {T : ℝ} [Fact (0 < T)]
    (φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞) :
    IsOrientationPreservingCircleDiff φ ↔
      ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ x : ℝ, φ (x : AddCircle T) = (Φ x : AddCircle T)) ∧
        (∀ x, Φ (x + T) = Φ x + T) ∧ ∀ x, 0 < deriv Φ x := Iff.rfl

/-- Every `C^∞` circle diffeomorphism either preserves orientation or has an
orientation-reversing lift. -/
theorem circleDiff_lift_dichotomy {T : ℝ} [Fact (0 < T)]
    (φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞) :
    IsOrientationPreservingCircleDiff φ ∨
      ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ x : ℝ, φ (x : AddCircle T) = (Φ x : AddCircle T)) ∧
        (∀ x, Φ (x + T) = Φ x - T) ∧ ∀ x, deriv Φ x < 0 := by
  obtain ⟨Φ, hΦ, hφ, ⟨hper, hpos⟩ | ⟨hper, hneg⟩⟩ := φ.exists_addCircle_lift (by simp)
  · exact Or.inl ⟨Φ, hΦ, hφ, hper, hpos⟩
  · exact Or.inr ⟨Φ, hΦ, hφ, hper, hneg⟩

/-- Pulling back `trigLift T` by an orientation-preserving circle diffeomorphism `φ : Diff_+(S^1)`
produces an `IsFriezeCurveLift T` whose projective curve is `γ₀ ∘ φ` and a closed continuous
frieze of period `T`. -/
theorem exists_isFriezeCurveLift_of_circleDiff {T : ℝ} [Fact (0 < T)]
    {φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞} (hφ : IsOrientationPreservingCircleDiff φ) :
    ∃ (Φ : ℝ → ℝ) (hΓ : IsFriezeCurveLift T (reparamFriezeLift (trigLift T) Φ)),
      (∀ x : ℝ, projCurveOfLift T (reparamFriezeLift (trigLift T) Φ) hΓ (x : AddCircle T) =
        projCurveOfLift T (trigLift T) (isFriezeCurveLift_trigLift Fact.out)
          (φ (x : AddCircle T))) ∧
      IsClosedContinuousFrieze T (friezeOfLift (reparamFriezeLift (trigLift T) Φ)) := by
  obtain ⟨Φ, hΦ, hlift, hper, hpos⟩ := hφ
  have hΓ := (isFriezeCurveLift_trigLift (Fact.out : 0 < T)).reparam hΦ hper hpos
  exact ⟨Φ, hΓ, fun x ↦ by
    rw [projCurveOfLift_coe, hlift x, projCurveOfLift_coe, det2_eq_zero_iff_mk_eq,
      reparamFriezeLift_apply, det2_smul_left, det2_self, mul_zero],
    hΓ.isClosedContinuousFrieze⟩

end Papers.arxiv_2603_19872
