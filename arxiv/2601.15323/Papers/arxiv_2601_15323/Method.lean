module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.ConvergenceDefs
public import Papers.arxiv_2601_15323.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Three-Point Iterative Method for Nonlinear Equations and Systems

Formalization of the scalar Parhi--Gupta three-point iterative scheme (`MetPG`) and its
multivariate / Banach-space generalization (`PGvectorial`) for solving nonlinear systems
`F(x) = 0`, together with local admissibility, affine normalization (`F'(α)⁻¹ ∘ F(α + ·)`),
and Neumann-series inverse expansion infrastructure.

## Main declarations

* `scalarParhiGuptaStep`, `scalarParhiGuptaIter`, `ScalarParhiGuptaAdmissible`:
  one-dimensional three-point Parhi--Gupta iteration and non-vanishing denominator condition.
* `threePointStep`, `threePointIter`, `ThreePointAdmissible`, `threePointStepEuclidean`:
  vector / Banach-space three-point iteration `PGvectorial` and operator invertibility condition.
* `threePointStep_eq_scalarParhiGuptaStep`, `threePointIter_eq_scalarParhiGuptaIter`:
  exact identification of `threePointStep` on `ℝ` with `scalarParhiGuptaStep`.
* `threePointStep_fixed_of_eq_zero`, `threePointIter_fixed_of_eq_zero`:
  fixed-point property at any root `F α = 0`.
* `normalizedResidual`, `normalizedResidual_zero`, `fderiv_normalizedResidual`,
  `fderiv_normalizedResidual_zero`, `contDiffOn_normalizedResidual`,
  `iteratedFDeriv_normalizedResidual_zero`, `threePointStep_add_root_sub_self`:
  affine conjugation reducing local convergence around a simple root `α` to
  `G(e) = F'(α)⁻¹ (F(α + e))` with `G(0) = 0` and `G'(0) = id`.
* `isUnit_one_add_of_norm_lt_one`, `norm_inverse_one_add_le`, `inverse_one_add_expansion`,
  `exists_ball_threePointAdmissible`: Neumann-series invertibility, remainder identities, and
  uniform local admissibility on a ball around a simple root.

## Source correspondence

`ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`):
* Section 1, eq. `\label{MetPG}` (lines 98--105): `scalarParhiGuptaStep`,
  `scalarParhiGuptaIter`.
* Section 3, eq. `\label{PGvectorial}` (lines 138--146): `threePointStep`, `threePointIter`,
  `ThreePointAdmissible`.

## Formalization notes

None for the method definitions in equations `\label{MetPG}` and `\label{PGvectorial}`.
-/

@[expose] public section

open scoped Topology Ring
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

/-! ### Scalar three-point method (Parhi--Gupta) -/

section ScalarMethod

/-- One step of the scalar Parhi--Gupta three-point method for solving `f(x) = 0`:
`y = x - f(x)/f'(x)`, `z = x - 2 f(x)/(f'(x) + f'(y))`,
`x_{n+1} = z - (f(z)/f'(x)) * ((f'(x) + f'(y)) / (3 f'(y) - f'(x)))`. -/
noncomputable def scalarParhiGuptaStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let d0 := deriv f x
  let y := x - f x / d0
  let d1 := deriv f y
  let z := x - 2 * f x / (d0 + d1)
  z - (f z / d0) * ((d0 + d1) / (3 * d1 - d0))

/-- Unfolding lemma for `scalarParhiGuptaStep`. -/
theorem scalarParhiGuptaStep_def (f : ℝ → ℝ) (x : ℝ) :
    scalarParhiGuptaStep f x =
      let d0 := deriv f x
      let y := x - f x / d0
      let d1 := deriv f y
      let z := x - 2 * f x / (d0 + d1)
      z - (f z / d0) * ((d0 + d1) / (3 * d1 - d0)) :=
  rfl

/-- Iterated scalar Parhi--Gupta sequence starting from `x₀`. -/
noncomputable def scalarParhiGuptaIter (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) : ℝ :=
  fixedPointIter (scalarParhiGuptaStep f) x₀ k

/-- Unfolding lemma for `scalarParhiGuptaIter`. -/
theorem scalarParhiGuptaIter_def (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    scalarParhiGuptaIter f x₀ k = fixedPointIter (scalarParhiGuptaStep f) x₀ k :=
  rfl

@[simp, grind =]
theorem scalarParhiGuptaIter_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarParhiGuptaIter f x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem scalarParhiGuptaIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    scalarParhiGuptaIter f x₀ (k + 1) = scalarParhiGuptaStep f (scalarParhiGuptaIter f x₀ k) :=
  fixedPointIter_succ (scalarParhiGuptaStep f) x₀ k

/-- Non-vanishing denominator condition for one scalar Parhi--Gupta step at `x`. -/
def ScalarParhiGuptaAdmissible (f : ℝ → ℝ) (x : ℝ) : Prop :=
  let d0 := deriv f x
  let y := x - f x / d0
  let d1 := deriv f y
  d0 ≠ 0 ∧ d0 + d1 ≠ 0 ∧ 3 * d1 - d0 ≠ 0

/-- Characterization of `ScalarParhiGuptaAdmissible`. -/
@[simp, grind =]
theorem scalarParhiGuptaAdmissible_iff {f : ℝ → ℝ} {x : ℝ} :
    ScalarParhiGuptaAdmissible f x ↔
      let d0 := deriv f x
      let y := x - f x / d0
      let d1 := deriv f y
      d0 ≠ 0 ∧ d0 + d1 ≠ 0 ∧ 3 * d1 - d0 ≠ 0 :=
  Iff.rfl

end ScalarMethod

/-! ### Vector and Banach-space three-point method -/

section VectorMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence between ring units `IsUnit T` and `ContinuousLinearMap.IsInvertible T` in
`E →L[ℝ] E`. -/
theorem isUnit_iff_isInvertible {T : E →L[ℝ] E} :
    IsUnit T ↔ T.IsInvertible := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ContinuousLinearMap.IsInvertible.of_inverse u.mul_inv u.inv_mul
  · intro hT
    refine ⟨⟨T, T.inverse, hT.self_comp_inverse, hT.inverse_comp_self⟩, rfl⟩

/-- One step of the vector / Banach-space three-point iterative method (`PGvectorial`):
`y = x - F'(x)⁻¹ F(x)`, `z = x - 2 [F'(x) + F'(y)]⁻¹ F(x)`,
`x_{k+1} = z - [3 F'(y) - F'(x)]⁻¹ [F'(x) + F'(y)] F'(x)⁻¹ F(z)`. -/
noncomputable def threePointStep (F : E → E) (x : E) : E :=
  let dF₀ := fderiv ℝ F x
  let y := x - dF₀.inverse (F x)
  let dF₁ := fderiv ℝ F y
  let z := x - (2 : ℝ) • (dF₀ + dF₁).inverse (F x)
  z - ((3 : ℝ) • dF₁ - dF₀).inverse ((dF₀ + dF₁) (dF₀.inverse (F z)))

/-- Unfolding lemma for `threePointStep`. -/
theorem threePointStep_def (F : E → E) (x : E) :
    threePointStep F x =
      let dF₀ := fderiv ℝ F x
      let y := x - dF₀.inverse (F x)
      let dF₁ := fderiv ℝ F y
      let z := x - (2 : ℝ) • (dF₀ + dF₁).inverse (F x)
      z - ((3 : ℝ) • dF₁ - dF₀).inverse ((dF₀ + dF₁) (dF₀.inverse (F z))) :=
  rfl

/-- Iterated three-point sequence `x^{(k)} = (threePointStep F)^[k] x₀`. -/
noncomputable def threePointIter (F : E → E) (x₀ : E) (k : ℕ) : E :=
  fixedPointIter (threePointStep F) x₀ k

/-- Unfolding lemma for `threePointIter`. -/
theorem threePointIter_def (F : E → E) (x₀ : E) (k : ℕ) :
    threePointIter F x₀ k = fixedPointIter (threePointStep F) x₀ k :=
  rfl

@[simp, grind =]
theorem threePointIter_zero (F : E → E) (x₀ : E) :
    threePointIter F x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem threePointIter_succ (F : E → E) (x₀ : E) (k : ℕ) :
    threePointIter F x₀ (k + 1) = threePointStep F (threePointIter F x₀ k) :=
  fixedPointIter_succ (threePointStep F) x₀ k

/-- Operator invertibility condition ensuring all three linear solves in `threePointStep F x`
are non-degenerate. -/
def ThreePointAdmissible (F : E → E) (x : E) : Prop :=
  let dF₀ := fderiv ℝ F x
  let y := x - dF₀.inverse (F x)
  let dF₁ := fderiv ℝ F y
  IsUnit dF₀ ∧ IsUnit (dF₀ + dF₁) ∧ IsUnit ((3 : ℝ) • dF₁ - dF₀)

/-- Characterization of `ThreePointAdmissible`. -/
@[simp, grind =]
theorem threePointAdmissible_iff {F : E → E} {x : E} :
    ThreePointAdmissible F x ↔
      let dF₀ := fderiv ℝ F x
      let y := x - dF₀.inverse (F x)
      let dF₁ := fderiv ℝ F y
      IsUnit dF₀ ∧ IsUnit (dF₀ + dF₁) ∧ IsUnit ((3 : ℝ) • dF₁ - dF₀) :=
  Iff.rfl

/-- Any root `F α = 0` is a fixed point of `threePointStep F`. -/
@[simp]
theorem threePointStep_fixed_of_eq_zero {F : E → E} {α : E} (hα : F α = 0) :
    threePointStep F α = α := by
  simp [threePointStep, hα]

/-- Iterating `threePointStep F` from a root `F α = 0` remains constant at `α`. -/
@[simp]
theorem threePointIter_fixed_of_eq_zero {F : E → E} {α : E} (hα : F α = 0) (k : ℕ) :
    threePointIter F α k = α := by
  induction k with
  | zero => rfl
  | succ k ih => rw [threePointIter_succ, ih, threePointStep_fixed_of_eq_zero hα]

/-- Specialization of `threePointStep` to finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def threePointStepEuclidean {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  threePointStep F x

/-- Unfolding lemma for `threePointStepEuclidean`. -/
theorem threePointStepEuclidean_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    threePointStepEuclidean F x = threePointStep F x :=
  rfl

end VectorMethod

/-! ### Identification of 1D vector step with scalar Parhi--Gupta step -/

section RealIdentification

private lemma real_clm_inverse_apply {L : ℝ →L[ℝ] ℝ} {c : ℝ}
    (hL : ∀ u : ℝ, L u = c * u) (v : ℝ) :
    L.inverse v = v / c := by
  by_cases hc : c = 0
  · have hzero : L = 0 := ContinuousLinearMap.ext fun u ↦ by simp [hL u, hc]
    rw [hzero, ContinuousLinearMap.inverse_zero, zero_apply, hc, div_zero]
  · have hinv : L.inverse = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c⁻¹ := by
      refine ContinuousLinearMap.inverse_eq ?_ ?_
      · refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, smul_eq_mul, ContinuousLinearMap.id_apply, hL]
        field_simp [hc]
      · refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, smul_eq_mul, ContinuousLinearMap.id_apply, hL]
        field_simp [hc]
    rw [hinv]
    simp [div_eq_mul_inv]

private lemma fderiv_real_apply_eq (f : ℝ → ℝ) (x u : ℝ) :
    fderiv ℝ f x u = deriv f x * u := by
  have hu : u = u • (1 : ℝ) := by simp
  conv_lhs => rw [hu]
  rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, mul_comm]

private lemma fderiv_real_inverse_apply (f : ℝ → ℝ) (x v : ℝ) :
    (fderiv ℝ f x).inverse v = v / deriv f x :=
  real_clm_inverse_apply (fderiv_real_apply_eq f x) v

/-- On `ℝ`, `threePointStep f x` coincides identically with `scalarParhiGuptaStep f x` for
every function `f : ℝ → ℝ` and point `x : ℝ`. -/
theorem threePointStep_eq_scalarParhiGuptaStep (f : ℝ → ℝ) (x : ℝ) :
    threePointStep f x = scalarParhiGuptaStep f x := by
  have hinv_lin : ∀ (a b v : ℝ),
      ((a • fderiv ℝ f x + b • fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)))).inverse v =
        v / (a * deriv f x + b * deriv f (x - f x / deriv f x)) := by
    intro a b v
    rw [fderiv_real_inverse_apply]
    let y := x - f x / deriv f x
    refine real_clm_inverse_apply (fun u ↦ ?_) v
    simp only [add_apply, smul_apply, fderiv_real_apply_eq, smul_eq_mul]
    ring
  rw [threePointStep_def, scalarParhiGuptaStep_def]
  dsimp only
  have hy : x - (fderiv ℝ f x).inverse (f x) = x - f x / deriv f x := by
    rw [fderiv_real_inverse_apply]
  have hsum : fderiv ℝ f x + fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)) =
      (1 : ℝ) • fderiv ℝ f x + (1 : ℝ) • fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)) := by
    simp
  have hdiff : (3 : ℝ) • fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)) - fderiv ℝ f x =
      (-1 : ℝ) • fderiv ℝ f x + (3 : ℝ) • fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp
    ring
  have hz : x - (2 : ℝ) • (fderiv ℝ f x +
        fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x))).inverse (f x) =
      x - 2 * f x / (deriv f x + deriv f (x - f x / deriv f x)) := by
    rw [hsum, hinv_lin 1 1 (f x)]
    simp [smul_eq_mul, mul_div_assoc]
  rw [hz, hdiff, hinv_lin (-1) 3]
  set z := x - 2 * f x / (deriv f x + deriv f (x - f x / deriv f x))
  have hnum : (fderiv ℝ f x + fderiv ℝ f (x - (fderiv ℝ f x).inverse (f x)))
      ((fderiv ℝ f x).inverse (f z)) =
      (deriv f x + deriv f (x - f x / deriv f x)) * (f z / deriv f x) := by
    rw [hy, fderiv_real_inverse_apply]
    simp only [add_apply, fderiv_real_apply_eq]
    ring
  rw [hnum]
  ring

/-- Iterating `threePointStep` on `ℝ` coincides with `scalarParhiGuptaIter`. -/
theorem threePointIter_eq_scalarParhiGuptaIter (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    threePointIter f x₀ k = scalarParhiGuptaIter f x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [threePointIter_succ, scalarParhiGuptaIter_succ, ih,
      threePointStep_eq_scalarParhiGuptaStep]

end RealIdentification

/-! ### Affine normalization around a simple root -/

section AffineNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized residual map `G(e) = F'(α)⁻¹ (F(α + e))` centered at a root `α`, satisfying
`G(0) = 0` and `G'(0) = id` whenever `F α = 0` and `IsUnit (fderiv ℝ F α)`. -/
noncomputable def normalizedResidual (F : E → E) (α : E) (e : E) : E :=
  (fderiv ℝ F α).inverse (F (α + e))

/-- Unfolding lemma for `normalizedResidual`. -/
theorem normalizedResidual_def (F : E → E) (α e : E) :
    normalizedResidual F α e = (fderiv ℝ F α).inverse (F (α + e)) :=
  rfl

/-- At `e = 0`, `normalizedResidual F α 0 = 0` when `F α = 0`. -/
@[simp]
theorem normalizedResidual_zero {F : E → E} {α : E} (hα : F α = 0) :
    normalizedResidual F α 0 = 0 := by
  simp [normalizedResidual, hα]

/-- Fréchet derivative of `normalizedResidual F α` at `e`. -/
theorem fderiv_normalizedResidual {F : E → E} {α e : E}
    (hF : DifferentiableAt ℝ F (α + e)) :
    fderiv ℝ (normalizedResidual F α) e =
      (fderiv ℝ F α).inverse.comp (fderiv ℝ F (α + e)) := by
  have hcomp : HasFDerivAt (fun u : E ↦ (fderiv ℝ F α).inverse (F (α + u)))
      ((fderiv ℝ F α).inverse.comp (fderiv ℝ F (α + e))) e := by
    have hshift : HasFDerivAt (fun u : E ↦ α + u) (ContinuousLinearMap.id ℝ E) e :=
      (hasFDerivAt_id e).const_add α
    have hF' : HasFDerivAt (fun u : E ↦ F (α + u))
        ((fderiv ℝ F (α + e)).comp (ContinuousLinearMap.id ℝ E)) e :=
      hF.hasFDerivAt.comp e hshift
    rw [ContinuousLinearMap.comp_id] at hF'
    exact (fderiv ℝ F α).inverse.hasFDerivAt.comp e hF'
  exact hcomp.fderiv

/-- At `e = 0`, `fderiv ℝ (normalizedResidual F α) 0 = ContinuousLinearMap.id ℝ E` when
`F` is differentiable at `α` and `IsUnit (fderiv ℝ F α)`. -/
@[simp]
theorem fderiv_normalizedResidual_zero {F : E → E} {α : E}
    (hF : DifferentiableAt ℝ F α) (hunit : IsUnit (fderiv ℝ F α)) :
    fderiv ℝ (normalizedResidual F α) 0 = ContinuousLinearMap.id ℝ E := by
  have hF0 : DifferentiableAt ℝ F (α + 0) := by simpa using hF
  rw [fderiv_normalizedResidual hF0, add_zero]
  exact (isUnit_iff_isInvertible.mp hunit).inverse_comp_self

/-- Smoothness transfer: if `F` is `C^p` on `Metric.ball α r`, then `normalizedResidual F α`
is `C^p` on `Metric.ball 0 r`. -/
theorem contDiffOn_normalizedResidual {p : WithTop ℕ∞} {F : E → E} {α : E} {r : ℝ}
    (hF : ContDiffOn ℝ p F (Metric.ball α r)) :
    ContDiffOn ℝ p (normalizedResidual F α) (Metric.ball 0 r) := by
  have hshift : ContDiffOn ℝ p (fun u : E ↦ α + u) (Metric.ball 0 r) :=
    ContDiffOn.add contDiffOn_const contDiffOn_id
  have hmaps : MapsTo (fun u : E ↦ α + u) (Metric.ball 0 r) (Metric.ball α r) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    simpa [mem_ball, dist_eq_norm] using hu
  exact (fderiv ℝ F α).inverse.contDiff.comp_contDiffOn (hF.comp hshift hmaps)

/-- Higher derivatives of `normalizedResidual F α` at `0` equal `(fderiv ℝ F α).inverse`
post-composed with `iteratedFDeriv ℝ j F α`. -/
theorem iteratedFDeriv_normalizedResidual_zero {j : ℕ} {F : E → E} {α : E}
    (hF : ContDiffAt ℝ j F α) :
    iteratedFDeriv ℝ j (normalizedResidual F α) 0 =
      (fderiv ℝ F α).inverse.compContinuousMultilinearMap (iteratedFDeriv ℝ j F α) := by
  have hshift_cd : ContDiffAt ℝ j (fun u : E ↦ α + u) 0 :=
    (ContDiff.add contDiff_const contDiff_id).contDiffAt
  have hF0 : ContDiffAt ℝ j F (α + 0) := by simpa using hF
  have hcomp_cd : ContDiffAt ℝ j (fun u : E ↦ F (α + u)) 0 :=
    hF0.comp 0 hshift_cd
  have hlin := (fderiv ℝ F α).inverse.iteratedFDeriv_comp_left
    (f := fun u : E ↦ F (α + u)) hcomp_cd (x := 0) (i := j) le_rfl
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j α (0 : E) (f := F)
  rw [add_zero] at hshift
  calc
    iteratedFDeriv ℝ j (normalizedResidual F α) 0
        = (fderiv ℝ F α).inverse.compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun u : E ↦ F (α + u)) 0) := hlin
    _ = (fderiv ℝ F α).inverse.compContinuousMultilinearMap (iteratedFDeriv ℝ j F α) := by
          rw [hshift]

/-- Exact affine conjugation of `threePointStep`: when `IsUnit (fderiv ℝ F α)` and `F` is
differentiable at `α + e` and at the intermediate Newton point, shifting `F` by `α` and
left-multiplying by `F'(α)⁻¹` conjugates `threePointStep F (α + e) - α` into
`threePointStep (normalizedResidual F α) e`. -/
theorem threePointStep_add_root_sub_self {F : E → E} {α e : E}
    (hunit : IsUnit (fderiv ℝ F α))
    (hF₀ : DifferentiableAt ℝ F (α + e))
    (hF₁ : DifferentiableAt ℝ F (α + (e - (fderiv ℝ (normalizedResidual F α) e).inverse
      (normalizedResidual F α e)))) :
    threePointStep F (α + e) - α = threePointStep (normalizedResidual F α) e := by
  set G := normalizedResidual F α
  have hinvA : (fderiv ℝ F α).inverse.IsInvertible := (isUnit_iff_isInvertible.mp hunit).inverse
  set dF₀ := fderiv ℝ F (α + e)
  have hG'_e : fderiv ℝ G e = (fderiv ℝ F α).inverse.comp dF₀ :=
    fderiv_normalizedResidual hF₀
  have hinv_e : (fderiv ℝ G e).inverse = dF₀.inverse ∘L (fderiv ℝ F α) := by
    rw [hG'_e, hinvA.inverse_comp_of_left, (isUnit_iff_isInvertible.mp hunit).inverse_inverse]
  set yG : E := e - (fderiv ℝ G e).inverse (G e)
  set yF : E := α + e - dF₀.inverse (F (α + e))
  have hy_eq : yG = yF - α := by
    dsimp only [yG, yF]
    rw [hinv_e]
    simp only [G, normalizedResidual_def, ContinuousLinearMap.comp_apply]
    have hcancel : (fderiv ℝ F α) ((fderiv ℝ F α).inverse (F (α + e))) = F (α + e) :=
      (isUnit_iff_isInvertible.mp hunit).self_apply_inverse _
    rw [hcancel]
    abel
  have hαy : α + yG = yF := by
    rw [hy_eq, add_sub_cancel]
  set dF₁ := fderiv ℝ F yF
  have hG'_y : fderiv ℝ G yG = (fderiv ℝ F α).inverse.comp dF₁ := by
    rw [fderiv_normalizedResidual hF₁, hαy]
  have hsum_G : fderiv ℝ G e + fderiv ℝ G yG =
      (fderiv ℝ F α).inverse.comp (dF₀ + dF₁) := by
    rw [hG'_e, hG'_y, ContinuousLinearMap.comp_add]
  have hdiff_G : (3 : ℝ) • fderiv ℝ G yG - fderiv ℝ G e =
      (fderiv ℝ F α).inverse.comp ((3 : ℝ) • dF₁ - dF₀) := by
    rw [hG'_e, hG'_y, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]
  have hinv_sum : (fderiv ℝ G e + fderiv ℝ G yG).inverse =
      (dF₀ + dF₁).inverse ∘L (fderiv ℝ F α) := by
    rw [hsum_G, hinvA.inverse_comp_of_left, (isUnit_iff_isInvertible.mp hunit).inverse_inverse]
  have hinv_diff : ((3 : ℝ) • fderiv ℝ G yG - fderiv ℝ G e).inverse =
      ((3 : ℝ) • dF₁ - dF₀).inverse ∘L (fderiv ℝ F α) := by
    rw [hdiff_G, hinvA.inverse_comp_of_left, (isUnit_iff_isInvertible.mp hunit).inverse_inverse]
  set zG : E := e - (2 : ℝ) • (fderiv ℝ G e + fderiv ℝ G yG).inverse (G e)
  set zF : E := α + e - (2 : ℝ) • (dF₀ + dF₁).inverse (F (α + e))
  have hz_eq : zG = zF - α := by
    dsimp only [zG, zF]
    rw [hinv_sum]
    simp only [G, normalizedResidual_def, ContinuousLinearMap.comp_apply]
    have hcancel : (fderiv ℝ F α) ((fderiv ℝ F α).inverse (F (α + e))) = F (α + e) :=
      (isUnit_iff_isInvertible.mp hunit).self_apply_inverse _
    rw [hcancel]
    abel
  have hlhs : threePointStep F (α + e) - α =
      zF - ((3 : ℝ) • dF₁ - dF₀).inverse ((dF₀ + dF₁) (dF₀.inverse (F zF))) - α := rfl
  have hrhs : threePointStep G e =
      zG - ((3 : ℝ) • fderiv ℝ G yG - fderiv ℝ G e).inverse
        ((fderiv ℝ G e + fderiv ℝ G yG) ((fderiv ℝ G e).inverse (G zG))) := rfl
  rw [hlhs, hrhs, hinv_diff, hsum_G, hinv_e, hz_eq]
  simp only [G, normalizedResidual_def, add_sub_cancel, ContinuousLinearMap.comp_apply]
  have hcancel1 : (fderiv ℝ F α) ((fderiv ℝ F α).inverse (F zF)) = F zF :=
    (isUnit_iff_isInvertible.mp hunit).self_apply_inverse _
  rw [hcancel1]
  have hcancel2 : (fderiv ℝ F α) ((fderiv ℝ F α).inverse ((dF₀ + dF₁) (dF₀.inverse (F zF)))) =
      (dF₀ + dF₁) (dF₀.inverse (F zF)) :=
    (isUnit_iff_isInvertible.mp hunit).self_apply_inverse _
  rw [hcancel2]
  abel

end AffineNormalization

/-! ### Neumann series and local admissibility around a simple root -/

section NeumannAndAdmissibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In the Banach algebra `E →L[ℝ] E`, `1 + T` is a unit whenever `‖T‖ < 1`. -/
theorem isUnit_one_add_of_norm_lt_one {T : E →L[ℝ] E} (hT : ‖T‖ < 1) :
    IsUnit ((1 : E →L[ℝ] E) + T) := by
  have hneg : ‖-T‖ < 1 := by simpa using hT
  have hsub : (1 : E →L[ℝ] E) + T = 1 - (-T) := by abel
  rw [hsub]
  exact ⟨Units.oneSub (-T) hneg, rfl⟩

/-- Operator-norm bound `‖(1 + T).inverse‖ ≤ 2` when `‖T‖ ≤ 1 / 2`. -/
theorem norm_inverse_one_add_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) :
    ‖((1 : E →L[ℝ] E) + T).inverse‖ ≤ 2 := by
  have hlt : ‖-T‖ < 1 := by
    rw [norm_neg]
    linarith
  have hsub : (1 : E →L[ℝ] E) + T = 1 - (-T) := by abel
  rw [hsub, ← ContinuousLinearMap.ringInverse_eq_inverse, NormedRing.inverse_one_sub (-T) hlt]
  have hgeom := tsum_geometric_le_of_norm_lt_one (-T) hlt
  have hinv : (1 - ‖-T‖)⁻¹ ≤ 2 := by
    rw [norm_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  change ‖∑' n : ℕ, (-T) ^ n‖ ≤ 2
  linarith

/-- Finite Neumann expansion of `(1 + T).inverse` to order `n` when `‖T‖ < 1`. -/
theorem inverse_one_add_expansion (n : ℕ) {T : E →L[ℝ] E} (hT : ‖T‖ < 1) :
    ((1 : E →L[ℝ] E) + T).inverse =
      (∑ i ∈ Finset.range n, (-T) ^ i) + (-T) ^ n * ((1 : E →L[ℝ] E) + T).inverse := by
  have hlt : ‖-T‖ < 1 := by simpa using hT
  have hsub : (1 : E →L[ℝ] E) + T = 1 - (-T) := by abel
  rw [hsub, ← ContinuousLinearMap.ringInverse_eq_inverse]
  exact NormedRing.inverse_one_sub_nth_order' n hlt

/-- Local admissibility and uniform inverse bounds near a simple root `α` (`F α = 0`,
`IsUnit (fderiv ℝ F α)`): on a sufficiently small open ball `Metric.ball α δ`, every point `x`
stays in `Metric.ball α r`, satisfies `ThreePointAdmissible F x`, and has uniformly bounded
inverses `(fderiv ℝ F x).inverse`, `(dF₀ + dF₁).inverse`, and `((3 : ℝ) • dF₁ - dF₀).inverse`.
-/
theorem exists_ball_threePointAdmissible {F : E → E} {α : E} {r : ℝ}
    (hr : 0 < r) (hα : F α = 0) (hunit : IsUnit (fderiv ℝ F α))
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ M > 0,
      ∀ x ∈ Metric.ball α δ,
        let dF₀ := fderiv ℝ F x
        let y := x - dF₀.inverse (F x)
        let dF₁ := fderiv ℝ F y
        y ∈ Metric.ball α r ∧
          ThreePointAdmissible F x ∧
          ‖dF₀.inverse‖ ≤ M ∧
          ‖(dF₀ + dF₁).inverse‖ ≤ M ∧
          ‖((3 : ℝ) • dF₁ - dF₀).inverse‖ ≤ M := by
  have hFα : ContDiffAt ℝ 2 F α :=
    hF.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hd_cont : ContinuousAt (fderiv ℝ F) α :=
    (hFα.fderiv_right (m := 1) le_rfl).continuousAt
  have hF_cont : ContinuousAt F α := hFα.continuousAt
  set A := (fderiv ℝ F α).inverse
  have hA_inv : A.IsInvertible := (isUnit_iff_isInvertible.mp hunit).inverse
  have hA_norm_pos : 0 < ‖A‖ + 1 := by positivity
  let ε : ℝ := 1 / (8 * (‖A‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hball_d⟩ := Metric.continuousAt_iff.mp hd_cont ε hε
  let δ₂ : ℝ := min (min δ₁ r) (r / 2)
  have hδ₂ : 0 < δ₂ := lt_min (lt_min hδ₁ hr) (half_pos hr)
  have hF_lim : Tendsto F (𝓝 α) (𝓝 0) := by
    rw [← hα]
    exact hF_cont.tendsto
  obtain ⟨δ₃, hδ₃, hball_F⟩ := Metric.eventually_nhds_iff.mp
    (hF_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₂ / (4 * (‖A‖ + 1)))))
  let δ : ℝ := min (δ₂ / 2) δ₃
  have hδ : 0 < δ := lt_min (half_pos hδ₂) hδ₃
  have hδr : δ ≤ r := by
    have h1 : δ ≤ δ₂ / 2 := min_le_left _ _
    have h2 : δ₂ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, hδ, hδr, 4 * (‖A‖ + 1), by positivity, fun x hx ↦ ?_⟩
  have hx_half : dist x α < δ₂ / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
  have hx_δ₃ : dist x α < δ₃ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
  have hx_δ₂ : dist x α < δ₂ := by linarith
  have hx_δ₁ : dist x α < δ₁ := lt_of_lt_of_le hx_δ₂ ((min_le_left _ _).trans (min_le_left _ _))
  have hperturb : ∀ (L₀ L : E →L[ℝ] E),
      IsUnit L₀ → ‖L₀.inverse.comp L - 1‖ ≤ 1 / 4 →
        IsUnit L ∧ ‖L.inverse‖ ≤ 2 * ‖L₀.inverse‖ := by
    intro L₀ L hL₀ hT_le
    set B := L₀.inverse
    set T : E →L[ℝ] E := B.comp L - 1
    have h1T : (1 : E →L[ℝ] E) + T = B.comp L := by simp [T]
    have hunit_1T : IsUnit ((1 : E →L[ℝ] E) + T) :=
      isUnit_one_add_of_norm_lt_one (by linarith)
    set U : E →L[ℝ] E := ((1 : E →L[ℝ] E) + T).inverse
    have h1TU : ((1 : E →L[ℝ] E) + T).comp U = ContinuousLinearMap.id ℝ E :=
      (isUnit_iff_isInvertible.mp hunit_1T).self_comp_inverse
    have hU1T : U.comp ((1 : E →L[ℝ] E) + T) = ContinuousLinearMap.id ℝ E :=
      (isUnit_iff_isInvertible.mp hunit_1T).inverse_comp_self
    have hL_eq : L = L₀.comp ((1 : E →L[ℝ] E) + T) := by
      ext v
      rw [h1T]
      simp only [ContinuousLinearMap.comp_apply, B]
      exact ((isUnit_iff_isInvertible.mp hL₀).self_apply_inverse (L v)).symm
    have hright : L.comp (U.comp B) = ContinuousLinearMap.id ℝ E := by
      rw [hL_eq, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc ((1 : E →L[ℝ] E) + T),
        h1TU, ContinuousLinearMap.id_comp]
      exact (isUnit_iff_isInvertible.mp hL₀).self_comp_inverse
    have hleft : (U.comp B).comp L = ContinuousLinearMap.id ℝ E := by
      rw [ContinuousLinearMap.comp_assoc, ← h1T, hU1T]
    have hunit_L : IsUnit L :=
      isUnit_iff_isInvertible.mpr (.of_inverse hright hleft)
    have hinv_L : L.inverse = U.comp B :=
      ContinuousLinearMap.inverse_eq hright hleft
    have hnorm_L : ‖L.inverse‖ ≤ 2 * ‖B‖ := by
      rw [hinv_L]
      calc
        ‖U.comp B‖ ≤ ‖U‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * ‖B‖ := mul_le_mul_of_nonneg_right
            (norm_inverse_one_add_le (by linarith)) (norm_nonneg _)
    exact ⟨hunit_L, hnorm_L⟩
  have hclose : ∀ z : E, dist z α < δ₁ →
      IsUnit (fderiv ℝ F z) ∧ ‖(fderiv ℝ F z).inverse‖ ≤ 2 * ‖A‖ ∧
        ‖A.comp (fderiv ℝ F z) - 1‖ ≤ 1 / 8 := by
    intro z hz
    have hdz : ‖fderiv ℝ F z - fderiv ℝ F α‖ < ε := by
      simpa [dist_eq_norm] using hball_d hz
    have hT_eq : A.comp (fderiv ℝ F z) - 1 = A.comp (fderiv ℝ F z - fderiv ℝ F α) := by
      ext v
      simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub, A]
      rw [(isUnit_iff_isInvertible.mp hunit).inverse_apply_self v]
    have hT_norm : ‖A.comp (fderiv ℝ F z) - 1‖ ≤ 1 / 8 := by
      rw [hT_eq]
      calc
        ‖A.comp (fderiv ℝ F z - fderiv ℝ F α)‖ ≤ ‖A‖ * ‖fderiv ℝ F z - fderiv ℝ F α‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ + 1) * ε := by
          gcongr
          linarith
        _ = 1 / 8 := by
          dsimp only [ε]
          field_simp [hA_norm_pos.ne']
    obtain ⟨hunit_z, hnorm_z⟩ := hperturb (fderiv ℝ F α) (fderiv ℝ F z) hunit (by linarith)
    exact ⟨hunit_z, hnorm_z, hT_norm⟩
  obtain ⟨hunit₀, hnorm₀, hT₀⟩ := hclose x hx_δ₁
  have hFx : ‖F x‖ < δ₂ / (4 * (‖A‖ + 1)) := by
    simpa [dist_zero_right] using hball_F hx_δ₃
  set y : E := x - (fderiv ℝ F x).inverse (F x)
  have hy_dist : dist y α < δ₂ := by
    have hstep_norm : ‖(fderiv ℝ F x).inverse (F x)‖ < δ₂ / 2 := by
      calc
        ‖(fderiv ℝ F x).inverse (F x)‖ ≤ ‖(fderiv ℝ F x).inverse‖ * ‖F x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * ‖A‖) * ‖F x‖ := mul_le_mul_of_nonneg_right hnorm₀ (norm_nonneg _)
        _ ≤ (2 * (‖A‖ + 1)) * ‖F x‖ := by gcongr; linarith
        _ < (2 * (‖A‖ + 1)) * (δ₂ / (4 * (‖A‖ + 1))) := by gcongr
        _ = δ₂ / 2 := by field_simp [hA_norm_pos.ne']; ring
    have hx_norm_half : ‖x - α‖ < δ₂ / 2 := by
      rwa [← dist_eq_norm]
    calc
      dist y α = ‖(x - α) - (fderiv ℝ F x).inverse (F x)‖ := by
        simp only [y, dist_eq_norm]
        abel_nf
      _ ≤ ‖x - α‖ + ‖(fderiv ℝ F x).inverse (F x)‖ := norm_sub_le _ _
      _ < δ₂ / 2 + δ₂ / 2 := add_lt_add hx_norm_half hstep_norm
      _ = δ₂ := add_halves δ₂
  have hy_r : y ∈ Metric.ball α r := by
    rw [Metric.mem_ball]
    have h1 : δ₂ ≤ r / 2 := min_le_right _ _
    linarith
  have hy_δ₁ : dist y α < δ₁ :=
    lt_of_lt_of_le hy_dist ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨_, _, hT₁⟩ := hclose y hy_δ₁
  set T₀ : E →L[ℝ] E := A.comp (fderiv ℝ F x) - 1
  set T₁ : E →L[ℝ] E := A.comp (fderiv ℝ F y) - 1
  set L₂ : E →L[ℝ] E := (2 : ℝ) • fderiv ℝ F α
  have hunit_L₂ : IsUnit L₂ := by
    refine isUnit_iff_isInvertible.mpr
      (.of_inverse (g := (2⁻¹ : ℝ) • A) ?_ ?_)
    · ext v
      simp only [L₂, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, A]
      rw [map_smul, (isUnit_iff_isInvertible.mp hunit).self_apply_inverse v]
      module
    · ext v
      simp only [L₂, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, A]
      rw [map_smul, (isUnit_iff_isInvertible.mp hunit).inverse_apply_self v]
      module
  have hinv_L₂ : L₂.inverse = (2⁻¹ : ℝ) • A := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext v
      simp only [L₂, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, A]
      rw [map_smul, (isUnit_iff_isInvertible.mp hunit).self_apply_inverse v]
      module
    · ext v
      simp only [L₂, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, A]
      rw [map_smul, (isUnit_iff_isInvertible.mp hunit).inverse_apply_self v]
      module
  have hlin_comb : ∀ (a b : ℝ), |a| + |b| ≤ 4 →
      a + b = 2 →
      IsUnit (a • fderiv ℝ F x + b • fderiv ℝ F y) ∧
        ‖(a • fderiv ℝ F x + b • fderiv ℝ F y).inverse‖ ≤ 4 * (‖A‖ + 1) := by
    intro a b hab hab2
    have hdiff_eq : L₂.inverse.comp (a • fderiv ℝ F x + b • fderiv ℝ F y) - 1 =
        (2⁻¹ : ℝ) • (a • T₀ + b • T₁) := by
      ext v
      rw [hinv_L₂]
      simp only [T₀, T₁, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, map_add, map_smul]
      have hv : v = (2⁻¹ : ℝ) • ((a + b) • v) := by
        rw [hab2]
        module
      conv_lhs => rhs; rw [hv]
      module
    have hnorm_diff : ‖L₂.inverse.comp (a • fderiv ℝ F x + b • fderiv ℝ F y) - 1‖ ≤ 1 / 4 := by
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have htri : ‖a • T₀ + b • T₁‖ ≤ |a| * ‖T₀‖ + |b| * ‖T₁‖ := by
        calc
          ‖a • T₀ + b • T₁‖ ≤ ‖a • T₀‖ + ‖b • T₁‖ := norm_add_le _ _
          _ = |a| * ‖T₀‖ + |b| * ‖T₁‖ := by simp [norm_smul, Real.norm_eq_abs]
      have hmul : |a| * ‖T₀‖ + |b| * ‖T₁‖ ≤ (|a| + |b|) * (1 / 8) := by
        nlinarith [abs_nonneg a, abs_nonneg b]
      linarith
    obtain ⟨hunit_comb, hnorm_comb⟩ :=
      hperturb L₂ (a • fderiv ℝ F x + b • fderiv ℝ F y) hunit_L₂ hnorm_diff
    refine ⟨hunit_comb, hnorm_comb.trans ?_⟩
    rw [hinv_L₂, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg A]
  have hsum_op : fderiv ℝ F x + fderiv ℝ F y =
      (1 : ℝ) • fderiv ℝ F x + (1 : ℝ) • fderiv ℝ F y := by simp
  have hdiff_op : (3 : ℝ) • fderiv ℝ F y - fderiv ℝ F x =
      (-1 : ℝ) • fderiv ℝ F x + (3 : ℝ) • fderiv ℝ F y := by
    ext v
    simp only [sub_apply, add_apply, smul_apply]
    module
  obtain ⟨hunit_sum, hnorm_sum⟩ := hlin_comb 1 1 (by norm_num) (by norm_num)
  obtain ⟨hunit_diff, hnorm_diff⟩ := hlin_comb (-1) 3 (by norm_num) (by norm_num)
  rw [← hsum_op] at hunit_sum hnorm_sum
  rw [← hdiff_op] at hunit_diff hnorm_diff
  refine ⟨hy_r, ⟨hunit₀, hunit_sum, hunit_diff⟩, ?_, hnorm_sum, hnorm_diff⟩
  linarith [norm_nonneg A]

end NeumannAndAdmissibility

end Papers.arxiv_2601_15323
