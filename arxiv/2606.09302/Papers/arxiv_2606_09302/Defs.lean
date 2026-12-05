module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Parameter Spaces, Loewner Order, and Transformed Operators

Core definitions and algebraic API for `arXiv:2606.09302v2` (`body.tex`, Section 2.1, Definition 1,
and Section 3.2.2): the quadratic Loewner preorder on real matrices, admissible dynamics parameters
`Γ₁`, admissible cost parameters `Γ₂`, combined LQG coefficients `Γ = Γ₁ × Γ₂`, and the
transformed ("tilde") cost and conjugate-drift operators.

## Main declarations

* `Papers.arxiv_2606_09302.LoewnerGE`: quadratic Loewner preorder `A ⪰ B` on square real
  matrices, with `loewnerGE_zero_iff_posSemidef_of_isSymm`, `loewnerGE_iff_le_of_isSymm`, and
  `posDef_of_isSymm_of_loewnerGE_smul_one`.
* `Papers.arxiv_2606_09302.LQGDynamics`, `Papers.arxiv_2606_09302.admissibleDynamicsSet`,
  `Papers.arxiv_2606_09302.LQGDynamics.noiseDiff`: admissible dynamics parameters `Γ₁`.
* `Papers.arxiv_2606_09302.LQGCost`, `Papers.arxiv_2606_09302.admissibleCostSet`:
  admissible cost parameters `Γ₂` with `Zero`, `Add`, and `SMul ℝ` structure.
* `Papers.arxiv_2606_09302.LQGCoefficients`,
  `Papers.arxiv_2606_09302.admissibleParamSet`: product parameter space `Γ = Γ₁ × Γ₂`.
* `Papers.arxiv_2606_09302.LQGCoefficients.tildeOp`, `LQGCoefficients.tildeQ`,
  `LQGCoefficients.tildeQT`, `LQGCoefficients.tildeQBar`, `LQGCoefficients.tildeQTBar`,
  `LQGCoefficients.conjDrift`: transformed quantities `η̃ = R⁻¹ * Bᵀ * η` and conjugate drift
  `𝒜 = R⁻¹ * Bᵀ * Aᵀ * (Bᵀ)⁻¹ * R`, with positive-scaling invariance.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 2 notation: `LoewnerGE`, `loewnerGE_def`, `loewnerGE_iff`,
  `loewnerGE_refl`, `LoewnerGE.trans`, `LoewnerGE.add`, `LoewnerGE.smul_of_nonneg`,
  `loewnerGE_zero_iff_posSemidef_of_isSymm`, `loewnerGE_iff_le_of_isSymm`,
  `posDef_of_isSymm_of_loewnerGE_smul_one`.
* Section 2.1, Definition 1 and Definition 2 (`2ν = σ σᵀ`): `LQGDynamics`,
  `admissibleDynamicsSet`, `LQGDynamics.isUnit_B`, `LQGDynamics.isUnit_B_transpose`,
  `LQGDynamics.noiseDiff`, `LQGDynamics.two_smul_noiseDiff`, `LQGCost`, `admissibleCostSet`,
  `LQGCost.isUnit_R`, `smul_mem_admissibleCostSet`, `LQGCoefficients`, `LQGCoefficients.equivProd`,
  `admissibleParamSet`.
* Section 3.2.2: `LQGCoefficients.tildeOp`,
  `LQGCoefficients.tildeQ`, `LQGCoefficients.tildeQT`, `LQGCoefficients.tildeQBar`,
  `LQGCoefficients.tildeQTBar`, `LQGCoefficients.conjDrift`, scaling invariance lemmas, and
  `LQGCoefficients.conjDrift_of_A_eq_smul_one`.
-/

@[expose] public section

namespace Papers.arxiv_2606_09302

open Matrix
open scoped MatrixOrder

/-! ### 1. Quadratic Loewner preorder on square real matrices -/

/-- Quadratic Loewner preorder `A ⪰ B` on `Matrix (Fin n) (Fin n) ℝ`, defined by
`xᵀ B x ≤ xᵀ A x` for all `x : Fin n → ℝ` without requiring symmetry of `A - B`. -/
def LoewnerGE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)

/-- Definitional expansion of `LoewnerGE`. -/
theorem loewnerGE_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    LoewnerGE A B = ∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := rfl

/-- Pointwise quadratic-form characterization of `LoewnerGE`. -/
@[simp, grind =]
theorem loewnerGE_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} :
    LoewnerGE A B ↔ ∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := Iff.rfl

/-- Reflexivity of `LoewnerGE`. -/
theorem loewnerGE_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : LoewnerGE A A := fun _ ↦ le_rfl

/-- Transitivity of `LoewnerGE`. -/
theorem LoewnerGE.trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hAB : LoewnerGE A B) (hBC : LoewnerGE B C) : LoewnerGE A C := fun x ↦ (hBC x).trans (hAB x)

/-- Pointwise addition preserves `LoewnerGE`. -/
theorem LoewnerGE.add {n : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : LoewnerGE A₁ B₁) (h₂ : LoewnerGE A₂ B₂) : LoewnerGE (A₁ + A₂) (B₁ + B₂) := fun x ↦ by
  simp only [add_mulVec, dotProduct_add]
  exact add_le_add (h₁ x) (h₂ x)

/-- Nonnegative real scalar multiplication preserves `LoewnerGE`. -/
theorem LoewnerGE.smul_of_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hAB : LoewnerGE A B) : LoewnerGE (c • A) (c • B) := fun x ↦ by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hAB x) hc

/-- For a symmetric real matrix `A`, `LoewnerGE A 0` is equivalent to `A.PosSemidef`. -/
theorem loewnerGE_zero_iff_posSemidef_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : LoewnerGE A 0 ↔ A.PosSemidef := by
  rw [loewnerGE_iff, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp [hA]

/-- For matrices whose difference `A - B` is symmetric, `LoewnerGE A B` agrees with the Mathlib
Loewner order `B ≤ A`. -/
theorem loewnerGE_iff_le_of_isSymm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : (A - B).IsSymm) : LoewnerGE A B ↔ B ≤ A := by
  rw [Matrix.le_iff, ← loewnerGE_zero_iff_posSemidef_of_isSymm hAB, loewnerGE_iff, loewnerGE_iff]
  simp [sub_mulVec, dotProduct_sub]

/-- If a symmetric real matrix `A` dominates `ε • 1` in `LoewnerGE` for `0 < ε`, then `A` is
strictly positive definite. -/
theorem posDef_of_isSymm_of_loewnerGE_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hA : A.IsSymm) (hε : 0 < ε) (hge : LoewnerGE A (ε • 1)) : A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine ⟨hA, fun x hx ↦ ?_⟩
  have hpos : 0 < x ⬝ᵥ ((ε • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) := by
    simpa using (PosDef.one.smul hε).dotProduct_mulVec_pos hx
  simpa using hpos.trans_le (hge x)

/-! ### 2. Admissible LQG dynamics and cost parameter spaces (Definition 1) -/

/-- Environment dynamics tuple `(A, B, σ)` for an `n`-dimensional LQG mean field game. -/
@[ext]
structure LQGDynamics (n : ℕ) where
  /-- State drift matrix `A ∈ ℝ^{n×n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control actuation matrix `B ∈ ℝ^{n×n}`. -/
  B : Matrix (Fin n) (Fin n) ℝ
  /-- Diffusion volatility matrix `σ ∈ ℝ^{n×n}`. -/
  σ : Matrix (Fin n) (Fin n) ℝ

/-- The set `Γ₁` of admissible dynamics parameters `(A, B, σ)` with invertible actuation `B`. -/
def admissibleDynamicsSet (n : ℕ) : Set (LQGDynamics n) := {γ₁ | γ₁.B.det ≠ 0}

/-- Definitional expansion of `admissibleDynamicsSet`. -/
theorem admissibleDynamicsSet_def (n : ℕ) : admissibleDynamicsSet n = {γ₁ | γ₁.B.det ≠ 0} := rfl

@[simp, grind =]
theorem mem_admissibleDynamicsSet_iff {n : ℕ} {γ₁ : LQGDynamics n} :
    γ₁ ∈ admissibleDynamicsSet n ↔ γ₁.B.det ≠ 0 := Iff.rfl

/-- For `γ₁ ∈ admissibleDynamicsSet n`, the actuation matrix `γ₁.B` is a unit. -/
theorem LQGDynamics.isUnit_B {n : ℕ} {γ₁ : LQGDynamics n} (hγ₁ : γ₁ ∈ admissibleDynamicsSet n) :
    IsUnit γ₁.B := (Matrix.isUnit_iff_isUnit_det _).mpr hγ₁.isUnit

/-- For `γ₁ ∈ admissibleDynamicsSet n`, the transposed actuation matrix `γ₁.Bᵀ` is a unit. -/
theorem LQGDynamics.isUnit_B_transpose {n : ℕ} {γ₁ : LQGDynamics n}
    (hγ₁ : γ₁ ∈ admissibleDynamicsSet n) : IsUnit γ₁.Bᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact hγ₁.isUnit)

/-- Half-covariance diffusion matrix `ν = (1 / 2) • (σ * σᵀ)` associated to `γ₁ : LQGDynamics n`. -/
noncomputable def LQGDynamics.noiseDiff {n : ℕ} (γ₁ : LQGDynamics n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (γ₁.σ * γ₁.σᵀ)

/-- Definitional expansion of `LQGDynamics.noiseDiff`. -/
theorem LQGDynamics.noiseDiff_def {n : ℕ} (γ₁ : LQGDynamics n) :
    γ₁.noiseDiff = (1 / 2 : ℝ) • (γ₁.σ * γ₁.σᵀ) := rfl

/-- Doubling `γ₁.noiseDiff` recovers `γ₁.σ * γ₁.σᵀ`. -/
@[simp, grind =]
theorem LQGDynamics.two_smul_noiseDiff {n : ℕ} (γ₁ : LQGDynamics n) :
    (2 : ℝ) • γ₁.noiseDiff = γ₁.σ * γ₁.σᵀ := by
  rw [LQGDynamics.noiseDiff_def, smul_smul]
  norm_num

/-- Positive semidefiniteness of `2 • γ₁.noiseDiff = σ * σᵀ`. -/
theorem LQGDynamics.posSemidef_two_smul_noiseDiff {n : ℕ} (γ₁ : LQGDynamics n) :
    ((2 : ℝ) • γ₁.noiseDiff).PosSemidef := by
  rw [two_smul_noiseDiff, ← conjTranspose_eq_transpose_of_trivial]
  simpa using (PosSemidef.one (n := Fin n) (R := ℝ)).mul_mul_conjTranspose_same γ₁.σ

/-- Cost matrix tuple `(R, Q, QT, QBar, QTBar)` for an `n`-dimensional LQG mean field game. -/
@[ext]
structure LQGCost (n : ℕ) where
  /-- Running quadratic control weight matrix `R ∈ ℝ^{n×n}`. -/
  R : Matrix (Fin n) (Fin n) ℝ
  /-- Running quadratic state weight matrix `Q ∈ ℝ^{n×n}`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Terminal quadratic state weight matrix `Q_T ∈ ℝ^{n×n}`. -/
  QT : Matrix (Fin n) (Fin n) ℝ
  /-- Running mean-field interaction matrix `Q̄ ∈ ℝ^{n×n}`. -/
  QBar : Matrix (Fin n) (Fin n) ℝ
  /-- Terminal mean-field interaction matrix `Q̄_T ∈ ℝ^{n×n}`. -/
  QTBar : Matrix (Fin n) (Fin n) ℝ

/-- Componentwise zero cost tuple. -/
instance instZeroLQGCost {n : ℕ} : Zero (LQGCost n) where zero := ⟨0, 0, 0, 0, 0⟩
/-- Componentwise addition of cost tuples. -/
instance instAddLQGCost {n : ℕ} : Add (LQGCost n) where
  add x y := ⟨x.R + y.R, x.Q + y.Q, x.QT + y.QT, x.QBar + y.QBar, x.QTBar + y.QTBar⟩
/-- Componentwise real scalar multiplication of cost tuples. -/
instance instSMulRealLQGCost {n : ℕ} : SMul ℝ (LQGCost n) where
  smul c x := ⟨c • x.R, c • x.Q, c • x.QT, c • x.QBar, c • x.QTBar⟩

@[simp, grind =] theorem LQGCost.zero_R (n : ℕ) : (0 : LQGCost n).R = 0 := rfl
@[simp, grind =] theorem LQGCost.zero_Q (n : ℕ) : (0 : LQGCost n).Q = 0 := rfl
@[simp, grind =] theorem LQGCost.zero_QT (n : ℕ) : (0 : LQGCost n).QT = 0 := rfl
@[simp, grind =] theorem LQGCost.zero_QBar (n : ℕ) : (0 : LQGCost n).QBar = 0 := rfl
@[simp, grind =] theorem LQGCost.zero_QTBar (n : ℕ) : (0 : LQGCost n).QTBar = 0 := rfl
@[simp, grind =] theorem LQGCost.add_R {n : ℕ} (x y : LQGCost n) : (x + y).R = x.R + y.R := rfl
@[simp, grind =] theorem LQGCost.add_Q {n : ℕ} (x y : LQGCost n) : (x + y).Q = x.Q + y.Q := rfl
@[simp, grind =] theorem LQGCost.add_QT {n : ℕ} (x y : LQGCost n) : (x + y).QT = x.QT + y.QT := rfl
@[simp, grind =]
theorem LQGCost.add_QBar {n : ℕ} (x y : LQGCost n) : (x + y).QBar = x.QBar + y.QBar := rfl
@[simp, grind =]
theorem LQGCost.add_QTBar {n : ℕ} (x y : LQGCost n) : (x + y).QTBar = x.QTBar + y.QTBar := rfl
@[simp, grind =] theorem LQGCost.smul_R {n : ℕ} (c : ℝ) (x : LQGCost n) : (c • x).R = c • x.R := rfl
@[simp, grind =] theorem LQGCost.smul_Q {n : ℕ} (c : ℝ) (x : LQGCost n) : (c • x).Q = c • x.Q := rfl
@[simp, grind =]
theorem LQGCost.smul_QT {n : ℕ} (c : ℝ) (x : LQGCost n) : (c • x).QT = c • x.QT := rfl
@[simp, grind =]
theorem LQGCost.smul_QBar {n : ℕ} (c : ℝ) (x : LQGCost n) : (c • x).QBar = c • x.QBar := rfl
@[simp, grind =]
theorem LQGCost.smul_QTBar {n : ℕ} (c : ℝ) (x : LQGCost n) : (c • x).QTBar = c • x.QTBar := rfl

/-- The set `Γ₂` of admissible cost tuples with `R` positive definite and `Q, QT, QBar, QTBar`
positive semidefinite. -/
def admissibleCostSet (n : ℕ) : Set (LQGCost n) :=
  {γ₂ | γ₂.R.PosDef ∧ γ₂.Q.PosSemidef ∧ γ₂.QT.PosSemidef ∧ γ₂.QBar.PosSemidef ∧
    γ₂.QTBar.PosSemidef}

/-- Definitional expansion of `admissibleCostSet`. -/
theorem admissibleCostSet_def (n : ℕ) :
    admissibleCostSet n = {γ₂ | γ₂.R.PosDef ∧ γ₂.Q.PosSemidef ∧ γ₂.QT.PosSemidef ∧
      γ₂.QBar.PosSemidef ∧ γ₂.QTBar.PosSemidef} := rfl

@[simp, grind =]
theorem mem_admissibleCostSet_iff {n : ℕ} {γ₂ : LQGCost n} :
    γ₂ ∈ admissibleCostSet n ↔ γ₂.R.PosDef ∧ γ₂.Q.PosSemidef ∧ γ₂.QT.PosSemidef ∧
      γ₂.QBar.PosSemidef ∧ γ₂.QTBar.PosSemidef := Iff.rfl

/-- For `γ₂ ∈ admissibleCostSet n`, the positive-definite control weight `γ₂.R` is invertible. -/
theorem LQGCost.isUnit_R {n : ℕ} {γ₂ : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n) :
    IsUnit γ₂.R := hγ₂.1.isUnit

/-- Positive scalar multiples preserve `admissibleCostSet`. -/
theorem smul_mem_admissibleCostSet {n : ℕ} {γ₂ : LQGCost n} (hγ₂ : γ₂ ∈ admissibleCostSet n)
    {c : ℝ} (hc : 0 < c) : c • γ₂ ∈ admissibleCostSet n :=
  ⟨hγ₂.1.smul hc, hγ₂.2.1.smul hc.le, hγ₂.2.2.1.smul hc.le, hγ₂.2.2.2.1.smul hc.le,
    hγ₂.2.2.2.2.smul hc.le⟩

/-- Combined environment parameter pair `γ = (dyn, cost)` for an `n`-dimensional LQG MFG. -/
@[ext]
structure LQGCoefficients (n : ℕ) where
  /-- Dynamics component `γ₁ ∈ (ℝ^{n×n})³`. -/
  dyn : LQGDynamics n
  /-- Cost component `γ₂ ∈ (ℝ^{n×n})⁵`. -/
  cost : LQGCost n

/-- Canonical equivalence between `LQGCoefficients n` and `LQGDynamics n × LQGCost n`. -/
def LQGCoefficients.equivProd (n : ℕ) : LQGCoefficients n ≃ LQGDynamics n × LQGCost n where
  toFun γ := (γ.dyn, γ.cost)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `LQGCoefficients.equivProd`. -/
theorem LQGCoefficients.equivProd_def (n : ℕ) :
    LQGCoefficients.equivProd n =
      { toFun := fun γ ↦ (γ.dyn, γ.cost), invFun := fun p ↦ ⟨p.1, p.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem LQGCoefficients.equivProd_apply {n : ℕ} (γ : LQGCoefficients n) :
    LQGCoefficients.equivProd n γ = (γ.dyn, γ.cost) := rfl

@[simp, grind =]
theorem LQGCoefficients.equivProd_symm_apply {n : ℕ} (p : LQGDynamics n × LQGCost n) :
    (LQGCoefficients.equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- The set `Γ = Γ₁ × Γ₂` of admissible LQG mean field game parameter pairs. -/
def admissibleParamSet (n : ℕ) : Set (LQGCoefficients n) :=
  {γ | γ.dyn ∈ admissibleDynamicsSet n ∧ γ.cost ∈ admissibleCostSet n}

/-- Definitional expansion of `admissibleParamSet`. -/
theorem admissibleParamSet_def (n : ℕ) :
    admissibleParamSet n = {γ | γ.dyn ∈ admissibleDynamicsSet n ∧ γ.cost ∈ admissibleCostSet n} :=
  rfl

@[simp, grind =]
theorem mem_admissibleParamSet_iff {n : ℕ} {γ : LQGCoefficients n} :
    γ ∈ admissibleParamSet n ↔ γ.dyn ∈ admissibleDynamicsSet n ∧ γ.cost ∈ admissibleCostSet n :=
  Iff.rfl

/-! ### 3. Transformed ("tilde") operators and conjugate drift -/

/-- Feedback prefactor `R⁻¹ * Bᵀ` governing optimal control gains. -/
noncomputable def LQGCoefficients.tildeOp {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.cost.R⁻¹ * γ.dyn.Bᵀ

/-- Transformed running state cost `Q̃ = R⁻¹ * Bᵀ * Q`. -/
noncomputable def LQGCoefficients.tildeQ {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.tildeOp * γ.cost.Q

/-- Transformed terminal state cost `Q̃_T = R⁻¹ * Bᵀ * Q_T`. -/
noncomputable def LQGCoefficients.tildeQT {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.tildeOp * γ.cost.QT

/-- Transformed running mean-field cost `Q̃̄ = R⁻¹ * Bᵀ * Q̄`. -/
noncomputable def LQGCoefficients.tildeQBar {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.tildeOp * γ.cost.QBar

/-- Transformed terminal mean-field cost `Q̃̄_T = R⁻¹ * Bᵀ * Q̄_T`. -/
noncomputable def LQGCoefficients.tildeQTBar {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.tildeOp * γ.cost.QTBar

/-- Conjugate drift matrix `𝒜 = R⁻¹ * Bᵀ * Aᵀ * (Bᵀ)⁻¹ * R`. -/
noncomputable def LQGCoefficients.conjDrift {n : ℕ} (γ : LQGCoefficients n) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * γ.cost.R

/-- Definitional expansion of `LQGCoefficients.tildeOp`. -/
theorem LQGCoefficients.tildeOp_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.tildeOp = γ.cost.R⁻¹ * γ.dyn.Bᵀ := rfl
/-- Definitional expansion of `LQGCoefficients.tildeQ`. -/
theorem LQGCoefficients.tildeQ_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.tildeQ = γ.tildeOp * γ.cost.Q := rfl
/-- Definitional expansion of `LQGCoefficients.tildeQT`. -/
theorem LQGCoefficients.tildeQT_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.tildeQT = γ.tildeOp * γ.cost.QT := rfl
/-- Definitional expansion of `LQGCoefficients.tildeQBar`. -/
theorem LQGCoefficients.tildeQBar_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.tildeQBar = γ.tildeOp * γ.cost.QBar := rfl
/-- Definitional expansion of `LQGCoefficients.tildeQTBar`. -/
theorem LQGCoefficients.tildeQTBar_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.tildeQTBar = γ.tildeOp * γ.cost.QTBar := rfl
/-- Definitional expansion of `LQGCoefficients.conjDrift`. -/
theorem LQGCoefficients.conjDrift_def {n : ℕ} (γ : LQGCoefficients n) :
    γ.conjDrift = γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * γ.cost.R := rfl

private lemma nonsing_inv_smul_real {n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hM]
  · have hdet_cM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun h ↦ hM (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet_cM, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

@[simp]
theorem LQGCoefficients.tildeOp_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ} (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).tildeOp = c⁻¹ • γ.tildeOp := by
  rw [tildeOp_def, tildeOp_def, LQGCost.smul_R, nonsing_inv_smul_real hc, Matrix.smul_mul]

@[simp]
theorem LQGCoefficients.tildeQ_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ} (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).tildeQ = γ.tildeQ := by
  rw [tildeQ_def, tildeOp_smul_cost γ hc, LQGCost.smul_Q, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ← tildeQ_def]

@[simp]
theorem LQGCoefficients.tildeQT_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ} (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).tildeQT = γ.tildeQT := by
  rw [tildeQT_def, tildeOp_smul_cost γ hc, LQGCost.smul_QT, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ← tildeQT_def]

@[simp]
theorem LQGCoefficients.tildeQBar_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ} (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).tildeQBar = γ.tildeQBar := by
  rw [tildeQBar_def, tildeOp_smul_cost γ hc, LQGCost.smul_QBar, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ← tildeQBar_def]

@[simp]
theorem LQGCoefficients.tildeQTBar_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ}
    (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).tildeQTBar = γ.tildeQTBar := by
  rw [tildeQTBar_def, tildeOp_smul_cost γ hc, LQGCost.smul_QTBar, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ← tildeQTBar_def]

@[simp]
theorem LQGCoefficients.conjDrift_smul_cost {n : ℕ} (γ : LQGCoefficients n) {c : ℝ} (hc : c ≠ 0) :
    (⟨γ.dyn, c • γ.cost⟩ : LQGCoefficients n).conjDrift = γ.conjDrift := by
  rw [conjDrift_def, LQGCost.smul_R, nonsing_inv_smul_real hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    conjDrift_def]

/-- When `γ.dyn.A = c • 1` and `γ ∈ admissibleParamSet n`, `γ.conjDrift = c • 1`. -/
theorem LQGCoefficients.conjDrift_of_A_eq_smul_one {n : ℕ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {c : ℝ} (hA : γ.dyn.A = c • 1) :
    γ.conjDrift = c • 1 := by
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1)
  have hR := (Matrix.isUnit_iff_isUnit_det _).mp (γ.cost.isUnit_R hγ.2)
  rw [conjDrift_def, hA, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc γ.cost.R⁻¹,
    Matrix.mul_nonsing_inv _ hB, Matrix.mul_one, Matrix.nonsing_inv_mul _ hR]

end Papers.arxiv_2606_09302
