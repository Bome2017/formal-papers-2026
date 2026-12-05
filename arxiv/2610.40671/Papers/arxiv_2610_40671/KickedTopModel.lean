module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atushi Tanaka, Taksu Cheon, "Which
   Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671 (v1),
   https://arxiv.org/abs/2610.40671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrable Classical Kicked Top Model and Action Variable

Formalizes Section II of Atushi Tanaka and Taksu Cheon, *"Which Adiabatic Cycles Alter an Action
Variable?"* (`arXiv:2610.40671v1`), under standard Lean axioms:

* **Discrete-time Floquet map (`kickedTopStep`, `kickedTopOrbit`, Eq. (1))**: linear rotation
  dynamics `S'' = R *ᵥ S'` on `Fin 3 → ℝ` for `R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` and its
  `k`-step iterates `(R ^ k) *ᵥ S`.
* **Orthonormal frame representation (`rodriguesFrameFormula`, `rodriguesFrameFormula_indep`,
  Eq. (2))**:
  for any unit axis `n`, any unit vector `n₁` orthogonal to `n`, and `n₂ = n ⨯₃ n₁`,
  `Matrix.rodrigues n θ` equals `(Matrix.of ![n₁, n₂, n])ᵀ * Matrix.rotZ θ * Matrix.of ![n₁, n₂,
  n]`,
  independently of the choice of `n₁`.
* **Conservation laws (`spinNormSq`, `actionVar`, Eq. (3))**: exact invariance of `S ⬝ᵥ S` under
  every `SO(3)` step and exact invariance of the axial spin projection `I(n) = n ⬝ᵥ S` under
  `Matrix.rodrigues n θ` and all its iterates.
* **Functional independence and invariant circle fibers (`torusCircleParam`)**: linear independence
  of the Euclidean gradients `n` and `2 • S` whenever `|actionVar n S| < spinNorm S`, explicit
  circle parameterization of `{S | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀}` with rigid angle shift
  `φ ↦ φ + θ` under `kickedTopStep (Matrix.rodrigues n θ)`, polar collapse at `I₀ = ±r`, and
  emptiness for `|I₀| > r`.
* **Identity-matrix degeneracy (`kickedTopStep_one_conserves_all`,
  `rodrigues_zero_eq_one_all_axes`, `exists_distinct_unit_axes_rodrigues_eq_one`)**: at `R = 1`,
  every observable on phase space is
  conserved and every unit vector generates `R = 1` at angle `0`, so no unique rotation axis or
  action variable is selected.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_40671

/-! ### 1. Linear Floquet map and squared spin conservation -/

/-- One-step discrete-time classical kicked-top map `S ↦ R *ᵥ S` on `ℝ³`. -/
def kickedTopStep (R : Matrix (Fin 3) (Fin 3) ℝ) (S : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R *ᵥ S

/-- Unapplied form of `kickedTopStep`. -/
theorem kickedTopStep_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    kickedTopStep R = fun S ↦ R *ᵥ S := by
  rfl

/-- Simp evaluation of `kickedTopStep`. -/
@[simp]
theorem kickedTopStep_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (S : Fin 3 → ℝ) :
    kickedTopStep R S = R *ᵥ S := by
  rfl

/-- Composition of two kicked-top steps corresponds to matrix multiplication. -/
theorem kickedTopStep_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (S : Fin 3 → ℝ) :
    kickedTopStep (R₁ * R₂) S = kickedTopStep R₁ (kickedTopStep R₂ S) := by
  simp only [kickedTopStep_apply, Matrix.mulVec_mulVec]

/-- The `k`-step discrete-time orbit `S ↦ (R ^ k) *ᵥ S` of the kicked top. -/
def kickedTopOrbit (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) (S : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (R ^ k) *ᵥ S

/-- Unapplied form of `kickedTopOrbit`. -/
theorem kickedTopOrbit_def (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    kickedTopOrbit R k = fun S ↦ (R ^ k) *ᵥ S := by
  rfl

/-- Simp evaluation of `kickedTopOrbit`. -/
@[simp]
theorem kickedTopOrbit_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) (S : Fin 3 → ℝ) :
    kickedTopOrbit R k S = (R ^ k) *ᵥ S := by
  rfl

/-- Zero steps of `kickedTopOrbit` leave the spin vector unchanged. -/
theorem kickedTopOrbit_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (S : Fin 3 → ℝ) :
    kickedTopOrbit R 0 S = S := by
  simp

/-- One step of `kickedTopOrbit` coincides with `kickedTopStep`. -/
theorem kickedTopOrbit_one (R : Matrix (Fin 3) (Fin 3) ℝ) (S : Fin 3 → ℝ) :
    kickedTopOrbit R 1 S = kickedTopStep R S := by
  simp

/-- Recurrence relation `kickedTopOrbit R (k + 1) S = kickedTopStep R (kickedTopOrbit R k S)`. -/
theorem kickedTopOrbit_succ (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) (S : Fin 3 → ℝ) :
    kickedTopOrbit R (k + 1) S = kickedTopStep R (kickedTopOrbit R k S) := by
  simp only [kickedTopOrbit_apply, kickedTopStep_apply, pow_succ', Matrix.mulVec_mulVec]

/-- `kickedTopOrbit R k` equals the `k`-fold function iterate `(kickedTopStep R)^[k]`. -/
theorem kickedTopOrbit_eq_iterate (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) (S : Fin 3 → ℝ) :
    kickedTopOrbit R k S = (kickedTopStep R)^[k] S := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, kickedTopOrbit_succ]

/-- Squared Euclidean magnitude `S ⬝ᵥ S` of the classical angular momentum vector `S`. -/
def spinNormSq (S : Fin 3 → ℝ) : ℝ :=
  S ⬝ᵥ S

/-- Unapplied form of `spinNormSq`. -/
theorem spinNormSq_def : spinNormSq = fun S : Fin 3 → ℝ ↦ S ⬝ᵥ S := by
  rfl

/-- Simp evaluation of `spinNormSq`. -/
@[simp]
theorem spinNormSq_apply (S : Fin 3 → ℝ) : spinNormSq S = S ⬝ᵥ S := by
  rfl

/-- Euclidean magnitude `√(S ⬝ᵥ S)` of a vector `S : Fin 3 → ℝ`. -/
noncomputable def spinNorm (S : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (S ⬝ᵥ S)

/-- Unapplied form of `spinNorm`. -/
theorem spinNorm_def : spinNorm = fun S : Fin 3 → ℝ ↦ Real.sqrt (S ⬝ᵥ S) := by
  rfl

/-- Simp evaluation of `spinNorm`. -/
@[simp]
theorem spinNorm_apply (S : Fin 3 → ℝ) : spinNorm S = Real.sqrt (S ⬝ᵥ S) := by
  rfl

/-- `spinNormSq S` is nonnegative for every `S : Fin 3 → ℝ`. -/
theorem spinNormSq_nonneg (S : Fin 3 → ℝ) : 0 ≤ spinNormSq S := by
  simp only [spinNormSq_apply, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (S 0), sq_nonneg (S 1), sq_nonneg (S 2)]

/-- `spinNormSq S = 0` holds if and only if `S = 0`. -/
theorem spinNormSq_eq_zero_iff (S : Fin 3 → ℝ) : spinNormSq S = 0 ↔ S = 0 := by
  simp only [spinNormSq_apply, dotProduct, Fin.sum_univ_three]
  constructor
  · intro h
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (S 0), sq_nonneg (S 1), sq_nonneg (S 2)]
  · rintro rfl
    simp

/-- `spinNorm S` is nonnegative for every `S : Fin 3 → ℝ`. -/
theorem spinNorm_nonneg (S : Fin 3 → ℝ) : 0 ≤ spinNorm S :=
  Real.sqrt_nonneg _

/-- Squaring `spinNorm S` recovers `spinNormSq S`. -/
theorem spinNorm_sq (S : Fin 3 → ℝ) : spinNorm S ^ 2 = spinNormSq S := by
  simp only [spinNorm_apply, spinNormSq_apply]
  exact Real.sq_sqrt (spinNormSq_nonneg S)

/-- Every rotation matrix `R ∈ SO(3)` conserves the squared spin magnitude `S ⬝ᵥ S`. -/
theorem spinNormSq_kickedTopStep {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (S : Fin 3 → ℝ) :
    spinNormSq (kickedTopStep R S) = spinNormSq S := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hR
  rw [spinNormSq_apply, spinNormSq_apply, kickedTopStep_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec]

/-- Every `k`-step orbit of `R ∈ SO(3)` conserves `spinNormSq`. -/
theorem spinNormSq_kickedTopOrbit {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℕ) (S : Fin 3 → ℝ) :
    spinNormSq (kickedTopOrbit R k S) = spinNormSq S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kickedTopOrbit_succ, spinNormSq_kickedTopStep hR, ih]

/-! ### 2. Orthonormal frame formula for `Matrix.rodrigues` -/

/-- Every unit vector `n : Fin 3 → ℝ` admits an orthogonal unit vector `n₁`. -/
theorem exists_unit_orth {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ n₁ : Fin 3 → ℝ, n₁ ⬝ᵥ n₁ = 1 ∧ n₁ ⬝ᵥ n = 0 := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hex : ∃ e : Fin 3 → ℝ, e ⬝ᵥ e = 1 ∧ (n ⬝ᵥ e) ^ 2 ≤ 1 / 2 := by
    by_cases h0 : n 0 ^ 2 ≤ 1 / 2
    · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simpa [dotProduct, Fin.sum_univ_three] using h0
    · refine ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, mul_zero, mul_one, zero_add]
      nlinarith [sq_nonneg (n 2)]
  obtain ⟨e, he_unit, hne_sq⟩ := hex
  set w : Fin 3 → ℝ := e - (n ⬝ᵥ e) • n
  have hnw : w ⬝ᵥ n = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, hn, dotProduct_comm e n, smul_eq_mul,
      mul_one, sub_self]
  have hw_dot : w ⬝ᵥ w = 1 - (n ⬝ᵥ e) ^ 2 := by
    simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, he_unit, hn,
      smul_eq_mul, mul_one, dotProduct_comm e n]
    ring
  have hw_pos : 0 < w ⬝ᵥ w := by linarith
  set ρ := Real.sqrt (w ⬝ᵥ w)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hw_pos
  refine ⟨ρ⁻¹ • w, ?_, ?_⟩
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : ρ ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_pos.le
    calc ρ⁻¹ * (ρ⁻¹ * (w ⬝ᵥ w)) = (ρ⁻¹) ^ 2 * ρ ^ 2 := by rw [hsq]; ring
      _ = 1 := by field_simp [hρ_pos.ne']
  · simp only [smul_dotProduct, hnw, smul_eq_mul, mul_zero]

private lemma cross_frame_props {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0) :
    (n ⨯₃ n₁) ⬝ᵥ (n ⨯₃ n₁) = 1 ∧ n₁ ⬝ᵥ (n ⨯₃ n₁) = 0 ∧
      (n ⨯₃ n₁) ⬝ᵥ n = 0 ∧ n₁ ⨯₃ (n ⨯₃ n₁) = n := by
  refine ⟨?_, dot_cross_self n n₁, ?_, ?_⟩
  · have h := cross_dot_cross n n₁ n n₁
    rw [hn, hn₁, dotProduct_comm n n₁, horth] at h
    linarith
  · rw [dotProduct_comm]
    exact dot_self_cross n n₁
  · rw [cross_cross_eq_smul_sub_smul', hn₁, dotProduct_comm n n₁, horth,
      one_smul, zero_smul, sub_zero]

/-- Frame factorization of `Matrix.rodrigues n θ`: for any unit axis `n` and any unit vector `n₁`
orthogonal to `n`, setting `n₂ = n ⨯₃ n₁` yields
`Matrix.rodrigues n θ = (Matrix.of ![n₁, n₂, n])ᵀ * Matrix.rotZ θ * Matrix.of ![n₁, n₂, n]`. -/
theorem rodriguesFrameFormula {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0) (θ : ℝ) :
    Matrix.rodrigues n θ =
      (Matrix.of ![n₁, n ⨯₃ n₁, n])ᵀ * Matrix.rotZ θ * Matrix.of ![n₁, n ⨯₃ n₁, n] := by
  obtain ⟨hn₂, h12, h23, hcross⟩ := cross_frame_props hn hn₁ horth
  exact Matrix.rodrigues_eq_frame_mul_rotZ hn₁ hn₂ hn h12 horth h23 hcross θ

/-- The orthonormal frame product `(Matrix.of ![n₁, n ⨯₃ n₁, n])ᵀ * Matrix.rotZ θ *
Matrix.of ![n₁, n ⨯₃ n₁, n]` depends only on `(n, θ)` and is independent of the choice of unit
vector `n₁` orthogonal to `n`. -/
theorem rodriguesFrameFormula_indep {n n₁ n₁' : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0)
    (hn₁' : n₁' ⬝ᵥ n₁' = 1) (horth' : n₁' ⬝ᵥ n = 0) (θ : ℝ) :
    (Matrix.of ![n₁, n ⨯₃ n₁, n])ᵀ * Matrix.rotZ θ * Matrix.of ![n₁, n ⨯₃ n₁, n] =
      (Matrix.of ![n₁', n ⨯₃ n₁', n])ᵀ * Matrix.rotZ θ * Matrix.of ![n₁', n ⨯₃ n₁', n] := by
  rw [← rodriguesFrameFormula hn hn₁ horth θ, ← rodriguesFrameFormula hn hn₁' horth' θ]

/-- Powers of `Matrix.rodrigues n θ` for a unit vector `n` add rotation angles:
`Matrix.rodrigues n θ ^ k = Matrix.rodrigues n (k * θ)`. -/
theorem rodrigues_pow {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) (k : ℕ) :
    Matrix.rodrigues n θ ^ k = Matrix.rodrigues n (k * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← Matrix.rodrigues_add hn]
    push_cast
    ring_nf

/-! ### 3. Action variable `I(n) = n ⬝ᵥ S` and its conservation -/

/-- Axial spin component `I(n) = n ⬝ᵥ S` serving as the action variable for rotation about `n`. -/
def actionVar (n S : Fin 3 → ℝ) : ℝ :=
  n ⬝ᵥ S

/-- Unapplied form of `actionVar`. -/
theorem actionVar_def (n : Fin 3 → ℝ) : actionVar n = fun S ↦ n ⬝ᵥ S := by
  rfl

/-- Simp evaluation of `actionVar`. -/
@[simp]
theorem actionVar_apply (n S : Fin 3 → ℝ) : actionVar n S = n ⬝ᵥ S := by
  rfl

/-- Reversing the axis `n` negates the action variable `actionVar (-n) S = -actionVar n S`. -/
theorem actionVar_neg_axis (n S : Fin 3 → ℝ) : actionVar (-n) S = -actionVar n S := by
  simp

/-- Scaling the axis `n` scales `actionVar` linearly. -/
theorem actionVar_smul_axis (c : ℝ) (n S : Fin 3 → ℝ) :
    actionVar (c • n) S = c * actionVar n S := by
  simp

/-- Conservation of the action variable `actionVar n` under one kicked-top step generated by
`Matrix.rodrigues n θ` for a unit rotation axis `n`. -/
theorem actionVar_kickedTopStep {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) (S : Fin 3 → ℝ) :
    actionVar n (kickedTopStep (Matrix.rodrigues n θ) S) = actionVar n S := by
  calc actionVar n (kickedTopStep (Matrix.rodrigues n θ) S)
      = n ⬝ᵥ (Matrix.rodrigues n θ *ᵥ S) := by rw [actionVar_apply, kickedTopStep_apply]
    _ = ((Matrix.rodrigues n θ)ᵀ *ᵥ n) ⬝ᵥ S := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (Matrix.rodrigues n (-θ) *ᵥ n) ⬝ᵥ S := by rw [Matrix.rodrigues_transpose]
    _ = n ⬝ᵥ S := by rw [Matrix.rodrigues_mulVec_self hn]
    _ = actionVar n S := by rw [actionVar_apply]

/-- Conservation of `actionVar n` along every `k`-step orbit of `Matrix.rodrigues n θ`. -/
theorem actionVar_kickedTopOrbit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) (k : ℕ)
    (S : Fin 3 → ℝ) :
    actionVar n (kickedTopOrbit (Matrix.rodrigues n θ) k S) = actionVar n S := by
  rw [kickedTopOrbit_apply, rodrigues_pow hn, ← kickedTopStep_apply]
  exact actionVar_kickedTopStep hn (k * θ) S

/-! ### 4. Functional independence and invariant circle fibers -/

private lemma orth_proj_dot_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Fin 3 → ℝ) :
    (S - (n ⬝ᵥ S) • n) ⬝ᵥ (S - (n ⬝ᵥ S) • n) = S ⬝ᵥ S - (n ⬝ᵥ S) ^ 2 := by
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hn,
    dotProduct_comm S n, smul_eq_mul, mul_one]
  ring

/-- Cauchy–Schwarz bound `actionVar n S ^ 2 ≤ spinNormSq S` for a unit axis `n`. -/
theorem actionVar_sq_le_spinNormSq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Fin 3 → ℝ) :
    actionVar n S ^ 2 ≤ spinNormSq S := by
  have hnonneg : 0 ≤ spinNormSq (S - (n ⬝ᵥ S) • n) := spinNormSq_nonneg _
  simp only [spinNormSq_apply] at hnonneg ⊢
  rw [orth_proj_dot_self hn] at hnonneg
  simp only [actionVar_apply]
  linarith

/-- Magnitude bound `|actionVar n S| ≤ spinNorm S` for a unit axis `n`. -/
theorem abs_actionVar_le_spinNorm {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Fin 3 → ℝ) :
    |actionVar n S| ≤ spinNorm S := by
  have hsq := actionVar_sq_le_spinNormSq hn S
  rw [← spinNorm_sq, ← sq_abs] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (spinNorm_nonneg S) (by nlinarith)

/-- Strict inequality `|actionVar n S| < spinNorm S` holds if and only if `S` is not collinear
with the unit vector `n`. -/
theorem abs_actionVar_lt_spinNorm_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Fin 3 → ℝ) :
    |actionVar n S| < spinNorm S ↔ ∀ c : ℝ, S ≠ c • n := by
  constructor
  · intro hlt c hc
    subst hc
    have hdot : actionVar n (c • n) = c := by
      simp only [actionVar_apply, dotProduct_smul, hn, smul_eq_mul, mul_one]
    have hnorm : spinNorm (c • n) = |c| := by
      simp only [spinNorm_apply, dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one,
        ← sq, Real.sqrt_sq_eq_abs]
    rw [hdot, hnorm] at hlt
    exact lt_irrefl |c| hlt
  · intro hnotcol
    refine lt_of_le_of_ne (abs_actionVar_le_spinNorm hn S) ?_
    intro heq
    have hsq : actionVar n S ^ 2 = spinNormSq S := by
      have h1 := congrArg (fun x : ℝ ↦ x ^ 2) heq
      simpa only [sq_abs, spinNorm_sq] using h1
    have horth : spinNormSq (S - (n ⬝ᵥ S) • n) = 0 := by
      simp only [spinNormSq_apply, orth_proj_dot_self hn]
      simp only [actionVar_apply, spinNormSq_apply] at hsq
      linarith
    have hsub := sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp horth)
    exact hnotcol (n ⬝ᵥ S) hsub

/-- Functional independence of `actionVar n` and `spinNormSq`: for a unit axis `n`, their Euclidean
gradients `n` and `2 • S` are linearly independent over `ℝ` if and only if `S` is not collinear
with `n`, equivalently `|actionVar n S| < spinNorm S`. -/
theorem gradients_linearIndependent_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (S : Fin 3 → ℝ) :
    LinearIndependent ℝ ![n, (2 : ℝ) • S] ↔ |actionVar n S| < spinNorm S := by
  rw [abs_actionVar_lt_spinNorm_iff hn, Fintype.linearIndependent_iff]
  constructor
  · intro hli c hc
    subst hc
    have hrel : ((-2 * c : ℝ) • ![n, (2 : ℝ) • (c • n)] 0 +
        (1 : ℝ) • ![n, (2 : ℝ) • (c • n)] 1) = 0 := by
      ext i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul]
      ring
    have hf : ∑ j : Fin 2, (![-2 * c, 1] j) • (![n, (2 : ℝ) • (c • n)] j) = 0 := by
      simpa [Fin.sum_univ_two] using hrel
    have h1 := hli ![-2 * c, 1] hf 1
    norm_num at h1
  · intro hnotcol g hg j
    simp only [Fin.sum_univ_two] at hg
    by_cases hg1 : g 1 = 0
    · fin_cases j
      · rw [hg1, zero_smul, add_zero] at hg
        have hdot := congrArg (fun v ↦ v ⬝ᵥ n) hg
        simp only [Matrix.cons_val_zero, smul_dotProduct, zero_dotProduct, hn, smul_eq_mul,
          mul_one] at hdot
        exact hdot
      · exact hg1
    · exfalso
      apply hnotcol (-g 0 / (2 * g 1))
      ext i
      have hi := congrFun hg i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul] at hi ⊢
      have h2g1 : 2 * g 1 ≠ 0 := mul_ne_zero two_ne_zero hg1
      field_simp [h2g1]
      linarith

/-- Explicit angular parameterization of the invariant circle `{S | S ⬝ᵥ S = r ^ 2 ∧ n ⬝ᵥ S = I₀}`
in an orthonormal frame `(n₁, n ⨯₃ n₁, n)`. -/
noncomputable def torusCircleParam (n n₁ : Fin 3 → ℝ) (r I₀ φ : ℝ) : Fin 3 → ℝ :=
  I₀ • n + Real.sqrt (r ^ 2 - I₀ ^ 2) • (Real.cos φ • n₁ + Real.sin φ • (n ⨯₃ n₁))

/-- Unapplied form of `torusCircleParam`. -/
theorem torusCircleParam_def (n n₁ : Fin 3 → ℝ) (r I₀ : ℝ) :
    torusCircleParam n n₁ r I₀ =
      fun φ ↦ I₀ • n + Real.sqrt (r ^ 2 - I₀ ^ 2) • (Real.cos φ • n₁ + Real.sin φ • (n ⨯₃ n₁)) := by
  rfl

/-- Simp evaluation of `torusCircleParam`. -/
@[simp]
theorem torusCircleParam_apply (n n₁ : Fin 3 → ℝ) (r I₀ φ : ℝ) :
    torusCircleParam n n₁ r I₀ φ =
      I₀ • n + Real.sqrt (r ^ 2 - I₀ ^ 2) • (Real.cos φ • n₁ + Real.sin φ • (n ⨯₃ n₁)) := by
  rfl

private lemma orthonormal_decomp {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0) (S : Fin 3 → ℝ) :
    S = (n₁ ⬝ᵥ S) • n₁ + ((n ⨯₃ n₁) ⬝ᵥ S) • (n ⨯₃ n₁) + (n ⬝ᵥ S) • n := by
  obtain ⟨hn₂, h12, h23, _⟩ := cross_frame_props hn hn₁ horth
  set n₂ : Fin 3 → ℝ := n ⨯₃ n₁
  set Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n₁, n₂, n])ᵀ
  have hQT_mul : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;>
      first
      | simpa [dotProduct, Fin.sum_univ_three] using hn₁
      | simpa [dotProduct, Fin.sum_univ_three] using hn₂
      | simpa [dotProduct, Fin.sum_univ_three] using hn
      | simpa [dotProduct, Fin.sum_univ_three] using h12
      | simpa [dotProduct, Fin.sum_univ_three] using horth
      | simpa [dotProduct, Fin.sum_univ_three] using h23
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h12
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using horth
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h23
  have hQ_mul : Q * Qᵀ = 1 := mul_eq_one_comm.mpr hQT_mul
  have hS : Q *ᵥ (Qᵀ *ᵥ S) = S := by rw [Matrix.mulVec_mulVec, hQ_mul, Matrix.one_mulVec]
  ext i
  have hi := congrFun hS i
  simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc] using hi.symm

/-- Exact circle parameterization of the joint level set `{S | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀}`
for `-r ≤ I₀ ≤ r`. -/
theorem levelSet_eq_range_torusCircleParam {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0)
    {r I₀ : ℝ} (hlo : -r ≤ I₀) (hhi : I₀ ≤ r) :
    {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀} =
      Set.range (torusCircleParam n n₁ r I₀) := by
  have hdiff_nonneg : 0 ≤ r ^ 2 - I₀ ^ 2 := by nlinarith
  obtain ⟨hn₂, h12, h23, _⟩ := cross_frame_props hn hn₁ horth
  set n₂ : Fin 3 → ℝ := n ⨯₃ n₁
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_range, actionVar_apply]
  constructor
  · rintro ⟨hS2, hnS⟩
    have hdecomp := orthonormal_decomp hn hn₁ horth S
    set a := n₁ ⬝ᵥ S
    set b := n₂ ⬝ᵥ S
    have hab : a ^ 2 + b ^ 2 = r ^ 2 - I₀ ^ 2 := by
      have hdot : S ⬝ᵥ S = a ^ 2 + b ^ 2 + I₀ ^ 2 := by
        conv_lhs => rw [hdecomp]
        simp only [n₂, hnS, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          hn₁, hn₂, hn, h12, horth, h23, dotProduct_comm n₂ n₁, dotProduct_comm n n₁,
          dotProduct_comm n n₂, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
        ring
      linarith
    set ρ := Real.sqrt (r ^ 2 - I₀ ^ 2)
    have hρ_sq : ρ ^ 2 = r ^ 2 - I₀ ^ 2 := Real.sq_sqrt hdiff_nonneg
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (r ^ 2 - I₀ ^ 2)) with hρ0 | hρ_pos
    · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, hρ0]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, hρ0]
      refine ⟨0, ?_⟩
      rw [torusCircleParam_apply, ← hρ0, zero_smul, add_zero]
      conv_rhs => rw [hdecomp]
      simp [a, b, ha0, hb0, hnS]
    · have hρ_pos' : 0 < ρ := hρ_pos
      set x := a / ρ
      set y := b / ρ
      have hxy : x ^ 2 + y ^ 2 = 1 := by
        dsimp [x, y]
        field_simp [hρ_pos'.ne']
        linarith
      have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y]
      have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y]
      set φ₀ := Real.arccos x
      have hcos₀ : Real.cos φ₀ = x := Real.cos_arccos hx_lo hx_hi
      have hsin₀ : Real.sin φ₀ = |y| := by
        rw [Real.sin_arccos]
        have hy2 : 1 - x ^ 2 = y ^ 2 := by linarith
        rw [hy2, Real.sqrt_sq_eq_abs]
      by_cases hy : 0 ≤ y
      · refine ⟨φ₀, ?_⟩
        rw [torusCircleParam_apply, hcos₀, hsin₀, abs_of_nonneg hy]
        conv_rhs => rw [hdecomp]
        rw [hnS]
        ext i
        simp only [x, y, ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hρ_pos'.ne']
        ring
      · refine ⟨-φ₀, ?_⟩
        rw [torusCircleParam_apply, Real.cos_neg, Real.sin_neg, hcos₀, hsin₀,
          abs_of_neg (lt_of_not_ge hy)]
        conv_rhs => rw [hdecomp]
        rw [hnS]
        ext i
        simp only [x, y, ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
        field_simp [hρ_pos'.ne']
        ring
  · rintro ⟨φ, rfl⟩
    rw [torusCircleParam_apply]
    have hρ_sq : Real.sqrt (r ^ 2 - I₀ ^ 2) ^ 2 = r ^ 2 - I₀ ^ 2 := Real.sq_sqrt hdiff_nonneg
    have hsc := Real.sin_sq_add_cos_sq φ
    constructor
    · simp only [n₂, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        hn, hn₁, hn₂, h12, horth, h23, dotProduct_comm n n₁, dotProduct_comm n n₂,
        dotProduct_comm n₂ n₁, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      linear_combination (r ^ 2 - I₀ ^ 2) * hsc +
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hρ_sq
    · simp only [n₂, dotProduct_add, dotProduct_smul, hn, dotProduct_comm n n₁, horth,
        dotProduct_comm n n₂, h23, smul_eq_mul, mul_one, mul_zero, add_zero]

private lemma eq_of_cos_sub_eq_one_Ico {φ₁ φ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Set.Ico 0 (2 * Real.pi)) (hφ₂ : φ₂ ∈ Set.Ico 0 (2 * Real.pi))
    (hcos : Real.cos (φ₁ - φ₂) = 1) : φ₁ = φ₂ := by
  have hlt_abs : |φ₁ - φ₂| < 2 * Real.pi := by
    rw [abs_lt]
    exact ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
  have hcos_abs : Real.cos |φ₁ - φ₂| = 1 := by
    rcases le_total 0 (φ₁ - φ₂) with h | h
    · rw [abs_of_nonneg h, hcos]
    · rw [abs_of_nonpos h, Real.cos_neg, hcos]
  by_contra hne
  have hpos : 0 < |φ₁ - φ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  by_cases hle_pi : |φ₁ - φ₂| ≤ Real.pi
  · have hlt1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle_pi hpos
    rw [Real.cos_zero, hcos_abs] at hlt1
    exact lt_irrefl 1 hlt1
  · have hgt_pi : Real.pi < |φ₁ - φ₂| := not_le.mp hle_pi
    have h1 : 0 < 2 * Real.pi - |φ₁ - φ₂| := by linarith
    have h2 : 2 * Real.pi - |φ₁ - φ₂| ≤ Real.pi := by linarith
    have hlt1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
    rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_abs] at hlt1
    exact lt_irrefl 1 hlt1

/-- For `-r < I₀ < r`, `torusCircleParam n n₁ r I₀` is injective on `[0, 2π)` and every point on
the level set has positive transverse radius `√(r ^ 2 - I₀ ^ 2) > 0` around `I₀ • n`. -/
theorem torusCircleParam_injOn_Ico {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn₁ : n₁ ⬝ᵥ n₁ = 1) (horth : n₁ ⬝ᵥ n = 0)
    {r I₀ : ℝ} (hlo : -r < I₀) (hhi : I₀ < r) :
    0 < Real.sqrt (r ^ 2 - I₀ ^ 2) ∧
      Set.InjOn (torusCircleParam n n₁ r I₀) (Set.Ico 0 (2 * Real.pi)) := by
  have hdiff_pos : 0 < r ^ 2 - I₀ ^ 2 := by nlinarith
  set ρ := Real.sqrt (r ^ 2 - I₀ ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hdiff_pos
  refine ⟨hρ_pos, fun φ₁ hφ₁ φ₂ hφ₂ heq ↦ ?_⟩
  obtain ⟨hn₂, h12, h23, _⟩ := cross_frame_props hn hn₁ horth
  set n₂ : Fin 3 → ℝ := n ⨯₃ n₁
  have hcos : Real.cos φ₁ = Real.cos φ₂ := by
    have hd := congrArg (fun v ↦ n₁ ⬝ᵥ v) heq
    simp only [torusCircleParam_apply, n₂, dotProduct_add, dotProduct_smul, horth, hn₁, h12,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hd
    exact mul_left_cancel₀ hρ_pos.ne' hd
  have hsin : Real.sin φ₁ = Real.sin φ₂ := by
    have hd := congrArg (fun v ↦ n₂ ⬝ᵥ v) heq
    simp only [torusCircleParam_apply, n₂, dotProduct_add, dotProduct_smul, h23,
      dotProduct_comm n₂ n₁, h12, hn₂, smul_eq_mul, mul_zero, mul_one, zero_add] at hd
    exact mul_left_cancel₀ hρ_pos.ne' hd
  have hsub_cos : Real.cos (φ₁ - φ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    linear_combination Real.sin_sq_add_cos_sq φ₂
  exact eq_of_cos_sub_eq_one_Ico hφ₁ hφ₂ hsub_cos

/-- Action-angle dynamics on each invariant circle: `kickedTopStep (Matrix.rodrigues n θ)` advances
the angle parameter `φ` rigidly to `φ + θ`. -/
theorem kickedTopStep_torusCircleParam {n n₁ : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (horth : n₁ ⬝ᵥ n = 0) (r I₀ φ θ : ℝ) :
    kickedTopStep (Matrix.rodrigues n θ) (torusCircleParam n n₁ r I₀ φ) =
      torusCircleParam n n₁ r I₀ (φ + θ) := by
  have hRn₁ : Matrix.rodrigues n θ *ᵥ n₁ = Real.cos θ • n₁ + Real.sin θ • (n ⨯₃ n₁) := by
    rw [Matrix.rodrigues_mulVec_of_unit hn, dotProduct_comm n n₁, horth, mul_zero, zero_smul,
      add_zero]
  have hRn₂ : Matrix.rodrigues n θ *ᵥ (n ⨯₃ n₁) =
      Real.cos θ • (n ⨯₃ n₁) - Real.sin θ • n₁ := by
    have h23 : n ⬝ᵥ (n ⨯₃ n₁) = 0 := dot_self_cross n n₁
    have hcross : n ⨯₃ (n ⨯₃ n₁) = -n₁ := by
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm n n₁, horth, hn, zero_smul, one_smul,
        zero_sub]
    rw [Matrix.rodrigues_mulVec_of_unit hn, h23, hcross, mul_zero, zero_smul, add_zero, smul_neg,
      sub_eq_add_neg]
  simp only [kickedTopStep_apply, torusCircleParam_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.rodrigues_mulVec_self hn, hRn₁, hRn₂, Real.cos_add, Real.sin_add]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- At the polar values `I₀ = r` and `I₀ = -r`, the invariant level set collapses to the singletons
`{r • n}` and `{-(r • n)}` respectively. -/
theorem levelSet_eq_singleton_pos {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ) :
    {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = r} = {r • n} := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, actionVar_apply]
  constructor
  · rintro ⟨hS2, hnS⟩
    have h0 : spinNormSq (S - (n ⬝ᵥ S) • n) = 0 := by
      rw [spinNormSq_apply, orth_proj_dot_self hn, hS2, hnS, sub_self]
    have hsub := sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp h0)
    simpa only [hnS] using hsub
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one]
      ring
    · simp only [dotProduct_smul, hn, smul_eq_mul, mul_one]

/-- At the opposite polar value `I₀ = -r`, the invariant level set collapses to `{-(r • n)}`. -/
theorem levelSet_eq_singleton_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ) :
    {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = -r} = {-(r • n)} := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, actionVar_apply]
  constructor
  · rintro ⟨hS2, hnS⟩
    have h0 : spinNormSq (S - (n ⬝ᵥ S) • n) = 0 := by
      rw [spinNormSq_apply, orth_proj_dot_self hn, hS2, hnS]
      ring
    have hsub := sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp h0)
    rw [hsub, hnS, neg_smul]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct, hn,
        smul_eq_mul, mul_one]
      ring
    · simp only [dotProduct_neg, dotProduct_smul, hn, smul_eq_mul, mul_one]

/-- Outside the allowed range (`r < |I₀|` with `0 ≤ r`), the level set is empty. -/
theorem levelSet_eq_empty_of_lt_abs {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {r I₀ : ℝ}
    (hr : 0 ≤ r) (hgt : r < |I₀|) :
    {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀} = ∅ := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hS2, hnS⟩
  have hcs := actionVar_sq_le_spinNormSq hn S
  rw [hnS, spinNormSq_apply, hS2] at hcs
  have hgt_sq : r ^ 2 < I₀ ^ 2 := by
    rw [← sq_abs I₀]
    nlinarith [abs_nonneg I₀, hr]
  linarith

/-! ### 5. Breakdown of axis uniqueness and action variable at `R = 1` -/

/-- At `R = 1`, `kickedTopStep 1` is the identity map on phase space. -/
theorem kickedTopStep_one (S : Fin 3 → ℝ) : kickedTopStep 1 S = S := by
  simp

/-- At `R = 1`, `kickedTopStep 1` conserves every real-valued observable `f : (Fin 3 → ℝ) → ℝ`. -/
theorem kickedTopStep_one_conserves_all (f : (Fin 3 → ℝ) → ℝ) (S : Fin 3 → ℝ) :
    f (kickedTopStep 1 S) = f S := by
  rw [kickedTopStep_one]

/-- Every vector `n` generates the identity rotation `Matrix.rodrigues n 0 = 1` at zero angle. -/
theorem rodrigues_zero_eq_one_all_axes (n : Fin 3 → ℝ) :
    Matrix.rodrigues n 0 = 1 :=
  Matrix.rodrigues_zero n

/-- At `R = 1`, no unique rotation axis or action variable exists (even up to sign): there exist
non-collinear unit vectors `n₁, n₂` both realizing `1 = Matrix.rodrigues nᵢ 0` with distinct
action-variable functions `actionVar n₁ ≠ actionVar n₂` and `actionVar n₁ ≠ -actionVar n₂`. -/
theorem exists_distinct_unit_axes_rodrigues_eq_one :
    ∃ n₁ n₂ : Fin 3 → ℝ,
      n₁ ⬝ᵥ n₁ = 1 ∧ n₂ ⬝ᵥ n₂ = 1 ∧ n₁ ≠ n₂ ∧ n₁ ≠ -n₂ ∧
        Matrix.rodrigues n₁ 0 = 1 ∧ Matrix.rodrigues n₂ 0 = 1 ∧
        actionVar n₁ ≠ actionVar n₂ ∧ actionVar n₁ ≠ -actionVar n₂ := by
  refine ⟨![1, 0, 0], ![0, 1, 0],
    by simp [dotProduct, Fin.sum_univ_three],
    by simp [dotProduct, Fin.sum_univ_three],
    ?_, ?_, Matrix.rodrigues_zero _, Matrix.rodrigues_zero _, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h ![1, 0, 0]
    simp [actionVar_apply, dotProduct, Fin.sum_univ_three] at h0
  · intro h
    have h0 := congrFun h ![1, 0, 0]
    simp [actionVar_apply, dotProduct, Fin.sum_univ_three] at h0

/-- By contrast, whenever `Matrix.rodrigues n θ ≠ 1` for a unit vector `n`, any unit axis `n'`
realizing the same rotation matrix satisfies `n' = n ∨ n' = -n`, so the action variable is
uniquely determined up to overall sign. -/
theorem unit_axis_unique_up_to_sign_of_ne_one {n n' : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hn' : n' ⬝ᵥ n' = 1) {θ θ' : ℝ}
    (hne : Matrix.rodrigues n θ ≠ 1) (heq : Matrix.rodrigues n θ = Matrix.rodrigues n' θ') :
    n' = n ∨ n' = -n := by
  have hcos : Real.cos θ ≠ 1 := fun hc ↦ hne ((Matrix.rodrigues_eq_one_iff hn θ).mpr hc)
  rcases (Matrix.rodrigues_eq_rodrigues_iff hn hn' hcos).mp heq with
    ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact Or.inl h
  · exact Or.inr h

end Papers.arxiv_2610_40671
