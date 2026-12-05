module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for the Maxwell Conjecture Counterexample

This module defines the Euclidean 3-space carriers, point-charge configurations, harmonic
polynomials `H₂`, `H₃`, `H₄`, Coulomb potentials `V_△`, `V_±^ε`, `V_ε`, `V_ε^q`, the rescaled
potential `Φ_ε`, and the limiting cubic-quartic harmonic polynomial `Φ₀` (plus the general
`c₅`-parameterized variant for Remark 1 and the general rescaled limit for Remark 3).

## Main declarations

* `Papers.arxiv_2607_27197.R3`: abbreviation for `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2607_27197.triVertex`: equilateral triangle vertices `a₁, a₂, a₃`.
* `Papers.arxiv_2607_27197.axialPoint`: axial charge locations `a₄(ε), a₅(ε)`.
* `Papers.arxiv_2607_27197.fiveChargePos`: the five charge positions `a₁,…,a₅`.
* `Papers.arxiv_2607_27197.chargeStrength`: the axial charge strength
  `q_ε = 3/4 ε³ - 5/32 ε⁵`.
* `Papers.arxiv_2607_27197.fiveChargeVec`: the nominal charge vector `(1, 1, 1, q_ε, q_ε)`.
* `Papers.arxiv_2607_27197.coulombPotential`: general electrostatic potential
  `∑ i, q i / ‖x - a i‖`.
* `Papers.arxiv_2607_27197.trianglePotential`, `axialPotential`, `fiveChargePotential`.
* `Papers.arxiv_2607_27197.harmonicH2`, `harmonicH3`, `harmonicH4`, `phi0`, `phi0WithC5`.
* `Papers.arxiv_2607_27197.deformedPotential`, `rescaledPhi0`.
* `Papers.arxiv_2607_27197.electricField`, `rotTwoPiThird`, `reflectY`, `reflectZ`.

## Source correspondence

* `counterexample.tex` (Section 2, L133–189, L269–271, L316–340).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Gradient

namespace Papers.arxiv_2607_27197

/-- Euclidean 3-space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `R3` from its Cartesian coordinates `(x, y, z)`. -/
noncomputable def vec3 (x y z : ℝ) : R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

lemma vec3_def (x y z : ℝ) :
    vec3 x y z = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] := by
  unfold vec3; rfl

@[simp]
lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  simp [vec3_def]

@[simp]
lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by
  simp [vec3_def]

@[simp]
lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by
  simp [vec3_def]

@[simp]
lemma vec3_eta (x : R3) : vec3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i
  · exact vec3_apply_zero (x 0) (x 1) (x 2)
  · exact vec3_apply_one (x 0) (x 1) (x 2)
  · exact vec3_apply_two (x 0) (x 1) (x 2)

lemma vec3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun v : R3 ↦ v 0) h
    · simpa using congrArg (fun v : R3 ↦ v 1) h
    · simpa using congrArg (fun v : R3 ↦ v 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
lemma norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Fin.isValue,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]

@[simp]
lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

@[simp]
lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma smul_vec3 (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec3_zero : vec3 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The three unit-circle vertices `a₁, a₂, a₃` of the regular equilateral triangle in `z = 0`. -/
noncomputable def triVertex (j : Fin 3) : R3 :=
  match j with
  | 0 => vec3 1 0 0
  | 1 => vec3 (-(1 / 2)) (Real.sqrt 3 / 2) 0
  | 2 => vec3 (-(1 / 2)) (-(Real.sqrt 3 / 2)) 0

@[simp]
lemma triVertex_zero : triVertex 0 = vec3 1 0 0 := by
  unfold triVertex; rfl

@[simp]
lemma triVertex_one : triVertex 1 = vec3 (-(1 / 2)) (Real.sqrt 3 / 2) 0 := by
  unfold triVertex; rfl

@[simp]
lemma triVertex_two : triVertex 2 = vec3 (-(1 / 2)) (-(Real.sqrt 3 / 2)) 0 := by
  unfold triVertex; rfl

lemma triVertex_norm_sq (j : Fin 3) : ‖triVertex j‖ ^ 2 = 1 := by
  fin_cases j
  · simp [triVertex_zero]
  · simp [triVertex_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq
  · simp [triVertex_two]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq

lemma triVertex_ne_zero (j : Fin 3) : triVertex j ≠ 0 := by
  intro h
  have h1 := triVertex_norm_sq j
  rw [h, norm_zero] at h1
  norm_num at h1

lemma triVertex_injective : Function.Injective triVertex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp [triVertex_zero, triVertex_one, triVertex_two, vec3_inj] at hij
    try norm_num at hij
  all_goals
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith

/-- The two axial charge positions `a₄ = (0, 0, ε)` and `a₅ = (0, 0, -ε)`. -/
noncomputable def axialPoint (ε : ℝ) (j : Fin 2) : R3 :=
  match j with
  | 0 => vec3 0 0 ε
  | 1 => vec3 0 0 (-ε)

@[simp]
lemma axialPoint_zero (ε : ℝ) : axialPoint ε 0 = vec3 0 0 ε := by
  unfold axialPoint; rfl

@[simp]
lemma axialPoint_one (ε : ℝ) : axialPoint ε 1 = vec3 0 0 (-ε) := by
  unfold axialPoint; rfl

/-- The five charge locations `a₁, a₂, a₃, a₄(ε), a₅(ε)` indexed by `Fin 5`. -/
noncomputable def fiveChargePos (ε : ℝ) (j : Fin 5) : R3 :=
  match j with
  | 0 => triVertex 0
  | 1 => triVertex 1
  | 2 => triVertex 2
  | 3 => axialPoint ε 0
  | 4 => axialPoint ε 1

@[simp] lemma fiveChargePos_zero (ε : ℝ) : fiveChargePos ε 0 = triVertex 0 := by
  unfold fiveChargePos; rfl

@[simp] lemma fiveChargePos_one (ε : ℝ) : fiveChargePos ε 1 = triVertex 1 := by
  unfold fiveChargePos; rfl

@[simp] lemma fiveChargePos_two (ε : ℝ) : fiveChargePos ε 2 = triVertex 2 := by
  unfold fiveChargePos; rfl

@[simp] lemma fiveChargePos_three (ε : ℝ) : fiveChargePos ε 3 = axialPoint ε 0 := by
  unfold fiveChargePos; rfl

@[simp] lemma fiveChargePos_four (ε : ℝ) : fiveChargePos ε 4 = axialPoint ε 1 := by
  unfold fiveChargePos; rfl

lemma fiveChargePos_injective {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (fiveChargePos ε) := by
  intro i j hij
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases i <;> fin_cases j <;> try rfl
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h; norm_num at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h; norm_num at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h; norm_num at h
  · have h := congrArg (fun v : R3 ↦ v 1) hij; simp at h; linarith
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h; norm_num at h
  · have h := congrArg (fun v : R3 ↦ v 1) hij; simp at h; linarith
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 2) hij; simp at h; exact absurd (by linarith) hε
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 0) hij; simp at h
  · have h := congrArg (fun v : R3 ↦ v 2) hij; simp at h; exact absurd (by linarith) hε

/-- The axial charge strength `q_ε = (3 / 4) * ε ^ 3 - (5 / 32) * ε ^ 5`. -/
noncomputable def chargeStrength (ε : ℝ) : ℝ :=
  (3 / 4 : ℝ) * ε ^ 3 - (5 / 32 : ℝ) * ε ^ 5

lemma chargeStrength_def (ε : ℝ) :
    chargeStrength ε = (3 / 4 : ℝ) * ε ^ 3 - (5 / 32 : ℝ) * ε ^ 5 := by
  unfold chargeStrength; rfl

lemma chargeStrength_pos {ε : ℝ} (hε : 0 < ε) (hε_lt : ε ^ 2 < 24 / 5) :
    0 < chargeStrength ε := by
  rw [chargeStrength_def]
  have hfac : (3 / 4 : ℝ) * ε ^ 3 - (5 / 32 : ℝ) * ε ^ 5 =
      ε ^ 3 * ((3 / 4 : ℝ) - (5 / 32 : ℝ) * ε ^ 2) := by ring
  rw [hfac]
  exact mul_pos (pow_pos hε 3) (by linarith)

/-- The nominal five-charge vector `(1, 1, 1, q_ε, q_ε)`. -/
noncomputable def fiveChargeVec (ε : ℝ) : Fin 5 → ℝ :=
  ![1, 1, 1, chargeStrength ε, chargeStrength ε]

@[simp] lemma fiveChargeVec_zero (ε : ℝ) : fiveChargeVec ε 0 = 1 := by
  unfold fiveChargeVec; rfl

@[simp] lemma fiveChargeVec_one (ε : ℝ) : fiveChargeVec ε 1 = 1 := by
  unfold fiveChargeVec; rfl

@[simp] lemma fiveChargeVec_two (ε : ℝ) : fiveChargeVec ε 2 = 1 := by
  unfold fiveChargeVec; rfl

@[simp] lemma fiveChargeVec_three (ε : ℝ) : fiveChargeVec ε 3 = chargeStrength ε := by
  unfold fiveChargeVec; rfl

@[simp] lemma fiveChargeVec_four (ε : ℝ) : fiveChargeVec ε 4 = chargeStrength ε := by
  unfold fiveChargeVec; rfl

/-- General Coulomb electrostatic potential generated by charges `q i` at locations `a i`. -/
noncomputable def coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) (x : R3) : ℝ :=
  ∑ i : Fin n, q i / ‖x - a i‖

lemma coulombPotential_def {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) (x : R3) :
    coulombPotential a q x = ∑ i : Fin n, q i / ‖x - a i‖ := by
  unfold coulombPotential; rfl

/-- The electrostatic potential `V_△` of three unit charges at `a₁, a₂, a₃`. -/
noncomputable def trianglePotential (x : R3) : ℝ :=
  coulombPotential triVertex (fun _ ↦ 1) x

lemma trianglePotential_def (x : R3) :
    trianglePotential x = ∑ j : Fin 3, (1 : ℝ) / ‖x - triVertex j‖ := by
  unfold trianglePotential coulombPotential; rfl

/-- The electrostatic potential `V_±^ε` of two charges `q` at `(0, 0, ±ε)`. -/
noncomputable def axialPotentialWith (ε q : ℝ) (x : R3) : ℝ :=
  coulombPotential (axialPoint ε) (fun _ ↦ q) x

lemma axialPotentialWith_def (ε q : ℝ) (x : R3) :
    axialPotentialWith ε q x = q / ‖x - axialPoint ε 0‖ + q / ‖x - axialPoint ε 1‖ := by
  simp [axialPotentialWith, coulombPotential_def, Fin.sum_univ_two]

/-- The axial potential `V_±^ε` with charge `q_ε = 3/4 ε³ - 5/32 ε⁵`. -/
noncomputable def axialPotential (ε : ℝ) (x : R3) : ℝ :=
  axialPotentialWith ε (chargeStrength ε) x

lemma axialPotential_def (ε : ℝ) (x : R3) :
    axialPotential ε x =
      chargeStrength ε / ‖x - axialPoint ε 0‖ + chargeStrength ε / ‖x - axialPoint ε 1‖ :=
  axialPotentialWith_def ε (chargeStrength ε) x

/-- The five-charge potential `V_ε = V_△ + V_±^ε`. -/
noncomputable def fiveChargePotential (ε : ℝ) (x : R3) : ℝ :=
  coulombPotential (fiveChargePos ε) (fiveChargeVec ε) x

lemma fiveChargePotential_eq_add (ε : ℝ) (x : R3) :
    fiveChargePotential ε x = trianglePotential x + axialPotential ε x := by
  simp only [fiveChargePotential, trianglePotential, axialPotential, axialPotentialWith,
    coulombPotential_def, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [fiveChargePos_zero, fiveChargePos_one, fiveChargePos_two, fiveChargePos_three,
    fiveChargePos_four, fiveChargeVec_zero, fiveChargeVec_one, fiveChargeVec_two,
    fiveChargeVec_three, fiveChargeVec_four]
  ring

/-- The degree-2 harmonic polynomial `H₂(x, y, z) = x² + y² - 2 z²`. -/
def harmonicH2 (X : R3) : ℝ :=
  X 0 ^ 2 + X 1 ^ 2 - 2 * X 2 ^ 2

lemma harmonicH2_def (X : R3) : harmonicH2 X = X 0 ^ 2 + X 1 ^ 2 - 2 * X 2 ^ 2 := by
  unfold harmonicH2; rfl

@[simp]
lemma harmonicH2_vec3 (x y z : ℝ) : harmonicH2 (vec3 x y z) = x ^ 2 + y ^ 2 - 2 * z ^ 2 := by
  simp [harmonicH2_def]

/-- The degree-3 harmonic polynomial `H₃(x, y, z) = x³ - 3 x y²`. -/
def harmonicH3 (X : R3) : ℝ :=
  X 0 ^ 3 - 3 * X 0 * X 1 ^ 2

lemma harmonicH3_def (X : R3) : harmonicH3 X = X 0 ^ 3 - 3 * X 0 * X 1 ^ 2 := by
  unfold harmonicH3; rfl

@[simp]
lemma harmonicH3_vec3 (x y z : ℝ) : harmonicH3 (vec3 x y z) = x ^ 3 - 3 * x * y ^ 2 := by
  simp [harmonicH3_def]

/-- The degree-4 harmonic polynomial `H₄(x, y, z) = 3(x² + y²)² - 24(x² + y²)z² + 8 z⁴`. -/
def harmonicH4 (X : R3) : ℝ :=
  3 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 - 24 * (X 0 ^ 2 + X 1 ^ 2) * X 2 ^ 2 + 8 * X 2 ^ 4

lemma harmonicH4_def (X : R3) :
    harmonicH4 X = 3 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 - 24 * (X 0 ^ 2 + X 1 ^ 2) * X 2 ^ 2 +
      8 * X 2 ^ 4 := by
  unfold harmonicH4; rfl

@[simp]
lemma harmonicH4_vec3 (x y z : ℝ) :
    harmonicH4 (vec3 x y z) =
      3 * (x ^ 2 + y ^ 2) ^ 2 - 24 * (x ^ 2 + y ^ 2) * z ^ 2 + 8 * z ^ 4 := by
  simp [harmonicH4_def]

/-- The deformed potential `Φ_ε(X) = (V_ε(ε² X) - V_ε(0)) / ε⁶`. -/
noncomputable def deformedPotential (ε : ℝ) (X : R3) : ℝ :=
  (fiveChargePotential ε (ε ^ 2 • X) - fiveChargePotential ε 0) / ε ^ 6

lemma deformedPotential_def (ε : ℝ) (X : R3) :
    deformedPotential ε X =
      (fiveChargePotential ε (ε ^ 2 • X) - fiveChargePotential ε 0) / ε ^ 6 := by
  unfold deformedPotential; rfl

/-- The limiting polynomial `Φ₀ = (5 / 32) H₂ + (15 / 8) H₃ + (3 / 16) H₄`. -/
noncomputable def phi0 (X : R3) : ℝ :=
  (5 / 32 : ℝ) * harmonicH2 X + (15 / 8 : ℝ) * harmonicH3 X + (3 / 16 : ℝ) * harmonicH4 X

lemma phi0_def (X : R3) :
    phi0 X =
      (5 / 32 : ℝ) * harmonicH2 X + (15 / 8 : ℝ) * harmonicH3 X + (3 / 16 : ℝ) * harmonicH4 X := by
  unfold phi0; rfl

lemma phi0_apply_coords (X : R3) :
    phi0 X =
      (1 / 32 : ℝ) * (18 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 + 60 * (X 0 ^ 3 - 3 * X 0 * X 1 ^ 2) -
        144 * (X 0 ^ 2 + X 1 ^ 2) * X 2 ^ 2 + 5 * (X 0 ^ 2 + X 1 ^ 2) + 48 * X 2 ^ 4 -
        10 * X 2 ^ 2) := by
  rw [phi0_def, harmonicH2_def, harmonicH3_def, harmonicH4_def]
  ring

@[simp]
lemma phi0_vec3 (x y z : ℝ) :
    phi0 (vec3 x y z) =
      (1 / 32 : ℝ) * (18 * (x ^ 2 + y ^ 2) ^ 2 + 60 * (x ^ 3 - 3 * x * y ^ 2) -
        144 * (x ^ 2 + y ^ 2) * z ^ 2 + 5 * (x ^ 2 + y ^ 2) + 48 * z ^ 4 - 10 * z ^ 2) := by
  rw [phi0_apply_coords]
  simp

/-- The Remark 1 generalization of `Φ₀` with general `ε⁵`-coefficient `c₅`. -/
noncomputable def phi0WithC5 (c₅ : ℝ) (X : R3) : ℝ :=
  (-c₅) * harmonicH2 X + (15 / 8 : ℝ) * harmonicH3 X + (3 / 16 : ℝ) * harmonicH4 X

lemma phi0WithC5_def (c₅ : ℝ) (X : R3) :
    phi0WithC5 c₅ X =
      (-c₅) * harmonicH2 X + (15 / 8 : ℝ) * harmonicH3 X + (3 / 16 : ℝ) * harmonicH4 X := by
  unfold phi0WithC5; rfl

@[simp]
lemma phi0WithC5_neg_five_thirtytwo : phi0WithC5 (-(5 / 32 : ℝ)) = phi0 := by
  ext X
  simp [phi0WithC5_def, phi0_def]

/-- The Remark 3 limiting potential `γ λ² H₂ + β λ³ H₃ + (1/4) α λ⁴ H₄`. -/
noncomputable def rescaledPhi0 (α β lam gam : ℝ) (X : R3) : ℝ :=
  gam * lam ^ 2 * harmonicH2 X + β * lam ^ 3 * harmonicH3 X +
    (1 / 4 : ℝ) * α * lam ^ 4 * harmonicH4 X

lemma rescaledPhi0_def (α β lam gam : ℝ) (X : R3) :
    rescaledPhi0 α β lam gam X =
      gam * lam ^ 2 * harmonicH2 X + β * lam ^ 3 * harmonicH3 X +
        (1 / 4 : ℝ) * α * lam ^ 4 * harmonicH4 X := by
  unfold rescaledPhi0; rfl

lemma rescaledPhi0_canonical {α β : ℝ} (hα : α ≠ 0) :
    rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α)) =
      fun X ↦ ((64 / 1875 : ℝ) * β ^ 4 / α ^ 3) * phi0 X := by
  ext X
  simp only [rescaledPhi0_def, phi0_def]
  field_simp
  ring

/-- The negative-gradient electric field `-∇_x V^q(x)`. -/
noncomputable def electricField {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) (x : R3) : R3 :=
  -∇ (coulombPotential a q) x

lemma electricField_def {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) (x : R3) :
    electricField a q x = -∇ (coulombPotential a q) x := by
  unfold electricField; rfl

/-- Linear isometry: rotation by `2π / 3` around the `z`-axis in `R3`. -/
noncomputable def rotTwoPiThird : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap :=
    { toFun := fun v ↦
        vec3 (-(1 / 2) * v 0 - (Real.sqrt 3 / 2) * v 1)
          ((Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1) (v 2)
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  invFun := fun v ↦
    vec3 (-(1 / 2) * v 0 + (Real.sqrt 3 / 2) * v 1)
      (-(Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1) (v 2)
  left_inv := fun v ↦ by
    ext i
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simp; linear_combination (v 0 / 4) * hsq
    · simp; linear_combination (v 1 / 4) * hsq
    · simp
  right_inv := fun v ↦ by
    ext i
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simp; linear_combination (v 0 / 4) * hsq
    · simp; linear_combination (v 1 / 4) * hsq
    · simp
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    calc
      ‖vec3 (-(1 / 2) * v 0 - Real.sqrt 3 / 2 * v 1)
          (Real.sqrt 3 / 2 * v 0 - 1 / 2 * v 1) (v 2)‖ ^ 2
        = (-(1 / 2) * v 0 - Real.sqrt 3 / 2 * v 1) ^ 2 +
            (Real.sqrt 3 / 2 * v 0 - 1 / 2 * v 1) ^ 2 + v 2 ^ 2 := norm_sq_vec3 _ _ _
      _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        linear_combination ((v 0 ^ 2 + v 1 ^ 2) / 4) * hsq
      _ = ‖vec3 (v 0) (v 1) (v 2)‖ ^ 2 := (norm_sq_vec3 _ _ _).symm
      _ = ‖v‖ ^ 2 := by rw [vec3_eta]

lemma rotTwoPiThird_apply (v : R3) :
    rotTwoPiThird v =
      vec3 (-(1 / 2) * v 0 - (Real.sqrt 3 / 2) * v 1)
        ((Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1) (v 2) := by
  unfold rotTwoPiThird; rfl

lemma rotTwoPiThird_triVertex_zero : rotTwoPiThird (triVertex 0) = triVertex 1 := by
  simp [rotTwoPiThird_apply, triVertex_zero, triVertex_one]

lemma rotTwoPiThird_triVertex_one : rotTwoPiThird (triVertex 1) = triVertex 2 := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp [rotTwoPiThird_apply, triVertex_one, triVertex_two]
    linear_combination -(1 / 4 : ℝ) * hsq
  · simp [rotTwoPiThird_apply, triVertex_one, triVertex_two]
    ring
  · simp [rotTwoPiThird_apply, triVertex_one, triVertex_two]

lemma rotTwoPiThird_triVertex_two : rotTwoPiThird (triVertex 2) = triVertex 0 := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp [rotTwoPiThird_apply, triVertex_two, triVertex_zero]
    linear_combination (1 / 4 : ℝ) * hsq
  · simp [rotTwoPiThird_apply, triVertex_two, triVertex_zero]
    ring_nf
  · simp [rotTwoPiThird_apply, triVertex_two, triVertex_zero]

@[simp]
lemma rotTwoPiThird_axialPoint (ε : ℝ) (j : Fin 2) :
    rotTwoPiThird (axialPoint ε j) = axialPoint ε j := by
  fin_cases j <;> simp [rotTwoPiThird_apply, axialPoint_zero, axialPoint_one]

/-- Reflection `(x, y, z) ↦ (x, -y, z)` across the plane `y = 0`. -/
noncomputable def reflectY : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap :=
    { toFun := fun v ↦ vec3 (v 0) (-(v 1)) (v 2)
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp }
  invFun := fun v ↦ vec3 (v 0) (-(v 1)) (v 2)
  left_inv := fun v ↦ by ext i; fin_cases i <;> simp
  right_inv := fun v ↦ by ext i; fin_cases i <;> simp
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    calc
      ‖vec3 (v 0) (-(v 1)) (v 2)‖ ^ 2 = v 0 ^ 2 + (-(v 1)) ^ 2 + v 2 ^ 2 := norm_sq_vec3 _ _ _
      _ = ‖vec3 (v 0) (v 1) (v 2)‖ ^ 2 := by rw [norm_sq_vec3]; ring
      _ = ‖v‖ ^ 2 := by rw [vec3_eta]

lemma reflectY_apply (v : R3) : reflectY v = vec3 (v 0) (-(v 1)) (v 2) := by
  unfold reflectY; rfl

/-- Reflection `(x, y, z) ↦ (x, y, -z)` across the plane `z = 0`. -/
noncomputable def reflectZ : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap :=
    { toFun := fun v ↦ vec3 (v 0) (v 1) (-(v 2))
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp }
  invFun := fun v ↦ vec3 (v 0) (v 1) (-(v 2))
  left_inv := fun v ↦ by ext i; fin_cases i <;> simp
  right_inv := fun v ↦ by ext i; fin_cases i <;> simp
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    calc
      ‖vec3 (v 0) (v 1) (-(v 2))‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + (-(v 2)) ^ 2 := norm_sq_vec3 _ _ _
      _ = ‖vec3 (v 0) (v 1) (v 2)‖ ^ 2 := by rw [norm_sq_vec3]; ring
      _ = ‖v‖ ^ 2 := by rw [vec3_eta]

lemma reflectZ_apply (v : R3) : reflectZ v = vec3 (v 0) (v 1) (-(v 2)) := by
  unfold reflectZ; rfl

lemma trianglePotential_comp_rotTwoPiThird (x : R3) :
    trianglePotential (rotTwoPiThird x) = trianglePotential x := by
  simp only [trianglePotential_def, Fin.sum_univ_three]
  have h0 : ‖rotTwoPiThird x - triVertex 0‖ = ‖x - triVertex 2‖ := by
    rw [← rotTwoPiThird_triVertex_two, ← map_sub, rotTwoPiThird.norm_map]
  have h1 : ‖rotTwoPiThird x - triVertex 1‖ = ‖x - triVertex 0‖ := by
    rw [← rotTwoPiThird_triVertex_zero, ← map_sub, rotTwoPiThird.norm_map]
  have h2 : ‖rotTwoPiThird x - triVertex 2‖ = ‖x - triVertex 1‖ := by
    rw [← rotTwoPiThird_triVertex_one, ← map_sub, rotTwoPiThird.norm_map]
  rw [h0, h1, h2]
  ring

lemma trianglePotential_comp_reflectY (x : R3) :
    trianglePotential (reflectY x) = trianglePotential x := by
  simp only [trianglePotential_def, Fin.sum_univ_three]
  have r0 : reflectY (triVertex 0) = triVertex 0 := by simp [reflectY_apply, triVertex_zero]
  have r1 : reflectY (triVertex 1) = triVertex 2 := by
    simp [reflectY_apply, triVertex_one, triVertex_two]
  have r2 : reflectY (triVertex 2) = triVertex 1 := by
    simp [reflectY_apply, triVertex_one, triVertex_two]
  have h0 : ‖reflectY x - triVertex 0‖ = ‖x - triVertex 0‖ := by
    conv_lhs => rw [← r0, ← map_sub, reflectY.norm_map]
  have h1 : ‖reflectY x - triVertex 1‖ = ‖x - triVertex 2‖ := by
    rw [← r2, ← map_sub, reflectY.norm_map]
  have h2 : ‖reflectY x - triVertex 2‖ = ‖x - triVertex 1‖ := by
    rw [← r1, ← map_sub, reflectY.norm_map]
  rw [h0, h1, h2]
  ring

lemma trianglePotential_comp_reflectZ (x : R3) :
    trianglePotential (reflectZ x) = trianglePotential x := by
  simp only [trianglePotential_def, Fin.sum_univ_three]
  have rj : ∀ j : Fin 3, reflectZ (triVertex j) = triVertex j := fun j ↦ by
    fin_cases j <;> simp [reflectZ_apply, triVertex_zero, triVertex_one, triVertex_two]
  have h0 : ‖reflectZ x - triVertex 0‖ = ‖x - triVertex 0‖ := by
    conv_lhs => rw [← rj 0, ← map_sub, reflectZ.norm_map]
  have h1 : ‖reflectZ x - triVertex 1‖ = ‖x - triVertex 1‖ := by
    conv_lhs => rw [← rj 1, ← map_sub, reflectZ.norm_map]
  have h2 : ‖reflectZ x - triVertex 2‖ = ‖x - triVertex 2‖ := by
    conv_lhs => rw [← rj 2, ← map_sub, reflectZ.norm_map]
  rw [h0, h1, h2]

lemma axialPotentialWith_comp_rotTwoPiThird (ε q : ℝ) (x : R3) :
    axialPotentialWith ε q (rotTwoPiThird x) = axialPotentialWith ε q x := by
  simp only [axialPotentialWith_def]
  have h0 : ‖rotTwoPiThird x - axialPoint ε 0‖ = ‖x - axialPoint ε 0‖ := by
    conv_lhs => rw [← rotTwoPiThird_axialPoint ε 0, ← map_sub, rotTwoPiThird.norm_map]
  have h1 : ‖rotTwoPiThird x - axialPoint ε 1‖ = ‖x - axialPoint ε 1‖ := by
    conv_lhs => rw [← rotTwoPiThird_axialPoint ε 1, ← map_sub, rotTwoPiThird.norm_map]
  rw [h0, h1]

lemma axialPotentialWith_comp_reflectY (ε q : ℝ) (x : R3) :
    axialPotentialWith ε q (reflectY x) = axialPotentialWith ε q x := by
  simp only [axialPotentialWith_def]
  have r0 : reflectY (axialPoint ε 0) = axialPoint ε 0 := by
    simp [reflectY_apply, axialPoint_zero]
  have r1 : reflectY (axialPoint ε 1) = axialPoint ε 1 := by
    simp [reflectY_apply, axialPoint_one]
  have h0 : ‖reflectY x - axialPoint ε 0‖ = ‖x - axialPoint ε 0‖ := by
    conv_lhs => rw [← r0, ← map_sub, reflectY.norm_map]
  have h1 : ‖reflectY x - axialPoint ε 1‖ = ‖x - axialPoint ε 1‖ := by
    conv_lhs => rw [← r1, ← map_sub, reflectY.norm_map]
  rw [h0, h1]

lemma axialPotentialWith_comp_reflectZ (ε q : ℝ) (x : R3) :
    axialPotentialWith ε q (reflectZ x) = axialPotentialWith ε q x := by
  simp only [axialPotentialWith_def]
  have r0 : reflectZ (axialPoint ε 0) = axialPoint ε 1 := by
    simp [reflectZ_apply, axialPoint_zero, axialPoint_one]
  have r1 : reflectZ (axialPoint ε 1) = axialPoint ε 0 := by
    simp [reflectZ_apply, axialPoint_zero, axialPoint_one]
  have h0 : ‖reflectZ x - axialPoint ε 0‖ = ‖x - axialPoint ε 1‖ := by
    rw [← r1, ← map_sub, reflectZ.norm_map]
  have h1 : ‖reflectZ x - axialPoint ε 1‖ = ‖x - axialPoint ε 0‖ := by
    rw [← r0, ← map_sub, reflectZ.norm_map]
  rw [h0, h1, add_comm]

lemma phi0_comp_rotTwoPiThird (x : R3) :
    phi0 (rotTwoPiThird x) = phi0 x := by
  rw [phi0_apply_coords, rotTwoPiThird_apply, phi0_apply_coords]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (-(1 / 2) * x 0 - Real.sqrt 3 / 2 * x 1) ^ 2 +
      (Real.sqrt 3 / 2 * x 0 - 1 / 2 * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * hsq
  have h2 : (-(1 / 2) * x 0 - Real.sqrt 3 / 2 * x 1) ^ 3 -
      3 * (-(1 / 2) * x 0 - Real.sqrt 3 / 2 * x 1) *
        (Real.sqrt 3 / 2 * x 0 - 1 / 2 * x 1) ^ 2 =
      x 0 ^ 3 - 3 * x 0 * x 1 ^ 2 := by
    have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, hsq]
    ring_nf
    rw [hpow3, hsq]
    ring
  rw [h1, h2]

lemma phi0_comp_reflectZ (x : R3) :
    phi0 (reflectZ x) = phi0 x := by
  rw [phi0_apply_coords, reflectZ_apply, phi0_apply_coords]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

lemma phi0_comp_reflectY (x : R3) :
    phi0 (reflectY x) = phi0 x := by
  rw [phi0_apply_coords, reflectY_apply, phi0_apply_coords]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

end Papers.arxiv_2607_27197
