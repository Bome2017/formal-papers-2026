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

public import Papers.arxiv_2607_27197.Defs
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Calculus, Symmetries, and Hessian Criteria for `Φ₀`

This module establishes the smoothness, exact Cartesian first and second derivatives, Hessian
quadratic form and matrix entries, `D₃ × ℤ₂` symmetry transfer, positive-scaling invariance,
and completing-the-square Morse-index / nondegeneracy criteria on the symmetry plane `y = 0` for
`phi0` and its parameter generalization `phi0WithC5 c₅`.

## Main declarations

* `Papers.arxiv_2607_27197.rotTwoPiThird_iterate_three`,
  `Papers.arxiv_2607_27197.rotTwoPiThird_symm_eq_sq`,
  `Papers.arxiv_2607_27197.rotTwoPiThird_orbit_injective`: `ℤ/3ℤ` orbit identities.
* `Papers.arxiv_2607_27197.phi0WithC5_contDiff`, `Papers.arxiv_2607_27197.phi0_contDiff`.
* `Papers.arxiv_2607_27197.hasFDerivAt_phi0WithC5`, `Papers.arxiv_2607_27197.fderiv_phi0WithC5`,
  `Papers.arxiv_2607_27197.fderiv_phi0WithC5_eq_zero_iff`, and `phi0` specializations.
* `Papers.arxiv_2607_27197.hessianQuadraticForm_phi0WithC5_apply`,
  `Papers.arxiv_2607_27197.hessianMatrix_phi0WithC5_entry`.
* `Papers.arxiv_2607_27197.isNondegenerateCriticalPoint_of_hessian_yZero`,
  `Papers.arxiv_2607_27197.morseIndex_of_hessian_yZero`.
* `Papers.arxiv_2607_27197.isNondegenerateCriticalPoint_smul_iff`,
  `Papers.arxiv_2607_27197.morseIndex_smul_of_pos`.

## Source correspondence

* `counterexample.tex` (Section 2, L269–302, L327–341).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open TauCeti

/-! ### `D₃ × ℤ₂` Orbit Identities -/

/-- Three applications of `rotTwoPiThird` equal the identity on `R3`. -/
lemma rotTwoPiThird_iterate_three (v : R3) :
    rotTwoPiThird (rotTwoPiThird (rotTwoPiThird v)) = v := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  ext i
  fin_cases i
  · simp [rotTwoPiThird_apply]
    ring_nf
    rw [hsq, hcube]
    ring
  · simp [rotTwoPiThird_apply]
    ring_nf
    rw [hsq, hcube]
    ring
  · simp [rotTwoPiThird_apply]

/-- The inverse of `rotTwoPiThird` agrees with its square `rotTwoPiThird ∘ rotTwoPiThird`. -/
lemma rotTwoPiThird_symm_eq_sq (v : R3) :
    rotTwoPiThird.symm v = rotTwoPiThird (rotTwoPiThird v) :=
  rotTwoPiThird.symm_apply_eq.mpr (rotTwoPiThird_iterate_three v).symm

/-- Explicit coordinates of `rotTwoPiThird.symm v`. -/
lemma rotTwoPiThird_symm_apply (v : R3) :
    rotTwoPiThird.symm v =
      vec3 (-(1 / 2) * v 0 + (Real.sqrt 3 / 2) * v 1)
        (-(Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1) (v 2) := by
  rw [rotTwoPiThird_symm_eq_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [rotTwoPiThird_apply]
    ring_nf
    rw [hsq]
    ring
  · simp [rotTwoPiThird_apply]
    ring_nf
    rw [hsq]
    ring
  · simp [rotTwoPiThird_apply]

/-- Iterating `rotTwoPiThird` preserves `x² + y²`. -/
lemma rotTwoPiThird_iterate_rSq (k : ℕ) (v : R3) :
    (rotTwoPiThird^[k] v) 0 ^ 2 + (rotTwoPiThird^[k] v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rotTwoPiThird_apply]
    simp only [vec3_apply_zero, vec3_apply_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination ih + (((rotTwoPiThird^[n] v) 0 ^ 2 +
      (rotTwoPiThird^[n] v) 1 ^ 2) / 4) * hsq

/-- Iterating `rotTwoPiThird` preserves the vertical coordinate `z`. -/
@[simp]
lemma rotTwoPiThird_iterate_z (k : ℕ) (v : R3) : (rotTwoPiThird^[k] v) 2 = v 2 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rotTwoPiThird_apply]
    simp [ih]

/-- A point `(x, 0, z)` with `x ≠ 0` has three distinct images under `rotTwoPiThird^[k]`. -/
lemma rotTwoPiThird_orbit_injective {x z : ℝ} (hx : x ≠ 0) :
    Function.Injective (fun k : Fin 3 ↦ rotTwoPiThird^[k.val] (vec3 x 0 z)) := by
  intro j k hjk
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hy := congrArg (fun v : R3 ↦ v 1) hjk
  fin_cases j <;> fin_cases k <;> try rfl
  all_goals
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply',
      rotTwoPiThird_apply, vec3_apply_zero, vec3_apply_one] at hy
  · exact False.elim (hx (by nlinarith))
  · exact False.elim (hx (by nlinarith))
  · exact False.elim (hx (by nlinarith))
  · exact False.elim (hx (by nlinarith))
  · exact False.elim (hx (by nlinarith))
  · exact False.elim (hx (by nlinarith))

/-- `phi0WithC5 c₅` is invariant under `rotTwoPiThird`. -/
lemma phi0WithC5_comp_rotTwoPiThird (c₅ : ℝ) (X : R3) :
    phi0WithC5 c₅ (rotTwoPiThird X) = phi0WithC5 c₅ X := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [hsq]; norm_num
  rw [phi0WithC5_def, phi0WithC5_def, harmonicH2_def, harmonicH3_def, harmonicH4_def,
    harmonicH2_def, harmonicH3_def, harmonicH4_def]
  rw [rotTwoPiThird_apply]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring_nf
  rw [hsq, hcube, h4]
  ring

/-- `phi0WithC5 c₅` is invariant under `reflectZ`. -/
lemma phi0WithC5_comp_reflectZ (c₅ : ℝ) (X : R3) :
    phi0WithC5 c₅ (reflectZ X) = phi0WithC5 c₅ X := by
  rw [phi0WithC5_def, phi0WithC5_def, harmonicH2_def, harmonicH3_def, harmonicH4_def,
    harmonicH2_def, harmonicH3_def, harmonicH4_def, reflectZ_apply]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- `phi0WithC5 c₅` is invariant under `reflectY`. -/
lemma phi0WithC5_comp_reflectY (c₅ : ℝ) (X : R3) :
    phi0WithC5 c₅ (reflectY X) = phi0WithC5 c₅ X := by
  rw [phi0WithC5_def, phi0WithC5_def, harmonicH2_def, harmonicH3_def, harmonicH4_def,
    harmonicH2_def, harmonicH3_def, harmonicH4_def, reflectY_apply]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-! ### Cartesian Gradient, Smoothness, and Hessian of `phi0WithC5` and `phi0` -/

/-- Coordinate projection `R3 →L[ℝ] ℝ` onto index `i : Fin 3`. -/
noncomputable def coordCLM (i : Fin 3) : R3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

lemma coordCLM_def (i : Fin 3) :
    coordCLM i = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap := by
  unfold coordCLM; rfl

@[simp]
lemma coordCLM_apply (i : Fin 3) (v : R3) : coordCLM i v = v i := by
  unfold coordCLM; rfl

/-- Expanded Cartesian formula for `phi0WithC5 c₅`. -/
lemma phi0WithC5_apply_coords (c₅ : ℝ) (X : R3) :
    phi0WithC5 c₅ X =
      (9 / 16 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) ^ 2 + (15 / 8 : ℝ) * (X 0 ^ 3 - 3 * X 0 * X 1 ^ 2) -
        (9 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) * X 2 ^ 2 -
        c₅ * (X 0 ^ 2 + X 1 ^ 2 - 2 * X 2 ^ 2) + (3 / 2 : ℝ) * X 2 ^ 4 := by
  rw [phi0WithC5_def, harmonicH2_def, harmonicH3_def, harmonicH4_def]
  ring

/-- `phi0WithC5 c₅` is smooth (`C^∞`) on `R3`. -/
lemma phi0WithC5_contDiff (c₅ : ℝ) : ContDiff ℝ ⊤ (phi0WithC5 c₅) := by
  have heq : phi0WithC5 c₅ = fun X : R3 ↦
      (9 / 16 : ℝ) * (coordCLM 0 X ^ 2 + coordCLM 1 X ^ 2) ^ 2 +
        (15 / 8 : ℝ) * (coordCLM 0 X ^ 3 - 3 * coordCLM 0 X * coordCLM 1 X ^ 2) -
        (9 / 2 : ℝ) * (coordCLM 0 X ^ 2 + coordCLM 1 X ^ 2) * coordCLM 2 X ^ 2 -
        c₅ * (coordCLM 0 X ^ 2 + coordCLM 1 X ^ 2 - 2 * coordCLM 2 X ^ 2) +
        (3 / 2 : ℝ) * coordCLM 2 X ^ 4 :=
    funext (phi0WithC5_apply_coords c₅)
  rw [heq]
  have h0 : ContDiff ℝ ⊤ (coordCLM 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordCLM 1) := (coordCLM 1).contDiff
  have h2 : ContDiff ℝ ⊤ (coordCLM 2) := (coordCLM 2).contDiff
  fun_prop

/-- `phi0` is smooth (`C^∞`) on `R3`. -/
lemma phi0_contDiff : ContDiff ℝ ⊤ phi0 := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact phi0WithC5_contDiff _

/-- The `x`-partial derivative `∂_x (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Dx (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 32 : ℝ) * (72 * X 0 * (X 0 ^ 2 + X 1 ^ 2) + 180 * (X 0 ^ 2 - X 1 ^ 2) -
    288 * X 0 * X 2 ^ 2 - 64 * c₅ * X 0)

/-- The `y`-partial derivative `∂_y (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Dy (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 32 : ℝ) * (2 * X 1 * (36 * (X 0 ^ 2 + X 1 ^ 2) - 180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅))

/-- The `z`-partial derivative `∂_z (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Dz (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 32 : ℝ) * (4 * X 2 * (48 * X 2 ^ 2 - 72 * (X 0 ^ 2 + X 1 ^ 2) + 32 * c₅))

lemma phi0WithC5Dx_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Dx c₅ X = (1 / 32 : ℝ) * (72 * X 0 * (X 0 ^ 2 + X 1 ^ 2) +
      180 * (X 0 ^ 2 - X 1 ^ 2) - 288 * X 0 * X 2 ^ 2 - 64 * c₅ * X 0) := by
  unfold phi0WithC5Dx; rfl

lemma phi0WithC5Dy_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Dy c₅ X = (1 / 32 : ℝ) * (2 * X 1 * (36 * (X 0 ^ 2 + X 1 ^ 2) -
      180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅)) := by
  unfold phi0WithC5Dy; rfl

lemma phi0WithC5Dz_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Dz c₅ X = (1 / 32 : ℝ) * (4 * X 2 * (48 * X 2 ^ 2 -
      72 * (X 0 ^ 2 + X 1 ^ 2) + 32 * c₅)) := by
  unfold phi0WithC5Dz; rfl

/-- Explicit `HasFDerivAt` for `phi0WithC5 c₅` in Cartesian coordinates. -/
theorem hasFDerivAt_phi0WithC5 (c₅ : ℝ) (X : R3) :
    HasFDerivAt (phi0WithC5 c₅)
      (phi0WithC5Dx c₅ X • coordCLM 0 + phi0WithC5Dy c₅ X • coordCLM 1 +
        phi0WithC5Dz c₅ X • coordCLM 2) X := by
  have heq : phi0WithC5 c₅ = fun Y : R3 ↦
      (9 / 16 : ℝ) * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2) ^ 2 +
        (15 / 8 : ℝ) * (coordCLM 0 Y ^ 3 - 3 * coordCLM 0 Y * coordCLM 1 Y ^ 2) -
        (9 / 2 : ℝ) * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2) * coordCLM 2 Y ^ 2 -
        c₅ * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2 - 2 * coordCLM 2 Y ^ 2) +
        (3 / 2 : ℝ) * coordCLM 2 Y ^ 4 :=
    funext (phi0WithC5_apply_coords c₅)
  rw [heq]
  have d0 := (coordCLM 0).hasFDerivAt (x := X)
  have d1 := (coordCLM 1).hasFDerivAt (x := X)
  have d2 := (coordCLM 2).hasFDerivAt (x := X)
  have dr2 := (d0.pow 2).add (d1.pow 2)
  have h1 := ((dr2.pow 2).const_mul (9 / 16 : ℝ))
  have h2 := (((d0.pow 3).sub (((d0.const_mul 3).mul (d1.pow 2)))).const_mul (15 / 8 : ℝ))
  have h3 := ((dr2.const_mul (9 / 2 : ℝ)).mul (d2.pow 2))
  have h4 := ((dr2.sub ((d2.pow 2).const_mul 2)).const_mul c₅)
  have h5 := ((d2.pow 4).const_mul (3 / 2 : ℝ))
  convert (((h1.add h2).sub h3).sub h4).add h5 using 1
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.add_apply,
    smul_eq_mul, coordCLM_apply, phi0WithC5Dx_def, phi0WithC5Dy_def, phi0WithC5Dz_def]
  ring

/-- Exact Cartesian formula for `fderiv ℝ (phi0WithC5 c₅) X`. -/
theorem fderiv_phi0WithC5 (c₅ : ℝ) (X : R3) :
    fderiv ℝ (phi0WithC5 c₅) X =
      phi0WithC5Dx c₅ X • coordCLM 0 + phi0WithC5Dy c₅ X • coordCLM 1 +
        phi0WithC5Dz c₅ X • coordCLM 2 :=
  (hasFDerivAt_phi0WithC5 c₅ X).fderiv

/-- Exact Cartesian formula for `fderiv ℝ phi0 X`. -/
theorem fderiv_phi0 (X : R3) :
    fderiv ℝ phi0 X =
      phi0WithC5Dx (-(5 / 32 : ℝ)) X • coordCLM 0 +
        phi0WithC5Dy (-(5 / 32 : ℝ)) X • coordCLM 1 +
        phi0WithC5Dz (-(5 / 32 : ℝ)) X • coordCLM 2 := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact fderiv_phi0WithC5 _ X

/-- Explicit `HasFDerivAt` for `phi0` in Cartesian coordinates. -/
theorem hasFDerivAt_phi0 (X : R3) :
    HasFDerivAt phi0
      (phi0WithC5Dx (-(5 / 32 : ℝ)) X • coordCLM 0 +
        phi0WithC5Dy (-(5 / 32 : ℝ)) X • coordCLM 1 +
        phi0WithC5Dz (-(5 / 32 : ℝ)) X • coordCLM 2) X := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact hasFDerivAt_phi0WithC5 _ X

/-- `fderiv ℝ (phi0WithC5 c₅) X = 0` iff all three Cartesian partial derivatives vanish. -/
theorem fderiv_phi0WithC5_eq_zero_iff (c₅ : ℝ) (X : R3) :
    fderiv ℝ (phi0WithC5 c₅) X = 0 ↔
      phi0WithC5Dx c₅ X = 0 ∧ phi0WithC5Dy c₅ X = 0 ∧ phi0WithC5Dz c₅ X = 0 := by
  rw [fderiv_phi0WithC5]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun L : R3 →L[ℝ] ℝ ↦ L (vec3 1 0 0)) h
    · simpa using congrArg (fun L : R3 →L[ℝ] ℝ ↦ L (vec3 0 1 0)) h
    · simpa using congrArg (fun L : R3 →L[ℝ] ℝ ↦ L (vec3 0 0 1)) h
  · rintro ⟨hx, hy, hz⟩
    rw [hx, hy, hz]
    simp

/-- `fderiv ℝ phi0 X = 0` iff the three `Φ₀` Cartesian partial derivatives vanish. -/
theorem fderiv_phi0_eq_zero_iff (X : R3) :
    fderiv ℝ phi0 X = 0 ↔
      72 * X 0 * (X 0 ^ 2 + X 1 ^ 2) + 180 * (X 0 ^ 2 - X 1 ^ 2) -
          288 * X 0 * X 2 ^ 2 + 10 * X 0 = 0 ∧
        2 * X 1 * (36 * (X 0 ^ 2 + X 1 ^ 2) - 180 * X 0 - 144 * X 2 ^ 2 + 5) = 0 ∧
        4 * X 2 * (48 * X 2 ^ 2 - 72 * (X 0 ^ 2 + X 1 ^ 2) - 5) = 0 := by
  rw [← phi0WithC5_neg_five_thirtytwo, fderiv_phi0WithC5_eq_zero_iff,
    phi0WithC5Dx_def, phi0WithC5Dy_def, phi0WithC5Dz_def]
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hz⟩
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Second partial derivative `∂²_{xx} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hxx (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 16 : ℝ) * (108 * X 0 ^ 2 + 36 * X 1 ^ 2 + 180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅)

/-- Second partial derivative `∂²_{xy} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hxy (X : R3) : ℝ :=
  (1 / 16 : ℝ) * (72 * X 0 * X 1 - 180 * X 1)

/-- Second partial derivative `∂²_{xz} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hxz (X : R3) : ℝ :=
  -18 * X 0 * X 2

/-- Second partial derivative `∂²_{yy} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hyy (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 16 : ℝ) * (36 * X 0 ^ 2 + 108 * X 1 ^ 2 - 180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅)

/-- Second partial derivative `∂²_{yz} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hyz (X : R3) : ℝ :=
  -18 * X 1 * X 2

/-- Second partial derivative `∂²_{zz} (phi0WithC5 c₅)`. -/
noncomputable def phi0WithC5Hzz (c₅ : ℝ) (X : R3) : ℝ :=
  (1 / 16 : ℝ) * (288 * X 2 ^ 2 - 144 * (X 0 ^ 2 + X 1 ^ 2) + 64 * c₅)

lemma phi0WithC5Hxx_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Hxx c₅ X =
      (1 / 16 : ℝ) * (108 * X 0 ^ 2 + 36 * X 1 ^ 2 + 180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅) := by
  unfold phi0WithC5Hxx; rfl

lemma phi0WithC5Hxy_def (X : R3) :
    phi0WithC5Hxy X = (1 / 16 : ℝ) * (72 * X 0 * X 1 - 180 * X 1) := by
  unfold phi0WithC5Hxy; rfl

lemma phi0WithC5Hxz_def (X : R3) : phi0WithC5Hxz X = -18 * X 0 * X 2 := by
  unfold phi0WithC5Hxz; rfl

lemma phi0WithC5Hyy_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Hyy c₅ X =
      (1 / 16 : ℝ) * (36 * X 0 ^ 2 + 108 * X 1 ^ 2 - 180 * X 0 - 144 * X 2 ^ 2 - 32 * c₅) := by
  unfold phi0WithC5Hyy; rfl

lemma phi0WithC5Hyz_def (X : R3) : phi0WithC5Hyz X = -18 * X 1 * X 2 := by
  unfold phi0WithC5Hyz; rfl

lemma phi0WithC5Hzz_def (c₅ : ℝ) (X : R3) :
    phi0WithC5Hzz c₅ X =
      (1 / 16 : ℝ) * (288 * X 2 ^ 2 - 144 * (X 0 ^ 2 + X 1 ^ 2) + 64 * c₅) := by
  unfold phi0WithC5Hzz; rfl

private lemma hasFDerivAt_phi0WithC5Dx (c₅ : ℝ) (X : R3) :
    HasFDerivAt (phi0WithC5Dx c₅)
      (phi0WithC5Hxx c₅ X • coordCLM 0 + phi0WithC5Hxy X • coordCLM 1 +
        phi0WithC5Hxz X • coordCLM 2) X := by
  have heq : phi0WithC5Dx c₅ = fun Y : R3 ↦
      (1 / 32 : ℝ) * (72 * coordCLM 0 Y * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2) +
        180 * (coordCLM 0 Y ^ 2 - coordCLM 1 Y ^ 2) -
        288 * coordCLM 0 Y * coordCLM 2 Y ^ 2 - 64 * c₅ * coordCLM 0 Y) :=
    funext (phi0WithC5Dx_def c₅)
  rw [heq]
  have d0 := (coordCLM 0).hasFDerivAt (x := X)
  have d1 := (coordCLM 1).hasFDerivAt (x := X)
  have d2 := (coordCLM 2).hasFDerivAt (x := X)
  have dr2 := (d0.pow 2).add (d1.pow 2)
  have ha := ((d0.const_mul 72).mul dr2).add (((d0.pow 2).sub (d1.pow 2)).const_mul 180)
  have hb := (ha.sub ((d0.const_mul 288).mul (d2.pow 2))).sub (d0.const_mul (64 * c₅))
  convert hb.const_mul (1 / 32 : ℝ) using 1
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, smul_eq_mul,
    coordCLM_apply, phi0WithC5Hxx_def, phi0WithC5Hxy_def, phi0WithC5Hxz_def]
  ring

private lemma hasFDerivAt_phi0WithC5Dy (c₅ : ℝ) (X : R3) :
    HasFDerivAt (phi0WithC5Dy c₅)
      (phi0WithC5Hxy X • coordCLM 0 + phi0WithC5Hyy c₅ X • coordCLM 1 +
        phi0WithC5Hyz X • coordCLM 2) X := by
  have heq : phi0WithC5Dy c₅ = fun Y : R3 ↦
      (1 / 32 : ℝ) * (2 * coordCLM 1 Y * (36 * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2) -
        180 * coordCLM 0 Y - 144 * coordCLM 2 Y ^ 2 - 32 * c₅)) :=
    funext (phi0WithC5Dy_def c₅)
  rw [heq]
  have d0 := (coordCLM 0).hasFDerivAt (x := X)
  have d1 := (coordCLM 1).hasFDerivAt (x := X)
  have d2 := (coordCLM 2).hasFDerivAt (x := X)
  have dr2 := ((d0.pow 2).add (d1.pow 2)).const_mul 36
  have hinner := ((dr2.sub (d0.const_mul 180)).sub ((d2.pow 2).const_mul 144)).sub_const (32 * c₅)
  convert (((d1.const_mul 2).mul hinner).const_mul (1 / 32 : ℝ)) using 1
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    coordCLM_apply, phi0WithC5Hxy_def, phi0WithC5Hyy_def, phi0WithC5Hyz_def]
  ring

private lemma hasFDerivAt_phi0WithC5Dz (c₅ : ℝ) (X : R3) :
    HasFDerivAt (phi0WithC5Dz c₅)
      (phi0WithC5Hxz X • coordCLM 0 + phi0WithC5Hyz X • coordCLM 1 +
        phi0WithC5Hzz c₅ X • coordCLM 2) X := by
  have heq : phi0WithC5Dz c₅ = fun Y : R3 ↦
      (1 / 32 : ℝ) * (4 * coordCLM 2 Y * (48 * coordCLM 2 Y ^ 2 -
        72 * (coordCLM 0 Y ^ 2 + coordCLM 1 Y ^ 2) + 32 * c₅)) :=
    funext (phi0WithC5Dz_def c₅)
  rw [heq]
  have d0 := (coordCLM 0).hasFDerivAt (x := X)
  have d1 := (coordCLM 1).hasFDerivAt (x := X)
  have d2 := (coordCLM 2).hasFDerivAt (x := X)
  have dr2 := ((d0.pow 2).add (d1.pow 2)).const_mul 72
  have hinner := (((d2.pow 2).const_mul 48).sub dr2).add_const (32 * c₅)
  convert (((d2.const_mul 4).mul hinner).const_mul (1 / 32 : ℝ)) using 1
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    coordCLM_apply, phi0WithC5Hxz_def, phi0WithC5Hyz_def, phi0WithC5Hzz_def]
  ring

/-- Exact formula for `fderiv ℝ (fderiv ℝ (phi0WithC5 c₅)) X v w`. -/
theorem fderiv_fderiv_phi0WithC5_apply (c₅ : ℝ) (X v w : R3) :
    fderiv ℝ (fderiv ℝ (phi0WithC5 c₅)) X v w =
      (phi0WithC5Hxx c₅ X * v 0 + phi0WithC5Hxy X * v 1 + phi0WithC5Hxz X * v 2) * w 0 +
      (phi0WithC5Hxy X * v 0 + phi0WithC5Hyy c₅ X * v 1 + phi0WithC5Hyz X * v 2) * w 1 +
      (phi0WithC5Hxz X * v 0 + phi0WithC5Hyz X * v 1 + phi0WithC5Hzz c₅ X * v 2) * w 2 := by
  have hfn : fderiv ℝ (phi0WithC5 c₅) = fun Y ↦
      phi0WithC5Dx c₅ Y • coordCLM 0 + phi0WithC5Dy c₅ Y • coordCLM 1 +
        phi0WithC5Dz c₅ Y • coordCLM 2 :=
    funext (fderiv_phi0WithC5 c₅)
  have hd : HasFDerivAt (fderiv ℝ (phi0WithC5 c₅))
      ((phi0WithC5Hxx c₅ X • coordCLM 0 + phi0WithC5Hxy X • coordCLM 1 +
          phi0WithC5Hxz X • coordCLM 2).smulRight (coordCLM 0) +
        (phi0WithC5Hxy X • coordCLM 0 + phi0WithC5Hyy c₅ X • coordCLM 1 +
          phi0WithC5Hyz X • coordCLM 2).smulRight (coordCLM 1) +
        (phi0WithC5Hxz X • coordCLM 0 + phi0WithC5Hyz X • coordCLM 1 +
          phi0WithC5Hzz c₅ X • coordCLM 2).smulRight (coordCLM 2)) X := by
    rw [hfn]
    exact (((hasFDerivAt_phi0WithC5Dx c₅ X).smul_const (coordCLM 0)).add
      ((hasFDerivAt_phi0WithC5Dy c₅ X).smul_const (coordCLM 1))).add
      ((hasFDerivAt_phi0WithC5Dz c₅ X).smul_const (coordCLM 2))
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    coordCLM_apply]

/-- Explicit Cartesian formula for `hessianQuadraticForm (phi0WithC5 c₅) X v`. -/
theorem hessianQuadraticForm_phi0WithC5_apply (c₅ : ℝ) (X v : R3) :
    hessianQuadraticForm (phi0WithC5 c₅) X v =
      phi0WithC5Hxx c₅ X * v 0 ^ 2 + phi0WithC5Hyy c₅ X * v 1 ^ 2 +
        phi0WithC5Hzz c₅ X * v 2 ^ 2 + 2 * phi0WithC5Hxy X * v 0 * v 1 +
        2 * phi0WithC5Hxz X * v 0 * v 2 + 2 * phi0WithC5Hyz X * v 1 * v 2 := by
  rw [hessianQuadraticForm_apply, fderiv_fderiv_phi0WithC5_apply]
  ring

/-- Explicit Hessian quadratic form on the symmetry plane `y = 0` (`X 1 = 0`). -/
theorem hessianQuadraticForm_phi0WithC5_of_y_zero (c₅ : ℝ) {X : R3} (hY : X 1 = 0) (v : R3) :
    hessianQuadraticForm (phi0WithC5 c₅) X v =
      phi0WithC5Hxx c₅ X * v 0 ^ 2 + 2 * phi0WithC5Hxz X * v 0 * v 2 +
        phi0WithC5Hzz c₅ X * v 2 ^ 2 + phi0WithC5Hyy c₅ X * v 1 ^ 2 := by
  rw [hessianQuadraticForm_phi0WithC5_apply, phi0WithC5Hxy_def, phi0WithC5Hyz_def, hY]
  ring

/-- Explicit Hessian matrix entries of `phi0WithC5 c₅` in the standard basis `basisFun`. -/
theorem hessianMatrix_phi0WithC5_entry (c₅ : ℝ) (X : R3) (i j : Fin 3) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (hessianOperator (phi0WithC5 c₅) X).toLinearMap i j =
      ![![phi0WithC5Hxx c₅ X, phi0WithC5Hxy X, phi0WithC5Hxz X],
        ![phi0WithC5Hxy X, phi0WithC5Hyy c₅ X, phi0WithC5Hyz X],
        ![phi0WithC5Hxz X, phi0WithC5Hyz X, phi0WithC5Hzz c₅ X]] i j := by
  rw [OrthonormalBasis.toMatrix_hessianOperator_apply, fderiv_fderiv_phi0WithC5_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- Explicit Hessian quadratic form of `phi0`. -/
theorem hessianQuadraticForm_phi0_apply (X v : R3) :
    hessianQuadraticForm phi0 X v =
      phi0WithC5Hxx (-(5 / 32 : ℝ)) X * v 0 ^ 2 +
        phi0WithC5Hyy (-(5 / 32 : ℝ)) X * v 1 ^ 2 +
        phi0WithC5Hzz (-(5 / 32 : ℝ)) X * v 2 ^ 2 +
        2 * phi0WithC5Hxy X * v 0 * v 1 + 2 * phi0WithC5Hxz X * v 0 * v 2 +
        2 * phi0WithC5Hyz X * v 1 * v 2 := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact hessianQuadraticForm_phi0WithC5_apply _ X v

/-- Explicit Hessian matrix entries of `phi0` in the standard basis `basisFun`. -/
theorem hessianMatrix_phi0_entry (X : R3) (i j : Fin 3) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (hessianOperator phi0 X).toLinearMap i j =
      ![![phi0WithC5Hxx (-(5 / 32 : ℝ)) X, phi0WithC5Hxy X, phi0WithC5Hxz X],
        ![phi0WithC5Hxy X, phi0WithC5Hyy (-(5 / 32 : ℝ)) X, phi0WithC5Hyz X],
        ![phi0WithC5Hxz X, phi0WithC5Hyz X, phi0WithC5Hzz (-(5 / 32 : ℝ)) X]] i j := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact hessianMatrix_phi0WithC5_entry _ X i j

/-! ### Diagonalizing `y = 0` Hessians, Symmetry Transfer, and Positive Scaling -/

private noncomputable def shearYZeroEquiv (hxx hxz : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] R3 where
  toFun u := vec3 (u 0 - (hxz / hxx) * u 2) (u 1) (u 2)
  invFun v := ![v 0 + (hxz / hxx) * v 2, v 1, v 2]
  map_add' u₁ u₂ := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp; ring
  left_inv u := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

private noncomputable def isometryEquivYZero {Q : QuadraticForm ℝ R3}
    {hxx hyy hxz hzz : ℝ} (hxx_ne : hxx ≠ 0)
    (hQ : ∀ v : R3, Q v = hxx * v 0 ^ 2 + 2 * hxz * v 0 * v 2 + hzz * v 2 ^ 2 + hyy * v 1 ^ 2) :
    (QuadraticMap.weightedSumSquares ℝ ![hxx, hyy, (hxx * hzz - hxz ^ 2) / hxx]).IsometryEquiv
      Q where
  toLinearEquiv := shearYZeroEquiv hxx hxz
  map_app' u := by
    rw [hQ]
    simp only [shearYZeroEquiv, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul]
    field_simp
    ring

/-- On the symmetry plane `y = 0`, nonvanishing of `hxx`, `hyy`, and the `2 × 2` determinant
`hxx * hzz - hxz²` proves nondegeneracy of a critical point without computing eigenvalues. -/
theorem isNondegenerateCriticalPoint_of_hessian_yZero {f : R3 → ℝ} {X : R3}
    (hf : ContDiffAt ℝ 2 f X) (hcrit : fderiv ℝ f X = 0)
    {hxx hyy hxz hzz : ℝ} (hxx_ne : hxx ≠ 0) (hyy_ne : hyy ≠ 0)
    (hdet_ne : hxx * hzz - hxz ^ 2 ≠ 0)
    (hQ : ∀ v : R3, hessianQuadraticForm f X v =
      hxx * v 0 ^ 2 + 2 * hxz * v 0 * v 2 + hzz * v 2 ^ 2 + hyy * v 1 ^ 2) :
    IsNondegenerateCriticalPoint f X := by
  rw [isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
  refine ⟨hf, hcrit, ?_⟩
  let iso := isometryEquivYZero hxx_ne hQ
  refine (iso.nondegenerate_iff).1 (QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_)
  fin_cases i
  · exact hxx_ne.isUnit.isRegular
  · exact hyy_ne.isUnit.isRegular
  · exact (div_ne_zero hdet_ne hxx_ne).isUnit.isRegular

/-- On the symmetry plane `y = 0`, completing the square computes `morseIndex f X` directly from
the signs of `hxx`, `hyy`, and `(hxx * hzz - hxz²) / hxx`. -/
theorem morseIndex_of_hessian_yZero {f : R3 → ℝ} {X : R3}
    {hxx hyy hxz hzz : ℝ} (hxx_ne : hxx ≠ 0)
    (hQ : ∀ v : R3, hessianQuadraticForm f X v =
      hxx * v 0 ^ 2 + 2 * hxz * v 0 * v 2 + hzz * v 2 ^ 2 + hyy * v 1 ^ 2) :
    morseIndex f X =
      (if hxx < 0 then 1 else 0) + (if hyy < 0 then 1 else 0) +
        (if (hxx * hzz - hxz ^ 2) / hxx < 0 then 1 else 0) := by
  classical
  let iso := isometryEquivYZero hxx_ne hQ
  rw [morseIndex_def, QuadraticMap.Equivalent.sigNeg_eq ⟨iso.symm⟩,
    QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  by_cases h1 : hxx < 0 <;> by_cases h2 : hyy < 0 <;>
    by_cases h3 : (hxx * hzz - hxz ^ 2) / hxx < 0 <;> simp [h1, h2, h3]

/-- A `rotTwoPiThird`-invariant `C²` function transfers `fderiv = 0` along
`rotTwoPiThird^[k]`. -/
lemma fderiv_rotTwoPiThird_iterate_eq_zero_iff {f : R3 → ℝ}
    (hf : Differentiable ℝ f) (hinv : ∀ X, f (rotTwoPiThird X) = f X) (k : ℕ) (X : R3) :
    fderiv ℝ f (rotTwoPiThird^[k] X) = 0 ↔ fderiv ℝ f X = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hc : f ∘ rotTwoPiThird.toContinuousLinearEquiv = f := funext hinv
    have hL : (fderiv ℝ (rotTwoPiThird.toContinuousLinearEquiv : R3 → R3)
        (rotTwoPiThird^[n] X)).IsInvertible := by
      rw [rotTwoPiThird.toContinuousLinearEquiv.fderiv]
      exact ⟨rotTwoPiThird.toContinuousLinearEquiv, rfl⟩
    have hcomp := TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible (hf _) hL
    have hfn : rotTwoPiThird (rotTwoPiThird^[n] X) =
        rotTwoPiThird.toContinuousLinearEquiv (rotTwoPiThird^[n] X) := rfl
    rw [Function.iterate_succ_apply', hfn, ← hcomp, hc, ih]

/-- A `rotTwoPiThird`-invariant `C²` function transfers nondegenerate critical points along
`rotTwoPiThird^[k]`. -/
lemma isNondegenerateCriticalPoint_rotTwoPiThird_iterate {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hinv : ∀ X, f (rotTwoPiThird X) = f X) (k : ℕ) (X : R3) :
    IsNondegenerateCriticalPoint f (rotTwoPiThird^[k] X) ↔ IsNondegenerateCriticalPoint f X := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hc : f ∘ rotTwoPiThird.toContinuousLinearEquiv = f := funext hinv
    have hL : (fderiv ℝ (rotTwoPiThird.toContinuousLinearEquiv : R3 → R3)
        (rotTwoPiThird^[n] X)).IsInvertible := by
      rw [rotTwoPiThird.toContinuousLinearEquiv.fderiv]
      exact ⟨rotTwoPiThird.toContinuousLinearEquiv, rfl⟩
    have heq := isNondegenerateCriticalPoint_comp_iff (hf.contDiffAt)
      rotTwoPiThird.toContinuousLinearEquiv.contDiff.contDiffAt hL
    have hfn : rotTwoPiThird (rotTwoPiThird^[n] X) =
        rotTwoPiThird.toContinuousLinearEquiv (rotTwoPiThird^[n] X) := rfl
    rw [Function.iterate_succ_apply', hfn, ← ih, ← heq, hc]

/-- A `reflectZ`-invariant `C²` function transfers nondegenerate critical points across
`z ↦ -z`. -/
lemma isNondegenerateCriticalPoint_reflectZ_iff {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hinv : ∀ X, f (reflectZ X) = f X) (X : R3) :
    IsNondegenerateCriticalPoint f (reflectZ X) ↔ IsNondegenerateCriticalPoint f X := by
  have hc : f ∘ reflectZ.toContinuousLinearEquiv = f := funext hinv
  have hL : (fderiv ℝ (reflectZ.toContinuousLinearEquiv : R3 → R3) X).IsInvertible := by
    rw [reflectZ.toContinuousLinearEquiv.fderiv]
    exact ⟨reflectZ.toContinuousLinearEquiv, rfl⟩
  have heq := isNondegenerateCriticalPoint_comp_iff (hf.contDiffAt)
    reflectZ.toContinuousLinearEquiv.contDiff.contDiffAt hL
  have hfn : reflectZ X = reflectZ.toContinuousLinearEquiv X := rfl
  rw [hfn, ← heq, hc]

private lemma morseIndex_comp_linearEquiv {f : R3 → ℝ} (L : R3 ≃L[ℝ] R3)
    (hinv : ∀ X, f (L X) = f X) (X : R3) :
    morseIndex f (L X) = morseIndex f X := by
  have hc : f ∘ L = f := funext hinv
  have hq : hessianQuadraticForm (f ∘ L) X = (hessianQuadraticForm f (L X)).comp L.toLinearMap :=
    ContinuousLinearEquiv.hessianQuadraticForm_comp L f X
  conv_rhs => rw [← hc]
  rw [morseIndex_def, morseIndex_def, hq]
  exact QuadraticMap.Equivalent.sigNeg_eq
    ⟨QuadraticMap.isometryEquivOfCompLinearEquiv
      (hessianQuadraticForm f (L X)) L.toLinearEquiv⟩

/-- A `rotTwoPiThird`-invariant function preserves `morseIndex` along `rotTwoPiThird^[k]`. -/
lemma morseIndex_rotTwoPiThird_iterate {f : R3 → ℝ}
    (hinv : ∀ X, f (rotTwoPiThird X) = f X) (k : ℕ) (X : R3) :
    morseIndex f (rotTwoPiThird^[k] X) = morseIndex f X := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hfn : rotTwoPiThird (rotTwoPiThird^[n] X) =
        rotTwoPiThird.toContinuousLinearEquiv (rotTwoPiThird^[n] X) := rfl
    rw [Function.iterate_succ_apply', hfn,
      morseIndex_comp_linearEquiv rotTwoPiThird.toContinuousLinearEquiv hinv, ih]

/-- A `reflectZ`-invariant function preserves `morseIndex` across `z ↦ -z`. -/
lemma morseIndex_reflectZ {f : R3 → ℝ}
    (hinv : ∀ X, f (reflectZ X) = f X) (X : R3) :
    morseIndex f (reflectZ X) = morseIndex f X := by
  have hfn : reflectZ X = reflectZ.toContinuousLinearEquiv X := rfl
  rw [hfn]
  exact morseIndex_comp_linearEquiv reflectZ.toContinuousLinearEquiv hinv X

/-- Scaling a function on a finite-dimensional real normed space by a nonzero constant `c ≠ 0`
preserves nondegenerate critical points. -/
theorem isNondegenerateCriticalPoint_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {c : ℝ} (hc : c ≠ 0) {x : E} :
    IsNondegenerateCriticalPoint (fun y ↦ c * f y) x ↔ IsNondegenerateCriticalPoint f x := by
  have hfn : (fun y ↦ c * f y) = c • f := rfl
  rw [hfn, isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate,
    isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h
      have hinv : f = c⁻¹ • (c • f) := by
        ext y
        simp [hc]
      rw [hinv]
      exact h.const_smul c⁻¹
    · intro h
      exact h.const_smul c
  · rw [fderiv_const_smul_field]
    simp [hc]
  · rw [hessianQuadraticForm_smul, QuadraticMap.nondegenerate_iff_radical_eq_bot,
      QuadraticMap.nondegenerate_iff_radical_eq_bot,
      QuadraticMap.radical_eq_ker_polarBilin, QuadraticMap.radical_eq_ker_polarBilin]
    have hker : (c • hessianQuadraticForm f x).polarBilin.ker =
        (hessianQuadraticForm f x).polarBilin.ker := by
      ext u
      simp [LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul, hc]
    rw [hker]

/-- Scaling a function on a real normed space by a positive constant `c > 0` preserves
`morseIndex`. -/
theorem morseIndex_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ} (hc : 0 < c) (x : E) :
    morseIndex (fun y ↦ c * f y) x = morseIndex f x := by
  have hfn : (fun y ↦ c * f y) = c • f := rfl
  rw [hfn, morseIndex_def, morseIndex_def, hessianQuadraticForm_smul,
    QuadraticForm.sigNeg_smul_of_pos _ hc]

end Papers.arxiv_2607_27197
