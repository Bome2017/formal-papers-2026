module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony A. Ruffa and Bourama Toni,
   "A Finitely Generated Module Representation of the Bickley-Naylor Functions",
   arXiv:2606.26415v1, https://arxiv.org/abs/2606.26415v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
public import Papers.arxiv_2606_26415.TripleIntegral

/-!
# The `3 × 3` Bickley–Naylor Linear System and Closed Forms for `Ki_1`, `Ki_2`, `Ki_3`, `Ki_4`

Closed-form Modified Bessel–Struve representation of `Ki_1`, assembly and invertibility of the
`3 × 3` linear system for `(Ki_2, Ki_3, Ki_4)` with constant determinant `12`, explicit solutions
and `ℝ[X]`-linear combinations for `Ki_2`, `Ki_3`, and `Ki_4` in terms of
`{1, K_0, K_1, A}`, and discrepancy witnesses for the two printed polynomial-coefficient variants in
Corollary 1 of Anthony A. Ruffa and Bourama Toni, *A Finitely Generated Module Representation of
the Bickley-Naylor Functions* (`arXiv:2606.26415v1`, `sn-article.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2606_26415`.

* `besselStruveA`, `besselStruveA_def`, `besselStruveA_pos`, `contDiffOn_besselStruveA_Ioi`: the
  combined modified Bessel–Struve function `A(x) = K_0(x) * L_{-1}(x) + K_1(x) * L_0(x)`, its
  strict positivity on `(0, ∞)`, and its `C^∞` smoothness on `(0, ∞)`.
* `bickleyNaylor_one`, `bickleyNaylor_one_eq_trig_and_besselStruve`,
  `bickleyNaylor_one_eq_besselStruveA`, `bickleyPolyC1`, `bickleyPolyP1`,
  `bickleyNaylor_one_eq_poly`: Bessel–Struve identity and `ℝ[X]` representation for `Ki_1(x)`.
* `bickleyNaylor_system_eqs`, `bickleySystemMatrix`, `det_bickleySystemMatrix`,
  `isUnit_det_bickleySystemMatrix`, `bickleyUnknownVec`, `bickleySystemMatrix_mulVec_eq_ki1`,
  `bickleySystemMatrix_mulVec_eq_besselStruveA`, `bickleySystemMatrix_mulVec_injective`,
  `eq_bickleyUnknownVec_of_mulVec_eq`: the `3 × 3` linear system for `(Ki_2(x), Ki_3(x), Ki_4(x))`,
  its constant determinant `12`, and solution uniqueness.
* `bickleyNaylor_two_eq_sub_bickleyNaylor_one`, `bickleyNaylor_two`, `bickleyNaylor_three`,
  `bickleyNaylor_four`, `bickleyNaylor_two_eq_poly`, `bickleyNaylor_three_eq_poly`,
  `bickleyNaylor_four_eq_poly`: explicit Bessel–Struve formulas and `ℝ[X]`-polynomial
  representations for `Ki_2`, `Ki_3`, and `Ki_4`.
* `bickleyPolyQ3Literal`, `bickleyNaylor_three_ne_literal_Q3`,
  `bickleyNaylor_three_ne_literal_Q3_at_one`, `bickleyPolyP4Literal`,
  `bickleyNaylor_four_ne_literal_P4`, `bickleyNaylor_four_ne_literal_P4_at_one`: witnesses
  distinguishing the intended polynomial coefficients `Q_3` and `P_4` in the displayed formulas
  from the variants printed in the accompanying `where` clauses.

## Source correspondence

* `sn-article.tex` (`arXiv:2606.26415v1`):
  - Section 1, Lemma 1, Eq. (5) (`lines 121–128`):
    `bickleyNaylor_one_eq_trig_and_besselStruve`, `bickleyNaylor_one`.
  - Section 1, Remark 1, Eq. (6) (`lines 131–143`):
    `besselStruveA`, `besselStruveA_def`, `besselStruveA_pos`, `contDiffOn_besselStruveA_Ioi`,
    `bickleyNaylor_one_eq_besselStruveA`, `bickleyPolyC1`, `bickleyPolyP1`,
    `bickleyNaylor_one_eq_poly`.
  - Section 2, `3 × 3` system, Eq. (12) (`lines 237–244`) and Eq. (13) (`lines 248–274`):
    `bickleyNaylor_system_eqs`, `bickleySystemMatrix`, `det_bickleySystemMatrix`,
    `isUnit_det_bickleySystemMatrix`, `bickleyUnknownVec`, `bickleySystemMatrix_mulVec_eq_ki1`,
    `bickleySystemMatrix_mulVec_eq_besselStruveA`, `bickleySystemMatrix_mulVec_injective`,
    `eq_bickleyUnknownVec_of_mulVec_eq`.
  - Section 2, Corollary 1, Eqs. (14)–(16) (`lines 279–318`):
    `bickleyNaylor_two_eq_sub_bickleyNaylor_one`, `bickleyNaylor_two`, `bickleyNaylor_three`,
    `bickleyNaylor_four`, `bickleyPolyP2`, `bickleyPolyQ2`, `bickleyPolyC2`, `bickleyPolyP3`,
    `bickleyPolyR3`, `bickleyPolyQ3`, `bickleyPolyC3`, `bickleyPolyP4`, `bickleyPolyQ4`,
    `bickleyPolyR4`, `bickleyPolyC4`, `bickleyNaylor_two_eq_poly`, `bickleyNaylor_three_eq_poly`,
    `bickleyNaylor_four_eq_poly`.
-/

public section

noncomputable section

open Set Polynomial Real
open scoped ContDiff

namespace Papers.arxiv_2606_26415

/-! ### Combined modified Bessel–Struve function `A(x)` and closed form for `Ki_1(x)` -/

/-- The combined modified Bessel–Struve function
`A(x) = K_0(x) * L_{-1}(x) + K_1(x) * L_0(x)`. -/
@[pp_nodot]
def besselStruveA (x : ℝ) : ℝ :=
  besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x

/-- Unfolds `besselStruveA` to `K_0(x) * L_{-1}(x) + K_1(x) * L_0(x)`. -/
theorem besselStruveA_def (x : ℝ) :
    besselStruveA x = besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x := by
  rfl

/-- Strict positivity `0 < A(x)` for `0 < x`. -/
theorem besselStruveA_pos {x : ℝ} (hx : 0 < x) : 0 < besselStruveA x := by
  rw [besselStruveA_def]
  have hK0 : 0 < besselK 0 x := besselK_pos 0 hx
  have hL1 : 0 < modStruveL (-1) x := modStruveL_neg_one_pos x
  have hK1 : 0 < besselK 1 x := besselK_pos 1 hx
  have hL0 : 0 < modStruveL 0 x := modStruveL_pos (by norm_num) hx
  positivity

/-- `besselStruveA` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_besselStruveA_Ioi : ContDiffOn ℝ ∞ besselStruveA (Ioi 0) := by
  rw [funext besselStruveA_def]
  exact ((contDiffOn_besselK_Ioi 0).mul contDiff_modStruveL_neg_one.contDiffOn).add
    ((contDiffOn_besselK_Ioi 1).mul contDiff_modStruveL_zero.contDiffOn)

/-- Explicit Bessel–Struve identity for the first-order Bickley–Naylor function `Ki_1(x)` on
`(0, ∞)`: `Ki_1(x) = π / 2 - (π * x / 2) * (K_0(x) * L_{-1}(x) + K_1(x) * L_0(x))`. -/
theorem bickleyNaylor_one {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 1 x =
      π / 2 - (π * x / 2) * (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) :=
  (bickleyNaylor_one_eq_integral_Ioi_besselK_zero hx).trans
    (integral_Ioi_besselK_zero_eq_pi_div_two_sub hx)

/-- Combined secant-integral and Bessel–Struve identity for `Ki_1(x)` on `(0, ∞)`. -/
theorem bickleyNaylor_one_eq_trig_and_besselStruve {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 1 x = (∫ θ in 0..(π / 2), exp (-x / cos θ)) ∧
      (∫ θ in 0..(π / 2), exp (-x / cos θ)) =
        π / 2 - (π * x / 2) * (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  have htrig : bickleyNaylor 1 x = ∫ θ in 0..(π / 2), exp (-x / cos θ) := by
    simpa using bickleyNaylor_succ_eq_intervalIntegral_trig 0 hx.le
  exact ⟨htrig, htrig.symm.trans (bickleyNaylor_one hx)⟩

/-- Representation `Ki_1(x) = π / 2 - (π * x / 2) * A(x)` for `0 < x`. -/
theorem bickleyNaylor_one_eq_besselStruveA {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 1 x = π / 2 - (π * x / 2) * besselStruveA x := by
  rw [bickleyNaylor_one hx, besselStruveA_def]

/-- Constant polynomial `C_1(X) = π / 2` in the `ℝ[X]` representation of `Ki_1`. -/
def bickleyPolyC1 : ℝ[X] := C (π / 2)

/-- Unfolds `bickleyPolyC1`. -/
theorem bickleyPolyC1_def : bickleyPolyC1 = C (π / 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyC1 (x : ℝ) : bickleyPolyC1.eval x = π / 2 := by
  simp [bickleyPolyC1_def]

/-- Linear polynomial `P_1(X) = -(π / 2) * X` in the `ℝ[X]` representation of `Ki_1`. -/
def bickleyPolyP1 : ℝ[X] := C (-π / 2) * X

/-- Unfolds `bickleyPolyP1`. -/
theorem bickleyPolyP1_def : bickleyPolyP1 = C (-π / 2) * X := by rfl

@[simp, grind =]
theorem eval_bickleyPolyP1 (x : ℝ) : bickleyPolyP1.eval x = -(π * x / 2) := by
  simp only [bickleyPolyP1_def, eval_mul, eval_C, eval_X]
  ring

/-- Polynomial combination `Ki_1(x) = C_1(x) + P_1(x) * A(x)` for `0 < x`. -/
theorem bickleyNaylor_one_eq_poly {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 1 x = bickleyPolyC1.eval x + bickleyPolyP1.eval x * besselStruveA x := by
  rw [bickleyNaylor_one_eq_besselStruveA hx, eval_bickleyPolyC1, eval_bickleyPolyP1]
  ring

/-! ### The `3 × 3` linear system for `(Ki_2(x), Ki_3(x), Ki_4(x))` -/

/-- The three scalar equations relating `Ki_2(x)`, `Ki_3(x)`, and `Ki_4(x)` for `0 < x`, combining
the integral identity `x^2 * Ki_2(x) + 3 * x * Ki_3(x) + 3 * Ki_4(x) = x^2 * K_2(x)` with the
three-term recurrence at orders `2` and `3`. -/
theorem bickleyNaylor_system_eqs {x : ℝ} (hx : 0 < x) :
    (x ^ 2 * bickleyNaylor 2 x + 3 * x * bickleyNaylor 3 x + 3 * bickleyNaylor 4 x =
        x ^ 2 * besselK 2 x) ∧
      (2 * bickleyNaylor 3 x =
        -x * bickleyNaylor 2 x + bickleyNaylor 1 x + x * bickleyNaylor 0 x) ∧
      (3 * bickleyNaylor 4 x =
        -x * bickleyNaylor 3 x + 2 * bickleyNaylor 2 x + x * bickleyNaylor 1 x) := by
  refine ⟨sq_mul_bickleyNaylor_two_add hx, ?_, ?_⟩
  · have h2 := add_two_mul_bickleyNaylor_add_three 0 hx
    rw [Nat.zero_add, Nat.zero_add] at h2
    push_cast at h2
    linarith
  · have h3 := add_two_mul_bickleyNaylor_add_three 1 hx
    push_cast at h3
    linarith

/-- Coefficient matrix `[[x^2, 3 * x, 3], [x, 2, 0], [-2, x, 3]]` of the `3 × 3` linear system for
`(Ki_2(x), Ki_3(x), Ki_4(x))`. -/
def bickleySystemMatrix (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![x ^ 2, 3 * x, 3], ![x, 2, 0], ![-2, x, 3]]

/-- Unfolds `bickleySystemMatrix`. -/
theorem bickleySystemMatrix_def (x : ℝ) :
    bickleySystemMatrix x = Matrix.of ![![x ^ 2, 3 * x, 3], ![x, 2, 0], ![-2, x, 3]] := by
  rfl

/-- The `3 × 3` coefficient matrix `bickleySystemMatrix x` has constant determinant `12` for
every `x : ℝ`. -/
@[simp, grind =]
theorem det_bickleySystemMatrix (x : ℝ) : (bickleySystemMatrix x).det = 12 := by
  rw [bickleySystemMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The determinant of `bickleySystemMatrix x` is a unit in `ℝ` for every `x : ℝ`. -/
theorem isUnit_det_bickleySystemMatrix (x : ℝ) : IsUnit (bickleySystemMatrix x).det := by
  rw [det_bickleySystemMatrix]
  norm_num

/-- Vector `![Ki_2(x), Ki_3(x), Ki_4(x)]` of consecutive Bickley–Naylor unknowns. -/
def bickleyUnknownVec (x : ℝ) : Fin 3 → ℝ :=
  ![bickleyNaylor 2 x, bickleyNaylor 3 x, bickleyNaylor 4 x]

/-- Unfolds `bickleyUnknownVec`. -/
theorem bickleyUnknownVec_def (x : ℝ) :
    bickleyUnknownVec x = ![bickleyNaylor 2 x, bickleyNaylor 3 x, bickleyNaylor 4 x] := by
  rfl

/-- Matrix-vector form of the `3 × 3` Bickley–Naylor system in terms of `K_2`, `K_0`, and `Ki_1`
for `0 < x`. -/
theorem bickleySystemMatrix_mulVec_eq_ki1 {x : ℝ} (hx : 0 < x) :
    (bickleySystemMatrix x).mulVec (bickleyUnknownVec x) =
      ![x ^ 2 * besselK 2 x, bickleyNaylor 1 x + x * besselK 0 x, x * bickleyNaylor 1 x] := by
  obtain ⟨h1, h2, h3⟩ := bickleyNaylor_system_eqs hx
  rw [bickleyNaylor_zero] at h2
  funext i
  match i with
  | 0 =>
    simp only [Fin.isValue, bickleySystemMatrix_def, bickleyUnknownVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  | 1 =>
    simp only [Fin.isValue, bickleySystemMatrix_def, bickleyUnknownVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  | 2 =>
    simp only [Fin.isValue, bickleySystemMatrix_def, bickleyUnknownVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith

/-- Matrix-vector form of the `3 × 3` Bickley–Naylor system with `Ki_1(x)` expanded in terms of
`besselStruveA` for `0 < x`. -/
theorem bickleySystemMatrix_mulVec_eq_besselStruveA {x : ℝ} (hx : 0 < x) :
    (bickleySystemMatrix x).mulVec (bickleyUnknownVec x) =
      ![x ^ 2 * besselK 2 x,
        π / 2 + x * besselK 0 x - (π * x / 2) * besselStruveA x,
        π * x / 2 - (π * x ^ 2 / 2) * besselStruveA x] := by
  rw [bickleySystemMatrix_mulVec_eq_ki1 hx, bickleyNaylor_one_eq_besselStruveA hx]
  funext i
  match i with
  | 0 => rfl
  | 1 =>
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  | 2 =>
    simp only [Fin.isValue, Matrix.cons_val]
    ring

/-- Left-multiplication by `bickleySystemMatrix x` is injective on `Fin 3 → ℝ` for every
`x : ℝ`. -/
theorem bickleySystemMatrix_mulVec_injective (x : ℝ) :
    Function.Injective (bickleySystemMatrix x).mulVec := by
  intro v w hvw
  have h0 := congr_fun hvw 0
  have h1 := congr_fun hvw 1
  have h2 := congr_fun hvw 2
  simp only [bickleySystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hd0 : v 0 = w 0 := by linear_combination (h0 - h2 - x * h1) / 2
  have hd1 : v 1 = w 1 := by linear_combination (h1 - x * hd0) / 2
  have hd2 : v 2 = w 2 := by linear_combination (h2 + 2 * hd0 - x * hd1) / 3
  ext i
  fin_cases i <;> assumption

/-- Unique solution characterization for the `3 × 3` Bickley–Naylor linear system on `(0, ∞)`. -/
theorem eq_bickleyUnknownVec_of_mulVec_eq {x : ℝ} (hx : 0 < x) {v : Fin 3 → ℝ}
    (hv : (bickleySystemMatrix x).mulVec v =
      ![x ^ 2 * besselK 2 x,
        π / 2 + x * besselK 0 x - (π * x / 2) * besselStruveA x,
        π * x / 2 - (π * x ^ 2 / 2) * besselStruveA x]) :
    v = bickleyUnknownVec x :=
  bickleySystemMatrix_mulVec_injective x
    (hv.trans (bickleySystemMatrix_mulVec_eq_besselStruveA hx).symm)

/-! ### Explicit closed forms and `ℝ[X]` representations for `Ki_2`, `Ki_3`, and `Ki_4` -/

/-- Exact elimination identity `Ki_2(x) = x * K_1(x) - x * Ki_1(x)` for `0 < x`. -/
theorem bickleyNaylor_two_eq_sub_bickleyNaylor_one {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 2 x = x * besselK 1 x - x * bickleyNaylor 1 x := by
  obtain ⟨h1, h2, h3⟩ := bickleyNaylor_system_eqs hx
  rw [bickleyNaylor_zero] at h2
  have hrec := besselK_add_one_sub_besselK_sub_one 1 hx
  rw [show (1 : ℝ) + 1 = 2 by ring, sub_self, show 2 * (1 : ℝ) = 2 by ring] at hrec
  have hxK : x ^ 2 * (besselK 2 x - besselK 0 x) = 2 * x * besselK 1 x := by
    rw [hrec]
    field_simp [hx.ne']
  linear_combination (h1 - h3 - x * h2 + hxK) / 2

/-- Closed-form expression for `Ki_2(x)` in terms of `K_0`, `K_1`, `L_{-1}`, and `L_0` on
`(0, ∞)`. -/
theorem bickleyNaylor_two {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 2 x =
      -(π * x / 2) + x * besselK 1 x +
        (π * x ^ 2 / 2) * (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  rw [bickleyNaylor_two_eq_sub_bickleyNaylor_one hx, bickleyNaylor_one hx]
  ring

/-- Closed-form expression for `Ki_3(x)` in terms of `K_0`, `K_1`, `L_{-1}`, and `L_0` on
`(0, ∞)`. -/
theorem bickleyNaylor_three {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 3 x =
      π * (1 + x ^ 2) / 4 + (x / 2) * besselK 0 x - (x ^ 2 / 2) * besselK 1 x -
        (π * x * (1 + x ^ 2) / 4) *
          (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  obtain ⟨_, h2, _⟩ := bickleyNaylor_system_eqs hx
  rw [bickleyNaylor_zero, bickleyNaylor_two_eq_sub_bickleyNaylor_one hx, bickleyNaylor_one hx] at h2
  linear_combination h2 / 2

/-- Closed-form expression for `Ki_4(x)` in terms of `K_0`, `K_1`, `L_{-1}`, and `L_0` on
`(0, ∞)`. -/
theorem bickleyNaylor_four {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 4 x =
      -(π * x * (3 + x ^ 2) / 12) - (x ^ 2 / 6) * besselK 0 x +
        (x * (4 + x ^ 2) / 6) * besselK 1 x +
        (π * x ^ 2 * (3 + x ^ 2) / 12) *
          (besselK 0 x * modStruveL (-1) x + besselK 1 x * modStruveL 0 x) := by
  obtain ⟨_, _, h3⟩ := bickleyNaylor_system_eqs hx
  rw [bickleyNaylor_three hx, bickleyNaylor_two hx, bickleyNaylor_one hx] at h3
  linear_combination h3 / 3

/-- Coefficient polynomial `P_2(X) = X` of `K_1` in `Ki_2`. -/
def bickleyPolyP2 : ℝ[X] := X

/-- Unfolds `bickleyPolyP2`. -/
theorem bickleyPolyP2_def : bickleyPolyP2 = X := by rfl

@[simp, grind =]
theorem eval_bickleyPolyP2 (x : ℝ) : bickleyPolyP2.eval x = x := by
  simp [bickleyPolyP2_def]

/-- Coefficient polynomial `Q_2(X) = (π / 2) * X^2` of `A` in `Ki_2`. -/
def bickleyPolyQ2 : ℝ[X] := C (π / 2) * X ^ 2

/-- Unfolds `bickleyPolyQ2`. -/
theorem bickleyPolyQ2_def : bickleyPolyQ2 = C (π / 2) * X ^ 2 := by rfl

@[simp, grind =]
theorem eval_bickleyPolyQ2 (x : ℝ) : bickleyPolyQ2.eval x = π * x ^ 2 / 2 := by
  simp only [bickleyPolyQ2_def, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Polynomial term `C_2(X) = -(π / 2) * X` in `Ki_2`. -/
def bickleyPolyC2 : ℝ[X] := C (-π / 2) * X

/-- Unfolds `bickleyPolyC2`. -/
theorem bickleyPolyC2_def : bickleyPolyC2 = C (-π / 2) * X := by rfl

@[simp, grind =]
theorem eval_bickleyPolyC2 (x : ℝ) : bickleyPolyC2.eval x = -(π * x / 2) := by
  simp only [bickleyPolyC2_def, eval_mul, eval_C, eval_X]
  ring

/-- Coefficient polynomial `P_3(X) = -(1 / 2) * X^2` of `K_1` in `Ki_3`. -/
def bickleyPolyP3 : ℝ[X] := C (-1 / 2) * X ^ 2

/-- Unfolds `bickleyPolyP3`. -/
theorem bickleyPolyP3_def : bickleyPolyP3 = C (-1 / 2) * X ^ 2 := by rfl

@[simp, grind =]
theorem eval_bickleyPolyP3 (x : ℝ) : bickleyPolyP3.eval x = -(x ^ 2 / 2) := by
  simp only [bickleyPolyP3_def, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Coefficient polynomial `R_3(X) = (1 / 2) * X` of `K_0` in `Ki_3`. -/
def bickleyPolyR3 : ℝ[X] := C (1 / 2) * X

/-- Unfolds `bickleyPolyR3`. -/
theorem bickleyPolyR3_def : bickleyPolyR3 = C (1 / 2) * X := by rfl

@[simp, grind =]
theorem eval_bickleyPolyR3 (x : ℝ) : bickleyPolyR3.eval x = x / 2 := by
  simp only [bickleyPolyR3_def, eval_mul, eval_C, eval_X]
  ring

/-- Coefficient polynomial `Q_3(X) = -(π / 4) * X * (1 + X^2)` of `A` in `Ki_3`. -/
def bickleyPolyQ3 : ℝ[X] := C (-π / 4) * X * (1 + X ^ 2)

/-- Unfolds `bickleyPolyQ3`. -/
theorem bickleyPolyQ3_def : bickleyPolyQ3 = C (-π / 4) * X * (1 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyQ3 (x : ℝ) : bickleyPolyQ3.eval x = -(π * x * (1 + x ^ 2) / 4) := by
  simp only [bickleyPolyQ3_def, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Polynomial term `C_3(X) = (π / 4) * (1 + X^2)` in `Ki_3`. -/
def bickleyPolyC3 : ℝ[X] := C (π / 4) * (1 + X ^ 2)

/-- Unfolds `bickleyPolyC3`. -/
theorem bickleyPolyC3_def : bickleyPolyC3 = C (π / 4) * (1 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyC3 (x : ℝ) : bickleyPolyC3.eval x = π * (1 + x ^ 2) / 4 := by
  simp only [bickleyPolyC3_def, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Coefficient polynomial `P_4(X) = (1 / 6) * X * (4 + X^2)` of `K_1` in `Ki_4`. -/
def bickleyPolyP4 : ℝ[X] := C (1 / 6) * X * (C 4 + X ^ 2)

/-- Unfolds `bickleyPolyP4`. -/
theorem bickleyPolyP4_def : bickleyPolyP4 = C (1 / 6) * X * (C 4 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyP4 (x : ℝ) : bickleyPolyP4.eval x = x * (4 + x ^ 2) / 6 := by
  simp only [bickleyPolyP4_def, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- Coefficient polynomial `Q_4(X) = (π / 12) * X^2 * (3 + X^2)` of `A` in `Ki_4`. -/
def bickleyPolyQ4 : ℝ[X] := C (π / 12) * X ^ 2 * (C 3 + X ^ 2)

/-- Unfolds `bickleyPolyQ4`. -/
theorem bickleyPolyQ4_def : bickleyPolyQ4 = C (π / 12) * X ^ 2 * (C 3 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyQ4 (x : ℝ) : bickleyPolyQ4.eval x = π * x ^ 2 * (3 + x ^ 2) / 12 := by
  simp only [bickleyPolyQ4_def, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- Coefficient polynomial `R_4(X) = -(1 / 6) * X^2` of `K_0` in `Ki_4`. -/
def bickleyPolyR4 : ℝ[X] := C (-1 / 6) * X ^ 2

/-- Unfolds `bickleyPolyR4`. -/
theorem bickleyPolyR4_def : bickleyPolyR4 = C (-1 / 6) * X ^ 2 := by rfl

@[simp, grind =]
theorem eval_bickleyPolyR4 (x : ℝ) : bickleyPolyR4.eval x = -(x ^ 2 / 6) := by
  simp only [bickleyPolyR4_def, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Polynomial term `C_4(X) = -(π / 12) * X * (3 + X^2)` in `Ki_4`. -/
def bickleyPolyC4 : ℝ[X] := C (-π / 12) * X * (C 3 + X ^ 2)

/-- Unfolds `bickleyPolyC4`. -/
theorem bickleyPolyC4_def : bickleyPolyC4 = C (-π / 12) * X * (C 3 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyC4 (x : ℝ) : bickleyPolyC4.eval x = -(π * x * (3 + x ^ 2) / 12) := by
  simp only [bickleyPolyC4_def, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- Polynomial representation `Ki_2(x) = P_2(x) * K_1(x) + Q_2(x) * A(x) + C_2(x)` for `0 < x`. -/
theorem bickleyNaylor_two_eq_poly {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 2 x =
      bickleyPolyP2.eval x * besselK 1 x + bickleyPolyQ2.eval x * besselStruveA x +
        bickleyPolyC2.eval x := by
  rw [bickleyNaylor_two hx, besselStruveA_def, eval_bickleyPolyP2, eval_bickleyPolyQ2,
    eval_bickleyPolyC2]
  ring

/-- Polynomial representation
`Ki_3(x) = P_3(x) * K_1(x) + R_3(x) * K_0(x) + Q_3(x) * A(x) + C_3(x)` for `0 < x`. -/
theorem bickleyNaylor_three_eq_poly {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 3 x =
      bickleyPolyP3.eval x * besselK 1 x + bickleyPolyR3.eval x * besselK 0 x +
        bickleyPolyQ3.eval x * besselStruveA x + bickleyPolyC3.eval x := by
  rw [bickleyNaylor_three hx, besselStruveA_def, eval_bickleyPolyP3, eval_bickleyPolyR3,
    eval_bickleyPolyQ3, eval_bickleyPolyC3]
  ring

/-- Polynomial representation
`Ki_4(x) = P_4(x) * K_1(x) + R_4(x) * K_0(x) + Q_4(x) * A(x) + C_4(x)` for `0 < x`. -/
theorem bickleyNaylor_four_eq_poly {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 4 x =
      bickleyPolyP4.eval x * besselK 1 x + bickleyPolyR4.eval x * besselK 0 x +
        bickleyPolyQ4.eval x * besselStruveA x + bickleyPolyC4.eval x := by
  rw [bickleyNaylor_four hx, besselStruveA_def, eval_bickleyPolyP4, eval_bickleyPolyR4,
    eval_bickleyPolyQ4, eval_bickleyPolyC4]
  ring

/-! ### Discrepancy witnesses for the literal `Q_3` and `P_4` `where`-clause expressions -/

/-- Literal polynomial `-(π / 2) * X * (1 + X^2)` printed in the `where` clause for `Q_3`. -/
def bickleyPolyQ3Literal : ℝ[X] := C (-π / 2) * X * (1 + X ^ 2)

/-- Unfolds `bickleyPolyQ3Literal`. -/
theorem bickleyPolyQ3Literal_def : bickleyPolyQ3Literal = C (-π / 2) * X * (1 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyQ3Literal (x : ℝ) :
    bickleyPolyQ3Literal.eval x = -(π * x * (1 + x ^ 2) / 2) := by
  simp only [bickleyPolyQ3Literal_def, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- For every `0 < x`, replacing `Q_3` by `bickleyPolyQ3Literal` (denominator `2` in place of
`4`) disagrees with `Ki_3(x)`. -/
theorem bickleyNaylor_three_ne_literal_Q3 {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 3 x ≠
      bickleyPolyP3.eval x * besselK 1 x + bickleyPolyR3.eval x * besselK 0 x +
        bickleyPolyQ3Literal.eval x * besselStruveA x + bickleyPolyC3.eval x := by
  rw [bickleyNaylor_three_eq_poly hx]
  intro heq
  have hdiff : (bickleyPolyQ3.eval x - bickleyPolyQ3Literal.eval x) * besselStruveA x = 0 := by
    linarith
  rw [eval_bickleyPolyQ3, eval_bickleyPolyQ3Literal,
    show -(π * x * (1 + x ^ 2) / 4) - -(π * x * (1 + x ^ 2) / 2) =
      π * x * (1 + x ^ 2) / 4 by ring] at hdiff
  have hpos : 0 < (π * x * (1 + x ^ 2) / 4) * besselStruveA x :=
    mul_pos (by positivity) (besselStruveA_pos hx)
  exact hpos.ne' hdiff

/-- Concrete positive-domain witness at `x = 1` that `bickleyPolyQ3Literal` disagrees with
`Ki_3(1)`. -/
theorem bickleyNaylor_three_ne_literal_Q3_at_one :
    bickleyNaylor 3 1 ≠
      bickleyPolyP3.eval 1 * besselK 1 1 + bickleyPolyR3.eval 1 * besselK 0 1 +
        bickleyPolyQ3Literal.eval 1 * besselStruveA 1 + bickleyPolyC3.eval 1 :=
  bickleyNaylor_three_ne_literal_Q3 zero_lt_one

/-- Literal polynomial `(π / 6) * (4 + X^2)` printed in the `where` clause for `P_4`. -/
def bickleyPolyP4Literal : ℝ[X] := C (π / 6) * (C 4 + X ^ 2)

/-- Unfolds `bickleyPolyP4Literal`. -/
theorem bickleyPolyP4Literal_def : bickleyPolyP4Literal = C (π / 6) * (C 4 + X ^ 2) := by rfl

@[simp, grind =]
theorem eval_bickleyPolyP4Literal (x : ℝ) :
    bickleyPolyP4Literal.eval x = π * (4 + x ^ 2) / 6 := by
  simp only [bickleyPolyP4Literal_def, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- For every `0 < x` with `x ≠ π`, replacing `P_4` by `bickleyPolyP4Literal` (factor `π` in
place of `x`) disagrees with `Ki_4(x)`. -/
theorem bickleyNaylor_four_ne_literal_P4 {x : ℝ} (hx : 0 < x) (hne : x ≠ π) :
    bickleyNaylor 4 x ≠
      bickleyPolyP4Literal.eval x * besselK 1 x + bickleyPolyR4.eval x * besselK 0 x +
        bickleyPolyQ4.eval x * besselStruveA x + bickleyPolyC4.eval x := by
  rw [bickleyNaylor_four_eq_poly hx]
  intro heq
  have hdiff : (bickleyPolyP4.eval x - bickleyPolyP4Literal.eval x) * besselK 1 x = 0 := by
    linarith
  rw [eval_bickleyPolyP4, eval_bickleyPolyP4Literal,
    show x * (4 + x ^ 2) / 6 - π * (4 + x ^ 2) / 6 =
      (x - π) * ((4 + x ^ 2) / 6) by ring] at hdiff
  have hnz : (x - π) * ((4 + x ^ 2) / 6) * besselK 1 x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)) (besselK_pos 1 hx).ne'
  exact hnz hdiff

/-- Concrete positive-domain witness at `x = 1` that `bickleyPolyP4Literal` disagrees with
`Ki_4(1)`. -/
theorem bickleyNaylor_four_ne_literal_P4_at_one :
    bickleyNaylor 4 1 ≠
      bickleyPolyP4Literal.eval 1 * besselK 1 1 + bickleyPolyR4.eval 1 * besselK 0 1 +
        bickleyPolyQ4.eval 1 * besselStruveA 1 + bickleyPolyC4.eval 1 :=
  bickleyNaylor_four_ne_literal_P4 zero_lt_one (by linarith [two_le_pi])

end Papers.arxiv_2606_26415

end
