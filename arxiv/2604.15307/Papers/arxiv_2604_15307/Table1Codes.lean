module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.WitnessBase

/-!
# Table 1 Affine APM-LDPC Codes `C_2` through `C_8`

Formal definitions of the representative `(3, 12)` affine permutation matrix (APM) CSS codes
`C_2` through `C_8` from Table 1 of Kenta Kasai, *Heuristic Search for Minimum-Distance
Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), together with
machine-checked proofs of their active CSS orthogonality `H_X H_Z^{\mathsf T} = 0`, the
associated Euclidean-dual stabilizer inclusions `C_X^\perp \le C_Z` and `C_Z^\perp \le C_X`, and
the nonvanishing of the latent mixed product `\Psi_3`.

## Main declarations

* `C_2` (`P = 216, n = 2592`): `codeC2Family`, `codeC2Family_params`, `codeC2`, `codeC2_def`,
  `codeC2_orthog`, `codeC2_codeX_euclideanDual_le_codeZ`, `codeC2_codeZ_euclideanDual_le_codeX`,
  `codeC2_psi_three_ne_zero`.
* `C_3` (`P = 240, n = 2880`): `codeC3Family`, `codeC3Family_params`, `codeC3`, `codeC3_def`,
  `codeC3_orthog`, `codeC3_codeX_euclideanDual_le_codeZ`, `codeC3_codeZ_euclideanDual_le_codeX`,
  `codeC3_psi_three_ne_zero`.
* `C_4` (`P = 264, n = 3168`): `codeC4Family`, `codeC4Family_params`, `codeC4`, `codeC4_def`,
  `codeC4_orthog`, `codeC4_codeX_euclideanDual_le_codeZ`, `codeC4_codeZ_euclideanDual_le_codeX`,
  `codeC4_psi_three_ne_zero`.
* `C_5` (`P = 288, n = 3456`): `codeC5Family`, `codeC5Family_params`, `codeC5`, `codeC5_def`,
  `codeC5_orthog`, `codeC5_codeX_euclideanDual_le_codeZ`, `codeC5_codeZ_euclideanDual_le_codeX`,
  `codeC5_psi_three_ne_zero`.
* `C_6` (`P = 384, n = 4608`): `codeC6Family`, `codeC6Family_params`, `codeC6`, `codeC6_def`,
  `codeC6_orthog`, `codeC6_codeX_euclideanDual_le_codeZ`, `codeC6_codeZ_euclideanDual_le_codeX`,
  `codeC6_psi_three_ne_zero`.
* `C_7` (`P = 384, n = 4608`): `codeC7Family`, `codeC7Family_params`, `codeC7`, `codeC7_def`,
  `codeC7_orthog`, `codeC7_codeX_euclideanDual_le_codeZ`, `codeC7_codeZ_euclideanDual_le_codeX`,
  `codeC7_psi_three_ne_zero`.
* `C_8` (`P = 576, n = 6912`): `codeC8Family`, `codeC8Family_params`, `codeC8`, `codeC8_def`,
  `codeC8_orthog`, `codeC8_codeX_euclideanDual_le_codeZ`, `codeC8_codeZ_euclideanDual_le_codeX`,
  `codeC8_psi_three_ne_zero`.

## Source correspondence

* Section 7, Table 1 (`\label{tab:p768-apm-en}`, `ub_en.tex` lines 1328--1361): affine APM
  parameters and CSS orthogonality for codes `C_2` through `C_8` (`216 \le P \le 576`).
  Codes `C_1`, `C_9`, and `C_{10}` from Table 1 live in their dedicated witness modules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma psi_three_ne_zero_of_entry {P : ℕ} [NeZero P]
    (A : AffineAPMFamily 6 P) (x y : Fin P)
    (h : ∑ u : ZMod 6,
      ((if evalAff A false (3 - u) (evalAff A true u x) = y then (1 : ZMod 2) else 0) +
        (if evalAff A true u (evalAff A false (3 - u) x) = y then 1 else 0)) ≠ 0) :
    A.toAPMFamily.psi 3 ≠ 0 := by
  intro hz
  have hxy := congrFun (congrFun hz x) y
  rw [affinePsi_apply, Matrix.zero_apply] at hxy
  exact h hxy

/-! ### Code `C_2` (`P = 216`, `n = 2592`) -/

private def c2AF : Fin 6 → ℕ | 0 => 181 | 1 => 91 | 2 => 37 | 3 => 181 | 4 => 91 | _ => 37
private def c2AFInv : Fin 6 → ℕ | 0 => 37 | 1 => 19 | 2 => 181 | 3 => 37 | 4 => 19 | _ => 181
private def c2BF : Fin 6 → ℕ | 0 => 105 | 1 => 57 | 2 => 192 | 3 => 186 | 4 => 57 | _ => 156
private def c2AG : Fin 6 → ℕ | 0 => 193 | 1 => 97 | 2 => 193 | 3 => 181 | 4 => 97 | _ => 193
private def c2AGInv : Fin 6 → ℕ | 0 => 169 | 1 => 49 | 2 => 169 | 3 => 37 | 4 => 49 | _ => 169
private def c2BG : Fin 6 → ℕ | 0 => 112 | 1 => 116 | 2 => 64 | 3 => 54 | 4 => 44 | _ => 100

/-- Affine APM data (`M = 6, P = 216`) for the representative `(3, 12)` code `C_2`. -/
def codeC2Family : AffineAPMFamily 6 216 :=
  mkAff6 216 c2AF c2AFInv c2BF c2AG c2AGInv c2BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC2Family`. -/
theorem codeC2Family_params (u : Fin 6) :
    (codeC2Family.aF (u.val : ZMod 6) : ZMod 216).val =
      (match u.val with | 0 => 181 | 1 => 91 | 2 => 37 | 3 => 181 | 4 => 91 | _ => 37) ∧
    (codeC2Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 105 | 1 => 57 | 2 => 192 | 3 => 186 | 4 => 57 | _ => 156) ∧
    (codeC2Family.aG (u.val : ZMod 6) : ZMod 216).val =
      (match u.val with | 0 => 193 | 1 => 97 | 2 => 193 | 3 => 181 | 4 => 97 | _ => 193) ∧
    (codeC2Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 112 | 1 => 116 | 2 => 64 | 3 => 54 | 4 => 44 | _ => 100) := by
  have h := mkAff6_spec (P := 216) c2AF c2AFInv c2BF c2AG c2AGInv c2BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `2592`-qubit CSS decomposition of `C_2` with `J = 3` active row blocks. -/
def codeC2 : CSSDecomposition (3 * 216) ((6 - 3) * 216) (3 * 216) ((6 - 3) * 216) (2 * 6 * 216) :=
  codeC2Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC2`. -/
theorem codeC2_def : codeC2 = codeC2Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_2`. -/
theorem codeC2_orthog : codeC2.HX * codeC2.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC2Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_2`. -/
theorem codeC2_codeX_euclideanDual_le_codeZ : codeC2.codeX.euclideanDual ≤ codeC2.codeZ :=
  codeC2.codeX_euclideanDual_le_codeZ_iff.mpr codeC2_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_2`. -/
theorem codeC2_codeZ_euclideanDual_le_codeX : codeC2.codeZ.euclideanDual ≤ codeC2.codeX :=
  codeC2.codeZ_euclideanDual_le_codeX_iff.mpr codeC2_orthog

/-- The latent mixed product `\Psi_3` of `C_2` is nonzero (witnessed at `(0, 51)`). -/
theorem codeC2_psi_three_ne_zero : codeC2Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC2Family 0 51 (by decide)

/-! ### Code `C_3` (`P = 240`, `n = 2880`) -/

private def c3AF : Fin 6 → ℕ | 0 => 1 | 1 => 31 | 2 => 1 | 3 => 31 | 4 => 151 | _ => 1
private def c3AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 31 | 2 => 1 | 3 => 31 | 4 => 151 | _ => 1
private def c3BF : Fin 6 → ℕ | 0 => 54 | 1 => 141 | 2 => 0 | 3 => 153 | 4 => 201 | _ => 96
private def c3AG : Fin 6 → ℕ | 0 => 161 | 1 => 121 | 2 => 121 | 3 => 221 | 4 => 121 | _ => 41
private def c3AGInv : Fin 6 → ℕ | 0 => 161 | 1 => 121 | 2 => 121 | 3 => 101 | 4 => 121 | _ => 41
private def c3BG : Fin 6 → ℕ | 0 => 112 | 1 => 148 | 2 => 180 | 3 => 162 | 4 => 164 | _ => 44

/-- Affine APM data (`M = 6, P = 240`) for the representative `(3, 12)` code `C_3`. -/
def codeC3Family : AffineAPMFamily 6 240 :=
  mkAff6 240 c3AF c3AFInv c3BF c3AG c3AGInv c3BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC3Family`. -/
theorem codeC3Family_params (u : Fin 6) :
    (codeC3Family.aF (u.val : ZMod 6) : ZMod 240).val =
      (match u.val with | 0 => 1 | 1 => 31 | 2 => 1 | 3 => 31 | 4 => 151 | _ => 1) ∧
    (codeC3Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 54 | 1 => 141 | 2 => 0 | 3 => 153 | 4 => 201 | _ => 96) ∧
    (codeC3Family.aG (u.val : ZMod 6) : ZMod 240).val =
      (match u.val with | 0 => 161 | 1 => 121 | 2 => 121 | 3 => 221 | 4 => 121 | _ => 41) ∧
    (codeC3Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 112 | 1 => 148 | 2 => 180 | 3 => 162 | 4 => 164 | _ => 44) := by
  have h := mkAff6_spec (P := 240) c3AF c3AFInv c3BF c3AG c3AGInv c3BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `2880`-qubit CSS decomposition of `C_3` with `J = 3` active row blocks. -/
def codeC3 : CSSDecomposition (3 * 240) ((6 - 3) * 240) (3 * 240) ((6 - 3) * 240) (2 * 6 * 240) :=
  codeC3Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC3`. -/
theorem codeC3_def : codeC3 = codeC3Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_3`. -/
theorem codeC3_orthog : codeC3.HX * codeC3.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC3Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_3`. -/
theorem codeC3_codeX_euclideanDual_le_codeZ : codeC3.codeX.euclideanDual ≤ codeC3.codeZ :=
  codeC3.codeX_euclideanDual_le_codeZ_iff.mpr codeC3_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_3`. -/
theorem codeC3_codeZ_euclideanDual_le_codeX : codeC3.codeZ.euclideanDual ≤ codeC3.codeX :=
  codeC3.codeZ_euclideanDual_le_codeX_iff.mpr codeC3_orthog

/-- The latent mixed product `\Psi_3` of `C_3` is nonzero (witnessed at `(0, 96)`). -/
theorem codeC3_psi_three_ne_zero : codeC3Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC3Family 0 96 (by decide)

/-! ### Code `C_4` (`P = 264`, `n = 3168`) -/

private def c4AF : Fin 6 → ℕ | 0 => 67 | 1 => 1 | 2 => 1 | 3 => 133 | 4 => 1 | _ => 1
private def c4AFInv : Fin 6 → ℕ | 0 => 67 | 1 => 1 | 2 => 1 | 3 => 133 | 4 => 1 | _ => 1
private def c4BF : Fin 6 → ℕ | 0 => 126 | 1 => 177 | 2 => 126 | 3 => 198 | 4 => 261 | _ => 144
private def c4AG : Fin 6 → ℕ | 0 => 89 | 1 => 1 | 2 => 89 | 3 => 89 | 4 => 1 | _ => 1
private def c4AGInv : Fin 6 → ℕ | 0 => 89 | 1 => 1 | 2 => 89 | 3 => 89 | 4 => 1 | _ => 1
private def c4BG : Fin 6 → ℕ | 0 => 136 | 1 => 248 | 2 => 48 | 3 => 86 | 4 => 32 | _ => 124

/-- Affine APM data (`M = 6, P = 264`) for the representative `(3, 12)` code `C_4`. -/
def codeC4Family : AffineAPMFamily 6 264 :=
  mkAff6 264 c4AF c4AFInv c4BF c4AG c4AGInv c4BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC4Family`. -/
theorem codeC4Family_params (u : Fin 6) :
    (codeC4Family.aF (u.val : ZMod 6) : ZMod 264).val =
      (match u.val with | 0 => 67 | 1 => 1 | 2 => 1 | 3 => 133 | 4 => 1 | _ => 1) ∧
    (codeC4Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 126 | 1 => 177 | 2 => 126 | 3 => 198 | 4 => 261 | _ => 144) ∧
    (codeC4Family.aG (u.val : ZMod 6) : ZMod 264).val =
      (match u.val with | 0 => 89 | 1 => 1 | 2 => 89 | 3 => 89 | 4 => 1 | _ => 1) ∧
    (codeC4Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 136 | 1 => 248 | 2 => 48 | 3 => 86 | 4 => 32 | _ => 124) := by
  have h := mkAff6_spec (P := 264) c4AF c4AFInv c4BF c4AG c4AGInv c4BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `3168`-qubit CSS decomposition of `C_4` with `J = 3` active row blocks. -/
def codeC4 : CSSDecomposition (3 * 264) ((6 - 3) * 264) (3 * 264) ((6 - 3) * 264) (2 * 6 * 264) :=
  codeC4Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC4`. -/
theorem codeC4_def : codeC4 = codeC4Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_4`. -/
theorem codeC4_orthog : codeC4.HX * codeC4.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC4Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_4`. -/
theorem codeC4_codeX_euclideanDual_le_codeZ : codeC4.codeX.euclideanDual ≤ codeC4.codeZ :=
  codeC4.codeX_euclideanDual_le_codeZ_iff.mpr codeC4_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_4`. -/
theorem codeC4_codeZ_euclideanDual_le_codeX : codeC4.codeZ.euclideanDual ≤ codeC4.codeX :=
  codeC4.codeZ_euclideanDual_le_codeX_iff.mpr codeC4_orthog

/-- The latent mixed product `\Psi_3` of `C_4` is nonzero (witnessed at `(0, 212)`). -/
theorem codeC4_psi_three_ne_zero : codeC4Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC4Family 0 212 (by decide)

/-! ### Code `C_5` (`P = 288`, `n = 3456`) -/

private def c5AF : Fin 6 → ℕ | 0 => 73 | 1 => 241 | 2 => 241 | 3 => 1 | 4 => 1 | _ => 97
private def c5AFInv : Fin 6 → ℕ | 0 => 217 | 1 => 49 | 2 => 49 | 3 => 1 | 4 => 1 | _ => 193
private def c5BF : Fin 6 → ℕ | 0 => 98 | 1 => 244 | 2 => 36 | 3 => 192 | 4 => 64 | _ => 72
private def c5AG : Fin 6 → ℕ | 0 => 109 | 1 => 217 | 2 => 1 | 3 => 217 | 4 => 217 | _ => 37
private def c5AGInv : Fin 6 → ℕ | 0 => 37 | 1 => 73 | 2 => 1 | 3 => 73 | 4 => 73 | _ => 109
private def c5BG : Fin 6 → ℕ | 0 => 75 | 1 => 186 | 2 => 120 | 3 => 0 | 4 => 126 | _ => 141

/-- Affine APM data (`M = 6, P = 288`) for the representative `(3, 12)` code `C_5`. -/
def codeC5Family : AffineAPMFamily 6 288 :=
  mkAff6 288 c5AF c5AFInv c5BF c5AG c5AGInv c5BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC5Family`. -/
theorem codeC5Family_params (u : Fin 6) :
    (codeC5Family.aF (u.val : ZMod 6) : ZMod 288).val =
      (match u.val with | 0 => 73 | 1 => 241 | 2 => 241 | 3 => 1 | 4 => 1 | _ => 97) ∧
    (codeC5Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 98 | 1 => 244 | 2 => 36 | 3 => 192 | 4 => 64 | _ => 72) ∧
    (codeC5Family.aG (u.val : ZMod 6) : ZMod 288).val =
      (match u.val with | 0 => 109 | 1 => 217 | 2 => 1 | 3 => 217 | 4 => 217 | _ => 37) ∧
    (codeC5Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 75 | 1 => 186 | 2 => 120 | 3 => 0 | 4 => 126 | _ => 141) := by
  have h := mkAff6_spec (P := 288) c5AF c5AFInv c5BF c5AG c5AGInv c5BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `3456`-qubit CSS decomposition of `C_5` with `J = 3` active row blocks. -/
def codeC5 : CSSDecomposition (3 * 288) ((6 - 3) * 288) (3 * 288) ((6 - 3) * 288) (2 * 6 * 288) :=
  codeC5Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC5`. -/
theorem codeC5_def : codeC5 = codeC5Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_5`. -/
theorem codeC5_orthog : codeC5.HX * codeC5.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC5Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_5`. -/
theorem codeC5_codeX_euclideanDual_le_codeZ : codeC5.codeX.euclideanDual ≤ codeC5.codeZ :=
  codeC5.codeX_euclideanDual_le_codeZ_iff.mpr codeC5_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_5`. -/
theorem codeC5_codeZ_euclideanDual_le_codeX : codeC5.codeZ.euclideanDual ≤ codeC5.codeX :=
  codeC5.codeZ_euclideanDual_le_codeX_iff.mpr codeC5_orthog

/-- The latent mixed product `\Psi_3` of `C_5` is nonzero (witnessed at `(0, 242)`). -/
theorem codeC5_psi_three_ne_zero : codeC5Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC5Family 0 242 (by decide)

/-! ### Code `C_6` (`P = 384`, `n = 4608`) -/

private def c6AF : Fin 6 → ℕ | 0 => 181 | 1 => 145 | 2 => 233 | 3 => 169 | 4 => 337 | _ => 89
private def c6AFInv : Fin 6 → ℕ | 0 => 157 | 1 => 241 | 2 => 89 | 3 => 25 | 4 => 49 | _ => 233
private def c6BF : Fin 6 → ℕ | 0 => 282 | 1 => 8 | 2 => 180 | 3 => 84 | 4 => 296 | _ => 108
private def c6AG : Fin 6 → ℕ | 0 => 127 | 1 => 157 | 2 => 277 | 3 => 163 | 4 => 13 | _ => 229
private def c6AGInv : Fin 6 → ℕ | 0 => 127 | 1 => 181 | 2 => 61 | 3 => 139 | 4 => 325 | _ => 109
private def c6BG : Fin 6 → ℕ | 0 => 63 | 1 => 366 | 2 => 138 | 3 => 129 | 4 => 294 | _ => 114

/-- Affine APM data (`M = 6, P = 384`) for the representative `(3, 12)` code `C_6`. -/
def codeC6Family : AffineAPMFamily 6 384 :=
  mkAff6 384 c6AF c6AFInv c6BF c6AG c6AGInv c6BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC6Family`. -/
theorem codeC6Family_params (u : Fin 6) :
    (codeC6Family.aF (u.val : ZMod 6) : ZMod 384).val =
      (match u.val with | 0 => 181 | 1 => 145 | 2 => 233 | 3 => 169 | 4 => 337 | _ => 89) ∧
    (codeC6Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 282 | 1 => 8 | 2 => 180 | 3 => 84 | 4 => 296 | _ => 108) ∧
    (codeC6Family.aG (u.val : ZMod 6) : ZMod 384).val =
      (match u.val with | 0 => 127 | 1 => 157 | 2 => 277 | 3 => 163 | 4 => 13 | _ => 229) ∧
    (codeC6Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 63 | 1 => 366 | 2 => 138 | 3 => 129 | 4 => 294 | _ => 114) := by
  have h := mkAff6_spec (P := 384) c6AF c6AFInv c6BF c6AG c6AGInv c6BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `4608`-qubit CSS decomposition of `C_6` with `J = 3` active row blocks. -/
def codeC6 : CSSDecomposition (3 * 384) ((6 - 3) * 384) (3 * 384) ((6 - 3) * 384) (2 * 6 * 384) :=
  codeC6Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC6`. -/
theorem codeC6_def : codeC6 = codeC6Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_6`. -/
theorem codeC6_orthog : codeC6.HX * codeC6.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC6Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_6`. -/
theorem codeC6_codeX_euclideanDual_le_codeZ : codeC6.codeX.euclideanDual ≤ codeC6.codeZ :=
  codeC6.codeX_euclideanDual_le_codeZ_iff.mpr codeC6_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_6`. -/
theorem codeC6_codeZ_euclideanDual_le_codeX : codeC6.codeZ.euclideanDual ≤ codeC6.codeX :=
  codeC6.codeZ_euclideanDual_le_codeX_iff.mpr codeC6_orthog

/-- The latent mixed product `\Psi_3` of `C_6` is nonzero (witnessed at `(0, 15)`). -/
theorem codeC6_psi_three_ne_zero : codeC6Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC6Family 0 15 (by decide)

/-! ### Code `C_7` (`P = 384`, `n = 4608`) -/

private def c7AF : Fin 6 → ℕ | 0 => 1 | 1 => 169 | 2 => 121 | 3 => 49 | 4 => 241 | _ => 121
private def c7AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 25 | 2 => 73 | 3 => 337 | 4 => 145 | _ => 73
private def c7BF : Fin 6 → ℕ | 0 => 66 | 1 => 357 | 2 => 183 | 3 => 54 | 4 => 102 | _ => 63
private def c7AG : Fin 6 → ℕ | 0 => 65 | 1 => 1 | 2 => 257 | 3 => 305 | 4 => 193 | _ => 65
private def c7AGInv : Fin 6 → ℕ | 0 => 65 | 1 => 1 | 2 => 257 | 3 => 209 | 4 => 193 | _ => 65
private def c7BG : Fin 6 → ℕ | 0 => 296 | 1 => 96 | 2 => 0 | 3 => 70 | 4 => 120 | _ => 216

/-- Affine APM data (`M = 6, P = 384`) for the representative `(3, 12)` code `C_7`. -/
def codeC7Family : AffineAPMFamily 6 384 :=
  mkAff6 384 c7AF c7AFInv c7BF c7AG c7AGInv c7BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC7Family`. -/
theorem codeC7Family_params (u : Fin 6) :
    (codeC7Family.aF (u.val : ZMod 6) : ZMod 384).val =
      (match u.val with | 0 => 1 | 1 => 169 | 2 => 121 | 3 => 49 | 4 => 241 | _ => 121) ∧
    (codeC7Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 66 | 1 => 357 | 2 => 183 | 3 => 54 | 4 => 102 | _ => 63) ∧
    (codeC7Family.aG (u.val : ZMod 6) : ZMod 384).val =
      (match u.val with | 0 => 65 | 1 => 1 | 2 => 257 | 3 => 305 | 4 => 193 | _ => 65) ∧
    (codeC7Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 296 | 1 => 96 | 2 => 0 | 3 => 70 | 4 => 120 | _ => 216) := by
  have h := mkAff6_spec (P := 384) c7AF c7AFInv c7BF c7AG c7AGInv c7BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `4608`-qubit CSS decomposition of `C_7` with `J = 3` active row blocks. -/
def codeC7 : CSSDecomposition (3 * 384) ((6 - 3) * 384) (3 * 384) ((6 - 3) * 384) (2 * 6 * 384) :=
  codeC7Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC7`. -/
theorem codeC7_def : codeC7 = codeC7Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_7`. -/
theorem codeC7_orthog : codeC7.HX * codeC7.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC7Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_7`. -/
theorem codeC7_codeX_euclideanDual_le_codeZ : codeC7.codeX.euclideanDual ≤ codeC7.codeZ :=
  codeC7.codeX_euclideanDual_le_codeZ_iff.mpr codeC7_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_7`. -/
theorem codeC7_codeZ_euclideanDual_le_codeX : codeC7.codeZ.euclideanDual ≤ codeC7.codeX :=
  codeC7.codeZ_euclideanDual_le_codeX_iff.mpr codeC7_orthog

/-- The latent mixed product `\Psi_3` of `C_7` is nonzero (witnessed at `(0, 232)`). -/
theorem codeC7_psi_three_ne_zero : codeC7Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC7Family 0 232 (by decide)

/-! ### Code `C_8` (`P = 576`, `n = 6912`) -/

private def c8AF : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 325 | 3 => 1 | 4 => 397 | _ => 433
private def c8AFInv : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 397 | 3 => 1 | 4 => 325 | _ => 145
private def c8BF : Fin 6 → ℕ | 0 => 90 | 1 => 408 | 2 => 441 | 3 => 168 | 4 => 195 | _ => 540
private def c8AG : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 97 | 3 => 409 | 4 => 97 | _ => 385
private def c8AGInv : Fin 6 → ℕ | 0 => 1 | 1 => 289 | 2 => 481 | 3 => 169 | 4 => 481 | _ => 193
private def c8BG : Fin 6 → ℕ | 0 => 48 | 1 => 392 | 2 => 72 | 3 => 134 | 4 => 328 | _ => 272

/-- Affine APM data (`M = 6, P = 576`) for the representative `(3, 12)` code `C_8`. -/
def codeC8Family : AffineAPMFamily 6 576 :=
  mkAff6 576 c8AF c8AFInv c8BF c8AG c8AGInv c8BG (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC8Family`. -/
theorem codeC8Family_params (u : Fin 6) :
    (codeC8Family.aF (u.val : ZMod 6) : ZMod 576).val =
      (match u.val with | 0 => 1 | 1 => 289 | 2 => 325 | 3 => 1 | 4 => 397 | _ => 433) ∧
    (codeC8Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 90 | 1 => 408 | 2 => 441 | 3 => 168 | 4 => 195 | _ => 540) ∧
    (codeC8Family.aG (u.val : ZMod 6) : ZMod 576).val =
      (match u.val with | 0 => 1 | 1 => 289 | 2 => 97 | 3 => 409 | 4 => 97 | _ => 385) ∧
    (codeC8Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 48 | 1 => 392 | 2 => 72 | 3 => 134 | 4 => 328 | _ => 272) := by
  have h := mkAff6_spec (P := 576) c8AF c8AFInv c8BF c8AG c8AGInv c8BG
    (by decide) (by decide) (by decide)
  fin_cases u <;> exact h _

/-- The `6912`-qubit CSS decomposition of `C_8` with `J = 3` active row blocks. -/
def codeC8 : CSSDecomposition (3 * 576) ((6 - 3) * 576) (3 * 576) ((6 - 3) * 576) (2 * 6 * 576) :=
  codeC8Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC8`. -/
theorem codeC8_def : codeC8 = codeC8Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_8`. -/
theorem codeC8_orthog : codeC8.HX * codeC8.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC8Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_8`. -/
theorem codeC8_codeX_euclideanDual_le_codeZ : codeC8.codeX.euclideanDual ≤ codeC8.codeZ :=
  codeC8.codeX_euclideanDual_le_codeZ_iff.mpr codeC8_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_8`. -/
theorem codeC8_codeZ_euclideanDual_le_codeX : codeC8.codeZ.euclideanDual ≤ codeC8.codeX :=
  codeC8.codeZ_euclideanDual_le_codeX_iff.mpr codeC8_orthog

/-- The latent mixed product `\Psi_3` of `C_8` is nonzero (witnessed at `(0, 80)`). -/
theorem codeC8_psi_three_ne_zero : codeC8Family.toAPMFamily.psi 3 ≠ 0 :=
  psi_three_ne_zero_of_entry codeC8Family 0 80 (by decide)

end Papers.arxiv_2604_15307

end
