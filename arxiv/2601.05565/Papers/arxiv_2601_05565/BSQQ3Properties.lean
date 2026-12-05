module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.BSQQ3

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice BSQ-Q3 Properties: Eigenfunctions, Autonomous Form, Internal Consistency, and Errata

Formalization of the remaining Section 4.1 properties of Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`):
eigenfunction determinant/minor formulas `\eqref{eq:eig}` (`(4.14a,b,c)`), autonomous BSQ-Q3 system
`\eqref{eq:autouvz}` (`(4.19a–d)`), internal consistency of `\eqref{eq:thzz}` (`(4.20)–(4.21)`), and
concrete counterexamples refuting the literal printed formulas `(1.7a,b)`, `(4.14b)`,
`(4.19a,b,d)`, and `(4.20)–(4.21)`.

## Main declarations

* `colDet3`, `colOf`, `gaugeU_gl3_eq_cols`, `gaugeV_gl3_eq_cols`,
  `gaugeV_gl3_literal_counterexample`, `gaugeZ_gl3_eq_cols`: eigenfunction determinant expressions
  `(4.14a,b,c)` and literal `(4.14b)` counterexample.
* `bsqLambda`, `bsqAutoFFu`, `bsqAutoFFv`, `bsqAutoFGu`, `bsqAutoFGv`, `bsqAutoStepChi`,
  `bsqAutoStepXi`, `bsqAutoSideZetaT`, `bsqAutoSideZetaH`, `BSQQ3AutoSystem`,
  `bsqQ3System_iff_auto`: equivalence between non-autonomous `(1.7)` and repaired autonomous
  `(4.19a–d)`, plus literal `(4.19a,b,d)` counterexamples.
* `g0Matrix`, `bsqQ3SideZT_shiftM_eq_bsqQ3StepZ`, `bsqQ3SideZH_shiftN_eq_bsqQ3StepZ`,
  `bsqQ3_internal_consistency_z`: internal consistency `\wt{\wh{z}} = \wh{\wt{z}}` via `(4.20)`,
  plus literal `(1.7a,b)` and `(4.20)–(4.21)` counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:eig}` (`(4.14a,b,c)`, lines 1720–1738): `gaugeU_gl3_eq_cols`,
    `gaugeV_gl3_eq_cols`, `gaugeZ_gl3_eq_cols`
  - Eq. `\eqref{eq:autouvz}` (`(4.19a–d)`, lines 1757–1777): `BSQQ3AutoSystem`,
    `bsqQ3System_iff_auto`
  - Eq. `\eqref{eq:thzz}` (`(4.20)–(4.21)`, lines 1780–1790): `bsqQ3SideZT_shiftM_eq_bsqQ3StepZ`,
    `bsqQ3SideZH_shiftN_eq_bsqQ3StepZ`, `bsqQ3_internal_consistency_z`

## Formalization Notes

* `main.tex:318–324` (`(1.7a,b)`): wrong signs `+r(vh-vt)` and `+\rho r^2 \Delta`; witnessed by
  `literal_1_7ab_inconsistent`.
* `main.tex:1729–1735` (`(4.14b)`): omits alternating `(-1)^(1+i)` sign inside the `j`-sum;
  witnessed by `gaugeV_gl3_literal_counterexample`.
* `main.tex:1759–1761, 1763, 1775` (`(4.19a,b,d)`): swaps `s^2 \tau^2 \wt{\xi} - \sigma^2 t^2
  \wh{\xi}` and prints `+\rho r \delta` in `(4.19a)`, prints `+\rho r \delta` in `(4.19b)`, and
  duplicates `\ff_u, \ff_v` in `(4.19d)`; witnessed by `literal_4_19abd_counterexample`.
* `main.tex:1780–1789` (`(4.20)–(4.21)`): prints `+ E_1` instead of `- E_1`, uses first powers
  `\sigma, \tau` (with an unmatched `(` and ungrouped `\Delta`) instead of `\sigma^3, \tau^3` and
  `(...)\Delta`, inserts stray `\delta`, and flips the signs of the `\Delta` denominator term and
  `r s^3 t^3` in `E_2`; witnessed by `literal_4_20_4_21_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Eigenfunction determinant expressions `\eqref{eq:eig}` (`(4.14a,b,c)`) -/

section Eigenfunctions

/-- Determinant of the `3 × 3` matrix with column vectors `c₁, c₂, c₃ : Fin 3 → K`. -/
def colDet3 {K : Type*} [Field K] (c₁ c₂ c₃ : Fin 3 → K) : K :=
  (Matrix.of (fun i j : Fin 3 ↦ ![c₁, c₂, c₃] j i)).det

theorem colDet3_def {K : Type*} [Field K] (c₁ c₂ c₃ : Fin 3 → K) :
    colDet3 c₁ c₂ c₃ = (Matrix.of (fun i j : Fin 3 ↦ ![c₁, c₂, c₃] j i)).det := by
  rfl

/-- `j`-th column vector of a `3 × 3` matrix `Φ`. -/
def colOf {K : Type*} (Φ : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) : Fin 3 → K := fun i ↦ Φ i j

theorem colOf_def {K : Type*} (Φ : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    colOf Φ j = fun i ↦ Φ i j := by rfl

variable {K : Type*} [Field K]

/-- Formula `(4.14a)` for `u = tr(Φ_q * M * Φ_p⁻¹)` in terms of column determinants. -/
theorem gaugeU_gl3_eq_cols (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) (p α β : K) (n m : ℤ)
    (hp : Φ_p.det = bsqS3 p α ^ n * bsqT3 p β ^ m) :
    gaugeU (Φ_q * M * Φ_p⁻¹) =
      (∑ j : Fin 3,
        (M j 0 * colDet3 (colOf Φ_q j) (colOf Φ_p 1) (colOf Φ_p 2) +
          M j 1 * colDet3 (colOf Φ_q j) (colOf Φ_p 2) (colOf Φ_p 0) +
          M j 2 * colDet3 (colOf Φ_q j) (colOf Φ_p 0) (colOf Φ_p 1))) /
        (bsqS3 p α ^ n * bsqT3 p β ^ m) := by
  rw [← hp, gaugeU_def, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp only [Fin.sum_univ_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.adjugate_fin_three, colDet3_def, Matrix.det_fin_three, colOf_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma adjugate_inv_fin_three (A : Matrix (Fin 3) (Fin 3) K) (hdet : A.det ≠ 0) :
    A⁻¹.adjugate = A.det⁻¹ • A := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_smul, Fintype.card_fin,
    Matrix.adjugate_adjugate' A, Fintype.card_fin, smul_smul]
  simp [sq, hdet]

private lemma adjugate_gauge_eq (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) (hdet : Φ_p.det ≠ 0) :
    (Φ_q * M * Φ_p⁻¹).adjugate = Φ_p.det⁻¹ • (Φ_p * M.adjugate * Φ_q.adjugate) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adjugate_inv_fin_three Φ_p hdet,
    Matrix.smul_mul, Matrix.mul_assoc]

/-- Repaired formula `(4.14b)` for `v = tr((Φ_q * M * Φ_p⁻¹).adjugate)`, including the alternating
`(-1)^i` row signs missing in the literal text. -/
theorem gaugeV_gl3_eq_cols (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) (p α β : K) (n m : ℤ)
    (hp : Φ_p.det = bsqS3 p α ^ n * bsqT3 p β ^ m) (hdet : Φ_p.det ≠ 0) :
    gaugeV (Φ_q * M * Φ_p⁻¹) =
      (∑ j : Fin 3, (-1 : K) ^ (j : ℕ) *
        (minor3 M 0 j * colDet3 (colOf Φ_p j) (colOf Φ_q 1) (colOf Φ_q 2) -
          minor3 M 1 j * colDet3 (colOf Φ_p j) (colOf Φ_q 2) (colOf Φ_q 0) +
          minor3 M 2 j * colDet3 (colOf Φ_p j) (colOf Φ_q 0) (colOf Φ_q 1))) /
        (bsqS3 p α ^ n * bsqT3 p β ^ m) := by
  rw [← hp, gaugeV_def, adjugate_gauge_eq Φ_p Φ_q M hdet, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_succ,
    one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.adjugate_fin_three,
    minor3_zero_zero, minor3_zero_one, minor3_zero_two, minor3_one_zero, minor3_one_one,
    minor3_one_two, minor3_two_zero, minor3_two_one, minor3_two_two, colDet3_def,
    Matrix.det_fin_three, colOf_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Counterexample refuting the literal printed `(4.14b)` (`main.tex:1729–1735`) without
alternating `(-1)^i` row signs: at `Φ_p = Φ_q = M = 1`, `gaugeV 1 = 3` while the literal formula
evaluates to `1`. -/
theorem gaugeV_gl3_literal_counterexample :
    let I : Matrix (Fin 3) (Fin 3) ℚ := 1
    let v_lit := ∑ j : Fin 3, (-1 : ℚ) ^ (j : ℕ) *
      (minor3 I 0 j * colDet3 (colOf I j) (colOf I 1) (colOf I 2) +
        minor3 I 1 j * colDet3 (colOf I j) (colOf I 2) (colOf I 0) +
        minor3 I 2 j * colDet3 (colOf I j) (colOf I 0) (colOf I 1))
    I.det = bsqS3 (2 : ℚ) 1 ^ (0 : ℤ) * bsqT3 (2 : ℚ) 1 ^ (0 : ℤ) ∧
      gaugeV (I * I * I⁻¹) ≠ v_lit / (bsqS3 (2 : ℚ) 1 ^ (0 : ℤ) * bsqT3 (2 : ℚ) 1 ^ (0 : ℤ)) := by
  dsimp only
  constructor
  · simp
  · simp [gaugeV_apply, Fin.sum_univ_three, colDet3_def, colOf_def, Matrix.det_fin_three]

private lemma gl3_z_num_exact (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) :
    (Φ_p * M.adjugate * Φ_q.adjugate) 0 2 =
      -(∑ j : Fin 3,
        (-minor3 M j 0 * minor3 Φ_q 2 j * Φ_p 0 0 +
          minor3 M j 1 * minor3 Φ_q 2 j * Φ_p 0 1 -
          minor3 M j 2 * minor3 Φ_q 2 j * Φ_p 0 2)) := by
  simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.adjugate_fin_three,
    minor3_zero_zero, minor3_zero_one, minor3_zero_two, minor3_one_zero, minor3_one_one,
    minor3_one_two, minor3_two_zero, minor3_two_one, minor3_two_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma gl3_z_den_exact (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) :
    (Φ_q * M * Φ_p.adjugate) 0 2 =
      -(∑ j : Fin 3,
        (-M j 0 * minor3 Φ_p 2 0 * Φ_q 0 j +
          M j 1 * minor3 Φ_p 2 1 * Φ_q 0 j -
          M j 2 * minor3 Φ_p 2 2 * Φ_q 0 j)) := by
  simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.adjugate_fin_three,
    minor3_two_zero, minor3_two_one, minor3_two_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Formula `(4.14c)` for `z = (Φ_q * M * Φ_p⁻¹)^{31} / (Φ_q * M * Φ_p⁻¹)_{13}` in terms of
eigenfunction entries and minors (`main.tex:1736`). -/
theorem gaugeZ_gl3_eq_cols (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) (hdet : Φ_p.det ≠ 0) :
    gaugeZ (Φ_q * M * Φ_p⁻¹) =
      (∑ j : Fin 3,
        (-minor3 M j 0 * minor3 Φ_q 2 j * Φ_p 0 0 +
          minor3 M j 1 * minor3 Φ_q 2 j * Φ_p 0 1 -
          minor3 M j 2 * minor3 Φ_q 2 j * Φ_p 0 2)) /
        (∑ j : Fin 3,
          (-M j 0 * minor3 Φ_p 2 0 * Φ_q 0 j +
            M j 1 * minor3 Φ_p 2 1 * Φ_q 0 j -
            M j 2 * minor3 Φ_p 2 2 * Φ_q 0 j)) := by
  have hnum : minor3 (Φ_q * M * Φ_p⁻¹) 2 0 =
      Φ_p.det⁻¹ * (Φ_p * M.adjugate * Φ_q.adjugate) 0 2 := by
    rw [minor3_eq_sign_mul_adjugate, adjugate_gauge_eq Φ_p Φ_q M hdet]
    simp
  have hden : (Φ_q * M * Φ_p⁻¹) 0 2 =
      Φ_p.det⁻¹ * (Φ_q * M * Φ_p.adjugate) 0 2 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [gaugeZ_def, hnum, hden, gl3_z_num_exact, gl3_z_den_exact]
  have hinv : Φ_p.det⁻¹ ≠ 0 := inv_ne_zero hdet
  rw [mul_neg, mul_neg, neg_div_neg_eq, mul_div_mul_left _ _ hinv]

end Eigenfunctions

/-! ### 2. Autonomous BSQ-Q3 system `\eqref{eq:autouvz}` (`(4.19a–d)`) -/

section Autonomous

variable {K : Type*} [Field K]

/-- Rescaling factor `Λ(n, m) = σ^n τ^m / (s^n t^m)`. -/
def bsqLambda (s σ t τ : K) (n m : ℤ) : K :=
  (σ ^ n * τ ^ m) / (s ^ n * t ^ m)

theorem bsqLambda_def (s σ t τ : K) (n m : ℤ) :
    bsqLambda s σ t τ n m = (σ ^ n * τ ^ m) / (s ^ n * t ^ m) := by rfl

theorem bsqLambda_ne_zero {s σ t τ : K} (hs : s ≠ 0) (hsig : σ ≠ 0) (ht : t ≠ 0) (htau : τ ≠ 0)
    (n m : ℤ) : bsqLambda s σ t τ n m ≠ 0 :=
  div_ne_zero (mul_ne_zero (zpow_ne_zero n hsig) (zpow_ne_zero m htau))
    (mul_ne_zero (zpow_ne_zero n hs) (zpow_ne_zero m ht))

theorem bsqLambda_shiftN {s σ t τ : K} (hs : s ≠ 0) (hsig : σ ≠ 0) (n m : ℤ) :
    bsqLambda s σ t τ (n + 1) m = (σ / s) * bsqLambda s σ t τ n m := by
  rw [bsqLambda_def, bsqLambda_def, zpow_add_one₀ hsig, zpow_add_one₀ hs]
  field_simp

theorem bsqLambda_shiftM {s σ t τ : K} (ht : t ≠ 0) (htau : τ ≠ 0) (n m : ℤ) :
    bsqLambda s σ t τ n (m + 1) = (τ / t) * bsqLambda s σ t τ n m := by
  rw [bsqLambda_def, bsqLambda_def, zpow_add_one₀ htau, zpow_add_one₀ ht]
  field_simp

theorem bsqLambda_pow_three_mul {s σ t τ p q α β δ : K}
    (hs3 : s ^ 3 = bsqS3 p α) (hsig3 : σ ^ 3 = bsqSig3 q α)
    (ht3 : t ^ 3 = bsqT3 p β) (htau3 : τ ^ 3 = bsqTau3 q β) (n m : ℤ) :
    bsqLambda s σ t τ n m ^ 3 * δ = bsqDelta p q α β δ n m := by
  have h3 : ∀ x : K, ∀ k : ℤ, (x ^ k) ^ (3 : ℕ) = (x ^ (3 : ℕ)) ^ k := fun x k ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [bsqLambda_def, bsqDelta_def, div_pow, mul_pow, mul_pow, h3, h3, h3, h3,
    hs3, hsig3, ht3, htau3]

/-- Autonomous difference `\ff_u = σ^3 χ - s^2 σ \wt{χ}`. -/
def bsqAutoFFu (s σ χ χt : K) : K := σ ^ 3 * χ - s ^ 2 * σ * χt
/-- Autonomous difference `\ff_v = σ^3 ξ - s σ^2 \wt{ξ}`. -/
def bsqAutoFFv (s σ ξ ξt : K) : K := σ ^ 3 * ξ - s * σ ^ 2 * ξt
/-- Autonomous difference `\fg_u = τ^3 χ - t^2 τ \wh{χ}`. -/
def bsqAutoFGu (t τ χ χh : K) : K := τ ^ 3 * χ - t ^ 2 * τ * χh
/-- Autonomous difference `\fg_v = τ^3 ξ - t τ^2 \wh{ξ}`. -/
def bsqAutoFGv (t τ ξ ξh : K) : K := τ ^ 3 * ξ - t * τ ^ 2 * ξh

theorem bsqAutoFFu_def (s σ χ χt : K) : bsqAutoFFu s σ χ χt = σ ^ 3 * χ - s ^ 2 * σ * χt := by rfl
theorem bsqAutoFFv_def (s σ ξ ξt : K) : bsqAutoFFv s σ ξ ξt = σ ^ 3 * ξ - s * σ ^ 2 * ξt := by rfl
theorem bsqAutoFGu_def (t τ χ χh : K) : bsqAutoFGu t τ χ χh = τ ^ 3 * χ - t ^ 2 * τ * χh := by rfl
theorem bsqAutoFGv_def (t τ ξ ξh : K) : bsqAutoFGv t τ ξ ξh = τ ^ 3 * ξ - t * τ ^ 2 * ξh := by rfl

/-- Repaired autonomous step `\wh{\wt{χ}}` (`(4.19a)`). -/
def bsqAutoStepChi (s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ : K) : K :=
  let ffu := bsqAutoFFu s σ χ χt; let ffv := bsqAutoFFv s σ ξ ξt
  let fgu := bsqAutoFGu t τ χ χh; let fgv := bsqAutoFGv t τ ξ ξh
  ((s * t * (σ * t * χt * fgu - s * τ * χh * ffu) +
      r * (σ ^ 2 * t ^ 2 * ξt - s ^ 2 * τ ^ 2 * ξh)) * ζ +
    s * t * (σ * t * χt * fgv - s * τ * χh * ffv) - ρ * r * δ) /
    (s * t * σ * τ * ((fgu - ffu) * ζ + fgv - ffv))

/-- Repaired autonomous step `\wh{\wt{ξ}}` (`(4.19b)`). -/
def bsqAutoStepXi (s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ : K) : K :=
  let ffu := bsqAutoFFu s σ χ χt; let ffv := bsqAutoFFv s σ ξ ξt
  let fgu := bsqAutoFGu t τ χ χh; let fgv := bsqAutoFGv t τ ξ ξh
  ((σ ^ 2 * τ ^ 2 * (s * σ * ξh * (σ * χt - s * χ) - t * τ * ξt * (τ * χh - t * χ)) -
      ρ * r * δ) * ζ +
    σ ^ 2 * t ^ 2 * ξt * fgv - s ^ 2 * τ ^ 2 * ξh * ffv + (τ ^ 3 * ffu - σ ^ 3 * fgu) * δ) /
    (σ ^ 2 * τ ^ 2 * ((fgu - ffu) * ζ + fgv - ffv))

/-- Shared autonomous side expression `(σ/s) \wt{ζ}` (`(4.19c)`) and `(τ/t) \wh{ζ}` (`(4.19d)`). -/
def bsqAutoSideZetaMap (s t r δ χ ξ ffu ffv ζ : K) : K :=
  ((ffu * ffv + r * χ * ffv + s * t * r * δ) * ζ + ffv ^ 2 - s * t * ffu * δ + r * ξ * ffv) /
    ((-ffu ^ 2 - r * ffv - r * χ * ffu - r ^ 2 * ξ) * ζ - (ffu * ffv + r * χ * ffv + s * t * r * δ))

/-- Autonomous side equation RHS for `\wt{ζ}` (`(4.19c)`). -/
def bsqAutoSideZetaT (s σ t r δ χ χt ξ ξt ζ : K) : K :=
  (s / σ) * bsqAutoSideZetaMap s t r δ χ ξ (bsqAutoFFu s σ χ χt) (bsqAutoFFv s σ ξ ξt) ζ

/-- Repaired autonomous side equation RHS for `\wh{ζ}` (`(4.19d)` with `\fg_u, \fg_v`). -/
def bsqAutoSideZetaH (s t τ r δ χ χh ξ ξh ζ : K) : K :=
  (t / τ) * bsqAutoSideZetaMap s t r δ χ ξ (bsqAutoFGu t τ χ χh) (bsqAutoFGv t τ ξ ξh) ζ

theorem bsqAutoStepChi_def (s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ : K) :
    bsqAutoStepChi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ =
      let ffu := bsqAutoFFu s σ χ χt; let ffv := bsqAutoFFv s σ ξ ξt
      let fgu := bsqAutoFGu t τ χ χh; let fgv := bsqAutoFGv t τ ξ ξh
      ((s * t * (σ * t * χt * fgu - s * τ * χh * ffu) +
          r * (σ ^ 2 * t ^ 2 * ξt - s ^ 2 * τ ^ 2 * ξh)) * ζ +
        s * t * (σ * t * χt * fgv - s * τ * χh * ffv) - ρ * r * δ) /
        (s * t * σ * τ * ((fgu - ffu) * ζ + fgv - ffv)) := by rfl

theorem bsqAutoStepXi_def (s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ : K) :
    bsqAutoStepXi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ =
      let ffu := bsqAutoFFu s σ χ χt; let ffv := bsqAutoFFv s σ ξ ξt
      let fgu := bsqAutoFGu t τ χ χh; let fgv := bsqAutoFGv t τ ξ ξh
      ((σ ^ 2 * τ ^ 2 * (s * σ * ξh * (σ * χt - s * χ) - t * τ * ξt * (τ * χh - t * χ)) -
          ρ * r * δ) * ζ +
        σ ^ 2 * t ^ 2 * ξt * fgv - s ^ 2 * τ ^ 2 * ξh * ffv + (τ ^ 3 * ffu - σ ^ 3 * fgu) * δ) /
        (σ ^ 2 * τ ^ 2 * ((fgu - ffu) * ζ + fgv - ffv)) := by rfl

theorem bsqAutoSideZetaT_def (s σ t r δ χ χt ξ ξt ζ : K) :
    bsqAutoSideZetaT s σ t r δ χ χt ξ ξt ζ =
      (s / σ) * bsqAutoSideZetaMap s t r δ χ ξ (bsqAutoFFu s σ χ χt) (bsqAutoFFv s σ ξ ξt) ζ := by
  rfl

theorem bsqAutoSideZetaH_def (s t τ r δ χ χh ξ ξh ζ : K) :
    bsqAutoSideZetaH s t τ r δ χ χh ξ ξh ζ =
      (t / τ) * bsqAutoSideZetaMap s t r δ χ ξ (bsqAutoFGu t τ χ χh) (bsqAutoFGv t τ ξ ξh) ζ := by
  rfl

/-- Repaired autonomous lattice BSQ-Q3 system `\eqref{eq:autouvz}` (`(4.19a–d)`). -/
def BSQQ3AutoSystem (s σ t τ r ρ δ : K) (χ ξ ζ : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ,
    shift2N (shift2M χ) (n, m) = bsqAutoStepChi s σ t τ r ρ δ (χ (n, m)) (shift2N χ (n, m))
      (shift2M χ (n, m)) (ξ (n, m)) (shift2N ξ (n, m)) (shift2M ξ (n, m)) (ζ (n, m)) ∧
    shift2N (shift2M ξ) (n, m) = bsqAutoStepXi s σ t τ r ρ δ (χ (n, m)) (shift2N χ (n, m))
      (shift2M χ (n, m)) (ξ (n, m)) (shift2N ξ (n, m)) (shift2M ξ (n, m)) (ζ (n, m)) ∧
    shift2N ζ (n, m) = bsqAutoSideZetaT s σ t r δ (χ (n, m)) (shift2N χ (n, m)) (ξ (n, m))
      (shift2N ξ (n, m)) (ζ (n, m)) ∧
    shift2M ζ (n, m) = bsqAutoSideZetaH s t τ r δ (χ (n, m)) (shift2M χ (n, m)) (ξ (n, m))
      (shift2M ξ (n, m)) (ζ (n, m))

theorem bsqQ3AutoSystem_iff (s σ t τ r ρ δ : K) (χ ξ ζ : ℤ × ℤ → K) :
    BSQQ3AutoSystem s σ t τ r ρ δ χ ξ ζ ↔
      ∀ n m : ℤ,
        shift2N (shift2M χ) (n, m) = bsqAutoStepChi s σ t τ r ρ δ (χ (n, m)) (shift2N χ (n, m))
          (shift2M χ (n, m)) (ξ (n, m)) (shift2N ξ (n, m)) (shift2M ξ (n, m)) (ζ (n, m)) ∧
        shift2N (shift2M ξ) (n, m) = bsqAutoStepXi s σ t τ r ρ δ (χ (n, m)) (shift2N χ (n, m))
          (shift2M χ (n, m)) (ξ (n, m)) (shift2N ξ (n, m)) (shift2M ξ (n, m)) (ζ (n, m)) ∧
        shift2N ζ (n, m) = bsqAutoSideZetaT s σ t r δ (χ (n, m)) (shift2N χ (n, m)) (ξ (n, m))
          (shift2N ξ (n, m)) (ζ (n, m)) ∧
        shift2M ζ (n, m) = bsqAutoSideZetaH s t τ r δ (χ (n, m)) (shift2M χ (n, m)) (ξ (n, m))
          (shift2M ξ (n, m)) (ζ (n, m)) := by rfl

private lemma bsqAuto_stepChi_equiv {s σ t τ r ρ δ Lam χ χt χh ξ ξt ξh ζ : K}
    (hs : s ≠ 0) (hsig : σ ≠ 0) (ht : t ≠ 0) (htau : τ ≠ 0) (hLam : Lam ≠ 0) :
    bsqQ3StepUVal (s ^ 3) (σ ^ 3) (t ^ 3) (τ ^ 3) r ρ (Lam ^ 3 * (s * t * δ / r))
      (Lam * χ) ((σ / s) * Lam * χt) ((τ / t) * Lam * χh)
      (Lam ^ 2 * ξ) ((σ / s) ^ 2 * Lam ^ 2 * ξt) ((τ / t) ^ 2 * Lam ^ 2 * ξh) (Lam * ζ) =
      ((σ * τ) / (s * t)) * Lam * bsqAutoStepChi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ := by
  rw [bsqQ3StepUVal_def, bsqAutoStepChi_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqAutoFFu_def, bsqAutoFFv_def, bsqAutoFGu_def, bsqAutoFGv_def]
  dsimp only
  let den0 := ((τ ^ 3 * χ - t ^ 2 * τ * χh) - (σ ^ 3 * χ - s ^ 2 * σ * χt)) * ζ +
    (τ ^ 3 * ξ - t * τ ^ 2 * ξh) - (σ ^ 3 * ξ - s * σ ^ 2 * ξt)
  let den1 := s ^ 3 * t ^ 3 * ((τ ^ 3 * (Lam * χ) - t ^ 3 * (τ / t * Lam * χh) -
      (σ ^ 3 * (Lam * χ) - s ^ 3 * (σ / s * Lam * χt))) * (Lam * ζ) +
      (τ ^ 3 * (Lam ^ 2 * ξ) - t ^ 3 * ((τ / t) ^ 2 * Lam ^ 2 * ξh)) -
      (σ ^ 3 * (Lam ^ 2 * ξ) - s ^ 3 * ((σ / s) ^ 2 * Lam ^ 2 * ξt)))
  have hden1_eq : den1 = s ^ 3 * t ^ 3 * Lam ^ 2 * den0 := by
    dsimp only [den1, den0]; field_simp
  by_cases hden : den0 = 0
  · have hden1 : den1 = 0 := by rw [hden1_eq, hden, mul_zero]
    have hden2 : s * t * σ * τ * den0 = 0 := by rw [hden, mul_zero]
    dsimp only [den1] at hden1; dsimp only [den0] at hden2
    rw [hden1, hden2, div_zero, div_zero, mul_zero]
  · have hden1 : den1 ≠ 0 := by
      rw [hden1_eq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hs) (pow_ne_zero 3 ht))
        (pow_ne_zero 2 hLam)) hden
    have hden2 : s * t * σ * τ * den0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hsig) htau) hden
    dsimp only [den1] at hden1; dsimp only [den0] at hden2
    field_simp [hs, hsig, ht, htau, hLam, hden1, hden2]; ring

private lemma bsqAuto_stepXi_equiv {s σ t τ r ρ δ Lam χ χt χh ξ ξt ξh ζ : K}
    (hs : s ≠ 0) (hsig : σ ≠ 0) (ht : t ≠ 0) (htau : τ ≠ 0) (hr : r ≠ 0) (hLam : Lam ≠ 0) :
    bsqQ3StepVVal (s ^ 3) (σ ^ 3) (t ^ 3) (τ ^ 3) r ρ (Lam ^ 3 * (s * t * δ / r))
      (Lam * χ) ((σ / s) * Lam * χt) ((τ / t) * Lam * χh)
      (Lam ^ 2 * ξ) ((σ / s) ^ 2 * Lam ^ 2 * ξt) ((τ / t) ^ 2 * Lam ^ 2 * ξh) (Lam * ζ) =
      ((σ * τ) / (s * t)) ^ 2 * Lam ^ 2 * bsqAutoStepXi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ := by
  rw [bsqQ3StepVVal_def, bsqAutoStepXi_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqAutoFFu_def, bsqAutoFFv_def, bsqAutoFGu_def, bsqAutoFGv_def]
  dsimp only
  let den0 := ((τ ^ 3 * χ - t ^ 2 * τ * χh) - (σ ^ 3 * χ - s ^ 2 * σ * χt)) * ζ +
    (τ ^ 3 * ξ - t * τ ^ 2 * ξh) - (σ ^ 3 * ξ - s * σ ^ 2 * ξt)
  let den1 := s ^ 3 * t ^ 3 * ((τ ^ 3 * (Lam * χ) - t ^ 3 * (τ / t * Lam * χh) -
      (σ ^ 3 * (Lam * χ) - s ^ 3 * (σ / s * Lam * χt))) * (Lam * ζ) +
      (τ ^ 3 * (Lam ^ 2 * ξ) - t ^ 3 * ((τ / t) ^ 2 * Lam ^ 2 * ξh)) -
      (σ ^ 3 * (Lam ^ 2 * ξ) - s ^ 3 * ((σ / s) ^ 2 * Lam ^ 2 * ξt)))
  have hden1_eq : den1 = s ^ 3 * t ^ 3 * Lam ^ 2 * den0 := by
    dsimp only [den1, den0]; field_simp
  by_cases hden : den0 = 0
  · have hden1 : den1 = 0 := by rw [hden1_eq, hden, mul_zero]
    have hden2 : σ ^ 2 * τ ^ 2 * den0 = 0 := by rw [hden, mul_zero]
    dsimp only [den1] at hden1; dsimp only [den0] at hden2
    rw [hden1, hden2, div_zero, div_zero, mul_zero]
  · have hden1 : den1 ≠ 0 := by
      rw [hden1_eq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hs) (pow_ne_zero 3 ht))
        (pow_ne_zero 2 hLam)) hden
    have hden2 : σ ^ 2 * τ ^ 2 * den0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsig) (pow_ne_zero 2 htau)) hden
    dsimp only [den1] at hden1; dsimp only [den0] at hden2
    field_simp [hs, hsig, ht, htau, hr, hLam, hden1, hden2]; ring

private lemma bsqAuto_sideZeta_equiv {s σ t r δ Lam χ χt ξ ξt ζ : K}
    (hs : s ≠ 0) (hsig : σ ≠ 0) (hr : r ≠ 0) (hLam : Lam ≠ 0) :
    bsqQ3SideZTVal (s ^ 3) (σ ^ 3) r (Lam ^ 3 * (s * t * δ / r))
      (Lam * χ) ((σ / s) * Lam * χt) (Lam ^ 2 * ξ) ((σ / s) ^ 2 * Lam ^ 2 * ξt) (Lam * ζ) =
      (σ / s) * Lam * bsqAutoSideZetaT s σ t r δ χ χt ξ ξt ζ := by
  rw [bsqQ3SideZTVal_def, bsqSideZMap_def, bsqAutoSideZetaT_def, bsqAutoSideZetaMap,
    bsqFu_def, bsqFv_def, bsqAutoFFu_def, bsqAutoFFv_def]
  let ffu := σ ^ 3 * χ - s ^ 2 * σ * χt; let ffv := σ ^ 3 * ξ - s * σ ^ 2 * ξt
  let den2 := (-ffu ^ 2 - r * ffv - r * χ * ffu - r ^ 2 * ξ) * ζ -
    (ffu * ffv + r * χ * ffv + s * t * r * δ)
  let den1 := (-(σ ^ 3 * (Lam * χ) - s ^ 3 * (σ / s * Lam * χt)) ^ 2 -
        r * (Lam * χ * (σ ^ 3 * (Lam * χ) - s ^ 3 * (σ / s * Lam * χt)) +
          (σ ^ 3 * (Lam ^ 2 * ξ) - s ^ 3 * ((σ / s) ^ 2 * Lam ^ 2 * ξt))) -
        r ^ 2 * (Lam ^ 2 * ξ)) * (Lam * ζ) -
      (σ ^ 3 * (Lam * χ) - s ^ 3 * (σ / s * Lam * χt)) *
        (σ ^ 3 * (Lam ^ 2 * ξ) - s ^ 3 * ((σ / s) ^ 2 * Lam ^ 2 * ξt)) -
      r * (Lam * χ) * (σ ^ 3 * (Lam ^ 2 * ξ) - s ^ 3 * ((σ / s) ^ 2 * Lam ^ 2 * ξt)) -
      r ^ 2 * (Lam ^ 3 * (s * t * δ / r))
  have hden_eq : den1 = Lam ^ 3 * den2 := by
    dsimp only [den1, den2, ffu, ffv]; field_simp [hs, hr]; ring
  by_cases h0 : den2 = 0
  · have h1 : den1 = 0 := by rw [hden_eq, h0, mul_zero]
    dsimp only [den1] at h1; dsimp only [den2, ffu, ffv] at h0
    rw [h1, div_zero, h0, div_zero, mul_zero, mul_zero]
  · have h1 : den1 ≠ 0 := by rw [hden_eq]; exact mul_ne_zero (pow_ne_zero 3 hLam) h0
    dsimp only [den1] at h1; dsimp only [den2, ffu, ffv] at h0
    field_simp [hs, hsig, hr, hLam, h0, h1]; ring

/-- Equivalence between the non-autonomous BSQ-Q3 system `(1.7)` (`δ ↦ s t δ / r`) and the
repaired autonomous system `(4.19a–d)`. -/
theorem bsqQ3System_iff_auto {s σ t τ p q α β δ : K} {u v z χ ξ ζ : ℤ × ℤ → K}
    (hs3 : s ^ 3 = bsqS3 p α) (hsig3 : σ ^ 3 = bsqSig3 q α)
    (ht3 : t ^ 3 = bsqT3 p β) (htau3 : τ ^ 3 = bsqTau3 q β)
    (hs : s ≠ 0) (hsig : σ ≠ 0) (ht : t ≠ 0) (htau : τ ≠ 0) (hr : bsqR p q ≠ 0)
    (hu : ∀ n m : ℤ, u (n, m) = bsqLambda s σ t τ n m * χ (n, m))
    (hv : ∀ n m : ℤ, v (n, m) = bsqLambda s σ t τ n m ^ 2 * ξ (n, m))
    (hz : ∀ n m : ℤ, z (n, m) = bsqLambda s σ t τ n m * ζ (n, m)) :
    BSQQ3System p q α β (s * t * δ / bsqR p q) u v z ↔
      BSQQ3AutoSystem s σ t τ (bsqR p q) (bsqRho α β) δ χ ξ ζ := by
  rw [bsqQ3System_iff, bsqQ3AutoSystem_iff]
  refine forall₂_congr fun n m ↦ ?_
  let Lam := bsqLambda s σ t τ n m
  have hLam : Lam ≠ 0 := bsqLambda_ne_zero hs hsig ht htau n m
  have hLamt : bsqLambda s σ t τ (n + 1) m = (σ / s) * Lam := bsqLambda_shiftN hs hsig n m
  have hLamh : bsqLambda s σ t τ n (m + 1) = (τ / t) * Lam := bsqLambda_shiftM ht htau n m
  have hLamth : bsqLambda s σ t τ (n + 1) (m + 1) = ((σ * τ) / (s * t)) * Lam := by
    rw [bsqLambda_shiftN hs hsig n (m + 1), bsqLambda_shiftM ht htau n m]; ring
  have hDelta : bsqDelta p q α β (s * t * δ / bsqR p q) n m =
      Lam ^ 3 * (s * t * δ / bsqR p q) :=
    (bsqLambda_pow_three_mul hs3 hsig3 ht3 htau3 n m).symm
  have hut : shift2N u (n, m) = (σ / s) * Lam * shift2N χ (n, m) := by
    rw [shift2N_apply, hu, hLamt, shift2N_apply]
  have huh : shift2M u (n, m) = (τ / t) * Lam * shift2M χ (n, m) := by
    rw [shift2M_apply, hu, hLamh, shift2M_apply]
  have huth : shift2N (shift2M u) (n, m) =
      ((σ * τ) / (s * t)) * Lam * shift2N (shift2M χ) (n, m) := by
    rw [shift2N_apply, shift2M_apply, hu, hLamth, shift2N_apply, shift2M_apply]
  have hvt : shift2N v (n, m) = (σ / s) ^ 2 * Lam ^ 2 * shift2N ξ (n, m) := by
    rw [shift2N_apply, hv, hLamt, shift2N_apply]; ring
  have hvh : shift2M v (n, m) = (τ / t) ^ 2 * Lam ^ 2 * shift2M ξ (n, m) := by
    rw [shift2M_apply, hv, hLamh, shift2M_apply]; ring
  have hvth : shift2N (shift2M v) (n, m) =
      ((σ * τ) / (s * t)) ^ 2 * Lam ^ 2 * shift2N (shift2M ξ) (n, m) := by
    rw [shift2N_apply, shift2M_apply, hv, hLamth, shift2N_apply, shift2M_apply]; ring
  have hzt : shift2N z (n, m) = (σ / s) * Lam * shift2N ζ (n, m) := by
    rw [shift2N_apply, hz, hLamt, shift2N_apply]
  have hzh : shift2M z (n, m) = (τ / t) * Lam * shift2M ζ (n, m) := by
    rw [shift2M_apply, hz, hLamh, shift2M_apply]
  have hc1 : (σ * τ) / (s * t) * Lam ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hsig htau) (mul_ne_zero hs ht)) hLam
  have hc2 : ((σ * τ) / (s * t)) ^ 2 * Lam ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (div_ne_zero (mul_ne_zero hsig htau) (mul_ne_zero hs ht)))
      (pow_ne_zero 2 hLam)
  have hct : (σ / s) * Lam ≠ 0 := mul_ne_zero (div_ne_zero hsig hs) hLam
  have hch : (τ / t) * Lam ≠ 0 := mul_ne_zero (div_ne_zero htau ht) hLam
  simp only [hDelta, bsqQ3StepU_def, bsqQ3StepV_def, bsqQ3SideZT_def, bsqQ3SideZH_def,
    ← hs3, ← hsig3, ← ht3, ← htau3, hu, hv, hz, hut, huh, huth, hvt, hvh, hvth, hzt, hzh]
  rw [bsqAuto_stepChi_equiv hs hsig ht htau hLam,
    bsqAuto_stepXi_equiv hs hsig ht htau hr hLam,
    bsqAuto_sideZeta_equiv hs hsig hr hLam]
  have hsideH : bsqQ3SideZHVal (t ^ 3) (τ ^ 3) (bsqR p q) (Lam ^ 3 * (s * t * δ / bsqR p q))
      (Lam * χ (n, m)) (τ / t * Lam * shift2M χ (n, m))
      (Lam ^ 2 * ξ (n, m)) ((τ / t) ^ 2 * Lam ^ 2 * shift2M ξ (n, m)) (Lam * ζ (n, m)) =
      (τ / t) * Lam * bsqAutoSideZetaH s t τ (bsqR p q) δ (χ (n, m)) (shift2M χ (n, m))
        (ξ (n, m)) (shift2M ξ (n, m)) (ζ (n, m)) := by
    have h := bsqAuto_sideZeta_equiv (t := s) (δ := δ) (χ := χ (n, m)) (χt := shift2M χ (n, m))
      (ξ := ξ (n, m)) (ξt := shift2M ξ (n, m)) (ζ := ζ (n, m)) ht htau hr hLam
    simpa [bsqQ3SideZTVal_def, bsqQ3SideZHVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqAutoSideZetaT_def, bsqAutoSideZetaH_def, bsqAutoFFu_def, bsqAutoFFv_def,
      bsqAutoFGu_def, bsqAutoFGv_def, bsqAutoSideZetaMap, mul_comm s t] using h
  rw [hsideH]
  refine and_congr (mul_right_inj' hc1)
    (and_congr (mul_right_inj' hc2) (and_congr (mul_right_inj' hct) (mul_right_inj' hch)))

private lemma fact_prime_31 : Fact (Nat.Prime 31) := ⟨by decide⟩

private lemma div_ne_of_cross {n1 n2 d : K}
    (hd : d ≠ 0) (h : n1 ≠ n2) : n1 / d ≠ n2 / d :=
  fun heq ↦ h (mul_right_cancel₀ hd ((div_eq_div_iff hd hd).mp heq))

private lemma mul_div_ne_mul_div_of_cross {a b n1 d1 n2 d2 : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (h : n1 * d2 ≠ n2 * d1) :
    (a / b) * (n1 / d1) ≠ (a / b) * (n2 / d2) :=
  fun heq ↦ h ((div_eq_div_iff hd1 hd2).mp (mul_left_cancel₀ (div_ne_zero ha hb) heq))

/-- Counterexample over `ZMod 31` refuting the literal printed `(4.19a)`, `(4.19b)`, and `(4.19d)`
(`main.tex:1759–1763, 1775`) on an actual solution of `s^3 = p^3 - α^3`, `σ^3 = q^3 - α^3`,
`t^3 = p^3 - β^3`, `τ^3 = q^3 - β^3` with all parameters nonzero and `r, ρ, δ ≠ 0`. -/
theorem literal_4_19abd_counterexample :
    ∃ (K : Type) (_ : Field K) (p q α β s σ t τ δ χ χt χh ξ ξt ξh ζ : K),
      p ≠ 0 ∧ q ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ s ≠ 0 ∧ σ ≠ 0 ∧ t ≠ 0 ∧ τ ≠ 0 ∧
      bsqR p q ≠ 0 ∧ bsqRho α β ≠ 0 ∧ δ ≠ 0 ∧
      s ^ 3 = bsqS3 p α ∧ σ ^ 3 = bsqSig3 q α ∧
      t ^ 3 = bsqT3 p β ∧ τ ^ 3 = bsqTau3 q β ∧
      let r := bsqR p q; let ρ := bsqRho α β
      let ffu := bsqAutoFFu s σ χ χt; let ffv := bsqAutoFFv s σ ξ ξt
      let fgu := bsqAutoFGu t τ χ χh; let fgv := bsqAutoFGv t τ ξ ξh
      let lit419a :=
        ((s * t * (σ * t * χt * fgu - s * τ * χh * ffu) +
            r * (s ^ 2 * τ ^ 2 * ξt - σ ^ 2 * t ^ 2 * ξh)) * ζ +
          s * t * (σ * t * χt * fgv - s * τ * χh * ffv) + ρ * r * δ) /
          (s * t * σ * τ * ((fgu - ffu) * ζ + fgv - ffv))
      let lit419b :=
        ((σ ^ 2 * τ ^ 2 * (s * σ * ξh * (σ * χt - s * χ) - t * τ * ξt * (τ * χh - t * χ)) +
            ρ * r * δ) * ζ +
          σ ^ 2 * t ^ 2 * ξt * fgv - s ^ 2 * τ ^ 2 * ξh * ffv + (τ ^ 3 * ffu - σ ^ 3 * fgu) * δ) /
          (σ ^ 2 * τ ^ 2 * ((fgu - ffu) * ζ + fgv - ffv))
      let lit419d := (t / τ) * bsqAutoSideZetaMap s t r δ χ ξ ffu ffv ζ
      lit419a ≠ bsqAutoStepChi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ ∧
      lit419b ≠ bsqAutoStepXi s σ t τ r ρ δ χ χt χh ξ ξt ξh ζ ∧
      lit419d ≠ bsqAutoSideZetaH s t τ r δ χ χh ξ ξh ζ := by
  refine ⟨ZMod 31, @ZMod.instField 31 fact_prime_31,
    25, 27, 20, 30, 30, 15, 20, 30, 1, 1, 2, 3, 1, 5, 7, 1, ?_⟩
  dsimp only
  simp only [bsqR_def, bsqRho_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def,
    bsqAutoFFu_def, bsqAutoFFv_def, bsqAutoFGu_def, bsqAutoFGv_def,
    bsqAutoStepChi_def, bsqAutoStepXi_def, bsqAutoSideZetaH_def, bsqAutoSideZetaMap]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact @div_ne_of_cross (ZMod 31) (@ZMod.instField 31 fact_prime_31) _ _ _
      (by decide) (by decide)
  · exact @div_ne_of_cross (ZMod 31) (@ZMod.instField 31 fact_prime_31) _ _ _
      (by decide) (by decide)
  · exact @mul_div_ne_mul_div_of_cross (ZMod 31) (@ZMod.instField 31 fact_prime_31) _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Autonomous

/-! ### 3. Gauge lift `G₀`, internal consistency `(4.20)`, and literal errata -/

section InternalConsistency

variable {K : Type*} [Field K]

/-- Explicit `3 × 3` matrix `G₀` realizing arbitrary `(Δ, u, v, z)` with `G₀ 0 2 = 1 ≠ 0`,
`G₀.det = Δ`, `gaugeU G₀ = u`, `gaugeV G₀ = v`, and `gaugeZ G₀ = z`. -/
def g0Matrix (Δ u v z : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![u + z, 0, 1], ![Δ + z * v + z ^ 2 * (u + z), -z, 0], ![-v - z * (u + z), 1, 0]]

theorem g0Matrix_def (Δ u v z : K) :
    g0Matrix Δ u v z = Matrix.of
      ![![u + z, 0, 1], ![Δ + z * v + z ^ 2 * (u + z), -z, 0], ![-v - z * (u + z), 1, 0]] := by
  rfl

@[simp] theorem g0Matrix_02 (Δ u v z : K) : g0Matrix Δ u v z 0 2 = 1 := by simp [g0Matrix_def]
@[simp] theorem g0Matrix_det (Δ u v z : K) : (g0Matrix Δ u v z).det = Δ := by
  rw [g0Matrix_def, Matrix.det_fin_three]; simp; ring
@[simp] theorem gaugeU_g0Matrix (Δ u v z : K) : gaugeU (g0Matrix Δ u v z) = u := by
  rw [gaugeU_apply, g0Matrix_def]; simp
@[simp] theorem gaugeV_g0Matrix (Δ u v z : K) : gaugeV (g0Matrix Δ u v z) = v := by
  rw [gaugeV_apply, g0Matrix_def]; simp; ring
@[simp] theorem gaugeZ_g0Matrix (Δ u v z : K) : gaugeZ (g0Matrix Δ u v z) = z := by
  rw [gaugeZ_eq, g0Matrix_def]; simp

private lemma g0_gh_entries (p q β Δ u uh v vh z : K)
    (ht : bsqT3 p β ≠ 0) (hr : bsqR p q ≠ 0) :
    let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
    let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
    let r := bsqR p q; let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
    let xh := gu / r - z; let wh := -gv / r - z * xh
    let Gh := gaugeStep (bsqGaugeLaxMat 0 0 wh xh p β) (bsqGaugeLaxMat 0 0 wh xh q β)
      (g0Matrix Δ u v z)
    (Gh 0 0 = -z) ∧
    (Gh 0 1 = (gu * z + gv - r * z ^ 2) / r) ∧
    (Gh 0 2 = (Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
        gv * r * u + gv * r * z + r ^ 2 * v * z) / (r ^ 2 * t3)) ∧
    (Gh 1 0 = 1) ∧
    (Gh 1 1 = (-gu + r * z) / r) ∧
    (Gh 1 2 = -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) / (r ^ 2 * t3)) ∧
    (Gh 2 0 = 0) ∧
    (Gh 2 1 = tau3) ∧
    (Gh 2 2 = tau3 * (gu + r * u) / (r * t3)) := by
  intro gu gv r t3 tau3 xh wh Gh
  have hr_ne : r ≠ 0 := hr; have ht_ne : t3 ≠ 0 := ht
  have ht' : p ^ 3 - β ^ 3 ≠ 0 := by rwa [← bsqT3_def]
  have hinv : (bsqGaugeLaxMat 0 0 wh xh p β)⁻¹ =
      t3⁻¹ • Matrix.of ![![0, 0, 1], ![t3, 0, wh], ![0, t3, xh]] := by
    rw [bsqGaugeLaxMat_inv, ← bsqT3_eq_bsqS3]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_three, bsqGaugeLaxMat_def, bsqT3_def, t3]
  have hq : bsqGaugeLaxMat 0 0 wh xh q β =
      Matrix.of ![![-wh, 1, 0], ![-xh, 0, 1], ![tau3, 0, 0]] := by
    rw [bsqGaugeLaxMat_def]; simp [tau3, bsqTau3_def]
  have hmul : ∀ i j : Fin 3, Gh i j = t3⁻¹ * ∑ k : Fin 3,
      (Matrix.of ![![-wh, 1, 0], ![-xh, 0, 1], ![tau3, 0, 0]] * g0Matrix Δ u v z) i k *
      (Matrix.of ![![0, 0, 1], ![t3, 0, wh], ![0, t3, xh]]) k j := fun i j ↦ by
    dsimp only [Gh]; rw [gaugeStep_def, hinv, hq, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hmul _ _]; dsimp only [wh, xh]; simp only [Fin.sum_univ_three, Matrix.mul_apply,
      g0Matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]) <;>
    field_simp [ht_ne, hr_ne] <;> ring

private lemma g0_gth_num_poly_id (s3 r rho Δ u v fu fv gu gv z : K)
    (hr : r ≠ 0) (ht3 : s3 + rho ≠ 0) (hKw : (gu - fu) * z + gv - fv ≠ 0) :
    let sig3 := s3 - r; let t3 := s3 + rho; let tau3 := s3 - r + rho
    let Kw := (gu - fu) * z + gv - fv
    let wth := (fu - gu) / Kw; let xth := r * rho / Kw
    let g00 := -z; let g01 := (gu * z + gv - r * z ^ 2) / r
    let g02 := (Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
        gv * r * u + gv * r * z + r ^ 2 * v * z) / (r ^ 2 * t3)
    let g10 := (1 : K); let g11 := (-gu + r * z) / r
    let g12 := -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) / (r ^ 2 * t3)
    let g21 := tau3; let g22 := tau3 * (gu + r * u) / (r * t3)
    r * t3 * Kw ^ 2 * (-(g00 * g12 * xth) + g00 * g22 * wth - g01 * g12 * wth * xth +
      g01 * g22 * wth ^ 2 + g02 * g10 * xth + g02 * g11 * wth * xth -
      g02 * g21 * wth ^ 2 - g10 * g22 - g11 * g22 * wth + g12 * g21 * wth) =
      -((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
        (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ) := by
  intro sig3 t3 tau3 Kw wth xth g00 g01 g02 g10 g11 g12 g21 g22
  have ht3' : t3 ≠ 0 := ht3
  have hKw' : Kw ≠ 0 := hKw
  have h1 : r * t3 * Kw ^ 2 * (-(g00 * g12 * xth) + g00 * g22 * wth - g01 * g12 * wth * xth +
      g01 * g22 * wth ^ 2 + g02 * g10 * xth + g02 * g11 * wth * xth -
      g02 * g21 * wth ^ 2 - g10 * g22 - g11 * g22 * wth + g12 * g21 * wth) =
      r * t3 * (-(g00 * g12 * (r * rho) * Kw) + g00 * g22 * (fu - gu) * Kw -
        g01 * g12 * (fu - gu) * (r * rho) + g01 * g22 * (fu - gu) ^ 2 +
        g02 * g10 * (r * rho) * Kw + g02 * g11 * (fu - gu) * (r * rho) -
        g02 * g21 * (fu - gu) ^ 2 - g10 * g22 * Kw ^ 2 -
        g11 * g22 * (fu - gu) * Kw + g12 * g21 * (fu - gu) * Kw) := by
    dsimp only [wth, xth]; field_simp [hKw']
  rw [h1]
  have hg01 : r * g01 = gu * z + gv - r * z ^ 2 := by dsimp only [g01]; field_simp [hr]
  have hg11 : r * g11 = -gu + r * z := by dsimp only [g11]; field_simp [hr]
  have hg02 : r ^ 2 * t3 * g02 = Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
      gv * r * u + gv * r * z + r ^ 2 * v * z := by dsimp only [g02]; field_simp [hr, ht3']
  have hg12 : r ^ 2 * t3 * g12 = -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) := by
    dsimp only [g12]; field_simp [hr, ht3']
  have hg22 : r * t3 * g22 = tau3 * (gu + r * u) := by dsimp only [g22]; field_simp [hr, ht3']
  have hmul : r ^ 2 * (r * t3 * (-(g00 * g12 * (r * rho) * Kw) + g00 * g22 * (fu - gu) * Kw -
      g01 * g12 * (fu - gu) * (r * rho) + g01 * g22 * (fu - gu) ^ 2 +
      g02 * g10 * (r * rho) * Kw + g02 * g11 * (fu - gu) * (r * rho) -
      g02 * g21 * (fu - gu) ^ 2 - g10 * g22 * Kw ^ 2 -
      g11 * g22 * (fu - gu) * Kw + g12 * g21 * (fu - gu) * Kw)) =
      r ^ 2 * (-((tau3 * fv - sig3 * gv) *
        (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
        (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ)) := by
    calc _ = -(g00 * (r ^ 2 * t3 * g12) * (r ^ 2 * rho) * Kw) +
          g00 * (r * t3 * g22) * r ^ 2 * (fu - gu) * Kw -
          (r * g01) * (r ^ 2 * t3 * g12) * (fu - gu) * (r * rho) +
          (r * g01) * (r * t3 * g22) * r * (fu - gu) ^ 2 +
          (r ^ 2 * t3 * g02) * g10 * (r ^ 2 * rho) * Kw +
          (r ^ 2 * t3 * g02) * (r * g11) * (fu - gu) * (r * rho) -
          (r ^ 2 * t3 * g02) * g21 * r * (fu - gu) ^ 2 -
          g10 * (r * t3 * g22) * r ^ 2 * Kw ^ 2 -
          (r * g11) * (r * t3 * g22) * r * (fu - gu) * Kw +
          (r ^ 2 * t3 * g12) * g21 * r * (fu - gu) * Kw := by ring
      _ = _ := by
          rw [hg01, hg11, hg02, hg12, hg22]
          dsimp only [g00, g10, g21, Kw, sig3, t3, tau3]
          ring
  exact (mul_eq_mul_left_iff.mp hmul).resolve_right (pow_ne_zero 2 hr)

private lemma g0_gth_den_poly_id (s3 r rho Δ u v fu fv gu gv z : K)
    (hr : r ≠ 0) (ht3 : s3 + rho ≠ 0) (hKw : (gu - fu) * z + gv - fv ≠ 0) :
    let sig3 := s3 - r; let t3 := s3 + rho; let tau3 := s3 - r + rho
    let Kw := (gu - fu) * z + gv - fv
    let wth := (fu - gu) / Kw; let xth := r * rho / Kw
    let g00 := -z; let g01 := (gu * z + gv - r * z ^ 2) / r
    let g02 := (Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
        gv * r * u + gv * r * z + r ^ 2 * v * z) / (r ^ 2 * t3)
    let g10 := (1 : K); let g11 := (-gu + r * z) / r
    let g12 := -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) / (r ^ 2 * t3)
    r * t3 * Kw ^ 2 * (-g00 * wth - g01 * wth ^ 2 - g02 * wth * xth + g10 + g11 * wth + g12 * xth) =
      -(s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        (r * s3 * (tau3 * v - gv) - r * t3 * (sig3 * v - fv)) * (fv - gv)) := by
  intro sig3 t3 tau3 Kw wth xth g00 g01 g02 g10 g11 g12
  have ht3' : t3 ≠ 0 := ht3
  have hKw' : Kw ≠ 0 := hKw
  have h1 : r * t3 * Kw ^ 2 * (-g00 * wth - g01 * wth ^ 2 - g02 * wth * xth +
      g10 + g11 * wth + g12 * xth) =
      r * t3 * (-g00 * (fu - gu) * Kw - g01 * (fu - gu) ^ 2 - g02 * (fu - gu) * (r * rho) +
        g10 * Kw ^ 2 + g11 * (fu - gu) * Kw + g12 * (r * rho) * Kw) := by
    dsimp only [wth, xth]; field_simp [hKw']
  rw [h1]
  have hg01 : r * g01 = gu * z + gv - r * z ^ 2 := by dsimp only [g01]; field_simp [hr]
  have hg11 : r * g11 = -gu + r * z := by dsimp only [g11]; field_simp [hr]
  have hg02 : r ^ 2 * t3 * g02 = Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
      gv * r * u + gv * r * z + r ^ 2 * v * z := by dsimp only [g02]; field_simp [hr, ht3']
  have hg12 : r ^ 2 * t3 * g12 = -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) := by
    dsimp only [g12]; field_simp [hr, ht3']
  have hmul : r * (r * t3 * (-g00 * (fu - gu) * Kw - g01 * (fu - gu) ^ 2 -
      g02 * (fu - gu) * (r * rho) + g10 * Kw ^ 2 + g11 * (fu - gu) * Kw +
      g12 * (r * rho) * Kw)) =
      r * (-(s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        (r * s3 * (tau3 * v - gv) - r * t3 * (sig3 * v - fv)) * (fv - gv))) := by
    calc _ = -(g00 * r ^ 2 * t3 * (fu - gu) * Kw) - (r * g01) * r * t3 * (fu - gu) ^ 2 -
          (r ^ 2 * t3 * g02) * (fu - gu) * (r * rho) + g10 * r ^ 2 * t3 * Kw ^ 2 +
          (r * g11) * r * t3 * (fu - gu) * Kw + (r ^ 2 * t3 * g12) * (r * rho) * Kw := by ring
      _ = _ := by
          rw [hg01, hg11, hg02, hg12]; dsimp only [g00, g10, Kw, sig3, t3, tau3]; ring
  exact (mul_eq_mul_left_iff.mp hmul).resolve_right hr

private lemma g0_gth_z_entries (p q α β Δ u ut uh v vt vh z : K)
    (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0) (hr : bsqR p q ≠ 0)
    (hKw : (bsqGu (bsqTau3 q β) (bsqT3 p β) u uh - bsqFu (bsqSig3 q α) (bsqS3 p α) u ut) * z +
      bsqGv (bsqTau3 q β) (bsqT3 p β) v vh - bsqFv (bsqSig3 q α) (bsqS3 p α) v vt ≠ 0) :
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut; let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
    let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh; let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
    let s3 := bsqS3 p α; let sig3 := bsqSig3 q α; let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
    let r := bsqR p q; let rho := bsqRho α β
    let Kw := (gu - fu) * z + gv - fv
    let xt := fu / r - z; let wt := -fv / r - z * xt
    let xh := gu / r - z; let wh := -gv / r - z * xh
    let wth := (xh - xt) / (wh - wt); let xth := -rho / (wh - wt)
    let Gh := gaugeStep (bsqGaugeLaxMat 0 0 wh xh p β) (bsqGaugeLaxMat 0 0 wh xh q β)
      (g0Matrix Δ u v z)
    let Gth := gaugeStep (bsqGaugeLaxMat wh 0 wth xth p α) (bsqGaugeLaxMat wh 0 wth xth q α) Gh
    (r * s3 * t3 * Kw ^ 2 * minor3 Gth 2 0 =
      -((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
        (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ)) ∧
    (r * s3 * t3 * Kw ^ 2 * Gth 0 2 =
      -(s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv))) := by
  intro fu fv gu gv s3 sig3 t3 tau3 r rho Kw xt wt xh wh wth xth Gh Gth
  have hr' : r ≠ 0 := hr; have hKw' : Kw ≠ 0 := hKw
  have hwt_wh : wh - wt = -Kw / r := by dsimp only [wh, wt, xh, xt, Kw]; field_simp [hr']; ring
  have hxh_xt : xh - xt = (gu - fu) / r := by dsimp only [xh, xt]; ring
  have hwth : wth = (fu - gu) / Kw := by
    dsimp only [wth]; rw [hxh_xt, hwt_wh]; field_simp [hr', hKw']; ring
  have hxth : xth = r * rho / Kw := by
    dsimp only [xth]; rw [hwt_wh]; field_simp [hr', hKw']
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    g0_gh_entries p q β Δ u uh v vh z ht hr
  have g00 : Gh 0 0 = -z := h00; have g10 : Gh 1 0 = 1 := h10; have g20 : Gh 2 0 = 0 := h20
  have g01 : Gh 0 1 = (gu * z + gv - r * z ^ 2) / r := h01
  have g02 : Gh 0 2 = (Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
      gv * r * u + gv * r * z + r ^ 2 * v * z) / (r ^ 2 * t3) := h02
  have g11 : Gh 1 1 = (-gu + r * z) / r := h11
  have g12 : Gh 1 2 = -(gu ^ 2 + gu * r * u + gv * r + r ^ 2 * v) / (r ^ 2 * t3) := h12
  have g21 : Gh 2 1 = tau3 := h21; have g22 : Gh 2 2 = tau3 * (gu + r * u) / (r * t3) := h22
  have hs' : p ^ 3 - α ^ 3 ≠ 0 := by rwa [← bsqS3_def]
  have hsig3 : sig3 = s3 - r := by
    dsimp only [sig3, s3, r]; simp only [bsqSig3_def, bsqS3_def, bsqR_def]; ring
  have ht3 : t3 = s3 + rho := by
    dsimp only [t3, s3, rho]; simp only [bsqT3_def, bsqS3_def, bsqRho_def]; ring
  have htau3 : tau3 = s3 - r + rho := by
    dsimp only [tau3, s3, r, rho]; simp only [bsqTau3_def, bsqS3_def, bsqR_def, bsqRho_def]; ring
  have hinv : (bsqGaugeLaxMat wh 0 wth xth p α)⁻¹ =
      s3⁻¹ • Matrix.of ![![0, -wh, 1], ![s3, -wh * wth, wth], ![0, s3 - wh * xth, xth]] := by
    rw [bsqGaugeLaxMat_inv]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_three, bsqGaugeLaxMat_def, bsqS3_def, s3] <;> ring
  have hq : bsqGaugeLaxMat wh 0 wth xth q α =
      Matrix.of ![![-wth, 1, 0], ![-xth, 0, 1], ![sig3 - wh * xth, 0, wh]] := by
    rw [bsqGaugeLaxMat_def]; simp [sig3, bsqSig3_def]
  have hstep_entry : ∀ i j : Fin 3, s3 * Gth i j =
      ∑ k : Fin 3, (Matrix.of ![![-wth, 1, 0], ![-xth, 0, 1], ![sig3 - wh * xth, 0, wh]] * Gh) i k *
        (Matrix.of ![![0, -wh, 1], ![s3, -wh * wth, wth], ![0, s3 - wh * xth, xth]]) k j :=
      fun i j ↦ by
    dsimp only [Gth]; rw [gaugeStep_def, hinv, hq, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hs, Matrix.mul_apply]
  have hstep20 : s3 * minor3 Gth 2 0 =
      -(Gh 0 0 * Gh 1 2 * xth) + Gh 0 0 * Gh 2 2 * wth - Gh 0 1 * Gh 1 2 * wth * xth +
        Gh 0 1 * Gh 2 2 * wth ^ 2 + Gh 0 2 * Gh 1 0 * xth + Gh 0 2 * Gh 1 1 * wth * xth -
        Gh 0 2 * Gh 2 0 * wth - Gh 0 2 * Gh 2 1 * wth ^ 2 - Gh 1 0 * Gh 2 2 -
        Gh 1 1 * Gh 2 2 * wth + Gh 1 2 * Gh 2 0 + Gh 1 2 * Gh 2 1 * wth := by
    have hs1 : s3 * (s3 * minor3 Gth 2 0) = s3 * (-(Gh 0 0 * Gh 1 2 * xth) + Gh 0 0 * Gh 2 2 * wth -
        Gh 0 1 * Gh 1 2 * wth * xth + Gh 0 1 * Gh 2 2 * wth ^ 2 + Gh 0 2 * Gh 1 0 * xth +
        Gh 0 2 * Gh 1 1 * wth * xth - Gh 0 2 * Gh 2 0 * wth - Gh 0 2 * Gh 2 1 * wth ^ 2 -
        Gh 1 0 * Gh 2 2 - Gh 1 1 * Gh 2 2 * wth + Gh 1 2 * Gh 2 0 + Gh 1 2 * Gh 2 1 * wth) := by
      have h01' := hstep_entry 0 1; have h02' := hstep_entry 0 2
      have h11' := hstep_entry 1 1; have h12' := hstep_entry 1 2
      simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h01' h02' h11' h12'
      rw [minor3_two_zero]
      calc _ = (s3 * Gth 0 1) * (s3 * Gth 1 2) - (s3 * Gth 0 2) * (s3 * Gth 1 1) := by ring
        _ = _ := by rw [h01', h12', h02', h11']; ring
    exact (mul_eq_mul_left_iff.mp hs1).resolve_right hs
  have hstep02 : s3 * Gth 0 2 =
      -Gh 0 0 * wth - Gh 0 1 * wth ^ 2 - Gh 0 2 * wth * xth +
        Gh 1 0 + Gh 1 1 * wth + Gh 1 2 * xth := by
    have h02' := hstep_entry 0 2
    simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h02'
    rw [h02']; ring
  refine ⟨?_, ?_⟩
  · calc r * s3 * t3 * Kw ^ 2 * minor3 Gth 2 0
        = r * t3 * Kw ^ 2 * (s3 * minor3 Gth 2 0) := by ring
      _ = _ := by
          rw [hstep20, g00, g01, g02, g10, g11, g12, g20, g21, g22, hwth, hxth]
          have hpoly := g0_gth_num_poly_id s3 r rho Δ u v fu fv gu gv z hr
            (by rw [← ht3]; exact ht) hKw
          dsimp only [Kw] at hpoly ⊢
          simpa only [hsig3, ht3, htau3, mul_zero, zero_mul, add_zero, sub_zero] using hpoly
  · have hv_diff : r * s3 * t3 * (vh - vt) =
        r * s3 * (tau3 * v - gv) - r * t3 * (sig3 * v - fv) := by
      dsimp only [fv, gv]; simp only [bsqFv_def, bsqGv_def]; ring
    calc r * s3 * t3 * Kw ^ 2 * Gth 0 2
        = r * t3 * Kw ^ 2 * (s3 * Gth 0 2) := by ring
      _ = _ := by
          rw [hstep02, g00, g01, g02, g10, g11, g12, hwth, hxth, hv_diff]
          have hpoly := g0_gth_den_poly_id s3 r rho Δ u v fu fv gu gv z hr
            (by rw [← ht3]; exact ht) hKw
          dsimp only [Kw] at hpoly ⊢
          simpa only [hsig3, ht3, htau3] using hpoly

private lemma g0_sideZT_shiftM_eq_stepZ (p q α β Δ u ut uh v vt vh z : K)
    (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0) (hr : bsqR p q ≠ 0)
    (hKw : (bsqGu (bsqTau3 q β) (bsqT3 p β) u uh - bsqFu (bsqSig3 q α) (bsqS3 p α) u ut) * z +
      bsqGv (bsqTau3 q β) (bsqT3 p β) v vh - bsqFv (bsqSig3 q α) (bsqS3 p α) v vt ≠ 0)
    (hdenH : let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh; let r := bsqR p q
      (-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ ≠ 0)
    (hdenZT_h : let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zh := bsqQ3SideZH p q β Δ u uh v vh z
      let fu' := bsqFu (bsqSig3 q α) (bsqS3 p α) uh uth
      let fv' := bsqFv (bsqSig3 q α) (bsqS3 p α) vh vth; let r := bsqR p q
      (-fu' ^ 2 - r * (uh * fu' + fv') - r ^ 2 * vh) * zh - fu' * fv' - r * uh * fv' -
        r ^ 2 * ((bsqTau3 q β / bsqT3 p β) * Δ) ≠ 0)
    (hdenStepZ : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) ≠ 0) :
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    bsqQ3SideZT p q α ((bsqTau3 q β / bsqT3 p β) * Δ) uh uth vh vth zh =
      bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
  intro uth vth zh
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut; let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh; let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
  let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
  let G₀ := g0Matrix Δ u v z
  let xt := fu / r - z; let wt := -fv / r - z * xt
  let xh := gu / r - z; let wh := -gv / r - z * xh
  let wth := (xh - xt) / (wh - wt); let xth := -rho / (wh - wt)
  let Gt := gaugeStep (bsqGaugeLaxMat 0 0 wt xt p α) (bsqGaugeLaxMat 0 0 wt xt q α) G₀
  let Gh := gaugeStep (bsqGaugeLaxMat 0 0 wh xh p β) (bsqGaugeLaxMat 0 0 wh xh q β) G₀
  let Gth := gaugeStep (bsqGaugeLaxMat wh 0 wth xth p α) (bsqGaugeLaxMat wh 0 wth xth q α) Gh
  have hGt_mul : Gt * bsqGaugeLaxMat 0 0 wt xt p α = bsqGaugeLaxMat 0 0 wt xt q α * G₀ :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs)
  have hGh_mul : Gh * bsqGaugeLaxMat 0 0 wh xh p β = bsqGaugeLaxMat 0 0 wh xh q β * G₀ :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht)
  have hGth_mul : Gth * bsqGaugeLaxMat wh 0 wth xth p α = bsqGaugeLaxMat wh 0 wth xth q α * Gh :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs)
  have hu_t : gaugeU Gt = ut := by
    have h := gaugeU_gaugeStep 0 0 wt xt p q α G₀ hs
    dsimp only at h
    have hrhs : r * (G₀ 0 1 * wt + G₀ 0 2 * xt - (G₀ 1 1 + G₀ 2 2)) = fu := by
      dsimp only [G₀, xt, r]; simp only [g0Matrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeU_g0Matrix] at h; rw [hrhs] at h
    have hdiff : s3 * (gaugeU Gt - ut) = 0 := by
      have hfu' : fu = bsqSig3 q α * u - s3 * ut := by dsimp only [fu, s3]; rw [bsqFu_def]
      rw [bsqFu_def, hfu'] at h; dsimp only [s3, Gt] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs)
  have hv_t : gaugeV Gt = vt := by
    have h := gaugeV_gaugeStep 0 0 wt xt p q α G₀ hs
    dsimp only at h
    have hrhs : r * (minor3 G₀ 1 0 * wt - minor3 G₀ 2 0 * xt - minor3 G₀ 0 0) = fv := by
      dsimp only [G₀, wt, xt, r]
      simp only [minor3_one_zero, minor3_two_zero, minor3_zero_zero, g0Matrix_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeV_g0Matrix] at h; rw [hrhs] at h
    have hdiff : s3 * (gaugeV Gt - vt) = 0 := by
      have hfv' : fv = bsqSig3 q α * v - s3 * vt := by dsimp only [fv, s3]; rw [bsqFv_def]
      rw [bsqFv_def, hfv'] at h; dsimp only [s3, Gt] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs)
  have hu_h : gaugeU Gh = uh := by
    have h := gaugeU_gaugeStep 0 0 wh xh p q β G₀ (by rwa [← bsqT3_eq_bsqS3])
    dsimp only at h
    have hrhs : r * (G₀ 0 1 * wh + G₀ 0 2 * xh - (G₀ 1 1 + G₀ 2 2)) = gu := by
      dsimp only [G₀, xh, r]; simp only [g0Matrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeU_g0Matrix] at h; rw [hrhs] at h
    have hdiff : t3 * (gaugeU Gh - uh) = 0 := by
      have hgu' : gu = bsqTau3 q β * u - t3 * uh := by dsimp only [gu, t3]; rw [bsqGu_def]
      rw [bsqFu_def, ← bsqT3_eq_bsqS3, ← bsqTau3_eq_bsqSig3, hgu'] at h
      dsimp only [t3, Gh] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ht)
  have hv_h : gaugeV Gh = vh := by
    have h := gaugeV_gaugeStep 0 0 wh xh p q β G₀ (by rwa [← bsqT3_eq_bsqS3])
    dsimp only at h
    have hrhs : r * (minor3 G₀ 1 0 * wh - minor3 G₀ 2 0 * xh - minor3 G₀ 0 0) = gv := by
      dsimp only [G₀, wh, xh, r]
      simp only [minor3_one_zero, minor3_two_zero, minor3_zero_zero, g0Matrix_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeV_g0Matrix] at h; rw [hrhs] at h
    have hdiff : t3 * (gaugeV Gh - vh) = 0 := by
      have hgv' : gv = bsqTau3 q β * v - t3 * vh := by dsimp only [gv, t3]; rw [bsqGv_def]
      rw [bsqFv_def, ← bsqT3_eq_bsqS3, ← bsqTau3_eq_bsqSig3, hgv'] at h
      dsimp only [t3, Gh] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ht)
  have hg02 : G₀ 0 2 ≠ 0 := by dsimp only [G₀]; rw [g0Matrix_02]; exact one_ne_zero
  have hzh : gaugeZ Gh = zh := by
    have h := gaugeZ_gaugeStep 0 0 wh xh p q β G₀ Gh (by rwa [← bsqT3_eq_bsqS3]) hg02 hGh_mul
      (by
        dsimp only [G₀]
        rw [gaugeU_g0Matrix, gaugeV_g0Matrix, gaugeZ_g0Matrix, g0Matrix_det, hu_h, hv_h]
        simpa only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
          bsqTau3_def] using hdenH)
    dsimp only [G₀] at h
    rw [gaugeU_g0Matrix, gaugeV_g0Matrix, gaugeZ_g0Matrix, g0Matrix_det, hu_h, hv_h] at h
    dsimp only [zh]
    simpa only [bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqQ3SideZT_def, bsqQ3SideZTVal_def,
      bsqSideZMap_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def] using h
  have huv_th : gaugeU Gth = uth ∧ gaugeV Gth = vth := by
    have h := gauge_eq_bsqQ3StepUV 0 0 wt xt wh xh 0 p q α β Δ G₀ Gt Gh Gth hs ht hg02
      (g0Matrix_det Δ u v z) hGt_mul hGh_mul
      (by
        dsimp only [G₀]
        rw [gaugeU_g0Matrix, gaugeV_g0Matrix, gaugeZ_g0Matrix, hu_t, hv_t, hu_h, hv_h]
        exact hKw)
      (fun _ ↦ by
        dsimp only
        rw [show (0 : K) * ((xh - xt) / (wh - wt)) - 0 + (β ^ 3 - α ^ 3) / (wh - wt) = xth by
          dsimp only [xth, rho]; rw [bsqRho_def]; ring]
        exact hGth_mul)
    dsimp only [G₀] at h
    rwa [gaugeU_g0Matrix, gaugeV_g0Matrix, gaugeZ_g0Matrix, hu_t, hv_t, hu_h, hv_h] at h
  have hgh02 : Gh 0 2 ≠ 0 := by
    obtain ⟨_, _, h02, _, _, _, _, _, _⟩ := g0_gh_entries p q β Δ u uh v vh z ht hr
    have h02' : Gh 0 2 = (Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
        gv * r * u + gv * r * z + r ^ 2 * v * z) / (r ^ 2 * t3) := h02
    rw [h02']
    have hnum : Δ * r ^ 2 + gu ^ 2 * z + gu * gv + gu * r * u * z +
        gv * r * u + gv * r * z + r ^ 2 * v * z =
        -((-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv -
          r * u * gv - r ^ 2 * Δ) := by ring
    rw [hnum]
    exact div_ne_zero (neg_ne_zero.mpr hdenH) (mul_ne_zero (pow_ne_zero 2 hr) ht)
  have hdetGh : Gh.det = (bsqTau3 q β / bsqT3 p β) * Δ := by
    dsimp only [Gh]
    rw [det_gaugeStep, g0Matrix_det, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]
  have hz_lhs : gaugeZ Gth =
      bsqQ3SideZT p q α ((bsqTau3 q β / bsqT3 p β) * Δ) uh uth vh vth zh := by
    have h := gaugeZ_gaugeStep wh 0 wth xth p q α Gh Gth hs hgh02 hGth_mul
      (by rw [hu_h, hv_h, hzh, hdetGh, huv_th.1, huv_th.2]; exact hdenZT_h)
    rwa [hu_h, hv_h, hzh, hdetGh, huv_th.1, huv_th.2] at h
  have hz_rhs : gaugeZ Gth = bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
    obtain ⟨hnum, hden⟩ := g0_gth_z_entries p q α β Δ u ut uh v vt vh z hs ht hr hKw
    let C := r * s3 * t3 * ((gu - fu) * z + gv - fv) ^ 2
    let N := (bsqTau3 q β * fv - bsqSig3 q α * gv) *
        (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
      (r * (bsqSig3 q α * gu - bsqTau3 q β * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ
    let D := s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
      r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
      r * s3 * t3 * (vh - vt) * (fv - gv)
    have hnum' : C * minor3 Gth 2 0 = -N := hnum
    have hden' : C * Gth 0 2 = -D := hden
    have hden_g02 : Gth 0 2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hden'; exact hdenStepZ (neg_eq_zero.mp hden'.symm)
    have hdenD : D ≠ 0 := hdenStepZ
    rw [gaugeZ_def, bsqQ3StepZ_def, bsqQ3StepZVal_def]
    change minor3 Gth 2 0 / Gth 0 2 = N / D
    rw [div_eq_div_iff hden_g02 hdenD]
    have hc : C ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) ht) (pow_ne_zero 2 hKw)
    apply (mul_eq_mul_left_iff.mp · |>.resolve_right hc)
    calc C * (minor3 Gth 2 0 * D) = (C * minor3 Gth 2 0) * D := by ring
      _ = (-N) * D := by rw [hnum']
      _ = N * (-D) := by ring
      _ = N * (C * Gth 0 2) := by rw [← hden']
      _ = C * (N * Gth 0 2) := by ring
  exact hz_lhs.symm.trans hz_rhs

private lemma ratLiftπ_ne_zero_imp_ratLiftι_ne_zero {n : ℕ} (vals : Fin n → K)
    {b : RatLoc vals} (hb : ratLiftπ vals b ≠ 0) : ratLiftι vals b ≠ 0 := fun h ↦
  hb (by have := ratLiftι_injective vals (h.trans (map_zero _).symm); rw [this, map_zero])

private lemma fracPoly12_nonzero_of_eval {P : RatPoly 12}
    (h : MvPolynomial.eval ![2, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] P ≠ 0) :
    algebraMap (RatPoly 12) (FracPoly 12) P ≠ 0 := fun h0 ↦
  h (by
    rw [IsFractionRing.injective (RatPoly 12) (FracPoly 12) (h0.trans (map_zero _).symm),
      map_zero])

/-- Internal consistency `(4.20)` (`\wt{z}` shifted along `m`): `shiftM zt = bsqQ3StepZ` over any
field `K`, including `r = 0` and finite characteristic, under natural denominator nonvanishing. -/
theorem bsqQ3SideZT_shiftM_eq_bsqQ3StepZ (p q α β Δ u ut uh v vt vh z : K)
    (hdenUV : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      bsqS3 p α * bsqT3 p β * ((gu - fu) * z + gv - fv) ≠ 0)
    (hdenH : let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh; let r := bsqR p q
      (-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ ≠ 0)
    (hdenZT_h : let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zh := bsqQ3SideZH p q β Δ u uh v vh z
      let fu' := bsqFu (bsqSig3 q α) (bsqS3 p α) uh uth
      let fv' := bsqFv (bsqSig3 q α) (bsqS3 p α) vh vth; let r := bsqR p q
      (-fu' ^ 2 - r * (uh * fu' + fv') - r ^ 2 * vh) * zh - fu' * fv' - r * uh * fv' -
        r ^ 2 * ((bsqTau3 q β / bsqT3 p β) * Δ) ≠ 0)
    (hdenStepZ : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) ≠ 0) :
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    bsqQ3SideZT p q α ((bsqTau3 q β / bsqT3 p β) * Δ) uh uth vh vth zh =
      bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
  intro uth vth zh
  let vals : Fin 12 → K := ![p, q, α, β, Δ, u, ut, uh, v, vt, vh, z]
  let mkL := fun i : Fin 12 ↦ algebraMap (RatPoly 12) (RatLoc vals) (MvPolynomial.X i)
  let pL := mkL 0; let qL := mkL 1; let αL := mkL 2; let βL := mkL 3; let ΔL := mkL 4
  let uL := mkL 5; let utL := mkL 6; let uhL := mkL 7
  let vL := mkL 8; let vtL := mkL 9; let vhL := mkL 10; let zL := mkL 11
  let s3L := bsqS3 pL αL; let sig3L := bsqSig3 qL αL
  let t3L := bsqT3 pL βL; let tau3L := bsqTau3 qL βL
  let rL := bsqR pL qL; let rhoL := bsqRho αL βL
  let fuL := bsqFu sig3L s3L uL utL; let fvL := bsqFv sig3L s3L vL vtL
  let guL := bsqGu tau3L t3L uL uhL; let gvL := bsqGv tau3L t3L vL vhL
  let denUVL := s3L * t3L * ((guL - fuL) * zL + gvL - fvL)
  let numUL := s3L * t3L * (utL * guL - uhL * fuL - rL * (vhL - vtL)) * zL +
    s3L * t3L * (utL * gvL - uhL * fvL) - rhoL * rL ^ 2 * ΔL
  let numVL := (s3L * t3L * (sig3L * vhL * (utL - uL) - tau3L * vtL * (uhL - uL)) -
      rhoL * rL ^ 2 * ΔL) * zL +
    s3L * t3L * (vtL * gvL - vhL * fvL) + rL * (tau3L * fuL - sig3L * guL) * ΔL
  let numZHL := (guL * gvL + rL * uL * gvL + rL ^ 2 * ΔL) * zL + gvL ^ 2 +
    rL * (vL * gvL - guL * ΔL)
  let denZHL := (-guL ^ 2 - rL * (uL * guL + gvL) - rL ^ 2 * vL) * zL -
    guL * gvL - rL * uL * gvL - rL ^ 2 * ΔL
  let uthL := ratDiv vals numUL denUVL; let vthL := ratDiv vals numVL denUVL
  let zhL := ratDiv vals numZHL denZHL; let ΔhL := ratDiv vals (tau3L * ΔL) t3L
  let fu'L := bsqFu sig3L s3L uhL uthL; let fv'L := bsqFv sig3L s3L vhL vthL
  let numZThL := (fu'L * fv'L + rL * uhL * fv'L + rL ^ 2 * ΔhL) * zhL + fv'L ^ 2 +
    rL * (vhL * fv'L - fu'L * ΔhL)
  let denZThL := (-fu'L ^ 2 - rL * (uhL * fu'L + fv'L) - rL ^ 2 * vhL) * zhL -
    fu'L * fv'L - rL * uhL * fv'L - rL ^ 2 * ΔhL
  let numStepZL := (tau3L * fvL - sig3L * gvL) *
      (fvL * guL - gvL * fuL + rL * ((fvL - gvL) * uL - (fuL - guL) * vL)) -
    (rL * (sig3L * guL - tau3L * fuL) * (fuL - guL) + rL ^ 2 * rhoL * (gvL - fvL)) * ΔL
  let denStepZL := s3L * guL * (fvL * guL - fuL * gvL) + t3L * fuL * (fuL * gvL - fvL * guL) -
    rL ^ 2 * rhoL * (guL - fuL) * ΔL + rL * rhoL * uL * (fuL * gvL - fvL * guL) -
    rL * s3L * t3L * (vhL - vtL) * (fvL - gvL)
  let lhsL := ratDiv vals numZThL denZThL; let rhsL := ratDiv vals numStepZL denStepZL
  have hπ_atom : ratLiftπ vals pL = p ∧ ratLiftπ vals qL = q ∧ ratLiftπ vals αL = α ∧
      ratLiftπ vals βL = β ∧ ratLiftπ vals ΔL = Δ ∧ ratLiftπ vals uL = u ∧
      ratLiftπ vals utL = ut ∧ ratLiftπ vals uhL = uh ∧ ratLiftπ vals vL = v ∧
      ratLiftπ vals vtL = vt ∧ ratLiftπ vals vhL = vh ∧ ratLiftπ vals zL = z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [pL, qL, αL, βL, ΔL, uL, utL, uhL, vL, vtL, vhL, zL, mkL, vals]
  rcases hπ_atom with ⟨hpπ, hqπ, hαπ, hβπ, hΔπ, huπ, hutπ, huhπ, hvπ, hvtπ, hvhπ, hzπ⟩
  have htK : bsqT3 p β ≠ 0 := fun h0 ↦ by
    apply hdenUV; rw [h0, mul_zero, zero_mul]
  have hπ_denUV : ratLiftπ vals denUVL ≠ 0 := by
    simpa only [denUVL, s3L, sig3L, t3L, tau3L, fuL, fvL, guL, gvL, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, map_mul, map_sub,
      map_add, map_pow, hpπ, hqπ, hαπ, hβπ, huπ, hutπ, huhπ, hvπ, hvtπ, hvhπ, hzπ] using hdenUV
  have hπ_t3 : ratLiftπ vals t3L ≠ 0 := by
    simpa only [t3L, bsqT3_def, map_sub, map_pow, hpπ, hβπ] using htK
  have hπ_denZH : ratLiftπ vals denZHL ≠ 0 := by
    simpa only [denZHL, guL, gvL, rL, t3L, tau3L, bsqGu_def, bsqGv_def, bsqR_def, bsqT3_def,
      bsqTau3_def, map_neg, map_mul, map_sub, map_add, map_pow, hpπ, hqπ, hβπ, hΔπ, huπ, huhπ,
      hvπ, hvhπ, hzπ] using hdenH
  have hπ_uth : ratLiftπ vals uthL = uth := by
    dsimp only [uthL]; rw [ratLiftπ_ratDiv vals numUL denUVL hπ_denUV]
    simp [uth, numUL, denUVL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL, bsqQ3StepU_def,
      bsqQ3StepUVal_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
      bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, hpπ, hqπ, hαπ, hβπ, hΔπ, huπ, hutπ, huhπ, hvπ,
      hvtπ, hvhπ, hzπ]
  have hπ_vth : ratLiftπ vals vthL = vth := by
    dsimp only [vthL]; rw [ratLiftπ_ratDiv vals numVL denUVL hπ_denUV]
    simp [vth, numVL, denUVL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL, bsqQ3StepV_def,
      bsqQ3StepVVal_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
      bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, hpπ, hqπ, hαπ, hβπ, hΔπ, huπ, hutπ, huhπ, hvπ,
      hvtπ, hvhπ, hzπ]
  have hπ_zh : ratLiftπ vals zhL = zh := by
    dsimp only [zhL]; rw [ratLiftπ_ratDiv vals numZHL denZHL hπ_denZH]
    simp [zh, numZHL, denZHL, guL, gvL, rL, t3L, tau3L, bsqQ3SideZH_def, bsqQ3SideZHVal_def,
      bsqSideZMap_def, bsqGu_def, bsqGv_def, bsqR_def, bsqT3_def, bsqTau3_def, hpπ, hqπ, hβπ,
      hΔπ, huπ, huhπ, hvπ, hvhπ, hzπ]
  have hπ_Δh : ratLiftπ vals ΔhL = (bsqTau3 q β / bsqT3 p β) * Δ := by
    dsimp only [ΔhL]; rw [ratLiftπ_ratDiv vals (tau3L * ΔL) t3L hπ_t3]
    simp [tau3L, t3L, bsqTau3_def, bsqT3_def, hpπ, hqπ, hβπ, hΔπ, div_mul_eq_mul_div]
  have hπ_denZTh : ratLiftπ vals denZThL ≠ 0 := by
    dsimp only [denZThL, fu'L, fv'L, rL, s3L, sig3L]
    simp only [bsqFu_def, bsqFv_def, bsqR_def, bsqS3_def, bsqSig3_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hpπ, hqπ, hαπ, huhπ, hvhπ, hπ_uth, hπ_vth, hπ_zh, hπ_Δh]
    simpa only [bsqFu_def, bsqFv_def, bsqR_def, bsqS3_def, bsqSig3_def] using hdenZT_h
  have hπ_denStepZ : ratLiftπ vals denStepZL ≠ 0 := by
    simpa only [denStepZL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL, bsqS3_def,
      bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def,
      bsqGu_def, bsqGv_def, map_sub, map_add, map_mul, map_pow, hpπ, hqπ, hαπ, hβπ, hΔπ, huπ,
      hutπ, huhπ, hvπ, hvtπ, hvhπ] using hdenStepZ
  have hπ_lhs : ratLiftπ vals lhsL =
      bsqQ3SideZT p q α ((bsqTau3 q β / bsqT3 p β) * Δ) uh uth vh vth zh := by
    dsimp only [lhsL]; rw [ratLiftπ_ratDiv vals numZThL denZThL hπ_denZTh]
    dsimp only [numZThL, denZThL, fu'L, fv'L, rL, s3L, sig3L]
    simp only [bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def,
      bsqR_def, bsqS3_def, bsqSig3_def, map_sub, map_add, map_mul, map_neg, map_pow,
      hpπ, hqπ, hαπ, huhπ, hvhπ, hπ_uth, hπ_vth, hπ_zh, hπ_Δh]
  have hπ_rhs : ratLiftπ vals rhsL = bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
    dsimp only [rhsL]; rw [ratLiftπ_ratDiv vals numStepZL denStepZL hπ_denStepZ]
    simp [numStepZL, denStepZL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL,
      bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def,
      bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, hpπ, hqπ, hαπ, hβπ,
      hΔπ, huπ, hutπ, huhπ, hvπ, hvtπ, hvhπ]
  rw [← hπ_lhs, ← hπ_rhs]
  apply ratLiftπ_eq_of_ratLiftι_eq
  let ι := ratLiftι vals
  let pF := ι pL; let qF := ι qL; let αF := ι αL; let βF := ι βL; let ΔF := ι ΔL
  let uF := ι uL; let utF := ι utL; let uhF := ι uhL
  let vF := ι vL; let vtF := ι vtL; let vhF := ι vhL; let zF := ι zL
  have hsF : bsqS3 pF αF ≠ 0 := by
    have h := fracPoly12_nonzero_of_eval (P := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2 ^ 3)
      (by simp)
    simpa [pF, αF, pL, αL, mkL, ι, bsqS3_def] using h
  have htF : bsqT3 pF βF ≠ 0 := by
    have h := fracPoly12_nonzero_of_eval (P := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 3 ^ 3)
      (by simp)
    simpa [pF, βF, pL, βL, mkL, ι, bsqT3_def] using h
  have hrF : bsqR pF qF ≠ 0 := by
    have h := fracPoly12_nonzero_of_eval (P := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 3)
      (by simp)
    simpa [pF, qF, pL, qL, mkL, ι, bsqR_def] using h
  have hι_denUV : ι denUVL ≠ 0 := ratLiftπ_ne_zero_imp_ratLiftι_ne_zero vals hπ_denUV
  have hKwF : (bsqGu (bsqTau3 qF βF) (bsqT3 pF βF) uF uhF -
        bsqFu (bsqSig3 qF αF) (bsqS3 pF αF) uF utF) * zF +
      bsqGv (bsqTau3 qF βF) (bsqT3 pF βF) vF vhF -
      bsqFv (bsqSig3 qF αF) (bsqS3 pF αF) vF vtF ≠ 0 := by
    intro h0; apply hι_denUV
    simpa only [ι, denUVL, s3L, sig3L, t3L, tau3L, fuL, fvL, guL, gvL, pF, qF, αF, βF,
      uF, utF, uhF, vF, vtF, vhF, zF, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def,
      bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, map_mul, map_sub, map_add, map_pow,
      mul_eq_zero] using Or.inr h0
  have hdenHF : let gu := bsqGu (bsqTau3 qF βF) (bsqT3 pF βF) uF uhF
      let gv := bsqGv (bsqTau3 qF βF) (bsqT3 pF βF) vF vhF; let r := bsqR pF qF
      (-gu ^ 2 - r * (uF * gu + gv) - r ^ 2 * vF) * zF - gu * gv - r * uF * gv -
        r ^ 2 * ΔF ≠ 0 := by
    simpa only [ι, denZHL, guL, gvL, rL, t3L, tau3L, bsqGu_def, bsqGv_def, bsqR_def, bsqT3_def,
      bsqTau3_def, map_neg, map_mul, map_sub, map_add, map_pow] using
      ratLiftπ_ne_zero_imp_ratLiftι_ne_zero vals hπ_denZH
  have hι_uth : ι uthL = bsqQ3StepU pF qF αF βF ΔF uF utF uhF vF vtF vhF zF := by
    dsimp only [uthL]; rw [ratLiftι_ratDiv vals numUL denUVL hπ_denUV]
    simp [ι, numUL, denUVL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL,
      pF, qF, αF, βF, ΔF, uF, utF, uhF, vF, vtF, vhF, zF, bsqQ3StepU_def, bsqQ3StepUVal_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def,
      bsqGu_def, bsqGv_def]
  have hι_vth : ι vthL = bsqQ3StepV pF qF αF βF ΔF uF utF uhF vF vtF vhF zF := by
    dsimp only [vthL]; rw [ratLiftι_ratDiv vals numVL denUVL hπ_denUV]
    simp [ι, numVL, denUVL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL,
      pF, qF, αF, βF, ΔF, uF, utF, uhF, vF, vtF, vhF, zF, bsqQ3StepV_def, bsqQ3StepVVal_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def,
      bsqGu_def, bsqGv_def]
  have hι_zh : ι zhL = bsqQ3SideZH pF qF βF ΔF uF uhF vF vhF zF := by
    dsimp only [zhL]; rw [ratLiftι_ratDiv vals numZHL denZHL hπ_denZH]
    simp [ι, numZHL, denZHL, guL, gvL, rL, t3L, tau3L, pF, qF, βF, ΔF, uF, uhF, vF, vhF, zF,
      bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqSideZMap_def, bsqGu_def, bsqGv_def, bsqR_def,
      bsqT3_def, bsqTau3_def]
  have hι_Δh : ι ΔhL = (bsqTau3 qF βF / bsqT3 pF βF) * ΔF := by
    dsimp only [ΔhL]; rw [ratLiftι_ratDiv vals (tau3L * ΔL) t3L hπ_t3]
    simp [ι, tau3L, t3L, pF, qF, βF, ΔF, bsqTau3_def, bsqT3_def, div_mul_eq_mul_div]
  have hdenZThF : let uth := bsqQ3StepU pF qF αF βF ΔF uF utF uhF vF vtF vhF zF
      let vth := bsqQ3StepV pF qF αF βF ΔF uF utF uhF vF vtF vhF zF
      let zh := bsqQ3SideZH pF qF βF ΔF uF uhF vF vhF zF
      let fu' := bsqFu (bsqSig3 qF αF) (bsqS3 pF αF) uhF uth
      let fv' := bsqFv (bsqSig3 qF αF) (bsqS3 pF αF) vhF vth; let r := bsqR pF qF
      (-fu' ^ 2 - r * (uhF * fu' + fv') - r ^ 2 * vhF) * zh - fu' * fv' - r * uhF * fv' -
        r ^ 2 * ((bsqTau3 qF βF / bsqT3 pF βF) * ΔF) ≠ 0 := by
    have h := ratLiftπ_ne_zero_imp_ratLiftι_ne_zero vals hπ_denZTh
    dsimp only [denZThL, fu'L, fv'L, rL, s3L, sig3L] at h
    simpa only [ι, bsqFu_def, bsqFv_def, bsqR_def, bsqS3_def, bsqSig3_def, map_sub, map_add,
      map_mul, map_neg, map_pow, hι_uth, hι_vth, hι_zh, hι_Δh] using h
  have hdenStepZF : let fu := bsqFu (bsqSig3 qF αF) (bsqS3 pF αF) uF utF
      let fv := bsqFv (bsqSig3 qF αF) (bsqS3 pF αF) vF vtF
      let gu := bsqGu (bsqTau3 qF βF) (bsqT3 pF βF) uF uhF
      let gv := bsqGv (bsqTau3 qF βF) (bsqT3 pF βF) vF vhF
      let s3 := bsqS3 pF αF; let t3 := bsqT3 pF βF; let r := bsqR pF qF; let rho := bsqRho αF βF
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * ΔF + r * rho * uF * (fu * gv - fv * gu) -
        r * s3 * t3 * (vhF - vtF) * (fv - gv) ≠ 0 := by
    simpa only [ι, denStepZL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL, bsqS3_def,
      bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def,
      bsqGu_def, bsqGv_def, map_sub, map_add, map_mul, map_pow] using
      ratLiftπ_ne_zero_imp_ratLiftι_ne_zero vals hπ_denStepZ
  have hι_lhs : ι lhsL = bsqQ3SideZT pF qF αF ((bsqTau3 qF βF / bsqT3 pF βF) * ΔF)
      uhF (bsqQ3StepU pF qF αF βF ΔF uF utF uhF vF vtF vhF zF)
      vhF (bsqQ3StepV pF qF αF βF ΔF uF utF uhF vF vtF vhF zF)
      (bsqQ3SideZH pF qF βF ΔF uF uhF vF vhF zF) := by
    dsimp only [lhsL]; rw [ratLiftι_ratDiv vals numZThL denZThL hπ_denZTh]
    dsimp only [numZThL, denZThL, fu'L, fv'L, rL, s3L, sig3L]
    simp only [ι, pF, qF, αF, uhF, vhF, bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def,
      bsqFu_def, bsqFv_def, bsqR_def, bsqS3_def, bsqSig3_def, map_sub, map_add, map_mul, map_neg,
      map_pow, hι_uth, hι_vth, hι_zh, hι_Δh]
  have hι_rhs : ι rhsL = bsqQ3StepZ pF qF αF βF ΔF uF utF uhF vF vtF vhF := by
    dsimp only [rhsL]; rw [ratLiftι_ratDiv vals numStepZL denStepZL hπ_denStepZ]
    simp [ι, numStepZL, denStepZL, s3L, sig3L, t3L, tau3L, rL, rhoL, fuL, fvL, guL, gvL,
      pF, qF, αF, βF, ΔF, uF, utF, uhF, vF, vtF, vhF, bsqQ3StepZ_def, bsqQ3StepZVal_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqFu_def, bsqFv_def,
      bsqGu_def, bsqGv_def]
  rw [hι_lhs, hι_rhs]
  exact g0_sideZT_shiftM_eq_stepZ pF qF αF βF ΔF uF utF uhF vF vtF vhF zF
    hsF htF hrF hKwF hdenHF hdenZThF hdenStepZF

private lemma bsqQ3StepUVal_swap (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) :
    bsqQ3StepUVal t3 tau3 s3 sig3 r (-rho) Δ u uh ut v vh vt z =
      bsqQ3StepUVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z := by
  simp only [bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def]
  rw [← neg_div_neg_eq]; congr 1 <;> ring

private lemma bsqQ3StepVVal_swap (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) :
    bsqQ3StepVVal t3 tau3 s3 sig3 r (-rho) Δ u uh ut v vh vt z =
      bsqQ3StepVVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z := by
  simp only [bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def]
  rw [← neg_div_neg_eq]; congr 1 <;> ring

private lemma bsqQ3StepZVal_swap (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh : K) :
    bsqQ3StepZVal t3 tau3 s3 sig3 r (-rho) Δ u uh ut v vh vt =
      bsqQ3StepZVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh := by
  simp only [bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def]
  congr 1 <;> ring

private lemma bsqQ3StepU_swap (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepU p q β α Δ u uh ut v vh vt z = bsqQ3StepU p q α β Δ u ut uh v vt vh z := by
  have hrho : bsqRho β α = -bsqRho α β := by simp only [bsqRho_def]; ring
  simp only [bsqQ3StepU_def, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3, hrho]
  exact bsqQ3StepUVal_swap (bsqS3 p α) (bsqSig3 q α) (bsqS3 p β) (bsqSig3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z

private lemma bsqQ3StepV_swap (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepV p q β α Δ u uh ut v vh vt z = bsqQ3StepV p q α β Δ u ut uh v vt vh z := by
  have hrho : bsqRho β α = -bsqRho α β := by simp only [bsqRho_def]; ring
  simp only [bsqQ3StepV_def, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3, hrho]
  exact bsqQ3StepVVal_swap (bsqS3 p α) (bsqSig3 q α) (bsqS3 p β) (bsqSig3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z

private lemma bsqQ3StepZ_swap (p q α β Δ u ut uh v vt vh : K) :
    bsqQ3StepZ p q β α Δ u uh ut v vh vt = bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
  have hrho : bsqRho β α = -bsqRho α β := by simp only [bsqRho_def]; ring
  simp only [bsqQ3StepZ_def, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3, hrho]
  exact bsqQ3StepZVal_swap (bsqS3 p α) (bsqSig3 q α) (bsqS3 p β) (bsqSig3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh

/-- Internal consistency `(4.20)` (`\wh{z}` shifted along `n`): `shiftN zh = bsqQ3StepZ` via
`(α, ut, vt) ↔ (β, uh, vh)` symmetry. -/
theorem bsqQ3SideZH_shiftN_eq_bsqQ3StepZ (p q α β Δ u ut uh v vt vh z : K)
    (hdenUV : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      bsqS3 p α * bsqT3 p β * ((gu - fu) * z + gv - fv) ≠ 0)
    (hdenT : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt; let r := bsqR p q
      (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ ≠ 0)
    (hdenZH_t : let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zt := bsqQ3SideZT p q α Δ u ut v vt z
      let gu' := bsqGu (bsqTau3 q β) (bsqT3 p β) ut uth
      let gv' := bsqGv (bsqTau3 q β) (bsqT3 p β) vt vth; let r := bsqR p q
      (-gu' ^ 2 - r * (ut * gu' + gv') - r ^ 2 * vt) * zt - gu' * gv' - r * ut * gv' -
        r ^ 2 * ((bsqSig3 q α / bsqS3 p α) * Δ) ≠ 0)
    (hdenStepZ : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) ≠ 0) :
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zt := bsqQ3SideZT p q α Δ u ut v vt z
    bsqQ3SideZH p q β ((bsqSig3 q α / bsqS3 p α) * Δ) ut uth vt vth zt =
      bsqQ3StepZ p q α β Δ u ut uh v vt vh := by
  have h := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q β α Δ u uh ut v vh vt z
    (by
      dsimp only; intro h0; apply hdenUV
      rw [← neg_zero, ← h0]
      simp only [bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqFu_def, bsqFv_def,
        bsqGu_def, bsqGv_def]; ring)
    (by
      simpa only [bsqGu_def, bsqGv_def, bsqFu_def, bsqFv_def, bsqT3_eq_bsqS3,
        bsqTau3_eq_bsqSig3] using hdenT)
    (by
      dsimp only
      rw [bsqQ3StepU_swap, bsqQ3StepV_swap]
      have hzt : bsqQ3SideZH p q α Δ u ut v vt z = bsqQ3SideZT p q α Δ u ut v vt z := by
        simp only [bsqQ3SideZT_def, bsqQ3SideZH_def, bsqQ3SideZTVal_def, bsqQ3SideZHVal_def,
          bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
          bsqTau3_def]
      rw [hzt]
      simpa only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
        bsqTau3_def] using hdenZH_t)
    (by
      dsimp only; intro h0; apply hdenStepZ
      rw [← h0]
      simp only [bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
        bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def]; ring)
  dsimp only at h ⊢
  rw [bsqQ3StepU_swap, bsqQ3StepV_swap, bsqQ3StepZ_swap] at h
  have hzt : bsqQ3SideZH p q α Δ u ut v vt z = bsqQ3SideZT p q α Δ u ut v vt z := by
    simp only [bsqQ3SideZT_def, bsqQ3SideZH_def, bsqQ3SideZTVal_def, bsqQ3SideZHVal_def,
      bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def]
  rw [hzt] at h
  simpa only [bsqQ3SideZT_def, bsqQ3SideZH_def, bsqQ3SideZTVal_def, bsqQ3SideZHVal_def,
    bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
    bsqTau3_def] using h

/-- Internal consistency `\wt{\wh{z}} = \wh{\wt{z}}` (`main.tex:1790`): both shifted side
equations agree with `bsqQ3StepZ`. -/
theorem bsqQ3_internal_consistency_z (p q α β Δ u ut uh v vt vh z : K)
    (hdenUV : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      bsqS3 p α * bsqT3 p β * ((gu - fu) * z + gv - fv) ≠ 0)
    (hdenT : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt; let r := bsqR p q
      (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ ≠ 0)
    (hdenH : let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh; let r := bsqR p q
      (-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ ≠ 0)
    (hdenZT_h : let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zh := bsqQ3SideZH p q β Δ u uh v vh z
      let fu' := bsqFu (bsqSig3 q α) (bsqS3 p α) uh uth
      let fv' := bsqFv (bsqSig3 q α) (bsqS3 p α) vh vth; let r := bsqR p q
      (-fu' ^ 2 - r * (uh * fu' + fv') - r ^ 2 * vh) * zh - fu' * fv' - r * uh * fv' -
        r ^ 2 * ((bsqTau3 q β / bsqT3 p β) * Δ) ≠ 0)
    (hdenZH_t : let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zt := bsqQ3SideZT p q α Δ u ut v vt z
      let gu' := bsqGu (bsqTau3 q β) (bsqT3 p β) ut uth
      let gv' := bsqGv (bsqTau3 q β) (bsqT3 p β) vt vth; let r := bsqR p q
      (-gu' ^ 2 - r * (ut * gu' + gv') - r ^ 2 * vt) * zt - gu' * gv' - r * ut * gv' -
        r ^ 2 * ((bsqSig3 q α / bsqS3 p α) * Δ) ≠ 0)
    (hdenStepZ : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) ≠ 0) :
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zt := bsqQ3SideZT p q α Δ u ut v vt z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    bsqQ3SideZT p q α ((bsqTau3 q β / bsqT3 p β) * Δ) uh uth vh vth zh =
      bsqQ3SideZH p q β ((bsqSig3 q α / bsqS3 p α) * Δ) ut uth vt vth zt :=
  (bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z
      hdenUV hdenH hdenZT_h hdenStepZ).trans
    (bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z
      hdenUV hdenT hdenZH_t hdenStepZ).symm

/-- Rational counterexample refuting literal `(1.7a,b)` (`main.tex:318–324`): both `bsqQ3StepULit`
and `bsqQ3StepVLit` differ from the repaired maps and violate the internal consistency relation
`\wh{\wt{z}}_lit = \wt{\wh{z}}_lit`. -/
theorem literal_1_7ab_inconsistent :
    let p : ℚ := 2; let q : ℚ := 1; let α : ℚ := 0; let β : ℚ := -1; let δ : ℚ := 1
    let Δ : ℚ := bsqDelta p q α β δ 0 0
    let u : ℚ := 1; let ut : ℚ := 2; let uh : ℚ := 0
    let v : ℚ := 1; let vt : ℚ := 0; let vh : ℚ := 3; let z : ℚ := 2
    let uth_lit := bsqQ3StepULit p q α β Δ u ut uh v vt vh z
    let vth_lit := bsqQ3StepVLit p q α β Δ u ut uh v vt vh z
    let zt := bsqQ3SideZT p q α Δ u ut v vt z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    uth_lit ≠ bsqQ3StepU p q α β Δ u ut uh v vt vh z ∧
    vth_lit ≠ bsqQ3StepV p q α β Δ u ut uh v vt vh z ∧
    bsqQ3SideZT p q α (bsqDelta p q α β δ 0 1) uh uth_lit vh vth_lit zh ≠
      bsqQ3SideZH p q β (bsqDelta p q α β δ 1 0) ut uth_lit vt vth_lit zt := by
  dsimp only
  simp only [bsqDelta_def, bsqQ3StepULit_def, bsqQ3StepVLit_def, bsqQ3StepU_def,
    bsqQ3StepUVal_def, bsqQ3StepV_def, bsqQ3StepVVal_def, bsqQ3SideZT_def, bsqQ3SideZTVal_def,
    bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def, bsqGu_def,
    bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]
  norm_num

/-- `ZMod 31` counterexample refuting literal `(4.20)–(4.21)` (`main.tex:1780–1789`): on genuine
cube roots `sig ^ 3 = bsqSig3 q α` and `tau ^ 3 = bsqTau3 q β` with `δ ≠ 0, 1`, `Δ ≠ 0`, and all
step/side denominators nonzero, `bsqQ3StepZLit` disagrees with both `bsqQ3StepZ` and `shiftM zt`. -/
theorem literal_4_20_4_21_counterexample :
    ∃ (K : Type) (_ : Field K) (p q α β sig tau δ Δ u ut uh v vt vh z : K),
      bsqS3 p α ≠ 0 ∧ bsqT3 p β ≠ 0 ∧ bsqR p q ≠ 0 ∧ bsqRho α β ≠ 0 ∧
      sig ^ 3 = bsqSig3 q α ∧ tau ^ 3 = bsqTau3 q β ∧ δ ≠ 0 ∧ δ ≠ 1 ∧ Δ ≠ 0 ∧
      let s3 := bsqS3 p α; let sig3 := bsqSig3 q α
      let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
      let r := bsqR p q; let rho := bsqRho α β
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
      let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
      let zh := bsqQ3SideZH p q β Δ u uh v vh z
      let fu' := bsqFu sig3 s3 uh uth; let fv' := bsqFv sig3 s3 vh vth
      let litZ := bsqQ3StepZLit s3 sig3 t3 tau3 sig tau r rho δ Δ u ut uh v vt vh
      let stepZ := bsqQ3StepZ p q α β Δ u ut uh v vt vh
      let sideZTh := bsqQ3SideZT p q α ((tau3 / t3) * Δ) uh uth vh vth zh
      s3 * t3 * ((gu - fu) * z + gv - fv) ≠ 0 ∧
      ((-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ) ≠ 0 ∧
      ((-fu' ^ 2 - r * (uh * fu' + fv') - r ^ 2 * vh) * zh -
        fu' * fv' - r * uh * fv' - r ^ 2 * ((tau3 / t3) * Δ)) ≠ 0 ∧
      (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv)) ≠ 0 ∧
      (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) +
        r ^ 2 * rho * (gu - fu) * δ * Δ + r * rho * u * (fu * gv - fv * gu) +
        r * s3 * t3 * (vh - vt) * (fv - gv)) ≠ 0 ∧
      stepZ = sideZTh ∧ litZ ≠ stepZ ∧ litZ ≠ sideZTh := by
  refine ⟨ZMod 31, @ZMod.instField 31 fact_prime_31,
    25, 27, 20, 30, 15, 30, 2, 2, 1, 2, 0, 1, 0, 3, 2, ?_⟩
  let _ : Field (ZMod 31) := @ZMod.instField 31 fact_prime_31
  have hv : bsqTau3 (27 : ZMod 31) 30 / bsqT3 25 30 = 15 ∧
      bsqQ3StepU (25 : ZMod 31) 27 20 30 2 1 2 0 1 0 3 2 = 9 ∧
      bsqQ3StepV (25 : ZMod 31) 27 20 30 2 1 2 0 1 0 3 2 = 14 ∧
      bsqQ3SideZH (25 : ZMod 31) 27 30 2 1 0 1 3 2 = 25 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqQ3StepV_def, bsqQ3StepVVal_def,
      bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def, bsqGu_def,
      bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]
    exact ⟨(div_eq_iff (by decide)).mpr (by decide), (div_eq_iff (by decide)).mpr (by decide),
      (div_eq_iff (by decide)).mpr (by decide), (div_eq_iff (by decide)).mpr (by decide)⟩
  dsimp only; rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  simp only [bsqQ3StepZLit_def, bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqQ3SideZT_def,
    bsqQ3SideZTVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    (div_eq_div_iff (by decide) (by decide)).mpr (by decide),
    fun h ↦ absurd ((div_eq_div_iff (by decide) (by decide)).mp h) (by decide),
    fun h ↦ absurd ((div_eq_div_iff (by decide) (by decide)).mp h) (by decide)⟩

end InternalConsistency

end Papers.arxiv_2601_05565
