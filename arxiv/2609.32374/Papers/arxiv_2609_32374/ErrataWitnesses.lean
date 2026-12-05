module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadhin Moharana, Pabitra Kumar Jena,
   "Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$", arXiv:2609.32374,
   https://arxiv.org/abs/2609.32374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2609_32374.OrderFour
public import Papers.arxiv_2609_32374.OrderThree
public import Papers.arxiv_2609_32374.OrderTwo
public import Papers.arxiv_2609_32374.RadicalExtensions
public import Papers.arxiv_2609_32374.Reduction

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples on Canonical Carriers for `arXiv:2609.32374v1`

This module provides compiling, machine-checked counterexamples on canonical carriers
(`Matrix (Fin n) (Fin n) ℤ`, `IntermediateField ℚ ℂ`, `IntermediateField ℚ ℝ`) for each
mathematical discrepancy identified in `README.md#formalization-notes`. Every witness
satisfies all standing and local hypotheses of the corresponding compiled statement in
`arXiv:2609.32374v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2609_32374.erratum_thm2_1_counterexample`
- `Papers.arxiv_2609_32374.erratum_example2_2_printed_sign_typo`
- `Papers.arxiv_2609_32374.erratum_cor2_3_counterexample`
- `Papers.arxiv_2609_32374.erratum_cor2_4_counterexample`
- `Papers.arxiv_2609_32374.erratum_rem2_5_zero_k_counterexample`
- `Papers.arxiv_2609_32374.erratum_rem2_6_counterexample`
- `Papers.arxiv_2609_32374.erratum_thm3_1_cor3_2_counterexample`
- `Papers.arxiv_2609_32374.erratum_thm4_2_and_ex4_3_counterexample`
- `Papers.arxiv_2609_32374.erratum_thm4_6_sophie_germain_counterexample`
- `Papers.arxiv_2609_32374.erratum_thm4_7_biquadratic_collapse_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2609.32374v1`):
  - Theorem 2.1 (`\label{thm1}`, lines 120--126): `erratum_thm2_1_counterexample`.
  - Example 2.2 (lines 161--173): `erratum_example2_2_printed_sign_typo`.
  - Corollary 2.3 (lines 175--186): `erratum_cor2_3_counterexample`.
  - Corollary 2.4 (lines 188--199): `erratum_cor2_4_counterexample`.
  - Remark 2.5 (lines 201--207): `erratum_rem2_5_zero_k_counterexample`.
  - Remark 2.6 (lines 209--215): `erratum_rem2_6_counterexample`.
  - Theorem 3.1 & Corollary 3.2 (lines 244--283): `erratum_thm3_1_cor3_2_counterexample`.
  - Theorem 4.2 & Example 4.3 (lines 335--351): `erratum_thm4_2_and_ex4_3_counterexample`.
  - Theorem 4.6 (lines 400--402): `erratum_thm4_6_sophie_germain_counterexample`.
  - Theorem 4.7 (lines 416--419): `erratum_thm4_7_biquadratic_collapse_counterexample`.
-/

public section

namespace Papers.arxiv_2609_32374

open Polynomial IntermediateField

/-! ### Section 2 counterexamples in $M_2(\mathbb{Z})$ -/

/-- With $u = 4, v = -2, t = 8$, the matrix $V = \begin{pmatrix} 4 & -2 \\ 8 & -4 \end{pmatrix}
\in M_2(\mathbb{Z})$ satisfies $u \ne 0$, $u \ne \pm t$, and $\det V = 0$, and
$U = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix}$ satisfies `IsReducedUVEq U V`, yet
$U_{0,1} = 1$ is odd and cannot be written as $-nv = 2n$ for any $n \in \mathbb{Z}$. -/
theorem erratum_thm2_1_counterexample :
    ∃ (u v t : ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      let V := mat2 u v t (-u)
      u ≠ 0 ∧ u ≠ t ∧ u ≠ -t ∧ Matrix.det V = 0 ∧
      IsReducedUVEq U V ∧
      ¬ ∃ k n : ℤ, U = mat2 k (-n * v) (n * t) k := by
  refine ⟨4, -2, 8, mat2 0 1 4 0, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    decide
  · rw [thm2_1_repaired_iff]
    · decide
    · rw [Matrix.det_fin_two]
      decide
  · rintro ⟨k, n, hU⟩
    have h01 : (mat2 (0 : ℤ) 1 4 0) 0 1 = (mat2 k (-n * -2) (n * 8) k) 0 1 :=
      congr_fun (congr_fun hU 0) 1
    simp only [mat2_01] at h01
    omega

/-- With $V_{\mathrm{printed}} = \begin{pmatrix} 2 & -1 \\ -4 & -2 \end{pmatrix}$ and
$U = \begin{pmatrix} 3 & -2 \\ -8 & 3 \end{pmatrix}$, one has
$\det V_{\mathrm{printed}} = -8 \ne 0$, $U$ does not satisfy `IsReducedUVEq U V_printed`, and
$U + V_{\mathrm{printed}}$ disagrees with $X = \begin{pmatrix} 5 & -1 \\ -12 & 1 \end{pmatrix}$
(whereas $V_{0,1} = +1$ gives $\det V = 0$ and matches $X, Y, Z$; see `example2_2_fermat`). -/
theorem erratum_example2_2_printed_sign_typo :
    let V_printed : Matrix (Fin 2) (Fin 2) ℤ := mat2 2 (-1) (-4) (-2)
    let U : Matrix (Fin 2) (Fin 2) ℤ := mat2 3 (-2) (-8) 3
    Matrix.det V_printed = -8 ∧
    ¬ IsReducedUVEq U V_printed ∧
    U + V_printed ≠ mat2 5 (-1) (-12) 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    decide
  · rw [isReducedUVEq_iff]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    revert h00
    decide
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    revert h01
    decide

/-- For $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix} \in M_2(\mathbb{Z})$, the
off-diagonal matrix $U = \begin{pmatrix} 0 & -1 \\ -4 & 0 \end{pmatrix}$ satisfies
`IsReducedUVEq U V` without being a scalar matrix $k I_2$. -/
theorem erratum_cor2_3_counterexample :
    ∃ (u v t : ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      let V := mat2 u v t (-u)
      u ≠ 0 ∧ u ≠ t ∧ u ≠ -t ∧ Matrix.det V = 0 ∧
      IsReducedUVEq U V ∧
      ¬ ∃ k : ℤ, U = mat2 k 0 0 k := by
  refine ⟨2, 1, -4, mat2 0 (-1) (-4) 0, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    decide
  · rw [thm2_1_repaired_iff]
    · decide
    · rw [Matrix.det_fin_two]
      decide
  · rintro ⟨k, hU⟩
    have h01 := congr_fun (congr_fun hU 0) 1
    simp only [mat2_01] at h01
    omega

/-- For $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix} \in M_2(\mathbb{Z})$, the
upper-triangular identity matrix $U = I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$
satisfies `IsReducedUVEq U V` without having the form
$\begin{pmatrix} kt & -2ku \\ 0 & -kt \end{pmatrix}$. -/
theorem erratum_cor2_4_counterexample :
    ∃ (u v t : ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      let V := mat2 u v t (-u)
      u ≠ 0 ∧ u ≠ t ∧ u ≠ -t ∧ Matrix.det V = 0 ∧
      U 1 0 = 0 ∧
      IsReducedUVEq U V ∧
      U ≠ mat2 t (-2 * u) 0 (-t) ∧
      ¬ ∃ k : ℤ, U = mat2 (k * t) (-2 * k * u) 0 (-k * t) := by
  refine ⟨2, 1, -4, mat2 1 0 0 1, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    decide
  · rw [thm2_1_repaired_iff]
    · decide
    · rw [Matrix.det_fin_two]
      decide
  · intro hU
    have h00 := congr_fun (congr_fun hU 0) 0
    revert h00
    decide
  · rintro ⟨k, hU⟩
    have h00 := congr_fun (congr_fun hU 0) 0
    have h11 := congr_fun (congr_fun hU 1) 1
    simp only [mat2_00, mat2_11] at h00 h11
    omega

/-- When $k = 0$, $V = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} = 0$, so
$U = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ satisfies `IsReducedUVEq U V` despite not being
upper triangular. -/
theorem erratum_rem2_5_zero_k_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℤ := mat2 0 0 0 0
    let U : Matrix (Fin 2) (Fin 2) ℤ := mat2 0 0 1 0
    IsReducedUVEq U V ∧
    ¬ ∃ u v r : ℤ, U = mat2 u v 0 r := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isReducedUVEq_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨u, v, r, hU⟩
    have h10 := congr_fun (congr_fun hU 1) 0
    simp only [mat2_10] at h10
    omega

/-- When $k = 1$, $V = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, and $u = 1$,
$U = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ satisfies $UV = VU = 0$, so the reduced
quartic sum evaluates to $V^4 = \begin{pmatrix} 8 & 8 \\ 8 & 8 \end{pmatrix} \ne 0$. Thus $U$ fails
both `IsReducedUVEq U V` and $(U + V)^4 + (U - V)^4 = 2U^4$. -/
theorem erratum_rem2_6_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℤ := mat2 1 1 1 1
    let U : Matrix (Fin 2) (Fin 2) ℤ := mat2 1 (-1) (-1) 1
    ¬ IsReducedUVEq U V ∧
    ¬ IsFermatFourTwoEq (U + V) (U - V) U := by
  dsimp only
  have hnot : ¬ IsReducedUVEq (mat2 (1 : ℤ) (-1) (-1) 1) (mat2 1 1 1 1) := by
    rw [rem2_6_iff_eq_zero]
    decide
  refine ⟨hnot, ?_⟩
  rw [isFermatFourTwoEq_add_sub_iff_isReducedUVEq]
  exact hnot

/-! ### Section 3 counterexample in $M_3(\mathbb{Z})$ -/

/-- For $V = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} \in
M_3(\mathbb{Z})$, the matrix
$U = \begin{pmatrix} 1 & 0 & 0 \\ 2 & -1 & 1 \\ 0 & -2 & 1 \end{pmatrix} \in M_3(\mathbb{Z})$
satisfies $2a^2 + (e + a)^2 = 2(1)^2 + 0^2 = 2 = 2(1 - 0) = d(f - b)$ and hence solves both
`IsReducedUVEq U V` and $X^4 + Y^4 = 2Z^4$, yet $U_{0,0} = 1 \ne 0$ so $U$ belongs to neither of the
two zero-diagonal parameter families. -/
theorem erratum_thm3_1_cor3_2_counterexample :
    let V : Matrix (Fin 3) (Fin 3) ℤ := mat3 0 1 0 0 0 1 0 0 0
    let U : Matrix (Fin 3) (Fin 3) ℤ := mat3 1 0 0 2 (-1) 1 0 (-2) 1
    IsReducedUVEq U V ∧
    IsFermatFourTwoEq (U + V) (U - V) U ∧
    (¬ ∃ b c f : ℤ, U = mat3 0 b c 0 0 f 0 0 0) ∧
    (¬ ∃ k s t : ℤ, U = mat3 0 k s t 0 k 0 (-t) 0) := by
  dsimp only
  have hred : IsReducedUVEq (mat3 1 0 0 2 (-1) 1 0 (-2) 1) (mat3 0 1 0 0 0 1 0 0 0) := by
    rw [thm3_1_repaired_iff]
    decide
  refine ⟨hred, ?_, ?_, ?_⟩
  · exact (isFermatFourTwoEq_add_sub_iff_isReducedUVEq _ _).mpr hred
  · rintro ⟨b, c, f, hU⟩
    have h00 := congr_fun (congr_fun hU 0) 0
    simp only [mat3_00] at h00
    omega
  · rintro ⟨k, s, t, hU⟩
    have h00 := congr_fun (congr_fun hU 0) 0
    simp only [mat3_00] at h00
    omega

/-! ### Section 4 counterexamples in $M_4(\mathbb{Z})$, $\mathbb{Q}(\sqrt[4]{l})$, and
$\mathbb{Q}(\sqrt[4]{l_1}, \sqrt[4]{l_2})$ -/

/-- For the all-ones matrix $J_4 \in M_4(\mathbb{Z})$, $J_4^4 = 64 J_4 \ne 0$. Consequently, both
$U = 0$ and the explicit circulant matrix $U_{\mathrm{ex}}$ have zero row and column sums
(`HasZeroRowColSum`), yet **neither** satisfies `IsReducedUVEq U allOnesMat4` or
$(U + J_4)^4 + (U - J_4)^4 = 2U^4$. -/
theorem erratum_thm4_2_and_ex4_3_counterexample :
    let U_ex : Matrix (Fin 4) (Fin 4) ℤ :=
      mat4 1 2 (-1) (-2)
           (-2) 1 2 (-1)
           (-1) (-2) 1 2
           2 (-1) (-2) 1
    HasZeroRowColSum (0 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    ¬ IsReducedUVEq (0 : Matrix (Fin 4) (Fin 4) ℤ) (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    HasZeroRowColSum U_ex ∧
    ¬ IsReducedUVEq U_ex (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    ¬ IsFermatFourTwoEq (U_ex + allOnesMat4) (U_ex - allOnesMat4) U_ex := by
  dsimp only
  have hzero0 : HasZeroRowColSum (0 : Matrix (Fin 4) (Fin 4) ℤ) := by
    rw [hasZeroRowColSum_iff]
    decide
  have hzero_ex : HasZeroRowColSum (mat4 (1 : ℤ) 2 (-1) (-2) (-2) 1 2 (-1)
      (-1) (-2) 1 2 2 (-1) (-2) 1) := by
    rw [hasZeroRowColSum_iff]
    decide
  rcases thm4_2_allOnes_zeroRowColSum_eval hzero0 with ⟨_, _, _, _, hnot0, _⟩
  rcases thm4_2_allOnes_zeroRowColSum_eval hzero_ex with ⟨_, _, _, _, hnot_ex, hnot_ex_fermat⟩
  exact ⟨hzero0, hnot0, hzero_ex, hnot_ex, hnot_ex_fermat⟩

/-- For $l = -4 \in \mathbb{Q} \setminus \{0\}$, $l \ne 2$, $l$ is not a square in $\mathbb{Q}$
(since $-4 < 0$), and $l$ is 4th-power-free, yet by the Sophie Germain factorization
$X^4 + 4 = (X^2 - 2X + 2)(X^2 + 2X + 2)$, the fourth root $\alpha = 1 + i \in \mathbb{C}$
satisfies $\alpha^4 = -4$ and generates a quadratic extension
$[\mathbb{Q}(\alpha) : \mathbb{Q}] = 2 \ne 4$. -/
theorem erratum_thm4_6_sophie_germain_counterexample :
    let l : ℚ := -4
    let α : ℂ := 1 + Complex.I
    l ≠ 0 ∧ l ≠ 2 ∧ IsFourthPowerFreeRat l ∧ ¬ IsSquare l ∧
    α ^ 4 = algebraMap ℚ ℂ l ∧
    Module.finrank ℚ ℚ⟮α⟯ = 2 := by
  dsimp only
  have h4f : IsFourthPowerFreeRat (-4 : ℚ) :=
    isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen (by norm_num) (by decide)
  refine ⟨by norm_num, by norm_num, h4f, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hnn : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    linarith
  · calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by
        have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
          calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
            _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_sq]
            _ = 2 * Complex.I := by ring
        rw [h1]
      _ = 4 * Complex.I ^ 2 := by ring
      _ = 4 * (-1) := by rw [Complex.I_sq]
      _ = algebraMap ℚ ℂ (-4 : ℚ) := by norm_num
  · let p : ℚ[X] := X ^ 2 - C 2 * X + C 2
    have hp_deg : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg]
      dsimp only [p]
      simp only [coeff_add, coeff_sub, coeff_X_pow, reduceIte, coeff_C_mul, coeff_X,
        Nat.reduceEqDiff, mul_zero, sub_zero, coeff_C, add_zero]
    have hp_aeval : aeval (1 + Complex.I) p = 0 := by
      dsimp only [p]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
      calc (1 + Complex.I) ^ 2 - 2 * (1 + Complex.I) + 2
          = 1 + Complex.I ^ 2 + 2 * Complex.I - 2 * (1 + Complex.I) + 2 := by ring
        _ = 1 + (-1) + 2 * Complex.I - 2 * (1 + Complex.I) + 2 := by rw [Complex.I_sq]
        _ = 0 := by ring
    have hp_irr : Irreducible p := by
      refine ⟨Polynomial.not_isUnit_of_natDegree_pos p (by omega), fun a b hab ↦ ?_⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hab
        exact hp_monic.ne_zero hab
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        exact hp_monic.ne_zero hab
      have hdeg_sum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
      by_cases hda : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hda, Polynomial.isUnit_C]
        have hlc : a.coeff 0 ≠ 0 := by
          rw [← hda]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        exact isUnit_iff_ne_zero.mpr hlc
      · by_cases hdb : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdb, Polynomial.isUnit_C]
          have hlc : b.coeff 0 ≠ 0 := by
            rw [← hdb]
            exact Polynomial.leadingCoeff_ne_zero.mpr hb0
          exact isUnit_iff_ne_zero.mpr hlc
        · exfalso
          have hda1 : a.natDegree = 1 := by omega
          have ha1_ne : a.coeff 1 ≠ 0 := by
            rw [← hda1]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          let r : ℚ := -a.coeff 0 / a.coeff 1
          have har : a.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1)]
            simp only [eval_add, eval_mul, eval_C, eval_X, r]
            field_simp
            ring
          have hpr : p.eval r = 0 := by
            rw [hab, eval_mul, har, zero_mul]
          have hpr_eval : r ^ 2 - 2 * r + 2 = 0 := by
            dsimp only [p] at hpr
            simpa only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] using hpr
          have hsq : (r - 1) ^ 2 + 1 = 0 := by linarith
          have hnn : 0 ≤ (r - 1) ^ 2 := sq_nonneg (r - 1)
          linarith
    have hmin : minpoly ℚ (1 + Complex.I) = p :=
      (minpoly.eq_of_irreducible_of_monic hp_irr hp_aeval hp_monic).symm
    have hint : IsIntegral ℚ (1 + Complex.I) := ⟨p, hp_monic, hp_aeval⟩
    rw [IntermediateField.adjoin.finrank hint, hmin, hp_deg]

/-- For $l_1 = 2$ and $l_2 = 18$ in $\mathbb{Q} \setminus \{0\}$, both $l_1$ and $l_2$ are
positive non-square 4th-power-free rationals with $l_1 \ne 2 l_2$, and in $\mathbb{R}$ the positive
fourth roots $\alpha_1 = 2^{1/4}$ and $\alpha_2 = 18^{1/4}$ satisfy
$\alpha_2 \notin \mathbb{Q}(\alpha_1)$ yet $\alpha_2^2 = 3\alpha_1^2 \in \mathbb{Q}(\alpha_1)$,
so $[\mathbb{Q}(\alpha_1, \alpha_2) : \mathbb{Q}] = 8 \ne 16$. -/
theorem erratum_thm4_7_biquadratic_collapse_counterexample :
    let l₁ : ℚ := 2
    let l₂ : ℚ := 18
    let α₁ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
    let α₂ : ℝ := (18 : ℝ) ^ ((1 : ℝ) / 4)
    l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₁ ≠ 2 * l₂ ∧
    IsFourthPowerFreeRat l₁ ∧ IsFourthPowerFreeRat l₂ ∧
    ¬ IsSquare l₁ ∧ ¬ IsSquare l₂ ∧
    α₁ ^ 4 = algebraMap ℚ ℝ l₁ ∧
    α₂ ^ 4 = algebraMap ℚ ℝ l₂ ∧
    α₂ ∉ ℚ⟮α₁⟯ ∧
    Module.finrank ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) = 8 := by
  dsimp only
  have h4f1 : IsFourthPowerFreeRat (2 : ℚ) :=
    isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen (by norm_num) (by decide)
  have h4f2 : IsFourthPowerFreeRat (18 : ℚ) := by
    refine isFourthPowerFreeRat_intCast (by norm_num) fun m hm hdvd ↦ ?_
    by_cases hm2 : m = 2
    · subst hm2
      exact absurd hdvd (by decide)
    · have hm3 : 3 ≤ m := by omega
      have h81 : (81 : ℤ) ≤ (m : ℤ) ^ 4 := by
        have hnat : 3 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm3 4
        have : (81 : ℤ) ≤ ((m ^ 4 : ℕ) : ℤ) := by exact_mod_cast hnat
        simpa using this
      have hle : (m : ℤ) ^ 4 ≤ 18 := Int.le_of_dvd (by decide) hdvd
      omega
  have hsq1 : ¬ IsSquare (2 : ℚ) := by norm_num
  have hsq2 : ¬ IsSquare (18 : ℚ) := by norm_num
  have hα₁ : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = algebraMap ℚ ℝ (2 : ℚ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα₂ : ((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = algebraMap ℚ ℝ (18 : ℚ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα₁_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁_four : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
    rw [hα₁]
    norm_num
  have hα₂_four : ((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 18 := by
    rw [hα₂]
    norm_num
  have hα₂_sq : ((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 3 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    have hsq_eq : (((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 =
        (3 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by
      calc (((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2
          = ((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
        _ = 18 := hα₂_four
        _ = 9 * 2 := by norm_num
        _ = 9 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by rw [hα₁_four]
        _ = (3 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by ring
    exact (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp hsq_eq
  have hnot_mem : (18 : ℝ) ^ ((1 : ℝ) / 4) ∉ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ := by
    intro hmem
    have hα₁_mem : (2 : ℝ) ^ ((1 : ℝ) / 4) ∈ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ :=
      IntermediateField.mem_adjoin_simple_self ℚ _
    let s : ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ :=
      ⟨(18 : ℝ) ^ ((1 : ℝ) / 4), hmem⟩ / ⟨(2 : ℝ) ^ ((1 : ℝ) / 4), hα₁_mem⟩
    have hs_sq : s ^ 2 = algebraMap ℚ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ 3 := by
      ext
      change ((18 : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 3
      rw [div_pow, hα₂_sq, mul_div_cancel_right₀ _ (sq_pos_of_pos hα₁_pos).ne']
    exact not_isSquare_three_adjoin_fourthRoot_two hα₁ ⟨s, by rw [sq] at hs_sq; exact hs_sq.symm⟩
  refine ⟨by norm_num, by norm_num, by norm_num, h4f1, h4f2, hsq1, hsq2, hα₁, hα₂, hnot_mem, ?_⟩
  let E_mid : IntermediateField ℚ ℝ := ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯
  let E_top : IntermediateField ℚ ℝ :=
    ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ ⊔ ℚ⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯
  let : Algebra E_mid E_top :=
    (IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top)).algebra
  have : IsScalarTower ℚ E_mid E_top :=
    ⟨fun x y z ↦ by
      simp only [Algebra.smul_def, map_mul, mul_assoc]
      rfl⟩
  have hext_eq : IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top) =
      E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.extendScalars_restrictScalars,
      IntermediateField.restrictScalars_adjoin_eq_sup]
  let α₁_mid : E_mid :=
    ⟨(2 : ℝ) ^ ((1 : ℝ) / 4), IntermediateField.mem_adjoin_simple_self ℚ _⟩
  let q : E_mid[X] := X ^ 2 - C (3 * α₁_mid ^ 2)
  have hq_monic : q.Monic := monic_X_pow_sub_C (3 * α₁_mid ^ 2) (by decide)
  have hq_deg : q.natDegree = 2 := by
    dsimp only [q]
    compute_degree!
  have hq_aeval : aeval ((18 : ℝ) ^ ((1 : ℝ) / 4)) q = 0 := by
    dsimp only [q]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    have hcoe : (algebraMap E_mid ℝ) (3 * α₁_mid ^ 2) =
        3 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := rfl
    rw [hcoe, hα₂_sq, sub_self]
  have hint₂ : IsIntegral E_mid ((18 : ℝ) ^ ((1 : ℝ) / 4)) := ⟨q, hq_monic, hq_aeval⟩
  have : FiniteDimensional E_mid E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ :=
    IntermediateField.adjoin.finiteDimensional hint₂
  have hle2 : Module.finrank E_mid E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ ≤ 2 := by
    calc Module.finrank E_mid E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯
        = (minpoly E_mid ((18 : ℝ) ^ ((1 : ℝ) / 4))).natDegree :=
          IntermediateField.adjoin.finrank hint₂
      _ ≤ q.natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E_mid _ hq_aeval) hq_monic.ne_zero
      _ = 2 := hq_deg
  have hne1 : Module.finrank E_mid E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ ≠ 1 := by
    intro h1
    rw [IntermediateField.finrank_eq_one_iff] at h1
    have hmem : (18 : ℝ) ^ ((1 : ℝ) / 4) ∈ E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ :=
      IntermediateField.mem_adjoin_simple_self E_mid _
    rw [h1, IntermediateField.mem_bot] at hmem
    rcases hmem with ⟨y, hy⟩
    exact hnot_mem (hy ▸ y.2)
  have hpos2 : 0 < Module.finrank E_mid E_mid⟮(18 : ℝ) ^ ((1 : ℝ) / 4)⟯ :=
    Module.finrank_pos
  have hfin₂ : Module.finrank E_mid E_top = 2 := by
    change Module.finrank E_mid
      ↥(IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top)) = 2
    rw [hext_eq]
    omega
  have hfin₁ : Module.finrank ℚ E_mid = 4 :=
    thm4_6_finrank_eq_four_of_pos (by norm_num : (0 : ℚ) < 2) hsq1 hα₁
  have : FiniteDimensional ℚ E_mid :=
    FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional E_mid E_top :=
    FiniteDimensional.of_finrank_pos (by omega)
  rw [← Module.finrank_mul_finrank ℚ E_mid E_top, hfin₁, hfin₂]

end Papers.arxiv_2609_32374
