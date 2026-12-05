module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2608_28274.Defs

import Mathlib.Tactic
import Papers.arxiv_2608_28274.Apolarity
import Papers.arxiv_2608_28274.ColomboThreshold
import Papers.arxiv_2608_28274.EvenBranch
import Papers.arxiv_2608_28274.EvenSign
import Papers.arxiv_2608_28274.OddBranch
import Papers.arxiv_2608_28274.SylvesterReznick

/-!
# Colombo's Difference-Power Determinant Conjecture: Main Theorems

Top-level formalization of Section 1 and Section 4 of `arXiv:2608.28274v1`, combining Colombo's
threshold and subcritical theory (`ColomboThreshold.lean`), the supercritical odd-exponent branch
(`OddBranch.lean`), the even-exponent nonsingularity proof (`EvenBranch.lean`), and the
asymptotic/Pfaffian determinant sign proofs (`ColomboThreshold.lean`, `EvenSign.lean`) under
standard Lean axioms:

- `Papers.«arxiv-2608.28274».diffPowerMatrix_zero`: convention `\mathbf{A}_0 = \mathbf{1}`.
- `Papers.«arxiv-2608.28274».colombo_system_iff`: linear system `\eqref{eq:colombo-system}` with
  coefficient matrix `\mathbf{A}_d(\boldsymbol{\lambda})`.
- `Papers.«arxiv-2608.28274».colombo_det_ne_zero`: Theorem 1.1 (`thm:main`), Colombo's
  determinant conjecture `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0` for even `n ≥ 2`,
  pairwise distinct nodes, and `d ≥ n - 1`.
- `Papers.«arxiv-2608.28274».colombo_rank_formula`: Corollary 1.2 (`cor:rank-formula`),
  `\mathrm{rank}\,\mathbf{A}_d(\boldsymbol{\lambda}) = \min\{n, d + 1\}` for all `d : ℕ`.
- `Papers.«arxiv-2608.28274».colombo_det_pos_of_odd`,
  `Papers.«arxiv-2608.28274».colombo_det_sign_even`,
  `Papers.«arxiv-2608.28274».colombo_det_sign`: Proposition 4.1 (`prop:det-sign`),
  `\det \mathbf{A}_d > 0` for odd `d ≥ n - 1` and
  `\mathrm{sgn}\,\det \mathbf{A}_d = (-1)^{n/2}` for even `d ≥ n - 1`.
- Non-vacuity and concrete verification witnesses for `n = 2`, `n = 4`, and the cubic
  Sylvester–Reznick example.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Sections 1 and 4):
- Equation `\eqref{eq:colombo-system}` and `d = 0` convention: `colombo_system_iff`,
  `diffPowerMatrix_zero`.
- Theorem `\label{thm:main}`: `colombo_det_ne_zero`.
- Corollary `\label{cor:rank-formula}`: `colombo_rank_formula`.
- Proposition `\label{prop:det-sign}` and `\eqref{eq:det-sign}`: `colombo_det_pos_of_odd`,
  `colombo_det_sign_even`, `colombo_det_sign`.
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial
open scoped Matrix

/-! ### 1. Linear System and Zero-Exponent Convention -/

/-- At `d = 0`, following `0^0 = 1`, `\mathbf{A}_0(\boldsymbol{\lambda})` is the all-ones
matrix. -/
theorem diffPowerMatrix_zero (n : ℕ) (lam : Fin n → ℝ) :
    diffPowerMatrix n 0 lam = Matrix.of fun _ _ ↦ 1 := by
  ext r s
  simp

/-- The Goursat–Colombo coefficient system `\sum_s a_s (\lambda_r - \lambda_s)^d = b_r` is the
matrix equation `\mathbf{A}_d(\boldsymbol{\lambda}) \mathbf{a} = \mathbf{b}`. -/
theorem colombo_system_iff (n d : ℕ) (lam a b : Fin n → ℝ) :
    diffPowerMatrix n d lam *ᵥ a = b ↔
      ∀ r : Fin n, ∑ s : Fin n, a s * (lam r - lam s) ^ d = b r := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, diffPowerMatrix_apply]
  refine forall_congr' fun r ↦ ?_
  have hcomm : (∑ s : Fin n, (lam r - lam s) ^ d * a s) =
      ∑ s : Fin n, a s * (lam r - lam s) ^ d :=
    Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hcomm]

/-! ### 2. Main Theorem, Rank Formula, and Determinant Sign -/

/-- **Theorem 1.1 (`thm:main`, Colombo's determinant conjecture)**: for even `n ≥ 2`, pairwise
distinct real nodes `\lambda_1, \dots, \lambda_n`, and `d ≥ n - 1`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0`. -/
theorem colombo_det_ne_zero {n d : ℕ} (hn : 2 ≤ n) (hn_even : Even n) (hd : n - 1 ≤ d)
    {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    (diffPowerMatrix n d lam).det ≠ 0 := by
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · exact det_diffPowerMatrix_pred_ne_zero (by omega) hlam
  · rcases Nat.even_or_odd d with hd_even | hd_odd
    · exact even_nonsingular hn hd_even (by omega) hlam
    · exact prop_odd_nonsingular hn hn_even hd_odd hd_gt hlam

/-- **Corollary 1.2 (`cor:rank-formula`, complete rank formula)**: for even `n ≥ 2`, pairwise
distinct real nodes `\lambda_1, \dots, \lambda_n`, and every integer `d ≥ 0`,
`\mathrm{rank}\,\mathbf{A}_d(\boldsymbol{\lambda}) = \min\{n, d + 1\}`. -/
theorem colombo_rank_formula {n : ℕ} (hn : 2 ≤ n) (hn_even : Even n)
    {lam : Fin n → ℝ} (hlam : Function.Injective lam) (d : ℕ) :
    (diffPowerMatrix n d lam).rank = min n (d + 1) := by
  by_cases hsub : d + 1 ≤ n
  · rw [rank_diffPowerMatrix_of_le hsub hlam, Nat.min_eq_right hsub]
  · have hd : n - 1 ≤ d := by omega
    have hdet : (diffPowerMatrix n d lam).det ≠ 0 := colombo_det_ne_zero hn hn_even hd hlam
    rw [rank_diffPowerMatrix_of_det_ne_zero hdet, Nat.min_eq_left (by omega)]

/-- **Proposition 4.1 (`prop:det-sign`, odd-exponent sign)**: for even `n ≥ 2`, pairwise distinct
real nodes `\lambda_1, \dots, \lambda_n`, and odd `d ≥ n - 1`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) > 0`. -/
theorem colombo_det_pos_of_odd {n d : ℕ} (hn : 2 ≤ n) (hn_even : Even n) (hd_odd : Odd d)
    (hd : n - 1 ≤ d) {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    0 < (diffPowerMatrix n d lam).det :=
  det_diffPowerMatrix_pos_of_ne_zero_of_odd hn_even hd_odd
    (colombo_det_ne_zero hn hn_even hd hlam)

/-- **Proposition 4.1 (`prop:det-sign`, even-exponent sign)**: for even `n ≥ 2`, pairwise distinct
real nodes `\lambda_1, \dots, \lambda_n`, and even `d ≥ n - 1`,
`\mathrm{sgn}\,\det \mathbf{A}_d(\boldsymbol{\lambda}) = (-1)^{n/2}`. -/
theorem colombo_det_sign_even {n d : ℕ} (hn : 2 ≤ n) (hn_even : Even n) (hd_even : Even d)
    (hd : n - 1 ≤ d) {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    Real.sign (diffPowerMatrix n d lam).det = (-1 : ℝ) ^ (n / 2) := by
  have hd_ge : n ≤ d := by
    by_contra hlt
    have heq : d = n - 1 := by omega
    obtain ⟨m, rfl⟩ := hn_even
    have hm : 1 ≤ m := by omega
    have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    rw [heq] at hd_even
    exact (Nat.not_even_iff_odd.mpr hodd) hd_even
  have hpos : 0 < (-1 : ℝ) ^ (n / 2) * (diffPowerMatrix n d lam).det :=
    det_diffPowerMatrix_even_sign_of_forall_ne_zero hn hn_even hd_even hd_ge
      (fun μ hμ ↦ even_nonsingular hn hd_even hd_ge hμ.injective) hlam
  rcases Nat.even_or_odd (n / 2) with hhalf | hhalf
  · have hpow : (-1 : ℝ) ^ (n / 2) = 1 := hhalf.neg_one_pow
    rw [hpow, one_mul] at hpos
    rw [Real.sign_of_pos hpos, hpow]
  · have hpow : (-1 : ℝ) ^ (n / 2) = -1 := hhalf.neg_one_pow
    rw [hpow, neg_one_mul, neg_pos] at hpos
    rw [Real.sign_of_neg hpos, hpow]

/-- **Proposition 4.1 (`prop:det-sign`, sign of the determinant)**: for even `n ≥ 2`, pairwise
distinct real nodes `\boldsymbol{\lambda} \in \mathbb{R}^n`, and `d ≥ n - 1`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) > 0` for odd `d` and
`\mathrm{sgn}\,\det \mathbf{A}_d(\boldsymbol{\lambda}) = (-1)^{n/2}` for even `d`. -/
theorem colombo_det_sign {n d : ℕ} (hn : 2 ≤ n) (hn_even : Even n) (hd : n - 1 ≤ d)
    {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    (Odd d → 0 < (diffPowerMatrix n d lam).det) ∧
      (Even d → Real.sign (diffPowerMatrix n d lam).det = (-1 : ℝ) ^ (n / 2)) :=
  ⟨fun hd_odd ↦ colombo_det_pos_of_odd hn hn_even hd_odd hd hlam,
   fun hd_even ↦ colombo_det_sign_even hn hn_even hd_even hd hlam⟩

/-! ### 3. Concrete Non-Vacuity and Sanity Witnesses -/

/-- Exact `2 × 2` formula `\det \mathbf{A}_d(a, b) = -(-1)^d (a - b)^{2d}` for `d ≥ 1`,
illustrating nonsingularity and alternating sign `(-1)^{2/2} = -1` for even `d`. -/
theorem det_diffPowerMatrix_two {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    (diffPowerMatrix 2 d ![a, b]).det = -((-1 : ℝ) ^ d * (a - b) ^ (2 * d)) := by
  rw [Matrix.det_fin_two]
  simp only [diffPowerMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    zero_pow (by omega : d ≠ 0), mul_zero, zero_sub]
  have hba : b - a = (-1 : ℝ) * (a - b) := by ring
  rw [hba, mul_pow, two_mul, pow_add]
  ring

/-- Concrete non-vacuity check for `n = 4` (`\boldsymbol{\lambda} = (0, 1, 2, 3)`): verifies the
rank formula across subcritical (`d = 2`), threshold (`d = 3`), even (`d = 4`), and supercritical
odd (`d = 5`) regimes, together with both sign laws. -/
theorem nonvacuity_colombo_n4 :
    let lam : Fin 4 → ℝ := ![0, 1, 2, 3]
    Function.Injective lam ∧
      (∀ d : ℕ, (diffPowerMatrix 4 d lam).rank = min 4 (d + 1)) ∧
      (diffPowerMatrix 4 2 lam).det = 0 ∧
      0 < (diffPowerMatrix 4 3 lam).det ∧
      Real.sign (diffPowerMatrix 4 4 lam).det = 1 ∧
      0 < (diffPowerMatrix 4 5 lam).det := by
  intro lam
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hn : 2 ≤ 4 := by decide
  have hneven : Even 4 := ⟨2, rfl⟩
  have hdet2 : (diffPowerMatrix 4 2 lam).det = 0 :=
    det_diffPowerMatrix_eq_zero_of_lt (by decide : 2 + 1 < 4) lam
  have hpos3 : 0 < (diffPowerMatrix 4 3 lam).det :=
    colombo_det_pos_of_odd hn hneven ⟨1, rfl⟩ (by decide : 4 - 1 ≤ 3) hlam
  have hsign4 : Real.sign (diffPowerMatrix 4 4 lam).det = 1 := by
    have hs := colombo_det_sign_even hn hneven ⟨2, rfl⟩ (by decide : 4 - 1 ≤ 4) hlam
    simpa using hs
  have hpos5 : 0 < (diffPowerMatrix 4 5 lam).det :=
    colombo_det_pos_of_odd hn hneven ⟨2, rfl⟩ (by decide : 4 - 1 ≤ 5) hlam
  exact ⟨hlam, fun d ↦ colombo_rank_formula hn hneven hlam d, hdet2, hpos3, hsign4, hpos5⟩

/-- Intended-domain joint non-vacuity check for the sharp Sylvester–Reznick theorem
(`sylvester_reznick`) on `F = X^2 Y - Y^3 = (x^2 - 1)^{[3]}` (`d = 3`). -/
theorem nonvacuity_sylvester_reznick_cubic :
    let F : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 * X 1 - X 1 ^ 3
    F.IsHomogeneous 3 ∧ F ≠ 0 ∧ (∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ 3) ∧
      realFactorCount F ≤ realWaringLength F 3 := by
  intro F
  have hF_eq : F = (Polynomial.X ^ 2 - 1 : Polynomial ℝ).homogenize 3 := by
    rw [Polynomial.homogenize_sub, Polynomial.homogenize_X_pow (by decide : 2 ≤ 3),
      Polynomial.homogenize_one]
    norm_num
    rfl
  have hF_hom : F.IsHomogeneous 3 := by
    rw [hF_eq]
    exact Polynomial.isHomogeneous_homogenize _
  have hF_ne : F ≠ 0 := by
    intro h0
    have h1 := congrArg (eval ![1, 1]) h0
    simp [F] at h1
    have h2 := congrArg (eval ![2, 1]) h0
    simp [F] at h2
    norm_num at h2
  have hnot : ∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ 3 := by
    intro a v heq
    have h10 := congrArg (eval ![1, 0]) heq
    have h01 := congrArg (eval ![0, 1]) heq
    have h11 := congrArg (eval ![1, 1]) heq
    simp only [F, map_sub, map_mul, map_pow, eval_C, eval_X, linearForm_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, mul_zero, zero_pow (by decide : 3 ≠ 0),
      one_pow, mul_one, add_zero, zero_add, sub_self] at h10 h01 h11
    have ha0 : a ≠ 0 := by
      intro ha
      simp [ha] at h01
    have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h10.symm).resolve_left ha0)
    rw [hv0, zero_add] at h11
    have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h11.symm).resolve_left ha0)
    simp [hv1] at h01
  exact ⟨hF_hom, hF_ne, hnot, sylvester_reznick hF_hom hF_ne hnot⟩

end Papers.arxiv_2608_28274
