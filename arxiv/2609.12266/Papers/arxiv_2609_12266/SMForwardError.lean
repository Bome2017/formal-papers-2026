module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Hashemi, Yuji Nakatsukasa, "Error
   bounds for the Sherman-Morrison formula and its modification with improved stability",
   arXiv:2609.12266, https://arxiv.org/abs/2609.12266. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12266.Defs
public import Papers.arxiv_2609_12266.SMBackwardError

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute Forward Error Bounds for the Sherman–Morrison Algorithm

This module formalizes the absolute forward error analysis of the Sherman–Morrison algorithm
(`SM:alg`) from Section 2.4 (`Theorem 2.4`, `thm:SM_FerrBnd`) of `arXiv:2609.12266`:

1. **Amplification and quadratic remainder constants (`MSM.tex` L660–661, L736, L745)**:
   - `smTildeC2`, `smConstC1`, `smConstC2`, `smCheckC1`, `smCheckC2`, and strict orderings
     `smConstC1 < smConstC2` and `smCheckC1 < smCheckC2` via `one_le_ratio_norm_add_vecMulVec`.
   - Shared quadratic remainder constants `smQuadM_B`, `smQuadC_b`, `smQuadC_3`.
2. **Absolute forward error bounds (`thm:SM_FerrBnd`, `SM-abs-ferr-exact:eq`, `eq:SM_FerrBnd`)**:
   - Exact non-asymptotic bounds (`sm_forward_error_exact`, `sm_forward_error_xhat_exact`) with
     zero dropped $O(\varepsilon_M^2)$ terms.
   - First-order bounds with explicit quadratic remainders (`sm_forward_error_b_quad`,
     `sm_forward_error_x_quad`, `sm_forward_error_quad`) and `Asymptotics.IsBigO` forms
     (`sm_forward_error_isBigO`).

Computable relative forward error bounds and Section 4.3 growth-factor criteria are formalized in
`Papers.arxiv_2609_12266.SMStability`.

## Main declarations

- `Papers.arxiv_2609_12266.smTildeC2`, `Papers.arxiv_2609_12266.smConstC1`,
  `Papers.arxiv_2609_12266.smConstC2`, `Papers.arxiv_2609_12266.smCheckC1`,
  `Papers.arxiv_2609_12266.smCheckC2`, `Papers.arxiv_2609_12266.smQuadM_B`,
  `Papers.arxiv_2609_12266.smQuadC_b`, `Papers.arxiv_2609_12266.smQuadC_3`
- `Papers.arxiv_2609_12266.sm_forward_error_exact`,
  `Papers.arxiv_2609_12266.sm_forward_error_xhat_exact`,
  `Papers.arxiv_2609_12266.sm_forward_error_b_quad`,
  `Papers.arxiv_2609_12266.sm_forward_error_x_quad`,
  `Papers.arxiv_2609_12266.sm_forward_error_quad`,
  `Papers.arxiv_2609_12266.sm_forward_error_isBigO`

## Source correspondence

- `MSM.tex`:
  - Section 2 (`thm:SM_FerrBnd`, `eq:SM_FerrBnd`, `SM-abs-ferr-exact:eq`),
  - Appendix A (`lem:C_B_prime`).

## Source notes

- `Appendix Lemma A.1` (`lem:C_B_prime`) and `Theorem 2.4` (`thm:SM_FerrBnd`) drop
  $O(\varepsilon_M^2)$ terms in $\|\Delta B\|$ and $\|\Delta F\|$; both exact non-asymptotic
  bounds and explicit quadratic remainder bounds are proved below.
-/

public section

namespace Papers.arxiv_2609_12266

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### SM forward-error amplification constants (`MSM.tex` L660–661, L736, L745) -/

section Constants
variable {n : ℕ}

/-- Amplification constant
$\widetilde{c}_2 = (2n + 2c_s + 3) (\|A\| + \|u\|\|v\|) / \|A + u v^T\|$ (`MSM.tex` L660). -/
noncomputable def smTildeC2 (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * (n : ℝ) + 2 * c_s + 3) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖)

/-- Definitional expansion of `smTildeC2`. -/
theorem smTildeC2_def (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smTildeC2 n c_s A u v =
      (2 * (n : ℝ) + 2 * c_s + 3) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖) := by rfl

/-- Forward error constant
$c_1 = (c_s + \widetilde{c}_1) / (1 - \varepsilon_M (2 \widetilde{c}_1 + c_s) \kappa(A + u v^T))$
(`MSM.tex` L736). -/
noncomputable def smConstC1 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c_s + smTildeC1 n c_s A u v) /
    (1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `smConstC1`. -/
theorem smConstC1_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smConstC1 n c_s epsM A u v =
      (c_s + smTildeC1 n c_s A u v) /
        (1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * (rankOnePerturbed A u v).l2CondNumber) := by
  rfl

/-- Forward error constant
$c_2 = \widetilde{c}_2 / (1 - \varepsilon_M (2 \widetilde{c}_1 + c_s) \kappa(A + u v^T))$
(`MSM.tex` L661). -/
noncomputable def smConstC2 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smTildeC2 n c_s A u v /
    (1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `smConstC2`. -/
theorem smConstC2_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smConstC2 n c_s epsM A u v =
      smTildeC2 n c_s A u v /
        (1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * (rankOnePerturbed A u v).l2CondNumber) := by
  rfl

/-- Forward error constant
$\widecheck{c}_1 = (c_s + \widetilde{c}_1) / (1 - \varepsilon_M \widetilde{c}_1 \kappa(A + u v^T))$
(`MSM.tex` L745). -/
noncomputable def smCheckC1 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c_s + smTildeC1 n c_s A u v) /
    (1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `smCheckC1`. -/
theorem smCheckC1_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smCheckC1 n c_s epsM A u v =
      (c_s + smTildeC1 n c_s A u v) /
        (1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Forward error constant
$\widecheck{c}_2 = \widetilde{c}_2 / (1 - \varepsilon_M \widetilde{c}_1 \kappa(A + u v^T))$
(`MSM.tex` L745). -/
noncomputable def smCheckC2 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smTildeC2 n c_s A u v /
    (1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `smCheckC2`. -/
theorem smCheckC2_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smCheckC2 n c_s epsM A u v =
      smTildeC2 n c_s A u v /
        (1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Nonnegativity of `smTildeC1` for `0 ≤ c_s`. -/
theorem smTildeC1_nonneg {c_s : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ smTildeC1 n c_s A u v := by
  rw [smTildeC1_def]; positivity

/-- Nonnegativity of `smTildeC2` for `0 ≤ c_s`. -/
theorem smTildeC2_nonneg {c_s : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ smTildeC2 n c_s A u v := by
  rw [smTildeC2_def]; positivity

/-- Clearing `‖rankOnePerturbed A u v‖` from `smTildeC1`. -/
theorem smTildeC1_mul_norm [NeZero n] (c_s : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v)) :
    smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖ =
      ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) := by
  rw [smTildeC1_def]; field_simp [(l2_opNorm_pos_of_isUnit hB).ne']

/-- Clearing `‖rankOnePerturbed A u v‖` from `smTildeC2`. -/
theorem smTildeC2_mul_norm [NeZero n] (c_s : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v)) :
    smTildeC2 n c_s A u v * ‖rankOnePerturbed A u v‖ =
      (2 * (n : ℝ) + 2 * c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) := by
  rw [smTildeC2_def]; field_simp [(l2_opNorm_pos_of_isUnit hB).ne']

/-- Strict amplification gap `c_s + smTildeC1 < smTildeC2` for `[NeZero n]`, `0 ≤ c_s`, and
nonsingular `A + u v^T`, via `one_le_ratio_norm_add_vecMulVec`. -/
theorem add_smTildeC1_lt_smTildeC2 [NeZero n] {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {A : Matrix (Fin n) (Fin n) ℝ} {u v : EuclideanSpace ℝ (Fin n)}
    (hB : IsUnit (rankOnePerturbed A u v)) :
    c_s + smTildeC1 n c_s A u v < smTildeC2 n c_s A u v := by
  set r : ℝ := (‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖
  have hr : 1 ≤ r := one_le_ratio_norm_add_vecMulVec u v hB
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  have h1 : 0 < ((n : ℝ) + 1) * r := by positivity
  have h2 : 0 ≤ c_s * (r - 1) := mul_nonneg hc_s (sub_nonneg.mpr hr)
  rw [smTildeC1_def, smTildeC2_def]
  change c_s + ((n : ℝ) + c_s + 2) * r < (2 * (n : ℝ) + 2 * c_s + 3) * r
  linarith [show (2 * (n : ℝ) + 2 * c_s + 3) * r - (c_s + ((n : ℝ) + c_s + 2) * r) =
    ((n : ℝ) + 1) * r + c_s * (r - 1) by ring]

/-- Nonnegativity of `smCheckC1` when `0 ≤ c_s` and the denominator is nonnegative. -/
theorem smCheckC1_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hden : 0 ≤ 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ smCheckC1 n c_s epsM A u v :=
  div_nonneg (add_nonneg hc_s (smTildeC1_nonneg hc_s A u v)) hden

/-- Nonnegativity of `smCheckC2` when `0 ≤ c_s` and the denominator is nonnegative. -/
theorem smCheckC2_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hden : 0 ≤ 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ smCheckC2 n c_s epsM A u v :=
  div_nonneg (smTildeC2_nonneg hc_s A u v) hden

/-- Strict inequality `smCheckC1 < smCheckC2` (`MSM.tex` L751) when `[NeZero n]`, `0 ≤ c_s`,
`A + u v^T` is nonsingular, and `0 < 1 - epsM * smTildeC1 * κ(B)`. -/
theorem smCheckC1_lt_smCheckC2 [NeZero n] {c_s epsM : ℝ} (hc_s : 0 ≤ c_s)
    {A : Matrix (Fin n) (Fin n) ℝ} {u v : EuclideanSpace ℝ (Fin n)}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hden : 0 < 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    smCheckC1 n c_s epsM A u v < smCheckC2 n c_s epsM A u v :=
  div_lt_div_of_pos_right (add_smTildeC1_lt_smTildeC2 hc_s hB) hden

/-- Nonnegativity of `smConstC1` when `0 ≤ c_s` and the denominator is nonnegative. -/
theorem smConstC1_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hden : 0 ≤ 1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) *
      (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ smConstC1 n c_s epsM A u v :=
  div_nonneg (add_nonneg hc_s (smTildeC1_nonneg hc_s A u v)) hden

/-- Nonnegativity of `smConstC2` when `0 ≤ c_s` and the denominator is nonnegative. -/
theorem smConstC2_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hden : 0 ≤ 1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) *
      (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ smConstC2 n c_s epsM A u v :=
  div_nonneg (smTildeC2_nonneg hc_s A u v) hden

/-- Strict inequality `smConstC1 < smConstC2` (`MSM.tex` L741) when `[NeZero n]`, `0 ≤ c_s`,
`A + u v^T` is nonsingular, and `0 < 1 - epsM * (2 * smTildeC1 + c_s) * κ(B)`. -/
theorem smConstC1_lt_smConstC2 [NeZero n] {c_s epsM : ℝ} (hc_s : 0 ≤ c_s)
    {A : Matrix (Fin n) (Fin n) ℝ} {u v : EuclideanSpace ℝ (Fin n)}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hden : 0 < 1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) *
      (rankOnePerturbed A u v).l2CondNumber) :
    smConstC1 n c_s epsM A u v < smConstC2 n c_s epsM A u v :=
  div_lt_div_of_pos_right (add_smTildeC1_lt_smTildeC2 hc_s hB) hden

/-- Algebraic denominator identity relating `1 - smCheckC1 * epsM * κ(B)` to
`1 - epsM * (2 * smTildeC1 + c_s) * κ(B)` (`MSM.tex` L732). -/
theorem one_sub_smCheckC1_mul_eq (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hden : 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber ≠ 0) :
    let B := rankOnePerturbed A u v
    1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber =
      (1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * B.l2CondNumber) /
        (1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber) := by
  dsimp only
  rw [smCheckC1_def]
  rw [mul_comm epsM (smTildeC1 n c_s A u v)] at hden ⊢
  field_simp [hden]
  ring

/-- `smCheckC1 / (1 - smCheckC1 * epsM * κ(B)) = smConstC1` (`MSM.tex` L736). -/
theorem smCheckC1_div_one_sub_eq_smConstC1 (n : ℕ) (c_s epsM : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n))
    (hden : 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber ≠ 0) :
    let B := rankOnePerturbed A u v
    smCheckC1 n c_s epsM A u v / (1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber) =
      smConstC1 n c_s epsM A u v := by
  dsimp only
  rw [one_sub_smCheckC1_mul_eq n c_s epsM A u v hden, smCheckC1_def, smConstC1_def]
  exact div_div_div_cancel_right₀ hden _ _

/-- `smCheckC2 / (1 - smCheckC1 * epsM * κ(B)) = smConstC2` (`MSM.tex` L736). -/
theorem smCheckC2_div_one_sub_eq_smConstC2 (n : ℕ) (c_s epsM : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n))
    (hden : 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber ≠ 0) :
    let B := rankOnePerturbed A u v
    smCheckC2 n c_s epsM A u v / (1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber) =
      smConstC2 n c_s epsM A u v := by
  dsimp only
  rw [one_sub_smCheckC1_mul_eq n c_s epsM A u v hden, smCheckC2_def, smConstC2_def]
  exact div_div_div_cancel_right₀ hden _ _

/-- Quadratic-remainder denominator constant `M_B` for SM forward error bounds:
$(8n^2 + 8n + 12 + c_s(5n + 12))(\|A\| + \|u\|\|v\|)\|B^{-1}\|$. -/
noncomputable def smQuadM_B (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)) *
    (‖A‖ + ‖u‖ * ‖v‖) * ‖(rankOnePerturbed A u v)⁻¹‖

/-- Definitional expansion of `smQuadM_B`. -/
theorem smQuadM_B_def (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smQuadM_B n c_s A u v =
      (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)) *
        (‖A‖ + ‖u‖ * ‖v‖) * ‖(rankOnePerturbed A u v)⁻¹‖ := by rfl

/-- Nonnegativity of `smQuadM_B` for `0 ≤ c_s`. -/
theorem smQuadM_B_nonneg {c_s : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ smQuadM_B n c_s A u v := by
  rw [smQuadM_B_def]; positivity

/-- Quadratic remainder constant `C_b` for SM forward error bounds in `‖x‖ + ‖y_hat‖`. -/
noncomputable def smQuadC_b (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  let C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
  let M_B := smQuadM_B n c_s A u v
  let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
  let Dq := 1 - (epsM * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
  ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (C_BF / Dq + ((c_s + 3) * M_B) / (D * Dq))

/-- Definitional expansion of `smQuadC_b`. -/
theorem smQuadC_b_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smQuadC_b n c_s epsM A u v =
      let B := rankOnePerturbed A u v
      let C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
      let M_B := smQuadM_B n c_s A u v
      let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
      let Dq := 1 - (epsM * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
      ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (C_BF / Dq + ((c_s + 3) * M_B) / (D * Dq)) := by rfl

/-- Nonnegativity of `smQuadC_b` for `0 ≤ c_s` under smallness. -/
theorem smQuadC_b_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    0 ≤ smQuadC_b n c_s epsM A u v := by
  have hDq : 0 < 1 - (epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2) := sub_pos.mpr hsmall
  have hM : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hD : 0 < 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hDq, this]
  rw [smQuadC_b_def]
  dsimp only
  positivity

/-- Quadratic remainder constant `C_3` for SM forward error bounds in `‖x_hat‖ + ‖y_hat‖`. -/
noncomputable def smQuadC_3 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  let C_b := smQuadC_b n c_s epsM A u v
  let D2 := 1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber
  let D2q := 1 - (smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber + C_b * epsM ^ 2)
  C_b / D2q + (C_b * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) / (D2 * D2q)

/-- Definitional expansion of `smQuadC_3`. -/
theorem smQuadC_3_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smQuadC_3 n c_s epsM A u v =
      let B := rankOnePerturbed A u v
      let C_b := smQuadC_b n c_s epsM A u v
      let D2 := 1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber
      let D2q := 1 - (smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber + C_b * epsM ^ 2)
      C_b / D2q + (C_b * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) /
        (D2 * D2q) := by
  rfl

/-- Nonnegativity of `smQuadC_3` for `0 ≤ c_s` under both smallness conditions. -/
theorem smQuadC_3_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (h2q : smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      smQuadC_b n c_s epsM A u v * epsM ^ 2 < 1) :
    0 ≤ smQuadC_3 n c_s epsM A u v := by
  have hCb := smQuadC_b_nonneg hc_s A u v hsmall
  have hM : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hD : 0 < 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hsmall, this]
  have hchk2 := smCheckC2_nonneg hc_s hD.le (A := A) (u := u) (v := v) (epsM := epsM)
  have hD2q : 0 < 1 - (smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      smQuadC_b n c_s epsM A u v * epsM ^ 2) := sub_pos.mpr h2q
  have hD2 : 0 < 1 - smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ smQuadC_b n c_s epsM A u v * epsM ^ 2 := by positivity
    linarith only [hD2q, this]
  rw [smQuadC_3_def]
  dsimp only
  have hκ := Matrix.l2CondNumber_nonneg (rankOnePerturbed A u v)
  positivity

end Constants

/-! ### Private algebraic and forward-perturbation helpers -/

section Helpers
variable {n : ℕ}

private lemma toEuclideanLin_inv_mul_apply {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ (Fin n)) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change Matrix.mulVec M⁻¹ (Matrix.mulVec M v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    Matrix.one_mulVec]

private lemma rankOnePerturbed_add_perturbation_eq (A ΔA : Matrix (Fin n) (Fin n) ℝ)
    (u Δu v Δv : EuclideanSpace ℝ (Fin n)) :
    (A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
      rankOnePerturbed A u v +
        (ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
          Matrix.vecMulVec Δu.ofLp Δv.ofLp) := by
  rw [rankOnePerturbed_def, WithLp.ofLp_add, WithLp.ofLp_add, Matrix.add_vecMulVec,
    Matrix.vecMulVec_add, Matrix.vecMulVec_add]
  abel

private lemma sm_forward_core {A ΔA ΔF : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv b Δb y_hat x_hat x : EuclideanSpace ℝ (Fin n)} {cB cb cF : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hcb : 0 ≤ cb)
    (hBE : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔF.toEuclideanLin y_hat)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1)
    (hΔB : ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
      Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤ cB)
    (hΔb : ‖Δb‖ ≤ cb * ‖b‖) (hΔF : ‖ΔF‖ ≤ cF) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (cb * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * ((cb * ‖B‖ + cB) * ‖x‖ + cF * ‖y_hat‖) := by
  set B := rankOnePerturbed A u v
  set ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  have hBΔB : ‖B⁻¹‖ * ‖ΔB‖ < 1 :=
    (mul_le_mul_of_nonneg_left hΔB (norm_nonneg B⁻¹)).trans_lt hsmall
  obtain ⟨hunit, hinv_le⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hB hBΔB
  have hBeq : (B + ΔB).toEuclideanLin x_hat =
      B.toEuclideanLin x + Δb + ΔF.toEuclideanLin y_hat := by
    rw [← rankOnePerturbed_add_perturbation_eq A ΔA u Δu v Δv, hx]; exact hBE
  have hdiff_eq : (B + ΔB).toEuclideanLin (x_hat - x) =
      Δb + ΔF.toEuclideanLin y_hat - ΔB.toEuclideanLin x := by
    have hBx : (B + ΔB).toEuclideanLin x = B.toEuclideanLin x + ΔB.toEuclideanLin x := by
      rw [map_add, LinearMap.add_apply]
    rw [map_sub, hBeq, hBx]; abel
  have hx_sol : x_hat - x = (B + ΔB)⁻¹.toEuclideanLin
      (Δb + ΔF.toEuclideanLin y_hat - ΔB.toEuclideanLin x) := by
    rw [← hdiff_eq, toEuclideanLin_inv_mul_apply hunit]
  have hden_pos : 0 < 1 - ‖B⁻¹‖ * cB := sub_pos.mpr hsmall
  have hden_le : 1 - ‖B⁻¹‖ * cB ≤ 1 - ‖B⁻¹‖ * ‖ΔB‖ := by
    linarith [mul_le_mul_of_nonneg_left hΔB (norm_nonneg B⁻¹)]
  have hinv_le' : ‖(B + ΔB)⁻¹‖ ≤ ‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB) :=
    hinv_le.trans (div_le_div_of_nonneg_left (norm_nonneg B⁻¹) hden_pos hden_le)
  have hrhs_le : ‖Δb + ΔF.toEuclideanLin y_hat - ΔB.toEuclideanLin x‖ ≤
      cb * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖ := by
    have ht1 := norm_sub_le (Δb + ΔF.toEuclideanLin y_hat) (ΔB.toEuclideanLin x)
    have ht2 := norm_add_le Δb (ΔF.toEuclideanLin y_hat)
    have hFy : ‖ΔF.toEuclideanLin y_hat‖ ≤ cF * ‖y_hat‖ :=
      (l2_opNorm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hΔF (norm_nonneg _))
    have hBx : ‖ΔB.toEuclideanLin x‖ ≤ cB * ‖x‖ :=
      (l2_opNorm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hΔB (norm_nonneg _))
    linarith [ht1, ht2, hFy, hBx, hΔb]
  have hbnd1 : ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
      (cb * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖) := by
    rw [hx_sol]
    exact (l2_opNorm_toEuclideanLin_le _ _).trans
      (mul_le_mul hinv_le' hrhs_le (norm_nonneg _) (by positivity))
  have hb_le : ‖b‖ ≤ ‖B‖ * ‖x‖ := by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x
  have hbnd2 : ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
      ((cb * ‖B‖ + cB) * ‖x‖ + cF * ‖y_hat‖) := by
    have hmul : cb * ‖b‖ ≤ cb * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left hb_le hcb
    have hfac : 0 ≤ ‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB) := by positivity
    refine hbnd1.trans (mul_le_mul_of_nonneg_left ?_ hfac)
    linarith [show (cb * ‖B‖ + cB) * ‖x‖ = cb * (‖B‖ * ‖x‖) + cB * ‖x‖ by ring]
  exact ⟨hbnd1, hbnd2⟩

private lemma sm_xhat_of_x_bound {x_hat x : EuclideanSpace ℝ (Fin n)} {k_x rest : ℝ}
    (hk_nn : 0 ≤ k_x) (hk1 : k_x < 1) (hx : ‖x_hat - x‖ ≤ k_x * ‖x‖ + rest) :
    ‖x_hat - x‖ ≤ (1 / (1 - k_x)) * (k_x * ‖x_hat‖ + rest) := by
  have htri : ‖x‖ ≤ ‖x_hat‖ + ‖x_hat - x‖ := by
    have := norm_add_le x_hat (x - x_hat)
    rwa [show x_hat + (x - x_hat) = x by abel, norm_sub_rev] at this
  have h1 : ‖x_hat - x‖ ≤ k_x * (‖x_hat‖ + ‖x_hat - x‖) + rest := by
    linarith [mul_le_mul_of_nonneg_left htri hk_nn]
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hk1)]
  linarith

private lemma one_div_sub_le_add_quad {p q r : ℝ} (hqp : q ≤ p + r)
    (hr_nn : 0 ≤ r) (hpr : p + r < 1) :
    1 / (1 - q) ≤ 1 / (1 - p) + (r / ((1 - p) * (1 - (p + r)))) := by
  have hDq : 0 < 1 - (p + r) := sub_pos.mpr hpr
  have hD : 0 < 1 - p := by linarith
  have hle : 1 / (1 - q) ≤ 1 / (1 - (p + r)) :=
    one_div_le_one_div_of_le hDq (by linarith)
  have hid : 1 / (1 - (p + r)) = 1 / (1 - p) + r / ((1 - p) * (1 - (p + r))) := by
    field_simp [hD.ne', hDq.ne']; ring
  linarith

private lemma mem_nhdsWithin_Ico_zero {δ : ℝ} (hδ : 0 < δ) :
    Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio δ, isOpen_Iio, Set.mem_Iio.mpr hδ, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

end Helpers

/-! ### Exact non-asymptotic SM forward error bounds (`thm:SM_FerrBnd`, `SM-abs-ferr-exact:eq`,
`eq:SM_FerrBnd`) -/

section Theorem24Exact
variable {n : ℕ}

/-- Exact non-asymptotic forward error bounds (`SM-abs-ferr-exact:eq` and `ferr_SM_proofStep:eq`):
under `hc_s : 0 ≤ c_s`, `0 ≤ epsM < 1`, `n * epsM < 1`, `β_hat ≠ 0`, `IsSMFloatOutput`,
`IsUnit (rankOnePerturbed A u v)`, `B x = b`, and `‖B⁻¹‖ * cB < 1`, proves both the `‖b‖`-kept
bound and the exact `‖x‖`-bound with zero dropped $O(\varepsilon_M^2)$ terms. -/
theorem sm_forward_error_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1) :
    let B := rankOnePerturbed A u v
    let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
    let cF :=
      (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
        (1 + c_s * epsM) *
          ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
            (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * (‖u‖ * ‖v‖)
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤
        (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * ((c_s * epsM * ‖B‖ + cB) * ‖x‖ + cF * ‖y_hat‖) := by
  dsimp only
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, hBE, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_exact hc_s heps0 heps1 hn_eps hβ hsm
  have hΔB := sm_pertMatrix_norm_exact hc_s heps0 hΔA hΔu hΔv
  exact sm_forward_core hB hx (mul_nonneg hc_s heps0) hBE hsmall hΔB hΔb hΔF

/-- Exact non-asymptotic forward error bound in `‖x_hat‖` and `‖y_hat‖` (`eq:SM_FerrBnd`): under
the hypotheses of `sm_forward_error_exact` and the contraction condition `k_x < 1`, eliminates
`‖x‖` in favor of `‖x_hat‖` with zero dropped $O(\varepsilon_M^2)$ terms. -/
theorem sm_forward_error_xhat_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall :
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1)
    (hkx :
      let B := rankOnePerturbed A u v
      let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
      let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
      (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB) < 1) :
    let B := rankOnePerturbed A u v
    let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
    let cF :=
      (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
        (1 + c_s * epsM) *
          ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
            (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * (‖u‖ * ‖v‖)
    let k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)
    let k_y := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF
    ‖x_hat - x‖ ≤ (1 / (1 - k_x)) * (k_x * ‖x_hat‖ + k_y * ‖y_hat‖) := by
  dsimp only
  have h2 := (sm_forward_error_exact hB hx hc_s heps0 heps1 hn_eps hβ hsm hsmall).2
  set B := rankOnePerturbed A u v
  set cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
  set cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
  set cB := cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)
  set cF :=
    (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
      (1 + c_s * epsM) *
        ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
          (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * (‖u‖ * ‖v‖)
  have hcA_nn : 0 ≤ cA := div_nonneg (by nlinarith) (sq_nonneg _)
  have hgnn : 0 ≤ FloatingPoint.gammaConst n epsM :=
    FloatingPoint.gammaConst_nonneg n heps0 hn_eps
  have hcv_nn : 0 ≤ cv := div_nonneg (by nlinarith) (sq_nonneg _)
  have hcB_nn : 0 ≤ cB := by positivity
  have hden_pos : 0 < 1 - ‖B⁻¹‖ * cB := sub_pos.mpr hsmall
  have hkx_nn : 0 ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB) := by positivity
  have h2' : ‖x_hat - x‖ ≤ ((‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)) * ‖x‖ +
      ((‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF) * ‖y_hat‖ := by
    linarith [h2, show (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * ((c_s * epsM * ‖B‖ + cB) * ‖x‖ +
        cF * ‖y_hat‖) =
      ((‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (c_s * epsM * ‖B‖ + cB)) * ‖x‖ +
        ((‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * cF) * ‖y_hat‖ by ring]
  exact sm_xhat_of_x_bound hkx_nn hkx h2'

end Theorem24Exact

/-! ### First-order SM forward error bounds with explicit $O(\varepsilon_M^2)$ and `IsBigO`
remainders (`thm:SM_FerrBnd`, `SM-abs-ferr-exact:eq`, `eq:SM_FerrBnd`) -/

section Theorem24Quad
variable {n : ℕ}

private lemma sm_xhat_quad_from_x [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {x_hat x y_hat : EuclideanSpace ℝ (Fin n)} {c_s epsM C_2 : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2) (hC2_nn : 0 ≤ C_2)
    (hD_pos : 0 < 1 - epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber)
    (h2q : smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      C_2 * epsM ^ 2 < 1)
    (hx : ‖x_hat - x‖ ≤
      smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber * ‖x‖ +
        smCheckC2 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber * ‖y_hat‖ +
        C_2 * (‖x‖ + ‖y_hat‖) * epsM ^ 2) :
    let B := rankOnePerturbed A u v
    let D2 := 1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber
    let D2q := 1 - (smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber + C_2 * epsM ^ 2)
    let C_3 := C_2 / D2q + (C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) /
      (D2 * D2q)
    ‖x_hat - x‖ ≤ smConstC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ +
        smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ +
      C_3 * (‖x_hat‖ + ‖y_hat‖) * epsM ^ 2 := by
  dsimp only
  set B := rankOnePerturbed A u v
  set k1 := smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber
  set D2 := 1 - k1; set D2q := 1 - (k1 + C_2 * epsM ^ 2)
  have hchk1_nn : 0 ≤ smCheckC1 n c_s epsM A u v := smCheckC1_nonneg hc_s hD_pos.le
  have hchk2_nn : 0 ≤ smCheckC2 n c_s epsM A u v := smCheckC2_nonneg hc_s hD_pos.le
  have hchk_lt := smCheckC1_lt_smCheckC2 hc_s hB hD_pos
  have hκ_nn := Matrix.l2CondNumber_nonneg B
  have hk1_nn : 0 ≤ k1 := mul_nonneg (mul_nonneg hchk1_nn heps0) hκ_nn
  have hD2q_pos : 0 < D2q := sub_pos.mpr h2q
  have hD2_pos : 0 < D2 := by
    have : 0 ≤ C_2 * epsM ^ 2 := by positivity
    dsimp only [D2, D2q] at hD2q_pos ⊢; linarith only [hD2q_pos, this]
  have htri : ‖x‖ ≤ ‖x_hat‖ + ‖x_hat - x‖ := by
    have := norm_add_le x_hat (x - x_hat)
    rwa [show x_hat + (x - x_hat) = x by abel, norm_sub_rev] at this
  set Q := ‖x_hat‖ + ‖y_hat‖
  set L := epsM * B.l2CondNumber *
    (smCheckC1 n c_s epsM A u v * ‖x_hat‖ + smCheckC2 n c_s epsM A u v * ‖y_hat‖)
  have hstep : D2q * ‖x_hat - x‖ ≤ L + C_2 * Q * epsM ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left htri hk1_nn
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hC2_nn) (sq_nonneg epsM)
    have hL : L = k1 * ‖x_hat‖ + smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ := by
      dsimp only [L, k1]; ring
    have hQ : C_2 * (‖x_hat‖ + ‖x_hat - x‖ + ‖y_hat‖) * epsM ^ 2 =
        C_2 * Q * epsM ^ 2 + (C_2 * ‖x_hat - x‖) * epsM ^ 2 := by dsimp only [Q]; ring
    have hD : D2q * ‖x_hat - x‖ =
        ‖x_hat - x‖ - k1 * ‖x_hat - x‖ - C_2 * ‖x_hat - x‖ * epsM ^ 2 := by
      dsimp only [D2q]; ring
    linarith only [hx, hm1, hm2, hL, hQ, hD]
  have hdiv : ‖x_hat - x‖ ≤ (1 / D2q) * L + (C_2 / D2q) * Q * epsM ^ 2 := by
    have h := div_le_div_of_nonneg_right hstep hD2q_pos.le
    rw [mul_div_cancel_left₀ _ hD2q_pos.ne'] at h
    exact h.trans_eq (by ring)
  have h1Dq := one_div_sub_le_add_quad (p := k1) (q := k1 + C_2 * epsM ^ 2)
    (r := C_2 * epsM ^ 2) le_rfl (by positivity) h2q
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hL_le : L ≤ (1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v * Q := by
    have h1 : smCheckC1 n c_s epsM A u v * ‖x_hat‖ + smCheckC2 n c_s epsM A u v * ‖y_hat‖ ≤
        smCheckC2 n c_s epsM A u v * Q := by
      have hm1 := mul_le_mul_of_nonneg_right hchk_lt.le (norm_nonneg x_hat)
      dsimp only [Q]; linarith only [hm1]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_right heps2 hκ_nn) h1
      (by positivity) (by positivity)
    refine hm.trans_eq ?_; ring
  have hrem_extra : ((C_2 * epsM ^ 2) / (D2 * D2q)) * L ≤
      ((C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) / (D2 * D2q)) *
        Q * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hL_le
      (div_nonneg (mul_nonneg hC2_nn (sq_nonneg epsM)) (mul_pos hD2_pos hD2q_pos).le)
    refine hm.trans_eq ?_; ring
  have hL_split : (1 / D2q) * L ≤ (1 / D2) * L + ((C_2 * epsM ^ 2) / (D2 * D2q)) * L :=
    (mul_le_mul_of_nonneg_right h1Dq hL_nn).trans_eq (by ring)
  have h1D_eq : (1 / D2) * L =
      smConstC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ +
        smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ := by
    have h1 := smCheckC1_div_one_sub_eq_smConstC1 n c_s epsM A u v hD_pos.ne'
    have h2 := smCheckC2_div_one_sub_eq_smConstC2 n c_s epsM A u v hD_pos.ne'
    dsimp only [L, D2, k1]
    rw [show (1 / (1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber)) *
        (epsM * B.l2CondNumber *
          (smCheckC1 n c_s epsM A u v * ‖x_hat‖ + smCheckC2 n c_s epsM A u v * ‖y_hat‖)) =
      (smCheckC1 n c_s epsM A u v /
          (1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber)) *
          epsM * B.l2CondNumber * ‖x_hat‖ +
        (smCheckC2 n c_s epsM A u v /
          (1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber)) *
          epsM * B.l2CondNumber * ‖y_hat‖ by ring, h1, h2]
  have hC3_eq : (C_2 / D2q +
      (C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) / (D2 * D2q)) *
        Q * epsM ^ 2 =
      (C_2 / D2q) * Q * epsM ^ 2 +
        ((C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s epsM A u v)) / (D2 * D2q)) *
          Q * epsM ^ 2 := by ring
  linarith only [hdiv, hL_split, hrem_extra, h1D_eq, hC3_eq]

/-- Intermediate `‖b‖`-kept SM forward error bound (`ferr_SM_proofStep:eq`) with explicit
$O(\varepsilon_M^2)$ remainder. -/
theorem sm_forward_error_b_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
    ‖x_hat - x‖ ≤ (epsM * ‖B⁻¹‖ / D) *
        (c_s * ‖b‖ + ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖ +
          smTildeC1 n c_s A u v * ‖B‖ * ‖x‖) +
      smQuadC_b n c_s epsM A u v * (‖x‖ + ‖y_hat‖) * epsM ^ 2 := by
  dsimp only
  rw [smQuadC_b_def, smQuadM_B_def]
  rw [smQuadM_B_def] at hsmall
  dsimp only
  set B := rankOnePerturbed A u v
  set C_B := 8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)
  set C_F := 4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)
  set C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
  set M_B := C_B * (‖A‖ + ‖u‖ * ‖v‖) * ‖B⁻¹‖
  set D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
  set Dq := 1 - (epsM * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
  set cB := epsM * smTildeC1 n c_s A u v * ‖B‖ + C_B * (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2
  set cF := ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * epsM +
    C_F * (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, hBE, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_quad hc_s heps0 heps2 hn_eps2 hβ hsm
  have hΔB := sm_pertMatrix_norm_quad hB hc_s heps0 heps2 hn_eps2 hΔA hΔu hΔv
  have hB_cB : ‖B⁻¹‖ * cB = epsM * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * epsM ^ 2 := by
    rw [Matrix.l2CondNumber_def]; dsimp only [cB, M_B]; ring
  have hsmall' : ‖B⁻¹‖ * cB < 1 := hB_cB.symm ▸ hsmall
  have hcore := (sm_forward_core hB hx (mul_nonneg hc_s heps0) hBE hsmall' hΔB hΔb hΔF).1
  rw [hB_cB] at hcore
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_sq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
  have hCB_le : C_B ≤ C_BF := by dsimp only [C_B, C_BF]; nlinarith only [hn_nn, hc_s]
  have hCF_le : C_F ≤ C_BF := by dsimp only [C_F, C_BF]; nlinarith only [hn_nn, hn_sq, hc_s]
  have hAuv_nn : 0 ≤ ‖A‖ + ‖u‖ * ‖v‖ := by positivity
  have hBx_le : cB * ‖x‖ ≤ epsM * (smTildeC1 n c_s A u v * ‖B‖ * ‖x‖) +
      C_BF * ((‖A‖ + ‖u‖ * ‖v‖) * ‖x‖) * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB_le
      (mul_nonneg hAuv_nn (norm_nonneg x))) (sq_nonneg epsM)
    dsimp only [cB] at hm ⊢; linarith only [hm]
  have hFy_le : cF * ‖y_hat‖ ≤
      epsM * (((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖) +
      C_BF * ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF_le
      (mul_nonneg hAuv_nn (norm_nonneg y_hat))) (sq_nonneg epsM)
    dsimp only [cF] at hm ⊢; linarith only [hm]
  set L_b := c_s * ‖b‖ + ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖ +
    smTildeC1 n c_s A u v * ‖B‖ * ‖x‖
  have hbr_le : c_s * epsM * ‖b‖ + cF * ‖y_hat‖ + cB * ‖x‖ ≤
      epsM * L_b + C_BF * (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖y_hat‖) * epsM ^ 2 := by
    dsimp only [L_b]; linarith only [hBx_le, hFy_le]
  have hDq_pos : 0 < Dq := sub_pos.mpr hsmall
  have hD_pos : 0 < D := by
    have : 0 ≤ M_B * epsM ^ 2 := by dsimp only [M_B, C_B]; positivity
    dsimp only [D, Dq] at hDq_pos ⊢; linarith only [hDq_pos, this]
  have hB_le : ‖B‖ ≤ ‖A‖ + ‖u‖ * ‖v‖ := by
    have htri := norm_add_le A (Matrix.vecMulVec u.ofLp v.ofLp)
    have hrv := l2_opNorm_vecMulVec_le u v
    change ‖rankOnePerturbed A u v‖ ≤ _; rw [rankOnePerturbed_def]; linarith only [htri, hrv]
  have hb_le : ‖b‖ ≤ (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by
    have hbB : ‖b‖ ≤ ‖B‖ * ‖x‖ := by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x
    exact hbB.trans (mul_le_mul_of_nonneg_right hB_le (norm_nonneg x))
  have hT1B : smTildeC1 n c_s A u v * ‖B‖ = ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) :=
    smTildeC1_mul_norm c_s hB
  have hL_le : epsM * L_b ≤ (c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖y_hat‖) := by
    have hcb_le : epsM * (c_s * ‖b‖) ≤ (c_s / 2) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by
      have h1 := mul_le_mul_of_nonneg_left hb_le (mul_nonneg heps0 hc_s)
      have h2 := mul_le_mul_of_nonneg_right heps2
        (mul_nonneg hc_s (mul_nonneg hAuv_nn (norm_nonneg x)))
      linarith only [h1, h2]
    have hT1_le : epsM * (smTildeC1 n c_s A u v * ‖B‖ * ‖x‖) ≤
        (c_s / 2 + 3 / 2) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by
      have hcoef : epsM * ((n : ℝ) + c_s + 2) ≤ c_s / 2 + 3 / 2 := by
        have h1 : epsM * (n : ℝ) ≤ 1 / 2 := by linarith only [hn_eps2]
        nlinarith only [h1, heps0, heps2, hc_s]
      calc epsM * (smTildeC1 n c_s A u v * ‖B‖ * ‖x‖)
          = (epsM * ((n : ℝ) + c_s + 2)) * ((‖A‖ + ‖u‖ * ‖v‖) * ‖x‖) := by rw [hT1B]; ring
        _ ≤ (c_s / 2 + 3 / 2) * ((‖A‖ + ‖u‖ * ‖v‖) * ‖x‖) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hAuv_nn (norm_nonneg x))
        _ = (c_s / 2 + 3 / 2) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by ring
    have hy_le : epsM * (((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖) ≤
        (c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ := by
      have h1 : (2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖) ≤
          (2 * (n : ℝ) + 2 * c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) := by
        have ha : (2 * c_s + 1) * ‖A‖ ≤ (2 * (n : ℝ) + 2 * c_s + 3) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [hn_nn]) (norm_nonneg A)
        have huv : (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖) ≤
            (2 * (n : ℝ) + 2 * c_s + 3) * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (by linarith only [hc_s]) (by positivity)
        linarith only [ha, huv]
      have h2 : epsM * (2 * (n : ℝ) + 2 * c_s + 3) ≤ c_s + 3 := by
        have hn1 : epsM * (n : ℝ) ≤ 1 / 2 := by linarith only [hn_eps2]
        nlinarith only [hn1, heps0, heps2, hc_s]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 heps0) (norm_nonneg y_hat)
      have hm2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hAuv_nn (norm_nonneg y_hat))
      linarith only [hm, hm2]
    dsimp only [L_b]
    have hx_coeff : (c_s / 2) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ +
        (c_s / 2 + 3 / 2) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ ≤
        (c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by
      have : 0 ≤ (3 / 2 : ℝ) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ := by positivity
      linarith only [this]
    linarith only [hcb_le, hT1_le, hy_le, hx_coeff]
  have hinv := one_div_sub_le_add_quad (p := epsM * smTildeC1 n c_s A u v * B.l2CondNumber)
    (q := epsM * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
    (r := M_B * epsM ^ 2) le_rfl (by dsimp only [M_B, C_B]; positivity) hsmall
  have hL_nn : 0 ≤ epsM * L_b := by
    have := smTildeC1_nonneg hc_s A u v; dsimp only [L_b]; positivity
  have hM_extra : ‖B⁻¹‖ * ((M_B * epsM ^ 2 / (D * Dq)) * (epsM * L_b)) ≤
      ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (((c_s + 3) * M_B) / (D * Dq)) * (‖x‖ + ‖y_hat‖) * epsM ^ 2 := by
    have hfac : 0 ≤ ‖B⁻¹‖ * (M_B / (D * Dq)) * epsM ^ 2 := by dsimp only [M_B, C_B]; positivity
    calc ‖B⁻¹‖ * ((M_B * epsM ^ 2 / (D * Dq)) * (epsM * L_b))
        = (‖B⁻¹‖ * (M_B / (D * Dq)) * epsM ^ 2) * (epsM * L_b) := by ring
      _ ≤ (‖B⁻¹‖ * (M_B / (D * Dq)) * epsM ^ 2) *
            ((c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖y_hat‖)) :=
          mul_le_mul_of_nonneg_left hL_le hfac
      _ = _ := by ring
  have h1 := hcore.trans (mul_le_mul_of_nonneg_left hbr_le (div_nonneg (norm_nonneg _) hDq_pos.le))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hL_nn) (norm_nonneg B⁻¹)
  linarith only [h1, h2, hM_extra,
    show (‖B⁻¹‖ / Dq) * (epsM * L_b + C_BF * (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖y_hat‖) * epsM ^ 2) =
      ‖B⁻¹‖ * ((1 / Dq) * (epsM * L_b)) +
        ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (C_BF / Dq) * (‖x‖ + ‖y_hat‖) * epsM ^ 2 by ring,
    show ‖B⁻¹‖ * ((1 / D + M_B * epsM ^ 2 / (D * Dq)) * (epsM * L_b)) =
      (epsM * ‖B⁻¹‖ / D) * L_b + ‖B⁻¹‖ * ((M_B * epsM ^ 2 / (D * Dq)) * (epsM * L_b)) by ring,
    show ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (C_BF / Dq + ((c_s + 3) * M_B) / (D * Dq)) *
        (‖x‖ + ‖y_hat‖) * epsM ^ 2 =
      ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (C_BF / Dq) * (‖x‖ + ‖y_hat‖) * epsM ^ 2 +
        ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (((c_s + 3) * M_B) / (D * Dq)) *
          (‖x‖ + ‖y_hat‖) * epsM ^ 2 by ring]

/-- First-order SM forward error bound in `‖x‖` and `‖y_hat‖` (`SM-abs-ferr-exact:eq`) with
explicit $O(\varepsilon_M^2)$ remainder. -/
theorem sm_forward_error_x_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ +
        smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ +
        smQuadC_b n c_s epsM A u v * (‖x‖ + ‖y_hat‖) * epsM ^ 2 ∧
      ‖x_hat - x‖ ≤ smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * (‖x‖ + ‖y_hat‖) +
        smQuadC_b n c_s epsM A u v * (‖x‖ + ‖y_hat‖) * epsM ^ 2 := by
  dsimp only
  have hbq := sm_forward_error_b_quad hB hx hc_s heps0 heps2 hn_eps2 hβ hsm hsmall
  dsimp only at hbq
  set B := rankOnePerturbed A u v
  set C_b := smQuadC_b n c_s epsM A u v
  set D := 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber
  have hM_nn : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hDq_pos : 0 < 1 - (epsM * smTildeC1 n c_s A u v * B.l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2) := sub_pos.mpr hsmall
  have hD_pos : 0 < D := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    dsimp only [D]; linarith only [hDq_pos, this]
  have hb_le : ‖b‖ ≤ ‖B‖ * ‖x‖ := by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hT2 := smTildeC2_mul_norm c_s hB
  have hFy_le : ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖ ≤
      smTildeC2 n c_s A u v * ‖B‖ * ‖y_hat‖ := by
    rw [hT2]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y_hat)
    have hA : (2 * c_s + 1) * ‖A‖ ≤ (2 * (n : ℝ) + 2 * c_s + 3) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hn_nn]) (norm_nonneg A)
    have huv : (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖) ≤
        (2 * (n : ℝ) + 2 * c_s + 3) * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc_s]) (by positivity)
    linarith only [hA, huv]
  have hlin_le : c_s * ‖b‖ + ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ‖y_hat‖ +
      smTildeC1 n c_s A u v * ‖B‖ * ‖x‖ ≤
      (c_s + smTildeC1 n c_s A u v) * ‖B‖ * ‖x‖ + smTildeC2 n c_s A u v * ‖B‖ * ‖y_hat‖ := by
    have h1 := mul_le_mul_of_nonneg_left hb_le hc_s
    linarith only [h1, hFy_le]
  have hm := mul_le_mul_of_nonneg_left hlin_le
    (div_nonneg (mul_nonneg heps0 (norm_nonneg B⁻¹)) hD_pos.le)
  have hlin_eq : (epsM * ‖B⁻¹‖ / D) *
      ((c_s + smTildeC1 n c_s A u v) * ‖B‖ * ‖x‖ + smTildeC2 n c_s A u v * ‖B‖ * ‖y_hat‖) =
      smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ +
        smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ := by
    dsimp only [B, D]; rw [smCheckC1_def, smCheckC2_def, Matrix.l2CondNumber_def]; ring
  have hb1 : ‖x_hat - x‖ ≤ smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ +
      smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ +
      C_b * (‖x‖ + ‖y_hat‖) * epsM ^ 2 :=
    hbq.trans (add_le_add (hm.trans_eq hlin_eq) (le_refl _))
  have hlt := smCheckC1_lt_smCheckC2 hc_s hB hD_pos
  have hκ_nn := Matrix.l2CondNumber_nonneg B
  have hcomb : smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ ≤
      smCheckC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le heps0) hκ_nn) (norm_nonneg x)
  exact ⟨hb1, by linarith only [hb1, hcomb]⟩

/-- First-order SM forward error bound in `‖x_hat‖ + ‖y_hat‖` (`eq:SM_FerrBnd`) with explicit
$O(\varepsilon_M^2)$ remainder under the quadratic-adjusted smallness condition. -/
theorem sm_forward_error_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat x : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM)
    (hsmall : epsM * smTildeC1 n c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (h2q : smCheckC1 n c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      smQuadC_b n c_s epsM A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ smConstC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ +
        smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ +
        smQuadC_3 n c_s epsM A u v * (‖x_hat‖ + ‖y_hat‖) * epsM ^ 2 ∧
      ‖x_hat - x‖ ≤ smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * (‖x_hat‖ + ‖y_hat‖) +
        smQuadC_3 n c_s epsM A u v * (‖x_hat‖ + ‖y_hat‖) * epsM ^ 2 := by
  dsimp only
  have hx1 := (sm_forward_error_x_quad hB hx hc_s heps0 heps2 hn_eps2 hβ hsm hsmall).1
  set B := rankOnePerturbed A u v
  set C_b := smQuadC_b n c_s epsM A u v
  have hM_nn : 0 ≤ smQuadM_B n c_s A u v := smQuadM_B_nonneg hc_s A u v
  have hDq_pos : 0 < 1 - (epsM * smTildeC1 n c_s A u v * B.l2CondNumber +
      smQuadM_B n c_s A u v * epsM ^ 2) := sub_pos.mpr hsmall
  have hD_pos : 0 < 1 - epsM * smTildeC1 n c_s A u v * B.l2CondNumber := by
    have : 0 ≤ smQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hDq_pos, this]
  have hCb_nn : 0 ≤ C_b := smQuadC_b_nonneg hc_s A u v hsmall
  have hres : ‖x_hat - x‖ ≤ smConstC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ +
      smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖y_hat‖ +
      smQuadC_3 n c_s epsM A u v * (‖x_hat‖ + ‖y_hat‖) * epsM ^ 2 := by
    rw [smQuadC_3_def]; dsimp only
    exact sm_xhat_quad_from_x hB hc_s heps0 heps2 hCb_nn hD_pos h2q hx1
  have hD2_pos : 0 < 1 - smCheckC1 n c_s epsM A u v * epsM * B.l2CondNumber := by
    have : 0 ≤ C_b * epsM ^ 2 := by positivity
    linarith only [h2q, this]
  have hden2 : 0 < 1 - epsM * (2 * smTildeC1 n c_s A u v + c_s) * B.l2CondNumber := by
    have hid := one_sub_smCheckC1_mul_eq n c_s epsM A u v hD_pos.ne'
    dsimp only at hid; rw [hid] at hD2_pos
    exact (div_pos_iff_of_pos_right hD_pos).mp hD2_pos
  have hlt := smConstC1_lt_smConstC2 hc_s hB hden2
  have hcomb : smConstC1 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ ≤
      smConstC2 n c_s epsM A u v * epsM * B.l2CondNumber * ‖x_hat‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le heps0)
      (Matrix.l2CondNumber_nonneg B)) (norm_nonneg x_hat)
  exact ⟨hres, by linarith only [hres, hcomb]⟩

private lemma eventually_sm_quad_domain (n : ℕ) {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    let B := rankOnePerturbed A u v
    let C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
    let M_B := smQuadM_B n c_s A u v
    let C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
    ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ ε ∧ ε ≤ 1 / 2 ∧ (n : ℝ) * ε ≤ 1 / 2 ∧
      2 * c_s * ε * A.l2CondNumber ≤ 1 / 2 ∧
      ε * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * ε ^ 2 ≤ 1 / 2 ∧
      smCheckC1 n c_s ε A u v * ε * B.l2CondNumber + C2_hi * ε ^ 2 ≤ 1 / 2 := by
  set B := rankOnePerturbed A u v
  set C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
  set M_B := smQuadM_B n c_s A u v
  set C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
  set p1 := smTildeC1 n c_s A u v * B.l2CondNumber
  set q1 := 2 * (c_s + smTildeC1 n c_s A u v) * B.l2CondNumber
  have hp_nn : 0 ≤ p1 := mul_nonneg (smTildeC1_nonneg hc_s A u v) (Matrix.l2CondNumber_nonneg B)
  have hM_nn : 0 ≤ M_B := smQuadM_B_nonneg hc_s A u v
  have hC2_nn : 0 ≤ C2_hi := by dsimp only [C2_hi, C_BF]; positivity
  have hq_nn : 0 ≤ q1 := by
    have := smTildeC1_nonneg hc_s A u v; have := Matrix.l2CondNumber_nonneg B
    dsimp only [q1]; positivity
  have hκA_nn : 0 ≤ A.l2CondNumber := Matrix.l2CondNumber_nonneg A
  let K : ℝ := 2 + 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber + 2 * p1 + 2 * M_B + 2 * q1 + 2 * C2_hi
  have hK_ge : 2 ≤ K := by
    have : 0 ≤ 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber + 2 * p1 + 2 * M_B + 2 * q1 + 2 * C2_hi := by
      positivity
    dsimp only [K]; linarith only [this]
  filter_upwards [mem_nhdsWithin_Ico_zero (by positivity : 0 < 1 / K)] with ε ⟨h0, hlt⟩
  have hεK : K * ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlt.le
  have heps2 : ε ≤ 1 / 2 := by
    have : 2 * ε ≤ K * ε := mul_le_mul_of_nonneg_right hK_ge h0
    linarith only [this, hεK]
  have hn_half : (n : ℝ) * ε ≤ 1 / 2 := by
    have : 2 * (n : ℝ) ≤ K := by
      have : 0 ≤ 2 + 4 * c_s * A.l2CondNumber + 2 * p1 + 2 * M_B + 2 * q1 + 2 * C2_hi := by
        positivity
      dsimp only [K]; linarith only [this]
    nlinarith only [this, h0, hεK]
  have hcondA : 2 * c_s * ε * A.l2CondNumber ≤ 1 / 2 := by
    have : 4 * c_s * A.l2CondNumber ≤ K := by
      have : 0 ≤ 2 + 2 * (n : ℝ) + 2 * p1 + 2 * M_B + 2 * q1 + 2 * C2_hi := by positivity
      dsimp only [K]; linarith only [this]
    nlinarith only [this, h0, hεK]
  have hε1 : ε ≤ 1 := by linarith only [heps2]
  have hsq : ε ^ 2 ≤ ε := by nlinarith only [h0, hε1]
  have hpq : ε * p1 + M_B * ε ^ 2 ≤ 1 / 2 := by
    have h1 : 2 * p1 + 2 * M_B ≤ K := by
      have : 0 ≤ 2 + 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber + 2 * q1 + 2 * C2_hi := by positivity
      dsimp only [K]; linarith only [this]
    have h2 : M_B * ε ^ 2 ≤ M_B * ε := mul_le_mul_of_nonneg_left hsq hM_nn
    nlinarith only [h1, h2, h0, hεK]
  have hchk : smCheckC1 n c_s ε A u v * ε * B.l2CondNumber + C2_hi * ε ^ 2 ≤ 1 / 2 := by
    have hden : 1 / 2 ≤ 1 - ε * smTildeC1 n c_s A u v * B.l2CondNumber := by
      have : 0 ≤ M_B * ε ^ 2 := mul_nonneg hM_nn (sq_nonneg ε)
      dsimp only [p1] at hpq; linarith only [hpq, this]
    have hnum_nn : 0 ≤ c_s + smTildeC1 n c_s A u v := add_nonneg hc_s (smTildeC1_nonneg hc_s A u v)
    have hchk_le : smCheckC1 n c_s ε A u v ≤ 2 * (c_s + smTildeC1 n c_s A u v) := by
      rw [smCheckC1_def]
      exact (div_le_div_of_nonneg_left hnum_nn (by norm_num : (0 : ℝ) < 1 / 2) hden).trans_eq
        (by ring)
    have hmul : smCheckC1 n c_s ε A u v * ε * B.l2CondNumber ≤ q1 * ε := by
      have hm := mul_le_mul_of_nonneg_right hchk_le (mul_nonneg h0 (Matrix.l2CondNumber_nonneg B))
      have h1 : q1 * ε = 2 * (c_s + smTildeC1 n c_s A u v) * (ε * B.l2CondNumber) := by
        dsimp only [q1]; ring
      have h2 : smCheckC1 n c_s ε A u v * ε * B.l2CondNumber =
          smCheckC1 n c_s ε A u v * (ε * B.l2CondNumber) := by ring
      linarith only [hm, h1, h2]
    have hqK : 2 * q1 + 2 * C2_hi ≤ K := by
      have : 0 ≤ 2 + 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber + 2 * p1 + 2 * M_B := by positivity
      dsimp only [K]; linarith only [this]
    have hC2e : C2_hi * ε ^ 2 ≤ C2_hi * ε := mul_le_mul_of_nonneg_left hsq hC2_nn
    nlinarith only [hmul, hqK, hC2e, h0, hεK]
  exact ⟨h0, heps2, hn_half, hcondA, by simpa [p1, mul_assoc] using hpq, hchk⟩

private lemma isBigO_max_zero_sub_of_eventually (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (h : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), f ε ≤ C * ε ^ 2) :
    (fun ε ↦ max 0 (f ε)) =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [h] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_nonneg (sq_nonneg ε)]
  exact max_le (mul_nonneg hC (sq_nonneg ε)) hε

private lemma sm_forward_error_isBigO_step [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b x y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) {c_s ε α_hat β_hat θ_hat : ℝ}
    (hc_s : 0 ≤ c_s) (h0 : 0 ≤ ε) (heps2 : ε ≤ 1 / 2) (hn_half : (n : ℝ) * ε ≤ 1 / 2)
    (hcondA : 2 * c_s * ε * A.l2CondNumber ≤ 1 / 2)
    (hpq :
      let B := rankOnePerturbed A u v
      ε * smTildeC1 n c_s A u v * B.l2CondNumber + smQuadM_B n c_s A u v * ε ^ 2 ≤ 1 / 2)
    (hchk :
      let B := rankOnePerturbed A u v
      let C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
      let M_B := smQuadM_B n c_s A u v
      let C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
      smCheckC1 n c_s ε A u v * ε * B.l2CondNumber + C2_hi * ε ^ 2 ≤ 1 / 2)
    (hβ : β_hat ≠ 0) (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s ε) :
    let B := rankOnePerturbed A u v
    let C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
    let M_B := smQuadM_B n c_s A u v
    let C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
    let C3_hi := 2 * C2_hi +
      4 * (C2_hi * ((1 / 2 : ℝ) * B.l2CondNumber * (2 * smTildeC2 n c_s A u v)))
    let My := (2 + c_s) * ‖A⁻¹‖ * ‖b‖
    let Mx := ‖x‖ + ((2 * smTildeC2 n c_s A u v) * (1 / 2 : ℝ) * B.l2CondNumber * (‖x‖ + My) +
      C2_hi * (‖x‖ + My) * (1 / 4 : ℝ))
    ‖x_hat - x‖ - (smCheckC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
        smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat‖) ≤ C2_hi * (‖x‖ + My) * ε ^ 2 ∧
      ‖x_hat - x‖ - smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x‖ + ‖y_hat‖) ≤
        C2_hi * (‖x‖ + My) * ε ^ 2 ∧
      ‖x_hat - x‖ - (smConstC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat‖ +
        smConstC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat‖) ≤ C3_hi * (Mx + My) * ε ^ 2 ∧
      ‖x_hat - x‖ - smConstC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x_hat‖ + ‖y_hat‖) ≤
        C3_hi * (Mx + My) * ε ^ 2 := by
  dsimp only
  set B := rankOnePerturbed A u v
  set C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
  set M_B := smQuadM_B n c_s A u v
  set C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
  set C_chk2_hi := 2 * smTildeC2 n c_s A u v
  set C3_hi := 2 * C2_hi + 4 * (C2_hi * ((1 / 2 : ℝ) * B.l2CondNumber * C_chk2_hi))
  set My := (2 + c_s) * ‖A⁻¹‖ * ‖b‖
  set Mx := ‖x‖ + (C_chk2_hi * (1 / 2 : ℝ) * B.l2CondNumber * (‖x‖ + My) +
    C2_hi * (‖x‖ + My) * (1 / 4 : ℝ))
  have hκ_nn := Matrix.l2CondNumber_nonneg B
  have hCBF_nn : 0 ≤ C_BF := by dsimp only [C_BF]; positivity
  have hMB_nn : 0 ≤ M_B := smQuadM_B_nonneg hc_s A u v
  have hC2_nn : 0 ≤ C2_hi := by dsimp only [C2_hi]; positivity
  have hChk2_nn : 0 ≤ C_chk2_hi := mul_nonneg (by norm_num) (smTildeC2_nonneg hc_s A u v)
  have hC3_nn : 0 ≤ C3_hi := by dsimp only [C3_hi]; positivity
  have hy_bs : IsNormwiseBackwardStableSolve A b y_hat c_s ε := by
    rw [isSMFloatOutput_iff] at hsm; exact hsm.1
  have hy_le : ‖y_hat‖ ≤ My := by
    have hy1 := norm_le_of_isNormwiseBackwardStableSolve hA (by linarith only [hcondA]) hy_bs
    have hdenA : 1 / 2 ≤ 1 - c_s * ε * A.l2CondNumber := by linarith only [hcondA]
    have hy2 := hy1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
      hdenA)
    have hnum : 2 * ((1 + c_s * ε) * ‖A⁻¹‖ * ‖b‖) ≤ My := by
      have h1 : c_s * ε ≤ c_s * (1 / 2) := mul_le_mul_of_nonneg_left heps2 hc_s
      have h2 : 2 * (1 + c_s * ε) ≤ 2 + c_s := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖A⁻¹‖ * ‖b‖)
      dsimp only [My]; linarith only [h3]
    linarith only [hy2, hnum]
  have hsmall : ε * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * ε ^ 2 < 1 := by
    dsimp only [B] at hpq ⊢; linarith only [hpq]
  obtain ⟨hx_a, hx_b⟩ := sm_forward_error_x_quad hB hx hc_s h0 heps2 hn_half hβ hsm hsmall
  set D := 1 - ε * smTildeC1 n c_s A u v * B.l2CondNumber
  set Dq := 1 - (ε * smTildeC1 n c_s A u v * B.l2CondNumber + M_B * ε ^ 2)
  set C_b := smQuadC_b n c_s ε A u v
  have hDq_ge : 1 / 2 ≤ Dq := by dsimp only [Dq]; linarith only [hpq]
  have hD_ge : 1 / 2 ≤ D := by
    have : 0 ≤ M_B * ε ^ 2 := mul_nonneg hMB_nn (sq_nonneg ε)
    dsimp only [D, Dq] at hDq_ge ⊢; linarith only [hDq_ge, this]
  have hCb_le : C_b ≤ C2_hi := by
    have h1 : C_BF / Dq ≤ 2 * C_BF :=
      (div_le_div_of_nonneg_left hCBF_nn (by norm_num : (0 : ℝ) < 1 / 2) hDq_ge).trans_eq (by ring)
    have h2' : ((c_s + 3) * M_B) / (D * Dq) ≤ 4 * ((c_s + 3) * M_B) := by
      have hdd : 1 / 4 ≤ D * Dq := by nlinarith only [hD_ge, hDq_ge]
      exact (div_le_div_of_nonneg_left (mul_nonneg (by linarith only [hc_s]) hMB_nn)
        (by norm_num : (0 : ℝ) < 1 / 4) hdd).trans_eq (by ring)
    dsimp only [C_b, C2_hi]
    rw [smQuadC_b_def]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2')
      (mul_nonneg (norm_nonneg _) (by positivity))
  have hCb_nn : 0 ≤ C_b := smQuadC_b_nonneg hc_s A u v hsmall
  have h2q : smCheckC1 n c_s ε A u v * ε * B.l2CondNumber + C_b * ε ^ 2 < 1 := by
    have hm := mul_le_mul_of_nonneg_right hCb_le (sq_nonneg ε)
    linarith only [hchk, hm]
  have hD_pos : 0 < D := by linarith only [hD_ge]
  have hxh_a := sm_xhat_quad_from_x hB hc_s h0 heps2 hCb_nn hD_pos h2q hx_a
  have hD2_pos : 0 < 1 - smCheckC1 n c_s ε A u v * ε * B.l2CondNumber := by
    have : 0 ≤ C_b * ε ^ 2 := mul_nonneg hCb_nn (sq_nonneg ε)
    linarith only [h2q, this]
  have hden2 : 0 < 1 - ε * (2 * smTildeC1 n c_s A u v + c_s) * B.l2CondNumber := by
    have hid := one_sub_smCheckC1_mul_eq n c_s ε A u v hD_pos.ne'
    dsimp only at hid; rw [hid] at hD2_pos
    exact (div_pos_iff_of_pos_right hD_pos).mp hD2_pos
  have hlt := smConstC1_lt_smConstC2 hc_s hB hden2
  have hcomb : smConstC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat‖ ≤
      smConstC2 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le h0) hκ_nn) (norm_nonneg x_hat)
  set D2 := 1 - smCheckC1 n c_s ε A u v * ε * B.l2CondNumber
  set D2q := 1 - (smCheckC1 n c_s ε A u v * ε * B.l2CondNumber + C_b * ε ^ 2)
  set C_3 := C_b / D2q +
    (C_b * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s ε A u v)) / (D2 * D2q)
  have hlin_xh : smConstC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat‖ +
      smConstC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat‖ ≤
      smConstC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x_hat‖ + ‖y_hat‖) := by
    linarith only [hcomb]
  have hxh_b : ‖x_hat - x‖ ≤
      smConstC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x_hat‖ + ‖y_hat‖) +
        C_3 * (‖x_hat‖ + ‖y_hat‖) * ε ^ 2 :=
    hxh_a.trans (add_le_add hlin_xh (le_refl _))
  have hchk2_le : smCheckC2 n c_s ε A u v ≤ C_chk2_hi := by
    rw [smCheckC2_def]
    exact (div_le_div_of_nonneg_left (smTildeC2_nonneg hc_s A u v)
      (by norm_num : (0 : ℝ) < 1 / 2) hD_ge).trans_eq (by dsimp only [C_chk2_hi]; ring)
  have hD2_ge : 1 / 2 ≤ D2 := by
    have : 0 ≤ C2_hi * ε ^ 2 := mul_nonneg hC2_nn (sq_nonneg ε)
    dsimp only [D2]; linarith only [hchk, this]
  have hD2q_ge : 1 / 2 ≤ D2q := by
    have hm := mul_le_mul_of_nonneg_right hCb_le (sq_nonneg ε)
    dsimp only [D2q]; linarith only [hchk, hm]
  have hC3_le : C_3 ≤ C3_hi := by
    have h1 : C_b / D2q ≤ 2 * C2_hi :=
      (div_le_div₀ hC2_nn hCb_le (by norm_num : (0 : ℝ) < 1 / 2) hD2q_ge).trans_eq (by ring)
    have h2' : (C_b * ((1 / 2 : ℝ) * B.l2CondNumber * smCheckC2 n c_s ε A u v)) / (D2 * D2q) ≤
        4 * (C2_hi * ((1 / 2 : ℝ) * B.l2CondNumber * C_chk2_hi)) := by
      have hdd : 1 / 4 ≤ D2 * D2q := by nlinarith only [hD2_ge, hD2q_ge]
      have hhalf_κ : 0 ≤ (1 / 2 : ℝ) * B.l2CondNumber := by positivity
      have hnum := mul_le_mul hCb_le
        (mul_le_mul_of_nonneg_left hchk2_le hhalf_κ)
        (mul_nonneg hhalf_κ (smCheckC2_nonneg hc_s (by linarith only [hD_ge]))) hC2_nn
      refine (div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 4) hdd).trans_eq ?_
      ring
    dsimp only [C_3, C3_hi]; linarith only [h1, h2']
  have hxy : ‖x‖ + ‖y_hat‖ ≤ ‖x‖ + My := add_le_add (le_refl ‖x‖) hy_le
  have hx_le : ‖x_hat‖ ≤ Mx := by
    have htri : ‖x_hat‖ ≤ ‖x‖ + ‖x_hat - x‖ := by
      have := norm_add_le x (x_hat - x)
      rwa [show x + (x_hat - x) = x_hat by abel] at this
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul hchk2_le heps2 h0 hChk2_nn) hκ_nn) hxy (by positivity) (by positivity)
    have h2 := mul_le_mul (mul_le_mul hCb_le hxy (by positivity) hC2_nn)
      (show ε ^ 2 ≤ 1 / 4 by nlinarith only [h0, heps2]) (sq_nonneg ε) (by positivity)
    dsimp only [Mx]
    linarith only [htri, hx_b, h1, h2]
  have hrem_x_sq : C_b * (‖x‖ + ‖y_hat‖) * ε ^ 2 ≤ C2_hi * (‖x‖ + My) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hCb_le hxy (by positivity) hC2_nn) (sq_nonneg ε)
  have hrem_xh_sq : C_3 * (‖x_hat‖ + ‖y_hat‖) * ε ^ 2 ≤ C3_hi * (Mx + My) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hC3_le (add_le_add hx_le hy_le) (by positivity) hC3_nn) (sq_nonneg ε)
  exact ⟨sub_le_iff_le_add'.mpr (hx_a.trans (add_le_add (le_refl _) hrem_x_sq)),
    sub_le_iff_le_add'.mpr (hx_b.trans (add_le_add (le_refl _) hrem_x_sq)),
    sub_le_iff_le_add'.mpr (hxh_a.trans (add_le_add (le_refl _) hrem_xh_sq)),
    sub_le_iff_le_add'.mpr (hxh_b.trans (add_le_add (le_refl _) hrem_xh_sq))⟩

/-- Asymptotic $O(\varepsilon^2)$ forward error bounds (`SM-abs-ferr-exact:eq` and `eq:SM_FerrBnd`,
`thm:SM_FerrBnd`): for nonsingular $A$ and $B = A + u v^T$, the excesses of `‖x_hat ε - x‖` above
the paper's first-order bounds are $O(\varepsilon^2)$ as $\varepsilon \to 0^+$. -/
theorem sm_forward_error_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
      (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    let B := rankOnePerturbed A u v
    (fun ε ↦ max 0 (‖x_hat ε - x‖ -
      (smCheckC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
        smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat ε‖))) =O[𝓝[≥] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ max 0 (‖x_hat ε - x‖ -
        smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x‖ + ‖y_hat ε‖))) =O[𝓝[≥] (0 : ℝ)]
          (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ max 0 (‖x_hat ε - x‖ -
        (smConstC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat ε‖ +
          smConstC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat ε‖))) =O[𝓝[≥] (0 : ℝ)]
          (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ max 0 (‖x_hat ε - x‖ -
        smConstC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x_hat ε‖ + ‖y_hat ε‖))) =O[𝓝[≥] (0 : ℝ)]
          (fun ε ↦ ε ^ 2) := by
  dsimp only
  set B := rankOnePerturbed A u v
  set C_BF := 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)
  set M_B := smQuadM_B n c_s A u v
  set C2_hi := ‖B⁻¹‖ * (‖A‖ + ‖u‖ * ‖v‖) * (2 * C_BF + 4 * ((c_s + 3) * M_B))
  set C3_hi := 2 * C2_hi +
    4 * (C2_hi * ((1 / 2 : ℝ) * B.l2CondNumber * (2 * smTildeC2 n c_s A u v)))
  set My := (2 + c_s) * ‖A⁻¹‖ * ‖b‖
  set Mx := ‖x‖ + ((2 * smTildeC2 n c_s A u v) * (1 / 2 : ℝ) * B.l2CondNumber * (‖x‖ + My) +
    C2_hi * (‖x‖ + My) * (1 / 4 : ℝ))
  have hκ_nn := Matrix.l2CondNumber_nonneg B
  have hT2_nn := smTildeC2_nonneg hc_s A u v
  have hMB_nn := smQuadM_B_nonneg hc_s A u v
  have hC2_nn : 0 ≤ C2_hi := by dsimp only [C2_hi, C_BF]; positivity
  have hC3_nn : 0 ≤ C3_hi := by dsimp only [C3_hi]; positivity
  have hMy_nn : 0 ≤ My := by dsimp only [My]; positivity
  have hMx_nn : 0 ≤ Mx := by dsimp only [Mx]; positivity
  have hev : ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
      ‖x_hat ε - x‖ - (smCheckC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
        smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat ε‖) ≤
        C2_hi * (‖x‖ + My) * ε ^ 2 ∧
      ‖x_hat ε - x‖ - smCheckC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x‖ + ‖y_hat ε‖) ≤
        C2_hi * (‖x‖ + My) * ε ^ 2 ∧
      ‖x_hat ε - x‖ - (smConstC1 n c_s ε A u v * ε * B.l2CondNumber * ‖x_hat ε‖ +
        smConstC2 n c_s ε A u v * ε * B.l2CondNumber * ‖y_hat ε‖) ≤
        C3_hi * (Mx + My) * ε ^ 2 ∧
      ‖x_hat ε - x‖ - smConstC2 n c_s ε A u v * ε * B.l2CondNumber * (‖x_hat ε‖ + ‖y_hat ε‖) ≤
        C3_hi * (Mx + My) * ε ^ 2 := by
    filter_upwards [eventually_sm_quad_domain n hc_s A u v, hβ, hsm] with
      ε ⟨h0, heps2, hn_half, hcondA, hpq, hchk⟩ hβε hsme
    exact sm_forward_error_isBigO_step hA hB hx hc_s h0 heps2 hn_half hcondA hpq hchk hβε hsme
  exact ⟨isBigO_max_zero_sub_of_eventually (C2_hi * (‖x‖ + My)) (by positivity) _
      (hev.mono fun _ h ↦ h.1),
    isBigO_max_zero_sub_of_eventually (C2_hi * (‖x‖ + My)) (by positivity) _
      (hev.mono fun _ h ↦ h.2.1),
    isBigO_max_zero_sub_of_eventually (C3_hi * (Mx + My)) (by positivity) _
      (hev.mono fun _ h ↦ h.2.2.1),
    isBigO_max_zero_sub_of_eventually (C3_hi * (Mx + My)) (by positivity) _
      (hev.mono fun _ h ↦ h.2.2.2)⟩

end Theorem24Quad

end Papers.arxiv_2609_12266
