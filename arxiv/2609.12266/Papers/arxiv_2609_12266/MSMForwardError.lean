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
public import Papers.arxiv_2609_12266.MSMBackwardError

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Absolute Forward Error Bounds for Modified Sherman–Morrison (MSM)

Formalizes the absolute forward error bounds of Section 4.2 (`Theorem 4.3`, `thm:MSM_FerrBnd`,
`eq:MSM_FerrBnd2`, `eq:MSM_FerrBnd`) from `arXiv:2609.12266`:

- **Constants**: `msmTildeC3`, `msmTildeC4`, `msmTildeC5`, `msmConstC3`, `msmConstC4`,
  `msmConstC5`, `msmConstC6`, `msmConstC6Repaired`, `msmQuadM_B`, `msmQuadC_b`, `msmQuadC_2`,
  `msmQuadC_3`.
- **Theorem 4.3 (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd2`, `eq:MSM_FerrBnd`)**: exact non-asymptotic
  bounds (`msm_forward_error_exact_sharp`, `msm_forward_error_xhat_exact_sharp`,
  `msm_forward_error_exact`), explicit quadratic remainder bounds (`msm_forward_error_b_quad`,
  `msm_forward_error_quad_bound2`, `msm_forward_error_quad_bound`), and `IsBigO` forms
  (`msm_forward_error_isBigO`, `msm_forward_error_isBigO_of_bounded`).

Computable relative forward error bounds, `Corollary 4.4`, and Section 4.3 MSM growth-factor
criteria are formalized in `Papers.arxiv_2609_12266.MSMStability`; joint non-vacuity and
compiling errata counterexamples are formalized in `Papers.arxiv_2609_12266.ExamplesErrata`.

## Main declarations

- `Papers.arxiv_2609_12266.msmTildeC3`, `Papers.arxiv_2609_12266.msmTildeC4`,
  `Papers.arxiv_2609_12266.msmTildeC5`, `Papers.arxiv_2609_12266.msmConstC3`,
  `Papers.arxiv_2609_12266.msmConstC4`, `Papers.arxiv_2609_12266.msmConstC5`,
  `Papers.arxiv_2609_12266.msmConstC6`, `Papers.arxiv_2609_12266.msmConstC6Repaired`,
  `Papers.arxiv_2609_12266.msmQuadM_B`, `Papers.arxiv_2609_12266.msmQuadC_b`,
  `Papers.arxiv_2609_12266.msmQuadC_2`, `Papers.arxiv_2609_12266.msmQuadC_3`
- `Papers.arxiv_2609_12266.msm_forward_error_exact_sharp`,
  `Papers.arxiv_2609_12266.msm_forward_error_xhat_exact_sharp`,
  `Papers.arxiv_2609_12266.msm_forward_error_exact`,
  `Papers.arxiv_2609_12266.msm_forward_error_b_quad`,
  `Papers.arxiv_2609_12266.msm_forward_error_quad_bound2`,
  `Papers.arxiv_2609_12266.msm_forward_error_quad_bound`,
  `Papers.arxiv_2609_12266.msm_forward_error_isBigO`,
  `Papers.arxiv_2609_12266.msm_forward_error_isBigO_of_bounded`

## Source correspondence

- `MSM.tex`: Section 4.2 (`thm:MSM_FerrBnd`,
  `abs-for-err-msm-temp:eq`, `eq:MSM_FerrBnd2`, `eq:MSM_FerrBnd`).

## Formalization Notes

- `eq:MSM_FerrBnd` omits `msmConstC3 * epsM * B.l2CondNumber < 1` (see
  `Papers.arxiv_2609_12266.erratum_thm43_missing_c3_smallness`).
- `thm:MSM_FerrBnd` drops $O(\varepsilon_M^2)$ terms (`erratum_lemmaA1_second_order`).
- `msmConstC6Repaired` anticipates the repair of `Corollary 4.4` (`erratum_cor44_c5_gt_c6`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2609_12266

open scoped Matrix.Norms.L2Operator

/-! ### MSM forward-error amplification constants (`MSM.tex` L1751, L1901) -/

section Constants
variable {n : ℕ}

/-- Amplification constant
$\widetilde{c}_3 = (n + c_s + 3) (\|A\| + \|u\|\|v\|) / \|A + u v^T\|$. -/
noncomputable def msmTildeC3 (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) + c_s + 3) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖)

/-- Definitional expansion of `msmTildeC3`. -/
theorem msmTildeC3_def (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    msmTildeC3 c_s A u v =
      ((n : ℝ) + c_s + 3) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖) := by rfl

/-- Amplification constant $\widetilde{c}_4 = (2n + 2c_s + 4)(\|A\| + \|u\|\|v\|)/\|A + u v^T\|$. -/
noncomputable def msmTildeC4 (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * (n : ℝ) + 2 * c_s + 4) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖)

/-- Definitional expansion of `msmTildeC4`. -/
theorem msmTildeC4_def (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    msmTildeC4 c_s A u v =
      (2 * (n : ℝ) + 2 * c_s + 4) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖) := by rfl

/-- Amplification constant $\widetilde{c}_5 = c_s \|u\| / \|A + u v^T\|$. -/
noncomputable def msmTildeC5 (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c_s * ‖u‖) / ‖rankOnePerturbed A u v‖

/-- Definitional expansion of `msmTildeC5`. -/
theorem msmTildeC5_def (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    msmTildeC5 c_s A u v = (c_s * ‖u‖) / ‖rankOnePerturbed A u v‖ := by rfl

/-- Forward error constant $c_3 = (1 + c_s + \widetilde{c}_3) / (1 - \varepsilon_M \widetilde{c}_3
\kappa(A + u v^T))$. -/
noncomputable def msmConstC3 (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + c_s + msmTildeC3 c_s A u v) /
    (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `msmConstC3`. -/
theorem msmConstC3_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmConstC3 c_s epsM A u v = (1 + c_s + msmTildeC3 c_s A u v) /
      (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Forward error constant $c_4 = \widetilde{c}_4 / (1 - \varepsilon_M \widetilde{c}_3
\kappa(A + u v^T))$. -/
noncomputable def msmConstC4 (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  msmTildeC4 c_s A u v /
    (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `msmConstC4`. -/
theorem msmConstC4_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmConstC4 c_s epsM A u v = msmTildeC4 c_s A u v /
      (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Forward error constant $c_5 = \widetilde{c}_5 / (1 - \varepsilon_M \widetilde{c}_3
\kappa(A + u v^T))$. -/
noncomputable def msmConstC5 (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  msmTildeC5 c_s A u v /
    (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `msmConstC5`. -/
theorem msmConstC5_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmConstC5 c_s epsM A u v = msmTildeC5 c_s A u v /
      (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Corollary 4.4 constant $c_6 = (1 + c_s + \widetilde{c}_4) / (1 - \varepsilon_M \widetilde{c}_3
\kappa(A + u v^T))$. -/
noncomputable def msmConstC6 (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + c_s + msmTildeC4 c_s A u v) /
    (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `msmConstC6`. -/
theorem msmConstC6_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmConstC6 c_s epsM A u v = (1 + c_s + msmTildeC4 c_s A u v) /
      (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

/-- Repaired Corollary 4.4 constant $c_6^{\mathrm{rep}} = (1 + c_s + \max(\widetilde{c}_4,
\widetilde{c}_5)) / (1 - \varepsilon_M \widetilde{c}_3 \kappa(A + u v^T))$. -/
noncomputable def msmConstC6Repaired (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + c_s + max (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)) /
    (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber)

/-- Definitional expansion of `msmConstC6Repaired`. -/
theorem msmConstC6Repaired_def (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmConstC6Repaired c_s epsM A u v =
      (1 + c_s + max (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)) /
        (1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) := by rfl

section ConstantProps
variable {c_s epsM : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {u v : EuclideanSpace ℝ (Fin n)}

/-- Nonnegativity of `msmTildeC3` for `0 ≤ c_s`. -/
theorem msmTildeC3_nonneg (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ msmTildeC3 c_s A u v := by
  rw [msmTildeC3_def]; positivity

/-- Nonnegativity of `msmTildeC4` for `0 ≤ c_s`. -/
theorem msmTildeC4_nonneg (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ msmTildeC4 c_s A u v := by
  rw [msmTildeC4_def]; positivity

/-- Nonnegativity of `msmTildeC5` for `0 ≤ c_s`. -/
theorem msmTildeC5_nonneg (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ msmTildeC5 c_s A u v := by
  rw [msmTildeC5_def]; positivity

/-- `msmTildeC3 ≤ msmTildeC4` whenever `0 ≤ c_s`. -/
theorem msmTildeC3_le_msmTildeC4 (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : msmTildeC3 c_s A u v ≤ msmTildeC4 c_s A u v := by
  rw [msmTildeC3_def, msmTildeC4_def]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

/-- Nonnegativity of `msmConstC3` for `0 ≤ c_s` and nonnegative denominator. -/
theorem msmConstC3_nonneg (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ msmConstC3 c_s epsM A u v :=
  div_nonneg (add_nonneg (by linarith) (msmTildeC3_nonneg hc_s A u v)) hden

/-- Nonnegativity of `msmConstC4` for `0 ≤ c_s` and nonnegative denominator. -/
theorem msmConstC4_nonneg (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ msmConstC4 c_s epsM A u v := div_nonneg (msmTildeC4_nonneg hc_s A u v) hden

/-- Nonnegativity of `msmConstC5` for `0 ≤ c_s` and nonnegative denominator. -/
theorem msmConstC5_nonneg (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ msmConstC5 c_s epsM A u v := div_nonneg (msmTildeC5_nonneg hc_s A u v) hden

/-- `msmConstC3 ≤ msmConstC6` whenever `0 ≤ c_s` and the denominator is nonnegative. -/
theorem msmConstC3_le_msmConstC6 (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC3 c_s epsM A u v ≤ msmConstC6 c_s epsM A u v :=
  div_le_div_of_nonneg_right (add_le_add le_rfl (msmTildeC3_le_msmTildeC4 hc_s A u v)) hden

/-- `msmConstC4 ≤ msmConstC6` whenever `0 ≤ c_s` and the denominator is nonnegative. -/
theorem msmConstC4_le_msmConstC6 (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC4 c_s epsM A u v ≤ msmConstC6 c_s epsM A u v :=
  div_le_div_of_nonneg_right (by linarith [msmTildeC4_nonneg hc_s A u v]) hden

/-- `msmConstC5 ≤ msmConstC6 ↔ msmTildeC5 ≤ 1 + c_s + msmTildeC4` for positive denominator. -/
theorem msmConstC5_le_msmConstC6_iff
    (hden : 0 < 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC5 c_s epsM A u v ≤ msmConstC6 c_s epsM A u v ↔
      msmTildeC5 c_s A u v ≤ 1 + c_s + msmTildeC4 c_s A u v := div_le_div_iff_of_pos_right hden

/-- `msmConstC3 ≤ msmConstC6Repaired` unconditionally for `0 ≤ c_s`. -/
theorem msmConstC3_le_msmConstC6Repaired (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC3 c_s epsM A u v ≤ msmConstC6Repaired c_s epsM A u v :=
  div_le_div_of_nonneg_right
    (add_le_add le_rfl ((msmTildeC3_le_msmTildeC4 hc_s A u v).trans (le_max_left _ _))) hden

/-- `msmConstC4 ≤ msmConstC6Repaired` unconditionally for `0 ≤ c_s`. -/
theorem msmConstC4_le_msmConstC6Repaired (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC4 c_s epsM A u v ≤ msmConstC6Repaired c_s epsM A u v :=
  div_le_div_of_nonneg_right
    (by linarith [le_max_left (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)]) hden

/-- `msmConstC5 ≤ msmConstC6Repaired` unconditionally for `0 ≤ c_s`. -/
theorem msmConstC5_le_msmConstC6Repaired (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    msmConstC5 c_s epsM A u v ≤ msmConstC6Repaired c_s epsM A u v :=
  div_le_div_of_nonneg_right
    (by linarith [le_max_right (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)]) hden

/-- Nonnegativity of `msmConstC6Repaired`. -/
theorem msmConstC6Repaired_nonneg (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ msmConstC6Repaired c_s epsM A u v :=
  (msmConstC3_nonneg hc_s hden).trans (msmConstC3_le_msmConstC6Repaired hc_s hden)

/-- Nonnegativity of `msmConstC6`. -/
theorem msmConstC6_nonneg (hc_s : 0 ≤ c_s)
    (hden : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber) :
    0 ≤ msmConstC6 c_s epsM A u v :=
  (msmConstC3_nonneg hc_s hden).trans (msmConstC3_le_msmConstC6 hc_s hden)

/-- Clearing `‖rankOnePerturbed A u v‖` from `msmTildeC3`. -/
theorem msmTildeC3_mul_norm [NeZero n] (c_s : ℝ) (hB : IsUnit (rankOnePerturbed A u v)) :
    msmTildeC3 c_s A u v * ‖rankOnePerturbed A u v‖ =
      ((n : ℝ) + c_s + 3) * (‖A‖ + ‖u‖ * ‖v‖) := by
  rw [msmTildeC3_def]; field_simp [(l2_opNorm_pos_of_isUnit hB).ne']

/-- Clearing `‖rankOnePerturbed A u v‖` from `msmTildeC4`. -/
theorem msmTildeC4_mul_norm [NeZero n] (c_s : ℝ) (hB : IsUnit (rankOnePerturbed A u v)) :
    msmTildeC4 c_s A u v * ‖rankOnePerturbed A u v‖ =
      (2 * (n : ℝ) + 2 * c_s + 4) * (‖A‖ + ‖u‖ * ‖v‖) := by
  rw [msmTildeC4_def]; field_simp [(l2_opNorm_pos_of_isUnit hB).ne']

/-- Clearing `‖rankOnePerturbed A u v‖` from `msmTildeC5`. -/
theorem msmTildeC5_mul_norm [NeZero n] (c_s : ℝ) (hB : IsUnit (rankOnePerturbed A u v)) :
    msmTildeC5 c_s A u v * ‖rankOnePerturbed A u v‖ = c_s * ‖u‖ := by
  rw [msmTildeC5_def]; field_simp [(l2_opNorm_pos_of_isUnit hB).ne']

end ConstantProps

/-- Quadratic-remainder denominator constant `M_B` for MSM forward error bounds:
$(2n^2 + 12n + 2c_s + 20)(\|A\| + \|u\|\|v\|)\|B^{-1}\|$. -/
noncomputable def msmQuadM_B (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) *
    (‖A‖ + ‖u‖ * ‖v‖) * ‖(rankOnePerturbed A u v)⁻¹‖

/-- Definitional expansion of `msmQuadM_B`. -/
theorem msmQuadM_B_def (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmQuadM_B n c_s A u v =
      (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) *
        (‖A‖ + ‖u‖ * ‖v‖) * ‖(rankOnePerturbed A u v)⁻¹‖ := by rfl

/-- Nonnegativity of `msmQuadM_B` for `0 ≤ c_s`. -/
theorem msmQuadM_B_nonneg {c_s : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ msmQuadM_B n c_s A u v := by
  rw [msmQuadM_B_def]; positivity

/-- Quadratic remainder constant `C_b` for MSM `‖b‖`-kept forward error bounds. -/
noncomputable def msmQuadC_b (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  let C_G := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
  let M_B := msmQuadM_B n c_s A u v
  let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
  let Dq := 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
  ‖B⁻¹‖ * (C_G / Dq + (((n : ℝ) + c_s + 2) * M_B) / (D * Dq))

/-- Definitional expansion of `msmQuadC_b`. -/
theorem msmQuadC_b_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmQuadC_b n c_s epsM A u v =
      let B := rankOnePerturbed A u v
      let C_G := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
      let M_B := msmQuadM_B n c_s A u v
      let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
      let Dq := 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
      ‖B⁻¹‖ * (C_G / Dq + (((n : ℝ) + c_s + 2) * M_B) / (D * Dq)) := by rfl

/-- Nonnegativity of `msmQuadC_b` for `0 ≤ c_s` under smallness. -/
theorem msmQuadC_b_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    0 ≤ msmQuadC_b n c_s epsM A u v := by
  have hDq : 0 < 1 - (epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2) := sub_pos.mpr hsmall
  have hM : 0 ≤ msmQuadM_B n c_s A u v := msmQuadM_B_nonneg hc_s A u v
  have hD : 0 < 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ msmQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hDq, this]
  rw [msmQuadC_b_def]
  dsimp only
  positivity

/-- Quadratic remainder constant `C_2` for MSM `‖x‖`-bound forward error (`eq:MSM_FerrBnd2`). -/
noncomputable def msmQuadC_2 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  (‖B‖ + ‖A‖ + ‖u‖ * ‖v‖ + ‖u‖) * msmQuadC_b n c_s epsM A u v

/-- Definitional expansion of `msmQuadC_2`. -/
theorem msmQuadC_2_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmQuadC_2 n c_s epsM A u v =
      (‖rankOnePerturbed A u v‖ + ‖A‖ + ‖u‖ * ‖v‖ + ‖u‖) * msmQuadC_b n c_s epsM A u v := by rfl

/-- Nonnegativity of `msmQuadC_2` for `0 ≤ c_s` under smallness. -/
theorem msmQuadC_2_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    0 ≤ msmQuadC_2 n c_s epsM A u v := by
  rw [msmQuadC_2_def]
  exact mul_nonneg (by positivity) (msmQuadC_b_nonneg hc_s A u v hsmall)

/-- Quadratic remainder constant `C_3` for MSM `‖x_hat‖`-bound forward error (`eq:MSM_FerrBnd`). -/
noncomputable def msmQuadC_3 (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let B := rankOnePerturbed A u v
  let C_2 := msmQuadC_2 n c_s epsM A u v
  let D3 := 1 - msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber
  let D3q := 1 - (msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber + C_2 * epsM ^ 2)
  C_2 / D3q +
    (C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * msmConstC6Repaired c_s epsM A u v)) / (D3 * D3q)

/-- Definitional expansion of `msmQuadC_3`. -/
theorem msmQuadC_3_def (n : ℕ) (c_s epsM : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    msmQuadC_3 n c_s epsM A u v =
      let B := rankOnePerturbed A u v
      let C_2 := msmQuadC_2 n c_s epsM A u v
      let D3 := 1 - msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber
      let D3q := 1 - (msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber + C_2 * epsM ^ 2)
      C_2 / D3q +
        (C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * msmConstC6Repaired c_s epsM A u v)) /
          (D3 * D3q) := by rfl

/-- Nonnegativity of `msmQuadC_3` for `0 ≤ c_s` under both smallness conditions. -/
theorem msmQuadC_3_nonneg {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n))
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (h3q : msmConstC3 c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadC_2 n c_s epsM A u v * epsM ^ 2 < 1) :
    0 ≤ msmQuadC_3 n c_s epsM A u v := by
  have hC2 := msmQuadC_2_nonneg hc_s A u v hsmall
  have hM : 0 ≤ msmQuadM_B n c_s A u v := msmQuadM_B_nonneg hc_s A u v
  have hD : 0 < 1 - epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ msmQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hsmall, this]
  have hC6 := msmConstC6Repaired_nonneg hc_s hD.le (A := A) (u := u) (v := v) (epsM := epsM)
  have hD3q : 0 < 1 - (msmConstC3 c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadC_2 n c_s epsM A u v * epsM ^ 2) := sub_pos.mpr h3q
  have hD3 : 0 < 1 - msmConstC3 c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber := by
    have : 0 ≤ msmQuadC_2 n c_s epsM A u v * epsM ^ 2 := by positivity
    linarith only [hD3q, this]
  rw [msmQuadC_3_def]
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

private lemma msm_forward_core {A ΔA ΔG : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv b Δb Δg p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {θ_hat θ1_hat cB cb0 cG cgb cgu : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v)) (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hcb0 : 0 ≤ cb0) (hcgb : 0 ≤ cgb)
    (hBE : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔG.toEuclideanLin p_hat + Δg)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1)
    (hΔB : ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
      Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤ cB)
    (hΔb : ‖Δb‖ ≤ cb0 * ‖b‖) (hΔG : ‖ΔG‖ ≤ cG)
    (hΔg : ‖Δg‖ ≤ cgb * ‖b‖ + cgu * (|θ_hat| + |θ1_hat|)) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        ((cb0 + cgb) * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        (((cb0 + cgb) * ‖B‖ + cB) * ‖x‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|)) := by
  set B := rankOnePerturbed A u v
  set ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  obtain ⟨hunit, hinv_le⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hB
    ((mul_le_mul_of_nonneg_left hΔB (norm_nonneg B⁻¹)).trans_lt hsmall)
  have hBeq : (B + ΔB).toEuclideanLin x_hat =
      B.toEuclideanLin x + Δb + ΔG.toEuclideanLin p_hat + Δg := by
    rw [← rankOnePerturbed_add_perturbation_eq A ΔA u Δu v Δv, hx]; exact hBE
  have hx_sol : x_hat - x = (B + ΔB)⁻¹.toEuclideanLin
      (Δb + ΔG.toEuclideanLin p_hat + Δg - ΔB.toEuclideanLin x) := by
    rw [← toEuclideanLin_inv_mul_apply hunit (x_hat - x)]
    congr 1; rw [map_sub, hBeq, map_add, LinearMap.add_apply]; abel
  have hinv_le' : ‖(B + ΔB)⁻¹‖ ≤ ‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB) := hinv_le.trans
    (div_le_div_of_nonneg_left (norm_nonneg B⁻¹) (sub_pos.mpr hsmall)
      (by linarith [mul_le_mul_of_nonneg_left hΔB (norm_nonneg B⁻¹)]))
  have hGp := (l2_opNorm_toEuclideanLin_le ΔG p_hat).trans
    (mul_le_mul_of_nonneg_right hΔG (norm_nonneg _))
  have hBx := (l2_opNorm_toEuclideanLin_le ΔB x).trans
    (mul_le_mul_of_nonneg_right hΔB (norm_nonneg _))
  have hrhs_le : ‖Δb + ΔG.toEuclideanLin p_hat + Δg - ΔB.toEuclideanLin x‖ ≤
      (cb0 + cgb) * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖ := by
    have h1 := norm_sub_le (Δb + ΔG.toEuclideanLin p_hat + Δg) (ΔB.toEuclideanLin x)
    have h2 := norm_add_le (Δb + ΔG.toEuclideanLin p_hat) Δg
    have h3 := norm_add_le Δb (ΔG.toEuclideanLin p_hat)
    linarith [h1, h2, h3, hGp, hBx, hΔb, hΔg,
      show (cb0 + cgb) * ‖b‖ = cb0 * ‖b‖ + cgb * ‖b‖ by ring]
  have hbnd1 : ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
      ((cb0 + cgb) * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖) := by
    rw [hx_sol]
    exact (l2_opNorm_toEuclideanLin_le _ _).trans
      (mul_le_mul hinv_le' hrhs_le (norm_nonneg _) (div_nonneg (norm_nonneg _)
        (sub_pos.mpr hsmall).le))
  have hmul : (cb0 + cgb) * ‖b‖ ≤ (cb0 + cgb) * (‖B‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left (by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x)
      (add_nonneg hcb0 hcgb)
  refine ⟨hbnd1, hbnd1.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (norm_nonneg _) (sub_pos.mpr hsmall).le))⟩
  linarith [hmul,
    show ((cb0 + cgb) * ‖B‖ + cB) * ‖x‖ = (cb0 + cgb) * (‖B‖ * ‖x‖) + cB * ‖x‖ by ring]

private lemma msm_forward_of_c5 {A ΔA ΔG : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv b Δb Δg p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {θ_hat θ1_hat c_s epsM cB cG c5 : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v)) (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (hc5_ge : (1 + epsM) ^ 2 ≤ c5)
    (hBE : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔG.toEuclideanLin p_hat + Δg)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ * cB < 1)
    (hΔB : ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
      Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤ cB)
    (hΔb : ‖Δb‖ ≤ epsM * ‖b‖) (hΔG : ‖ΔG‖ ≤ cG)
    (hΔg : ‖Δg‖ ≤ c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
      c_s * epsM * c5 * ‖u‖ * |θ1_hat|) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        ((epsM + c_s * epsM * (1 + epsM)) * ‖b‖ + cG * ‖p_hat‖ +
          (c_s * epsM * c5 * ‖u‖) * (|θ_hat| + |θ1_hat|) + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        (((epsM + c_s * epsM * (1 + epsM)) * ‖B‖ + cB) * ‖x‖ + cG * ‖p_hat‖ +
          (c_s * epsM * c5 * ‖u‖) * (|θ_hat| + |θ1_hat|)) := by
  have hm := mul_le_mul_of_nonneg_left hc5_ge (by positivity : 0 ≤ c_s * epsM * (‖u‖ * |θ_hat|))
  have hΔg' : ‖Δg‖ ≤ c_s * epsM * (1 + epsM) * ‖b‖ +
      (c_s * epsM * c5 * ‖u‖) * (|θ_hat| + |θ1_hat|) := by linear_combination hΔg + hm
  exact msm_forward_core hB hx heps0 (by positivity) hBE hsmall hΔB hΔb hΔG hΔg'

private lemma msm_forward_xhat_of_x_bound {x_hat x : EuclideanSpace ℝ (Fin n)} {k_x rest : ℝ}
    (hk_nn : 0 ≤ k_x) (hk1 : k_x < 1) (hx : ‖x_hat - x‖ ≤ k_x * ‖x‖ + rest) :
    ‖x_hat - x‖ ≤ (1 / (1 - k_x)) * (k_x * ‖x_hat‖ + rest) := by
  have htri : ‖x‖ ≤ ‖x_hat‖ + ‖x_hat - x‖ := by
    simpa [norm_sub_rev] using norm_add_le x_hat (x - x_hat)
  have h1 : ‖x_hat - x‖ ≤ k_x * (‖x_hat‖ + ‖x_hat - x‖) + rest := by
    linarith [hx, mul_le_mul_of_nonneg_left htri hk_nn]
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hk1)]; linarith

private lemma one_div_sub_le_add_quad {p q r : ℝ} (hqp : q ≤ p + r)
    (hr_nn : 0 ≤ r) (hpr : p + r < 1) :
    1 / (1 - q) ≤ 1 / (1 - p) + (r / ((1 - p) * (1 - (p + r)))) := by
  have hDq : 0 < 1 - (p + r) := sub_pos.mpr hpr
  have hD : 0 < 1 - p := by linarith
  have hle : 1 / (1 - q) ≤ 1 / (1 - (p + r)) := one_div_le_one_div_of_le hDq (by linarith)
  have hid : 1 / (1 - (p + r)) = 1 / (1 - p) + r / ((1 - p) * (1 - (p + r))) := by
    field_simp [hD.ne', hDq.ne']; ring
  linarith

private lemma eventually_msm_quad_domain (n : ℕ) {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    let B := rankOnePerturbed A u v
    ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2 ∧
      ε * msmTildeC3 c_s A u v * B.l2CondNumber + msmQuadM_B n c_s A u v * ε ^ 2 ≤ 1 / 2 ∧
      msmConstC3 c_s ε A u v * ε * B.l2CondNumber ≤ 1 / 2 := by
  set B := rankOnePerturbed A u v
  set M_B := msmQuadM_B n c_s A u v
  set p_c := msmTildeC3 c_s A u v * B.l2CondNumber
  set q_c := 2 * (1 + c_s + msmTildeC3 c_s A u v) * B.l2CondNumber
  have hp_nn : 0 ≤ p_c := mul_nonneg (msmTildeC3_nonneg hc_s A u v) (Matrix.l2CondNumber_nonneg B)
  have hM_nn : 0 ≤ M_B := msmQuadM_B_nonneg hc_s A u v
  have hq_nn : 0 ≤ q_c := mul_nonneg (by linarith [hc_s, msmTildeC3_nonneg hc_s A u v])
    (Matrix.l2CondNumber_nonneg B)
  let K : ℝ := 2 + 2 * ((n + 3 : ℕ) : ℝ) + 2 * p_c + 2 * M_B + 2 * q_c
  have hK_ge : 2 ≤ K := by
    dsimp only [K]; linarith only [hp_nn, hM_nn, hq_nn, Nat.cast_nonneg (α := ℝ) (n + 3)]
  have hIco : Set.Ico (0 : ℝ) (1 / K) ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (1 / K), isOpen_Iio, Set.mem_Iio.mpr (by positivity), fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIco] with ε ⟨h0, hlt⟩
  have hεK : K * ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlt.le
  have heps2 : ε ≤ 1 / 2 := by nlinarith only [hK_ge, h0, hεK]
  have hn_half : ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
    have : 2 * ((n + 3 : ℕ) : ℝ) ≤ K := by dsimp only [K]; linarith only [hp_nn, hM_nn, hq_nn]
    nlinarith only [this, h0, hεK]
  have hpq : ε * p_c + M_B * ε ^ 2 ≤ 1 / 2 := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith only [h0, heps2]
    have h1 : 2 * (p_c + M_B) ≤ K := by
      dsimp only [K]; linarith only [hq_nn, Nat.cast_nonneg (α := ℝ) (n + 3)]
    nlinarith only [h1, mul_le_mul_of_nonneg_left hsq hM_nn, h0, hεK]
  have hc3 : msmConstC3 c_s ε A u v * ε * B.l2CondNumber ≤ 1 / 2 := by
    have hden : 1 / 2 ≤ 1 - ε * msmTildeC3 c_s A u v * B.l2CondNumber := by
      have : 0 ≤ M_B * ε ^ 2 := mul_nonneg hM_nn (sq_nonneg ε)
      dsimp only [p_c] at hpq; linarith only [hpq, this]
    have hc3_le : msmConstC3 c_s ε A u v ≤ 2 * (1 + c_s + msmTildeC3 c_s A u v) := by
      rw [msmConstC3_def]
      exact (div_le_div_of_nonneg_left (by linarith [hc_s, msmTildeC3_nonneg hc_s A u v])
        (by norm_num : (0 : ℝ) < 1 / 2) hden).trans_eq (by ring)
    have hmul : msmConstC3 c_s ε A u v * ε * B.l2CondNumber ≤ q_c * ε := by
      have hm := mul_le_mul_of_nonneg_right hc3_le (mul_nonneg h0 (Matrix.l2CondNumber_nonneg B))
      linarith only [hm, show q_c * ε = 2 * (1 + c_s + msmTildeC3 c_s A u v) *
          (ε * B.l2CondNumber) by dsimp only [q_c]; ring,
        show msmConstC3 c_s ε A u v * ε * B.l2CondNumber =
          msmConstC3 c_s ε A u v * (ε * B.l2CondNumber) by ring]
    have hqK : 2 * q_c ≤ K := by
      dsimp only [K]; linarith only [hp_nn, hM_nn, Nat.cast_nonneg (α := ℝ) (n + 3)]
    nlinarith only [hmul, hqK, h0, hεK]
  exact ⟨h0, heps2, hn_half, by simpa [p_c, mul_assoc] using hpq, hc3⟩

private lemma msm_xhat_quad_from_x {x_hat x : EuclideanSpace ℝ (Fin n)}
    {epsM c3 c4 c5 c6 κ p_nrm th_nrm C_2 : ℝ}
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hc3_nn : 0 ≤ c3) (hc4_nn : 0 ≤ c4) (hc5_nn : 0 ≤ c5)
    (hc3_le : c3 ≤ c6) (hc4_le : c4 ≤ c6) (hc5_le : c5 ≤ c6)
    (hκ_nn : 0 ≤ κ) (hC2_nn : 0 ≤ C_2) (hp_nn : 0 ≤ p_nrm) (hth_nn : 0 ≤ th_nrm)
    (h3q : c3 * epsM * κ + C_2 * epsM ^ 2 < 1)
    (hx : ‖x_hat - x‖ ≤ c3 * epsM * κ * ‖x‖ + c4 * epsM * κ * p_nrm + c5 * epsM * κ * th_nrm +
      C_2 * (‖x‖ + p_nrm + th_nrm) * epsM ^ 2) :
    let D3 := 1 - c3 * epsM * κ
    let D3q := 1 - (c3 * epsM * κ + C_2 * epsM ^ 2)
    let C_3 := C_2 / D3q + (C_2 * ((1 / 2 : ℝ) * κ * c6)) / (D3 * D3q)
    ‖x_hat - x‖ ≤ (epsM * κ / D3) * (c3 * ‖x_hat‖ + c4 * p_nrm + c5 * th_nrm) +
      C_3 * (‖x_hat‖ + p_nrm + th_nrm) * epsM ^ 2 := by
  dsimp only
  set k3 := c3 * epsM * κ; set D3 := 1 - k3; set D3q := 1 - (k3 + C_2 * epsM ^ 2)
  have hk3_nn : 0 ≤ k3 := by dsimp only [k3]; positivity
  have hD3q_pos : 0 < D3q := sub_pos.mpr h3q
  have hD3_pos : 0 < D3 := by
    have : 0 ≤ C_2 * epsM ^ 2 := by positivity
    dsimp only [D3, D3q] at hD3q_pos ⊢; linarith only [hD3q_pos, this]
  have htri : ‖x‖ ≤ ‖x_hat‖ + ‖x_hat - x‖ := by
    simpa [norm_sub_rev] using norm_add_le x_hat (x - x_hat)
  set Q := ‖x_hat‖ + p_nrm + th_nrm
  set L := (epsM * κ) * (c3 * ‖x_hat‖ + c4 * p_nrm + c5 * th_nrm)
  have hstep : D3q * ‖x_hat - x‖ ≤ L + C_2 * Q * epsM ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left htri hk3_nn
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hC2_nn) (sq_nonneg epsM)
    linear_combination hx + hm1 + hm2
  have hdiv : ‖x_hat - x‖ ≤ (1 / D3q) * L + (C_2 / D3q) * Q * epsM ^ 2 := by
    have h := div_le_div_of_nonneg_right hstep hD3q_pos.le
    rw [mul_div_cancel_left₀ _ hD3q_pos.ne'] at h; exact h.trans_eq (by ring)
  have h1Dq := one_div_sub_le_add_quad (p := k3) (q := k3 + C_2 * epsM ^ 2)
    (r := C_2 * epsM ^ 2) le_rfl (by positivity) h3q
  have hL_le : L ≤ (1 / 2 : ℝ) * κ * c6 * Q := by
    have h1 : c3 * ‖x_hat‖ + c4 * p_nrm + c5 * th_nrm ≤ c6 * Q := by
      have hm1 := mul_le_mul_of_nonneg_right hc3_le (norm_nonneg x_hat)
      have hm2 := mul_le_mul_of_nonneg_right hc4_le hp_nn
      have hm3 := mul_le_mul_of_nonneg_right hc5_le hth_nn
      dsimp only [Q]; linear_combination hm1 + hm2 + hm3
    exact (mul_le_mul (mul_le_mul_of_nonneg_right heps_half hκ_nn) h1
      (by positivity) (by positivity)).trans_eq (by ring)
  have hrem_extra : ((C_2 * epsM ^ 2) / (D3 * D3q)) * L ≤
      ((C_2 * ((1 / 2 : ℝ) * κ * c6)) / (D3 * D3q)) * Q * epsM ^ 2 :=
    (mul_le_mul_of_nonneg_left hL_le (div_nonneg (mul_nonneg hC2_nn (sq_nonneg epsM))
      (mul_pos hD3_pos hD3q_pos).le)).trans_eq (by ring)
  have hL_split : (1 / D3q) * L ≤ (1 / D3) * L + ((C_2 * epsM ^ 2) / (D3 * D3q)) * L :=
    (mul_le_mul_of_nonneg_right h1Dq (by dsimp only [L]; positivity)).trans_eq (by ring)
  linear_combination hdiv + hL_split + hrem_extra

private lemma residual_lower_bound_cond_iff [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (b x_hat : EuclideanSpace ℝ (Fin n)) :
    let σmin := (Matrix.toEuclideanLin B).singularValues (n - 1)
    let r := B.linearResidual b x_hat
    ‖B‖ * (‖x_hat‖ - ‖r‖ * σmin⁻¹) = ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ∧
      (0 < ‖B‖ * ‖x_hat‖ - ‖r‖ * B.l2CondNumber ↔ 0 < ‖x_hat‖ - ‖r‖ * σmin⁻¹) := by
  dsimp only
  have heq : ‖B‖ * (‖x_hat‖ - ‖B.linearResidual b x_hat‖ *
      ((Matrix.toEuclideanLin B).singularValues (n - 1))⁻¹) =
      ‖B‖ * ‖x_hat‖ - ‖B.linearResidual b x_hat‖ * B.l2CondNumber := by
    rw [Matrix.l2CondNumber_def, Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB]; ring
  exact ⟨heq, by rw [← heq]; exact mul_pos_iff_of_pos_left (l2_opNorm_pos_of_isUnit hB)⟩

end Helpers

/-! ### Theorem 4.3 (`thm:MSM_FerrBnd`): Exact non-asymptotic forward error bounds -/

section Theorem43Exact
variable {n : ℕ}

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, universal exact non-asymptotic `eq:MSM_FerrBnd2` form)**:
valid under `((n + 3 : ℕ) : ℝ) * epsM < 1` and `‖B⁻¹‖ * cB < 1`, proving both the
`‖b‖`-kept intermediate bound and the exact `‖x‖`-bound with zero dropped $O(\varepsilon_M^2)$
terms. -/
theorem msm_forward_error_exact_sharp {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
        (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
          FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
          (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v
    let c5 := (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2
    let cB := (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
      (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
        FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)
    let cb := epsM + c_s * epsM * (1 + epsM)
    let cG := (((epsM + (c5 - 1)) + c_s * epsM * (1 + epsM) + c_s * epsM * c5) * ‖A‖ +
      (1 + FloatingPoint.gammaConst 2 epsM) *
        (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
        (‖u‖ * ‖v‖)) * (1 / (1 - epsM))
    let cgu := c_s * epsM * c5 * ‖u‖
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        (cb * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        ((cb * ‖B‖ + cB) * ‖x‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|)) := by
  dsimp only
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact_sharp hc_s heps0 heps1 hn_eps hβ hmsm
  have h3_lt : ((3 : ℕ) : ℝ) * epsM < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : 3 ≤ n + 3)) heps0) hn_eps
  have hg3 := FloatingPoint.gammaConst_nonneg 3 heps0 h3_lt
  have hc5_ge : (1 + epsM) ^ 2 ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 := by
    have : 0 ≤ (1 + epsM) ^ 2 := sq_nonneg _; nlinarith
  exact msm_forward_of_c5 hB hx hc_s heps0 hc5_ge hBE hsmall
    (l2_opNorm_msmDeltaB_exact_le hΔA hΔu hΔv) hΔb hΔG hΔg

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, exact non-asymptotic `eq:MSM_FerrBnd` form in `‖x_hat‖`)**:
requires the additional contraction condition `k_x < 1` (`## Formalization Notes`, item 1). -/
theorem msm_forward_error_xhat_exact_sharp {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
        (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
          FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
          (‖u‖ * ‖v‖)) < 1)
    (hkx : (‖(rankOnePerturbed A u v)⁻¹‖ /
      (1 - ‖(rankOnePerturbed A u v)⁻¹‖ *
        ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
          (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
            FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
            (‖u‖ * ‖v‖)))) *
      ((epsM + c_s * epsM * (1 + epsM)) * ‖rankOnePerturbed A u v‖ +
        ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
          (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
            FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
            (‖u‖ * ‖v‖))) < 1) :
    let B := rankOnePerturbed A u v
    let c5 := (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2
    let cB := (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
      (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
        FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)
    let cb := epsM + c_s * epsM * (1 + epsM)
    let cG := (((epsM + (c5 - 1)) + c_s * epsM * (1 + epsM) + c_s * epsM * c5) * ‖A‖ +
      (1 + FloatingPoint.gammaConst 2 epsM) *
        (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
        (‖u‖ * ‖v‖)) * (1 / (1 - epsM))
    let cgu := c_s * epsM * c5 * ‖u‖
    let k_x := (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (cb * ‖B‖ + cB)
    ‖x_hat - x‖ ≤ (1 / (1 - k_x)) *
      (k_x * ‖x_hat‖ +
        (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) * (cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|))) := by
  dsimp only
  have h2 := (msm_forward_error_exact_sharp hB hx hc_s heps0 heps1 hn_eps hβ hmsm hsmall).2
  have hg1 := FloatingPoint.gammaConst_nonneg 1 heps0 (by simpa using heps1)
  have hg2 := FloatingPoint.gammaConst_nonneg 2 heps0 (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ n + 3)) heps0) hn_eps)
  have hgn1 := FloatingPoint.gammaConst_nonneg (n + 1) heps0 (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 ≤ n + 3)) heps0) hn_eps)
  have hden : 0 < 1 - ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
        (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
          FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
          (‖u‖ * ‖v‖)) := sub_pos.mpr hsmall
  exact msm_forward_xhat_of_x_bound (by positivity) hkx (h2.trans_eq (by ring))

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, exact non-asymptotic `γ₅` form)**: under `(5 : ℝ) * epsM < 1`,
establishes `(abs-for-err-msm-temp:eq)` and `(eq:MSM_FerrBnd2)` with Higham's `γ₅`. -/
theorem msm_forward_error_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (h5_eps : (5 : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : ‖(rankOnePerturbed A u v)⁻¹‖ *
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
        (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
          FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
          (‖u‖ * ‖v‖)) < 1) :
    let B := rankOnePerturbed A u v
    let c5 := 1 + FloatingPoint.gammaConst 5 epsM
    let cB := (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
      (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
        FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) * (‖u‖ * ‖v‖)
    let cb := epsM + c_s * epsM * (1 + epsM)
    let cG := (((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
        c_s * epsM * c5) * ‖A‖ +
      (1 + FloatingPoint.gammaConst 2 epsM) *
        (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
        (‖u‖ * ‖v‖)) * (1 / (1 - epsM))
    let cgu := c_s * epsM * c5 * ‖u‖
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        (cb * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖) ∧
      ‖x_hat - x‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * cB)) *
        ((cb * ‖B‖ + cB) * ‖x‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|)) := by
  dsimp only
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact hc_s heps0 heps1 hn_eps h5_eps hβ hmsm
  have h2_lt : ((2 : ℕ) : ℝ) * epsM < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : 2 ≤ n + 3)) heps0) hn_eps
  have h2 := FloatingPoint.one_add_pow_sub_one_le_gammaConst 2 heps0 h2_lt
  have h25 := FloatingPoint.gammaConst_mono_left (by omega : 2 ≤ 5) heps0 (by simpa using h5_eps)
  exact msm_forward_of_c5 hB hx hc_s heps0 (by linarith) hBE hsmall
    (l2_opNorm_msmDeltaB_exact_le hΔA hΔu hΔv) hΔb hΔG hΔg

end Theorem43Exact

/-! ### Theorem 4.3 (`thm:MSM_FerrBnd`): First-order bounds with explicit `O(epsM ^ 2)` and
`Asymptotics.IsBigO` remainders -/

section Theorem43Quad
variable {n : ℕ}

private lemma msm_b_quad_core [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let C_G := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
    let Dq := 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2)
    let L_b := (1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) *
      ‖p_hat‖ + c_s * ‖u‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖
    let S_b := ‖b‖ + (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖p_hat‖) + ‖u‖ * (|θ_hat| + |θ1_hat|)
    ‖x_hat - x‖ ≤ (‖B⁻¹‖ / Dq) * (epsM * L_b + C_G * S_b * epsM ^ 2) ∧
      epsM * L_b ≤ ((n : ℝ) + c_s + 2) * S_b := by
  dsimp only
  rw [msmQuadM_B_def] at hsmall ⊢
  set B := rankOnePerturbed A u v
  set C_B := 2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20
  set C_G := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
  set M_B := C_B * (‖A‖ + ‖u‖ * ‖v‖) * ‖B⁻¹‖
  set cB := (((n : ℝ) + 3 + c_s) * epsM + C_B * epsM ^ 2) * (‖A‖ + ‖u‖ * ‖v‖)
  set cG := ((6 + 2 * c_s) * epsM + (212 + 47 * c_s) * epsM ^ 2) * ‖A‖ +
    ((2 * (n : ℝ) + 4) * epsM + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * epsM ^ 2) * (‖u‖ * ‖v‖)
  set cgb := c_s * epsM + 30 * c_s * epsM ^ 2
  set cgu := (c_s * epsM + 30 * c_s * epsM ^ 2) * ‖u‖
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_quad hc_s heps0 heps_half hn_half hβ hmsm
  have hΔB := l2_opNorm_msmDeltaB_quad_le hc_s heps0 hn_half hΔA hΔu hΔv
  have hΔg' : ‖Δg‖ ≤ cgb * ‖b‖ + cgu * (|θ_hat| + |θ1_hat|) := by linear_combination hΔg
  have hT3B : msmTildeC3 c_s A u v * ‖B‖ = ((n : ℝ) + 3 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) := by
    have h := msmTildeC3_mul_norm c_s hB; dsimp only [B]; linarith only [h]
  have hB_cB : ‖B⁻¹‖ * cB = epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2 := by
    rw [Matrix.l2CondNumber_def]; dsimp only [cB, M_B]; linear_combination -epsM * ‖B⁻¹‖ * hT3B
  have hcore := (msm_forward_core hB hx heps0 (by positivity) hBE (hB_cB.symm ▸ hsmall)
    hΔB hΔb hΔG hΔg').1
  rw [hB_cB] at hcore
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_sq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
  have hCB_le : C_B ≤ C_G := by dsimp only [C_B, C_G]; linarith only [hn_nn, hn_sq, hc_s]
  have h30_le : 30 * c_s ≤ C_G := by dsimp only [C_G]; linarith only [hn_nn, hn_sq, hc_s]
  have hG_le : cG * ‖p_hat‖ ≤ epsM * (((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) *
      (‖u‖ * ‖v‖)) * ‖p_hat‖) + C_G * ((‖A‖ + ‖u‖ * ‖v‖) * ‖p_hat‖) * epsM ^ 2 := by
    have hA_nn : 0 ≤ (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ)) * ‖A‖ * epsM ^ 2 := by positivity
    have huv_nn : 0 ≤ (47 * c_s + 128) * (‖u‖ * ‖v‖) * epsM ^ 2 := by positivity
    have h1 : cG ≤ epsM * ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) +
        C_G * (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2 := by
      dsimp only [cG, C_G]; linarith only [hA_nn, huv_nn]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg p_hat)).trans_eq (by ring)
  have hBx_le : cB * ‖x‖ ≤ epsM * (msmTildeC3 c_s A u v * ‖B‖ * ‖x‖) +
      C_G * ((‖A‖ + ‖u‖ * ‖v‖) * ‖x‖) * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB_le
      (by positivity : 0 ≤ (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖)) (sq_nonneg epsM)
    dsimp only [cB]; linear_combination hm - epsM * ‖x‖ * hT3B
  have hb_le : (epsM + cgb) * ‖b‖ ≤ epsM * ((1 + c_s) * ‖b‖) + C_G * ‖b‖ * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h30_le (norm_nonneg b))
      (sq_nonneg epsM)
    dsimp only [cgb]; linear_combination hm
  have hth_le : cgu * (|θ_hat| + |θ1_hat|) ≤ epsM * (c_s * ‖u‖ * (|θ_hat| + |θ1_hat|)) +
      C_G * (‖u‖ * (|θ_hat| + |θ1_hat|)) * epsM ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h30_le
      (by positivity : 0 ≤ ‖u‖ * (|θ_hat| + |θ1_hat|))) (sq_nonneg epsM)
    dsimp only [cgu]; linear_combination hm
  have hbr_le : (epsM + cgb) * ‖b‖ + cG * ‖p_hat‖ + cgu * (|θ_hat| + |θ1_hat|) + cB * ‖x‖ ≤
      epsM * ((1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) *
        ‖p_hat‖ + c_s * ‖u‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖) +
      C_G * (‖b‖ + (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖p_hat‖) + ‖u‖ * (|θ_hat| + |θ1_hat|)) *
        epsM ^ 2 := by linear_combination hb_le + hG_le + hth_le + hBx_le
  have hDq_nn : 0 ≤ ‖B⁻¹‖ / (1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)) :=
    div_nonneg (norm_nonneg _) (sub_pos.mpr hsmall).le
  refine ⟨hcore.trans (mul_le_mul_of_nonneg_left hbr_le hDq_nn), ?_⟩
  have hn1_nat : 1 ≤ n := Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have heps8 : epsM ≤ 1 / 8 := by
    have h4 : (4 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 3)
    linarith only [le_trans (mul_le_mul_of_nonneg_right h4 heps0) hn_half]
  have hn2_half : ((n : ℝ) + 2) * epsM ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith only) heps0) hn_half
  have hc1 : epsM * (1 + c_s) ≤ (n : ℝ) + c_s + 2 := by nlinarith only [heps0, heps8, hn1, hc_s]
  have hc2 : epsM * (2 * c_s + 6) ≤ (n : ℝ) + c_s + 2 := by nlinarith only [heps0, heps8, hn1, hc_s]
  have hc3 : epsM * (2 * (n : ℝ) + 4) ≤ (n : ℝ) + c_s + 2 := by nlinarith only [hn2_half, hn1, hc_s]
  have hc4 : epsM * c_s ≤ (n : ℝ) + c_s + 2 := by nlinarith only [heps0, heps8, hn1, hc_s]
  have hc5 : epsM * ((n : ℝ) + 3 + c_s) ≤ (n : ℝ) + c_s + 2 := by
    have h1 : ((n : ℝ) + 3) * epsM ≤ 1 / 2 := by
      linarith only [hn_half, show ((n : ℝ) + 3) * epsM = ((n + 3 : ℕ) : ℝ) * epsM by
        push_cast; ring]
    nlinarith only [h1, heps0, heps8, hn1, hc_s]
  have h6 : epsM * ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) ≤
      ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) := by
    linarith only [mul_le_mul_of_nonneg_right hc2 (norm_nonneg A),
      mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ ‖u‖ * ‖v‖)]
  linear_combination mul_le_mul_of_nonneg_right hc1 (norm_nonneg b) +
    mul_le_mul_of_nonneg_right h6 (norm_nonneg p_hat) +
    mul_le_mul_of_nonneg_right hc4 (by positivity : 0 ≤ ‖u‖ * (|θ_hat| + |θ1_hat|)) +
    mul_le_mul_of_nonneg_right hc5 (by positivity : 0 ≤ (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖) +
    epsM * ‖x‖ * hT3B

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, intermediate `‖b‖`-kept bound `abs-for-err-msm-temp:eq`)**:
first-order bound keeping `‖b‖` with explicit $O(\varepsilon_M^2)$ remainder. -/
theorem msm_forward_error_b_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
    let S_b := ‖b‖ + (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖p_hat‖) + ‖u‖ * (|θ_hat| + |θ1_hat|)
    ‖x_hat - x‖ ≤ (epsM * ‖B⁻¹‖ / D) *
        ((1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) * ‖p_hat‖ +
          c_s * ‖u‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖) +
      msmQuadC_b n c_s epsM A u v * S_b * epsM ^ 2 := by
  dsimp only
  obtain ⟨hcore, hL_le⟩ := msm_b_quad_core hB hx hc_s heps0 heps_half hn_half hβ hmsm hsmall
  rw [msmQuadC_b_def]
  rw [msmQuadM_B_def] at hcore hsmall ⊢
  dsimp only
  set B := rankOnePerturbed A u v
  set M_B := (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * (‖A‖ + ‖u‖ * ‖v‖) * ‖B⁻¹‖
  set D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
  set Dq := 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
  have hM_nn : 0 ≤ M_B * epsM ^ 2 := by dsimp only [M_B]; positivity
  have hDq_pos : 0 < Dq := sub_pos.mpr hsmall
  have hD_pos : 0 < D := by dsimp only [D, Dq] at hDq_pos ⊢; linarith only [hDq_pos, hM_nn]
  have hinv := one_div_sub_le_add_quad (p := epsM * msmTildeC3 c_s A u v * B.l2CondNumber)
    (q := epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
    (r := M_B * epsM ^ 2) le_rfl hM_nn hsmall
  have hL_nn : 0 ≤ epsM * ((1 + c_s) * ‖b‖ + ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) *
      (‖u‖ * ‖v‖)) * ‖p_hat‖ + c_s * ‖u‖ * (|θ_hat| + |θ1_hat|) +
      msmTildeC3 c_s A u v * ‖B‖ * ‖x‖) := by
    have := msmTildeC3_nonneg hc_s A u v; positivity
  have hBinv_hm :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hL_nn) (norm_nonneg B⁻¹)
  have hfac : 0 ≤ ‖B⁻¹‖ * (M_B / (D * Dq)) * epsM ^ 2 := by dsimp only [M_B]; positivity
  linear_combination hcore + hBinv_hm + mul_le_mul_of_nonneg_left hL_le hfac

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd2` with explicit $O(\varepsilon_M^2)$
remainder)**: establishes `(eq:MSM_FerrBnd2)` in `‖x‖` plus an explicit quadratic remainder under
`epsM * msmTildeC3 * κ(B) + msmQuadM_B * epsM ^ 2 < 1`. -/
theorem msm_forward_error_quad_bound2 [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    ‖x_hat - x‖ ≤ msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ +
        msmConstC4 c_s epsM A u v * epsM * B.l2CondNumber * ‖p_hat‖ +
        msmConstC5 c_s epsM A u v * epsM * B.l2CondNumber * (|θ_hat| + |θ1_hat|) +
      msmQuadC_2 n c_s epsM A u v * (‖x‖ + ‖p_hat‖ + |θ_hat| + |θ1_hat|) * epsM ^ 2 := by
  dsimp only
  have hbq := msm_forward_error_b_quad hB hx hc_s heps0 heps_half hn_half hβ hmsm hsmall
  rw [msmQuadC_2_def, msmQuadC_b_def]
  rw [msmQuadC_b_def] at hbq
  rw [msmQuadM_B_def] at hbq hsmall ⊢
  dsimp only at hbq ⊢
  set B := rankOnePerturbed A u v
  set C_G := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
  set M_B := (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * (‖A‖ + ‖u‖ * ‖v‖) * ‖B⁻¹‖
  set D := 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber
  set Dq := 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * epsM ^ 2)
  set K_norm := ‖B‖ + ‖A‖ + ‖u‖ * ‖v‖ + ‖u‖
  have hb_le : ‖b‖ ≤ ‖B‖ * ‖x‖ := by rw [← hx]; exact l2_opNorm_toEuclideanLin_le B x
  have hDq_pos : 0 < Dq := sub_pos.mpr hsmall
  have hD_pos : 0 < D := by
    have : 0 ≤ M_B * epsM ^ 2 := by dsimp only [M_B]; positivity
    dsimp only [D, Dq] at hDq_pos ⊢; linarith only [hDq_pos, this]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  have hGp_le : ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) * ‖p_hat‖ ≤
      msmTildeC4 c_s A u v * ‖B‖ * ‖p_hat‖ := by
    rw [msmTildeC4_mul_norm c_s hB]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg p_hat)
    have hA := mul_le_mul_of_nonneg_right (by linarith only [hn1] :
      2 * c_s + 6 ≤ 2 * (n : ℝ) + 2 * c_s + 4) (norm_nonneg A)
    have huv := mul_le_mul_of_nonneg_right (by linarith only [hc_s] :
      2 * (n : ℝ) + 4 ≤ 2 * (n : ℝ) + 2 * c_s + 4) (by positivity : 0 ≤ ‖u‖ * ‖v‖)
    linarith only [hA, huv]
  have hT5 : c_s * ‖u‖ = msmTildeC5 c_s A u v * ‖B‖ := (msmTildeC5_mul_norm c_s hB).symm
  have hlin_eq : (epsM * ‖B⁻¹‖ / D) *
      ((1 + c_s) * (‖B‖ * ‖x‖) + msmTildeC4 c_s A u v * ‖B‖ * ‖p_hat‖ +
        msmTildeC5 c_s A u v * ‖B‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖) =
      msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber * ‖x‖ +
        msmConstC4 c_s epsM A u v * epsM * B.l2CondNumber * ‖p_hat‖ +
        msmConstC5 c_s epsM A u v * epsM * B.l2CondNumber * (|θ_hat| + |θ1_hat|) := by
    rw [msmConstC3_def, msmConstC4_def, msmConstC5_def, Matrix.l2CondNumber_def]
    dsimp only [D]; rw [Matrix.l2CondNumber_def]; ring
  have hS_le : ‖b‖ + (‖A‖ + ‖u‖ * ‖v‖) * (‖x‖ + ‖p_hat‖) + ‖u‖ * (|θ_hat| + |θ1_hat|) ≤
      K_norm * (‖x‖ + ‖p_hat‖ + |θ_hat| + |θ1_hat|) := by
    have hK_Bx : ‖B‖ + (‖A‖ + ‖u‖ * ‖v‖) ≤ K_norm := by
      have : 0 ≤ ‖u‖ := norm_nonneg u; dsimp only [K_norm]; linarith only [this]
    have hK_Auv : ‖A‖ + ‖u‖ * ‖v‖ ≤ K_norm := by
      have h0 : 0 ≤ ‖B‖ + ‖u‖ := by positivity
      dsimp only [K_norm]; linarith only [h0]
    have hK_u : ‖u‖ ≤ K_norm := by
      have h0 : 0 ≤ ‖B‖ + ‖A‖ + ‖u‖ * ‖v‖ := by positivity
      dsimp only [K_norm]; linarith only [h0]
    have hx2 : ‖b‖ + (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ ≤ K_norm * ‖x‖ := by
      have hm := mul_le_mul_of_nonneg_right hK_Bx (norm_nonneg x)
      linarith only [hb_le, hm, show (‖B‖ + (‖A‖ + ‖u‖ * ‖v‖)) * ‖x‖ =
        ‖B‖ * ‖x‖ + (‖A‖ + ‖u‖ * ‖v‖) * ‖x‖ by ring]
    have hp := mul_le_mul_of_nonneg_right hK_Auv (norm_nonneg p_hat)
    have ht := mul_le_mul_of_nonneg_right hK_u (by positivity : 0 ≤ |θ_hat| + |θ1_hat|)
    linear_combination hx2 + hp + ht
  have hlin_le : (1 + c_s) * ‖b‖ +
      ((2 * c_s + 6) * ‖A‖ + (2 * (n : ℝ) + 4) * (‖u‖ * ‖v‖)) * ‖p_hat‖ +
      c_s * ‖u‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖ ≤
      (1 + c_s) * (‖B‖ * ‖x‖) + msmTildeC4 c_s A u v * ‖B‖ * ‖p_hat‖ +
        msmTildeC5 c_s A u v * ‖B‖ * (|θ_hat| + |θ1_hat|) + msmTildeC3 c_s A u v * ‖B‖ * ‖x‖ := by
    have h1 := mul_le_mul_of_nonneg_left hb_le (by linarith only [hc_s] : 0 ≤ 1 + c_s)
    rw [← hT5]; linarith only [h1, hGp_le]
  have hm1 := mul_le_mul_of_nonneg_left hlin_le
    (div_nonneg (mul_nonneg heps0 (norm_nonneg B⁻¹)) hD_pos.le)
  have hCb_nn : 0 ≤ ‖B⁻¹‖ * (C_G / Dq + (((n : ℝ) + c_s + 2) * M_B) / (D * Dq)) := by
    have : 0 ≤ C_G := by dsimp only [C_G]; positivity
    have : 0 ≤ M_B := by dsimp only [M_B]; positivity
    positivity
  have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hCb_nn) (sq_nonneg epsM)
  linear_combination hbq + hm1 + hm2 + hlin_eq

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, `eq:MSM_FerrBnd` with explicit $O(\varepsilon_M^2)$
remainder)**: under `msmConstC3 * epsM * κ(B) + C_2 * epsM ^ 2 < 1` (`## Formalization Notes`,
item 1), establishes `(eq:MSM_FerrBnd)` in `‖x_hat‖` plus an explicit quadratic remainder. -/
theorem msm_forward_error_quad_bound [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat x : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b)
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM)
    (hsmall : epsM * msmTildeC3 c_s A u v * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2 < 1)
    (h3q : msmConstC3 c_s epsM A u v * epsM * (rankOnePerturbed A u v).l2CondNumber +
      msmQuadC_2 n c_s epsM A u v * epsM ^ 2 < 1) :
    let B := rankOnePerturbed A u v
    let D3 := 1 - msmConstC3 c_s epsM A u v * epsM * B.l2CondNumber
    ‖x_hat - x‖ ≤ (epsM * B.l2CondNumber / D3) *
        (msmConstC3 c_s epsM A u v * ‖x_hat‖ + msmConstC4 c_s epsM A u v * ‖p_hat‖ +
          msmConstC5 c_s epsM A u v * (|θ_hat| + |θ1_hat|)) +
      msmQuadC_3 n c_s epsM A u v * (‖x_hat‖ + ‖p_hat‖ + |θ_hat| + |θ1_hat|) * epsM ^ 2 := by
  dsimp only
  have h2 := msm_forward_error_quad_bound2 hB hx hc_s heps0 heps_half hn_half hβ hmsm hsmall
  set B := rankOnePerturbed A u v
  have hM_nn : 0 ≤ msmQuadM_B n c_s A u v := msmQuadM_B_nonneg hc_s A u v
  have hDq_pos : 0 < 1 - (epsM * msmTildeC3 c_s A u v * B.l2CondNumber +
      msmQuadM_B n c_s A u v * epsM ^ 2) := sub_pos.mpr hsmall
  have hD_nn : 0 ≤ 1 - epsM * msmTildeC3 c_s A u v * B.l2CondNumber := by
    have : 0 ≤ msmQuadM_B n c_s A u v * epsM ^ 2 := by positivity
    linarith only [hDq_pos, this]
  have hC2_nn : 0 ≤ msmQuadC_2 n c_s epsM A u v := msmQuadC_2_nonneg hc_s A u v hsmall
  rw [msmQuadC_3_def]
  exact (msm_xhat_quad_from_x (C_2 := msmQuadC_2 n c_s epsM A u v) heps0 heps_half
    (msmConstC3_nonneg hc_s hD_nn) (msmConstC4_nonneg hc_s hD_nn)
    (msmConstC5_nonneg hc_s hD_nn) (msmConstC3_le_msmConstC6Repaired hc_s hD_nn)
    (msmConstC4_le_msmConstC6Repaired hc_s hD_nn) (msmConstC5_le_msmConstC6Repaired hc_s hD_nn)
    (Matrix.l2CondNumber_nonneg B) hC2_nn (norm_nonneg p_hat)
    (add_nonneg (abs_nonneg θ_hat) (abs_nonneg θ1_hat)) h3q
    (h2.trans_eq (by ring))).trans_eq (by ring)

private lemma quad_C2_le {a b c D Dq : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 1 / 2 ≤ D) (hDq : 1 / 2 ≤ Dq) :
    0 ≤ a * (b / Dq + c / (D * Dq)) ∧ a * (b / Dq + c / (D * Dq)) ≤ a * (2 * b + 4 * c) := by
  have hDq_pos : (0 : ℝ) < Dq := by linarith only [hDq]
  have hD_pos : (0 : ℝ) < D := by linarith only [hD]
  refine ⟨mul_nonneg ha (add_nonneg (div_nonneg hb hDq_pos.le)
    (div_nonneg hc (mul_pos hD_pos hDq_pos).le)), ?_⟩
  have h1 : b / Dq ≤ 2 * b :=
    (div_le_div_of_nonneg_left hb (by norm_num : (0 : ℝ) < 1 / 2) hDq).trans_eq (by ring)
  have h2 : c / (D * Dq) ≤ 4 * c :=
    (div_le_div_of_nonneg_left hc (by norm_num : (0 : ℝ) < 1 / 4)
      (by nlinarith only [hD, hDq])).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha

private lemma quad_C3_le {C2 C2_hi κ c6 C6_hi D3 D3q : ℝ} (hC2_nn : 0 ≤ C2)
    (hC2_le : C2 ≤ C2_hi) (hκ : 0 ≤ κ) (hc6_nn : 0 ≤ c6) (hc6_le : c6 ≤ C6_hi)
    (hD3 : 1 / 2 ≤ D3) (hD3q : 1 / 4 ≤ D3q) :
    C2 / D3q + (C2 * ((1 / 2 : ℝ) * κ * c6)) / (D3 * D3q) ≤
      4 * C2_hi + 8 * (C2_hi * ((1 / 2 : ℝ) * κ * C6_hi)) := by
  have hC2_hi_nn : 0 ≤ C2_hi := hC2_nn.trans hC2_le
  have h1 : C2 / D3q ≤ 4 * C2_hi :=
    ((div_le_div_of_nonneg_right hC2_le (by linarith only [hD3q])).trans
      (div_le_div_of_nonneg_left hC2_hi_nn (by norm_num : (0 : ℝ) < 1 / 4) hD3q)).trans_eq
        (by ring)
  have hnum : C2 * ((1 / 2 : ℝ) * κ * c6) ≤ C2_hi * ((1 / 2 : ℝ) * κ * C6_hi) :=
    mul_le_mul hC2_le (mul_le_mul_of_nonneg_left hc6_le (by positivity))
      (by positivity) hC2_hi_nn
  have h2 : (C2 * ((1 / 2 : ℝ) * κ * c6)) / (D3 * D3q) ≤
      8 * (C2_hi * ((1 / 2 : ℝ) * κ * C6_hi)) :=
    ((div_le_div_of_nonneg_right hnum (by nlinarith only [hD3, hD3q])).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg hC2_hi_nn (mul_nonneg (mul_nonneg (by norm_num) hκ) (hc6_nn.trans hc6_le)))
        (by norm_num : (0 : ℝ) < 1 / 8) (by nlinarith only [hD3, hD3q]))).trans_eq (by ring)
  exact add_le_add h1 h2

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, general `Asymptotics.IsBigO` form)**: establishes both
`(eq:MSM_FerrBnd2)` and `(eq:MSM_FerrBnd)` eventually as `ε → 0⁺` with uniform quadratic factors
`rem2, rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2)`. -/
theorem msm_forward_error_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε) :
    let B := rankOnePerturbed A u v
    ∃ rem2 rem : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        0 ≤ rem2 ε ∧ 0 ≤ rem ε ∧
        ‖x_hat ε - x‖ ≤ msmConstC3 c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
          msmConstC4 c_s ε A u v * ε * B.l2CondNumber * ‖p_hat ε‖ +
          msmConstC5 c_s ε A u v * ε * B.l2CondNumber * (|θ_hat ε| + |θ1_hat ε|) +
          rem2 ε * (‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) ∧
        ‖x_hat ε - x‖ ≤
          (ε * B.l2CondNumber / (1 - msmConstC3 c_s ε A u v * ε * B.l2CondNumber)) *
            (msmConstC3 c_s ε A u v * ‖x_hat ε‖ + msmConstC4 c_s ε A u v * ‖p_hat ε‖ +
              msmConstC5 c_s ε A u v * (|θ_hat ε| + |θ1_hat ε|)) +
          rem ε * (‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|)) ∧
      rem2 =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧ rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  dsimp only
  let B := rankOnePerturbed A u v
  let C_G : ℝ := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 212
  let M_B : ℝ := msmQuadM_B n c_s A u v
  let K_norm : ℝ := ‖B‖ + ‖A‖ + ‖u‖ * ‖v‖ + ‖u‖
  let C2_hi : ℝ := ‖B⁻¹‖ * K_norm * (2 * C_G + 4 * (((n : ℝ) + c_s + 2) * M_B))
  let C6_hi : ℝ := 2 * (1 + c_s + max (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v))
  let C_hi : ℝ := 4 * C2_hi + 8 * (C2_hi * ((1 / 2 : ℝ) * B.l2CondNumber * C6_hi))
  have hM_nn : 0 ≤ M_B := msmQuadM_B_nonneg hc_s A u v
  have hC2_nn : 0 ≤ C2_hi := by dsimp only [C2_hi, K_norm, C_G]; positivity
  have hChi_nn : 0 ≤ C_hi := by
    have h4 := msmTildeC4_nonneg hc_s A u v
    have h6 : 0 ≤ C6_hi := by
      dsimp only [C6_hi]; linarith [le_max_left (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)]
    have := Matrix.l2CondNumber_nonneg B; dsimp only [C_hi]; positivity
  have hC2_ev : ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ), C2_hi * ε ^ 2 ≤ 1 / 4 := by
    have hmem : Set.Ico (0 : ℝ) (1 / (4 * C2_hi + 1)) ∈ 𝓝[≥] (0 : ℝ) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio (1 / (4 * C2_hi + 1)), isOpen_Iio, Set.mem_Iio.mpr (by positivity),
        fun t ht ↦ ⟨ht.2, ht.1⟩⟩
    filter_upwards [hmem] with ε ⟨h0, hlt⟩
    have hε1 : ε ≤ 1 :=
      hlt.le.trans ((div_le_one (by positivity)).mpr (by linarith only [hC2_nn]))
    have hmul : (4 * C2_hi + 1) * ε ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlt.le
    nlinarith only [h0, hε1, hmul]
  refine ⟨fun ε ↦ C2_hi * ε ^ 2, fun ε ↦ C_hi * ε ^ 2, ?_,
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left C2_hi,
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left C_hi⟩
  filter_upwards [eventually_msm_quad_domain n hc_s A u v, hC2_ev, hβ, hmsm] with
    ε ⟨h0, hhalf, hnhalf, hpq, hc3⟩ hC2_eps hβε hmsme
  have hsmall : ε * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * ε ^ 2 < 1 := by
    linarith only [hpq]
  have h2 := msm_forward_error_quad_bound2 hB hx hc_s h0 hhalf hnhalf hβε hmsme hsmall
  let D : ℝ := 1 - ε * msmTildeC3 c_s A u v * B.l2CondNumber
  let Dq : ℝ := 1 - (ε * msmTildeC3 c_s A u v * B.l2CondNumber + M_B * ε ^ 2)
  let C_2 : ℝ := msmQuadC_2 n c_s ε A u v
  have hC2_eq : C_2 = ‖B⁻¹‖ * K_norm * (C_G / Dq + (((n : ℝ) + c_s + 2) * M_B) / (D * Dq)) := by
    dsimp only [C_2, B, K_norm, C_G, M_B, D, Dq]
    rw [msmQuadC_2_def, msmQuadC_b_def]
    dsimp only; ring
  have hDq_ge : 1 / 2 ≤ Dq := by dsimp only [Dq]; linarith only [hpq]
  have hD_ge : 1 / 2 ≤ D := by
    have : 0 ≤ M_B * ε ^ 2 := mul_nonneg hM_nn (sq_nonneg ε)
    dsimp only [D, Dq] at hDq_ge ⊢; linarith only [hDq_ge, this]
  obtain ⟨hC2_nn', hC2_le⟩ := quad_C2_le
    (by dsimp only [K_norm]; positivity : 0 ≤ ‖B⁻¹‖ * K_norm)
    (by dsimp only [C_G]; positivity : 0 ≤ C_G)
    (mul_nonneg (by positivity) hM_nn : 0 ≤ ((n : ℝ) + c_s + 2) * M_B) hD_ge hDq_ge
  rw [← hC2_eq] at hC2_nn' hC2_le
  have h3q : msmConstC3 c_s ε A u v * ε * B.l2CondNumber + C_2 * ε ^ 2 < 1 := by
    have := mul_le_mul_of_nonneg_right hC2_le (sq_nonneg ε); linarith only [hc3, hC2_eps, this]
  have h3 := msm_forward_error_quad_bound hB hx hc_s h0 hhalf hnhalf hβε hmsme hsmall h3q
  rw [msmQuadC_3_def] at h3
  dsimp only at h3
  have hD3_ge : 1 / 2 ≤ 1 - msmConstC3 c_s ε A u v * ε * B.l2CondNumber := by linarith only [hc3]
  have hD3q_ge : 1 / 4 ≤ 1 - (msmConstC3 c_s ε A u v * ε * B.l2CondNumber + C_2 * ε ^ 2) := by
    have := mul_le_mul_of_nonneg_right hC2_le (sq_nonneg ε); linarith only [hc3, hC2_eps, this]
  have hC6_le : msmConstC6Repaired c_s ε A u v ≤ C6_hi := by
    rw [msmConstC6Repaired_def]
    have hnum : 0 ≤ 1 + c_s + max (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v) := by
      linarith only [hc_s, msmTildeC4_nonneg hc_s A u v,
        le_max_left (msmTildeC4 c_s A u v) (msmTildeC5 c_s A u v)]
    exact (div_le_div_of_nonneg_left hnum (by norm_num : (0 : ℝ) < 1 / 2) hD_ge).trans_eq
      (by dsimp only [C6_hi]; ring)
  have hC3_le := quad_C3_le hC2_nn' hC2_le (Matrix.l2CondNumber_nonneg B)
    (msmConstC6Repaired_nonneg hc_s (by linarith only [hD_ge])) hC6_le hD3_ge hD3q_ge
  have hQ2_nn : 0 ≤ ‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε| := by positivity
  have hQ3_nn : 0 ≤ ‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε| := by positivity
  have hm2 : C_2 * (‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) * ε ^ 2 ≤
      C2_hi * ε ^ 2 * (‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le hQ2_nn)
      (sq_nonneg ε)).trans_eq (by ring)
  have hm3 : (C_2 / (1 - (msmConstC3 c_s ε A u v * ε * B.l2CondNumber + C_2 * ε ^ 2)) +
      C_2 * ((1 / 2 : ℝ) * B.l2CondNumber * msmConstC6Repaired c_s ε A u v) /
        ((1 - msmConstC3 c_s ε A u v * ε * B.l2CondNumber) *
          (1 - (msmConstC3 c_s ε A u v * ε * B.l2CondNumber + C_2 * ε ^ 2)))) *
      (‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) * ε ^ 2 ≤
      C_hi * ε ^ 2 * (‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3_le hQ3_nn)
      (sq_nonneg ε)).trans_eq (by ring)
  have hb2 : ‖x_hat ε - x‖ ≤ msmConstC3 c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
      msmConstC4 c_s ε A u v * ε * B.l2CondNumber * ‖p_hat ε‖ +
      msmConstC5 c_s ε A u v * ε * B.l2CondNumber * (|θ_hat ε| + |θ1_hat ε|) +
      C2_hi * ε ^ 2 * (‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) := by
    dsimp only [B, C_2] at h2 hm2 ⊢; linarith only [h2, hm2]
  have hb3 : ‖x_hat ε - x‖ ≤
      (ε * B.l2CondNumber / (1 - msmConstC3 c_s ε A u v * ε * B.l2CondNumber)) *
        (msmConstC3 c_s ε A u v * ‖x_hat ε‖ + msmConstC4 c_s ε A u v * ‖p_hat ε‖ +
          msmConstC5 c_s ε A u v * (|θ_hat ε| + |θ1_hat ε|)) +
      C_hi * ε ^ 2 * (‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) := by
    dsimp only [B, C_2] at h3 hm3 ⊢; linarith only [h3, hm3]
  exact ⟨mul_nonneg hC2_nn (sq_nonneg ε), mul_nonneg hChi_nn (sq_nonneg ε), hb2, hb3⟩

/-- **Theorem 4.3 (`thm:MSM_FerrBnd`, additive `Asymptotics.IsBigO` form under eventual
boundedness)**: when `‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|` is eventually bounded above
as `ε → 0⁺`, both forward error excesses above `(eq:MSM_FerrBnd2)` and `(eq:MSM_FerrBnd)` are
`O(ε ^ 2)`. -/
theorem msm_forward_error_isBigO_of_bounded [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b x : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    (hx : (rankOnePerturbed A u v).toEuclideanLin x = b) {c_s : ℝ} (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≥] (0 : ℝ))
      (fun ε ↦ ‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|)) :
    let B := rankOnePerturbed A u v
    (fun ε ↦ max 0 (‖x_hat ε - x‖ -
      (msmConstC3 c_s ε A u v * ε * B.l2CondNumber * ‖x‖ +
        msmConstC4 c_s ε A u v * ε * B.l2CondNumber * ‖p_hat ε‖ +
        msmConstC5 c_s ε A u v * ε * B.l2CondNumber * (|θ_hat ε| + |θ1_hat ε|)))) =O[𝓝[≥] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ max 0 (‖x_hat ε - x‖ -
        (ε * B.l2CondNumber / (1 - msmConstC3 c_s ε A u v * ε * B.l2CondNumber)) *
          (msmConstC3 c_s ε A u v * ‖x_hat ε‖ + msmConstC4 c_s ε A u v * ‖p_hat ε‖ +
            msmConstC5 c_s ε A u v * (|θ_hat ε| + |θ1_hat ε|)))) =O[𝓝[≥] (0 : ℝ)]
          (fun ε ↦ ε ^ 2) := by
  dsimp only
  obtain ⟨rem2, rem, hev, hO2, hO⟩ := msm_forward_error_isBigO hB hx hc_s hβ hmsm
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨K2, hK2⟩ := Asymptotics.isBigO_iff.mp hO2
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hO
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨max K2 0 * (‖x‖ + max M 0), ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨max K 0 * max M 0, ?_⟩⟩
  · filter_upwards [hev, hM, hK2] with ε ⟨_, _, hb2, _⟩ hMε hK2ε
    change ‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε| ≤ M at hMε
    have hQ2_le : ‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε| ≤ ‖x‖ + max M 0 := by
      have : 0 ≤ ‖x_hat ε‖ := norm_nonneg _; linarith only [this, hMε, le_max_left M 0]
    have hr_le : rem2 ε ≤ max K2 0 * ε ^ 2 := by
      have h1 := hK2ε.trans (mul_le_mul_of_nonneg_right (le_max_left K2 0) (norm_nonneg _))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at h1
      exact (le_abs_self _).trans h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (sq_nonneg ε)]
    have hm : rem2 ε * (‖x‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) ≤
        max K2 0 * (‖x‖ + max M 0) * ε ^ 2 :=
      (mul_le_mul hr_le hQ2_le (by positivity) (by positivity)).trans_eq (by ring)
    exact max_le (by positivity) (by linarith only [hb2, hm])
  · filter_upwards [hev, hM, hK] with ε ⟨_, _, _, hb3⟩ hMε hKε
    change ‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε| ≤ M at hMε
    have hr_le : rem ε ≤ max K 0 * ε ^ 2 := by
      have h1 := hKε.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at h1
      exact (le_abs_self _).trans h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (sq_nonneg ε)]
    have hm : rem ε * (‖x_hat ε‖ + ‖p_hat ε‖ + |θ_hat ε| + |θ1_hat ε|) ≤
        max K 0 * max M 0 * ε ^ 2 :=
      (mul_le_mul hr_le (le_trans hMε (le_max_left M 0)) (by positivity)
        (by positivity)).trans_eq (by ring)
    exact max_le (by positivity) (by linarith only [hb3, hm])

end Theorem43Quad

end Papers.arxiv_2609_12266
