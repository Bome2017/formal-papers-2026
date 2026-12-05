module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.ConeAlgebra
public import Papers.arxiv_2608_19160.ConeBarrier
public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.DirectTail
public import Papers.arxiv_2608_19160.LocalCertificate
public import Papers.arxiv_2608_19160.PostBarrier

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Completion of Proof II (Jacobi Phase Space, Cone Barrier, and Post-Barrier Monotonicity)

This module joins the common local modular certificate (`LocalCertificate`) on `0 < t ≤ 0.022`,
the certified compact all-contact cone barrier (`ConeBarrier`) on `0.5932 ≤ L ≤ 0.80`, and the
post-barrier monotonicity theorem (`PostBarrier`) on `L ≥ 0.80` (via `ConeAlgebra`) to give the
second complete proof of the Csordas--Dimitrov conjecture `(log f)''(t) < 0` for every `t > 0`.

## Main declarations

- `Papers.«arxiv-2608.19160».quarticF_neg_of_ge_handoff`: `quarticF (clockDefectDelta L) L < 0`
  for every `L ≥ 0.5932`.
- `Papers.«arxiv-2608.19160».csordas_dimitrov_proofII`: Proof II of Theorem 1.1
  (`deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0` for every `t > 0`).

## Source correspondence

- `csordas_dimitrov_arxiv.tex` (`arXiv:2608.19160`):
  - Section 5.7 (closing paragraph, `\eqref{eq:Fto080}`, `\eqref{eq:Fallpost}`) and Theorem 1.1
    (`\label{thm:main}`, `\eqref{eq:CD}`): `quarticF_neg_of_ge_handoff`,
    `csordas_dimitrov_proofII`.
-/

public section

namespace Papers.arxiv_2608_19160

/-- Along the physical Jacobi trajectory, the reduced quartic satisfies
`F(δ(L); L) < 0` for every `L ≥ 0.5932`, combining the compact cone-barrier certificate on
`[0.5932, 0.80]` with the post-barrier monotonicity bound on `[0.80, ∞)`. -/
theorem quarticF_neg_of_ge_handoff {L : ℝ} (hL : (5932 / 10000 : ℝ) ≤ L) :
    quarticF (clockDefectDelta L) L < 0 := by
  by_cases h : L ≤ 8 / 10
  · exact quarticF_neg_on_compact_interval hL h
  · push Not at h
    have hLpos : 0 < L := by linarith
    have hB0 : 0 < firstLevelB0 (L / 4) := firstLevelB0_pos_of_ge_handoff (by linarith)
    have hH : 0 < firstLevelH L := by
      have hrel := firstLevelB0_eq_four_mul_L_mul_H hLpos
      nlinarith
    have hδ : clockDefectDelta L ∈ Set.Ioo 0 1 := clockDefectDelta_mem_Ioo hLpos hH
    exact quarticF_neg_post_barrier hδ.1.le hδ.2.le h.le

/-- Proof II of the Csordas--Dimitrov conjecture: `(log f)''(t) < 0` for every `t > 0`, obtained
by joining the common local certificate on `(0, 0.022]` with the Jacobi phase-space cone barrier
on `0.5932 ≤ 4√t ≤ 0.80` and post-barrier monotonicity on `4√t ≥ 0.80`. -/
theorem csordas_dimitrov_proofII {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0 := by
  by_cases h : t ≤ 22 / 1000
  · exact local_certificate_main ht h
  · push Not at h
    set L : ℝ := 4 * Real.sqrt t with hL_def
    have hLpos : 0 < L := by
      rw [hL_def]
      positivity
    have ht_eq : (L / 4) ^ 2 = t := by
      rw [hL_def]
      have : 4 * Real.sqrt t / 4 = Real.sqrt t := by ring
      rw [this, Real.sq_sqrt ht.le]
    have hL_ge : (5932 / 10000 : ℝ) ≤ L := by
      have hsq : ((5932 / 10000 : ℝ) / 4) ^ 2 < t := by
        have hgap : ((5932 / 10000 : ℝ) / 4) ^ 2 < 22 / 1000 := by norm_num
        linarith
      have hsqrt : (5932 / 10000 : ℝ) / 4 ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (5932 / 10000 : ℝ) / 4)]
        exact Real.sqrt_le_sqrt hsq.le
      rw [hL_def]
      linarith
    have hB0 : 0 < firstLevelB0 (L / 4) := firstLevelB0_pos_of_ge_handoff (by linarith)
    have hH : 0 < firstLevelH L := by
      have hrel := firstLevelB0_eq_four_mul_L_mul_H hLpos
      nlinarith
    rw [← ht_eq, deriv_deriv_log_laguerreF_neg_iff_quarticF_neg hLpos hH]
    exact quarticF_neg_of_ge_handoff hL_ge

end Papers.arxiv_2608_19160
