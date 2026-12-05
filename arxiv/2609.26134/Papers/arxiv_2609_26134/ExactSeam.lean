module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.MomentsAndDelta
public import Papers.arxiv_2609_26134.ExactSeamCore
public import Papers.arxiv_2609_26134.ExactSeamSound
public import Papers.arxiv_2609_26134.ExactSeamSmall
public import Papers.arxiv_2609_26134.ExactSeamBridges
public import Papers.arxiv_2609_26134.ExactSeamRatioBridges
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Full Exact Seam Certificate ($0 \le n \le 1200$)

This module isolates the single kernel evaluation `seam_kernel_ok : runSeamCheck = true` and
joins `ExactSeamSmall` ($0 \le n \le 80$) with `ExactSeamSound` / `ExactSeamBridges` /
`ExactSeamRatioBridges` ($81 \le n \le 1200$) to establish all finite-range seam theorems and the
numerical displays of Computation A.2 (`comp:seam`) and Computation A.3
(`comp:vals`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Normalised forest count**: $1.647767 \le a_n$ ($2 \le n \le 1200$), $a_n \le 17 / 10$
  ($81 \le n \le 1200$), and $a_n \le 5 / 2$ ($1 \le n \le 1200$, equality nowhere).
* **Component moments and degree-square**: $\mathbf{E}[c_n] \le 2$ ($1 \le n \le 1200$),
  $\mathbf{E}[c_j] \le 1.5604$ ($41 \le j \le 700$), $1.4819 \le \mathbf{E}[c_n] \le 1.538952$
  and $\mathbf{E}[c_n^2] \le 2.9123$ ($651 \le n \le 1200$), and $\mathbf{E}[D_n] \ge 5 n - 29 / 2$
  ($24 \le n \le 650$).
* **Exact pair-orbit ratios and seam computation**: strict `StrictAdjOrbitIneq n`
  ($3 \le n \le 1200$) with strictly decreasing adjacent ratio (attaining its maximum $7 / 9$ at
  $n = 3$), strict `StrictDisOrbitIneq n` ($4 \le n \le 1200$) with strictly increasing disjoint
  ratio (satisfying $0.999999305561 < \mathrm{disRatio}(1200) < 0.999999305562$), the exact
  $\Delta$-gap identities on $4 \le n \le 1200$ (`\label{comp:seam}`), and the nine-decimal
  displays at $n = 4, 40, 41, 80, 651$ (`\label{comp:vals}`).
-/

public section

namespace Papers.arxiv_2609_26134

/-! ### Kernel evaluation and leaf extraction -/

private theorem seam_kernel_ok : runSeamCheck = true := by
  exact Eq.refl true

private theorem seam_leaf_ok {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200) :
    let tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
    let r := getVal 0 11 tr n
    LeafBoundsOk n r ∧
      leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true :=
  (runSeamCheck_sound seam_kernel_ok).1 n hn1 hn12

private theorem seam_adj_step_ok {n : ℕ} (hn81 : 81 ≤ n) (hn12 : n < 1200) :
    let tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
    adjStepOk (getVal 0 11 tr n) (getVal 0 11 tr (n + 1)) = true :=
  (runSeamCheck_sound seam_kernel_ok).2 n hn81 hn12

/-! ### Normalised forest counts on `1 ≤ n ≤ 1200` -/

/-- Exact lower bound $1.647767 \le a_n$ for all $2 \le n \le 1200$. -/
theorem normForestCount_ge_1200 {n : ℕ} (hn2 : 2 ≤ n) (hn12 : n ≤ 1200) :
    (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount n := by
  by_cases hn80 : n ≤ 80
  · exact normForestCount_ge_small hn2 hn80
  · have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
    exact leaf_normForestCount_ge (by omega) hn12 h.1 h.2

/-- Exact upper bound $a_n \le 17 / 10$ for all $81 \le n \le 1200$. -/
theorem normForestCount_le_1200 {n : ℕ} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200) :
    normForestCount n ≤ 17 / 10 := by
  have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
  exact leaf_normForestCount_le hn81 hn12 h.1 h.2

/-- Strict maximality bound $a_n < 19 / 8$ for all $1 \le n \le 1200$ with $n \ne 4$
(`\label{cor:52}`). -/
theorem normForestCount_lt_nineteen_eighths_1200 {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200)
    (hne4 : n ≠ 4) : normForestCount n < 19 / 8 := by
  have h := seam_leaf_ok hn1 hn12
  by_cases hn80 : n ≤ 80
  · exact leaf_normForestCount_lt_nineteen_eighths hn1 hn80 hne4 h.1 h.2
  · exact (leaf_normForestCount_le (by omega) hn12 h.1 h.2).trans_lt (by norm_num)

/-- Strict upper bound $a_n < 5 / 2$ for all $1 \le n \le 1200$ (`\label{cor:52}`). -/
theorem normForestCount_lt_five_halves_1200 {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200) :
    normForestCount n < 5 / 2 := by
  by_cases hn4 : n = 4
  · subst hn4; rw [normForestCount_four_eq]; norm_num
  · exact (normForestCount_lt_nineteen_eighths_1200 hn1 hn12 hn4).trans (by norm_num)

/-- Non-strict upper bound $a_n \le 5 / 2$ for all $1 \le n \le 1200$. -/
theorem normForestCount_le_five_halves_1200 {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200) :
    normForestCount n ≤ 5 / 2 :=
  (normForestCount_lt_five_halves_1200 hn1 hn12).le

/-! ### Component moments and degree-square bounds on finite seam ranges -/

/-- Exact component-mean upper bound $\mathbf{E}[c_n] \le 2$ for all $1 \le n \le 1200$. -/
theorem meanComp_le_two_1200 {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200) : meanComp n ≤ 2 := by
  by_cases hn80 : n ≤ 80
  · exact meanComp_le_two_small hn1 hn80
  · have h := seam_leaf_ok hn1 hn12
    exact leaf_meanComp_le_two (by omega) hn12 h.1 h.2

/-- Exact component-mean tail bound $\mathbf{E}[c_j] \le 1.5604$ for $41 \le j \le 700$
(`\label{cor:M}`). -/
theorem meanComp_le_tail_700 {j : ℕ} (hj41 : 41 ≤ j) (hj700 : j ≤ 700) :
    meanComp j ≤ 15604 / 10 ^ 4 := by
  by_cases hj80 : j ≤ 80
  · exact meanComp_le_tail_small hj41 hj80
  · have h := seam_leaf_ok (by omega : 1 ≤ j) (by omega)
    exact leaf_meanComp_le_tail (by omega) hj700 h.1 h.2

/-- Two-sided component-mean bounds $1.4819 \le \mathbf{E}[c_n] \le 1.538952$ for
$651 \le n \le 1200$. -/
theorem meanComp_bounds_651_1200 {n : ℕ} (hn651 : 651 ≤ n) (hn12 : n ≤ 1200) :
    (14819 / 10 ^ 4 : ℝ) ≤ meanComp n ∧ meanComp n ≤ 1538952 / 10 ^ 6 := by
  have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
  exact leaf_meanComp_bounds_651 hn651 hn12 h.1 h.2

/-- Second-moment upper bound $\mathbf{E}[c_n^2] \le 2.9123$ for $651 \le n \le 1200$. -/
theorem secondMomentComp_le_651_1200 {n : ℕ} (hn651 : 651 ≤ n) (hn12 : n ≤ 1200) :
    secondMomentComp n ≤ 29123 / 10 ^ 4 := by
  have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
  exact leaf_secondMomentComp_le_651 hn651 hn12 h.1 h.2

/-- Exact degree-square lower bound $\mathbf{E}[D_n] \ge 5 n - 29 / 2$ for $24 \le n \le 650$. -/
theorem meanDegSq_ge_650 {n : ℕ} (hn24 : 24 ≤ n) (hn650 : n ≤ 650) :
    5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := by
  by_cases hn80 : n ≤ 80
  · exact meanDegSq_ge_small hn24 hn80
  · have h := seam_leaf_ok (by omega : 1 ≤ n) (by omega)
    exact leaf_meanDegSq_ge (by omega) hn650 h.1 h.2

/-! ### Orbit inequalities and ratio monotonicity on `n ≤ 1200` (`\label{comp:seam}`) -/

/-- Strict adjacent-orbit negative correlation for all $3 \le n \le 1200$ (`\label{comp:seam}`). -/
theorem strictAdjOrbitIneq_1200 {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 1200) :
    StrictAdjOrbitIneq n := by
  by_cases hn80 : n ≤ 80
  · exact strictAdjOrbitIneq_small hn3 hn80
  · have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
    exact leaf_strictAdjOrbitIneq (by omega) hn12 h.1 h.2

/-- Strict disjoint-orbit negative correlation for all $4 \le n \le 1200$ (`\label{comp:seam}`). -/
theorem strictDisOrbitIneq_1200 {n : ℕ} (hn4 : 4 ≤ n) (hn12 : n ≤ 1200) :
    StrictDisOrbitIneq n := by
  by_cases hn80 : n ≤ 80
  · exact strictDisOrbitIneq_small hn4 hn80
  · have h := seam_leaf_ok (by omega : 1 ≤ n) hn12
    exact leaf_strictDisOrbitIneq (by omega) hn12 h.1 h.2

private theorem adjRatio_step_1200 {m : ℕ} (hm4 : 4 ≤ m) (hm12 : m ≤ 1200) :
    adjForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2 <
      adjForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2 := by
  by_cases hm80 : m ≤ 80
  · exact adjRatio_strict_anti_small.1 m hm4 hm80
  · by_cases hm81 : m = 81
    · subst hm81
      have h80 := adjRatio_strict_anti_small.2
      have h81l := seam_leaf_ok (n := 81) (by omega) (by omega)
      have h81 := (leaf_bridge_81 h81l.1 h81l.2).1
      have hm_le : 7530 * (adjForestCount 81 * forestCount 81 * (edgeForestCount 80) ^ 2) <
          7530 * (adjForestCount 80 * forestCount 80 * (edgeForestCount 81) ^ 2) := by
        have h1 : 10 ^ 4 * (adjForestCount 81 * forestCount 81) <
            7530 * (edgeForestCount 81) ^ 2 := h81
        have h2 : 7530 * (edgeForestCount 80) ^ 2 <
            10 ^ 4 * (adjForestCount 80 * forestCount 80) := h80
        have h1' : (10 ^ 4 * (adjForestCount 81 * forestCount 81)) * (edgeForestCount 80) ^ 2 ≤
            (7530 * (edgeForestCount 81) ^ 2) * (edgeForestCount 80) ^ 2 :=
          Nat.mul_le_mul_right _ h1.le
        have h2' : (7530 * (edgeForestCount 80) ^ 2) * (edgeForestCount 81) ^ 2 <
            (10 ^ 4 * (adjForestCount 80 * forestCount 80)) * (edgeForestCount 81) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right h2 (pow_pos (edgeForestCount_pos (by omega)) 2)
        have h1_lt : (10 ^ 4 * (adjForestCount 81 * forestCount 81)) * (edgeForestCount 80) ^ 2 <
            (7530 * (edgeForestCount 81) ^ 2) * (edgeForestCount 80) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right h1 (pow_pos (edgeForestCount_pos (by omega)) 2)
        have hcomb : 10 ^ 4 * (adjForestCount 81 * forestCount 81 * (edgeForestCount 80) ^ 2) <
            10 ^ 4 * (adjForestCount 80 * forestCount 80 * (edgeForestCount 81) ^ 2) := by
          nlinarith only [h1_lt, h2']
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hcomb) (by norm_num)
      exact Nat.lt_of_mul_lt_mul_left hm_le
    · have hprev : 81 ≤ m - 1 := by omega
      have hprev_lt : m - 1 < 1200 := by omega
      have ha := seam_leaf_ok (by omega : 1 ≤ m - 1) (by omega)
      have hb := seam_leaf_ok (by omega : 1 ≤ m) hm12
      have hstep := seam_adj_step_ok hprev hprev_lt
      rw [show m - 1 + 1 = m by omega] at hstep
      exact (adjStepOk_extract (by omega) hm12 (seamTree_getVal_n_eq (by omega))
        (seamTree_getVal_n_eq hm12) ha.1 hb.1 ha.2 hb.2 hstep).1

private theorem disRatio_step_1200 {m : ℕ} (hm5 : 5 ≤ m) (hm12 : m ≤ 1200) :
    disForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2 <
      disForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2 := by
  by_cases hm80 : m ≤ 80
  · exact disRatio_strict_mono_small.1 m hm5 hm80
  · by_cases hm81 : m = 81
    · subst hm81
      have h80 := disRatio_strict_mono_small.2
      have h81l := seam_leaf_ok (n := 81) (by omega) (by omega)
      have h81 := (leaf_bridge_81 h81l.1 h81l.2).2
      have h1 : 10 ^ 6 * (disForestCount 80 * forestCount 80) * (edgeForestCount 81) ^ 2 <
          999846 * (edgeForestCount 80) ^ 2 * (edgeForestCount 81) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right h80 (pow_pos (edgeForestCount_pos (by omega)) 2)
      have h2 : 999846 * (edgeForestCount 81) ^ 2 * (edgeForestCount 80) ^ 2 <
          10 ^ 6 * (disForestCount 81 * forestCount 81) * (edgeForestCount 80) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right h81 (pow_pos (edgeForestCount_pos (by omega)) 2)
      have hcomb : 10 ^ 6 * (disForestCount 80 * forestCount 80 * (edgeForestCount 81) ^ 2) <
          10 ^ 6 * (disForestCount 81 * forestCount 81 * (edgeForestCount 80) ^ 2) := by
        nlinarith only [h1, h2]
      exact Nat.lt_of_mul_lt_mul_left hcomb
    · have hprev : 81 ≤ m - 1 := by omega
      have hprev_lt : m - 1 < 1200 := by omega
      have ha := seam_leaf_ok (by omega : 1 ≤ m - 1) (by omega)
      have hb := seam_leaf_ok (by omega : 1 ≤ m) hm12
      have hstep := seam_adj_step_ok hprev hprev_lt
      rw [show m - 1 + 1 = m by omega] at hstep
      exact (adjStepOk_extract (by omega) hm12 (seamTree_getVal_n_eq (by omega))
        (seamTree_getVal_n_eq hm12) ha.1 hb.1 ha.2 hb.2 hstep).2

/-- Real-valued strict anti-monotonicity of the adjacent correlation ratio on `3 ≤ i < j ≤ 1200`,
with global maximum $7 / 9$ attained at $n = 3$ (`\label{comp:seam}`). -/
theorem adjRatio_strict_anti_1200 :
    ((adjForestCount 3 : ℝ) * (forestCount 3 : ℝ) / (edgeForestCount 3 : ℝ) ^ 2 = 7 / 9) ∧
    (∀ m, 4 ≤ m → m ≤ 1200 →
      (adjForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 <
        (adjForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2) ∧
    (∀ n, 3 ≤ n → n ≤ 1200 →
      (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤ 7 / 9) := by
  have h3_vals : forestCount 3 = 7 ∧ edgeForestCount 3 = 3 ∧ adjForestCount 3 = 1 := by
    have h0 := forestCount_zero; have h1 := forestCount_one; have h2 := forestCount_two
    have hcA : forestCount 3 = 7 := by
      rw [forestCount_recurrence (n := 3) (by omega),
        show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [treeFormula_one, treeFormula_two, treeFormula_of_two_le, h0, h1, h2]
    have hcE : edgeForestCount 3 = 3 := by
      rw [edgeForestCount_recurrence 3,
        show Finset.Icc 2 3 = {2, 3} by decide,
        Finset.sum_pair (by decide)]
      norm_num [treeEdgeFormula_two, treeEdgeFormula_of_three_le, h0, h1]
    have hcAdj : adjForestCount 3 = 1 := by
      rw [adjForestCount_recurrence 3, Finset.Icc_self, Finset.sum_singleton]
      norm_num [treeAdjFormula_three, h0]
    exact ⟨hcA, hcE, hcAdj⟩
  have h3_eq :
      (adjForestCount 3 : ℝ) * (forestCount 3 : ℝ) / (edgeForestCount 3 : ℝ) ^ 2 = 7 / 9 := by
    rw [h3_vals.1, h3_vals.2.1, h3_vals.2.2]; norm_num
  have hstep : ∀ m, 4 ≤ m → m ≤ 1200 →
      (adjForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 <
        (adjForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2 := by
    intro m hm4 hm12
    have hm_e : (0 : ℝ) < (edgeForestCount m : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
    have hp_e : (0 : ℝ) < (edgeForestCount (m - 1) : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
    rw [div_lt_div_iff₀ hm_e hp_e]
    exact_mod_cast adjRatio_step_1200 hm4 hm12
  have hmax : ∀ n, 3 ≤ n → n ≤ 1200 →
      (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤ 7 / 9 := by
    intro n hn3 hn12
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn3 with rfl | hn4
      · exact h3_eq.le
      · have hprev := ih (n - 1) (by omega) (by omega) (by omega)
        exact (hstep n (by omega) hn12).le.trans hprev
  exact ⟨h3_eq, hstep, hmax⟩

/-- Real-valued strict monotonicity of the disjoint correlation ratio on `4 ≤ m ≤ 1200`, with
twelve-decimal maximum enclosure at $n = 1200$ (`\label{comp:seam}`):
$0.999999305561 < \mathrm{disRatio}(1200) < 0.999999305562$. -/
theorem disRatio_strict_mono_1200 :
    (∀ m, 5 ≤ m → m ≤ 1200 →
      (disForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2 <
        (disForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2) ∧
    ((999999305561 / 10 ^ 12 : ℝ) <
        (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 ∧
      (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 <
        999999305562 / 10 ^ 12) ∧
    (∀ n, 4 ≤ n → n ≤ 1200 →
      (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤
        (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2) := by
  have hstep : ∀ m, 5 ≤ m → m ≤ 1200 →
      (disForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2 <
        (disForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 := by
    intro m hm5 hm12
    have hm_e : (0 : ℝ) < (edgeForestCount m : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
    have hp_e : (0 : ℝ) < (edgeForestCount (m - 1) : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
    rw [div_lt_div_iff₀ hp_e hm_e]
    exact_mod_cast disRatio_step_1200 hm5 hm12
  have hd1200 :
      (999999305561 / 10 ^ 12 : ℝ) <
          (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 ∧
        (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 <
          999999305562 / 10 ^ 12 := by
    have h1200 := seam_leaf_ok (n := 1200) (by omega) le_rfl
    have hnat := leaf_disp_1200 h1200.1 h1200.2
    have he : (0 : ℝ) < (edgeForestCount 1200 : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
    rw [lt_div_iff₀ he, div_lt_iff₀ he]
    refine ⟨?_, ?_⟩
    · have hr : (999999305561 : ℝ) * (edgeForestCount 1200 : ℝ) ^ 2 <
          10 ^ 12 * ((disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ)) := by
        exact_mod_cast hnat.1
      linarith only [hr]
    · have hr : 10 ^ 12 * ((disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ)) <
          (999999305562 : ℝ) * (edgeForestCount 1200 : ℝ) ^ 2 := by
        exact_mod_cast hnat.2
      linarith only [hr]
  have hmax : ∀ n, 4 ≤ n → n ≤ 1200 →
      (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤
        (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 := by
    intro n hn4 hn12
    obtain ⟨k, hk⟩ : ∃ k, n + k = 1200 := ⟨1200 - n, by omega⟩
    induction k generalizing n with
    | zero =>
      have : n = 1200 := by omega
      subst this; exact le_rfl
    | succ k ih =>
      have hn1_le : n + 1 ≤ 1200 := by omega
      have h1 := hstep (n + 1) (by omega) hn1_le
      simp only [Nat.add_sub_cancel] at h1
      exact h1.le.trans (ih (n + 1) (by omega) hn1_le (by omega))
  exact ⟨hstep, hd1200, hmax⟩

/-- Exact computation summary for `comp:seam` (`4 ≤ n ≤ 1200` and `3 ≤ n ≤ 1200`). -/
theorem computation_seam_summary :
    (∀ n, 3 ≤ n → n ≤ 1200 → StrictAdjOrbitIneq n) ∧
    (∀ n, 4 ≤ n → n ≤ 1200 → StrictDisOrbitIneq n) ∧
    ((adjForestCount 3 : ℝ) * (forestCount 3 : ℝ) / (edgeForestCount 3 : ℝ) ^ 2 = 7 / 9) ∧
    (∀ m, 4 ≤ m → m ≤ 1200 →
      (adjForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 <
        (adjForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2) ∧
    (∀ m, 5 ≤ m → m ≤ 1200 →
      (disForestCount (m - 1) : ℝ) * (forestCount (m - 1) : ℝ) /
          (edgeForestCount (m - 1) : ℝ) ^ 2 <
        (disForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2) ∧
    ((999999305561 / 10 ^ 12 : ℝ) <
        (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 ∧
      (disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ) / (edgeForestCount 1200 : ℝ) ^ 2 <
        999999305562 / 10 ^ 12) ∧
    (∀ n, 4 ≤ n → n ≤ 1200 →
      4 * disjointDelta n * (forestCount n : ℝ) ^ 2 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
          ((edgeForestCount n : ℝ) ^ 2 - (disForestCount n : ℝ) * (forestCount n : ℝ)) ∧
      disjointDelta n =
        (meanDegSq n - 5 * (n : ℝ)) + 2 + 9 * meanComp n + (meanComp n) ^ 2 -
          secondMomentComp n - deltaRem n (meanComp n)) :=
  ⟨fun _ h3 h12 ↦ strictAdjOrbitIneq_1200 h3 h12,
   fun _ h4 h12 ↦ strictDisOrbitIneq_1200 h4 h12,
   adjRatio_strict_anti_1200.1,
   adjRatio_strict_anti_1200.2.1,
   disRatio_strict_mono_1200.1,
   disRatio_strict_mono_1200.2.1,
   fun _ hn4 _ ↦ ⟨four_mul_disjointDelta_mul_sq hn4, disjointDelta_eq_comp_moments (by omega)⟩⟩

/-- Selected exact nine-decimal enclosures (`\label{comp:vals}`):
$a_{651}$, $\mathbf{E}[c_{651}]$, $\mathbf{E}[c_{651}^2]$, $a_{80}$, $a_4 = 19/8$,
$\mathbf{E}[c_{40}]$, and $\mathbf{E}[c_{41}]$. -/
theorem computation_vals_enclosures :
    ((1655058038 / 10 ^ 9 : ℝ) < normForestCount 651 ∧
      normForestCount 651 < 1655058039 / 10 ^ 9) ∧
    ((1503838989 / 10 ^ 9 : ℝ) < meanComp 651 ∧ meanComp 651 < 1503838990 / 10 ^ 9) ∧
    ((2765376527 / 10 ^ 9 : ℝ) < secondMomentComp 651 ∧
      secondMomentComp 651 < 2765376528 / 10 ^ 9) ∧
    ((1700555369 / 10 ^ 9 : ℝ) < normForestCount 80 ∧
      normForestCount 80 < 1700555370 / 10 ^ 9) ∧
    (normForestCount 4 = 19 / 8) ∧
    ((1561838942 / 10 ^ 9 : ℝ) < meanComp 40 ∧ meanComp 40 < 1561838943 / 10 ^ 9) ∧
    ((1560354926 / 10 ^ 9 : ℝ) < meanComp 41 ∧ meanComp 41 < 1560354927 / 10 ^ 9) := by
  have h651l := seam_leaf_ok (n := 651) (by omega) (by omega)
  have h651 := leaf_disp_651 h651l.1 h651l.2
  exact ⟨h651.1, h651.2.1, h651.2.2,
    ⟨normForestCount_eighty_bounds.1, normForestCount_eighty_bounds.2.1⟩,
    normForestCount_four_eq,
    ⟨meanComp_forty_bounds.1, meanComp_forty_bounds.2.1⟩,
    meanComp_forty_one_bounds⟩

end Papers.arxiv_2609_26134
