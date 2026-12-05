/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.KernelAndPath

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial Joint Law at Level `1` and Path Probability Formula

This module formalizes the remaining probabilistic theorems of `arXiv:2611.12525v1`:

1. **Theorem `\ref{th_profat0}` (`\eqref{LawinitialCondi}`)**: `bgwLaw_Y1_joint_prob` computes the
   joint distribution of `(YPlus t.1 1, YMinus t.1 1)` under `bgwLaw ξ η hξ₁ hξm 0`. (Equation
   `\eqref{LawiniSemi}` is `bgwLaw_rootPair_prob` in `RootTransition.lean`.)
2. **Proposition `\ref{Path_probabilities}` (`\eqref{FormulPaths}`)**:
   `bgwLaw_vertical_profile_prob` proves the product-form formula for
   `Pi_0(e_{i, j}^T = x_{i, j} ∀ (i, j) ∈ Δ)` with all `pmfConvPower (nuPlusPMF ...)` and
   `pmfConvPower (nuMinusPMF ...)` factors eliminated.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  have h1 : p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ :=
    p.toOuterMeasure.mono (Set.subset_univ s)
  have h2 : p.toOuterMeasure Set.univ = 1 := by rw [PMF.toOuterMeasure_apply]; simp
  exact h1.trans_eq h2

/-! ### 1. Theorem `\ref{th_profat0}` (`\eqref{LawinitialCondi}`) -/

/-- **Theorem `\ref{th_profat0}` (`\eqref{LawinitialCondi}`)**: joint distribution of
`(YPlus t.1 1, YMinus t.1 1)` under `bgwLaw ξ η hξ₁ hξm 0`. -/
theorem bgwLaw_Y1_joint_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (p q r a b c : ℕ) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c)} =
      if b = q then
        (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c *
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) *
          pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p)
      else 0 := by
  classical
  by_cases hbq : b = q
  · subst hbq
    simp only [↓reduceIte]
    have hev : {t : WellLabelledTree 0 | YPlus t.1 1 = (p, b, r) ∧ YMinus t.1 1 = (a, b, c)} =
        {t : WellLabelledTree 0 |
          (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c) ∧
            edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} := by
      ext t
      simp only [Set.mem_ofPred_eq, YPlus_def, YMinus_def, Prod.mk.injEq]
      norm_num
      constructor
      · rintro ⟨⟨hp, _, hr⟩, ⟨ha, hb, hc⟩⟩
        exact ⟨⟨ha, hb, hc⟩, hp, hr⟩
      · rintro ⟨⟨ha, hb, hc⟩, hp, hr⟩
        exact ⟨⟨hp, hb, hr⟩, ⟨ha, hb, hc⟩⟩
    rw [hev]
    by_cases hzero :
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} = 0
    · have hsub :
          {t : WellLabelledTree 0 |
            (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c) ∧
              edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} ⊆
            {t : WellLabelledTree 0 | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} :=
        fun _ h ↦ h.2
      have hlhs0 :
          (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
              {t | (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c) ∧
                edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} = 0 :=
        le_zero_iff.mp (((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono hsub).trans_eq hzero)
      rw [hlhs0]
      have hpair := bgwLaw_rootPair_prob ξ η hξ₁ hξm p r
      rw [hzero] at hpair
      have hr1_net : ((r + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hprod0 :
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r *
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p = 0 := by
        have h1 :
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) *
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p = 0 := hpair.symm
        rw [mul_assoc, mul_comm ((1 : ℝ≥0∞) / (r + 1 : ℕ)), ← mul_assoc] at h1
        rcases mul_eq_zero.mp h1 with hprod | hdiv
        · exact hprod
        · exfalso; exact one_ne_zero ((ENNReal.div_eq_zero_iff.mp hdiv).resolve_right hr1_net)
      rcases mul_eq_zero.mp hprod0 with hnuP | hnuM
      · simp [hnuP]
      · have himp := useful_implic_neg ξ η hξ₁ hξm (Nat.succ_pos r) a b c p hnuM
        have hlen : r + 1 + b + c = c + b + r + 1 := by omega
        rw [hlen] at himp
        symm
        calc (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c *
                pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) *
              pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p)
            = (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c *
                pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p)) *
                (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) := by
              simp only [ENNReal.div_eq_inv_mul]; ring
          _ = 0 := by rw [himp, zero_mul]
    · have hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} :=
        pos_iff_ne_zero.mpr hzero
      have hcond := bgwLaw_rootLocal_cond_eq ξ η hξ₁ hξm a b c hpos
      have hpair := bgwLaw_rootPair_prob ξ η hξ₁ hξm p r
      have hden_ne0 : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} ≠ 0 := hzero
      have hden_net : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} ≠ ⊤ :=
        pmf_toOuterMeasure_ne_top _ _
      have hmul := congrArg (· * (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}) hcond.2
      rw [ENNReal.div_mul_cancel hden_ne0 hden_net, hpair] at hmul
      have hnuM_ne0 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p ≠ 0 := hcond.1.ne'
      have hnuM_net : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
      have hr1_ne0 : ((r + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hr1_net : ((r + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [hmul]
      calc (((r + 1 : ℕ) : ℝ≥0∞) / (c + b + r + 1 : ℕ)) *
            pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p) *
            (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c /
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p) *
            (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) *
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p)
          = (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c /
                pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p *
                pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p) *
              (((r + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / (r + 1 : ℕ))) *
              (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) *
              pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p) := by
            simp only [ENNReal.div_eq_inv_mul]; ring
        _ = pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c * 1 *
              (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) *
              pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p) := by
            rw [ENNReal.div_mul_cancel hnuM_ne0 hnuM_net, one_div,
              ENNReal.mul_inv_cancel hr1_ne0 hr1_net]
        _ = (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c *
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r / (c + b + r + 1 : ℕ)) *
              pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p) := by
            simp only [ENNReal.div_eq_inv_mul]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbq]
    have hempty : {t : WellLabelledTree 0 | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c)} =
        ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rw [YPlus_def] at h1; rw [YMinus_def] at h2
      exact hbq ((congrArg (·.2.1) h2).symm.trans (congrArg (·.2.1) h1))
    simp [hempty]

/-! ### 2. Proposition `\ref{Path_probabilities}` (`\eqref{FormulPaths}`) -/

private def xPlus (x : ℤ → ℤ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (x ((k : ℤ) - 1) k, x ((k : ℤ) - 1) ((k : ℤ) - 1), x k ((k : ℤ) - 1))

private def xMinus (x : ℤ → ℤ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (x (-(k : ℤ) + 1) (-(k : ℤ)), x (-(k : ℤ) + 1) (-(k : ℤ) + 1),
    x (-(k : ℤ)) (-(k : ℤ) + 1))

private theorem hasDeltaProfile_iff_YPlus_YMinus (x : ℤ → ℤ → ℕ) (t : OrderedTree ℤ) :
    (∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t = x i j) ↔
      (∀ k : ℕ, 1 ≤ k → YPlus t k = xPlus x k ∧ YMinus t k = xMinus x k) := by
  constructor
  · intro h k hk
    refine ⟨?_, ?_⟩
    · rw [YPlus_def, xPlus]
      rw [h _ _ (by norm_num), h _ _ (by norm_num), h _ _ (by norm_num)]
    · rw [YMinus_def, xMinus]
      rw [h _ _ (by norm_num), h _ _ (by norm_num), h _ _ (by norm_num)]
  · intro h i j hij
    have hcase : j = i + 1 ∨ j = i ∨ j = i - 1 := by
      rcases abs_le.mp hij with ⟨h1, h2⟩; omega
    by_cases hi0 : 0 ≤ i
    · rcases hcase with hj | hj | hj <;> rw [hj]
      · have hk := (h (i.toNat + 1) (by omega)).1
        have heq : ((i.toNat + 1 : ℕ) : ℤ) = i + 1 := by omega
        have h1 := congrArg (·.1) hk
        rw [YPlus_def, xPlus, heq] at h1; simpa only [add_sub_cancel_right] using h1
      · have hk := (h (i.toNat + 1) (by omega)).1
        have heq : ((i.toNat + 1 : ℕ) : ℤ) = i + 1 := by omega
        have h1 := congrArg (·.2.1) hk
        rw [YPlus_def, xPlus, heq] at h1; simpa only [add_sub_cancel_right] using h1
      · by_cases hi_pos : 1 ≤ i
        · have hk := (h i.toNat (by omega)).1
          have heq : (i.toNat : ℤ) = i := by omega
          have h1 := congrArg (·.2.2) hk
          rw [YPlus_def, xPlus, heq] at h1; exact h1
        · have hi_eq0 : i = 0 := by omega
          subst hi_eq0
          have hk := (h 1 le_rfl).2
          have h1 := congrArg (·.1) hk
          rw [YMinus_def, xMinus] at h1; norm_num at h1; exact h1
    · rcases hcase with hj | hj | hj <;> rw [hj]
      · have hk := (h (-i).toNat (by omega)).2
        have heq : -((-i).toNat : ℤ) = i := by omega
        have h1 := congrArg (·.2.2) hk
        rw [YMinus_def, xMinus, heq] at h1; exact h1
      · have hk := (h ((-i).toNat + 1) (by omega)).2
        have heq : -(((-i).toNat + 1 : ℕ) : ℤ) = i - 1 := by omega
        have h1 := congrArg (·.2.1) hk
        rw [YMinus_def, xMinus, heq] at h1; simpa only [sub_add_cancel] using h1
      · have hk := (h ((-i).toNat + 1) (by omega)).2
        have heq : -(((-i).toNat + 1 : ℕ) : ℤ) = i - 1 := by omega
        have h1 := congrArg (·.1) hk
        rw [YMinus_def, xMinus, heq] at h1; simpa only [sub_add_cancel] using h1

private theorem allLabels_ge_of_edgeCount_eq_zero {m : ℕ} (hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) (hedge : edgeCount (-(m : ℤ) + 1) (-(m : ℤ)) t = 0) :
    AllLabels (fun l ↦ -(m : ℤ) + 1 ≤ l) t := by
  have hneg_wl : IsWellLabelled 0 (negateTree t) := (isWellLabelled_negateTree_iff 0 t).mpr ht
  have hneg_edge : edgeCount ((m : ℤ) - 1) (m : ℤ) (negateTree t) = 0 := by
    have he := edgeCount_negateTree (-(m : ℤ) + 1) (-(m : ℤ)) t
    simpa [show -(-(m : ℤ) + 1) = (m : ℤ) - 1 by omega,
      show -(-(m : ℤ)) = (m : ℤ) by omega, hedge] using he
  have hall := allLabels_le_of_edgeCount_eq_zero hm hneg_wl hneg_edge
  clear hm ht hedge hneg_wl hneg_edge
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [negateTree_node, allLabels_node_iff] at hall
    rw [allLabels_node_iff]
    exact ⟨by omega, fun c hc ↦ ih c hc (hall.2 (negateTree c) (List.mem_map_of_mem hc))⟩

private theorem edgeCount_eq_zero_of_allLabels_ge_gt {k : ℕ} {t : OrderedTree ℤ}
    (h1 : AllLabels (fun l ↦ -(k : ℤ) + 1 ≤ l) t) {i j : ℤ} (hi : i < -(k : ℤ) + 1) :
    edgeCount i j t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at h1; rw [edgeCount_node]
    have hc1 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 :=
      List.countP_eq_zero.mpr fun c _ ↦ by simp [show l ≠ i by omega]
    have hc2 : (cs.map (edgeCount i j)).sum = 0 :=
      List.sum_eq_zero fun m hm ↦ by
        rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact ih c hc (h1.2 c hc)
    omega

private theorem edgeCount_eq_zero_of_allLabels_le_lt {k : ℕ} {t : OrderedTree ℤ}
    (h1 : AllLabels (· ≤ (k : ℤ) - 1) t) {i j : ℤ} (hi : (k : ℤ) - 1 < i) :
    edgeCount i j t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at h1; rw [edgeCount_node]
    have hc1 : cs.countP (fun c ↦ decide (l = i ∧ c.label = j)) = 0 :=
      List.countP_eq_zero.mpr fun c _ ↦ by simp [show l ≠ i by omega]
    have hc2 : (cs.map (edgeCount i j)).sum = 0 :=
      List.sum_eq_zero fun m hm ↦ by
        rcases List.mem_map.mp hm with ⟨c, hc, rfl⟩; exact ih c hc (h1.2 c hc)
    omega

private theorem activeLevel_bounds (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hpos_src : ∀ i j : ℤ, |j - i| ≤ 1 → 0 < x i j → 0 < levelVertexCount x i) :
    0 ≤ maxActiveLevel x ∧ minActiveLevel x ≤ 0 ∧
      0 < levelVertexCount x (maxActiveLevel x) ∧
      0 < levelVertexCount x (minActiveLevel x) ∧
      (∀ k : ℤ, maxActiveLevel x < k →
        levelVertexCount x k = 0 ∧ ∀ j : ℤ, |j - k| ≤ 1 → x k j = 0) ∧
      (∀ k : ℤ, k < minActiveLevel x →
        levelVertexCount x k = 0 ∧ ∀ j : ℤ, |j - k| ≤ 1 → x k j = 0) := by
  have hfin_pos : {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have hfin_neg : {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have h0_pos : (0 : ℤ) ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have h0_neg : (0 : ℤ) ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have hbdd_above : BddAbove {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := hfin_pos.bddAbove
  have hbdd_below : BddBelow {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := hfin_neg.bddBelow
  have hmax_mem : maxActiveLevel x ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := by
    rw [maxActiveLevel_def]; exact Int.csSup_mem ⟨0, h0_pos⟩ hbdd_above
  have hmin_mem : minActiveLevel x ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := by
    rw [minActiveLevel_def]; exact Int.csInf_mem ⟨0, h0_neg⟩ hbdd_below
  refine ⟨hmax_mem.1, hmin_mem.1, hmax_mem.2, hmin_mem.2, ?_, ?_⟩
  · intro k hk
    have hnk0 : levelVertexCount x k = 0 := by
      by_contra hne
      have hmem : k ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
        ⟨by linarith [hmax_mem.1], Nat.pos_of_ne_zero hne⟩
      have hle : k ≤ maxActiveLevel x := by
        rw [maxActiveLevel_def]; exact le_csSup hbdd_above hmem
      omega
    refine ⟨hnk0, fun j hj ↦ ?_⟩
    by_contra hne
    have := hpos_src k j hj (Nat.pos_of_ne_zero hne)
    omega
  · intro k hk
    have hnk0 : levelVertexCount x k = 0 := by
      by_contra hne
      have hmem : k ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
        ⟨by linarith [hmin_mem.1], Nat.pos_of_ne_zero hne⟩
      have hle : minActiveLevel x ≤ k := by
        rw [minActiveLevel_def]; exact csInf_le hbdd_below hmem
      omega
    refine ⟨hnk0, fun j hj ↦ ?_⟩
    by_contra hne
    have := hpos_src k j hj (Nat.pos_of_ne_zero hne)
    omega

private noncomputable def pathFactor (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (x : ℤ → ℤ → ℕ) (m : ℕ) : ℝ≥0∞ :=
  (∏ k ∈ Finset.Icc (max (minActiveLevel x) (-(m : ℤ))) (min (maxActiveLevel x) (m : ℤ)),
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
        pmfConvPower (etaStarPMF ξ η) (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) *
    (∏ k ∈ Finset.Icc (1 : ℤ) (min (maxActiveLevel x) (m : ℤ)),
      (x (k - 1) k : ℝ≥0∞)) *
    (∏ k ∈ Finset.Icc (max (minActiveLevel x) (-(m : ℤ))) (-1 : ℤ),
      (x (k + 1) k : ℝ≥0∞))

private theorem pathFactor_zero (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (x : ℤ → ℤ → ℕ) (hmin : minActiveLevel x ≤ 0) (hmax : 0 ≤ maxActiveLevel x) :
    pathFactor ξ η x 0 =
      (1 / (levelVertexCount x 0 : ℝ≥0∞)) *
        pmfConvPower (etaStarPMF ξ η) (levelVertexCount x 0) (x 0 (-1), x 0 0, x 0 1) := by
  have h1 : Finset.Icc (max (minActiveLevel x) 0) (min (maxActiveLevel x) 0) = {0} := by
    rw [max_eq_right hmin, min_eq_right hmax]; rfl
  have h2 : Finset.Icc (1 : ℤ) (min (maxActiveLevel x) 0) = ∅ := by
    rw [min_eq_right hmax]; decide
  have h3 : Finset.Icc (max (minActiveLevel x) 0) (-1 : ℤ) = ∅ := by
    rw [max_eq_right hmin]; decide
  dsimp only [pathFactor]
  simp only [Nat.cast_zero, neg_zero]
  rw [h1, h2, h3]
  simp

private theorem pathFactor_succ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (x : ℤ → ℤ → ℕ) (hmin : minActiveLevel x ≤ 0) (hmax : 0 ≤ maxActiveLevel x)
    (m : ℕ) :
    pathFactor ξ η x m =
      (if (m : ℤ) ≤ maxActiveLevel x ∧ 1 ≤ m then
          (1 / (levelVertexCount x m : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
              (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
            (x ((m : ℤ) - 1) m : ℝ≥0∞)
        else 1) *
      (if minActiveLevel x ≤ -(m : ℤ) ∧ 1 ≤ m then
          (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
              (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                x (-(m : ℤ)) (-(m : ℤ) + 1)) *
            (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)
        else 1) *
      pathFactor ξ η x (m - 1) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let L₁ := max (minActiveLevel x) (-((m - 1 : ℕ) : ℤ))
  let U₁ := min (maxActiveLevel x) ((m - 1 : ℕ) : ℤ)
  let L₂ := max (minActiveLevel x) (-(m : ℤ))
  let U₂ := min (maxActiveLevel x) (m : ℤ)
  have hL₁_le0 : L₁ ≤ 0 := max_le hmin (by omega)
  have hU₁_ge0 : 0 ≤ U₁ := le_min hmax (by omega)
  have hL₂_le0 : L₂ ≤ 0 := max_le hmin (by omega)
  have h1 : ∀ f : ℤ → ℝ≥0∞,
      (∏ k ∈ Finset.Icc L₂ U₂, f k) =
        (if (m : ℤ) ≤ maxActiveLevel x then f m else 1) *
          (if minActiveLevel x ≤ -(m : ℤ) then f (-(m : ℤ)) else 1) *
          (∏ k ∈ Finset.Icc L₁ U₁, f k) := by
    intro f
    have hsplitU : Finset.Icc L₂ U₂ =
        (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅) ∪ Finset.Icc L₂ U₁ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h : (m : ℤ) ≤ maxActiveLevel x
      · simp only [h, ↓reduceIte, Finset.mem_singleton]
        have hm_eq : (m : ℤ) = U₂ := by dsimp only [U₂]; omega
        have hU₁ : U₁ = (m : ℤ) - 1 := by dsimp only [U₁]; omega
        have hL₂_le : L₂ ≤ (m : ℤ) := le_trans hL₂_le0 (by omega)
        rw [← hm_eq, hU₁]; constructor
        · intro ⟨hk1, hk2⟩
          by_cases hkm : k = m <;> [exact Or.inl hkm; exact Or.inr ⟨hk1, by omega⟩]
        · rintro (rfl | ⟨hk1, hk2⟩)
          · exact ⟨hL₂_le, le_rfl⟩
          · exact ⟨hk1, by omega⟩
      · simp only [h, ↓reduceIte, Finset.notMem_empty, false_or]
        have heq : U₂ = U₁ := by dsimp only [U₂, U₁]; omega
        rw [heq]
    have hsplitL : Finset.Icc L₂ U₁ =
        (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅) ∪
          Finset.Icc L₁ U₁ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h : minActiveLevel x ≤ -(m : ℤ)
      · simp only [h, ↓reduceIte, Finset.mem_singleton]
        have hm_eq : -(m : ℤ) = L₂ := by dsimp only [L₂]; omega
        have hL₁ : L₁ = -(m : ℤ) + 1 := by dsimp only [L₁]; omega
        have hU₁_ge : -(m : ℤ) ≤ U₁ := le_trans (by omega) hU₁_ge0
        rw [← hm_eq, hL₁]; constructor
        · intro ⟨hk1, hk2⟩
          by_cases hkm : k = -(m : ℤ) <;> [exact Or.inl hkm; exact Or.inr ⟨by omega, hk2⟩]
        · rintro (rfl | ⟨hk1, hk2⟩)
          · exact ⟨le_rfl, hU₁_ge⟩
          · exact ⟨by omega, hk2⟩
      · simp only [h, ↓reduceIte, Finset.notMem_empty, false_or]
        have heq : L₂ = L₁ := by dsimp only [L₂, L₁]; omega
        rw [heq]
    have hdisjU : Disjoint (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅)
        (Finset.Icc L₂ U₁) := by
      by_cases h : (m : ℤ) ≤ maxActiveLevel x <;> simp [h]
      have hU₁ : U₁ ≤ (m : ℤ) - 1 := by dsimp only [U₁]; omega
      omega
    have hdisjL : Disjoint (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅)
        (Finset.Icc L₁ U₁) := by
      by_cases h : minActiveLevel x ≤ -(m : ℤ) <;> simp [h]
      have hL₁ : -(m : ℤ) + 1 ≤ L₁ := by dsimp only [L₁]; omega
      omega
    rw [hsplitU, Finset.prod_union hdisjU, hsplitL, Finset.prod_union hdisjL]
    have hpu : (∏ k ∈ (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅), f k) =
        if (m : ℤ) ≤ maxActiveLevel x then f m else 1 := by
      split_ifs <;> simp
    have hpl : (∏ k ∈ (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅), f k) =
        if minActiveLevel x ≤ -(m : ℤ) then f (-(m : ℤ)) else 1 := by
      split_ifs <;> simp
    rw [hpu, hpl, mul_assoc]
  have h2 : (∏ k ∈ Finset.Icc (1 : ℤ) U₂, (x (k - 1) k : ℝ≥0∞)) =
      (if (m : ℤ) ≤ maxActiveLevel x then (x ((m : ℤ) - 1) m : ℝ≥0∞) else 1) *
        (∏ k ∈ Finset.Icc (1 : ℤ) U₁, (x (k - 1) k : ℝ≥0∞)) := by
    have hsplit : Finset.Icc (1 : ℤ) U₂ =
        (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅) ∪
          Finset.Icc (1 : ℤ) U₁ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h : (m : ℤ) ≤ maxActiveLevel x
      · simp only [h, ↓reduceIte, Finset.mem_singleton]
        have hm_eq : (m : ℤ) = U₂ := by dsimp only [U₂]; omega
        have hU₁ : U₁ = (m : ℤ) - 1 := by dsimp only [U₁]; omega
        rw [← hm_eq, hU₁]; constructor
        · intro ⟨hk1, hk2⟩
          by_cases hkm : k = m <;> [exact Or.inl hkm; exact Or.inr ⟨hk1, by omega⟩]
        · rintro (rfl | ⟨hk1, hk2⟩)
          · exact ⟨by omega, le_rfl⟩
          · exact ⟨hk1, by omega⟩
      · simp only [h, ↓reduceIte, Finset.notMem_empty, false_or]
        have heq : U₂ = U₁ := by dsimp only [U₂, U₁]; omega
        rw [heq]
    have hdisj : Disjoint (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅)
        (Finset.Icc (1 : ℤ) U₁) := by
      by_cases h : (m : ℤ) ≤ maxActiveLevel x <;> simp [h]
      have hU₁ : U₁ ≤ (m : ℤ) - 1 := by dsimp only [U₁]; omega
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hpu : (∏ k ∈ (if (m : ℤ) ≤ maxActiveLevel x then {(m : ℤ)} else ∅),
          (x (k - 1) k : ℝ≥0∞)) =
        if (m : ℤ) ≤ maxActiveLevel x then (x ((m : ℤ) - 1) m : ℝ≥0∞) else 1 := by
      split_ifs <;> simp
    rw [hpu]
  have h3 : (∏ k ∈ Finset.Icc L₂ (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) =
      (if minActiveLevel x ≤ -(m : ℤ) then
          (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞) else 1) *
        (∏ k ∈ Finset.Icc L₁ (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) := by
    have hsplit : Finset.Icc L₂ (-1 : ℤ) =
        (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅) ∪
          Finset.Icc L₁ (-1 : ℤ) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h : minActiveLevel x ≤ -(m : ℤ)
      · simp only [h, ↓reduceIte, Finset.mem_singleton]
        have hm_eq : -(m : ℤ) = L₂ := by dsimp only [L₂]; omega
        have hL₁ : L₁ = -(m : ℤ) + 1 := by dsimp only [L₁]; omega
        have hm_neg : -(m : ℤ) ≤ -1 := by omega
        rw [← hm_eq, hL₁]; constructor
        · intro ⟨hk1, hk2⟩
          by_cases hkm : k = -(m : ℤ) <;> [exact Or.inl hkm; exact Or.inr ⟨by omega, hk2⟩]
        · rintro (rfl | ⟨hk1, hk2⟩)
          · exact ⟨le_rfl, hm_neg⟩
          · exact ⟨by omega, hk2⟩
      · simp only [h, ↓reduceIte, Finset.notMem_empty, false_or]
        have heq : L₂ = L₁ := by dsimp only [L₂, L₁]; omega
        rw [heq]
    have hdisj : Disjoint (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅)
        (Finset.Icc L₁ (-1 : ℤ)) := by
      by_cases h : minActiveLevel x ≤ -(m : ℤ) <;> simp [h]
      have hL₁ : -(m : ℤ) + 1 ≤ L₁ := by dsimp only [L₁]; omega
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hpl : (∏ k ∈ (if minActiveLevel x ≤ -(m : ℤ) then {-(m : ℤ)} else ∅),
          (x (k + 1) k : ℝ≥0∞)) =
        if minActiveLevel x ≤ -(m : ℤ) then
          (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞) else 1 := by
      split_ifs <;> simp
    rw [hpl]
  dsimp only [pathFactor]
  rw [h1, h2, h3]
  simp only [hm1, and_true]
  by_cases hp : (m : ℤ) ≤ maxActiveLevel x <;> by_cases hn : minActiveLevel x ≤ -(m : ℤ) <;>
    simp [hp, hn] <;> ring

/-- **Proposition `\ref{Path_probabilities}` (`\eqref{FormulPaths}`)**: product-form probability
that a BGW labelled tree under `bgwLaw ξ η hξ₁ hξm 0` has prescribed vertical edge profile
`x : ℤ → ℤ → ℕ`. -/
theorem bgwLaw_vertical_profile_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (_hΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, |j - i| ≤ 1 → 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} =
      (∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x k)
              (x k (k - 1), x k k, x k (k + 1))) *
        (∏ k ∈ Finset.Icc (1 : ℤ) (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) := by
  classical
  have hact := activeLevel_bounds x hfin hpos_src
  rcases hact with ⟨hmax0, hmin0, _, _, hgt_max, hlt_min⟩
  let B : ℕ → ℝ≥0∞ := fun m ↦
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | ∀ k ∈ Finset.Icc 1 m, YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k}
  have hind : ∀ m : ℕ, 1 ≤ m →
      B m =
        pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x ((m : ℤ) - 1) m) (x m ((m : ℤ) - 1)) *
          pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (x (-(m : ℤ) + 1) (-(m : ℤ)))
            (x (-(m : ℤ)) (-(m : ℤ) + 1)) *
          pathFactor ξ η x (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hB1 : B 1 = (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 1 = xPlus x 1 ∧ YMinus t.1 1 = xMinus x 1} := by
        dsimp only [B]; congr 1; ext t; simp
      rw [hB1, xPlus, xMinus]
      simp only [Nat.cast_one, sub_self, neg_add_cancel]
      rw [bgwLaw_Y1_joint_prob, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        pathFactor_zero ξ η x hmin0 hmax0]
      have hn0 : x (-1) 0 + x 0 0 + x 1 0 + 1 = levelVertexCount x 0 := by
        rw [levelVertexCount_def]; simp; omega
      rw [hn0]; simp only [ENNReal.div_eq_inv_mul]; ring
    | succ m hm ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsucc : pathFactor ξ η x m =
          (if (m : ℤ) ≤ maxActiveLevel x ∧ 1 ≤ m then
              (1 / (levelVertexCount x m : ℝ≥0∞)) *
                pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                  (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
                (x ((m : ℤ) - 1) m : ℝ≥0∞)
            else 1) *
          (if minActiveLevel x ≤ -(m : ℤ) ∧ 1 ≤ m then
              (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                  (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                    x (-(m : ℤ)) (-(m : ℤ) + 1)) *
                (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)
            else 1) *
          pathFactor ξ η x (m - 1) :=
        pathFactor_succ ξ η x hmin0 hmax0 m
      by_cases hBm0 : B m = 0
      · have hsub_m :
            {t : WellLabelledTree 0 | ∀ k ∈ Finset.Icc 1 (m + 1),
              YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} ⊆
              {t : WellLabelledTree 0 | ∀ k ∈ Finset.Icc 1 m,
                YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} :=
          fun _ ht k hk ↦ ht k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
        have hBm1_0 : B (m + 1) = 0 :=
          le_zero_iff.mp (((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono hsub_m).trans_eq hBm0)
        rw [hBm1_0]; symm
        rw [hBm0] at ih
        rcases mul_eq_zero.mp ih.symm with hnu | hA
        · rcases mul_eq_zero.mp hnu with hnuP | hnuM
          · by_cases hmax_m : (m : ℤ) ≤ maxActiveLevel x
            · have hm_pos : 0 < levelVertexCount x m := hcont m (hmin0.trans (by omega)) hmax_m
              have hnm_eq : levelVertexCount x m =
                  x ((m : ℤ) - 1) m + x m m + x ((m : ℤ) + 1) m := by
                rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)]; ring
              by_cases hp0 : x ((m : ℤ) - 1) m = 0
              · rw [Nat.add_sub_cancel, hsucc]
                simp only [hmax_m, hm, and_self, ↓reduceIte, hp0, Nat.cast_zero, mul_zero,
                  zero_mul]
              · have himp := useful_implic_pos ξ η hξ₁ hξm (Nat.pos_of_ne_zero hp0)
                  (x m ((m : ℤ) + 1)) (x m m) (x ((m : ℤ) + 1) m) (x m ((m : ℤ) - 1)) hnuP
                have hadd : x ((m : ℤ) - 1) m + x m m + x ((m : ℤ) + 1) m =
                    levelVertexCount x m := hnm_eq.symm
                rw [hadd] at himp
                have hkill :
                    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x m ((m : ℤ) + 1))
                        (x ((m : ℤ) + 1) m) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                        (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) = 0 := himp
                have hexp :
                    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (x ((m + 1 : ℕ) - 1 : ℤ) (m + 1 : ℕ))
                        (x (m + 1 : ℕ) ((m + 1 : ℕ) - 1 : ℤ)) *
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (x (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))
                        (x (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1)) *
                      pathFactor ξ η x ((m + 1) - 1) =
                    (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x m ((m : ℤ) + 1))
                        (x ((m : ℤ) + 1) m) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                        (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1))) *
                      ((1 / (levelVertexCount x m : ℝ≥0∞)) *
                        (x ((m : ℤ) - 1) m : ℝ≥0∞) *
                        pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                          (x (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))
                          (x (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1)) *
                        (if minActiveLevel x ≤ -(m : ℤ) ∧ 1 ≤ m then
                            (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                              pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                                (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                                  x (-(m : ℤ)) (-(m : ℤ) + 1)) *
                              (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)
                          else 1) *
                        pathFactor ξ η x (m - 1)) := by
                  rw [Nat.add_sub_cancel, hsucc]
                  simp only [hmax_m, hm, and_self, ↓reduceIte]
                  have he1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
                  have he2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
                  rw [he1, he2]; ring
                rw [hexp, hkill, zero_mul]
            · exfalso
              have hgt := hgt_max m (by omega)
              have h01 := hgt.2 ((m : ℤ) - 1) (by norm_num)
              have hnm0 := hgt.1
              rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)] at hnm0
              have h02 : x ((m : ℤ) - 1) m = 0 := by omega
              rw [h01, h02] at hnuP
              simp at hnuP
          · by_cases hmin_m : minActiveLevel x ≤ -(m : ℤ)
            · have hm_pos : 0 < levelVertexCount x (-(m : ℤ)) :=
                hcont (-(m : ℤ)) hmin_m ((by omega : -(m : ℤ) ≤ 0).trans hmax0)
              have hnm_eq : levelVertexCount x (-(m : ℤ)) =
                  x (-(m : ℤ) - 1) (-(m : ℤ)) + x (-(m : ℤ)) (-(m : ℤ)) +
                    x (-(m : ℤ) + 1) (-(m : ℤ)) := by
                rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)]; ring
              by_cases hp0 : x (-(m : ℤ) + 1) (-(m : ℤ)) = 0
              · rw [Nat.add_sub_cancel, hsucc]
                simp only [hmin_m, hm, and_self, ↓reduceIte, hp0, Nat.cast_zero, mul_zero,
                  zero_mul]
              · have himp := useful_implic_neg ξ η hξ₁ hξm (Nat.pos_of_ne_zero hp0)
                  (x (-(m : ℤ)) (-(m : ℤ) - 1)) (x (-(m : ℤ)) (-(m : ℤ)))
                  (x (-(m : ℤ) - 1) (-(m : ℤ))) (x (-(m : ℤ)) (-(m : ℤ) + 1)) hnuM
                have hadd : x (-(m : ℤ) + 1) (-(m : ℤ)) + x (-(m : ℤ)) (-(m : ℤ)) +
                    x (-(m : ℤ) - 1) (-(m : ℤ)) = levelVertexCount x (-(m : ℤ)) := by
                  rw [hnm_eq]; ring
                rw [hadd] at himp
                have hkill :
                    pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (x (-(m : ℤ)) (-(m : ℤ) - 1))
                        (x (-(m : ℤ) - 1) (-(m : ℤ))) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                        (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                          x (-(m : ℤ)) (-(m : ℤ) + 1)) = 0 := himp
                have hexp :
                    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (x ((m + 1 : ℕ) - 1 : ℤ) (m + 1 : ℕ))
                        (x (m + 1 : ℕ) ((m + 1 : ℕ) - 1 : ℤ)) *
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (x (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))
                        (x (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1)) *
                      pathFactor ξ η x ((m + 1) - 1) =
                    (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (x (-(m : ℤ)) (-(m : ℤ) - 1))
                        (x (-(m : ℤ) - 1) (-(m : ℤ))) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                        (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                          x (-(m : ℤ)) (-(m : ℤ) + 1))) *
                      (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                          (x ((m + 1 : ℕ) - 1 : ℤ) (m + 1 : ℕ))
                          (x (m + 1 : ℕ) ((m + 1 : ℕ) - 1 : ℤ)) *
                        (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                        (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞) *
                        (if (m : ℤ) ≤ maxActiveLevel x ∧ 1 ≤ m then
                            (1 / (levelVertexCount x m : ℝ≥0∞)) *
                              pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                                (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
                              (x ((m : ℤ) - 1) m : ℝ≥0∞)
                          else 1) *
                        pathFactor ξ η x (m - 1)) := by
                  rw [Nat.add_sub_cancel, hsucc]
                  simp only [hmin_m, hm, and_self, ↓reduceIte]
                  have he1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
                  have he2 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
                  rw [he1, he2]; ring
                rw [hexp, hkill, zero_mul]
            · exfalso
              have hlt := hlt_min (-(m : ℤ)) (by omega)
              have h01 := hlt.2 (-(m : ℤ) + 1) (by norm_num)
              have hnm0 := hlt.1
              rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)] at hnm0
              have h02 : x (-(m : ℤ) + 1) (-(m : ℤ)) = 0 := by omega
              rw [h01, h02] at hnuM
              simp at hnuM
        · rw [Nat.add_sub_cancel, hsucc, hA, mul_zero, mul_zero]
      · have hBm_pos : 0 < B m := pos_iff_ne_zero.mpr hBm0
        have hBm_net : B m ≠ ⊤ := pmf_toOuterMeasure_ne_top _ _
        let P_fut : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦ f 0 = xPlus x (m + 1)
        let P_past : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦
          ∀ k ∈ Finset.Icc 1 (m - 1), f (k - 1) = xPlus x k
        let P_neg : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦
          ∀ k ∈ Finset.Icc 1 (m + 1), f (k - 1) = xMinus x k
        have hmc1 := bgwLaw_YPlus_markov_chain ξ η hξ₁ hξm hm
          (xPlus x m).1 (xPlus x m).2.1 (xPlus x m).2.2 P_fut P_past P_neg
        have hev_lhs1 :
            {t : WellLabelledTree 0 | YPlus t.1 m = xPlus x m ∧
                P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) ∧
                P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
                P_neg (fun k ↦ YMinus t.1 (k + 1))} =
              {t | ∀ k ∈ Finset.Icc 1 (m + 1),
                YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} := by
          ext t
          simp only [Set.mem_ofPred_eq, P_fut, P_past, P_neg, add_zero, Finset.mem_Icc]
          constructor
          · rintro ⟨hm_eq, hfut, hpast, hneg⟩ k ⟨hk1, hkm⟩
            refine ⟨?_, ?_⟩
            · rcases (by omega : k ≤ m - 1 ∨ k = m ∨ k = m + 1) with hk | rfl | rfl
              · have hp := hpast k ⟨hk1, hk⟩
                have hkl : k < m := by omega
                rw [Nat.sub_add_cancel hk1] at hp
                simpa [hkl] using hp
              · exact hm_eq
              · exact hfut
            · have hn := hneg k ⟨hk1, hkm⟩
              rwa [Nat.sub_add_cancel hk1] at hn
          · intro hall
            refine ⟨(hall m ⟨hm, Nat.le_succ m⟩).1,
              (hall (m + 1) ⟨hm1, le_rfl⟩).1, ?_, ?_⟩
            · intro k ⟨hk1, hk⟩
              have hkl : k < m := by omega
              rw [Nat.sub_add_cancel hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]
              exact (hall k ⟨hk1, hk.trans (by omega)⟩).1
            · intro k ⟨hk1, hk⟩
              rw [Nat.sub_add_cancel hk1]
              exact (hall k ⟨hk1, hk⟩).2
        have hev_fut :
            {t : WellLabelledTree 0 | YPlus t.1 m = xPlus x m ∧
                P_fut (fun k ↦ YPlus t.1 (m + 1 + k))} =
              {t | YPlus t.1 (m + 1) = xPlus x (m + 1) ∧ YPlus t.1 m = xPlus x m} := by
          ext t; simp only [Set.mem_ofPred_eq, P_fut, add_zero]; tauto
        have hev_past1 :
            {t : WellLabelledTree 0 | YPlus t.1 m = xPlus x m ∧
                P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
                P_neg (fun k ↦ YMinus t.1 (k + 1))} =
              {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ ∀ k ∈ Finset.Icc 1 m,
                YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} := by
          ext t
          simp only [Set.mem_ofPred_eq, P_past, P_neg, Finset.mem_Icc]
          constructor
          · rintro ⟨hm_eq, hpast, hneg⟩
            refine ⟨?_, fun k ⟨hk1, hkm⟩ ↦ ⟨?_, ?_⟩⟩
            · have hn := hneg (m + 1) ⟨hm1, le_rfl⟩
              rwa [Nat.sub_add_cancel hm1] at hn
            · rcases (by omega : k ≤ m - 1 ∨ k = m) with hk | rfl
              · have hp := hpast k ⟨hk1, hk⟩
                have hkl : k < m := by omega
                rw [Nat.sub_add_cancel hk1] at hp
                simpa [hkl] using hp
              · exact hm_eq
            · have hn := hneg k ⟨hk1, hkm.trans (Nat.le_succ m)⟩
              rwa [Nat.sub_add_cancel hk1] at hn
          · rintro ⟨hm1_neg, hall⟩
            refine ⟨(hall m ⟨hm, le_rfl⟩).1, ?_, ?_⟩
            · intro k ⟨hk1, hk⟩
              have hkl : k < m := by omega
              rw [Nat.sub_add_cancel hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]
              exact (hall k ⟨hk1, hk.trans (Nat.sub_le m 1)⟩).1
            · intro k ⟨hk1, hk⟩
              rcases (by omega : k ≤ m ∨ k = m + 1) with hk' | rfl
              · rw [Nat.sub_add_cancel hk1]; exact (hall k ⟨hk1, hk'⟩).2
              · rw [Nat.sub_add_cancel hm1]; exact hm1_neg
        rw [hev_lhs1, hev_fut, hev_past1] at hmc1
        let Q_fut : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦ f 0 = xMinus x (m + 1)
        let Q_past : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦
          ∀ k ∈ Finset.Icc 1 (m - 1), f (k - 1) = xMinus x k
        let Q_pos : (ℕ → ℕ × ℕ × ℕ) → Prop := fun f ↦
          ∀ k ∈ Finset.Icc 1 m, f (k - 1) = xPlus x k
        have hmc2 := bgwLaw_YMinus_markov_chain ξ η hξ₁ hξm hm
          (xMinus x m).1 (xMinus x m).2.1 (xMinus x m).2.2 Q_fut Q_past Q_pos
        have hev_lhs2 :
            {t : WellLabelledTree 0 | YMinus t.1 m = xMinus x m ∧
                Q_fut (fun k ↦ YMinus t.1 (m + 1 + k)) ∧
                Q_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
                Q_pos (fun k ↦ YPlus t.1 (k + 1))} =
              {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ ∀ k ∈ Finset.Icc 1 m,
                YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} := by
          ext t
          simp only [Set.mem_ofPred_eq, Q_fut, Q_past, Q_pos, add_zero, Finset.mem_Icc]
          constructor
          · rintro ⟨hm_eq, hfut, hpast, hpos⟩
            refine ⟨hfut, fun k ⟨hk1, hkm⟩ ↦ ⟨?_, ?_⟩⟩
            · have hp := hpos k ⟨hk1, hkm⟩
              rwa [Nat.sub_add_cancel hk1] at hp
            · rcases (by omega : k ≤ m - 1 ∨ k = m) with hk | rfl
              · have hp := hpast k ⟨hk1, hk⟩
                have hkl : k < m := by omega
                rw [Nat.sub_add_cancel hk1] at hp
                simpa [hkl] using hp
              · exact hm_eq
          · rintro ⟨hm1_neg, hall⟩
            refine ⟨(hall m ⟨hm, le_rfl⟩).2, hm1_neg, ?_, ?_⟩
            · intro k ⟨hk1, hk⟩
              have hkl : k < m := by omega
              rw [Nat.sub_add_cancel hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]
              exact (hall k ⟨hk1, hk.trans (Nat.sub_le m 1)⟩).2
            · intro k ⟨hk1, hk⟩
              rw [Nat.sub_add_cancel hk1]; exact (hall k ⟨hk1, hk⟩).1
        have hev_qfut :
            {t : WellLabelledTree 0 | YMinus t.1 m = xMinus x m ∧
                Q_fut (fun k ↦ YMinus t.1 (m + 1 + k))} =
              {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ YMinus t.1 m = xMinus x m} := by
          ext t; simp only [Set.mem_ofPred_eq, Q_fut, add_zero]; tauto
        have hev_qpast :
            {t : WellLabelledTree 0 | YMinus t.1 m = xMinus x m ∧
                Q_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
                Q_pos (fun k ↦ YPlus t.1 (k + 1))} =
              {t | ∀ k ∈ Finset.Icc 1 m,
                YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} := by
          ext t
          simp only [Set.mem_ofPred_eq, Q_past, Q_pos, Finset.mem_Icc]
          constructor
          · rintro ⟨hm_eq, hpast, hpos⟩ k ⟨hk1, hkm⟩
            refine ⟨?_, ?_⟩
            · have hp := hpos k ⟨hk1, hkm⟩
              rwa [Nat.sub_add_cancel hk1] at hp
            · rcases (by omega : k ≤ m - 1 ∨ k = m) with hk | rfl
              · have hp := hpast k ⟨hk1, hk⟩
                have hkl : k < m := by omega
                rw [Nat.sub_add_cancel hk1] at hp
                simpa [hkl] using hp
              · exact hm_eq
          · intro hall
            refine ⟨(hall m ⟨hm, le_rfl⟩).2, ?_, ?_⟩
            · intro k ⟨hk1, hk⟩
              have hkl : k < m := by omega
              rw [Nat.sub_add_cancel hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]
              exact (hall k ⟨hk1, hk.trans (Nat.sub_le m 1)⟩).2
            · intro k ⟨hk1, hk⟩
              rw [Nat.sub_add_cancel hk1]; exact (hall k ⟨hk1, hk⟩).1
        rw [hev_lhs2, hev_qfut, hev_qpast] at hmc2
        have hposP :
            0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m} :=
          lt_of_lt_of_le hBm_pos ((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono fun t ht ↦
            (ht m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).1)
        have hposM :
            0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} :=
          lt_of_lt_of_le hBm_pos ((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono fun t ht ↦
            (ht m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).2)
        have hnetP :
            (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m} ≠ ⊤ :=
          pmf_toOuterMeasure_ne_top _ _
        have hnetM :
            (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} ≠ ⊤ :=
          pmf_toOuterMeasure_ne_top _ _
        have hkP := kernel_formula_pos ξ η hξ₁ hξm hm
          (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.1 (xPlus x (m + 1)).2.2 hposP
        have hkM := kernel_formula_neg ξ η hξ₁ hξm hm
          (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.1 (xMinus x (m + 1)).2.2 hposM
        have hdivP :
            (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                {t | YPlus t.1 (m + 1) = xPlus x (m + 1) ∧ YPlus t.1 m = xPlus x m} =
              (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m} *
                (if (xPlus x m).1 = 0 then
                    (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xPlus x m).1 : ℝ≥0∞) /
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
                      ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
                    (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x m).1 (xPlus x m).2.2)) := by
          have hkP' :
              (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                  {t | YPlus t.1 (m + 1) = xPlus x (m + 1) ∧ YPlus t.1 m = xPlus x m} /
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m} =
                (if (xPlus x m).1 = 0 then
                    (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xPlus x m).1 : ℝ≥0∞) /
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
                      ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
                    (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x m).1 (xPlus x m).2.2)) := by
            convert hkP.2 <;> simp only [xPlus]
          rw [← hkP', mul_comm, ENNReal.div_mul_cancel hposP.ne' hnetP]
        have hdivM :
            (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ YMinus t.1 m = xMinus x m} =
              (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} *
                (if (xMinus x m).1 = 0 then
                    (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xMinus x m).1 : ℝ≥0∞) /
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
                      ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
                    (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x m).1 (xMinus x m).2.2)) := by
          have hkM' :
              (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                  {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ YMinus t.1 m = xMinus x m} /
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} =
                (if (xMinus x m).1 = 0 then
                    (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xMinus x m).1 : ℝ≥0∞) /
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
                      ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
                    (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x m).1 (xMinus x m).2.2)) := by
            convert hkM.2 <;> simp only [xMinus]
          rw [← hkM', mul_comm, ENNReal.div_mul_cancel hposM.ne' hnetM]
        have hB_prod : B (m + 1) = B m *
            (if (xPlus x m).1 = 0 then (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
              else (((xPlus x m).1 : ℝ≥0∞) /
                  ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
                pmfConvPower (etaStarPMF ξ η)
                  ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
                  ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
                (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                    (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                  pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2)) *
            (if (xMinus x m).1 = 0 then (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
              else (((xMinus x m).1 : ℝ≥0∞) /
                  ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
                pmfConvPower (etaStarPMF ξ η)
                  ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
                  ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
                (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                    (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                  pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                    (xMinus x m).1 (xMinus x m).2.2)) := by
          have hmul1 :
              (B (m + 1) *
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m}) *
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} =
              (B m *
                (if (xPlus x m).1 = 0 then (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xPlus x m).1 : ℝ≥0∞) /
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
                      ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
                    (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2)) *
                (if (xMinus x m).1 = 0 then (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
                  else (((xMinus x m).1 : ℝ≥0∞) /
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
                    pmfConvPower (etaStarPMF ξ η)
                      ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
                      ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
                    (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x m).1 (xMinus x m).2.2)) *
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m}) *
                (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m} := by
            calc (B (m + 1) *
                  (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = xPlus x m}) *
                  (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = xMinus x m}
                = (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                      {t | YPlus t.1 (m + 1) = xPlus x (m + 1) ∧ YPlus t.1 m = xPlus x m} *
                    ((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                        {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ ∀ k ∈ Finset.Icc 1 m,
                          YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} *
                      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                        {t | YMinus t.1 m = xMinus x m}) := by
                  dsimp only [B]; rw [hmc1]; ring
              _ = (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                      {t | YPlus t.1 (m + 1) = xPlus x (m + 1) ∧ YPlus t.1 m = xPlus x m} *
                    ((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
                        {t | YMinus t.1 (m + 1) = xMinus x (m + 1) ∧ YMinus t.1 m = xMinus x m} *
                      B m) := by
                  rw [hmc2]
              _ = _ := by rw [hdivP, hdivM]; ring
          have hc1 := (ENNReal.mul_left_inj hposM.ne' hnetM).mp hmul1
          exact (ENNReal.mul_left_inj hposP.ne' hnetP).mp hc1
        have hP_step :
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 *
              (if (xPlus x m).1 = 0 then (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
                else (((xPlus x m).1 : ℝ≥0∞) /
                    ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
                  pmfConvPower (etaStarPMF ξ η)
                    ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
                    ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
                  (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                      (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2)) =
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 *
                (if (m : ℤ) ≤ maxActiveLevel x ∧ 1 ≤ m then
                    (1 / (levelVertexCount x m : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                        (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
                      (x ((m : ℤ) - 1) m : ℝ≥0∞)
                  else 1) := by
          have hnuP_ne0 :
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 ≠ 0 := by
            simpa only [xPlus] using hkP.1.ne'
          have hnuP_net :
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
          by_cases hxp : (xPlus x m).1 = 0
          · have hxr : (xPlus x m).2.2 = 0 := by
              by_contra hne
              have h0 :
                  pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 = 0 := by
                rw [hxp]; simp [pmfConvPower_zero, PMF.pure_apply, hne]
              exact hnuP_ne0 h0
            simp only [hxp, ↓reduceIte]
            by_cases hmax_m : (m : ℤ) ≤ maxActiveLevel x
            · simp only [hmax_m, hm, and_self, ↓reduceIte]
              have hx0 : x ((m : ℤ) - 1) m = 0 := by simpa [xPlus] using hxp
              rw [hx0, Nat.cast_zero, mul_zero, mul_zero]
              have hm_pos : 0 < levelVertexCount x m := hcont m (hmin0.trans (by omega)) hmax_m
              have hnm_sum : x m m + x ((m : ℤ) + 1) m ≠ 0 := by
                rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega), hx0, zero_add] at hm_pos
                omega
              have hne0 : xPlus x (m + 1) ≠ (0, 0, 0) := by
                intro heq
                rw [xPlus] at heq
                have he1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
                rw [he1] at heq
                have hb0 : x m m = 0 := congrArg (·.2.1) heq
                have hc0 : x ((m + 1 : ℕ) : ℤ) m = 0 := congrArg (·.2.2) heq
                have hc0' : x ((m : ℤ) + 1) m = 0 := by
                  simpa [Nat.cast_add, Nat.cast_one] using hc0
                omega
              simp only [hne0, ↓reduceIte, mul_zero]
            · simp only [hmax_m, false_and, ↓reduceIte]
              have hgt := hgt_max m (by omega)
              have hx1 : xPlus x (m + 1) = (0, 0, 0) := by
                rw [xPlus]
                have he1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
                have he2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
                have hgt1 := hgt_max ((m : ℤ) + 1) (by omega)
                rw [he1, he2, hgt.2 ((m : ℤ) + 1) (by norm_num), hgt.2 m (by norm_num),
                  hgt1.2 m (by norm_num)]
              simp only [hx1, hxr, ↓reduceIte, mul_one]
          · have hmax_m : (m : ℤ) ≤ maxActiveLevel x := by
              by_contra hnot
              have hgt := hgt_max m (by omega)
              have hnm0 := hgt.1
              rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)] at hnm0
              have : (xPlus x m).1 = 0 := by rw [xPlus]; omega
              exact hxp this
            simp only [hxp, hmax_m, hm, and_self, ↓reduceIte]
            have hsum_eq : (xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 =
                levelVertexCount x m := by
              rw [xPlus, xPlus, levelVertexCount_def, ite_eq_right_iff.mpr (by omega)]
              have he1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
              have he2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
              rw [he1, he2]; ring
            have htrip_eq : ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) =
                (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) := by
              rw [xPlus, xPlus]
              have he1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
              have he2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
              rw [he1, he2]
            have hfirst : (xPlus x m).1 = x ((m : ℤ) - 1) m := by rw [xPlus]
            rw [hsum_eq, htrip_eq, hfirst]
            calc pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 *
                  (((x ((m : ℤ) - 1) m : ℝ≥0∞) / (levelVertexCount x m : ℝ≥0∞)) *
                    pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                      (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
                    (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2))
                = (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                        (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 *
                      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2) *
                    (((x ((m : ℤ) - 1) m : ℝ≥0∞) / (levelVertexCount x m : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                        (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1))) := by ring
              _ = pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                      (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 *
                    ((1 / (levelVertexCount x m : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                        (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
                      (x ((m : ℤ) - 1) m : ℝ≥0∞)) := by
                  rw [ENNReal.div_mul_cancel hnuP_ne0 hnuP_net]
                  simp only [ENNReal.div_eq_inv_mul]; ring
        have hM_step :
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 *
              (if (xMinus x m).1 = 0 then (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
                else (((xMinus x m).1 : ℝ≥0∞) /
                    ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
                  pmfConvPower (etaStarPMF ξ η)
                    ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
                    ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
                  (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                      (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                    pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2)) =
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                  (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 *
                (if minActiveLevel x ≤ -(m : ℤ) ∧ 1 ≤ m then
                    (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                        (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                          x (-(m : ℤ)) (-(m : ℤ) + 1)) *
                      (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)
                  else 1) := by
          have hnuM_ne0 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
              (xMinus x m).1 (xMinus x m).2.2 ≠ 0 := by
            simpa only [xMinus] using hkM.1.ne'
          have hnuM_net : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
              (xMinus x m).1 (xMinus x m).2.2 ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
          by_cases hxp : (xMinus x m).1 = 0
          · have hxr : (xMinus x m).2.2 = 0 := by
              by_contra hne
              have h0 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                  (xMinus x m).1 (xMinus x m).2.2 = 0 := by
                rw [hxp]; simp [pmfConvPower_zero, PMF.pure_apply, hne]
              exact hnuM_ne0 h0
            simp only [hxp, ↓reduceIte]
            by_cases hmin_m : minActiveLevel x ≤ -(m : ℤ)
            · simp only [hmin_m, hm, and_self, ↓reduceIte]
              have hx0 : x (-(m : ℤ) + 1) (-(m : ℤ)) = 0 := by simpa [xMinus] using hxp
              rw [hx0, Nat.cast_zero, mul_zero, mul_zero]
              have hm_pos : 0 < levelVertexCount x (-(m : ℤ)) :=
                hcont (-(m : ℤ)) hmin_m ((by omega : -(m : ℤ) ≤ 0).trans hmax0)
              have hnm_sum :
                  x (-(m : ℤ)) (-(m : ℤ)) + x (-(m : ℤ) - 1) (-(m : ℤ)) ≠ 0 := by
                rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega), hx0] at hm_pos
                omega
              have hne0 : xMinus x (m + 1) ≠ (0, 0, 0) := by
                intro heq
                rw [xMinus] at heq
                have he1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
                have he2 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
                rw [he1, he2] at heq
                have hb0 : x (-(m : ℤ)) (-(m : ℤ)) = 0 := congrArg (·.2.1) heq
                have hc0 : x (-(m : ℤ) - 1) (-(m : ℤ)) = 0 := congrArg (·.2.2) heq
                omega
              simp only [hne0, ↓reduceIte, mul_zero]
            · simp only [hmin_m, false_and, ↓reduceIte]
              have hlt := hlt_min (-(m : ℤ)) (by omega)
              have hx1 : xMinus x (m + 1) = (0, 0, 0) := by
                rw [xMinus]
                have hlt1 := hlt_min (-(m : ℤ) - 1) (by omega)
                have he1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
                have he2 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
                have ha1 : |-(m : ℤ) - 1 - -(m : ℤ)| ≤ 1 := by
                  rw [show -(m : ℤ) - 1 - -(m : ℤ) = -1 by omega]; norm_num
                have ha2 : |-(m : ℤ) - (-(m : ℤ) - 1)| ≤ 1 := by
                  rw [show -(m : ℤ) - (-(m : ℤ) - 1) = 1 by omega]; norm_num
                rw [he1, he2, hlt.2 (-(m : ℤ) - 1) ha1, hlt.2 (-(m : ℤ)) (by norm_num),
                  hlt1.2 (-(m : ℤ)) ha2]
              simp only [hx1, hxr, ↓reduceIte, mul_one]
          · have hmin_m : minActiveLevel x ≤ -(m : ℤ) := by
              by_contra hnot
              have hlt := hlt_min (-(m : ℤ)) (by omega)
              have hnm0 := hlt.1
              rw [levelVertexCount_def, ite_eq_right_iff.mpr (by omega)] at hnm0
              have : (xMinus x m).1 = 0 := by rw [xMinus]; omega
              exact hxp this
            simp only [hxp, hmin_m, hm, and_self, ↓reduceIte]
            have hsum_eq : (xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 =
                levelVertexCount x (-(m : ℤ)) := by
              rw [xMinus, xMinus, levelVertexCount_def, ite_eq_right_iff.mpr (by omega)]
              have he1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
              have he2 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
              rw [he1, he2]; ring
            have htrip_eq : ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) =
                (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                  x (-(m : ℤ)) (-(m : ℤ) + 1)) := by
              rw [xMinus, xMinus]
              have he1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
              have he2 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
              rw [he1, he2]
            have hfirst : (xMinus x m).1 = x (-(m : ℤ) + 1) (-(m : ℤ)) := by rw [xMinus]
            rw [hsum_eq, htrip_eq, hfirst]
            calc pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 *
                  (((x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞) /
                      (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                    pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                      (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                        x (-(m : ℤ)) (-(m : ℤ) + 1)) *
                    (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2))
                = (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                        (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 *
                      pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2) *
                    (((x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞) /
                        (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                        (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                          x (-(m : ℤ)) (-(m : ℤ) + 1))) := by ring
              _ = pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                      (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 *
                    ((1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
                      pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                        (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                          x (-(m : ℤ)) (-(m : ℤ) + 1)) *
                      (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)) := by
                  rw [ENNReal.div_mul_cancel hnuM_ne0 hnuM_net]
                  simp only [ENNReal.div_eq_inv_mul]; ring
        rw [hB_prod, ih, Nat.add_sub_cancel, hsucc]
        have hp1 :
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x ((m : ℤ) - 1) m) (x m ((m : ℤ) - 1)) =
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 := rfl
        have hm1' : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (x (-(m : ℤ) + 1) (-(m : ℤ)))
            (x (-(m : ℤ)) (-(m : ℤ) + 1)) =
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 := rfl
        have hxP1 : (xPlus x (m + 1)).1 = x ((m + 1 : ℕ) - 1 : ℤ) (m + 1 : ℕ) ∧
            (xPlus x (m + 1)).2.2 = x (m + 1 : ℕ) ((m + 1 : ℕ) - 1 : ℤ) := ⟨rfl, rfl⟩
        have hxM1 :
            (xMinus x (m + 1)).1 = x (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)) ∧
            (xMinus x (m + 1)).2.2 =
              x (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1) := ⟨rfl, rfl⟩
        rw [hp1, hm1']
        let fP := if (xPlus x m).1 = 0 then (if xPlus x (m + 1) = (0, 0, 0) then 1 else 0)
          else (((xPlus x m).1 : ℝ≥0∞) /
              ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2 : ℕ)) *
            pmfConvPower (etaStarPMF ξ η)
              ((xPlus x m).1 + (xPlus x (m + 1)).2.1 + (xPlus x (m + 1)).2.2)
              ((xPlus x m).2.2, (xPlus x (m + 1)).2.1, (xPlus x (m + 1)).1) *
            (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 /
              pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2)
        let fM := if (xMinus x m).1 = 0 then (if xMinus x (m + 1) = (0, 0, 0) then 1 else 0)
          else (((xMinus x m).1 : ℝ≥0∞) /
              ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2 : ℕ)) *
            pmfConvPower (etaStarPMF ξ η)
              ((xMinus x m).1 + (xMinus x (m + 1)).2.1 + (xMinus x (m + 1)).2.2)
              ((xMinus x (m + 1)).1, (xMinus x (m + 1)).2.1, (xMinus x m).2.2) *
            (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 /
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2)
        let gP := if (m : ℤ) ≤ maxActiveLevel x ∧ 1 ≤ m then
            (1 / (levelVertexCount x m : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF ξ η) (levelVertexCount x m)
                (x m ((m : ℤ) - 1), x m m, x m ((m : ℤ) + 1)) *
              (x ((m : ℤ) - 1) m : ℝ≥0∞)
          else 1
        let gM := if minActiveLevel x ≤ -(m : ℤ) ∧ 1 ≤ m then
            (1 / (levelVertexCount x (-(m : ℤ)) : ℝ≥0∞)) *
              pmfConvPower (etaStarPMF ξ η) (levelVertexCount x (-(m : ℤ)))
                (x (-(m : ℤ)) (-(m : ℤ) - 1), x (-(m : ℤ)) (-(m : ℤ)),
                  x (-(m : ℤ)) (-(m : ℤ) + 1)) *
              (x (-(m : ℤ) + 1) (-(m : ℤ)) : ℝ≥0∞)
          else 1
        change (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 *
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 *
            pathFactor ξ η x (m - 1)) * fP * fM =
          (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x ((m + 1 : ℕ) - 1 : ℤ) (m + 1 : ℕ))
              (x (m + 1 : ℕ) ((m + 1 : ℕ) - 1 : ℤ)) *
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
              (x (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))
              (x (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1))) *
          ((gP * gM) * pathFactor ξ η x (m - 1))
        have hP' : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 * fP =
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
              (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 * gP :=
          hP_step
        have hM' :
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 * fM =
              pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 * gM :=
          hM_step
        calc (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 *
                pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 *
                pathFactor ξ η x (m - 1)) * fP * fM
            = (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (xPlus x m).1 (xPlus x m).2.2 * fP) *
                (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (xMinus x m).1 (xMinus x m).2.2 * fM) *
                pathFactor ξ η x (m - 1) := by ring
          _ = (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
                  (xPlus x (m + 1)).1 (xPlus x (m + 1)).2.2 * gP) *
                (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm)
                  (xMinus x (m + 1)).1 (xMinus x (m + 1)).2.2 * gM) *
                pathFactor ξ η x (m - 1) := by rw [hP', hM']
          _ = _ := by rw [hxP1.1, hxP1.2, hxM1.1, hxM1.2]; ring
  let m : ℕ := max (maxActiveLevel x).toNat (-minActiveLevel x).toNat + 2
  have hm_ge : 1 ≤ m := by omega
  have hm_gt_pos : maxActiveLevel x < ((m - 1 : ℕ) : ℤ) := by omega
  have hm_gt_neg : -((m - 1 : ℕ) : ℤ) < minActiveLevel x := by omega
  have hev_all :
      {t : WellLabelledTree 0 | ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} =
        {t | ∀ k ∈ Finset.Icc 1 m, YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} := by
    rw [show {t : WellLabelledTree 0 | ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} =
        {t | ∀ k : ℕ, 1 ≤ k → YPlus t.1 k = xPlus x k ∧ YMinus t.1 k = xMinus x k} by
      ext t; exact hasDeltaProfile_iff_YPlus_YMinus x t.1]
    ext t; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨fun h k hk ↦ h k hk.1, fun h k hk ↦ ?_⟩
    by_cases hkm : k ≤ m
    · exact h k ⟨hk, hkm⟩
    · have hm_mem := h m ⟨hm_ge, le_rfl⟩
      have hgt_m_pos : maxActiveLevel x < (m : ℤ) := by omega
      have hgt_m1_pos : maxActiveLevel x < (m : ℤ) - 1 := by omega
      have hlt_m_neg : -(m : ℤ) < minActiveLevel x := by omega
      have hlt_m1_neg : -(m : ℤ) + 1 < minActiveLevel x := by omega
      have hxPm : xPlus x m = (0, 0, 0) := by
        rw [xPlus, (hgt_m1_pos |> hgt_max _).2 m (by norm_num),
          (hgt_m1_pos |> hgt_max _).2 ((m : ℤ) - 1) (by norm_num),
          (hgt_m_pos |> hgt_max _).2 ((m : ℤ) - 1) (by norm_num)]
      have hxMm : xMinus x m = (0, 0, 0) := by
        rw [xMinus, (hlt_m1_neg |> hlt_min _).2 (-(m : ℤ)) (by norm_num),
          (hlt_m1_neg |> hlt_min _).2 (-(m : ℤ) + 1) (by norm_num),
          (hlt_m_neg |> hlt_min _).2 (-(m : ℤ) + 1) (by norm_num)]
      have hedP : edgeCount ((m : ℤ) - 1) m t.1 = 0 := by
        have := congrArg (·.1) (hm_mem.1.trans hxPm); rwa [YPlus_def] at this
      have hedM : edgeCount (-(m : ℤ) + 1) (-(m : ℤ)) t.1 = 0 := by
        have := congrArg (·.1) (hm_mem.2.trans hxMm); rwa [YMinus_def] at this
      have hall_le := allLabels_le_of_edgeCount_eq_zero hm_ge t.2 hedP
      have hall_ge := allLabels_ge_of_edgeCount_eq_zero hm_ge t.2 hedM
      have hgt_k_pos : maxActiveLevel x < (k : ℤ) := by omega
      have hgt_k1_pos : maxActiveLevel x < (k : ℤ) - 1 := by omega
      have hlt_k_neg : -(k : ℤ) < minActiveLevel x := by omega
      have hlt_k1_neg : -(k : ℤ) + 1 < minActiveLevel x := by omega
      have hxPk : xPlus x k = (0, 0, 0) := by
        rw [xPlus, (hgt_k1_pos |> hgt_max _).2 k (by norm_num),
          (hgt_k1_pos |> hgt_max _).2 ((k : ℤ) - 1) (by norm_num),
          (hgt_k_pos |> hgt_max _).2 ((k : ℤ) - 1) (by norm_num)]
      have hxMk : xMinus x k = (0, 0, 0) := by
        rw [xMinus, (hlt_k1_neg |> hlt_min _).2 (-(k : ℤ)) (by norm_num),
          (hlt_k1_neg |> hlt_min _).2 (-(k : ℤ) + 1) (by norm_num),
          (hlt_k_neg |> hlt_min _).2 (-(k : ℤ) + 1) (by norm_num)]
      refine ⟨?_, ?_⟩
      · rw [hxPk, YPlus_def]
        rw [edgeCount_eq_zero_of_allLabels_le_lt hall_le (by omega),
          edgeCount_eq_zero_of_allLabels_le_lt hall_le (by omega),
          edgeCount_eq_zero_of_allLabels_le_lt hall_le (by omega)]
      · rw [hxMk, YMinus_def]
        rw [edgeCount_eq_zero_of_allLabels_ge_gt hall_ge (by omega),
          edgeCount_eq_zero_of_allLabels_ge_gt hall_ge (by omega),
          edgeCount_eq_zero_of_allLabels_ge_gt hall_ge (by omega)]
  have hB_eq : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} = B m := by
    dsimp only [B]; rw [hev_all]
  rw [hB_eq, hind m hm_ge]
  have hgt_m : maxActiveLevel x < (m : ℤ) := by omega
  have hgt_m1 : maxActiveLevel x < (m : ℤ) - 1 := by omega
  have hlt_m : -(m : ℤ) < minActiveLevel x := by omega
  have hlt_m1 : -(m : ℤ) + 1 < minActiveLevel x := by omega
  have hnuP_m :
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) (x ((m : ℤ) - 1) m) (x m ((m : ℤ) - 1)) =
        1 := by
    rw [(hgt_m1 |> hgt_max _).2 m (by norm_num),
      (hgt_m |> hgt_max _).2 ((m : ℤ) - 1) (by norm_num)]
    simp
  have hnuM_m : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (x (-(m : ℤ) + 1) (-(m : ℤ)))
      (x (-(m : ℤ)) (-(m : ℤ) + 1)) = 1 := by
    rw [(hlt_m1 |> hlt_min _).2 (-(m : ℤ)) (by norm_num),
      (hlt_m |> hlt_min _).2 (-(m : ℤ) + 1) (by norm_num)]
    simp
  have hpf : pathFactor ξ η x (m - 1) =
      (∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x k)
              (x k (k - 1), x k k, x k (k + 1))) *
        (∏ k ∈ Finset.Icc (1 : ℤ) (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) := by
    dsimp only [pathFactor]
    rw [max_eq_left (le_of_lt hm_gt_neg), min_eq_left (le_of_lt hm_gt_pos)]
  rw [hnuP_m, hnuM_m, one_mul, one_mul, hpf]

end Papers.arxiv_2611_12525
