module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Thiago A. de Queiroz,
   Rafael C. S. Schouery, "Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A
   new state-of-the-art solver", arXiv:2604.05232, https://arxiv.org/abs/2604.05232. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05232.FixingByDominance

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixing-by-Dominance: Cross-Item Skipping and Multi-Step Propagation (Lemmas 9–11)

Formalizes the cross-item fixing-by-dominance criteria (Lemmas 9, 10, and 11) and their
propagation across intermediate dynamic programming steps `A[j+1, j'-1]` from Section 4.5 of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.isDominatedOrUpperPruned`: elimination by dominance, upper weight
  limit `W_max`, or state-based LP bound `B(s) < z + 1`.
* `Papers.arxiv_2604_05232.IsPropagatedDP`: sound multi-step DP transition relation with
  dynamic `W_max` and efficiency tightening across intermediate items `A[j+1, j'-1]`.

## Main results

* `Papers.arxiv_2604_05232.lemma_dominance_right`, `lemma_dominance_right_propagated`, and
  `lemma_dominance_right_pruned_no_improved`: Lemma 9 (`lm::dominance_right`, `main.tex:403-409`).
* `Papers.arxiv_2604_05232.lemma_dominance_left`, `lemma_dominance_left_propagated`, and
  `lemma_dominance_left_pruned_no_improved`: Lemma 10 (`lm::dominance_left`, `main.tex:411-417`).
* `Papers.arxiv_2604_05232.lemma_dominance_right_2`, `lemma_dominance_right_2_exists`, and
  `lemma_dominance_right_2_propagated`: Lemma 11 (`lm::dominance_right_2`, `main.tex:419-421`).
-/

public section

namespace Papers.arxiv_2604_05232

/-! ### Part 1: Direct Cross-Item Dominance (Lemmas 9, 10, 11) -/

/-- Helper chain construction for dominance-right (Lemmas 9 and 11):
given `b ≤ i`, `w_i ≤ w_{i'}`, `p_{i'} ≤ p_i * ⌊w_{i'}/w_i⌋`, and efficiency bracket
`e_{i'} ≤ spec.eR ≤ e_i ≤ spec.eL`, for any `s' ∈ S` and `k' ≥ 1`, either
`s'.addCopies inst b i' k'` is eliminated by `(spec, S)`, OR there exist `r < k' * ⌊w_{i'}/w_i⌋`
and `t ∈ S` dominating `s'.addCopies inst b i r` such that `t.addCopies inst b i 1` is a new
state (`spec.isNewState S (t.addCopies inst b i 1)`). -/
private theorem dom_right_chain {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec : PruningSpec} {S : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    {s' : DPState} (hs' : s' ∈ S) (k' : ℕ) :
    spec.isEliminated S (s'.addCopies inst b i' k') ∨
      ∃ r < k' * (inst.weight i' / inst.weight i), ∃ t ∈ S,
        t.dominates (s'.addCopies inst b i r) ∧
        spec.isNewState S (t.addCopies inst b i 1) := by
  set h := inst.weight i' / inst.weight i
  have hh_pos : 1 ≤ h := (Nat.le_div_iff_mul_le (inst.weight_pos i)).mpr (by simpa using hw_ge)
  have hhw : h * inst.weight i ≤ inst.weight i' := by
    rw [mul_comm]; exact Nat.mul_div_le (inst.weight i') (inst.weight i)
  have hchain : ∀ m ≤ k' * h,
      (∃ t ∈ S, t.dominates (s'.addCopies inst b i m)) ∨
      spec.isEliminated S (s'.addCopies inst b i' k') ∨
      (∃ r < k' * h, ∃ t ∈ S,
        t.dominates (s'.addCopies inst b i r) ∧ spec.isNewState S (t.addCopies inst b i 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Or.inl ⟨s', hs', by simp [DPState.dominates_refl]⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨t, htS, hdom⟩ | helim | hnew
      · by_cases htel : spec.isEliminated S (t.addCopies inst b i 1)
        · rw [spec.isEliminated_iff] at htel
          rcases htel with ⟨u, huS, hu_dom⟩ | ht_pr
          · left
            refine ⟨u, huS, DPState.dominates_trans hu_dom ?_⟩
            have h1 := DPState.dominates_addCopies inst b i 1 hdom
            rwa [DPState.addCopies_add] at h1
          · right; left
            rw [spec.isEliminated_iff]
            right
            have hshift_dom :
                (t.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (m : ℤ) * (inst.profit i : ℤ))
                  ((k' : ℤ) * (inst.weight i' : ℤ) - (m : ℤ) * (inst.weight i : ℤ))).dominates
                (s'.addCopies inst b i' k') := by
              have h1 := DPState.dominates_shift hdom
                ((k' : ℤ) * (inst.profit i' : ℤ) - (m : ℤ) * (inst.profit i : ℤ))
                ((k' : ℤ) * (inst.weight i' : ℤ) - (m : ℤ) * (inst.weight i : ℤ))
              have heq : (s'.addCopies inst b i m).shift
                  ((k' : ℤ) * (inst.profit i' : ℤ) - (m : ℤ) * (inst.profit i : ℤ))
                  ((k' : ℤ) * (inst.weight i' : ℤ) - (m : ℤ) * (inst.weight i : ℤ)) =
                  s'.addCopies inst b i' k' := by
                ext
                · simp [inst.modProfit_of_ge hi, inst.modProfit_of_ge hi']
                · simp [inst.modWeight_of_ge hi, inst.modWeight_of_ge hi']
              rwa [heq] at h1
            have ht1_w0 : 0 ≤ (t.addCopies inst b i 1).weight := by
              simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi, Nat.cast_one, one_mul]
              have h0 := hS0 t htS
              have hw : (0 : ℤ) ≤ (inst.weight i : ℤ) := Int.natCast_nonneg _
              linarith
            have hw_inc : (t.addCopies inst b i 1).weight ≤
                (t.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (m : ℤ) * (inst.profit i : ℤ))
                  ((k' : ℤ) * (inst.weight i' : ℤ) - (m : ℤ) * (inst.weight i : ℤ))).weight := by
              simp only [DPState.addCopies_weight, DPState.shift_weight, inst.modWeight_of_ge hi,
                Nat.cast_one, one_mul]
              have h1 : (m + 1) * inst.weight i ≤ k' * inst.weight i' := by
                calc (m + 1) * inst.weight i ≤ (k' * h) * inst.weight i :=
                      Nat.mul_le_mul_right _ hm
                  _ = k' * (h * inst.weight i) := mul_assoc _ _ _
                  _ ≤ k' * inst.weight i' := Nat.mul_le_mul_left k' hhw
              have h1z : ((m : ℤ) + 1) * (inst.weight i : ℤ) ≤
                  (k' : ℤ) * (inst.weight i' : ℤ) := by
                exact_mod_cast h1
              linarith
            have hshift_pr : spec.isPruned
                (t.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (m : ℤ) * (inst.profit i : ℤ))
                  ((k' : ℤ) * (inst.weight i' : ℤ) - (m : ℤ) * (inst.weight i : ℤ))) := by
              rw [spec.isPruned_iff] at ht_pr ⊢
              rcases ht_pr with hneg | hgt | hlp
              · exact absurd hneg (not_lt.mpr ht1_w0)
              · exact Or.inr (Or.inl (lt_of_lt_of_le hgt hw_inc))
              · refine Or.inr (Or.inr (lt_of_le_of_lt ?_ hlp))
                exact stateLPBoundOpt_dom_right_le inst hi hw_ge hp_le heR_lo heR_hi heL_hi t hm
            exact PruningSpec.isPruned_of_dominates hshift_dom (le_trans ht1_w0 hw_inc) hshift_pr
        · right; right
          exact ⟨m, hm, t, htS, hdom, htel⟩
      · exact Or.inr (Or.inl helim)
      · exact Or.inr (Or.inr hnew)
  rcases hchain (k' * h) le_rfl with ⟨t, htS, hdom⟩ | helim | hnew
  · left
    rw [spec.isEliminated_iff]
    left
    refine ⟨t, htS, DPState.dominates_trans hdom ?_⟩
    constructor
    · simp only [DPState.addCopies_profit, inst.modProfit_of_ge hi, inst.modProfit_of_ge hi']
      have h1 : k' * inst.profit i' ≤ (k' * h) * inst.profit i := by
        calc k' * inst.profit i' ≤ k' * (inst.profit i * h) := Nat.mul_le_mul_left k' hp_le
          _ = (k' * h) * inst.profit i := by ring
      have h1z : (k' : ℤ) * (inst.profit i' : ℤ) ≤ ((k' * h : ℕ) : ℤ) * (inst.profit i : ℤ) := by
        exact_mod_cast h1
      linarith
    · simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi, inst.modWeight_of_ge hi']
      have h1 : (k' * h) * inst.weight i ≤ k' * inst.weight i' := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left k' hhw
      have h1z : ((k' * h : ℕ) : ℤ) * (inst.weight i : ℤ) ≤ (k' : ℤ) * (inst.weight i' : ℤ) := by
        exact_mod_cast h1
      linarith
  · exact Or.inl helim
  · exact Or.inr hnew

/-- Lemma 9 (`lm::dominance_right`, direct state-set statement, `main.tex:403-409`, proof
`1001-1004`):
for right items `i, i' ≥ b` with `w_{i'} ≥ w_i`, `p_{i'} ≤ p_i ⌊w_{i'}/w_i⌋`, and
`e_{i'} ≤ spec.eR ≤ e_i ≤ spec.eL`, if the 1-copy extension of `S` by `i` generates no new state,
then every `k'`-copy extension (`k' ≥ 1`) of `S` by `i'` is eliminated (dominated or pruned). -/
theorem lemma_dominance_right {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec : PruningSpec} {S : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    (hno_i : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ k' ≥ 1, ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i' k') := by
  intro k' _hk' s hs
  rcases dom_right_chain inst hi hi' hw_ge hp_le heR_lo heR_hi heL_hi hS0 hs k' with
    helim | ⟨_, _, t, htS, _, hnew⟩
  · exact helim
  · exact absurd (hno_i t htS) hnew

/-- Lemma 9 (`lm::dominance_right`, pruned-only literal strengthening):
when the 1-copy extension of `s` by `i` is *pruned* by the LP bound or `W_max` (rather than
merely dominated by another state in `S`), no feasible completion of `s` including `k' ≥ 1`
copies of `i'` can achieve profit `≥ z + 1`. -/
theorem lemma_dominance_right_pruned_no_improved {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec : PruningSpec} (hcap : spec.capacity = inst.capacity)
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    {s : DPState} (hs0 : 0 ≤ s.weight)
    (hpr_i : spec.isPruned (s.addCopies inst b i 1))
    (L R : Finset (Fin n)) (u kL kR : Fin n → ℕ)
    (hWmax : (inst.capacity : ℤ) + ∑ l ∈ L, (u l : ℤ) * (inst.weight l : ℤ) ≤
      (spec.maxWeight : ℤ))
    (hkL : ∀ l ∈ L, kL l ≤ u l)
    (hL_eff : ∀ l ∈ L, ∀ e, spec.eL = some e → e ≤ inst.efficiency l)
    (hL_none : spec.eL = none → ∀ l ∈ L, kL l = 0)
    (hR_eff : ∀ r ∈ R, inst.efficiency r ≤ spec.eR)
    {k' : ℕ} (hk' : 1 ≤ k')
    (hfeas : (s.addCopies inst b i' k').weight - ∑ l ∈ L, (kL l : ℤ) * (inst.weight l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.weight r : ℤ) ≤ (inst.capacity : ℤ)) :
    (s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
      ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) < ((spec.incumbent + 1 : ℕ) : ℤ) := by
  have hh_pos : 1 ≤ inst.weight i' / inst.weight i :=
    (Nat.le_div_iff_mul_le (inst.weight_pos i)).mpr (by simpa using hw_ge)
  have hkh_pos : 0 < k' * (inst.weight i' / inst.weight i) := Nat.mul_pos hk' hh_pos
  have hlp_le : stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i' k') ≤
      stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i 1) := by
    have h0 := stateLPBoundOpt_dom_right_le inst hi hw_ge hp_le (W := spec.capacity)
      heR_lo heR_hi heL_hi s (k' := k') (r := 0) hkh_pos
    have hEq : s.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (0 : ℕ) * (inst.profit i : ℤ))
        ((k' : ℤ) * (inst.weight i' : ℤ) - (0 : ℕ) * (inst.weight i : ℤ)) =
        s.addCopies inst b i' k' := by
      ext <;> simp [inst.modProfit_of_ge hi', inst.modWeight_of_ge hi']
    rwa [hEq] at h0
  rw [spec.isPruned_iff] at hpr_i
  rcases hpr_i with hneg | hgt | hlp
  · exfalso
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi, Nat.cast_one, one_mul] at hneg
    have hw : (0 : ℤ) ≤ (inst.weight i : ℤ) := Int.natCast_nonneg _
    linarith
  · exfalso
    have hw_le : (s.addCopies inst b i 1).weight ≤ (s.addCopies inst b i' k').weight := by
      simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi, inst.modWeight_of_ge hi',
        Nat.cast_one, one_mul]
      have h1 : inst.weight i ≤ k' * inst.weight i' := by
        calc inst.weight i ≤ inst.weight i' := hw_ge
          _ = 1 * inst.weight i' := (one_mul _).symm
          _ ≤ k' * inst.weight i' := Nat.mul_le_mul_right _ hk'
      have h1z : (inst.weight i : ℤ) ≤ (k' : ℤ) * (inst.weight i' : ℤ) := by exact_mod_cast h1
      linarith
    have hgt' : (inst.capacity : ℤ) + ∑ l ∈ L, (u l : ℤ) * (inst.weight l : ℤ) <
        (s.addCopies inst b i' k').weight := lt_of_le_of_lt hWmax (lt_of_lt_of_le hgt hw_le)
    have hinf := maxStateCapacity_valid inst (s.addCopies inst b i' k') L R u kL kR hkL hgt'
    linarith
  · have hcomp := completion_profit_le_stateLPBoundOpt inst (s.addCopies inst b i' k') L R kL kR
      spec.eL spec.eR spec.eR_nonneg spec.eR_le_eL hL_eff hL_none hR_eff hfeas
    rw [← hcap] at hcomp
    have hlt : ((((s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) : ℤ) : ℝ) : WithBot ℝ) <
        ((spec.incumbent + 1 : ℕ) : WithBot ℝ) :=
      lt_of_le_of_lt (le_trans hcomp hlp_le) hlp
    have hlt_r : (((s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) : ℤ) : ℝ) <
        ((spec.incumbent + 1 : ℕ) : ℝ) :=
      WithBot.coe_lt_coe.mp hlt
    exact_mod_cast hlt_r

/-- Lemma 10 (`lm::dominance_left`, direct state-set statement, `main.tex:411-417`, proof
`1006-1009`):
for left items `i', i < b` with `w_{i'} ≤ w_i`, `p_{i'} ≥ p_i`, and `spec.eL = some e` with
`e ≤ e_{i'}`, if every state in `S` has weight at least `max(w_i, d' * w_{i'})` (as guaranteed
in the core-based DP while `i` and `d'` copies of `i'` remain unprocessed) and at most `W_max`,
and the 1-copy removal of `i` from `S` generates no new state, then every `k'`-copy removal
(`1 ≤ k' ≤ d'`) of `i'` from `S` is eliminated (dominated or pruned). -/
theorem lemma_dominance_left {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : i < b) (hi' : i' < b) (hw_le : inst.weight i' ≤ inst.weight i)
    (hp_ge : inst.profit i ≤ inst.profit i')
    {spec : PruningSpec} {S : Set DPState} {e : ℝ} (d' : ℕ)
    (heL : spec.eL = some e) (he_le : e ≤ inst.efficiency i')
    (hSw : ∀ t ∈ S, (inst.weight i : ℤ) ≤ t.weight ∧
      (d' : ℤ) * (inst.weight i' : ℤ) ≤ t.weight ∧ t.weight ≤ (spec.maxWeight : ℤ))
    (hno_i : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ k', 1 ≤ k' → k' ≤ d' → ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i' k') := by
  intro k' hk' hk'd
  induction k' with
  | zero => omega
  | succ m ih =>
    intro s hs
    have hdom_step : (s.addCopies inst b i 1).dominates (s.addCopies inst b i' 1) := by
      constructor
      · simp only [DPState.addCopies_profit, inst.modProfit_of_lt hi, inst.modProfit_of_lt hi',
          Nat.cast_one, one_mul]
        have hpz : (inst.profit i : ℤ) ≤ (inst.profit i' : ℤ) := Int.ofNat_le.mpr hp_ge
        linarith
      · simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, inst.modWeight_of_lt hi',
          Nat.cast_one, one_mul]
        have hwz : (inst.weight i' : ℤ) ≤ (inst.weight i : ℤ) := Int.ofNat_le.mpr hw_le
        linarith
    have hs1_0 : 0 ≤ (s.addCopies inst b i 1).weight := by
      simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, Nat.cast_one, one_mul]
      linarith [(hSw s hs).1]
    have hs1'_0 : 0 ≤ (s.addCopies inst b i' 1).weight := le_trans hs1_0 hdom_step.2
    have hs1'_max : (s.addCopies inst b i' 1).weight ≤ (spec.maxWeight : ℤ) := by
      simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi', Nat.cast_one, one_mul]
      have hw : (0 : ℤ) ≤ (inst.weight i' : ℤ) := Int.natCast_nonneg _
      linarith [(hSw s hs).2.2]
    have h1 := hno_i s hs
    rw [spec.isEliminated_iff] at h1
    cases m with
    | zero =>
      rw [spec.isEliminated_iff]
      rcases h1 with ⟨t, htS, ht_dom⟩ | hpr
      · exact Or.inl ⟨t, htS, DPState.dominates_trans ht_dom hdom_step⟩
      · exact Or.inr (PruningSpec.isPruned_of_dominates hdom_step hs1_0 hpr)
    | succ m' =>
      have hsplit : s.addCopies inst b i' (m' + 1 + 1) =
          (s.addCopies inst b i' 1).addCopies inst b i' (m' + 1) := by
        rw [DPState.addCopies_add, add_comm]
      rw [hsplit]
      rcases h1 with ⟨t, htS, ht_dom⟩ | hpr
      · have hdom_full : (t.addCopies inst b i' (m' + 1)).dominates
            ((s.addCopies inst b i' 1).addCopies inst b i' (m' + 1)) :=
          DPState.dominates_addCopies inst b i' (m' + 1) (DPState.dominates_trans ht_dom hdom_step)
        have ht_el := ih (Nat.succ_pos _) (by omega) t htS
        rw [spec.isEliminated_iff] at ht_el ⊢
        rcases ht_el with ⟨u, huS, hu_dom⟩ | ht_pr
        · exact Or.inl ⟨u, huS, DPState.dominates_trans hu_dom hdom_full⟩
        · have htw0 : 0 ≤ (t.addCopies inst b i' (m' + 1)).weight := by
            simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi']
            have hle_m : ((m' + 1 : ℕ) : ℤ) * (inst.weight i' : ℤ) ≤
                (d' : ℤ) * (inst.weight i' : ℤ) :=
              mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg _)
            linarith [(hSw t htS).2.1]
          exact Or.inr (PruningSpec.isPruned_of_dominates hdom_full htw0 ht_pr)
      · have hpr' : spec.isPruned (s.addCopies inst b i' 1) :=
          PruningSpec.isPruned_of_dominates hdom_step hs1_0 hpr
        exact Or.inr
          (isPruned_addCopies_left_of_pruned inst hi' heL he_le hs1'_0 hs1'_max hpr' (m' + 1))

/-- Lemma 10 (`lm::dominance_left`, pruned-only literal strengthening):
when the 1-copy removal of `i` from `s` is *pruned* (with `w_i ≤ s.weight ≤ W_max`), no feasible
completion of `s` removing `k' ≥ 1` copies of `i'` can achieve profit `≥ z + 1`. -/
theorem lemma_dominance_left_pruned_no_improved {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : i < b) (hi' : i' < b) (hw_le : inst.weight i' ≤ inst.weight i)
    (hp_ge : inst.profit i ≤ inst.profit i')
    {spec : PruningSpec} {e : ℝ} (hcap : spec.capacity = inst.capacity)
    (heL : spec.eL = some e) (he_le : e ≤ inst.efficiency i')
    {s : DPState} (hsw_lo : (inst.weight i : ℤ) ≤ s.weight)
    (hsw_hi : s.weight ≤ (spec.maxWeight : ℤ))
    (hpr_i : spec.isPruned (s.addCopies inst b i 1))
    (L R : Finset (Fin n)) (kL kR : Fin n → ℕ)
    (hL_eff : ∀ l ∈ L, e ≤ inst.efficiency l)
    (hR_eff : ∀ r ∈ R, inst.efficiency r ≤ spec.eR)
    {k' : ℕ} (hk' : 1 ≤ k')
    (hfeas : (s.addCopies inst b i' k').weight - ∑ l ∈ L, (kL l : ℤ) * (inst.weight l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.weight r : ℤ) ≤ (inst.capacity : ℤ)) :
    (s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
      ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) < ((spec.incumbent + 1 : ℕ) : ℤ) := by
  have hdom_step : (s.addCopies inst b i 1).dominates (s.addCopies inst b i' 1) := by
    constructor
    · simp only [DPState.addCopies_profit, inst.modProfit_of_lt hi, inst.modProfit_of_lt hi',
        Nat.cast_one, one_mul]
      have hpz : (inst.profit i : ℤ) ≤ (inst.profit i' : ℤ) := Int.ofNat_le.mpr hp_ge
      linarith
    · simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, inst.modWeight_of_lt hi',
        Nat.cast_one, one_mul]
      have hwz : (inst.weight i' : ℤ) ≤ (inst.weight i : ℤ) := Int.ofNat_le.mpr hw_le
      linarith
  have hs1_0 : 0 ≤ (s.addCopies inst b i 1).weight := by
    simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, Nat.cast_one, one_mul]
    linarith
  have hs1_max : (s.addCopies inst b i 1).weight ≤ (spec.maxWeight : ℤ) := by
    simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, Nat.cast_one, one_mul]
    have hw : (0 : ℤ) ≤ (inst.weight i : ℤ) := Int.natCast_nonneg _
    linarith
  rw [spec.isPruned_iff] at hpr_i
  rcases hpr_i with hneg | hgt | hlp
  · exact absurd hneg (not_lt.mpr hs1_0)
  · exact absurd hgt (not_lt.mpr hs1_max)
  · have hlp1 : stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i' 1) ≤
        stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i 1) :=
      stateLPBoundOpt_mono_dominates spec.eR_nonneg spec.eR_le_eL hdom_step
    have hsplit : s.addCopies inst b i' k' =
        (s.addCopies inst b i' 1).addCopies inst b i' (k' - 1) := by
      rw [DPState.addCopies_add, Nat.add_sub_of_le hk']
    have hlp2 : stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i' k') ≤
        stateLPBoundOpt spec.capacity spec.eL spec.eR (s.addCopies inst b i' 1) := by
      rw [hsplit, heL]
      exact stateLPBoundOpt_addCopies_left_le inst hi' (spec.eR_le_eL e heL) he_le _ (k' - 1)
    have hcomp := completion_profit_le_stateLPBoundOpt inst (s.addCopies inst b i' k') L R kL kR
      spec.eL spec.eR spec.eR_nonneg spec.eR_le_eL
      (fun l hl e' he' ↦ by
        rw [heL] at he'
        cases he'
        exact hL_eff l hl)
      (fun hnone ↦ by rw [heL] at hnone; exact absurd hnone (by simp))
      hR_eff hfeas
    rw [← hcap] at hcomp
    have hlt : ((((s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) : ℤ) : ℝ) : WithBot ℝ) <
        ((spec.incumbent + 1 : ℕ) : WithBot ℝ) :=
      lt_of_le_of_lt (le_trans hcomp (le_trans hlp2 hlp1)) hlp
    have hlt_r : (((s.addCopies inst b i' k').profit - ∑ l ∈ L, (kL l : ℤ) * (inst.profit l : ℤ) +
        ∑ r ∈ R, (kR r : ℤ) * (inst.profit r : ℤ) : ℤ) : ℝ) <
        ((spec.incumbent + 1 : ℕ) : ℝ) :=
      WithBot.coe_lt_coe.mp hlt
    exact_mod_cast hlt_r

/-- Lemma 11 (`lm::dominance_right_2`, existence form, `main.tex:419-421`, proof `1011-1023`):
for right items `i, i' ≥ b` with `w_{i'} ≥ w_i`, `p_{i'} ≤ p_i ⌊w_{i'}/w_i⌋`, and
`e_{i'} ≤ spec.eR ≤ e_i ≤ spec.eL`, if some state `s' ∈ S` generates a new state when extended
by one copy of `i'`, then there exists `t ∈ S` whose single-copy extension by `i` is a new state
AND satisfies `t_w + w_{i'} - (⌊w_{i'}/w_i⌋ - 1) w_i ≤ W_max`. -/
theorem lemma_dominance_right_2_exists {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec : PruningSpec} {S : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    {s' : DPState} (hs' : s' ∈ S)
    (hnew' : spec.isNewState S (s'.addCopies inst b i' 1)) :
    ∃ t ∈ S, spec.isNewState S (t.addCopies inst b i 1) ∧
      t.weight + (inst.weight i' : ℤ) -
        (((inst.weight i' / inst.weight i) - 1 : ℕ) : ℤ) * (inst.weight i : ℤ) ≤
        (spec.maxWeight : ℤ) := by
  rcases dom_right_chain inst hi hi' hw_ge hp_le heR_lo heR_hi heL_hi hS0 hs' 1 with
    helim | ⟨r, hr, t, htS, hdom, hnew_t⟩
  · exact absurd helim hnew'
  · refine ⟨t, htS, hnew_t, ?_⟩
    have hnp := ((spec.isNewState_iff S _).mp hnew').2
    have hs''_max : (s'.addCopies inst b i' 1).weight ≤ (spec.maxWeight : ℤ) :=
      ((spec.not_isPruned_iff _).mp hnp).2.1
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi', Nat.cast_one,
      one_mul] at hs''_max
    have htw_le : t.weight ≤ s'.weight + (r : ℤ) * (inst.weight i : ℤ) := by
      have h2 := hdom.2
      simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi] at h2
      exact h2
    have hr_le : r ≤ inst.weight i' / inst.weight i - 1 := by
      rw [one_mul] at hr
      omega
    have hmul : (r : ℤ) * (inst.weight i : ℤ) ≤
        (((inst.weight i' / inst.weight i) - 1 : ℕ) : ℤ) * (inst.weight i : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hr_le) (Int.natCast_nonneg _)
    linarith

/-- Lemma 11 (`lm::dominance_right_2`, minimum-weight state form, `main.tex:419-421`):
if `s ∈ S` has minimum weight among all states in `S` whose extension by one copy of `i`
generates a new state, then an item `i' > i` with `w_{i'} ≥ w_i` and
`p_{i'} ≤ p_i ⌊w_{i'}/w_i⌋` can generate a new state from `S` only if
`s_w + w_{i'} - (⌊w_{i'}/w_i⌋ - 1) w_i ≤ W_max`. -/
theorem lemma_dominance_right_2 {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec : PruningSpec} {S : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    {s : DPState} (hs_min : ∀ t ∈ S, spec.isNewState S (t.addCopies inst b i 1) →
      s.weight ≤ t.weight)
    (hcan : ∃ s' ∈ S, spec.isNewState S (s'.addCopies inst b i' 1)) :
    s.weight + (inst.weight i' : ℤ) -
      (((inst.weight i' / inst.weight i) - 1 : ℕ) : ℤ) * (inst.weight i : ℤ) ≤
      (spec.maxWeight : ℤ) := by
  rcases hcan with ⟨s', hs', hnew'⟩
  obtain ⟨t, htS, hnew_t, hbound⟩ :=
    lemma_dominance_right_2_exists inst hi hi' hw_ge hp_le heR_lo heR_hi heL_hi hS0 hs' hnew'
  have hst : s.weight ≤ t.weight := hs_min t htS hnew_t
  linarith

/-! ### Part 2: Multi-Step Propagation Across Intermediate DP Steps `A[j+1, j'-1]` -/

/-- Elimination without relying on negative weight: dominated by `S`, exceeding `maxWeight`, or
pruned by the state-based LP bound `B(s) < z + 1`. -/
@[expose]
def isDominatedOrUpperPruned (spec : PruningSpec) (S : Set DPState) (s : DPState) : Prop :=
  (∃ t ∈ S, t.dominates s) ∨ (spec.maxWeight : ℤ) < s.weight ∨
    stateLPBoundOpt spec.capacity spec.eL spec.eR s < ((spec.incumbent + 1 : ℕ) : WithBot ℝ)

/-- `isDominatedOrUpperPruned` implies `isEliminated`. -/
theorem isEliminated_of_isDominatedOrUpperPruned {spec : PruningSpec} {S : Set DPState}
    {s : DPState} (h : isDominatedOrUpperPruned spec S s) : spec.isEliminated S s := by
  rw [spec.isEliminated_iff, spec.isPruned_iff]
  rcases h with hdom | hgt | hlp
  · exact Or.inl hdom
  · exact Or.inr (Or.inr (Or.inl hgt))
  · exact Or.inr (Or.inr (Or.inr hlp))

/-- For a nonnegative-weight state, `isEliminated` implies `isDominatedOrUpperPruned`. -/
theorem isDominatedOrUpperPruned_of_isEliminated {spec : PruningSpec} {S : Set DPState}
    {s : DPState} (hw0 : 0 ≤ s.weight) (h : spec.isEliminated S s) :
    isDominatedOrUpperPruned spec S s := by
  rw [spec.isEliminated_iff, spec.isPruned_iff] at h
  rcases h with hdom | hneg | hgt | hlp
  · exact Or.inl hdom
  · exact absurd hneg (not_lt.mpr hw0)
  · exact Or.inr (Or.inl hgt)
  · exact Or.inr (Or.inr hlp)

/-- `isDominatedOrUpperPruned` is unconditionally closed under dominance. -/
theorem isDominatedOrUpperPruned_of_dominates {spec : PruningSpec} {S : Set DPState}
    {a b : DPState} (hab : a.dominates b) (ha : isDominatedOrUpperPruned spec S a) :
    isDominatedOrUpperPruned spec S b := by
  rcases ha with ⟨t, htS, hta⟩ | hgt | hlp
  · exact Or.inl ⟨t, htS, DPState.dominates_trans hta hab⟩
  · exact Or.inr (Or.inl (lt_of_lt_of_le hgt hab.2))
  · exact Or.inr (Or.inr (lt_of_le_of_lt
      (stateLPBoundOpt_mono_dominates spec.eR_nonneg spec.eR_le_eL hab) hlp))

/-- Sound transition relation for a sequence of intermediate DP steps from `(spec₀, S₀)` to
`(spec₁, S₁)` (`main.tex:149,253-266,295`). -/
@[expose]
def IsPropagatedDP (spec₀ spec₁ : PruningSpec) (S₀ S₁ : Set DPState) : Prop :=
  spec₁.capacity = spec₀.capacity ∧
  spec₁.maxWeight ≤ spec₀.maxWeight ∧
  spec₀.incumbent ≤ spec₁.incumbent ∧
  spec₁.eR ≤ spec₀.eR ∧
  (∀ e', spec₁.eL = some e' → ∃ e, spec₀.eL = some e ∧ e ≤ e') ∧
  (∀ s₁ ∈ S₁, ∃ s₀ ∈ S₀, ∃ dp dw : ℤ,
    s₁ = s₀.shift dp dw ∧
    -((spec₀.maxWeight : ℤ) - (spec₁.maxWeight : ℤ)) ≤ dw ∧
    (∀ x : DPState,
      stateLPBoundOpt spec₁.capacity spec₁.eL spec₁.eR (x.shift dp dw) ≤
        stateLPBoundOpt spec₀.capacity spec₀.eL spec₀.eR x) ∧
    (∀ t₀ ∈ S₀, isDominatedOrUpperPruned spec₁ S₁ (t₀.shift dp dw))) ∧
  (∀ t ∈ S₀, 0 ≤ t.weight) ∧
  (∀ t ∈ S₁, 0 ≤ t.weight)

/-- Concrete construction: a single DP bucket extension by an intermediate item `m` whose
efficiency respects `spec₀`'s bracket (`e_m ≤ eR` if right, `e_m ≥ eL` if left) satisfies
`IsPropagatedDP`. -/
theorem isPropagatedDP_of_dpExtend {n : ℕ} (inst : BKPInstance n) (b m : Fin n) (copies : ℕ)
    (spec₀ spec₁ : PruningSpec) (S₀ : Finset DPState)
    (hS₀ : ∀ t ∈ S₀, (if m < b then (copies : ℤ) * (inst.weight m : ℤ) else 0) ≤ t.weight)
    (hcap : spec₁.capacity = spec₀.capacity)
    (hinc : spec₀.incumbent ≤ spec₁.incumbent)
    (heR : spec₁.eR ≤ spec₀.eR)
    (heL : ∀ e', spec₁.eL = some e' → ∃ e, spec₀.eL = some e ∧ e ≤ e')
    (hWmax : spec₁.maxWeight ≤ spec₀.maxWeight ∧
      (m < b → (copies : ℤ) * (inst.weight m : ℤ) ≤
        (spec₀.maxWeight : ℤ) - (spec₁.maxWeight : ℤ)))
    (hm_eff : if m < b then ∃ e, spec₀.eL = some e ∧ e ≤ inst.efficiency m
      else inst.efficiency m ≤ spec₀.eR ∧ ∀ e, spec₀.eL = some e → inst.efficiency m ≤ e) :
    IsPropagatedDP spec₀ spec₁ (S₀ : Set DPState)
      ((spec₁.dpExtend ((copies : ℤ) * inst.modProfit b m)
        ((copies : ℤ) * inst.modWeight b m) S₀ : Finset DPState) : Set DPState) := by
  have hS₀_nonneg : ∀ t ∈ S₀, 0 ≤ t.weight := fun t ht ↦ by
    have h := hS₀ t ht
    by_cases hm : m < b
    · simp only [hm, ↓reduceIte] at h
      have h0 : (0 : ℤ) ≤ (copies : ℤ) * (inst.weight m : ℤ) := by positivity
      linarith
    · simpa [hm] using h
  refine ⟨hcap, hWmax.1, hinc, heR, heL, ?_, hS₀_nonneg, ?_⟩
  · intro s₁ hs₁
    rcases (PruningSpec.mem_dpExtend_imp hs₁).2 with hs₀ | ⟨t₀, ht₀, rfl⟩
    · refine ⟨s₁, hs₀, 0, 0, by simp, ?_, fun x ↦ ?_, fun u hu ↦ ?_⟩
      · have hle : (spec₁.maxWeight : ℤ) ≤ (spec₀.maxWeight : ℤ) := Int.ofNat_le.mpr hWmax.1
        linarith
      · rw [DPState.shift_zero, hcap]
        exact stateLPBoundOpt_mono_bounds heR heL x
      · rw [DPState.shift_zero]
        exact isDominatedOrUpperPruned_of_isEliminated (hS₀_nonneg u hu)
          (PruningSpec.mem_eliminated_dpExtend hu)
    · refine ⟨t₀, ht₀, (copies : ℤ) * inst.modProfit b m, (copies : ℤ) * inst.modWeight b m,
        rfl, ?_, fun x ↦ ?_, fun u hu ↦ ?_⟩
      · by_cases hm : m < b
        · rw [inst.modWeight_of_lt hm]
          linarith [hWmax.2 hm]
        · rw [inst.modWeight_of_ge (not_lt.mp hm)]
          have hle : (spec₁.maxWeight : ℤ) ≤ (spec₀.maxWeight : ℤ) := Int.ofNat_le.mpr hWmax.1
          have h0 : (0 : ℤ) ≤ (copies : ℤ) * (inst.weight m : ℤ) := by positivity
          linarith
      · calc stateLPBoundOpt spec₁.capacity spec₁.eL spec₁.eR
              (x.shift ((copies : ℤ) * inst.modProfit b m) ((copies : ℤ) * inst.modWeight b m))
            ≤ stateLPBoundOpt spec₀.capacity spec₀.eL spec₀.eR (x.addCopies inst b m copies) := by
              rw [hcap]
              exact stateLPBoundOpt_mono_bounds heR heL (x.addCopies inst b m copies)
          _ ≤ stateLPBoundOpt spec₀.capacity spec₀.eL spec₀.eR x := by
              by_cases hm : m < b
              · simp only [hm, ↓reduceIte] at hm_eff
                rcases hm_eff with ⟨e, heL0, he_le⟩
                rw [heL0]
                exact stateLPBoundOpt_addCopies_left_le inst hm (spec₀.eR_le_eL e heL0) he_le x
                  copies
              · simp only [hm, ↓reduceIte] at hm_eff
                exact stateLPBoundOpt_addCopies_right_le inst (not_lt.mp hm) hm_eff.1 hm_eff.2
                  spec₀.eR_le_eL x copies
      · exact isDominatedOrUpperPruned_of_isEliminated
          (weight_nonneg_of_origin inst (hS₀ u hu) le_rfl)
          (PruningSpec.shift_eliminated_dpExtend hu)
  · intro t ht
    exact (PruningSpec.weight_bounds_of_mem_dpExtend ht).1

/-- Multi-step composition of `IsPropagatedDP`. -/
theorem IsPropagatedDP.trans {spec₀ spec₁ spec₂ : PruningSpec} {S₀ S₁ S₂ : Set DPState}
    (h01 : IsPropagatedDP spec₀ spec₁ S₀ S₁)
    (h12 : IsPropagatedDP spec₁ spec₂ S₁ S₂) :
    IsPropagatedDP spec₀ spec₂ S₀ S₂ := by
  rcases h01 with ⟨hc1, hw1, hi1, hr1, hl1, hstep1, hS0, _⟩
  rcases h12 with ⟨hc2, hw2, hi2, hr2, hl2, hstep2, _, hS2⟩
  refine ⟨hc2.trans hc1, le_trans hw2 hw1, le_trans hi1 hi2, le_trans hr2 hr1, fun e₂ he₂ ↦ ?_,
    ?_, hS0, hS2⟩
  · obtain ⟨e₁, he₁, hle₁⟩ := hl2 e₂ he₂
    obtain ⟨e₀, he₀, hle₀⟩ := hl1 e₁ he₁
    exact ⟨e₀, he₀, le_trans hle₀ hle₁⟩
  · intro s₂ hs₂
    obtain ⟨s₁, hs₁, dp₂, dw₂, rfl, hdw₂, hlp₂, hel₂⟩ := hstep2 s₂ hs₂
    obtain ⟨s₀, hs₀, dp₁, dw₁, rfl, hdw₁, hlp₁, hel₁⟩ := hstep1 s₁ hs₁
    refine ⟨s₀, hs₀, dp₁ + dp₂, dw₁ + dw₂, DPState.shift_shift s₀ dp₁ dw₁ dp₂ dw₂, ?_,
      fun x ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
    · linarith
    · rw [← DPState.shift_shift]
      exact le_trans (hlp₂ (x.shift dp₁ dw₁)) (hlp₁ x)
    · rw [← DPState.shift_shift]
      rcases hel₁ t₀ ht₀ with ⟨u₁, hu₁, hdom⟩ | hgt | hlp
      · exact isDominatedOrUpperPruned_of_dominates (DPState.dominates_shift hdom dp₂ dw₂)
          (hel₂ u₁ hu₁)
      · refine Or.inr (Or.inl ?_)
        simp only [DPState.shift_weight] at hgt ⊢
        linarith
      · refine Or.inr (Or.inr ?_)
        have hinc' : ((spec₁.incumbent + 1 : ℕ) : WithBot ℝ) ≤
            ((spec₂.incumbent + 1 : ℕ) : WithBot ℝ) :=
          WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.add_le_add_right hi2 1)
        exact lt_of_le_of_lt (hlp₂ (t₀.shift dp₁ dw₁)) (lt_of_lt_of_le hlp hinc')

/-- Helper lifting elimination of a shifted state across `IsPropagatedDP`. -/
private theorem propagate_upper_pruned {spec₀ spec₁ : PruningSpec} {S₀ S₁ : Set DPState}
    (hprop : IsPropagatedDP spec₀ spec₁ S₀ S₁)
    {x : DPState} {dp dw : ℤ}
    (hdw : -((spec₀.maxWeight : ℤ) - (spec₁.maxWeight : ℤ)) ≤ dw)
    (hlp_shift : ∀ y : DPState,
      stateLPBoundOpt spec₁.capacity spec₁.eL spec₁.eR (y.shift dp dw) ≤
        stateLPBoundOpt spec₀.capacity spec₀.eL spec₀.eR y)
    (hel_shift : ∀ t₀ ∈ S₀, isDominatedOrUpperPruned spec₁ S₁ (t₀.shift dp dw))
    (hx : isDominatedOrUpperPruned spec₀ S₀ x) :
    spec₁.isEliminated S₁ (x.shift dp dw) := by
  apply isEliminated_of_isDominatedOrUpperPruned
  rcases hx with ⟨t₀, ht₀, hdom⟩ | hgt | hlp
  · exact isDominatedOrUpperPruned_of_dominates (DPState.dominates_shift hdom dp dw)
      (hel_shift t₀ ht₀)
  · refine Or.inr (Or.inl ?_)
    simp only [DPState.shift_weight]
    linarith
  · refine Or.inr (Or.inr ?_)
    have hinc' : ((spec₀.incumbent + 1 : ℕ) : WithBot ℝ) ≤
        ((spec₁.incumbent + 1 : ℕ) : WithBot ℝ) :=
      WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.add_le_add_right hprop.2.2.1 1)
    exact lt_of_le_of_lt (hlp_shift x) (lt_of_lt_of_le hlp hinc')

/-- Lemma 9 (`lm::dominance_right`, propagated to step `j' > j`, `main.tex:403-409`):
if the 1-copy extension of `S_j` by right item `i ≥ b` generates no new state, and `(spec', S')`
is obtained from `(spec, S)` by arbitrary intermediate DP steps `A[j+1, j'-1]`, then at step `j'`
extending `S'` by any `k' ≥ 1` copies of `i'` generates no new state (so `j'` can be skipped). -/
theorem lemma_dominance_right_propagated {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec spec' : PruningSpec} {S S' : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hprop : IsPropagatedDP spec spec' S S')
    (hno_i : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ k' ≥ 1, ∀ s' ∈ S', spec'.isEliminated S' (s'.addCopies inst b i' k') := by
  intro k' hk' s' hs'
  obtain ⟨s₀, hs₀, dp, dw, rfl, hdw, hlp_shift, hel_shift⟩ := hprop.2.2.2.2.2.1 s' hs'
  have hS0 := hprop.2.2.2.2.2.2.1
  have hel₀ := lemma_dominance_right inst hi hi' hw_ge hp_le heR_lo heR_hi heL_hi hS0 hno_i
    k' hk' s₀ hs₀
  have hw0 : 0 ≤ (s₀.addCopies inst b i' k').weight := by
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi']
    have h0 := hS0 s₀ hs₀
    have hpos : (0 : ℤ) ≤ (k' : ℤ) * (inst.weight i' : ℤ) := by positivity
    linarith
  have hcomm : (s₀.shift dp dw).addCopies inst b i' k' =
      (s₀.addCopies inst b i' k').shift dp dw := by
    ext <;> simp [add_right_comm]
  rw [hcomm]
  exact propagate_upper_pruned hprop hdw hlp_shift hel_shift
    (isDominatedOrUpperPruned_of_isEliminated hw0 hel₀)

/-- Lemma 10 (`lm::dominance_left`, propagated to step `j' > j`, `main.tex:411-417`):
if the 1-copy removal of left item `i < b` from `S_j` generates no new state, and `(spec', S')`
is obtained from `(spec, S)` by arbitrary intermediate DP steps `A[j+1, j'-1]`, then at step `j'`
removing `1 ≤ k' ≤ d'` copies of `i'` from `S'` generates no new state (so `j'` can be skipped). -/
theorem lemma_dominance_left_propagated {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : i < b) (hi' : i' < b) (hw_le : inst.weight i' ≤ inst.weight i)
    (hp_ge : inst.profit i ≤ inst.profit i')
    {spec spec' : PruningSpec} {S S' : Set DPState} {e : ℝ} (d' : ℕ)
    (heL : spec.eL = some e) (he_le : e ≤ inst.efficiency i')
    (hSw : ∀ t ∈ S, (inst.weight i : ℤ) ≤ t.weight ∧
      (d' : ℤ) * (inst.weight i' : ℤ) ≤ t.weight ∧ t.weight ≤ (spec.maxWeight : ℤ))
    (hprop : IsPropagatedDP spec spec' S S')
    (hno_i : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ k', 1 ≤ k' → k' ≤ d' → ∀ s' ∈ S', spec'.isEliminated S' (s'.addCopies inst b i' k') := by
  intro k' hk' hk'd s' hs'
  obtain ⟨s₀, hs₀, dp, dw, rfl, hdw, hlp_shift, hel_shift⟩ := hprop.2.2.2.2.2.1 s' hs'
  have hel₀ := lemma_dominance_left inst hi hi' hw_le hp_ge d' heL he_le hSw hno_i k' hk' hk'd
    s₀ hs₀
  have hw0 : 0 ≤ (s₀.addCopies inst b i' k').weight := by
    simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi']
    have hmul : (k' : ℤ) * (inst.weight i' : ℤ) ≤ (d' : ℤ) * (inst.weight i' : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk'd) (Int.natCast_nonneg _)
    linarith [(hSw s₀ hs₀).2.1]
  have hcomm : (s₀.shift dp dw).addCopies inst b i' k' =
      (s₀.addCopies inst b i' k').shift dp dw := by
    ext <;> simp [add_right_comm]
  rw [hcomm]
  exact propagate_upper_pruned hprop hdw hlp_shift hel_shift
    (isDominatedOrUpperPruned_of_isEliminated hw0 hel₀)

/-- Lemma 11 (`lm::dominance_right_2`, propagated to step `j' > j`, `main.tex:419-421`):
even after arbitrary intermediate DP steps `A[j+1, j'-1]` from `(spec, S)` to `(spec', S')` with
dynamic `W_max`, if item `i'` can generate a new state from `S'` at step `j'`, then the
minimum-weight extendable state `s ∈ S` at step `j` must satisfy
`s_w + w_{i'} - (⌊w_{i'}/w_i⌋ - 1) w_i ≤ spec.maxWeight`. -/
theorem lemma_dominance_right_2_propagated {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hi' : b ≤ i') (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {spec spec' : PruningSpec} {S S' : Set DPState}
    (heR_lo : inst.efficiency i' ≤ spec.eR) (heR_hi : spec.eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hprop : IsPropagatedDP spec spec' S S')
    {s : DPState} (hs_min : ∀ t ∈ S, spec.isNewState S (t.addCopies inst b i 1) →
      s.weight ≤ t.weight)
    (hcan : ∃ s' ∈ S', spec'.isNewState S' (s'.addCopies inst b i' 1)) :
    s.weight + (inst.weight i' : ℤ) -
      (((inst.weight i' / inst.weight i) - 1 : ℕ) : ℤ) * (inst.weight i : ℤ) ≤
      (spec.maxWeight : ℤ) := by
  rcases hcan with ⟨s', hs', hnew'⟩
  obtain ⟨s₀, hs₀, dp, dw, rfl, hdw, hlp_shift, hel_shift⟩ := hprop.2.2.2.2.2.1 s' hs'
  have hS0 := hprop.2.2.2.2.2.2.1
  have hcomm : (s₀.shift dp dw).addCopies inst b i' 1 =
      (s₀.addCopies inst b i' 1).shift dp dw := by
    ext <;> simp [add_right_comm]
  have hnew₀ : spec.isNewState S (s₀.addCopies inst b i' 1) := by
    intro hel₀
    apply hnew'
    rw [hcomm]
    have hw0 : 0 ≤ (s₀.addCopies inst b i' 1).weight := by
      simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi', Nat.cast_one, one_mul]
      have hpos : (0 : ℤ) ≤ (inst.weight i' : ℤ) := Int.natCast_nonneg _
      linarith [hS0 s₀ hs₀]
    exact propagate_upper_pruned hprop hdw hlp_shift hel_shift
      (isDominatedOrUpperPruned_of_isEliminated hw0 hel₀)
  exact lemma_dominance_right_2 inst hi hi' hw_ge hp_le heR_lo heR_hi heL_hi hS0 hs_min
    ⟨s₀, hs₀, hnew₀⟩

end Papers.arxiv_2604_05232
