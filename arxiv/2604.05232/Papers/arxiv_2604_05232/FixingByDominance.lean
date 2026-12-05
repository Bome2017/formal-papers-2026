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

public import Papers.arxiv_2604_05232.CoreDPAndBounds

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixing-by-Dominance: Single-Item Iteration Skipping (Lemma 7 and Theorem 8)

Formalizes the LP-bound shift monotonicity properties and single-item iteration-skipping
criteria from Section 4.5 of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.binaryIterStates`: state-set sequence `S_j^0, S_j^1, ..., S_j^t`
  generated across the binary decomposition buckets of item `i` (`main.tex:185-189,397-399`).

## Main results

* `Papers.arxiv_2604_05232.stateLPBoundOpt_addCopies_right_le`,
  `stateLPBoundOpt_addCopies_left_le`, and `stateLPBoundOpt_dom_right_le`: monotonicity of the
  state-based LP bound `B(s)` under right-item additions, left-item removals, and dominance
  shifts.
* `Papers.arxiv_2604_05232.lemma_first_iter`: Lemma 7 (`lm::first_iter`, `main.tex:393-395`).
* `Papers.arxiv_2604_05232.theorem_k_iter`: Theorem 8 (`th::k_iter`, `main.tex:397-399`).
-/

public section

namespace Papers.arxiv_2604_05232

/-! ### Part 1: State-Based LP Bound Shift Monotonicity -/

/-- Adding `m` copies of a right item `i ≥ b` whose efficiency satisfies `e_i ≤ eR` and
`e_i ≤ eL` (whenever `eL = some e`) cannot increase `stateLPBoundOpt`. -/
theorem stateLPBoundOpt_addCopies_right_le {n : ℕ} (inst : BKPInstance n) {b i : Fin n}
    (hi : b ≤ i) {W : ℕ} {eL : Option ℝ} {eR : ℝ}
    (heR_ge : inst.efficiency i ≤ eR)
    (heL_ge : ∀ e, eL = some e → inst.efficiency i ≤ e)
    (heLR : ∀ e, eL = some e → eR ≤ e)
    (s : DPState) (m : ℕ) :
    stateLPBoundOpt W eL eR (s.addCopies inst b i m) ≤ stateLPBoundOpt W eL eR s := by
  have hpi : (inst.profit i : ℝ) = (inst.weight i : ℝ) * inst.efficiency i :=
    (inst.weight_mul_efficiency i).symm
  have hwi_pos : (0 : ℝ) ≤ (inst.weight i : ℝ) := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hpeR : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * eR := by nlinarith
  have hmpeR : (m : ℝ) * (inst.profit i : ℝ) ≤ (m : ℝ) * ((inst.weight i : ℝ) * eR) :=
    mul_le_mul_of_nonneg_left hpeR hm_nonneg
  have hw_inc : s.weight ≤ (s.addCopies inst b i m).weight := by
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi]
    have h0 : (0 : ℤ) ≤ (m : ℤ) * (inst.weight i : ℤ) := by positivity
    linarith
  cases eL with
  | none =>
    by_cases h1 : (s.addCopies inst b i m).weight ≤ (W : ℤ)
    · have h0 : s.weight ≤ (W : ℤ) := le_trans hw_inc h1
      rw [stateLPBoundOpt_of_le _ _ h1, stateLPBoundOpt_of_le _ _ h0, WithBot.coe_le_coe]
      simp only [DPState.addCopies_profit, DPState.addCopies_weight,
        inst.modProfit_of_ge hi, inst.modWeight_of_ge hi]
      push_cast
      linarith
    · rw [stateLPBoundOpt_none_of_gt _ (not_le.mp h1)]
      exact bot_le
  | some e =>
    have hle : eR ≤ e := heLR e rfl
    have he_i : inst.efficiency i ≤ e := heL_ge e rfl
    have hpe : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * e := by nlinarith
    have hmpe : (m : ℝ) * (inst.profit i : ℝ) ≤ (m : ℝ) * ((inst.weight i : ℝ) * e) :=
      mul_le_mul_of_nonneg_left hpe hm_nonneg
    rw [stateLPBoundOpt_some, stateLPBoundOpt_some, WithBot.coe_le_coe,
      stateLPBound_eq_min hle, stateLPBound_eq_min hle]
    simp only [DPState.addCopies_profit, DPState.addCopies_weight,
      inst.modProfit_of_ge hi, inst.modWeight_of_ge hi]
    push_cast
    exact min_le_min (by linarith) (by linarith)

/-- Removing `m` copies of a left item `i < b` whose efficiency satisfies `eR ≤ e ≤ e_i`
(with `eL = some e`) cannot increase `stateLPBoundOpt`. -/
theorem stateLPBoundOpt_addCopies_left_le {n : ℕ} (inst : BKPInstance n) {b i : Fin n}
    (hi : i < b) {W : ℕ} {e eR : ℝ}
    (heLR : eR ≤ e) (he_le : e ≤ inst.efficiency i)
    (s : DPState) (m : ℕ) :
    stateLPBoundOpt W (some e) eR (s.addCopies inst b i m) ≤
      stateLPBoundOpt W (some e) eR s := by
  have hpi : (inst.profit i : ℝ) = (inst.weight i : ℝ) * inst.efficiency i :=
    (inst.weight_mul_efficiency i).symm
  have hwi_pos : (0 : ℝ) ≤ (inst.weight i : ℝ) := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hpeR : (inst.weight i : ℝ) * eR ≤ (inst.profit i : ℝ) := by nlinarith
  have hmpeR : (m : ℝ) * ((inst.weight i : ℝ) * eR) ≤ (m : ℝ) * (inst.profit i : ℝ) :=
    mul_le_mul_of_nonneg_left hpeR hm_nonneg
  have hpe : (inst.weight i : ℝ) * e ≤ (inst.profit i : ℝ) := by nlinarith
  have hmpe : (m : ℝ) * ((inst.weight i : ℝ) * e) ≤ (m : ℝ) * (inst.profit i : ℝ) :=
    mul_le_mul_of_nonneg_left hpe hm_nonneg
  rw [stateLPBoundOpt_some, stateLPBoundOpt_some, WithBot.coe_le_coe,
    stateLPBound_eq_min heLR, stateLPBound_eq_min heLR]
  simp only [DPState.addCopies_profit, DPState.addCopies_weight,
    inst.modProfit_of_lt hi, inst.modWeight_of_lt hi]
  push_cast
  exact min_le_min (by linarith) (by linarith)

/-- Key dominance-right LP bound comparison: for right items `i, i' ≥ b` with
`h = ⌊w_{i'} / w_i⌋ ≥ 1`, `p_{i'} ≤ h * p_i`, and `e_{i'} ≤ eR ≤ e_i ≤ eL`, any partial
residual shift `(k' p_{i'} - r p_i, k' w_{i'} - r w_i)` with `r < k' * h` has
`stateLPBoundOpt` at most that of the single-copy extension `s + (p_i, w_i)`. -/
theorem stateLPBoundOpt_dom_right_le {n : ℕ} (inst : BKPInstance n) {b i i' : Fin n}
    (hi : b ≤ i) (hw_ge : inst.weight i ≤ inst.weight i')
    (hp_le : inst.profit i' ≤ inst.profit i * (inst.weight i' / inst.weight i))
    {W : ℕ} {eL : Option ℝ} {eR : ℝ}
    (heR_lo : inst.efficiency i' ≤ eR) (heR_hi : eR ≤ inst.efficiency i)
    (heL_hi : ∀ e, eL = some e → inst.efficiency i ≤ e)
    (s : DPState) {k' r : ℕ} (hr : r < k' * (inst.weight i' / inst.weight i)) :
    stateLPBoundOpt W eL eR
        (s.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (r : ℤ) * (inst.profit i : ℤ))
          ((k' : ℤ) * (inst.weight i' : ℤ) - (r : ℤ) * (inst.weight i : ℤ))) ≤
      stateLPBoundOpt W eL eR (s.addCopies inst b i 1) := by
  set h := inst.weight i' / inst.weight i
  have hh_pos : 1 ≤ h := (Nat.le_div_iff_mul_le (inst.weight_pos i)).mpr (by simpa using hw_ge)
  have hhw : h * inst.weight i ≤ inst.weight i' := by
    rw [mul_comm]; exact Nat.mul_div_le (inst.weight i') (inst.weight i)
  have hpi : (inst.profit i : ℝ) = (inst.weight i : ℝ) * inst.efficiency i :=
    (inst.weight_mul_efficiency i).symm
  have hpi' : (inst.profit i' : ℝ) = (inst.weight i' : ℝ) * inst.efficiency i' :=
    (inst.weight_mul_efficiency i').symm
  have hwi_nonneg : (0 : ℝ) ≤ (inst.weight i : ℝ) := Nat.cast_nonneg _
  have hwi'_nonneg : (0 : ℝ) ≤ (inst.weight i' : ℝ) := Nat.cast_nonneg _
  have hr1_le : r + 1 ≤ k' * h := hr
  have hw_cmp : (inst.weight i : ℤ) ≤
      (k' : ℤ) * (inst.weight i' : ℤ) - (r : ℤ) * (inst.weight i : ℤ) := by
    have h1 : ((r + 1 : ℕ) : ℤ) * (inst.weight i : ℤ) ≤
        (k' : ℤ) * ((h : ℤ) * (inst.weight i : ℤ)) := by
      have : (r + 1) * inst.weight i ≤ k' * (h * inst.weight i) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hr1_le
      exact_mod_cast this
    have h2 : (k' : ℤ) * ((h : ℤ) * (inst.weight i : ℤ)) ≤ (k' : ℤ) * (inst.weight i' : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left k' hhw
    push_cast at h1
    linarith
  have hr1_real : ((r : ℝ) + 1) ≤ (k' : ℝ) * (h : ℝ) := by exact_mod_cast hr1_le
  have hhw_real : (h : ℝ) * (inst.weight i : ℝ) ≤ (inst.weight i' : ℝ) := by exact_mod_cast hhw
  have hp_real : (inst.profit i' : ℝ) ≤ (inst.profit i : ℝ) * (h : ℝ) := by exact_mod_cast hp_le
  have hk'_nonneg : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hbranch1 :
      ((s.profit : ℝ) + ((k' : ℝ) * (inst.profit i' : ℝ) - (r : ℝ) * (inst.profit i : ℝ))) +
        ((W : ℝ) - ((s.weight : ℝ) +
          ((k' : ℝ) * (inst.weight i' : ℝ) - (r : ℝ) * (inst.weight i : ℝ)))) * eR ≤
      ((s.profit : ℝ) + (inst.profit i : ℝ)) +
        ((W : ℝ) - ((s.weight : ℝ) + (inst.weight i : ℝ))) * eR := by
    have h1 : (inst.profit i' : ℝ) - (inst.weight i' : ℝ) * eR ≤ 0 := by nlinarith
    have h2 : 0 ≤ (inst.profit i : ℝ) - (inst.weight i : ℝ) * eR := by nlinarith
    nlinarith
  cases eL with
  | none =>
    by_cases h1 : (s.shift ((k' : ℤ) * (inst.profit i' : ℤ) - (r : ℤ) * (inst.profit i : ℤ))
        ((k' : ℤ) * (inst.weight i' : ℤ) - (r : ℤ) * (inst.weight i : ℤ))).weight ≤ (W : ℤ)
    · have h2 : (s.addCopies inst b i 1).weight ≤ (W : ℤ) := by
        simp only [DPState.shift_weight] at h1
        simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi, Nat.cast_one, one_mul]
        linarith
      rw [stateLPBoundOpt_of_le _ _ h1, stateLPBoundOpt_of_le _ _ h2, WithBot.coe_le_coe]
      simp only [DPState.shift_profit, DPState.shift_weight, DPState.addCopies_profit,
        DPState.addCopies_weight, inst.modProfit_of_ge hi, inst.modWeight_of_ge hi,
        Nat.cast_one, one_mul]
      push_cast
      exact hbranch1
    · rw [stateLPBoundOpt_none_of_gt _ (not_le.mp h1)]
      exact bot_le
  | some e =>
    have he_i : inst.efficiency i ≤ e := heL_hi e rfl
    have heLR : eR ≤ e := le_trans heR_hi he_i
    have he_nonneg : 0 ≤ e := le_trans (inst.efficiency_nonneg i) he_i
    have hbranch2 :
        ((s.profit : ℝ) + ((k' : ℝ) * (inst.profit i' : ℝ) - (r : ℝ) * (inst.profit i : ℝ))) +
          ((W : ℝ) - ((s.weight : ℝ) +
            ((k' : ℝ) * (inst.weight i' : ℝ) - (r : ℝ) * (inst.weight i : ℝ)))) * e ≤
        ((s.profit : ℝ) + (inst.profit i : ℝ)) +
          ((W : ℝ) - ((s.weight : ℝ) + (inst.weight i : ℝ))) * e := by
      have hp_bound : (k' : ℝ) * (inst.profit i' : ℝ) ≤
          (k' : ℝ) * (h : ℝ) * (inst.profit i : ℝ) := by nlinarith
      have hw_bound : (k' : ℝ) * (h : ℝ) * (inst.weight i : ℝ) ≤
          (k' : ℝ) * (inst.weight i' : ℝ) := by nlinarith
      have he_diff : ((k' : ℝ) * (h : ℝ) - ((r : ℝ) + 1)) * (inst.profit i : ℝ) ≤
          ((k' : ℝ) * (h : ℝ) - ((r : ℝ) + 1)) * ((inst.weight i : ℝ) * e) := by
        have hrem_nonneg : 0 ≤ (k' : ℝ) * (h : ℝ) - ((r : ℝ) + 1) := by linarith
        have hpe : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * e := by nlinarith
        exact mul_le_mul_of_nonneg_left hpe hrem_nonneg
      nlinarith
    rw [stateLPBoundOpt_some, stateLPBoundOpt_some, WithBot.coe_le_coe,
      stateLPBound_eq_min heLR, stateLPBound_eq_min heLR]
    simp only [DPState.shift_profit, DPState.shift_weight, DPState.addCopies_profit,
      DPState.addCopies_weight, inst.modProfit_of_ge hi, inst.modWeight_of_ge hi,
      Nat.cast_one, one_mul]
    push_cast
    exact min_le_min hbranch1 hbranch2

/-! ### Part 2: Pruning Closure Helpers, Lemma 7 (`lm::first_iter`), and Theorem 8 (`th::k_iter`) -/

/-- Pruning is upward-closed along positive right-item shifts when `e_i ≤ eR, eL`. -/
theorem isPruned_addCopies_right_of_pruned {n : ℕ} (inst : BKPInstance n) {b i : Fin n}
    (hi : b ≤ i) {spec : PruningSpec}
    (heR : inst.efficiency i ≤ spec.eR)
    (heL : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    {s : DPState} (hs0 : 0 ≤ s.weight) (hp : spec.isPruned s) (m : ℕ) :
    spec.isPruned (s.addCopies inst b i m) := by
  rw [spec.isPruned_iff] at hp ⊢
  rcases hp with hneg | hgt | hlp
  · exact absurd hneg (not_lt.mpr hs0)
  · refine Or.inr (Or.inl ?_)
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi]
    have h0 : (0 : ℤ) ≤ (m : ℤ) * (inst.weight i : ℤ) := by positivity
    linarith
  · refine Or.inr (Or.inr ?_)
    exact lt_of_le_of_lt
      (stateLPBoundOpt_addCopies_right_le inst hi heR heL spec.eR_le_eL s m) hlp

/-- Pruning is upward-closed along left-item removals when `0 ≤ s.weight ≤ W_max`. -/
theorem isPruned_addCopies_left_of_pruned {n : ℕ} (inst : BKPInstance n) {b i : Fin n}
    (hi : i < b) {spec : PruningSpec} {e : ℝ}
    (heL : spec.eL = some e) (he_le : e ≤ inst.efficiency i)
    {s : DPState} (hs0 : 0 ≤ s.weight) (hsmax : s.weight ≤ (spec.maxWeight : ℤ))
    (hp : spec.isPruned s) (m : ℕ) :
    spec.isPruned (s.addCopies inst b i m) := by
  rw [spec.isPruned_iff] at hp ⊢
  rcases hp with hneg | hgt | hlp
  · exact absurd hneg (not_lt.mpr hs0)
  · exact absurd hgt (not_lt.mpr hsmax)
  · refine Or.inr (Or.inr ?_)
    rw [heL] at hlp ⊢
    exact lt_of_le_of_lt
      (stateLPBoundOpt_addCopies_left_le inst hi (spec.eR_le_eL e heL) he_le s m) hlp

/-- Every state `s₀.addCopies inst b i c` with `0 ≤ c ≤ ui` has nonnegative weight whenever `s₀`
satisfies the initial weight lower bound. -/
theorem weight_nonneg_of_origin {n : ℕ} (inst : BKPInstance n) {b i : Fin n} {ui : ℕ}
    {s₀ : DPState} (hs₀ : (if i < b then (ui : ℤ) * (inst.weight i : ℤ) else 0) ≤ s₀.weight)
    {c : ℕ} (hc : c ≤ ui) : 0 ≤ (s₀.addCopies inst b i c).weight := by
  by_cases hi : i < b
  · simp only [hi, ↓reduceIte] at hs₀
    simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi]
    have hmul : (c : ℤ) * (inst.weight i : ℤ) ≤ (ui : ℤ) * (inst.weight i : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hc) (Int.natCast_nonneg _)
    linarith
  · simp only [hi, ↓reduceIte] at hs₀
    simp only [DPState.addCopies_weight, inst.modWeight_of_ge (not_lt.mp hi)]
    have hpos : (0 : ℤ) ≤ (c : ℤ) * (inst.weight i : ℤ) := by positivity
    linarith

/-- Lemma 7 (`lm::first_iter`, right-item case, `main.tex:393-395`):
for a right item `i ≥ b`, if every single-copy extension of `S` by `i` is eliminated (dominated
by `S` or pruned by `spec`), then every `d`-copy extension (`d ≥ 1`) of `S` by `i` is
eliminated. -/
theorem lemma_first_iter_right {n : ℕ} (inst : BKPInstance n) {b i : Fin n} (hi : b ≤ i)
    {spec : PruningSpec} {S : Set DPState}
    (heR : inst.efficiency i ≤ spec.eR)
    (heL : ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    (hfirst : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ d ≥ 1, ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i d) := by
  intro d hd
  induction d with
  | zero => omega
  | succ m ih =>
    intro s hs
    cases m with
    | zero => exact hfirst s hs
    | succ m' =>
      have h1 : spec.isEliminated S (s.addCopies inst b i 1) := hfirst s hs
      rw [spec.isEliminated_iff] at h1
      have hsplit : s.addCopies inst b i (m' + 1 + 1) =
          (s.addCopies inst b i 1).addCopies inst b i (m' + 1) := by
        rw [DPState.addCopies_add, add_comm]
      rw [hsplit]
      rcases h1 with ⟨t, htS, hdom⟩ | hpr
      · have hdom' : (t.addCopies inst b i (m' + 1)).dominates
            ((s.addCopies inst b i 1).addCopies inst b i (m' + 1)) :=
          DPState.dominates_addCopies inst b i (m' + 1) hdom
        have ht_elim := ih (Nat.succ_pos _) t htS
        rw [spec.isEliminated_iff] at ht_elim ⊢
        rcases ht_elim with ⟨u, huS, hu_dom⟩ | ht_pr
        · exact Or.inl ⟨u, huS, DPState.dominates_trans hu_dom hdom'⟩
        · have ht_w0 : 0 ≤ (t.addCopies inst b i (m' + 1)).weight := by
            simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi]
            have h0 := hS0 t htS
            have hpos : (0 : ℤ) ≤ ((m' + 1 : ℕ) : ℤ) * (inst.weight i : ℤ) := by positivity
            linarith
          exact Or.inr (PruningSpec.isPruned_of_dominates hdom' ht_w0 ht_pr)
      · have hs1_0 : 0 ≤ (s.addCopies inst b i 1).weight := by
          simp only [DPState.addCopies_weight, inst.modWeight_of_ge hi]
          have h0 := hS0 s hs
          have hpos : (0 : ℤ) ≤ ((1 : ℕ) : ℤ) * (inst.weight i : ℤ) := by positivity
          linarith
        exact Or.inr (isPruned_addCopies_right_of_pruned inst hi heR heL hs1_0 hpr (m' + 1))

/-- Lemma 7 (`lm::first_iter`, left-item case, `main.tex:393-395`):
for a left item `i < b`, if every state in `S` has weight in `[d * w_i, W_max]` (as guaranteed
in the core-based DP while `d` copies of `i` remain in every state of `S_{j-1}`) and every
single-copy removal of `i` from `S` is eliminated, then every `c`-copy removal (`1 ≤ c ≤ d`) is
eliminated. -/
theorem lemma_first_iter_left {n : ℕ} (inst : BKPInstance n) {b i : Fin n} (hi : i < b)
    {spec : PruningSpec} {S : Set DPState} {e : ℝ}
    (heL : spec.eL = some e) (he_le : e ≤ inst.efficiency i)
    (d : ℕ) (hSw : ∀ t ∈ S, (d : ℤ) * (inst.weight i : ℤ) ≤ t.weight ∧
      t.weight ≤ (spec.maxWeight : ℤ))
    (hfirst : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ c, 1 ≤ c → c ≤ d → ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i c) := by
  intro c hc1 hcd
  induction c with
  | zero => omega
  | succ m ih =>
    intro s hs
    cases m with
    | zero => exact hfirst s hs
    | succ m' =>
      have h1 : spec.isEliminated S (s.addCopies inst b i 1) := hfirst s hs
      rw [spec.isEliminated_iff] at h1
      have hsplit : s.addCopies inst b i (m' + 1 + 1) =
          (s.addCopies inst b i 1).addCopies inst b i (m' + 1) := by
        rw [DPState.addCopies_add, add_comm]
      rw [hsplit]
      rcases h1 with ⟨t, htS, hdom⟩ | hpr
      · have hdom' : (t.addCopies inst b i (m' + 1)).dominates
            ((s.addCopies inst b i 1).addCopies inst b i (m' + 1)) :=
          DPState.dominates_addCopies inst b i (m' + 1) hdom
        have ht_elim := ih (Nat.succ_pos _) (by omega) t htS
        rw [spec.isEliminated_iff] at ht_elim ⊢
        rcases ht_elim with ⟨u, huS, hu_dom⟩ | ht_pr
        · exact Or.inl ⟨u, huS, DPState.dominates_trans hu_dom hdom'⟩
        · have ht_w0 : 0 ≤ (t.addCopies inst b i (m' + 1)).weight := by
            simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi]
            have htw := (hSw t htS).1
            have hle_m : ((m' + 1 : ℕ) : ℤ) * (inst.weight i : ℤ) ≤
                (d : ℤ) * (inst.weight i : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m' + 1 ≤ d))
                (Int.natCast_nonneg _)
            linarith
          exact Or.inr (PruningSpec.isPruned_of_dominates hdom' ht_w0 ht_pr)
      · have hs1_0 : 0 ≤ (s.addCopies inst b i 1).weight := by
          simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, Nat.cast_one, one_mul]
          have hsw := (hSw s hs).1
          have hle_1 : (1 : ℤ) * (inst.weight i : ℤ) ≤ (d : ℤ) * (inst.weight i : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ d))
              (Int.natCast_nonneg _)
          linarith
        have hs1_max : (s.addCopies inst b i 1).weight ≤ (spec.maxWeight : ℤ) := by
          simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi, Nat.cast_one, one_mul]
          have hsw := (hSw s hs).2
          have hwi : (0 : ℤ) ≤ (inst.weight i : ℤ) := Int.natCast_nonneg _
          linarith
        exact Or.inr
          (isPruned_addCopies_left_of_pruned inst hi heL he_le hs1_0 hs1_max hpr (m' + 1))

/-- Lemma 7 (`lm::first_iter`, unified statement, `main.tex:393-395`):
for any item `i` (left or right), if the first single-copy extension of `S` by `i` generates no
new state, then all multi-copy extensions up to `d` copies generate no new state. -/
theorem lemma_first_iter {n : ℕ} (inst : BKPInstance n) (b i : Fin n)
    {spec : PruningSpec} {S : Set DPState} (d : ℕ)
    (heff : if i < b then ∃ e, spec.eL = some e ∧ e ≤ inst.efficiency i
      else inst.efficiency i ≤ spec.eR ∧ ∀ e, spec.eL = some e → inst.efficiency i ≤ e)
    (hSw : ∀ t ∈ S, (if i < b then (d : ℤ) * (inst.weight i : ℤ) else 0) ≤ t.weight ∧
      t.weight ≤ (spec.maxWeight : ℤ))
    (hfirst : ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i 1)) :
    ∀ c, 1 ≤ c → c ≤ d → ∀ s ∈ S, spec.isEliminated S (s.addCopies inst b i c) := by
  by_cases hi : i < b
  · simp only [hi, ↓reduceIte] at heff hSw
    rcases heff with ⟨e, heL, he_le⟩
    exact lemma_first_iter_left inst hi heL he_le d hSw hfirst
  · simp only [hi, ↓reduceIte] at heff hSw
    intro c hc1 _ s hs
    exact lemma_first_iter_right inst (not_lt.mp hi) heff.1 heff.2 (fun t ht ↦ (hSw t ht).1)
      hfirst c hc1 s hs

/-- State-set sequence `S_j^0, S_j^1, ..., S_j^t` produced by iterating over the buckets of
`binaryDecomposition ui` (`main.tex:185-189,397-399`). -/
noncomputable def binaryIterStates {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (ui : ℕ)
    (specs : ℕ → PruningSpec) (S₀ : Finset DPState) : ℕ → Finset DPState
  | 0 => S₀
  | r + 1 =>
    if hr : r < (binaryDecomposition ui).length then
      let m := (binaryDecomposition ui)[r]'hr
      (specs r).dpExtend ((m : ℤ) * inst.modProfit b i) ((m : ℤ) * inst.modWeight b i)
        (binaryIterStates inst b i ui specs S₀ r)
    else
      binaryIterStates inst b i ui specs S₀ r

/-- Base step of `binaryIterStates`. -/
@[simp]
theorem binaryIterStates_zero {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (ui : ℕ)
    (specs : ℕ → PruningSpec) (S₀ : Finset DPState) :
    binaryIterStates inst b i ui specs S₀ 0 = S₀ := by
  rfl

/-- Active bucket step of `binaryIterStates`. -/
theorem binaryIterStates_succ_of_lt {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (ui : ℕ)
    (specs : ℕ → PruningSpec) (S₀ : Finset DPState) {r : ℕ}
    (hr : r < (binaryDecomposition ui).length) :
    binaryIterStates inst b i ui specs S₀ (r + 1) =
      (specs r).dpExtend ((((binaryDecomposition ui)[r]'hr : ℕ) : ℤ) * inst.modProfit b i)
        ((((binaryDecomposition ui)[r]'hr : ℕ) : ℤ) * inst.modWeight b i)
        (binaryIterStates inst b i ui specs S₀ r) := by
  simp only [binaryIterStates, hr, ↓reduceDIte]

/-- Helper: every state in `binaryIterStates ... r` (for `r ≤ Nat.log 2 (ui + 1)`) is of the form
`s₀.addCopies inst b i c` for some `s₀ ∈ S₀` and `c < 2^r`. -/
private theorem mem_binaryIterStates_exists_origin {n : ℕ} (inst : BKPInstance n) (b i : Fin n)
    (ui : ℕ) (specs : ℕ → PruningSpec) (S₀ : Finset DPState) :
    ∀ r ≤ Nat.log 2 (ui + 1), ∀ s ∈ binaryIterStates inst b i ui specs S₀ r,
      ∃ s₀ ∈ S₀, ∃ c < 2 ^ r, s = s₀.addCopies inst b i c := by
  intro r
  induction r with
  | zero =>
    intro _ s hs
    exact ⟨s, hs, 0, by decide, by simp⟩
  | succ r ih =>
    intro hr s hs
    have hr_lt_log : r < Nat.log 2 (ui + 1) := Nat.lt_of_succ_le hr
    have hr_len : r < (binaryDecomposition ui).length := by
      rw [binaryDecomposition_length]
      have hle : Nat.log 2 (ui + 1) ≤ Nat.clog 2 (ui + 1) := Nat.log_le_clog 2 (ui + 1)
      omega
    have hm_eq : (binaryDecomposition ui)[r]'hr_len = 2 ^ r :=
      binaryDecomposition_getElem_of_lt_log hr_lt_log hr_len
    simp only [binaryIterStates, hr_len, ↓reduceDIte] at hs
    have hmem := (PruningSpec.mem_dpExtend_imp hs).2
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rcases hmem with hprev | ⟨t, ht, rfl⟩
    · obtain ⟨s₀, hs₀, c, hc, rfl⟩ := ih (Nat.le_of_lt hr_lt_log) s hprev
      exact ⟨s₀, hs₀, c, by omega, rfl⟩
    · obtain ⟨s₀, hs₀, c, hc, rfl⟩ := ih (Nat.le_of_lt hr_lt_log) t ht
      refine ⟨s₀, hs₀, c + 2 ^ r, by omega, ?_⟩
      rw [hm_eq]
      exact DPState.addCopies_add inst b i c (2 ^ r) s₀

/-- Helper: prefix coverage of `binaryIterStates` for all `0 ≤ c < 2^r`. -/
private theorem binaryIterStates_coverage {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (ui : ℕ)
    (specs : ℕ → PruningSpec) (S₀ : Finset DPState)
    (htight : ∀ r, r + 1 < (binaryDecomposition ui).length →
      PruningSpec.Tighter (specs (r + 1)) (specs r))
    (hspec_eff : ∀ r < Nat.log 2 (ui + 1),
      if i < b then ∃ e, (specs r).eL = some e ∧ e ≤ inst.efficiency i
      else inst.efficiency i ≤ (specs r).eR ∧ ∀ e, (specs r).eL = some e → inst.efficiency i ≤ e)
    (hS₀w : ∀ s₀ ∈ S₀, (if i < b then (ui : ℤ) * (inst.weight i : ℤ) else 0) ≤ s₀.weight ∧
      ∀ r < (binaryDecomposition ui).length, i < b → s₀.weight ≤ ((specs r).maxWeight : ℤ)) :
    ∀ r ≤ Nat.log 2 (ui + 1), ∀ _hr : r < (binaryDecomposition ui).length,
      ∀ s₀ ∈ S₀, ∀ c < 2 ^ r,
        (specs r).isEliminated (binaryIterStates inst b i ui specs S₀ r : Set DPState)
          (s₀.addCopies inst b i c) := by
  intro r
  induction r with
  | zero =>
    intro _ _ s₀ hs₀ c hc
    have hc0 : c = 0 := by omega
    rw [hc0, DPState.addCopies_zero, PruningSpec.isEliminated_iff]
    exact Or.inl ⟨s₀, hs₀, DPState.dominates_refl s₀⟩
  | succ r ih =>
    intro hr hr_len s₀ hs₀ c hc
    have hr_lt_log : r < Nat.log 2 (ui + 1) := Nat.lt_of_succ_le hr
    have hr_len_prev : r < (binaryDecomposition ui).length := by omega
    have hm_eq : (binaryDecomposition ui)[r]'hr_len_prev = 2 ^ r :=
      binaryDecomposition_getElem_of_lt_log hr_lt_log hr_len_prev
    have ht_step : PruningSpec.Tighter (specs (r + 1)) (specs r) := htight r hr_len
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hpow_le_ui : 2 ^ (r + 1) - 1 ≤ ui := by
      have h1 : 2 ^ (r + 1) ≤ 2 ^ Nat.log 2 (ui + 1) := Nat.pow_le_pow_right (by decide) hr
      have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
      omega
    have hSsucc : binaryIterStates inst b i ui specs S₀ (r + 1) =
        (specs r).dpExtend (((2 ^ r : ℕ) : ℤ) * inst.modProfit b i)
          (((2 ^ r : ℕ) : ℤ) * inst.modWeight b i)
          (binaryIterStates inst b i ui specs S₀ r) := by
      simp only [binaryIterStates, hr_len_prev, ↓reduceDIte, hm_eq]
    have hlift : ∀ x, (specs r).isEliminated
        (binaryIterStates inst b i ui specs S₀ (r + 1) : Set DPState) x →
        (specs (r + 1)).isEliminated
          (binaryIterStates inst b i ui specs S₀ (r + 1) : Set DPState) x := by
      intro x hx
      rw [PruningSpec.isEliminated_iff] at hx ⊢
      rcases hx with hdom | hpr
      · exact Or.inl hdom
      · exact Or.inr (PruningSpec.isPruned_of_tighter ht_step hpr)
    apply hlift
    by_cases hlt : c < 2 ^ r
    · have helim := ih (Nat.le_of_lt hr_lt_log) hr_len_prev s₀ hs₀ c hlt
      rw [PruningSpec.isEliminated_iff] at helim ⊢
      rcases helim with ⟨t, htSr, hdom⟩ | hpr
      · have ht_el := PruningSpec.mem_eliminated_dpExtend
          (spec := specs r) (dp := ((2 ^ r : ℕ) : ℤ) * inst.modProfit b i)
          (dw := ((2 ^ r : ℕ) : ℤ) * inst.modWeight b i) htSr
        rw [← hSsucc, PruningSpec.isEliminated_iff] at ht_el
        rcases ht_el with ⟨u, hu, hu_dom⟩ | ht_pr
        · exact Or.inl ⟨u, hu, DPState.dominates_trans hu_dom hdom⟩
        · obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
            mem_binaryIterStates_exists_origin inst b i ui specs S₀ r
              (Nat.le_of_lt hr_lt_log) t htSr
          have ht0 := weight_nonneg_of_origin inst (hS₀w s₁ hs₁).1 (c := c₁) (by omega)
          exact Or.inr (PruningSpec.isPruned_of_dominates hdom ht0 ht_pr)
      · exact Or.inr hpr
    · have hc_sub : c - 2 ^ r < 2 ^ r := by omega
      have hc_eq : s₀.addCopies inst b i c =
          (s₀.addCopies inst b i (c - 2 ^ r)).addCopies inst b i (2 ^ r) := by
        rw [DPState.addCopies_add, Nat.sub_add_cancel (by omega)]
      have helim := ih (Nat.le_of_lt hr_lt_log) hr_len_prev s₀ hs₀ (c - 2 ^ r) hc_sub
      rw [hc_eq]
      rw [PruningSpec.isEliminated_iff] at helim ⊢
      rcases helim with ⟨t, htSr, hdom⟩ | hpr
      · have hdom' := DPState.dominates_addCopies inst b i (2 ^ r) hdom
        have ht_el := PruningSpec.shift_eliminated_dpExtend
          (spec := specs r) (dp := ((2 ^ r : ℕ) : ℤ) * inst.modProfit b i)
          (dw := ((2 ^ r : ℕ) : ℤ) * inst.modWeight b i) htSr
        rw [← hSsucc, PruningSpec.isEliminated_iff] at ht_el
        rcases ht_el with ⟨u, hu, hu_dom⟩ | ht_pr
        · exact Or.inl ⟨u, hu, DPState.dominates_trans hu_dom hdom'⟩
        · obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
            mem_binaryIterStates_exists_origin inst b i ui specs S₀ r
              (Nat.le_of_lt hr_lt_log) t htSr
          have ht0 : 0 ≤ ((s₁.addCopies inst b i c₁).addCopies inst b i (2 ^ r)).weight := by
            rw [DPState.addCopies_add]
            exact weight_nonneg_of_origin inst (hS₀w s₁ hs₁).1 (c := c₁ + 2 ^ r) (by omega)
          exact Or.inr (PruningSpec.isPruned_of_dominates hdom' ht0 ht_pr)
      · have heff := hspec_eff r hr_lt_log
        have hw0 := weight_nonneg_of_origin inst (hS₀w s₀ hs₀).1 (c := c - 2 ^ r) (by omega)
        by_cases hi : i < b
        · simp only [hi, ↓reduceIte] at heff
          rcases heff with ⟨e, heL, he_le⟩
          have hmax : (s₀.addCopies inst b i (c - 2 ^ r)).weight ≤ ((specs r).maxWeight : ℤ) := by
            simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi]
            have h1 := (hS₀w s₀ hs₀).2 r hr_len_prev hi
            have h0 : (0 : ℤ) ≤ ((c - 2 ^ r : ℕ) : ℤ) * (inst.weight i : ℤ) := by positivity
            linarith
          exact Or.inr (isPruned_addCopies_left_of_pruned inst hi heL he_le hw0 hmax hpr (2 ^ r))
        · simp only [hi, ↓reduceIte] at heff
          exact Or.inr (isPruned_addCopies_right_of_pruned inst (not_lt.mp hi) heff.1 heff.2
            hw0 hpr (2 ^ r))

/-- Helper: for any `k < Nat.log 2 (ui + 1)` and `k ≤ r < (binaryDecomposition ui).length`,
any `c₁ < 2^k` satisfies `c₁ + (binaryDecomposition ui)[r] ≤ ui`. -/
private theorem copy_sum_le_ui {ui k r c₁ : ℕ} (hk_log : k < Nat.log 2 (ui + 1))
    (hkr : k ≤ r) (hr_len : r < (binaryDecomposition ui).length) (hc₁ : c₁ < 2 ^ k) :
    c₁ + (binaryDecomposition ui)[r]'hr_len ≤ ui := by
  have hk_len : k < (binaryDecomposition ui).length := by omega
  have hsum := binaryDecomposition_sum ui
  have hsplit_sum : (binaryDecomposition ui).sum =
      ((binaryDecomposition ui).take k).sum + ((binaryDecomposition ui).drop k).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have htake : ((binaryDecomposition ui).take k).sum = 2 ^ k - 1 := by
    have htake_eq : (binaryDecomposition ui).take k = powTwoBuckets k := by
      refine List.ext_getElem ?_ ?_
      · simp only [List.length_take, powTwoBuckets_length]
        omega
      · intro idx h1 h2
        rw [List.getElem_take]
        have hidx_lt : idx < k := by
          simp only [powTwoBuckets_length] at h2
          exact h2
        have hidx_log : idx < Nat.log 2 (ui + 1) := lt_trans hidx_lt hk_log
        rw [binaryDecomposition_getElem_of_lt_log hidx_log (by omega), powTwoBuckets_getElem]
    rw [htake_eq, powTwoBuckets_sum]
  have hdrop_ge : (binaryDecomposition ui)[r]'hr_len ≤ ((binaryDecomposition ui).drop k).sum := by
    have hidx : r - k < ((binaryDecomposition ui).drop k).length := by
      simp only [List.length_drop]
      omega
    have hget : ((binaryDecomposition ui).drop k)[r - k]'hidx =
        (binaryDecomposition ui)[r]'hr_len := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [← hget]
    exact List.le_sum_of_mem (List.getElem_mem hidx)
  omega

/-- Theorem 8 (`th::k_iter`, `main.tex:397-399`, proof `992-999`):
if the `k`-th iteration of the binary decomposition for item `i = A[j]` generates no new state,
then every subsequent iteration `k' > k` (covering both power-of-2 buckets and any final
remainder bucket `a`) generates no new state, and `S_{k'+1} ⊆ S_k`. -/
theorem theorem_k_iter {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (ui : ℕ)
    (specs : ℕ → PruningSpec) (S₀ : Finset DPState)
    (htight : ∀ r, r + 1 < (binaryDecomposition ui).length →
      PruningSpec.Tighter (specs (r + 1)) (specs r))
    (hspec_eff : ∀ r < Nat.log 2 (ui + 1),
      if i < b then ∃ e, (specs r).eL = some e ∧ e ≤ inst.efficiency i
      else inst.efficiency i ≤ (specs r).eR ∧ ∀ e, (specs r).eL = some e → inst.efficiency i ≤ e)
    (hS₀w : ∀ s₀ ∈ S₀, (if i < b then (ui : ℤ) * (inst.weight i : ℤ) else 0) ≤ s₀.weight ∧
      ∀ r < (binaryDecomposition ui).length, i < b → s₀.weight ≤ ((specs r).maxWeight : ℤ))
    {k : ℕ} (hk_len : k < (binaryDecomposition ui).length)
    (hno_k : ∀ s ∈ binaryIterStates inst b i ui specs S₀ k,
      (specs k).isEliminated (binaryIterStates inst b i ui specs S₀ k : Set DPState)
        (s.addCopies inst b i ((binaryDecomposition ui)[k]'hk_len))) :
    ∀ k', k < k' → ∀ hk'_len : k' < (binaryDecomposition ui).length,
      (∀ s ∈ binaryIterStates inst b i ui specs S₀ k',
        (specs k').isEliminated (binaryIterStates inst b i ui specs S₀ k' : Set DPState)
          (s.addCopies inst b i ((binaryDecomposition ui)[k']'hk'_len))) ∧
      binaryIterStates inst b i ui specs S₀ (k' + 1) ⊆
        binaryIterStates inst b i ui specs S₀ k := by
  have hlen_le : (binaryDecomposition ui).length ≤ Nat.log 2 (ui + 1) + 1 := by
    rw [binaryDecomposition_length]
    have hlt_next : ui + 1 < 2 ^ (Nat.log 2 (ui + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (ui + 1)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hlt_next)
  have htight_le : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < (binaryDecomposition ui).length →
      PruningSpec.Tighter (specs r₂) (specs r₁) := by
    intro r₁ r₂ hle hr₂
    induction r₂ with
    | zero =>
      have h0 : r₁ = 0 := by omega
      rw [h0]
      exact ⟨rfl, le_rfl, le_rfl, le_rfl, fun e' h ↦ ⟨e', h, le_rfl⟩⟩
    | succ r₂ ih =>
      by_cases heq : r₁ = r₂ + 1
      · rw [heq]
        exact ⟨rfl, le_rfl, le_rfl, le_rfl, fun e' h ↦ ⟨e', h, le_rfl⟩⟩
      · have h1 := ih (by omega) (by omega)
        have h2 := htight r₂ hr₂
        refine ⟨h2.1.trans h1.1, le_trans h2.2.1 h1.2.1, le_trans h1.2.2.1 h2.2.2.1,
          le_trans h2.2.2.2.1 h1.2.2.2.1, fun e' he' ↦ ?_⟩
        obtain ⟨e₁, he₁, hle₁⟩ := h2.2.2.2.2 e' he'
        obtain ⟨e₀, he₀, hle₀⟩ := h1.2.2.2.2 e₁ he₁
        exact ⟨e₀, he₀, le_trans hle₀ hle₁⟩
  have hall_elim : k < Nat.log 2 (ui + 1) →
      ∀ c ≤ ui, ∀ s₀ ∈ S₀,
        (specs k).isEliminated (binaryIterStates inst b i ui specs S₀ k : Set DPState)
          (s₀.addCopies inst b i c) := by
    intro hk_log
    have hmk : (binaryDecomposition ui)[k]'hk_len = 2 ^ k :=
      binaryDecomposition_getElem_of_lt_log hk_log hk_len
    have hno_pow : ∀ s ∈ binaryIterStates inst b i ui specs S₀ k,
        (specs k).isEliminated (binaryIterStates inst b i ui specs S₀ k : Set DPState)
          (s.addCopies inst b i (2 ^ k)) := by
      simpa [hmk] using hno_k
    have hpow_le_ui : 2 ^ (k + 1) - 1 ≤ ui := by
      have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 (ui + 1) :=
        Nat.pow_le_pow_right (by decide) hk_log
      have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
      omega
    have h2k_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc_ui s₀ hs₀
      by_cases hlt : c < 2 ^ k
      · exact binaryIterStates_coverage inst b i ui specs S₀ htight hspec_eff hS₀w
          k (le_of_lt hk_log) hk_len s₀ hs₀ c hlt
      · have hc_prev_lt : c - 2 ^ k < c := by omega
        have helim := ih (c - 2 ^ k) hc_prev_lt (by omega) s₀ hs₀
        have hc_eq : s₀.addCopies inst b i c =
            (s₀.addCopies inst b i (c - 2 ^ k)).addCopies inst b i (2 ^ k) := by
          rw [DPState.addCopies_add, Nat.sub_add_cancel (by omega)]
        rw [hc_eq]
        rw [PruningSpec.isEliminated_iff] at helim ⊢
        rcases helim with ⟨t, htSk, hdom⟩ | hpr
        · have hdom' := DPState.dominates_addCopies inst b i (2 ^ k) hdom
          have ht_el := hno_pow t htSk
          rw [PruningSpec.isEliminated_iff] at ht_el
          rcases ht_el with ⟨u, hu, hu_dom⟩ | ht_pr
          · exact Or.inl ⟨u, hu, DPState.dominates_trans hu_dom hdom'⟩
          · obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
              mem_binaryIterStates_exists_origin inst b i ui specs S₀ k
                (le_of_lt hk_log) t htSk
            have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            have ht0 : 0 ≤ ((s₁.addCopies inst b i c₁).addCopies inst b i (2 ^ k)).weight := by
              rw [DPState.addCopies_add]
              exact weight_nonneg_of_origin inst (hS₀w s₁ hs₁).1 (c := c₁ + 2 ^ k) (by omega)
            exact Or.inr (PruningSpec.isPruned_of_dominates hdom' ht0 ht_pr)
        · have heff := hspec_eff k hk_log
          have hw0 := weight_nonneg_of_origin inst (hS₀w s₀ hs₀).1 (c := c - 2 ^ k) (by omega)
          by_cases hi : i < b
          · simp only [hi, ↓reduceIte] at heff
            rcases heff with ⟨e, heL, he_le⟩
            have hmax : (s₀.addCopies inst b i (c - 2 ^ k)).weight ≤
                ((specs k).maxWeight : ℤ) := by
              simp only [DPState.addCopies_weight, inst.modWeight_of_lt hi]
              have h1 := (hS₀w s₀ hs₀).2 k hk_len hi
              have h0 : (0 : ℤ) ≤ ((c - 2 ^ k : ℕ) : ℤ) * (inst.weight i : ℤ) := by positivity
              linarith
            exact Or.inr (isPruned_addCopies_left_of_pruned inst hi heL he_le hw0 hmax hpr (2 ^ k))
          · simp only [hi, ↓reduceIte] at heff
            exact Or.inr (isPruned_addCopies_right_of_pruned inst (not_lt.mp hi) heff.1 heff.2
              hw0 hpr (2 ^ k))
  have hS_sub_and_el : ∀ r, k ≤ r → r < (binaryDecomposition ui).length →
      binaryIterStates inst b i ui specs S₀ r ⊆ binaryIterStates inst b i ui specs S₀ k ∧
      (∀ t ∈ binaryIterStates inst b i ui specs S₀ k,
        (specs r).isEliminated (binaryIterStates inst b i ui specs S₀ r : Set DPState) t) := by
    intro r hkr hr_len
    induction r with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨Finset.Subset.refl _, fun t ht ↦
        (PruningSpec.isEliminated_iff _ _ _).mpr (Or.inl ⟨t, ht, DPState.dominates_refl t⟩)⟩
    | succ r ih =>
      by_cases heq : k = r + 1
      · subst heq
        exact ⟨Finset.Subset.refl _, fun t ht ↦
          (PruningSpec.isEliminated_iff _ _ _).mpr (Or.inl ⟨t, ht, DPState.dominates_refl t⟩)⟩
      · have hkr' : k ≤ r := by omega
        have hr_prev : r < (binaryDecomposition ui).length := by omega
        have hk_log : k < Nat.log 2 (ui + 1) := by omega
        obtain ⟨hsub_r, helim_r⟩ := ih hkr' hr_prev
        have hSr_nonneg : ∀ t ∈ binaryIterStates inst b i ui specs S₀ r, 0 ≤ t.weight := by
          intro t ht
          obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
            mem_binaryIterStates_exists_origin inst b i ui specs S₀ k
              (le_of_lt hk_log) t (hsub_r ht)
          have hpow_le : 2 ^ k ≤ ui + 1 := by
            have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 (ui + 1) :=
              Nat.pow_le_pow_right (by decide) (le_of_lt hk_log)
            have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 :=
              Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
            omega
          exact weight_nonneg_of_origin inst (hS₀w s₁ hs₁).1 (c := c₁) (by omega)
        have hno_r : ∀ s ∈ binaryIterStates inst b i ui specs S₀ r,
            (specs r).isEliminated (binaryIterStates inst b i ui specs S₀ r : Set DPState)
              (s.addCopies inst b i ((binaryDecomposition ui)[r]'hr_prev)) := by
          intro s hs
          obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
            mem_binaryIterStates_exists_origin inst b i ui specs S₀ k
              (le_of_lt hk_log) s (hsub_r hs)
          rw [DPState.addCopies_add]
          have hc_sum_le := copy_sum_le_ui hk_log hkr' hr_prev hc₁
          have hel_k := hall_elim hk_log (c₁ + (binaryDecomposition ui)[r]'hr_prev) hc_sum_le s₁ hs₁
          rw [PruningSpec.isEliminated_iff] at hel_k ⊢
          rcases hel_k with ⟨t, htSk, hdom⟩ | hpr
          · have ht_el := helim_r t htSk
            rw [PruningSpec.isEliminated_iff] at ht_el
            rcases ht_el with ⟨u, huSr, hu_dom⟩ | ht_pr
            · exact Or.inl ⟨u, huSr, DPState.dominates_trans hu_dom hdom⟩
            · obtain ⟨s₂, hs₂, c₂, hc₂, rfl⟩ :=
                mem_binaryIterStates_exists_origin inst b i ui specs S₀ k
                  (le_of_lt hk_log) t htSk
              have hpow_le : 2 ^ k ≤ ui + 1 := by
                have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 (ui + 1) :=
                  Nat.pow_le_pow_right (by decide) (le_of_lt hk_log)
                have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 :=
                  Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
                omega
              have ht0 := weight_nonneg_of_origin inst (hS₀w s₂ hs₂).1 (c := c₂) (by omega)
              exact Or.inr (PruningSpec.isPruned_of_dominates hdom ht0 ht_pr)
          · exact Or.inr (PruningSpec.isPruned_of_tighter (htight_le k r hkr' hr_prev) hpr)
        have hSsucc : binaryIterStates inst b i ui specs S₀ (r + 1) =
            (specs r).dpExtend (((binaryDecomposition ui)[r]'hr_prev : ℤ) * inst.modProfit b i)
              (((binaryDecomposition ui)[r]'hr_prev : ℤ) * inst.modWeight b i)
              (binaryIterStates inst b i ui specs S₀ r) := by
          simp only [binaryIterStates, hr_prev, ↓reduceDIte]
        have hsub_succ : binaryIterStates inst b i ui specs S₀ (r + 1) ⊆
            binaryIterStates inst b i ui specs S₀ r := by
          rw [hSsucc]
          exact PruningSpec.dpExtend_subset_of_no_new_state hSr_nonneg hno_r
        refine ⟨Finset.Subset.trans hsub_succ hsub_r, fun t htSk ↦ ?_⟩
        have ht_el := helim_r t htSk
        rw [PruningSpec.isEliminated_iff] at ht_el ⊢
        rcases ht_el with ⟨u, huSr, hdom⟩ | hpr
        · have hu_el := PruningSpec.mem_eliminated_dpExtend
            (spec := specs r)
            (dp := ((binaryDecomposition ui)[r]'hr_prev : ℤ) * inst.modProfit b i)
            (dw := ((binaryDecomposition ui)[r]'hr_prev : ℤ) * inst.modWeight b i) huSr
          rw [← hSsucc, PruningSpec.isEliminated_iff] at hu_el
          rcases hu_el with ⟨v, hv, hv_dom⟩ | hu_pr
          · exact Or.inl ⟨v, hv, DPState.dominates_trans hv_dom hdom⟩
          · exact Or.inr (PruningSpec.isPruned_of_tighter (htight r hr_len)
              (PruningSpec.isPruned_of_dominates hdom (hSr_nonneg u huSr) hu_pr))
        · exact Or.inr (PruningSpec.isPruned_of_tighter (htight r hr_len) hpr)
  intro k' hk_lt hk'_len
  have hk_log : k < Nat.log 2 (ui + 1) := by omega
  obtain ⟨hsub_k', helim_k'⟩ := hS_sub_and_el k' (le_of_lt hk_lt) hk'_len
  have hSk'_nonneg : ∀ t ∈ binaryIterStates inst b i ui specs S₀ k', 0 ≤ t.weight := by
    intro t ht
    obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
      mem_binaryIterStates_exists_origin inst b i ui specs S₀ k (le_of_lt hk_log) t (hsub_k' ht)
    have hpow_le : 2 ^ k ≤ ui + 1 := by
      have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 (ui + 1) :=
        Nat.pow_le_pow_right (by decide) (le_of_lt hk_log)
      have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
      omega
    exact weight_nonneg_of_origin inst (hS₀w s₁ hs₁).1 (c := c₁) (by omega)
  have hno_k' : ∀ s ∈ binaryIterStates inst b i ui specs S₀ k',
      (specs k').isEliminated (binaryIterStates inst b i ui specs S₀ k' : Set DPState)
        (s.addCopies inst b i ((binaryDecomposition ui)[k']'hk'_len)) := by
    intro s hs
    obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ :=
      mem_binaryIterStates_exists_origin inst b i ui specs S₀ k (le_of_lt hk_log) s (hsub_k' hs)
    rw [DPState.addCopies_add]
    have hc_sum_le := copy_sum_le_ui hk_log (le_of_lt hk_lt) hk'_len hc₁
    have hel_k := hall_elim hk_log (c₁ + (binaryDecomposition ui)[k']'hk'_len) hc_sum_le s₁ hs₁
    rw [PruningSpec.isEliminated_iff] at hel_k ⊢
    rcases hel_k with ⟨t, htSk, hdom⟩ | hpr
    · have ht_el := helim_k' t htSk
      rw [PruningSpec.isEliminated_iff] at ht_el
      rcases ht_el with ⟨u, hu, hu_dom⟩ | ht_pr
      · exact Or.inl ⟨u, hu, DPState.dominates_trans hu_dom hdom⟩
      · obtain ⟨s₂, hs₂, c₂, hc₂, rfl⟩ :=
          mem_binaryIterStates_exists_origin inst b i ui specs S₀ k (le_of_lt hk_log) t htSk
        have hpow_le : 2 ^ k ≤ ui + 1 := by
          have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 (ui + 1) :=
            Nat.pow_le_pow_right (by decide) (le_of_lt hk_log)
          have h2 : 2 ^ Nat.log 2 (ui + 1) ≤ ui + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero ui)
          omega
        have ht0 := weight_nonneg_of_origin inst (hS₀w s₂ hs₂).1 (c := c₂) (by omega)
        exact Or.inr (PruningSpec.isPruned_of_dominates hdom ht0 ht_pr)
    · exact Or.inr (PruningSpec.isPruned_of_tighter (htight_le k k' (le_of_lt hk_lt) hk'_len) hpr)
  refine ⟨hno_k', ?_⟩
  have hSsucc : binaryIterStates inst b i ui specs S₀ (k' + 1) =
      (specs k').dpExtend (((binaryDecomposition ui)[k']'hk'_len : ℤ) * inst.modProfit b i)
        (((binaryDecomposition ui)[k']'hk'_len : ℤ) * inst.modWeight b i)
        (binaryIterStates inst b i ui specs S₀ k') := by
    simp only [binaryIterStates, hk'_len, ↓reduceDIte]
  rw [hSsucc]
  exact Finset.Subset.trans
    (PruningSpec.dpExtend_subset_of_no_new_state hSk'_nonneg hno_k') hsub_k'

end Papers.arxiv_2604_05232
