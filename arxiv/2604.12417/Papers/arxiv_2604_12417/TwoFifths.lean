module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.GreedyApprox
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1: `2/5`-Approximation for Submodular Max-Min Allocation

This module proves Theorem 1.1 (`th:2-5`, `main.tex:175-177` & `main.tex:393-594`) of Kimon Boehmer,
*Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- For every monotone submodular valuation `f` (`f ∅ = 0`) and every threshold `τ > 0` with
  `(5 / 2) * τ ≤ optMin P J f`, every valid execution trace of Algorithm 1 (*Truncated Max-Sum
  Greedy*) achieves `τ ≤ fMin f A` (`greedy_twoFifths_guarantee`).
- Consequently, Algorithm 1 yields a `2/5`-approximation for identical-valuation submodular
  max-min allocation (`theorem_twoFifths_approx`).

The proof uses a direct, self-contained piecewise-linear weight-function argument over the
maximum Phase-2 marginal gain `β` (`β ≤ 1`, `1 < β ≤ 3/2`, and `3/2 < β < 2`), avoiding the
additive-replacement trace-preservation issue in `lem:no-edge` (`main.tex:488-495`); all
structural lemmas of Section 3.1 are also formalized separately in `Reallocation.lean`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Maximum Phase-2 Marginal Gain `β` -/

section BetaAndPlayerMargins

variable {P J : Type*} [Fintype P] [DecidableEq P] [DecidableEq J]
  {f : Finset J → ℝ} {τ : ℝ} {k : ℕ}

/-- Maximum marginal contribution of any Phase-2 step in `T` (or `0` if `T.steps = []`).
Because per-player step margins are antitone (`step_margin_antitone`), this coincides with
`β := max_{p : |A_p| ≥ 2} Δ_f(a_p^2 | {a_p^1})` (`main.tex:403`). -/
noncomputable def maxPhase2Margin (T : GreedyTrace P J f τ k) : ℝ :=
  if h : (Finset.univ : Finset (Fin T.steps.length)).Nonempty then
    Finset.univ.sup' h fun t : Fin T.steps.length ↦
      marginalGain f (bundleAt T.init T.steps t.1 T.steps[t.1].2) T.steps[t.1].1
  else 0

theorem maxPhase2Margin_nonneg (T : GreedyTrace P J f τ k) (hmono : Monotone f) :
    0 ≤ maxPhase2Margin T := by
  unfold maxPhase2Margin
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (marginalGain_nonneg_of_monotone hmono _ _).trans
      (Finset.le_sup' (f := fun s : Fin T.steps.length ↦
        marginalGain f (bundleAt T.init T.steps s.1 T.steps[s.1].2) T.steps[s.1].1) ht)
  · exact le_rfl

theorem step_margin_le_maxPhase2Margin (T : GreedyTrace P J f τ k) (t : Fin T.steps.length) :
    marginalGain f (bundleAt T.init T.steps t.1 T.steps[t.1].2) T.steps[t.1].1 ≤
      maxPhase2Margin T := by
  unfold maxPhase2Margin
  have h : (Finset.univ : Finset (Fin T.steps.length)).Nonempty := ⟨t, Finset.mem_univ t⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Finset.le_sup' (f := fun s : Fin T.steps.length ↦
    marginalGain f (bundleAt T.init T.steps s.1 T.steps[s.1].2) T.steps[s.1].1) (Finset.mem_univ t)

theorem maxPhase2Margin_le_init_val (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (p : P) :
    maxPhase2Margin T ≤ f {T.init p} := by
  unfold maxPhase2Margin
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro t _
    exact T.init_val_ge_step_margin hf hmono h0 p t
  · exact h0 ▸ hmono (Finset.empty_subset _)

theorem beforeBundle_margin_le_maxPhase2Margin (T : GreedyTrace P J f τ k) {p : P} {j : J}
    (hj : j ∈ T.toAllocation.bundle p) (hne : j ≠ T.init p) :
    marginalGain f (T.beforeBundle p j) j ≤ maxPhase2Margin T := by
  rcases T.mem_bundle_iff.mp hj with rfl | ⟨t, ht⟩
  · exact absurd rfl hne
  · have hj_eq : T.steps[t.1].1 = j := congrArg Prod.fst ht
    have hp_eq : T.steps[t.1].2 = p := congrArg Prod.snd ht
    have hbef : T.beforeBundle p j = bundleAt T.init T.steps t.1 p := by
      have h := T.beforeBundle_step t
      rwa [hj_eq, hp_eq] at h
    rw [hbef]
    have hle := step_margin_le_maxPhase2Margin T t
    rwa [hj_eq, hp_eq] at hle

/-- If player `p` has at least `3` items, then the sum of greedy marginal gains of all Phase-2
items of `p` is strictly less than `2 * (τ - f {T.init p})`, and every individual Phase-2 item
of `p` has greedy marginal gain strictly less than `τ - f {T.init p}`. -/
theorem player_card_ge_three_margins (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {p : P}
    (hcard : 3 ≤ (T.toAllocation.bundle p).card) :
    (∀ j ∈ (T.toAllocation.bundle p).erase (T.init p),
      marginalGain f (T.beforeBundle p j) j < τ - f {T.init p}) ∧
    ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
      marginalGain f (T.beforeBundle p j) j < 2 * (τ - f {T.init p}) := by
  obtain ⟨tLast, htLast_p, htLast_max⟩ := T.exists_last_step_of_card_ge_two (p := p) (by omega)
  let jLast := T.steps[tLast.1].1
  have hjLast_mem : jLast ∈ T.toAllocation.bundle p :=
    T.mem_bundle_iff.mpr (Or.inr ⟨tLast, by cases h : T.steps[tLast.1]; simp_all [jLast]⟩)
  have hjLast_ne : jLast ≠ T.init p := T.step_ne_init tLast p
  have hbef_last : bundleAt T.init T.steps tLast.1 p = (T.toAllocation.bundle p).erase jLast :=
    T.bundleAt_last_step_eq_erase htLast_p htLast_max
  have hval_erase : f ((T.toAllocation.bundle p).erase jLast) < τ := by
    rw [← hbef_last]
    exact htLast_p ▸ T.step_elig tLast
  -- Sum of before-margins on `bundle p \ {jLast}` equals `f (bundle p \ {jLast}) < τ`.
  have hsum_erase :
      ∑ j ∈ (T.toAllocation.bundle p).erase jLast, marginalGain f (T.beforeBundle p j) j =
        f ((T.toAllocation.bundle p).erase jLast) := by
    rw [← hbef_last]
    exact T.sum_marginalGain_bundleAt h0 p tLast.1 (Nat.le_of_lt tLast.2)
  have hinit_mem_erase : T.init p ∈ (T.toAllocation.bundle p).erase jLast :=
    Finset.mem_erase.mpr ⟨hjLast_ne.symm, T.init_mem_bundle p⟩
  -- Let `R := (bundle p).erase (T.init p)` and `R' := R.erase jLast`.
  let R := (T.toAllocation.bundle p).erase (T.init p)
  let R' := R.erase jLast
  have hR'_eq : R' = ((T.toAllocation.bundle p).erase jLast).erase (T.init p) := by
    ext x
    simp [R, R', Finset.mem_erase, and_left_comm]
  have hsum_R' : ∑ j ∈ R', marginalGain f (T.beforeBundle p j) j < τ - f {T.init p} := by
    have hsplit : f {T.init p} + ∑ j ∈ R', marginalGain f (T.beforeBundle p j) j =
        f ((T.toAllocation.bundle p).erase jLast) := by
      rw [← hsum_erase, hR'_eq, ← Finset.add_sum_erase _ _ hinit_mem_erase,
        T.beforeBundle_init, marginalGain_empty_of_map_empty h0]
    linarith
  have hR'_nonneg : ∀ j ∈ R', 0 ≤ marginalGain f (T.beforeBundle p j) j := fun j _ ↦
    marginalGain_nonneg_of_monotone hmono _ _
  -- Since `|bundle p| ≥ 3`, `R'` is nonempty!
  have hR'_ne : R'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h1 : R.card = (T.toAllocation.bundle p).card - 1 :=
      Finset.card_erase_of_mem (T.init_mem_bundle p)
    have h2 : R'.card = R.card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjLast_ne, hjLast_mem⟩)
    have h0' : R'.card = 0 := by simp [hempty]
    omega
  obtain ⟨j₀, hj₀⟩ := hR'_ne
  have hj₀_mem : j₀ ∈ T.toAllocation.bundle p :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hj₀).2).2
  have hj₀_ne_init : j₀ ≠ T.init p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₀).2).1
  have hj₀_ne_last : j₀ ≠ jLast := (Finset.mem_erase.mp hj₀).1
  -- `j₀` was allocated at some step `t₀ < tLast`, so `margin(jLast) ≤ margin(j₀)`.
  have hlast_le_j0 :
      marginalGain f (T.beforeBundle p jLast) jLast ≤ marginalGain f (T.beforeBundle p j₀) j₀ := by
    rcases T.mem_bundle_iff.mp hj₀_mem with hinit | ⟨t₀, ht₀⟩
    · exact absurd hinit hj₀_ne_init
    · have ht₀_p : T.steps[t₀.1].2 = p := congrArg Prod.snd ht₀
      have ht₀_j : T.steps[t₀.1].1 = j₀ := congrArg Prod.fst ht₀
      have ht₀_le : t₀ ≤ tLast := htLast_max t₀ ht₀_p
      have ht₀_lt : t₀ < tLast := lt_of_le_of_ne ht₀_le fun heq ↦ by
        subst heq
        exact hj₀_ne_last ht₀_j.symm
      have hanti := T.step_margin_antitone hf hmono ht₀_lt (ht₀_p.trans htLast_p.symm)
      have hb0 : T.beforeBundle p j₀ = bundleAt T.init T.steps t₀.1 p := by
        have h := T.beforeBundle_step t₀
        rwa [ht₀_j, ht₀_p] at h
      have hbl : T.beforeBundle p jLast = bundleAt T.init T.steps tLast.1 p := by
        have h := T.beforeBundle_step tLast
        simpa [htLast_p, jLast] using h
      rw [hb0, hbl]
      simpa [ht₀_j, ht₀_p, htLast_p, jLast] using hanti
  have hj0_le_sum : marginalGain f (T.beforeBundle p j₀) j₀ ≤
      ∑ j ∈ R', marginalGain f (T.beforeBundle p j) j :=
    Finset.single_le_sum hR'_nonneg hj₀
  have hlast_lt : marginalGain f (T.beforeBundle p jLast) jLast < τ - f {T.init p} :=
    lt_of_le_of_lt (hlast_le_j0.trans hj0_le_sum) hsum_R'
  refine ⟨?_, ?_⟩
  · intro j hjR
    by_cases hjl : j = jLast
    · exact hjl ▸ hlast_lt
    · have hjR' : j ∈ R' := Finset.mem_erase.mpr ⟨hjl, hjR⟩
      exact lt_of_le_of_lt (Finset.single_le_sum hR'_nonneg hjR') hsum_R'
  · have hjLast_R : jLast ∈ R := Finset.mem_erase.mpr ⟨hjLast_ne, hjLast_mem⟩
    rw [← Finset.add_sum_erase _ _ hjLast_R]
    change marginalGain f (T.beforeBundle p jLast) jLast +
        ∑ j ∈ R', marginalGain f (T.beforeBundle p j) j < 2 * (τ - f {T.init p})
    linarith

end BetaAndPlayerMargins

/-! ### Piecewise-Linear Weight Functions for Theorem 1.1 -/

section WeightFunctions

/-- Weight function for the high-`β` regime (`3 / 2 ≤ β < 2`): `w(x) = min (1 / 2) (x / 2)`. -/
private noncomputable def weightHigh (x : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (x / 2)

private theorem weightHigh_mono : Monotone weightHigh := fun _ _ hxy ↦
  min_le_min le_rfl (by linarith)

private theorem weightHigh_opt {ι : Type*} (S : Finset ι) {d : ι → ℝ}
    (hd_nonneg : ∀ i ∈ S, 0 ≤ d i) (hd_lt : ∀ i ∈ S, d i < 2)
    (hsum : 3 ≤ ∑ i ∈ S, d i) :
    1 ≤ ∑ i ∈ S, weightHigh (d i) := by
  classical
  let H := S.filter fun i ↦ (1 : ℝ) ≤ d i
  have hnonneg : ∀ i ∈ S, 0 ≤ weightHigh (d i) := fun i hi ↦ by
    unfold weightHigh
    exact le_min (by norm_num) (by linarith [hd_nonneg i hi])
  by_cases hH2 : 2 ≤ H.card
  · have h1 : ∑ i ∈ H, weightHigh (d i) ≤ ∑ i ∈ S, weightHigh (d i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hnonneg i hi
    have h2 : (H.card : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ H, weightHigh (d i) := by
      calc (H.card : ℝ) * (1 / 2 : ℝ) = ∑ _i ∈ H, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ H, weightHigh (d i) := Finset.sum_le_sum fun i hi ↦ by
            have hge : 1 ≤ d i := (Finset.mem_filter.mp hi).2
            unfold weightHigh
            exact le_min le_rfl (by linarith)
    have hH2' : (2 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH2
    linarith
  · by_cases hH1 : H.card = 1
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hH1
      have hi₀_H : i₀ ∈ H := hi₀_eq ▸ Finset.mem_singleton_self i₀
      have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_H).1
      have hi₀_ge : 1 ≤ d i₀ := (Finset.mem_filter.mp hi₀_H).2
      have hi₀_lt : d i₀ < 2 := hd_lt i₀ hi₀_S
      have hw0 : weightHigh (d i₀) = 1 / 2 := min_eq_left (by linarith)
      have hrest_lt : ∀ i ∈ S.erase i₀, d i < 1 := by
        intro i hi
        by_contra hge
        push Not at hge
        have hiH : i ∈ H := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hge⟩
        rw [hi₀_eq, Finset.mem_singleton] at hiH
        exact (Finset.mem_erase.mp hi).1 hiH
      have hrest_sum : 1 < ∑ i ∈ S.erase i₀, d i := by
        have hsplit := Finset.add_sum_erase S d hi₀_S
        linarith
      have hrest_w : ∑ i ∈ S.erase i₀, weightHigh (d i) =
          (∑ i ∈ S.erase i₀, d i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact min_eq_right (by linarith [hrest_lt i hi])
      rw [← Finset.add_sum_erase S (fun i ↦ weightHigh (d i)) hi₀_S, hw0, hrest_w]
      linarith
    · have hH0 : H.card = 0 := by omega
      have hall_lt : ∀ i ∈ S, d i < 1 := by
        intro i hi
        by_contra hge
        push Not at hge
        have hiH : i ∈ H := Finset.mem_filter.mpr ⟨hi, hge⟩
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨i, hiH⟩
        omega
      have hall_w : ∑ i ∈ S, weightHigh (d i) = (∑ i ∈ S, d i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ min_eq_right (by linarith [hall_lt i hi])
      rw [hall_w]
      linarith

/-- Rescaled piecewise-linear weight function `w̃_β(x)` for the middle-`β` regime
(`1 < β ≤ 3 / 2`), normalized so the target threshold per player is `5 - 2 * β`. -/
private noncomputable def weightMid (β x : ℝ) : ℝ :=
  if x ≤ 2 - β then x
  else if x ≤ β then 1
  else if x ≤ 3 / 2 then 1 + 2 * (x - β)
  else 4 - 2 * β

private theorem weightMid_nonneg {β x : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 3 / 2) (hx : 0 ≤ x) :
    0 ≤ weightMid β x := by
  unfold weightMid
  split_ifs <;> linarith

private theorem weightMid_zero {β : ℝ} (hβ2 : β ≤ 3 / 2) : weightMid β 0 = 0 := by
  unfold weightMid
  rw [ite_eq_left (by linarith)]

private theorem weightMid_le_cap {β x : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 3 / 2) :
    weightMid β x ≤ 4 - 2 * β := by
  unfold weightMid
  split_ifs <;> linarith

private theorem weightMid_le_one_of_le_beta {β x : ℝ} (hβ1 : 1 < β) (hx : x ≤ β) :
    weightMid β x ≤ 1 := by
  unfold weightMid
  split_ifs <;> linarith

private theorem weightMid_le_linear_of_ge_beta {β x : ℝ} (hx : β ≤ x) :
    weightMid β x ≤ 1 + 2 * (x - β) := by
  unfold weightMid
  split_ifs <;> linarith

private theorem weightMid_mono {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 3 / 2) :
    Monotone (weightMid β) := by
  intro x y hxy
  unfold weightMid
  split_ifs <;> linarith

private theorem weightMid_opt {ι : Type*} {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 3 / 2)
    (S : Finset ι) {d : ι → ℝ} (hd_nonneg : ∀ i ∈ S, 0 ≤ d i) (hd_lt : ∀ i ∈ S, d i < 2)
    (hsum : 3 ≤ ∑ i ∈ S, d i) :
    5 - 2 * β ≤ ∑ i ∈ S, weightMid β (d i) := by
  classical
  let K := S.filter fun i ↦ 2 - β < d i
  let T := S.filter fun i ↦ (3 / 2 : ℝ) < d i
  have hT_sub_K : T ⊆ K := by
    intro i hi
    have h1 := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h1.1, by linarith⟩
  have hw_nonneg : ∀ i ∈ S, 0 ≤ weightMid β (d i) := fun i hi ↦
    weightMid_nonneg hβ1 hβ2 (hd_nonneg i hi)
  have hw_ge_one : ∀ i ∈ K, 1 ≤ weightMid β (d i) := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    unfold weightMid
    split_ifs <;> linarith
  have hw_eq_cap : ∀ i ∈ T, weightMid β (d i) = 4 - 2 * β := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    unfold weightMid
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  by_cases hT2 : 2 ≤ T.card
  · have h1 : ∑ i ∈ T, weightMid β (d i) ≤ ∑ i ∈ S, weightMid β (d i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hw_nonneg i hi
    have h2 : ∑ i ∈ T, weightMid β (d i) = (T.card : ℝ) * (4 - 2 * β) := by
      calc ∑ i ∈ T, weightMid β (d i) = ∑ _i ∈ T, (4 - 2 * β) :=
            Finset.sum_congr rfl fun i hi ↦ hw_eq_cap i hi
        _ = (T.card : ℝ) * (4 - 2 * β) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hT2' : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT2
    nlinarith
  · by_cases hT1 : T.card = 1
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hT1
      have hi₀_T : i₀ ∈ T := hi₀_eq ▸ Finset.mem_singleton_self i₀
      have hi₀_K : i₀ ∈ K := hT_sub_K hi₀_T
      have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_T).1
      by_cases hK2 : 2 ≤ K.card
      · have hne_other : (K.erase i₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀_K]
          omega
        obtain ⟨i₁, hi₁⟩ := hne_other
        have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
        have hi₁_K : i₁ ∈ K := (Finset.mem_erase.mp hi₁).2
        have hi₁_S : i₁ ∈ S := (Finset.mem_filter.mp hi₁_K).1
        have hpair_sub : ({i₀, i₁} : Finset ι) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi₀_S
          · exact (Finset.mem_singleton.mp hx') ▸ hi₁_S
        have h1 : ∑ i ∈ ({i₀, i₁} : Finset ι), weightMid β (d i) ≤ ∑ i ∈ S, weightMid β (d i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun i hi _ ↦ hw_nonneg i hi
        rw [Finset.sum_pair hi₁_ne.symm, hw_eq_cap i₀ hi₀_T] at h1
        linarith [hw_ge_one i₁ hi₁_K]
      · -- `K = T = {i₀}`: every `i ∈ S.erase i₀` has `d i ≤ 2 - β`, so `w̃(d i) = d i`.
        have hK1 : K.card = 1 := by
          have hle : T.card ≤ K.card := Finset.card_le_card hT_sub_K
          omega
        have hKT : K = {i₀} := by
          have := Finset.eq_of_subset_of_card_le hT_sub_K (by omega)
          rw [← this, hi₀_eq]
        have hrest_eq : ∀ i ∈ S.erase i₀, weightMid β (d i) = d i := by
          intro i hi
          have hle : d i ≤ 2 - β := by
            by_contra hgt
            push Not at hgt
            have hiK : i ∈ K := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hgt⟩
            rw [hKT, Finset.mem_singleton] at hiK
            exact (Finset.mem_erase.mp hi).1 hiK
          unfold weightMid
          rw [ite_eq_left hle]
        have hsum_split : d i₀ + ∑ i ∈ S.erase i₀, d i = ∑ i ∈ S, d i :=
          Finset.add_sum_erase S d hi₀_S
        have hw_split : weightMid β (d i₀) + ∑ i ∈ S.erase i₀, weightMid β (d i) =
            ∑ i ∈ S, weightMid β (d i) :=
          Finset.add_sum_erase S (fun i ↦ weightMid β (d i)) hi₀_S
        have hrest_sum : ∑ i ∈ S.erase i₀, weightMid β (d i) = ∑ i ∈ S.erase i₀, d i :=
          Finset.sum_congr rfl hrest_eq
        rw [hw_eq_cap i₀ hi₀_T, hrest_sum] at hw_split
        linarith [hd_lt i₀ hi₀_S]
    · -- `T = ∅`: every `i ∈ S` satisfies `d i ≤ 3 / 2`.
      have hT0 : T.card = 0 := by omega
      have hall_le : ∀ i ∈ S, d i ≤ 3 / 2 := by
        intro i hi
        by_contra hgt
        push Not at hgt
        have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi, hgt⟩
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hiT⟩
        omega
      by_cases hK3 : 3 ≤ K.card
      · have h1 : ∑ i ∈ K, weightMid β (d i) ≤ ∑ i ∈ S, weightMid β (d i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦
            hw_nonneg i hi
        have h2 : (K.card : ℝ) ≤ ∑ i ∈ K, weightMid β (d i) := by
          calc (K.card : ℝ) = ∑ _i ∈ K, (1 : ℝ) := by simp
            _ ≤ ∑ i ∈ K, weightMid β (d i) := Finset.sum_le_sum fun i hi ↦ hw_ge_one i hi
        have hK3' : (3 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK3
        linarith
      · -- `K.card ≤ 2`: deficit `d i - w̃(d i) ≤ β - 1` on `K` and `0` outside `K`.
        have hdef_K : ∀ i ∈ K, d i - weightMid β (d i) ≤ β - 1 := by
          intro i hi
          have h1 := Finset.mem_filter.mp hi
          have hle := hall_le i h1.1
          unfold weightMid
          split_ifs <;> linarith
        have hdef_out : ∀ i ∈ S \ K, d i - weightMid β (d i) = 0 := by
          intro i hi
          have h1 := Finset.mem_sdiff.mp hi
          have hle : d i ≤ 2 - β := by
            by_contra hgt
            push Not at hgt
            exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hgt⟩)
          unfold weightMid
          rw [ite_eq_left hle, sub_self]
        have hdef_sum : ∑ i ∈ S, (d i - weightMid β (d i)) ≤ 2 * (β - 1) := by
          rw [← Finset.sum_sdiff (Finset.filter_subset (fun i ↦ 2 - β < d i) S)]
          have hzero : ∑ i ∈ S \ K, (d i - weightMid β (d i)) = 0 :=
            Finset.sum_eq_zero hdef_out
          rw [hzero, zero_add]
          have hK2' : (K.card : ℝ) ≤ 2 := by exact_mod_cast (show K.card ≤ 2 by omega)
          calc ∑ i ∈ K, (d i - weightMid β (d i))
              ≤ ∑ _i ∈ K, (β - 1) := Finset.sum_le_sum hdef_K
            _ = (K.card : ℝ) * (β - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (β - 1) := by nlinarith
        rw [Finset.sum_sub_distrib] at hdef_sum
        linarith

end WeightFunctions

/-! ### Theorem 1.1 (`th:2-5`): `2/5`-Approximation Guarantee -/

section TwoFifthsMain

/-- Core small-item `2/5` theorem (normalized to `τ = 2`, `V* = 5`):
if every item satisfies `f {j} < 2` and some allocation `A*` has `5 ≤ A*.fMin f`, then every
valid unconstrained greedy trace `T` with threshold `2` satisfies `2 ≤ T.toAllocation.fMin f`. -/
theorem greedy_twoFifths_small_scaled {P J : Type*} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (hsmall : ∀ j : J, f {j} < 2)
    {Astar : PartialAllocation P J} (hopt : 5 ≤ Astar.fMin f)
    (T : GreedyTrace P J f 2 (Fintype.card J)) :
    2 ≤ T.toAllocation.fMin f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq_eq⟩ := T.toAllocation.exists_min_player f
  have hq : f (T.toAllocation.bundle q) < 2 := hq_eq ▸ hlt
  have hcomp : T.toAllocation.IsComplete := T.isComplete_of_lt hq
  let d : J → ℝ := fun j ↦ marginalGain f (T.toAllocation.bundle q) j
  have hd_nonneg : ∀ j : J, 0 ≤ d j := fun j ↦ marginalGain_nonneg_of_monotone hmono _ j
  have hd_lt : ∀ j : J, d j < 2 := fun j ↦ by
    have h1 : d j ≤ f {j} := by
      calc d j ≤ marginalGain f ∅ j :=
            hf.marginalGain_le_of_monotone hmono j (Finset.empty_subset _)
        _ = f {j} := marginalGain_empty_of_map_empty h0 j
    linarith [hsmall j]
  have hd_q : ∀ j ∈ T.toAllocation.bundle q, d j = 0 := fun j hj ↦ marginalGain_of_mem hj
  have hd_le_bef : ∀ (p : P) (j : J), j ∈ T.toAllocation.bundle p →
      d j ≤ marginalGain f (T.beforeBundle p j) j := fun p j hj ↦
    T.marginalGain_le_beforeBundle hf hmono hq hj
  have hopt_sum : ∀ p : P, 3 ≤ ∑ j ∈ Astar.bundle p, d j := fun p ↦ by
    have h1 : 5 ≤ f (Astar.bundle p) := hopt.trans (Astar.fMin_le f p)
    have h2 := val_sub_le_sum_marginalGain hf hmono (Astar.bundle p) (T.toAllocation.bundle q)
    linarith
  have halloc_univ : T.toAllocation.allocated = Finset.univ :=
    PartialAllocation.isComplete_iff_allocated_eq_univ.mp hcomp
  let β := maxPhase2Margin T
  have hβ_nonneg : 0 ≤ β := maxPhase2Margin_nonneg T hmono
  have hβ_le_init : ∀ p : P, β ≤ f {T.init p} := maxPhase2Margin_le_init_val T hf hmono h0
  -- Case split on `β ≤ 1`, `3 / 2 ≤ β`, and `1 < β < 3 / 2`.
  by_cases hβ1 : β ≤ 1
  · -- Case 1: `β ≤ 1`, so every player has `f (A_p) < 3`, contradicting `∑_{p ≠ q} f(A_p) ≥ 3 m`.
    have hAp_lt : ∀ p : P, f (T.toAllocation.bundle p) < 3 := by
      intro p
      by_cases hc2 : 2 ≤ (T.toAllocation.bundle p).card
      · obtain ⟨tLast, htLast_p, htLast_max⟩ := T.exists_last_step_of_card_ge_two hc2
        have hbef := T.bundleAt_last_step_eq_erase htLast_p htLast_max
        have helig : f (bundleAt T.init T.steps tLast.1 p) < 2 := htLast_p ▸ T.step_elig tLast
        have hmarg : marginalGain f (bundleAt T.init T.steps tLast.1 p) T.steps[tLast.1].1 ≤ β := by
          have h := step_margin_le_maxPhase2Margin T tLast
          rwa [htLast_p] at h
        have hmem_last : T.steps[tLast.1].1 ∈ T.toAllocation.bundle p :=
          T.mem_bundle_iff.mpr (Or.inr ⟨tLast, by cases h : T.steps[tLast.1]; simp_all⟩)
        have hEq : f (T.toAllocation.bundle p) =
            f (bundleAt T.init T.steps tLast.1 p) +
              marginalGain f (bundleAt T.init T.steps tLast.1 p) T.steps[tLast.1].1 := by
          rw [hbef, marginalGain, Finset.insert_erase hmem_last]
          ring
        linarith
      · have hsub : T.toAllocation.bundle p ⊆ {T.init p} := by
          intro j hj
          have hcard1 : (T.toAllocation.bundle p).card = 1 := by
            have hge1 : 1 ≤ (T.toAllocation.bundle p).card :=
              Finset.one_le_card.mpr ⟨T.init p, T.init_mem_bundle p⟩
            omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          have hxi : T.init p = x := Finset.mem_singleton.mp (hx ▸ T.init_mem_bundle p)
          have hxj : j = x := Finset.mem_singleton.mp (hx ▸ hj)
          exact Finset.mem_singleton.mpr (hxj.trans hxi.symm)
        have h1 : f (T.toAllocation.bundle p) ≤ f {T.init p} := hmono hsub
        linarith [hsmall (T.init p)]
    have hsum_opt : (Fintype.card P : ℝ) * 3 ≤ ∑ j ∈ Astar.allocated, d j := by
      rw [Astar.sum_allocated]
      calc (Fintype.card P : ℝ) * 3 = ∑ _p : P, (3 : ℝ) := by simp
        _ ≤ ∑ p : P, ∑ j ∈ Astar.bundle p, d j := Finset.sum_le_sum fun p _ ↦ hopt_sum p
    have hsum_greedy := T.lem_help_max_sum_greedy hf hmono h0 hq Astar
    have hsum_erase : ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p) ≤
        ((Fintype.card P - 1 : ℕ) : ℝ) * 3 := by
      calc ∑ p ∈ Finset.univ.erase q, f (T.toAllocation.bundle p)
          ≤ ∑ _p ∈ Finset.univ.erase q, (3 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ (hAp_lt p).le
        _ = ((Finset.univ.erase q).card : ℝ) * 3 := by simp
        _ = ((Fintype.card P - 1 : ℕ) : ℝ) * 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
    have hm1 : 1 ≤ Fintype.card P := Fintype.card_pos
    have hcast : ((Fintype.card P - 1 : ℕ) : ℝ) = (Fintype.card P : ℝ) - 1 := by
      simpa using Nat.cast_sub hm1
    rw [hcast] at hsum_erase
    linarith
  · push Not at hβ1
    by_cases hβ32 : (3 / 2 : ℝ) ≤ β
    · -- Case 2: `3 / 2 ≤ β < 2`, using `weightHigh`.
      have hopt_w : (Fintype.card P : ℝ) ≤ ∑ j : J, weightHigh (d j) := by
        have h1 : (Fintype.card P : ℝ) ≤ ∑ j ∈ Astar.allocated, weightHigh (d j) := by
          rw [Astar.sum_allocated]
          calc (Fintype.card P : ℝ) = ∑ _p : P, (1 : ℝ) := by simp
            _ ≤ ∑ p : P, ∑ j ∈ Astar.bundle p, weightHigh (d j) :=
                Finset.sum_le_sum fun p _ ↦
                  weightHigh_opt (Astar.bundle p) (fun j _ ↦ hd_nonneg j) (fun j _ ↦ hd_lt j)
                    (hopt_sum p)
        refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ ?_)
        unfold weightHigh
        exact le_min (by norm_num) (by linarith [hd_nonneg j])
      have hgreedy_q : ∑ j ∈ T.toAllocation.bundle q, weightHigh (d j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hd_q j hj]
          unfold weightHigh
          norm_num
      have hgreedy_p : ∀ p : P, ∑ j ∈ T.toAllocation.bundle p, weightHigh (d j) ≤ 1 := by
        intro p
        have hstep1 : ∑ j ∈ T.toAllocation.bundle p, weightHigh (d j) ≤
            ∑ j ∈ T.toAllocation.bundle p, weightHigh (marginalGain f (T.beforeBundle p j) j) :=
          Finset.sum_le_sum fun j hj ↦ weightHigh_mono (hd_le_bef p j hj)
        refine hstep1.trans ?_
        by_cases hc3 : 3 ≤ (T.toAllocation.bundle p).card
        · have h3 := (player_card_ge_three_margins T hf hmono h0 hc3).2
          have hinit_ge : (3 / 2 : ℝ) ≤ f {T.init p} := hβ32.trans (hβ_le_init p)
          rw [← Finset.add_sum_erase _ _ (T.init_mem_bundle p)]
          have hw_init : weightHigh (marginalGain f (T.beforeBundle p (T.init p)) (T.init p)) ≤
              1 / 2 := min_le_left _ _
          have hw_rest :
              ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                weightHigh (marginalGain f (T.beforeBundle p j) j) ≤
              (∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                marginalGain f (T.beforeBundle p j) j) / 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_le_sum fun j _ ↦ min_le_right _ _
          linarith
        · have hc2 : (T.toAllocation.bundle p).card ≤ 2 := by omega
          have hc2' : ((T.toAllocation.bundle p).card : ℝ) ≤ 2 := by exact_mod_cast hc2
          calc ∑ j ∈ T.toAllocation.bundle p, weightHigh (marginalGain f (T.beforeBundle p j) j)
              ≤ ∑ _j ∈ T.toAllocation.bundle p, (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
            _ = ((T.toAllocation.bundle p).card : ℝ) * (1 / 2 : ℝ) := by simp
            _ ≤ 1 := by linarith
      have hsum_all : ∑ j : J, weightHigh (d j) ≤ (Fintype.card P : ℝ) - 1 := by
        rw [← halloc_univ, T.toAllocation.sum_allocated,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q), hgreedy_q, zero_add]
        have hm1 : 1 ≤ Fintype.card P := Fintype.card_pos
        calc ∑ p ∈ Finset.univ.erase q, ∑ j ∈ T.toAllocation.bundle p, weightHigh (d j)
            ≤ ∑ _p ∈ Finset.univ.erase q, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hgreedy_p p
          _ = ((Finset.univ.erase q).card : ℝ) := by simp
          _ = ((Fintype.card P - 1 : ℕ) : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
          _ = (Fintype.card P : ℝ) - 1 := by simpa using Nat.cast_sub hm1
      linarith
    · -- Case 3: `1 < β < 3 / 2`, using `weightMid β` (threshold `5 - 2 * β` per player).
      push Not at hβ32
      have hβ2 : β ≤ 3 / 2 := hβ32.le
      have hopt_w : (Fintype.card P : ℝ) * (5 - 2 * β) ≤ ∑ j : J, weightMid β (d j) := by
        have h1 : (Fintype.card P : ℝ) * (5 - 2 * β) ≤
            ∑ j ∈ Astar.allocated, weightMid β (d j) := by
          rw [Astar.sum_allocated]
          calc (Fintype.card P : ℝ) * (5 - 2 * β) = ∑ _p : P, (5 - 2 * β) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ∑ p : P, ∑ j ∈ Astar.bundle p, weightMid β (d j) :=
                Finset.sum_le_sum fun p _ ↦
                  weightMid_opt hβ1 hβ2 (Astar.bundle p) (fun j _ ↦ hd_nonneg j)
                    (fun j _ ↦ hd_lt j) (hopt_sum p)
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          weightMid_nonneg hβ1 hβ2 (hd_nonneg j))
      have hgreedy_q : ∑ j ∈ T.toAllocation.bundle q, weightMid β (d j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hd_q j hj, weightMid_zero hβ2]
      have hgreedy_p : ∀ p : P, ∑ j ∈ T.toAllocation.bundle p, weightMid β (d j) ≤ 5 - 2 * β := by
        intro p
        have hstep1 : ∑ j ∈ T.toAllocation.bundle p, weightMid β (d j) ≤
            ∑ j ∈ T.toAllocation.bundle p, weightMid β (marginalGain f (T.beforeBundle p j) j) :=
          Finset.sum_le_sum fun j hj ↦ weightMid_mono hβ1 hβ2 (hd_le_bef p j hj)
        refine hstep1.trans ?_
        rw [← Finset.add_sum_erase _ _ (T.init_mem_bundle p), T.beforeBundle_init,
          marginalGain_empty_of_map_empty h0]
        by_cases hc3 : 3 ≤ (T.toAllocation.bundle p).card
        · obtain ⟨h_each, h_sum⟩ := player_card_ge_three_margins T hf hmono h0 hc3
          have hinit_ge : β ≤ f {T.init p} := hβ_le_init p
          have hw_init : weightMid β (f {T.init p}) ≤ 1 + 2 * (f {T.init p} - β) :=
            weightMid_le_linear_of_ge_beta hinit_ge
          have hw_rest :
              ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                weightMid β (marginalGain f (T.beforeBundle p j) j) =
              ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                marginalGain f (T.beforeBundle p j) j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hlt_j : marginalGain f (T.beforeBundle p j) j ≤ 2 - β := by
              linarith [h_each j hj]
            unfold weightMid
            exact ite_eq_left hlt_j
          rw [hw_rest]
          linarith
        · have hw_init : weightMid β (f {T.init p}) ≤ 4 - 2 * β := weightMid_le_cap hβ1 hβ2
          have herase_card : ((T.toAllocation.bundle p).erase (T.init p)).card ≤ 1 := by
            rw [Finset.card_erase_of_mem (T.init_mem_bundle p)]
            omega
          have hw_rest :
              ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                weightMid β (marginalGain f (T.beforeBundle p j) j) ≤ 1 := by
            have hle1 : ((T.toAllocation.bundle p).erase (T.init p)).card ≤ 1 := herase_card
            have hle1' : (((T.toAllocation.bundle p).erase (T.init p)).card : ℝ) ≤ 1 := by
              exact_mod_cast hle1
            calc ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
                    weightMid β (marginalGain f (T.beforeBundle p j) j)
                ≤ ∑ _j ∈ (T.toAllocation.bundle p).erase (T.init p), (1 : ℝ) :=
                  Finset.sum_le_sum fun j hj ↦
                    weightMid_le_one_of_le_beta hβ1
                      (beforeBundle_margin_le_maxPhase2Margin T
                        (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
              _ = (((T.toAllocation.bundle p).erase (T.init p)).card : ℝ) := by simp
              _ ≤ 1 := hle1'
          linarith
      have hsum_all :
          ∑ j : J, weightMid β (d j) ≤ ((Fintype.card P : ℝ) - 1) * (5 - 2 * β) := by
        rw [← halloc_univ, T.toAllocation.sum_allocated,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q), hgreedy_q, zero_add]
        have hm1 : 1 ≤ Fintype.card P := Fintype.card_pos
        calc ∑ p ∈ Finset.univ.erase q, ∑ j ∈ T.toAllocation.bundle p, weightMid β (d j)
            ≤ ∑ _p ∈ Finset.univ.erase q, (5 - 2 * β) := Finset.sum_le_sum fun p _ ↦ hgreedy_p p
          _ = ((Finset.univ.erase q).card : ℝ) * (5 - 2 * β) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((Fintype.card P - 1 : ℕ) : ℝ) * (5 - 2 * β) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
          _ = ((Fintype.card P : ℝ) - 1) * (5 - 2 * β) := by
              have hcast : ((Fintype.card P - 1 : ℕ) : ℝ) = (Fintype.card P : ℝ) - 1 := by
                simpa using Nat.cast_sub hm1
              rw [hcast]
      linarith

/-- Rescaling invariance of `GreedyTrace` under positive scalar multiplication `c * f`. -/
private def scaleGreedyTrace {P J : Type*} [Fintype P] [DecidableEq P] [DecidableEq J]
    {f : Finset J → ℝ} {τ τ' c : ℝ} {k : ℕ} (hc : 0 < c) (hτ' : c * τ = τ')
    (T : GreedyTrace P J f τ k) :
    GreedyTrace P J (fun S ↦ c * f S) τ' k where
  init := T.init
  init_top p j hj := mul_le_mul_of_nonneg_left (T.init_top p j hj) hc.le
  steps := T.steps
  step_fresh := T.step_fresh
  step_elig t := hτ' ▸ mul_lt_mul_of_pos_left (T.step_elig t) hc
  step_max t j p hj hp := by
    have hp' : f (bundleAt T.init T.steps t.1 p) < τ :=
      (mul_lt_mul_iff_right₀ hc).mp (hτ'.symm ▸ hp)
    have hstep := T.step_max t j p hj hp'
    have hm : ∀ S x, marginalGain (fun U ↦ c * f U) S x = c * marginalGain f S x := fun S x ↦ by
      unfold marginalGain
      ring
    rw [hm, hm]
    exact mul_le_mul_of_nonneg_left hstep hc.le
  card_le := T.card_le
  terminated := by
    rcases T.terminated with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr fun p ↦ hτ' ▸ mul_le_mul_of_nonneg_left (h3 p) hc.le)

/-- General threshold `2/5`-guarantee for Algorithm 1 (*Truncated Max-Sum Greedy*):
for every monotone submodular valuation `f` (`f ∅ = 0`) and every threshold `τ > 0` with
`(5 / 2) * τ ≤ A*.fMin f`, every valid unconstrained greedy trace achieves `τ ≤ fMin f A`. -/
theorem greedy_twoFifths_guarantee.{u, v} {P : Type u} {J : Type v}
    [Fintype P] [Nonempty P] [DecidableEq P] [Fintype J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0)
    {τ : ℝ} (hτ : 0 < τ) {Astar : PartialAllocation P J}
    (hopt : (5 / 2 : ℝ) * τ ≤ Astar.fMin f)
    (T : GreedyTrace P J f τ (Fintype.card J)) :
    τ ≤ T.toAllocation.fMin f := by
  refine obs_small_items (Vstar := (5 / 2 : ℝ) * τ) (τ := τ) (by linarith) hf hmono h0
    hopt T ?_
  intro P' J' _ _ _ _ _ f' hf' hmono' h0' hsm' Astar' hAopt' T'
  let c : ℝ := 2 / τ
  have hc : 0 < c := by positivity
  let g : Finset J' → ℝ := fun S ↦ c * f' S
  have hg_sub : IsSubmodular g := fun A B ↦ by
    have h := hf' A B
    dsimp only [g]
    nlinarith
  have hg_mono : Monotone g := fun A B hAB ↦ mul_le_mul_of_nonneg_left (hmono' hAB) hc.le
  have hg_0 : g ∅ = 0 := by simp [g, h0']
  have hg_small : ∀ j' : J', g {j'} < 2 := fun j' ↦ by
    have h1 : c * f' {j'} < c * τ := mul_lt_mul_of_pos_left (hsm' j') hc
    have h2 : c * τ = 2 := by dsimp [c]; field_simp
    linarith
  have hg_opt : 5 ≤ Astar'.fMin g := by
    rw [PartialAllocation.le_fMin_iff]
    intro p
    have h1 : (5 / 2 : ℝ) * τ ≤ f' (Astar'.bundle p) := hAopt'.trans (Astar'.fMin_le f' p)
    have h2 : c * ((5 / 2 : ℝ) * τ) ≤ c * f' (Astar'.bundle p) :=
      mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * ((5 / 2 : ℝ) * τ) = 5 := by dsimp [c]; field_simp
    linarith
  have hTscale : c * τ = 2 := by dsimp [c]; field_simp
  let Tg : GreedyTrace P' J' g 2 (Fintype.card J') := scaleGreedyTrace hc hTscale T'
  have hge2 : 2 ≤ Tg.toAllocation.fMin g :=
    greedy_twoFifths_small_scaled hg_sub hg_mono hg_0 hg_small hg_opt Tg
  rw [PartialAllocation.le_fMin_iff]
  intro p
  have h1 : 2 ≤ g (Tg.toAllocation.bundle p) := hge2.trans (Tg.toAllocation.fMin_le g p)
  have hbundle_eq : Tg.toAllocation.bundle p = T'.toAllocation.bundle p := by
    simp [GreedyTrace.toAllocation_bundle, Tg, scaleGreedyTrace]
  rw [hbundle_eq] at h1
  have h2 : c * τ ≤ c * f' (T'.toAllocation.bundle p) := by linarith
  exact (mul_le_mul_iff_right₀ hc).mp h2

/-- Theorem 1.1 (`th:2-5`, `main.tex:175-177`):
Truncated Max-Sum Greedy yields a `2/5`-approximation for submodular max-min allocation under
identical valuations. -/
theorem theorem_twoFifths_approx.{u, v} {P : Type u} {J : Type v}
    [Fintype P] [Nonempty P] [Finite J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) :
    ∃ A : PartialAllocation P J, A.IsComplete ∧
      (2 / 5 : ℝ) * optMin P J f ≤ A.fMin f := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  by_cases hopt : optMin P J f = 0
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    refine ⟨PartialAllocation.empty.completeAt p₀, PartialAllocation.empty.completeAt_isComplete p₀,
      ?_⟩
    rw [hopt, mul_zero]
    exact (PartialAllocation.empty.completeAt p₀).fMin_nonneg hmono h0
  · have hopt_pos : 0 < optMin P J f := lt_of_le_of_ne (optMin_nonneg hmono h0) (Ne.symm hopt)
    have hPJ : Fintype.card P ≤ Fintype.card J := by
      by_contra hlt
      push Not at hlt
      exact hopt (optMin_eq_zero_of_card_lt hmono h0 hlt)
    obtain ⟨Astar, _, hAstar_eq⟩ := exists_optMin (P := P) (J := J) f
    let τ : ℝ := (2 / 5 : ℝ) * optMin P J f
    have hτ : 0 < τ := by positivity
    obtain ⟨T⟩ := exists_greedyTrace (P := P) (J := J) f τ (Fintype.card J) hPJ hPJ
    have hge : τ ≤ T.toAllocation.fMin f :=
      greedy_twoFifths_guarantee hf hmono h0 hτ
        (by rw [hAstar_eq]; simp only [τ]; linarith) T
    obtain ⟨p₀⟩ := ‹Nonempty P›
    exact ⟨T.toAllocation.completeAt p₀, T.toAllocation.completeAt_isComplete p₀,
      hge.trans (T.toAllocation.fMin_le_completeAt hmono p₀)⟩

end TwoFifthsMain

end Papers.arxiv_2604_12417
