module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09038.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Alternative Prediction Settings and Lower Bounds

Formalization of Appendix D (`app:other-predictions`, lines 1144–1491) of Hastings and Richter,
*Optimal Metric Distortion for Learning-Augmented Matching on the Line* (`arXiv:2607.09038`),
together with the implied robustness lower bound (`≥ 3`) for matching-prediction mechanisms used
in Corollary `cor:prediction-best-of-both`.

## Main definitions

* `predConsistency`: general top-`k` consistency of a prediction-augmented deterministic mechanism.
* `agentLocConsistency`: top-`k` consistency when augmented with exact agent locations.
* `itemLocConsistency`: top-`k` consistency when augmented with exact item locations.

## Main results

* `agent_locations_consistency_ge_three`: every deterministic mechanism augmented with exact agent
  locations has consistency at least `3` for every `k ∈ {1, ..., n}`
  (`claim:agent-locations-insufficient`).
* `item_locations_consistency_ge_three`: every deterministic mechanism augmented with exact item
  locations has consistency at least `3` for every `k ∈ {1, ..., n}`
  (`claim:item-locations-insufficient`).
* `robustness_ge_three`: every deterministic mechanism taking a predicted matching has robustness
  at least `3` for every `k ∈ {1, ..., n}`.
-/

public section

namespace Papers.arxiv_2607_09038

open scoped ENNReal
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

variable {n : ℕ}

/-! ### General prediction-augmented consistency -/

/-- General top-`k` consistency `consistency_k^{P̂}(F)` of a deterministic mechanism `F` receiving
a prediction `p : P` with consistency relation `ConsistentPred`. -/
noncomputable def predConsistency {P : Type*} (ConsistentPred : LineMetric n → P → Prop)
    (F : Profile n → P → Matching n) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (σ : Profile n) (p : P) (d : LineMetric n)
    (_ : d.Consistent σ ∧ ConsistentPred d p), distortion (F σ p) d k

/-- Top-`k` consistency of a deterministic mechanism augmented with exact agent locations. -/
noncomputable def agentLocConsistency (F : Profile n → (Fin n → ℝ) → Matching n)
    (k : ℕ) : ℝ≥0∞ :=
  predConsistency (fun d p ↦ d.agentPos = p) F k

/-- Top-`k` consistency of a deterministic mechanism augmented with exact item locations. -/
noncomputable def itemLocConsistency (F : Profile n → (Fin n → ℝ) → Matching n)
    (k : ℕ) : ℝ≥0∞ :=
  predConsistency (fun d p ↦ d.itemPos = p) F k

theorem distortion_le_predConsistency {P : Type*} {ConsistentPred : LineMetric n → P → Prop}
    {F : Profile n → P → Matching n} {σ : Profile n} {p : P} {d : LineMetric n}
    (hd : d.Consistent σ) (hp : ConsistentPred d p) (k : ℕ) :
    distortion (F σ p) d k ≤ predConsistency ConsistentPred F k :=
  le_iSup_of_le σ (le_iSup_of_le p (le_iSup_of_le d (le_iSup_of_le ⟨hd, hp⟩ le_rfl)))

theorem distortion_le_agentLocConsistency {F : Profile n → (Fin n → ℝ) → Matching n}
    {σ : Profile n} {d : LineMetric n} (hd : d.Consistent σ) (k : ℕ) :
    distortion (F σ d.agentPos) d k ≤ agentLocConsistency F k :=
  distortion_le_predConsistency (ConsistentPred := fun d p ↦ d.agentPos = p) hd rfl k

theorem distortion_le_itemLocConsistency {F : Profile n → (Fin n → ℝ) → Matching n}
    {σ : Profile n} {d : LineMetric n} (hd : d.Consistent σ) (k : ℕ) :
    distortion (F σ d.itemPos) d k ≤ itemLocConsistency F k :=
  distortion_le_predConsistency (ConsistentPred := fun d p ↦ d.itemPos = p) hd rfl k

/-! ### Helper lemmas for lower-bound constructions -/

private noncomputable def inducedProfile (d : LineMetric n) : Profile n :=
  fun a ↦ Tuple.sort (fun b : Fin n ↦ d.dist a b)

private theorem consistent_inducedProfile (d : LineMetric n) :
    d.Consistent (inducedProfile d) := by
  intro a b c hpref
  have hle : (Tuple.sort (d.dist a)).symm b ≤ (Tuple.sort (d.dist a)).symm c := le_of_lt hpref
  have hmono := Tuple.monotone_sort (d.dist a) hle
  simpa using hmono

private theorem consistent_inducedProfile_of_order {d₁ d₂ : LineMetric n}
    (h : ∀ a b c : Fin n, b ≠ c → d₁.dist a b ≤ d₁.dist a c → d₂.dist a b ≤ d₂.dist a c) :
    d₂.Consistent (inducedProfile d₁) := by
  intro a b c hpref
  have hne : b ≠ c := fun heq ↦ by subst heq; exact lt_irrefl _ hpref
  exact h a b c hne (consistent_inducedProfile d₁ a b c hpref)

private theorem three_le_of_forall_near_three {c : ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 3 - η < r ∧ ENNReal.ofReal r ≤ c) :
    (3 : ℝ≥0∞) ≤ c := by
  by_contra hlt
  have hc_lt : c < 3 := lt_of_not_ge hlt
  have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hc_lt
  have hc_real : c.toReal < 3 := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3] at hc_lt
    have := (ENNReal.toReal_lt_toReal hc_ne_top ENNReal.ofReal_ne_top).mpr hc_lt
    simpa using this
  obtain ⟨r, hr_gt, hr_le⟩ := h (3 - c.toReal) (by linarith)
  have hr_le_real : r ≤ c.toReal := by
    have hpos : 0 ≤ r := by
      have : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      linarith
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hc_ne_top).mpr hr_le
    rwa [ENNReal.toReal_ofReal hpos] at hto
  linarith

private theorem sum_le_topKCost_one (M : Matching n) (d : LineMetric n) (a : Fin n) :
    d.dist a (M a) ≤ topKCost M d 1 := by
  simpa using sum_le_topKCost M d (k := 1) (S := {a}) (by simp)

private theorem pair_le_topKCost (M : Matching n) (d : LineMetric n) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {a₁ a₂ : Fin n} (hne : a₁ ≠ a₂) :
    d.dist a₁ (M a₁) + d.dist a₂ (M a₂) ≤ topKCost M d k := by
  -- Extend `{a₁, a₂}` to a `k`-element subset of `Fin n`.
  let base : Finset (Fin n) := {a₁, a₂}
  have hbase_card : base.card = 2 := Finset.card_pair hne
  have hrem_card : k - 2 ≤ (Finset.univ \ base).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hbase_card]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem_card
  have hdisj : Disjoint base E :=
    Finset.disjoint_left.mpr fun x hxB hxE ↦ (Finset.mem_sdiff.mp (hEsub hxE)).2 hxB
  let S := base ∪ E
  have hScard : S.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hbase_card, hEcard]; omega
  have hsum : d.dist a₁ (M a₁) + d.dist a₂ (M a₂) ≤ ∑ a ∈ S, d.dist a (M a) := by
    rw [Finset.sum_union hdisj, Finset.sum_pair hne]
    have hnonneg : 0 ≤ ∑ a ∈ E, d.dist a (M a) :=
      Finset.sum_nonneg fun a _ ↦ d.dist_nonneg a (M a)
    linarith
  exact hsum.trans (sum_le_topKCost M d hScard)

private theorem topKCost_le_bound_one_special (M : Matching n) (d : LineMetric n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (a₀ : Fin n) {c₁ c₂ : ℝ}
    (hc₁ : d.dist a₀ (M a₀) ≤ c₁) (hc₂ : ∀ a, a ≠ a₀ → d.dist a (M a) ≤ c₂)
    (h12 : c₂ ≤ c₁) :
    topKCost M d k ≤ c₁ + ((k - 1 : ℕ) : ℝ) * c₂ := by
  rw [topKCost_le_iff M d hkn]
  intro S hS
  by_cases ha₀ : a₀ ∈ S
  · rw [← Finset.add_sum_erase _ _ ha₀]
    have herase_card : (S.erase a₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem ha₀, hS]
    have hrest : ∑ a ∈ S.erase a₀, d.dist a (M a) ≤ ((k - 1 : ℕ) : ℝ) * c₂ := by
      calc
        ∑ a ∈ S.erase a₀, d.dist a (M a) ≤ ∑ _a ∈ S.erase a₀, c₂ :=
          Finset.sum_le_sum fun a ha ↦ hc₂ a (Finset.mem_erase.mp ha).1
        _ = ((k - 1 : ℕ) : ℝ) * c₂ := by simp [herase_card]
    linarith
  · calc
      ∑ a ∈ S, d.dist a (M a) ≤ ∑ _a ∈ S, c₂ :=
        Finset.sum_le_sum fun a ha ↦ hc₂ a (fun h ↦ ha₀ (h ▸ ha))
      _ = (k : ℝ) * c₂ := by simp [hS]
      _ = c₂ + ((k - 1 : ℕ) : ℝ) * c₂ := by
        have hk' : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
          have : k = 1 + (k - 1) := by omega
          exact_mod_cast this
        rw [hk']; ring
      _ ≤ c₁ + ((k - 1 : ℕ) : ℝ) * c₂ := by linarith

/-! ### Claim `claim:agent-locations-insufficient` -/

section AgentLocations

private lemma agentLoc_k1_bound (hn : 2 ≤ n) (F : Profile n → (Fin n → ℝ) → Matching n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let δ : ℝ := ε / (2 * (n : ℝ) ^ 2)
    ENNReal.ofReal (3 - ε - ((n - 2 : ℕ) : ℝ) * δ) ≤ agentLocConsistency F 1 := by
  intro δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hn2_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_small : ((n - 1 : ℕ) : ℝ) * δ < ε / 4 := by
    have h1 : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      have : n - 1 < n := by omega
      exact_mod_cast this
    have h2 : (n : ℝ) * δ = ε / (2 * (n : ℝ)) := by
      simp only [δ]; field_simp
    have h3 : ε / (2 * (n : ℝ)) ≤ ε / 4 := by
      apply div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
    nlinarith
  have hδ_nm2 : ((n - 2 : ℕ) : ℝ) * δ ≤ ((n - 1 : ℕ) : ℝ) * δ := by
    have : n - 2 ≤ n - 1 := by omega
    have : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  let last : Fin n := ⟨n - 1, by omega⟩
  let aPos : Fin n → ℝ := fun i ↦ if i.val < n - 1 then (i.val : ℝ) * δ else 2 - ε
  let bPosR : Fin n → ℝ := fun j ↦ if j.val < n - 1 then 1 - ε / 2 + (j.val : ℝ) * δ else 3 - ε
  let bPosL : Fin n → ℝ := fun j ↦ if j.val < n - 1 then 1 - ε / 2 + (j.val : ℝ) * δ else -1
  have ha_le : ∀ i : Fin n, i.val < n - 1 → (i.val : ℝ) * δ ≤ ((n - 2 : ℕ) : ℝ) * δ := by
    intro i hi
    have : i.val ≤ n - 2 := by omega
    have : (i.val : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  have hinjR : Function.Injective (Sum.elim aPos bPosR) := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        congr 1; apply Fin.ext
        simp only [Sum.elim_inl, aPos] at huv
        split_ifs at huv with h1 h2 h2
        · have : (i.val : ℝ) = (i'.val : ℝ) := mul_right_cancel₀ hδ_pos.ne' huv
          exact_mod_cast this
        · linarith [ha_le i h1]
        · linarith [ha_le i' h2]
        · omega
      | inr j =>
        exfalso; simp only [Sum.elim_inl, Sum.elim_inr, aPos, bPosR] at huv
        split_ifs at huv with h1 h2 h2
        · have : 0 ≤ (j.val : ℝ) * δ := by positivity
          linarith [ha_le i h1]
        · linarith [ha_le i h1]
        · linarith [ha_le j h2]
        · linarith
    | inr j =>
      cases v with
      | inl i =>
        exfalso; simp only [Sum.elim_inl, Sum.elim_inr, aPos, bPosR] at huv
        split_ifs at huv with h1 h2 h2
        · have : 0 ≤ (j.val : ℝ) * δ := by positivity
          linarith [ha_le i h2]
        · linarith [ha_le j h1]
        · linarith [ha_le i h2]
        · linarith
      | inr j' =>
        congr 1; apply Fin.ext
        simp only [Sum.elim_inr, bPosR] at huv
        split_ifs at huv with h1 h2 h2
        · have : (j.val : ℝ) * δ = (j'.val : ℝ) * δ := by linarith
          have : (j.val : ℝ) = (j'.val : ℝ) := mul_right_cancel₀ hδ_pos.ne' this
          exact_mod_cast this
        · linarith [ha_le j h1]
        · linarith [ha_le j' h2]
        · omega
  have hinjL : Function.Injective (Sum.elim aPos bPosL) := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        congr 1; apply Fin.ext
        simp only [Sum.elim_inl, aPos] at huv
        split_ifs at huv with h1 h2 h2
        · have : (i.val : ℝ) = (i'.val : ℝ) := mul_right_cancel₀ hδ_pos.ne' huv
          exact_mod_cast this
        · linarith [ha_le i h1]
        · linarith [ha_le i' h2]
        · omega
      | inr j =>
        exfalso; simp only [Sum.elim_inl, Sum.elim_inr, aPos, bPosL] at huv
        split_ifs at huv with h1 h2 h2
        · have : 0 ≤ (j.val : ℝ) * δ := by positivity
          linarith [ha_le i h1]
        · have : 0 ≤ (i.val : ℝ) * δ := by positivity
          linarith
        · linarith [ha_le j h2]
        · linarith
    | inr j =>
      cases v with
      | inl i =>
        exfalso; simp only [Sum.elim_inl, Sum.elim_inr, aPos, bPosL] at huv
        split_ifs at huv with h1 h2 h2
        · have : 0 ≤ (j.val : ℝ) * δ := by positivity
          linarith [ha_le i h2]
        · linarith [ha_le j h1]
        · have : 0 ≤ (i.val : ℝ) * δ := by positivity
          linarith
        · linarith
      | inr j' =>
        congr 1; apply Fin.ext
        simp only [Sum.elim_inr, bPosL] at huv
        split_ifs at huv with h1 h2 h2
        · have : (j.val : ℝ) * δ = (j'.val : ℝ) * δ := by linarith
          have : (j.val : ℝ) = (j'.val : ℝ) := mul_right_cancel₀ hδ_pos.ne' this
          exact_mod_cast this
        · have : 0 ≤ (j.val : ℝ) * δ := by positivity
          linarith
        · have : 0 ≤ (j'.val : ℝ) * δ := by positivity
          linarith
        · omega
  let dR : LineMetric n := ⟨aPos, bPosR, hinjR⟩
  let dL : LineMetric n := ⟨aPos, bPosL, hinjL⟩
  let σ : Profile n := inducedProfile dR
  have hdR_cons : dR.Consistent σ := consistent_inducedProfile dR
  have hdL_cons : dL.Consistent σ := by
    apply consistent_inducedProfile_of_order
    intro a b c hne hle
    simp only [LineMetric.dist_eq_abs_sub, dR, dL, aPos, bPosR, bPosL] at hle ⊢
    by_cases ha : a.val < n - 1
    · simp only [ha, ↓reduceIte] at hle ⊢
      have hai : 0 ≤ (a.val : ℝ) * δ := by positivity
      have hai_le := ha_le a ha
      by_cases hb : b.val < n - 1 <;> by_cases hc : c.val < n - 1
      · simp only [hb, hc, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hb, hc, ↓reduceIte] at hle ⊢
        have hbj : 0 ≤ (b.val : ℝ) * δ := by positivity
        have hbj_le := ha_le b hb
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · exfalso
        simp only [hb, hc, ↓reduceIte] at hle
        have hcj : 0 ≤ (c.val : ℝ) * δ := by positivity
        have hcj_le := ha_le c hc
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle
        linarith
      · exfalso; exact hne (Fin.ext (by omega))
    · simp only [ha, ↓reduceIte] at hle ⊢
      by_cases hb : b.val < n - 1 <;> by_cases hc : c.val < n - 1
      · simp only [hb, hc, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hb, hc, ↓reduceIte] at hle ⊢
        have hbj : 0 ≤ (b.val : ℝ) * δ := by positivity
        have hbj_le := ha_le b hb
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · exfalso
        simp only [hb, hc, ↓reduceIte] at hle
        have hcj : 0 ≤ (c.val : ℝ) * δ := by positivity
        have hcj_le := ha_le c hc
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hle
        linarith
      · exfalso; exact hne (Fin.ext (by omega))
  -- Upper bounds `optTopKCost dR 1 ≤ 1` and `optTopKCost dL 1 ≤ 1`.
  have hoptR : optTopKCost dR 1 ≤ 1 := by
    refine (optTopKCost_le (Equiv.refl (Fin n)) dR 1).trans ?_
    rw [topKCost_le_iff _ _ (by omega)]
    intro S hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    simp only [Finset.sum_singleton, Equiv.refl_apply, LineMetric.dist_eq_abs_sub, dR, aPos, bPosR]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hoptL : optTopKCost dL 1 ≤ 1 := by
    -- Cyclic shift matching: `0 ↦ last`, `i ↦ i - 1` for `1 ≤ i`.
    let shift : Matching n :=
      { toFun := fun i ↦ if h : i.val = 0 then last else ⟨i.val - 1, by omega⟩
        invFun := fun j ↦ if h : j.val = n - 1 then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩
        left_inv := fun i ↦ by
          apply Fin.ext
          by_cases h0 : i.val = 0
          · simp [h0, last]
          · have h1 : i.val - 1 ≠ n - 1 := by omega
            simp [h0, h1]; omega
        right_inv := fun j ↦ by
          apply Fin.ext
          by_cases hlast : j.val = n - 1
          · simp [hlast, last]
          · simp [hlast] }
    refine (optTopKCost_le shift dL 1).trans ?_
    rw [topKCost_le_iff _ _ (by omega)]
    intro S hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    simp only [Finset.sum_singleton, LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, shift,
      Equiv.coe_fn_mk]
    by_cases h0 : a.val = 0
    · have h1n : 1 < n := by omega
      simp [h0, h1n, last]
    · by_cases ha_lt : a.val < n - 1
      · have hprev : a.val - 1 < n - 1 := by omega
        have hcast : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ a.val)
        have hδ_lt : δ < ε / 4 := by
          have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
          nlinarith
        simp only [h0, ↓reduceDIte, ha_lt, hprev, ↓reduceIte, hcast]
        have hsub : (a.val : ℝ) * δ - (1 - ε / 2 + ((a.val : ℝ) - 1) * δ) = δ + ε / 2 - 1 := by ring
        rw [hsub, abs_of_nonpos (by linarith)]
        linarith
      · have hprev : a.val - 1 < n - 1 := by omega
        have hcast : ((a.val - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
          have : a.val - 1 = n - 2 := by omega
          exact_mod_cast this
        simp only [h0, ↓reduceDIte, ha_lt, hprev, ↓reduceIte, hcast]
        have hnn : 0 ≤ ((n - 2 : ℕ) : ℝ) * δ := by positivity
        rw [abs_of_nonneg (by linarith)]
        linarith
  let M := F σ aPos
  let recAgent := M.symm last
  by_cases hrec : recAgent.val < n - 1
  · -- Evaluate on `dR`: `recAgent` pays `3 - ε - recAgent.val * δ ≥ 3 - ε - (n - 2) * δ`.
    have hcost : 3 - ε - ((n - 2 : ℕ) : ℝ) * δ ≤ topKCost M dR 1 := by
      refine le_trans ?_ (sum_le_topKCost_one M dR recAgent)
      have hMrec : M recAgent = last := by simp [recAgent]
      rw [hMrec]
      simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, hrec, ↓reduceIte, last,
        lt_self_iff_false]
      have hle := ha_le recAgent hrec
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hmul : (3 - ε - ((n - 2 : ℕ) : ℝ) * δ) * optTopKCost dR 1 ≤ topKCost M dR 1 := by
      have hpos : 0 < 3 - ε - ((n - 2 : ℕ) : ℝ) * δ := by linarith
      nlinarith [optTopKCost_pos dR (k := 1) le_rfl (by omega)]
    exact (le_distortion_of_mul le_rfl (by omega) hmul).trans
      (distortion_le_agentLocConsistency hdR_cons 1)
  · -- `recAgent = last`: evaluate on `dL`, paying `3 - ε`.
    have hcost : 3 - ε - ((n - 2 : ℕ) : ℝ) * δ ≤ topKCost M dL 1 := by
      refine le_trans ?_ (sum_le_topKCost_one M dL recAgent)
      have hMrec : M recAgent = last := by simp [recAgent]
      rw [hMrec]
      simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, hrec, ↓reduceIte, last,
        lt_self_iff_false]
      have hnn : 0 ≤ ((n - 2 : ℕ) : ℝ) * δ := by positivity
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hmul : (3 - ε - ((n - 2 : ℕ) : ℝ) * δ) * optTopKCost dL 1 ≤ topKCost M dL 1 := by
      have hpos : 0 < 3 - ε - ((n - 2 : ℕ) : ℝ) * δ := by linarith
      nlinarith [optTopKCost_pos dL (k := 1) le_rfl (by omega)]
    exact (le_distortion_of_mul le_rfl (by omega) hmul).trans
      (distortion_le_agentLocConsistency hdL_cons 1)

private def agentLocMR (hn : 2 ≤ n) : Matching n where
  toFun i :=
    if h1 : i.val < n - 2 then ⟨i.val + 1, by omega⟩
    else if h2 : i.val = n - 2 then ⟨0, by omega⟩
    else ⟨n - 1, by omega⟩
  invFun j :=
    if h1 : j.val = 0 then ⟨n - 2, by omega⟩
    else if h2 : j.val < n - 1 then ⟨j.val - 1, by omega⟩
    else ⟨n - 1, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h1 : i.val < n - 2
    · simp only [h1, ↓reduceDIte, show i.val + 1 ≠ 0 by omega, show i.val + 1 < n - 1 by omega]
      omega
    · by_cases h2 : i.val = n - 2
      · simp only [h2, lt_irrefl, ↓reduceDIte]
      · simp only [h1, h2, ↓reduceDIte, show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega]
        omega
  right_inv j := by
    apply Fin.ext
    by_cases h1 : j.val = 0
    · simp only [h1, ↓reduceDIte, lt_irrefl]
    · by_cases h2 : j.val < n - 1
      · simp only [h1, h2, ↓reduceDIte, show j.val - 1 < n - 2 by omega]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬ (n - 1 < n - 2) by omega,
          show n - 1 ≠ n - 2 by omega]
        omega

private lemma agentLocMR_lt (hn : 2 ≤ n) {i : Fin n} (h : i.val < n - 2) :
    (agentLocMR hn i).val = i.val + 1 := by
  simp [agentLocMR, h]

private lemma agentLocMR_eq (hn : 2 ≤ n) {i : Fin n} (h : i.val = n - 2) :
    (agentLocMR hn i).val = 0 := by
  simp [agentLocMR, h]

private lemma agentLocMR_last (hn : 2 ≤ n) {i : Fin n} (h : i.val = n - 1) :
    (agentLocMR hn i).val = n - 1 := by
  have h1 : ¬ (i.val < n - 2) := by omega
  have h2 : i.val ≠ n - 2 := by omega
  simp [agentLocMR, h1, h2]

private def agentLocKge2A (ε δ : ℝ) (i : Fin n) : ℝ :=
  if i.val < n - 1 then -((n - i.val : ℕ) : ℝ) * δ else 1 - ε

private def agentLocKge2BR (ε δ : ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then ((n - 2 : ℕ) : ℝ) * δ
  else if j.val < n - 1 then ((j.val - 1 : ℕ) : ℝ) * δ
  else 2 - ε

private def agentLocKge2BL (ε δ : ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then 1 - ε + δ
  else if j.val < n - 1 then ((j.val - 1 : ℕ) : ℝ) * δ
  else -1

private lemma agentLocKge2_a_bounds {δ : ℝ} (hδ_pos : 0 < δ) {i : Fin n} (hi : i.val < n - 1) :
    2 * δ ≤ ((n - i.val : ℕ) : ℝ) * δ ∧ ((n - i.val : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ := by
  have h1 : (2 : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - i.val)
  have h2 : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - i.val ≤ n)
  exact ⟨by nlinarith only [h1, hδ_pos], by nlinarith only [h2, hδ_pos]⟩

private lemma agentLocKge2_b_mid_bounds {δ : ℝ} (hδ_pos : 0 < δ) {j : Fin n}
    (hj0 : j.val ≠ 0) (hjlt : j.val < n - 1) :
    0 ≤ ((j.val - 1 : ℕ) : ℝ) * δ ∧ ((j.val - 1 : ℕ) : ℝ) * δ < ((n - 2 : ℕ) : ℝ) * δ := by
  have h1 : (0 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) := by positivity
  have h2 : ((j.val - 1 : ℕ) : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j.val - 1 < n - 2)
  exact ⟨by nlinarith only [h1, hδ_pos], by nlinarith only [h2, hδ_pos]⟩

private lemma agentLocKge2_inj {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ_pos : 0 < δ) (hnδ_lt : (n : ℝ) * δ ≤ ε / 4) (h2n1δ : (2 * (n : ℝ) + 1) * δ < ε) :
    Function.Injective (Sum.elim (agentLocKge2A (n := n) ε δ) (agentLocKge2BR (n := n) ε δ)) ∧
    Function.Injective (Sum.elim (agentLocKge2A (n := n) ε δ) (agentLocKge2BL (n := n) ε δ)) := by
  have ha_bounds := fun i hi ↦ agentLocKge2_a_bounds (n := n) hδ_pos (i := i) hi
  have hb_mid := fun j hj0 hjlt ↦ agentLocKge2_b_mid_bounds (n := n) hδ_pos (j := j) hj0 hjlt
  have hnm2_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) * δ := by positivity
  have hnm2_le : ((n - 2 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ := by
    have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
    nlinarith only [this, hδ_pos]
  have hδ_lt_ε : δ < ε := by
    have : 0 ≤ 2 * (n : ℝ) * δ := by positivity
    linarith
  have hinjA : Function.Injective (agentLocKge2A (n := n) ε δ) := by
    intro i i' huv
    apply Fin.ext; simp only [agentLocKge2A] at huv
    split_ifs at huv with h1 h2 h2
    · have : ((n - i.val : ℕ) : ℝ) = ((n - i'.val : ℕ) : ℝ) :=
        mul_right_cancel₀ hδ_pos.ne' (by linarith)
      have : n - i.val = n - i'.val := by exact_mod_cast this
      omega
    · linarith [(ha_bounds i h1).1]
    · linarith [(ha_bounds i' h2).1]
    · omega
  have hneR : ∀ i j : Fin n, agentLocKge2A ε δ i ≠ agentLocKge2BR ε δ j := by
    intro i j huv; simp only [agentLocKge2A, agentLocKge2BR] at huv
    by_cases hi : i.val < n - 1
    · simp only [hi, ↓reduceIte] at huv; have hai := (ha_bounds i hi).1
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at huv; linarith
      · by_cases hjlt : j.val < n - 1
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [(hb_mid j hj0 hjlt).1]
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith
    · simp only [hi, ↓reduceIte] at huv
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at huv; linarith
      · by_cases hjlt : j.val < n - 1
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [(hb_mid j hj0 hjlt).2]
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith
  have hneL : ∀ i j : Fin n, agentLocKge2A ε δ i ≠ agentLocKge2BL ε δ j := by
    intro i j huv; simp only [agentLocKge2A, agentLocKge2BL] at huv
    by_cases hi : i.val < n - 1
    · simp only [hi, ↓reduceIte] at huv; have hai := ha_bounds i hi
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at huv; linarith
      · by_cases hjlt : j.val < n - 1
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [(hb_mid j hj0 hjlt).1]
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith
    · simp only [hi, ↓reduceIte] at huv
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at huv; linarith
      · by_cases hjlt : j.val < n - 1
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [(hb_mid j hj0 hjlt).2]
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith
  constructor
  · intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' => exact congrArg Sum.inl (hinjA huv)
      | inr j => exact absurd huv (hneR i j)
    | inr j =>
      cases v with
      | inl i => exact absurd huv.symm (hneR i j)
      | inr j' =>
        congr 1; apply Fin.ext; simp only [Sum.elim_inr, agentLocKge2BR] at huv
        split_ifs at huv with h1 h2 h3 h2 h3 h4 h3 h4
        · omega
        · linarith [(hb_mid j' h2 h3).2]
        · linarith
        · linarith [(hb_mid j h1 h2).2]
        · have : j.val - 1 = j'.val - 1 := by exact_mod_cast mul_right_cancel₀ hδ_pos.ne' huv
          omega
        · linarith [(hb_mid j h1 h2).2]
        · linarith
        · linarith [(hb_mid j' h3 h4).2]
        · omega
  · intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' => exact congrArg Sum.inl (hinjA huv)
      | inr j => exact absurd huv (hneL i j)
    | inr j =>
      cases v with
      | inl i => exact absurd huv.symm (hneL i j)
      | inr j' =>
        congr 1; apply Fin.ext; simp only [Sum.elim_inr, agentLocKge2BL] at huv
        split_ifs at huv with h1 h2 h3 h2 h3 h4 h3 h4
        · omega
        · linarith [(hb_mid j' h2 h3).2]
        · linarith
        · linarith [(hb_mid j h1 h2).2]
        · have : j.val - 1 = j'.val - 1 := by exact_mod_cast mul_right_cancel₀ hδ_pos.ne' huv
          omega
        · linarith [(hb_mid j h1 h2).1]
        · linarith
        · linarith [(hb_mid j' h3 h4).1]
        · omega

private lemma agentLocKge2_order {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ_pos : 0 < δ) (hnδ_lt : (n : ℝ) * δ ≤ ε / 4) (h2n1δ : (2 * (n : ℝ) + 1) * δ < ε)
    {a b c : Fin n} (hne : b ≠ c)
    (hle : |agentLocKge2A ε δ a - agentLocKge2BR ε δ b| ≤
      |agentLocKge2A ε δ a - agentLocKge2BR ε δ c|) :
    |agentLocKge2A ε δ a - agentLocKge2BL ε δ b| ≤
      |agentLocKge2A ε δ a - agentLocKge2BL ε δ c| := by
  have ha_bounds := fun i hi ↦ agentLocKge2_a_bounds (n := n) hδ_pos (i := i) hi
  have hb_mid := fun j hj0 hjlt ↦ agentLocKge2_b_mid_bounds (n := n) hδ_pos (j := j) hj0 hjlt
  have hnm2_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) * δ := by positivity
  have hnm2_le : ((n - 2 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ := by
    have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
    nlinarith only [this, hδ_pos]
  have hδ_lt_ε : δ < ε := by
    have : 0 ≤ 2 * (n : ℝ) * δ := by positivity
    linarith
  simp only [agentLocKge2A, agentLocKge2BR, agentLocKge2BL] at hle ⊢
  by_cases ha : a.val < n - 1
  · simp only [ha, ↓reduceIte] at hle ⊢; have hai := ha_bounds a ha
    by_cases hb0 : b.val = 0 <;> by_cases hc0 : c.val = 0
    · exact absurd (Fin.ext (by omega)) hne
    · by_cases hclt : c.val < n - 1
      · exfalso; simp only [hb0, hc0, hclt, ↓reduceIte] at hle
        have hcm := hb_mid c hc0 hclt
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle; linarith
      · simp only [hb0, hc0, hclt, ↓reduceIte] at hle ⊢
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · by_cases hblt : b.val < n - 1
      · simp only [hb0, hc0, hblt, ↓reduceIte] at hle ⊢
        have hbm := hb_mid b hb0 hblt
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · exfalso; simp only [hb0, hc0, hblt, ↓reduceIte] at hle
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle; linarith
    · by_cases hblt : b.val < n - 1 <;> by_cases hclt : c.val < n - 1
      · simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle ⊢
        have hbm := hb_mid b hb0 hblt
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · exfalso; simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle
        have hcm := hb_mid c hc0 hclt
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle; linarith
      · exact absurd (Fin.ext (by omega)) hne
  · simp only [ha, ↓reduceIte] at hle ⊢
    by_cases hb0 : b.val = 0 <;> by_cases hc0 : c.val = 0
    · exact absurd (Fin.ext (by omega)) hne
    · by_cases hclt : c.val < n - 1
      · simp only [hb0, hc0, hclt, ↓reduceIte] at hle ⊢
        have hcm := hb_mid c hc0 hclt
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp only [hb0, hc0, hclt, ↓reduceIte] at hle ⊢
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · by_cases hblt : b.val < n - 1
      · exfalso; simp only [hb0, hc0, hblt, ↓reduceIte] at hle
        have hbm := hb_mid b hb0 hblt
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle; linarith
      · exfalso; simp only [hb0, hc0, hblt, ↓reduceIte] at hle
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hle; linarith
    · by_cases hblt : b.val < n - 1 <;> by_cases hclt : c.val < n - 1
      · simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle ⊢
        have hbm := hb_mid b hb0 hblt
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · exfalso; simp only [hb0, hc0, hblt, hclt, ↓reduceIte] at hle
        have hcm := hb_mid c hc0 hclt
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hle; linarith
      · exact absurd (Fin.ext (by omega)) hne

private lemma agentLoc_kge2_bound (hn : 2 ≤ n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (F : Profile n → (Fin n → ℝ) → Matching n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let δ : ℝ := ε / (2 * (n : ℝ) ^ 2)
    ENNReal.ofReal ((3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
      (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ))) ≤ agentLocConsistency F k := by
  intro δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hn2_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnδ : (n : ℝ) * δ = ε / (2 * (n : ℝ)) := by simp only [δ]; field_simp
  have hnδ_lt : (n : ℝ) * δ ≤ ε / 4 := by
    rw [hnδ]; exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
  have h2n1δ : (2 * (n : ℝ) + 1) * δ < ε := by
    have h1 : 2 * (n : ℝ) + 1 < 2 * (n : ℝ) ^ 2 := by nlinarith only [hn2_ge]
    have h2 : (2 * (n : ℝ) + 1) * δ < (2 * (n : ℝ) ^ 2) * δ := by nlinarith only [h1, hδ_pos]
    have h3 : (2 * (n : ℝ) ^ 2) * δ = ε := by simp only [δ]; field_simp
    linarith
  have hδ_lt_ε : δ < ε := by
    have : 0 ≤ 2 * (n : ℝ) * δ := by positivity
    linarith
  have hnm2_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) * δ := by positivity
  let last : Fin n := ⟨n - 1, by omega⟩
  let first : Fin n := ⟨0, by omega⟩
  let aPos : Fin n → ℝ := agentLocKge2A ε δ
  let bPosR : Fin n → ℝ := agentLocKge2BR ε δ
  let bPosL : Fin n → ℝ := agentLocKge2BL ε δ
  have ha_bounds := fun i hi ↦ agentLocKge2_a_bounds (n := n) hδ_pos (i := i) hi
  have hb_mid_bounds := fun j hj0 hjlt ↦ agentLocKge2_b_mid_bounds (n := n) hδ_pos (j := j) hj0 hjlt
  have hnm2_le : ((n - 2 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ := by
    have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
    nlinarith only [this, hδ_pos]
  have hinj := agentLocKge2_inj (n := n) hε0 hε1 hδ_pos hnδ_lt h2n1δ
  let dR : LineMetric n := ⟨aPos, bPosR, hinj.1⟩
  let dL : LineMetric n := ⟨aPos, bPosL, hinj.2⟩
  let σ : Profile n := inducedProfile dR
  have hdR_cons : dR.Consistent σ := consistent_inducedProfile dR
  have hdL_cons : dL.Consistent σ :=
    consistent_inducedProfile_of_order fun _ _ _ hne hle ↦
      agentLocKge2_order hε0 hε1 hδ_pos hnδ_lt h2n1δ hne hle
  -- Upper bounds on `optTopKCost dR k` and `optTopKCost dL k`.
  have hoptR : optTopKCost dR k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) := by
    let MR : Matching n := agentLocMR hn
    refine (optTopKCost_le MR dR k).trans ?_
    refine topKCost_le_bound_one_special MR dR (by omega) hkn last ?_ ?_
      (by linarith only [hnδ_lt, hε1])
    · have hMRlast : (MR last).val = n - 1 := agentLocMR_last hn rfl
      simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, agentLocKge2A, agentLocKge2BR,
        hMRlast, last,
        show ¬ (n - 1 < n - 1) by omega, show n - 1 ≠ 0 by omega, ↓reduceIte]
      rw [abs_of_nonpos (by linarith)]; linarith
    · intro a ha
      have ha_lt : a.val < n - 1 := by
        have : a.val ≠ n - 1 := fun h ↦ ha (Fin.ext h)
        omega
      by_cases h1 : a.val < n - 2
      · have hMRa : (MR a).val = a.val + 1 := agentLocMR_lt hn h1
        have hne0 : a.val + 1 ≠ 0 := by omega
        have hlt : a.val + 1 < n - 1 := by omega
        simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, agentLocKge2A, agentLocKge2BR,
          ha_lt, hMRa,
          hne0, hlt, ↓reduceIte]
        have hsum : ((n - a.val : ℕ) : ℝ) + ((a.val + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by
          have : (n - a.val) + (a.val + 1 - 1) = n := by omega
          exact_mod_cast this
        have hnn : 0 ≤ ((a.val + 1 - 1 : ℕ) : ℝ) * δ := by positivity
        rw [abs_of_nonpos (by linarith [(ha_bounds a ha_lt).1])]
        have hfac : -(-((n - a.val : ℕ) : ℝ) * δ - ((a.val + 1 - 1 : ℕ) : ℝ) * δ) =
            (((n - a.val : ℕ) : ℝ) + ((a.val + 1 - 1 : ℕ) : ℝ)) * δ := by ring
        rw [hfac, hsum]
      · have h2 : a.val = n - 2 := by omega
        have hMRa : (MR a).val = 0 := agentLocMR_eq hn h2
        simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, agentLocKge2A, agentLocKge2BR,
          ha_lt, hMRa,
          ↓reduceIte]
        have hsum : ((n - a.val : ℕ) : ℝ) + ((n - 2 : ℕ) : ℝ) = (n : ℝ) := by
          have : (n - a.val) + (n - 2) = n := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith [(ha_bounds a ha_lt).1])]
        have hfac : -(-((n - a.val : ℕ) : ℝ) * δ - ((n - 2 : ℕ) : ℝ) * δ) =
            (((n - a.val : ℕ) : ℝ) + ((n - 2 : ℕ) : ℝ)) * δ := by ring
        rw [hfac, hsum]
  have hoptL : optTopKCost dL k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) := by
    let ML : Matching n := Equiv.swap first last
    refine (optTopKCost_le ML dL k).trans ?_
    refine topKCost_le_bound_one_special ML dL (by omega) hkn first ?_ ?_
      (by linarith only [hnδ_lt, hε1])
    · simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, agentLocKge2A, agentLocKge2BL, ML,
        Equiv.swap_apply_left, first, last, show 0 < n - 1 by omega, show n - 1 ≠ 0 by omega,
        show ¬ (n - 1 < n - 1) by omega, ↓reduceIte, Nat.sub_zero]
      rw [abs_of_nonneg (by linarith)]; linarith
    · intro a ha
      by_cases hlast : a = last
      · subst hlast
        simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, agentLocKge2A, agentLocKge2BL, ML,
          Equiv.swap_apply_right, first, last, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
        have hδ_le : δ ≤ (n : ℝ) * δ := by nlinarith only [hn2_ge, hδ_pos]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have ha0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
        have halt : a.val < n - 1 := by
          have : a.val ≠ n - 1 := fun h ↦ hlast (Fin.ext h)
          omega
        have hfix : ML a = a := Equiv.swap_apply_of_ne_of_ne ha hlast
        simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, agentLocKge2A, agentLocKge2BL, hfix,
          ha0, halt,
          ↓reduceIte]
        have hsum : ((n - a.val : ℕ) : ℝ) + ((a.val - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : (n - a.val) + (a.val - 1) + 1 = n := by omega
          have hcast : ((n - a.val : ℕ) : ℝ) + ((a.val - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            exact_mod_cast this
          linarith
        rw [abs_of_nonpos (by linarith [(ha_bounds a halt).1, (hb_mid_bounds a ha0 halt).1])]
        have hfac : -(-((n - a.val : ℕ) : ℝ) * δ - ((a.val - 1 : ℕ) : ℝ) * δ) =
            (((n - a.val : ℕ) : ℝ) + ((a.val - 1 : ℕ) : ℝ)) * δ := by ring
        rw [hfac, hsum]
        linarith
  let M := F σ aPos
  let recAgent := M.symm last
  have hden_pos : 0 < 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) := by positivity
  have finish : ∀ (d : LineMetric n), d.Consistent σ → d.agentPos = aPos →
      optTopKCost d k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) →
      3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ ≤ topKCost M d k →
      ENNReal.ofReal ((3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
        (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ))) ≤ agentLocConsistency F k := by
    intro d hd hpos hopt hcost
    have hmul : ((3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
        (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ))) * optTopKCost d k ≤ topKCost M d k := by
      have hdiv_nn : 0 ≤ (3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
          (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ)) := div_nonneg (by linarith) hden_pos.le
      calc
        ((3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
            (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ))) * optTopKCost d k
          ≤ ((3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
            (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ))) *
              (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hopt hdiv_nn
        _ = 3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ := div_mul_cancel₀ _ hden_pos.ne'
        _ ≤ topKCost M d k := hcost
    exact (le_distortion_of_mul (by omega) hkn hmul).trans
      (by simpa [M, hpos] using distortion_le_agentLocConsistency (F := F) hd k)
  by_cases hrec : recAgent = last
  · -- `M(last) = last`: evaluate on `dL`.
    let b1Agent := M.symm first
    have hMlast : M last = last := by simpa [recAgent] using congrArg M hrec.symm
    have hne : b1Agent ≠ last := by
      intro h
      have h1 : M b1Agent = first := by simp [b1Agent]
      rw [h, hMlast] at h1
      have : n - 1 = 0 := congrArg Fin.val h1
      omega
    have hb1_lt : b1Agent.val < n - 1 := by
      have : b1Agent.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hd1 : 2 - ε ≤ dL.dist last (M last) := by
      rw [hMlast]
      simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, agentLocKge2A, agentLocKge2BL, last,
        show ¬ (n - 1 < n - 1) by omega, show n - 1 ≠ 0 by omega, ↓reduceIte]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hd2 : 1 - ε ≤ dL.dist b1Agent (M b1Agent) := by
      have hMb1 : M b1Agent = first := by simp [b1Agent]
      rw [hMb1]
      simp only [LineMetric.dist_eq_abs_sub, dL, aPos, bPosL, agentLocKge2A, agentLocKge2BL, hb1_lt,
        first,
        ↓reduceIte]
      rw [abs_of_nonpos (by linarith [(ha_bounds b1Agent hb1_lt).1])]
      linarith [(ha_bounds b1Agent hb1_lt).1]
    exact finish dL hdL_cons rfl hoptL (by linarith [pair_le_topKCost M dL hk2 hkn hne])
  · -- `recAgent ≠ last`: evaluate on `dR`.
    have hrec_lt : recAgent.val < n - 1 := by
      have : recAgent.val ≠ n - 1 := fun h ↦ hrec (Fin.ext h)
      omega
    have hd1 : 2 - ε ≤ dR.dist recAgent (M recAgent) := by
      have hMrec : M recAgent = last := by simp [recAgent]
      rw [hMrec]
      simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, agentLocKge2A, agentLocKge2BR,
        hrec_lt, last,
        show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
      rw [abs_of_nonpos (by linarith [(ha_bounds recAgent hrec_lt).1])]
      linarith [(ha_bounds recAgent hrec_lt).1]
    have hd2 : 1 - ε - ((n - 2 : ℕ) : ℝ) * δ ≤ dR.dist last (M last) := by
      have hMlast_ne : M last ≠ last := fun h ↦ hrec (M.injective (by simp [recAgent, h]))
      generalize hb : M last = b at hMlast_ne ⊢
      have hb_lt : b.val < n - 1 := by
        have : b.val ≠ n - 1 := fun h ↦ hMlast_ne (Fin.ext h)
        omega
      simp only [LineMetric.dist_eq_abs_sub, dR, aPos, bPosR, agentLocKge2A, agentLocKge2BR, last,
        show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
      by_cases h0 : b.val = 0
      · simp only [h0, ↓reduceIte]
        rw [abs_of_nonneg (by linarith)]
      · simp only [h0, hb_lt, ↓reduceIte]
        have hbm := hb_mid_bounds b h0 hb_lt
        rw [abs_of_nonneg (by linarith)]
        linarith
    exact finish dR hdR_cons rfl hoptR (by linarith [pair_le_topKCost M dR hk2 hkn hrec])

/-- **Claim (`claim:agent-locations-insufficient`)**:
For every `n ≥ 2`, every `k ∈ {1, ..., n}`, and every deterministic mechanism `F` augmented with
the exact locations of the agents, `consistency_k^{P̂}(F) ≥ 3`. -/
theorem agent_locations_consistency_ge_three (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (F : Profile n → (Fin n → ℝ) → Matching n) :
    (3 : ℝ≥0∞) ≤ agentLocConsistency F k := by
  apply three_le_of_forall_near_three
  intro η hη
  by_cases hk : k = 1
  · subst hk
    let ε : ℝ := min (1 / 4) (η / 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 2 := by
      have : ε ≤ 1 / 4 := min_le_left _ _
      linarith
    have hεη : ε ≤ η / 2 := min_le_right _ _
    let δ : ℝ := ε / (2 * (n : ℝ) ^ 2)
    refine ⟨3 - ε - ((n - 2 : ℕ) : ℝ) * δ, ?_, agentLoc_k1_bound hn F hε0 hε1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hδ_pos : 0 < δ := by positivity
    have h1 : ((n - 2 : ℕ) : ℝ) * δ < ε / 2 := by
      have hlt : ((n - 2 : ℕ) : ℝ) < (n : ℝ) ^ 2 := by
        have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have heq : (n : ℝ) ^ 2 * δ = ε / 2 := by simp only [δ]; field_simp
      nlinarith
    linarith
  · have hk2 : 2 ≤ k := by omega
    let ε : ℝ := min (1 / 4) (η / (4 * (k : ℝ) + 4))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 2 := by
      have : ε ≤ 1 / 4 := min_le_left _ _
      linarith
    have hεη : ε ≤ η / (4 * (k : ℝ) + 4) := min_le_right _ _
    let δ : ℝ := ε / (2 * (n : ℝ) ^ 2)
    refine ⟨(3 - 2 * ε - ((n - 2 : ℕ) : ℝ) * δ) /
        (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ)), ?_,
      agentLoc_kge2_bound hn hk2 hkn F hε0 hε1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hδ_pos : 0 < δ := by positivity
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_pos : 0 < 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) := by positivity
    have hnm2 : ((n - 2 : ℕ) : ℝ) * δ ≤ ε / 2 := by
      have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n)
        nlinarith
      have heq : (n : ℝ) ^ 2 * δ = ε / 2 := by simp only [δ]; field_simp
      nlinarith
    have hnδ_le : (n : ℝ) * δ ≤ ε / 4 := by
      have heq : (n : ℝ) * δ = ε / (2 * (n : ℝ)) := by simp only [δ]; field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    have hden_le : 1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) ≤ 1 + (k : ℝ) * ε := by
      have : 0 ≤ (n : ℝ) * δ := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have : ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ) ≤ (k : ℝ) * (ε / 4) := by nlinarith
      nlinarith
    rw [lt_div_iff₀ hden_pos]
    have hε_bound : (4 * (k : ℝ) + 4) * ε ≤ η := by
      have hkpos : 0 < 4 * (k : ℝ) + 4 := by positivity
      have := (le_div_iff₀ hkpos).mp hεη
      nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkε_pos : 0 < (k : ℝ) * ε := by positivity
    by_cases h3 : 3 ≤ η
    · nlinarith only [h3, hden_pos, hε0, hε1, hnm2]
    · have hmul : (3 - η) * (1 + ((k - 1 : ℕ) : ℝ) * ((n : ℝ) * δ)) ≤
          (3 - η) * (1 + (k : ℝ) * ε) := by nlinarith only [h3, hden_le]
      nlinarith only [hmul, hε_bound, hε0, hη, hkε_pos, hnm2]

end AgentLocations

/-! ### Claim `claim:item-locations-insufficient` -/

section ItemLocations

private def itemLocPrivMatching (hn : 2 ≤ n) : Matching n where
  toFun i :=
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else if h1 : i.val = 1 then ⟨n - 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  invFun j :=
    if h0 : j.val = 0 then ⟨0, by omega⟩
    else if hlast : j.val = n - 1 then ⟨1, by omega⟩
    else ⟨j.val + 1, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
    · by_cases h1 : i.val = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceDIte, show n - 1 ≠ 0 by omega]
      · simp only [h0, h1, ↓reduceDIte, show i.val - 1 ≠ 0 by omega,
          show i.val - 1 ≠ n - 1 by omega]
        omega
  right_inv j := by
    apply Fin.ext
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
    · by_cases hlast : j.val = n - 1
      · simp only [hlast, show n - 1 ≠ 0 by omega, ↓reduceDIte, Nat.one_ne_zero]
      · simp only [h0, hlast, ↓reduceDIte, show j.val + 1 ≠ 0 by omega,
          show j.val + 1 ≠ 1 by omega]
        omega

private lemma itemLocPrivMatching_zero (hn : 2 ≤ n) {i : Fin n} (h0 : i.val = 0) :
    (itemLocPrivMatching hn i).val = 0 := by
  simp [itemLocPrivMatching, h0]

private lemma itemLocPrivMatching_one (hn : 2 ≤ n) {i : Fin n} (h1 : i.val = 1) :
    (itemLocPrivMatching hn i).val = n - 1 := by
  simp [itemLocPrivMatching, h1]

private lemma itemLocPrivMatching_ge_two (hn : 2 ≤ n) {i : Fin n}
    (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) :
    (itemLocPrivMatching hn i).val = i.val - 1 := by
  simp [itemLocPrivMatching, h0, h1]

private lemma itemLoc_injective {s0 s1 b0 bLast ε : ℝ} (hε0 : 0 < ε)
    (hs0 : s0 ≤ 5) (hs1 : s1 ≤ 5) (hb0 : b0 ≤ 5) (hbL : bLast ≤ 5)
    (h01 : s0 ≠ s1) (h0b0 : s0 ≠ b0) (h0bL : s0 ≠ bLast)
    (h1b0 : s1 ≠ b0) (h1bL : s1 ≠ bLast) (hb0L : b0 ≠ bLast) :
    Function.Injective (Sum.elim
      (fun i : Fin n ↦ if i.val = 0 then s0 else if i.val = 1 then s1
        else 10 + (i.val : ℝ) * ε + ε / 10)
      (fun j : Fin n ↦ if j.val = 0 then b0 else if j.val < n - 1 then
        10 + ((j.val + 1 : ℕ) : ℝ) * ε else bLast)) := by
  have hfillA : ∀ i : Fin n, 10 < 10 + (i.val : ℝ) * ε + ε / 10 := fun i ↦ by
    have : 0 ≤ (i.val : ℝ) * ε := by positivity
    linarith
  have hfillB : ∀ j : Fin n, 10 < 10 + ((j.val + 1 : ℕ) : ℝ) * ε := fun j ↦ by
    have : 0 < ((j.val + 1 : ℕ) : ℝ) * ε := by positivity
    linarith
  have hfillAB : ∀ i j : Fin n,
      10 + (i.val : ℝ) * ε + ε / 10 ≠ 10 + ((j.val + 1 : ℕ) : ℝ) * ε := by
    intro i j h
    have hdiv : (i.val : ℝ) - ((j.val + 1 : ℕ) : ℝ) = -(1 / 10 : ℝ) :=
      mul_right_cancel₀ hε0.ne' (by linarith)
    have h10 : (10 : ℝ) * (i.val : ℝ) - (10 : ℝ) * ((j.val + 1 : ℕ) : ℝ) = -1 := by linarith
    have hint : (10 * (i.val : ℤ) - 10 * ((j.val + 1 : ℕ) : ℤ) : ℤ) = -1 := by
      exact_mod_cast h10
    omega
  have hne : ∀ i j : Fin n,
      (if i.val = 0 then s0 else if i.val = 1 then s1 else 10 + (i.val : ℝ) * ε + ε / 10) ≠
      (if j.val = 0 then b0 else if j.val < n - 1 then 10 + ((j.val + 1 : ℕ) : ℝ) * ε
        else bLast) := by
    intro i j huv
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at huv
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at huv; exact h0b0 huv
      · by_cases hjlt : j.val < n - 1
        · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [hfillB j]
        · simp only [hj0, hjlt, ↓reduceIte] at huv; exact h0bL huv
    · by_cases hi1 : i.val = 1
      · simp only [hi1, Nat.one_ne_zero, ↓reduceIte] at huv
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at huv; exact h1b0 huv
        · by_cases hjlt : j.val < n - 1
          · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [hfillB j]
          · simp only [hj0, hjlt, ↓reduceIte] at huv; exact h1bL huv
      · simp only [hi0, hi1, ↓reduceIte] at huv
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at huv; linarith [hfillA i]
        · by_cases hjlt : j.val < n - 1
          · simp only [hj0, hjlt, ↓reduceIte] at huv; exact hfillAB i j huv
          · simp only [hj0, hjlt, ↓reduceIte] at huv; linarith [hfillA i]
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      congr 1; apply Fin.ext
      simp only [Sum.elim_inl] at huv
      by_cases hi0 : i.val = 0 <;> by_cases hi'0 : i'.val = 0
      · omega
      · simp only [hi0, hi'0, ↓reduceIte] at huv
        by_cases hi'1 : i'.val = 1
        · simp only [hi'1, ↓reduceIte] at huv; exact absurd huv h01
        · simp only [hi'1, ↓reduceIte] at huv; linarith [hfillA i']
      · simp only [hi0, hi'0, ↓reduceIte] at huv
        by_cases hi1 : i.val = 1
        · simp only [hi1, ↓reduceIte] at huv; exact absurd huv.symm h01
        · simp only [hi1, ↓reduceIte] at huv; linarith [hfillA i]
      · simp only [hi0, hi'0, ↓reduceIte] at huv
        by_cases hi1 : i.val = 1 <;> by_cases hi'1 : i'.val = 1
        · omega
        · simp only [hi1, hi'1, ↓reduceIte] at huv; linarith [hfillA i']
        · simp only [hi1, hi'1, ↓reduceIte] at huv; linarith [hfillA i]
        · simp only [hi1, hi'1, ↓reduceIte] at huv
          have : (i.val : ℝ) = (i'.val : ℝ) := mul_right_cancel₀ hε0.ne' (by linarith)
          exact_mod_cast this
    | inr j => exact absurd huv (hne i j)
  | inr j =>
    cases v with
    | inl i => exact absurd huv.symm (hne i j)
    | inr j' =>
      congr 1; apply Fin.ext
      simp only [Sum.elim_inr] at huv
      by_cases hj0 : j.val = 0 <;> by_cases hj'0 : j'.val = 0
      · omega
      · simp only [hj0, hj'0, ↓reduceIte] at huv
        by_cases hj'lt : j'.val < n - 1
        · simp only [hj'lt, ↓reduceIte] at huv; linarith [hfillB j']
        · simp only [hj'lt, ↓reduceIte] at huv; exact absurd huv hb0L
      · simp only [hj0, hj'0, ↓reduceIte] at huv
        by_cases hjlt : j.val < n - 1
        · simp only [hjlt, ↓reduceIte] at huv; linarith [hfillB j]
        · simp only [hjlt, ↓reduceIte] at huv; exact absurd huv.symm hb0L
      · simp only [hj0, hj'0, ↓reduceIte] at huv
        by_cases hjlt : j.val < n - 1 <;> by_cases hj'lt : j'.val < n - 1
        · simp only [hjlt, hj'lt, ↓reduceIte] at huv
          have : ((j.val + 1 : ℕ) : ℝ) = ((j'.val + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ hε0.ne' (by linarith)
          have : j.val + 1 = j'.val + 1 := by exact_mod_cast this
          omega
        · simp only [hjlt, hj'lt, ↓reduceIte] at huv; linarith [hfillB j]
        · simp only [hjlt, hj'lt, ↓reduceIte] at huv; linarith [hfillB j']
        · omega

private lemma itemLoc_spec_order {x y b0 bLast ε : ℝ} (hε0 : 0 < ε)
    (hx5 : x ≤ 5) (hy5 : y ≤ 5)
    (hx0L : |x - b0| < |x - bLast|) (hxL10 : |x - bLast| < 10 - x)
    (hy0L : |y - b0| < |y - bLast|) (hyL10 : |y - bLast| < 10 - y)
    {b c : Fin n} (hne : b ≠ c) :
    let bPos : Fin n → ℝ := fun j ↦
      if j.val = 0 then b0
      else if j.val < n - 1 then 10 + ((j.val + 1 : ℕ) : ℝ) * ε
      else bLast
    |x - bPos b| ≤ |x - bPos c| → |y - bPos b| ≤ |y - bPos c| := by
  intro bPos hle
  have hfill : ∀ j : Fin n, j.val ≠ 0 → j.val < n - 1 → 10 < bPos j := by
    intro j hj0 hjlt
    simp only [bPos, hj0, hjlt, ↓reduceIte]
    have : 0 < ((j.val + 1 : ℕ) : ℝ) * ε := by positivity
    linarith
  have hfill_dist : ∀ (z : ℝ) (j : Fin n), z ≤ 5 → j.val ≠ 0 → j.val < n - 1 →
      |z - bPos j| = bPos j - z ∧ 10 - z < |z - bPos j| := by
    intro z j hz hj0 hjlt
    have hgt := hfill j hj0 hjlt
    have heq : |z - bPos j| = bPos j - z := by rw [abs_of_nonpos (by linarith)]; ring
    exact ⟨heq, by linarith⟩
  by_cases hb0 : b.val = 0 <;> by_cases hc0 : c.val = 0
  · exact absurd (Fin.ext (by omega)) hne
  · by_cases hclt : c.val < n - 1
    · have hcy := (hfill_dist y c hy5 hc0 hclt).2
      simp only [bPos, hb0, ↓reduceIte]; linarith
    · simp only [bPos, hb0, hc0, hclt, ↓reduceIte]; linarith
  · by_cases hblt : b.val < n - 1
    · have hbx := (hfill_dist x b hx5 hb0 hblt).2
      simp only [bPos, hc0, ↓reduceIte] at hle; linarith
    · simp only [bPos, hb0, hc0, hblt, ↓reduceIte] at hle; linarith
  · by_cases hblt : b.val < n - 1 <;> by_cases hclt : c.val < n - 1
    · have hbx := (hfill_dist x b hx5 hb0 hblt).1
      have hcx := (hfill_dist x c hx5 hc0 hclt).1
      have hby := (hfill_dist y b hy5 hb0 hblt).1
      have hcy := (hfill_dist y c hy5 hc0 hclt).1
      linarith
    · have hbx := (hfill_dist x b hx5 hb0 hblt).2
      simp only [bPos, hc0, hclt, ↓reduceIte] at hle; linarith
    · have hcy := (hfill_dist y c hy5 hc0 hclt).2
      simp only [bPos, hb0, hblt, ↓reduceIte]; linarith
    · exact absurd (Fin.ext (by omega)) hne

private lemma itemLoc_k1_bound (hn : 2 ≤ n) (F : Profile n → (Fin n → ℝ) → Matching n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ENNReal.ofReal (3 / (1 + ε)) ≤ itemLocConsistency F 1 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let bPos : Fin n → ℝ := fun j ↦
    if j.val = 0 then 1 + ε
    else if j.val < n - 1 then 10 + ((j.val + 1 : ℕ) : ℝ) * ε
    else 3
  let aPos01 : Fin n → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = 1 then 2 else 10 + (i.val : ℝ) * ε + ε / 10
  let aPos10 : Fin n → ℝ := fun i ↦
    if i.val = 0 then 2 else if i.val = 1 then 0 else 10 + (i.val : ℝ) * ε + ε / 10
  let d01 : LineMetric n := ⟨aPos01, bPos, itemLoc_injective hε0 (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by norm_num) (by linarith)⟩
  let d10 : LineMetric n := ⟨aPos10, bPos, itemLoc_injective hε0 (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by norm_num) (by linarith)⟩
  let σ : Profile n := inducedProfile d01
  have hd01_cons : d01.Consistent σ := consistent_inducedProfile d01
  have hd10_cons : d10.Consistent σ := by
    apply consistent_inducedProfile_of_order
    intro a b c hne hle
    simp only [LineMetric.dist_eq_abs_sub, d01, d10, aPos01, aPos10] at hle ⊢
    have h0b0 : |(0 : ℝ) - (1 + ε)| = 1 + ε := by rw [abs_of_nonpos (by linarith)]; ring
    have h0bL : |(0 : ℝ) - 3| = 3 := by norm_num
    have h2b0 : |(2 : ℝ) - (1 + ε)| = 1 - ε := by rw [abs_of_nonneg (by linarith)]; ring
    have h2bL : |(2 : ℝ) - 3| = 1 := by norm_num
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte] at hle ⊢
      exact itemLoc_spec_order hε0 (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by linarith) (by linarith) hne hle
    · by_cases ha1 : a.val = 1
      · simp only [ha1, Nat.one_ne_zero, ↓reduceIte] at hle ⊢
        exact itemLoc_spec_order hε0 (by norm_num) (by norm_num)
          (by linarith) (by linarith) (by linarith) (by linarith) hne hle
      · simp only [ha0, ha1, ↓reduceIte] at hle ⊢
        exact hle
  let Mpriv01 : Matching n := itemLocPrivMatching hn
  let Mpriv10 : Matching n := (Equiv.swap a0 a1).trans Mpriv01
  have hopt_bound : ∀ (d : LineMetric n) (Mpriv : Matching n),
      (∀ i : Fin n, d.dist i (Mpriv i) ≤ 1 + ε) → optTopKCost d 1 ≤ 1 + ε := by
    intro d Mpriv hbound
    refine (optTopKCost_le Mpriv d 1).trans ?_
    rw [topKCost_le_iff _ _ (by omega)]
    intro S hS; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS; simpa using hbound a
  have hopt01 : optTopKCost d01 1 ≤ 1 + ε := by
    apply hopt_bound d01 Mpriv01; intro i
    simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos]
    by_cases h0 : i.val = 0
    · have hM : (Mpriv01 i).val = 0 := itemLocPrivMatching_zero hn h0
      simp only [h0, hM, ↓reduceIte]; rw [abs_of_nonpos (by linarith)]; linarith
    · by_cases h1 : i.val = 1
      · have hM : (Mpriv01 i).val = n - 1 := itemLocPrivMatching_one hn h1
        simp only [h1, Nat.one_ne_zero, hM, show n - 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte]
        norm_num; linarith
      · have hM : (Mpriv01 i).val = i.val - 1 := itemLocPrivMatching_ge_two hn h0 h1
        have hcast : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
          exact_mod_cast (by omega : i.val - 1 + 1 = i.val)
        simp only [h0, h1, hM, show i.val - 1 ≠ 0 by omega, show i.val - 1 < n - 1 by omega,
          ↓reduceIte, hcast]
        rw [abs_of_nonneg (by linarith)]; linarith
  have hopt10 : optTopKCost d10 1 ≤ 1 + ε := by
    apply hopt_bound d10 Mpriv10; intro i
    simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, Mpriv10, Equiv.trans_apply]
    by_cases h0 : i.val = 0
    · have hi : i = a0 := Fin.ext h0; subst hi
      have hM : (Mpriv01 a1).val = n - 1 := itemLocPrivMatching_one hn rfl
      simp only [Equiv.swap_apply_left, hM, show n - 1 ≠ 0 by omega, lt_irrefl, a0, ↓reduceIte]
      norm_num; linarith
    · by_cases h1 : i.val = 1
      · have hi : i = a1 := Fin.ext h1; subst hi
        have hM : (Mpriv01 a0).val = 0 := itemLocPrivMatching_zero hn rfl
        simp only [Equiv.swap_apply_right, hM, a1, Nat.one_ne_zero, ↓reduceIte]
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h0 (congrArg Fin.val h))
          (fun h ↦ h1 (congrArg Fin.val h))]
        have hM : (Mpriv01 i).val = i.val - 1 := itemLocPrivMatching_ge_two hn h0 h1
        have hcast : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
          exact_mod_cast (by omega : i.val - 1 + 1 = i.val)
        simp only [h0, h1, hM, show i.val - 1 ≠ 0 by omega, show i.val - 1 < n - 1 by omega,
          ↓reduceIte, hcast]
        rw [abs_of_nonneg (by linarith)]; linarith
  let M := F σ bPos
  let recAgent := M.symm last
  have hMrec : M recAgent = last := by simp [recAgent]
  have finish : ∀ (d : LineMetric n), d.Consistent σ → d.itemPos = bPos →
      optTopKCost d 1 ≤ 1 + ε → 3 ≤ topKCost M d 1 →
      ENNReal.ofReal (3 / (1 + ε)) ≤ itemLocConsistency F 1 := by
    intro d hd hpos hopt hcost
    have hmul : (3 / (1 + ε)) * optTopKCost d 1 ≤ topKCost M d 1 := by
      have hdiv_nn : 0 ≤ 3 / (1 + ε) := by positivity
      calc
        (3 / (1 + ε)) * optTopKCost d 1 ≤ (3 / (1 + ε)) * (1 + ε) :=
          mul_le_mul_of_nonneg_left hopt hdiv_nn
        _ = 3 := div_mul_cancel₀ 3 (by linarith)
        _ ≤ topKCost M d 1 := hcost
    exact (le_distortion_of_mul le_rfl (by omega) hmul).trans
      (by simpa [M, hpos] using distortion_le_itemLocConsistency (F := F) hd 1)
  by_cases h0 : recAgent = a0
  · apply finish d01 hd01_cons rfl hopt01
    refine le_trans ?_ (sum_le_topKCost_one M d01 a0)
    rw [← h0, hMrec]
    simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos, h0, a0, last,
      show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
    norm_num
  · by_cases h1 : recAgent = a1
    · apply finish d10 hd10_cons rfl hopt10
      refine le_trans ?_ (sum_le_topKCost_one M d10 a1)
      rw [← h1, hMrec]
      simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, h1, a1, last, show (1 : ℕ) ≠
        0 by omega,
        show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
      norm_num
    · apply finish d10 hd10_cons rfl hopt10
      refine le_trans ?_ (sum_le_topKCost_one M d10 recAgent)
      rw [hMrec]
      have hr0 : recAgent.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hr1 : recAgent.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
      simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, hr0, hr1, last, show n - 1 ≠
        0 by omega,
        show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
      have hnn : 0 ≤ (recAgent.val : ℝ) * ε := by positivity
      rw [abs_of_nonneg (by linarith)]; linarith

private lemma itemLoc_kge2_bound (hn : 2 ≤ n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (F : Profile n → (Fin n → ℝ) → Matching n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ENNReal.ofReal ((3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε)) ≤ itemLocConsistency F k := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have ha01_ne : a0 ≠ a1 := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let bPos : Fin n → ℝ := fun j ↦
    if j.val = 0 then ε
    else if j.val < n - 1 then 10 + ((j.val + 1 : ℕ) : ℝ) * ε
    else 2
  let aPos01 : Fin n → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = 1 then 1 else 10 + (i.val : ℝ) * ε + ε / 10
  let aPos10 : Fin n → ℝ := fun i ↦
    if i.val = 0 then 1 else if i.val = 1 then 0 else 10 + (i.val : ℝ) * ε + ε / 10
  let d01 : LineMetric n := ⟨aPos01, bPos, itemLoc_injective hε0 (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by norm_num) (by linarith)⟩
  let d10 : LineMetric n := ⟨aPos10, bPos, itemLoc_injective hε0 (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (by norm_num) (by linarith)⟩
  let σ : Profile n := inducedProfile d01
  have hd01_cons : d01.Consistent σ := consistent_inducedProfile d01
  have hd10_cons : d10.Consistent σ := by
    apply consistent_inducedProfile_of_order
    intro a b c hne hle
    simp only [LineMetric.dist_eq_abs_sub, d01, d10, aPos01, aPos10] at hle ⊢
    have h0b0 : |(0 : ℝ) - ε| = ε := by rw [abs_of_nonpos (by linarith)]; ring
    have h0bL : |(0 : ℝ) - 2| = 2 := by norm_num
    have h1b0 : |(1 : ℝ) - ε| = 1 - ε := by rw [abs_of_nonneg (by linarith)]
    have h1bL : |(1 : ℝ) - 2| = 1 := by norm_num
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte] at hle ⊢
      exact itemLoc_spec_order hε0 (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by linarith) (by linarith) hne hle
    · by_cases ha1 : a.val = 1
      · simp only [ha1, Nat.one_ne_zero, ↓reduceIte] at hle ⊢
        exact itemLoc_spec_order hε0 (by norm_num) (by norm_num)
          (by linarith) (by linarith) (by linarith) (by linarith) hne hle
      · simp only [ha0, ha1, ↓reduceIte] at hle ⊢
        exact hle
  let Mpriv01 : Matching n := itemLocPrivMatching hn
  let Mpriv10 : Matching n := (Equiv.swap a0 a1).trans Mpriv01
  have hopt01 : optTopKCost d01 k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ε := by
    refine (optTopKCost_le Mpriv01 d01 k).trans ?_
    refine topKCost_le_bound_one_special Mpriv01 d01 (by omega) hkn a1 ?_ ?_ (by linarith)
    · have hM : (Mpriv01 a1).val = n - 1 := itemLocPrivMatching_one hn rfl
      simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos, hM, a1, Nat.one_ne_zero,
        show n - 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte]
      norm_num
    · intro i hi
      have hi1 : i.val ≠ 1 := fun h ↦ hi (Fin.ext h)
      by_cases h0 : i.val = 0
      · have hM : (Mpriv01 i).val = 0 := itemLocPrivMatching_zero hn h0
        simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos, h0, hM, ↓reduceIte]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hM : (Mpriv01 i).val = i.val - 1 := itemLocPrivMatching_ge_two hn h0 hi1
        have hcast : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
          exact_mod_cast (by omega : i.val - 1 + 1 = i.val)
        simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos, h0, hi1, hM, show i.val - 1 ≠
          0 by omega,
          show i.val - 1 < n - 1 by omega, ↓reduceIte, hcast]
        rw [abs_of_nonneg (by linarith)]; linarith
  have hopt10 : optTopKCost d10 k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ε := by
    refine (optTopKCost_le Mpriv10 d10 k).trans ?_
    refine topKCost_le_bound_one_special Mpriv10 d10 (by omega) hkn a0 ?_ ?_ (by linarith)
    · have hM : (Mpriv01 a1).val = n - 1 := itemLocPrivMatching_one hn rfl
      simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, Mpriv10, Equiv.trans_apply,
        Equiv.swap_apply_left, hM, a0, show n - 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte]
      norm_num
    · intro i hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      by_cases h1 : i = a1
      · subst h1
        have hM : (Mpriv01 a0).val = 0 := itemLocPrivMatching_zero hn rfl
        simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, Mpriv10, Equiv.trans_apply,
          Equiv.swap_apply_right, hM, a1, Nat.one_ne_zero, ↓reduceIte]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hi1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hfix : Mpriv10 i = Mpriv01 i := by
          simp [Mpriv10, Equiv.swap_apply_of_ne_of_ne hi h1]
        have hM : (Mpriv01 i).val = i.val - 1 := itemLocPrivMatching_ge_two hn hi0 hi1
        have hcast : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
          exact_mod_cast (by omega : i.val - 1 + 1 = i.val)
        simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, hfix, hi0, hi1, hM,
          show i.val - 1 ≠ 0 by omega, show i.val - 1 < n - 1 by omega, ↓reduceIte, hcast]
        rw [abs_of_nonneg (by linarith)]; linarith
  let M := F σ bPos
  let recAgent := M.symm last
  have hMrec : M recAgent = last := by simp [recAgent]
  have hden_pos : 0 < 1 + ((k - 1 : ℕ) : ℝ) * ε := by positivity
  have finish : ∀ (d : LineMetric n), d.Consistent σ → d.itemPos = bPos →
      optTopKCost d k ≤ 1 + ((k - 1 : ℕ) : ℝ) * ε → 3 - ε ≤ topKCost M d k →
      ENNReal.ofReal ((3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε)) ≤ itemLocConsistency F k := by
    intro d hd hpos hopt hcost
    have hmul : ((3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε)) * optTopKCost d k ≤ topKCost M d k := by
      have hdiv_nn : 0 ≤ (3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε) :=
        div_nonneg (by linarith) hden_pos.le
      calc
        ((3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε)) * optTopKCost d k
          ≤ ((3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε)) * (1 + ((k - 1 : ℕ) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hopt hdiv_nn
        _ = 3 - ε := div_mul_cancel₀ _ hden_pos.ne'
        _ ≤ topKCost M d k := hcost
    exact (le_distortion_of_mul (by omega) hkn hmul).trans
      (by simpa [M, hpos] using distortion_le_itemLocConsistency (F := F) hd k)
  have hdist_from_one : ∀ b : Fin n, b ≠ last → 1 - ε ≤ |1 - bPos b| := by
    intro b hb
    have hlt : b.val < n - 1 := by
      have : b.val ≠ n - 1 := fun h ↦ hb (Fin.ext h)
      omega
    simp only [bPos]
    by_cases h0 : b.val = 0
    · simp only [h0, ↓reduceIte]; rw [abs_of_nonneg (by linarith)]
    · simp only [h0, hlt, ↓reduceIte]
      have hnn : 0 ≤ ((b.val + 1 : ℕ) : ℝ) * ε := by positivity
      rw [abs_of_nonpos (by linarith)]; linarith
  by_cases h0 : recAgent = a0
  · apply finish d01 hd01_cons rfl hopt01
    have hd0 : d01.dist a0 (M a0) = 2 := by
      rw [← h0, hMrec]
      simp only [LineMetric.dist_eq_abs_sub, d01, aPos01, bPos, h0, a0, last,
        show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
      norm_num
    have hd1 : 1 - ε ≤ d01.dist a1 (M a1) := by
      have hne_last : M a1 ≠ last := fun h ↦
        ha01_ne.symm (M.injective (by rw [h, ← h0, hMrec]))
      simpa [LineMetric.dist_eq_abs_sub, d01, aPos01, a1] using hdist_from_one (M a1) hne_last
    linarith [pair_le_topKCost M d01 hk2 hkn ha01_ne]
  · by_cases h1 : recAgent = a1
    · apply finish d10 hd10_cons rfl hopt10
      have hd1 : d10.dist a1 (M a1) = 2 := by
        rw [← h1, hMrec]
        simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, h1, a1, last, show (1 : ℕ) ≠
          0 by omega,
          show n - 1 ≠ 0 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
        norm_num
      have hd0 : 1 - ε ≤ d10.dist a0 (M a0) := by
        have hne_last : M a0 ≠ last := fun h ↦
          ha01_ne (M.injective (by rw [h, ← h1, hMrec]))
        simpa [LineMetric.dist_eq_abs_sub, d10, aPos10, a0] using hdist_from_one (M a0) hne_last
      linarith [pair_le_topKCost M d10 hk2 hkn ha01_ne]
    · apply finish d10 hd10_cons rfl hopt10
      have hne_other : recAgent ≠ a0 := h0
      have hr0 : recAgent.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hr1 : recAgent.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
      have hdrec : 3 - ε ≤ d10.dist recAgent (M recAgent) := by
        rw [hMrec]
        simp only [LineMetric.dist_eq_abs_sub, d10, aPos10, bPos, hr0, hr1, last, show n - 1 ≠
          0 by omega,
          show ¬ (n - 1 < n - 1) by omega, ↓reduceIte]
        have hnn : 0 ≤ (recAgent.val : ℝ) * ε := by positivity
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith [pair_le_topKCost M d10 hk2 hkn hne_other, d10.dist_nonneg a0 (M a0)]

/-- **Claim (`claim:item-locations-insufficient`)**:
For every `n ≥ 2`, every `k ∈ {1, ..., n}`, and every deterministic mechanism `F` augmented with
the exact locations of the items, `consistency_k^{P̂}(F) ≥ 3`. -/
theorem item_locations_consistency_ge_three (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (F : Profile n → (Fin n → ℝ) → Matching n) :
    (3 : ℝ≥0∞) ≤ itemLocConsistency F k := by
  apply three_le_of_forall_near_three
  intro η hη
  by_cases hk : k = 1
  · subst hk
    let ε : ℝ := min (1 / 20) (η / 4)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 10 := by
      have : ε ≤ 1 / 20 := min_le_left _ _
      linarith
    have hεη : ε ≤ η / 4 := min_le_right _ _
    refine ⟨3 / (1 + ε), ?_, itemLoc_k1_bound hn F hε0 hε1⟩
    rw [lt_div_iff₀ (by linarith)]
    by_cases h3 : 3 ≤ η <;> nlinarith
  · have hk2 : 2 ≤ k := by omega
    let ε : ℝ := min (1 / 20) (η / (4 * (k : ℝ) + 4))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 10 := by
      have : ε ≤ 1 / 20 := min_le_left _ _
      linarith
    have hεη : ε ≤ η / (4 * (k : ℝ) + 4) := min_le_right _ _
    refine ⟨(3 - ε) / (1 + ((k - 1 : ℕ) : ℝ) * ε), ?_,
      itemLoc_kge2_bound hn hk2 hkn F hε0 hε1⟩
    have hden_pos : 0 < 1 + ((k - 1 : ℕ) : ℝ) * ε := by positivity
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    have hε_bound : (4 * (k : ℝ) + 4) * ε ≤ η := by
      have hkpos : 0 < 4 * (k : ℝ) + 4 := by positivity
      have := (le_div_iff₀ hkpos).mp hεη
      nlinarith
    rw [lt_div_iff₀ hden_pos]
    have hkε_pos : 0 < (k : ℝ) * ε := by positivity
    by_cases h3 : 3 ≤ η
    · nlinarith only [h3, hden_pos, hε0, hε1]
    · have hden_le : 1 + ((k - 1 : ℕ) : ℝ) * ε ≤ 1 + (k : ℝ) * ε := by
        nlinarith only [hkm1_le, hε0]
      have hmul : (3 - η) * (1 + ((k - 1 : ℕ) : ℝ) * ε) ≤ (3 - η) * (1 + (k : ℝ) * ε) := by
        nlinarith only [h3, hden_le]
      nlinarith only [hmul, hε_bound, hε0, hη, hkε_pos]

end ItemLocations

/-! ### Robustness lower bound for matching-prediction mechanisms -/

/-- Every deterministic learning-augmented mechanism `F` taking a predicted matching satisfies
`robustness_k(F) ≥ 3` for every `k ∈ {1, ..., n}` (fixing `M̂ = Equiv.refl (Fin n)` yields a
prediction-free ordinal mechanism, bounded below by `agent_locations_consistency_ge_three`). -/
theorem robustness_ge_three (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (F : Profile n → Matching n → Matching n) :
    (3 : ℝ≥0∞) ≤ robustness F k := by
  let G : Profile n → (Fin n → ℝ) → Matching n := fun σ _ ↦ F σ (Equiv.refl (Fin n))
  refine (agent_locations_consistency_ge_three hn hk1 hkn G).trans ?_
  unfold agentLocConsistency predConsistency
  refine iSup_le fun σ ↦ iSup_le fun p ↦ iSup_le fun d ↦ iSup_le fun ⟨hd, _⟩ ↦ ?_
  exact distortion_le_robustness (F := F) (Mhat := Equiv.refl (Fin n)) hd k

end Papers.arxiv_2607_09038
