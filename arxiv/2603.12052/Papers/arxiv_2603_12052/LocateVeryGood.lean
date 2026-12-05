module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.LocateGoodCluster
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Part 2): High-Probability Guarantee (`lem:very-good`)

This file proves **Lemma `lem:very-good`** (`locate_good_cluster_very_good`) from Section 4.2
and Appendix A.2 of Lolck, Thorup, and Yan (`arXiv:2603.12052`): Algorithm 4 (`alg:atom-finding`)
misses an `ε²`-good-on-average cluster with probability at most `1 / n^3`, established via the
exact supermartingale charging invariant (`GoodInv` + `superMart`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section TraceAndCleanHelpers

variable {V : Type*} [DecidableEq V]

private theorem pmf_sum_toReal_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), htsum, ENNReal.toReal_one]

private theorem pmf_bool_sum_one (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := pmf_sum_toReal_one p
  rwa [Fintype.sum_bool] at h

private def VertexDeletionTrace.appendOne (tr : VertexDeletionTrace V) (x : V)
    (hx : x ∈ tr.active tr.len) : VertexDeletionTrace V where
  len := tr.len + 1
  active t := if t ≤ tr.len then tr.active t else (tr.active tr.len).erase x
  deleted t := if t < tr.len then tr.deleted t else x
  deleted_mem t ht := by
    by_cases hlt : t < tr.len
    · have hle : t ≤ tr.len := le_of_lt hlt
      simp only [hlt, hle, ↓reduceIte]
      exact tr.deleted_mem t hlt
    · have heq : t = tr.len := by omega
      subst heq
      simp only [lt_irrefl, ↓reduceIte, le_refl]
      exact hx
  step_eq t ht := by
    by_cases hlt : t < tr.len
    · have hle : t ≤ tr.len := le_of_lt hlt
      have hle1 : t + 1 ≤ tr.len := by omega
      simp only [hlt, hle, hle1, ↓reduceIte]
      exact tr.step_eq t hlt
    · have heq : t = tr.len := by omega
      subst heq
      have hnot : ¬ tr.len + 1 ≤ tr.len := by omega
      simp only [lt_irrefl, hnot, le_refl, ↓reduceIte]

private def VertexDeletionTrace.appendList :
    (tr : VertexDeletionTrace V) → (l : List V) → l.Nodup →
      (∀ u ∈ l, u ∈ tr.active tr.len) → VertexDeletionTrace V
  | tr, [], _, _ => tr
  | tr, u :: us, hnd, hmem =>
      let hnd' := List.nodup_cons.mp hnd
      let hu : u ∈ tr.active tr.len := hmem u (List.mem_cons_self ..)
      let tr₁ := tr.appendOne u hu
      have hmem' : ∀ w ∈ us, w ∈ tr₁.active tr₁.len := by
        intro w hw
        have hnot : ¬ tr.len + 1 ≤ tr.len := by omega
        change w ∈ if tr.len + 1 ≤ tr.len then tr.active (tr.len + 1)
          else (tr.active tr.len).erase u
        simp only [hnot, ↓reduceIte, Finset.mem_erase]
        exact ⟨fun hwu ↦ hnd'.1 (hwu ▸ hw), hmem w (List.mem_cons_of_mem _ hw)⟩
      tr₁.appendList us hnd'.2 hmem'

private theorem VertexDeletionTrace.appendList_len :
    ∀ (tr : VertexDeletionTrace V) (l : List V) (hnd : l.Nodup)
      (hmem : ∀ u ∈ l, u ∈ tr.active tr.len),
      (tr.appendList l hnd hmem).len = tr.len + l.length
  | _, [], _, _ => rfl
  | tr, u :: us, hnd, hmem => by
      simp only [VertexDeletionTrace.appendList, List.length_cons]
      rw [VertexDeletionTrace.appendList_len]
      change tr.len + 1 + us.length = tr.len + (us.length + 1)
      omega

private theorem VertexDeletionTrace.appendList_active_le :
    ∀ (tr : VertexDeletionTrace V) (l : List V) (hnd : l.Nodup)
      (hmem : ∀ u ∈ l, u ∈ tr.active tr.len) {t : ℕ}, t ≤ tr.len →
      (tr.appendList l hnd hmem).active t = tr.active t
  | _, [], _, _, _, _ => rfl
  | tr, u :: us, hnd, hmem, t, ht => by
      simp only [VertexDeletionTrace.appendList]
      have ht' : t ≤ (tr.appendOne u (hmem u (List.mem_cons_self ..))).len := by
        change t ≤ tr.len + 1; omega
      rw [VertexDeletionTrace.appendList_active_le _ _ _ _ ht']
      change (if t ≤ tr.len then tr.active t else _) = tr.active t
      simp [ht]

private theorem VertexDeletionTrace.appendList_active_end :
    ∀ (tr : VertexDeletionTrace V) (l : List V) (hnd : l.Nodup)
      (hmem : ∀ u ∈ l, u ∈ tr.active tr.len),
      (tr.appendList l hnd hmem).active (tr.appendList l hnd hmem).len =
        tr.active tr.len \ l.toFinset
  | tr, [], _, _ => by simp [VertexDeletionTrace.appendList]
  | tr, u :: us, hnd, hmem => by
      simp only [VertexDeletionTrace.appendList]
      rw [VertexDeletionTrace.appendList_active_end]
      have h1 : (tr.appendOne u (hmem u (List.mem_cons_self ..))).active
          (tr.appendOne u (hmem u (List.mem_cons_self ..))).len =
          (tr.active tr.len).erase u := by
        change (if tr.len + 1 ≤ tr.len then _ else _) = _
        have hnot : ¬ tr.len + 1 ≤ tr.len := by omega
        simp [hnot]
      rw [h1]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto

private noncomputable def VertexDeletionTrace.appendCluster (tr : VertexDeletionTrace V)
    {C : Finset V} (hC : C ⊆ tr.active tr.len) : VertexDeletionTrace V :=
  tr.appendList C.toList (Finset.nodup_toList C) fun _ hu ↦ hC (Finset.mem_toList.mp hu)

private theorem VertexDeletionTrace.appendCluster_len_ge (tr : VertexDeletionTrace V)
    {C : Finset V} (hC : C ⊆ tr.active tr.len) :
    tr.len ≤ (tr.appendCluster hC).len := by
  unfold VertexDeletionTrace.appendCluster
  rw [VertexDeletionTrace.appendList_len]
  omega

private theorem VertexDeletionTrace.appendCluster_active_le (tr : VertexDeletionTrace V)
    {C : Finset V} (hC : C ⊆ tr.active tr.len) {t : ℕ} (ht : t ≤ tr.len) :
    (tr.appendCluster hC).active t = tr.active t :=
  VertexDeletionTrace.appendList_active_le tr _ _ _ ht

private theorem VertexDeletionTrace.appendCluster_active_end (tr : VertexDeletionTrace V)
    {C : Finset V} (hC : C ⊆ tr.active tr.len) :
    (tr.appendCluster hC).active (tr.appendCluster hC).len = tr.active tr.len \ C := by
  unfold VertexDeletionTrace.appendCluster
  rw [VertexDeletionTrace.appendList_active_end, Finset.toList_toFinset]

private theorem cleanOn_mono_mem_self (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α₁ α₂ β₁ β₂ : ℝ} (hα2 : 0 ≤ α₂) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    {v : V} (hv : v ∈ S)
    (hne : (cleanOn G S α₁ β₁ (closedNeighborOn G S v)).Nonempty) :
    (cleanOn G S α₂ β₂ (closedNeighborOn G S v)).Nonempty ∧
      v ∈ cleanOn G S α₂ β₂ (closedNeighborOn G S v) := by
  obtain ⟨K, hKsub, hKne, hKprop, hKcard⟩ := cleanOn_nonempty_iff.mp hne
  have hne2 : (cleanOn G S α₂ β₂ (closedNeighborOn G S v)).Nonempty := by
    rw [cleanOn_nonempty_iff]
    refine ⟨K, hKsub, hKne, fun u hu ↦ (hKprop u hu).trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
    · exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hKcard
  refine ⟨hne2, ?_⟩
  obtain ⟨inst, hK2_eq, _⟩ := cleanOn_eq_filter_of_nonempty hne2
  rw [hK2_eq]
  refine (@Finset.mem_filter V _ inst _ v).mpr ⟨mem_closedNeighborOn_self hv, ?_⟩
  simp only [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hα2 (Nat.cast_nonneg _)

private theorem isGoodVertexOn_of_deg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {v : V} (hv : v ∈ S)
    (hd : closedDegreeOn G S v = 1) :
    IsGoodVertexOn G S α β v := by
  rw [isGoodVertexOn_iff, cleanOn_nonempty_iff]
  refine ⟨{v}, Finset.singleton_subset_iff.mpr (mem_closedNeighborOn_self hv),
    Finset.singleton_nonempty v, fun u hu ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hu, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    simp only [Nat.cast_zero]; exact mul_nonneg hα (Nat.cast_nonneg _)
  · have hcard : #(closedNeighborOn G S v) = 1 := by rw [← closedDegreeOn_eq_card]; exact hd
    rw [hcard, Finset.card_singleton]; simp only [Nat.cast_one, mul_one]; linarith

end TraceAndCleanHelpers

section VeryGoodProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def errFactor (d : ℕ) : ℝ :=
  if d ≤ 1 then 0 else 1 / (d : ℝ) ^ 2

private noncomputable def superMart (n : ℕ) (f : ℝ) : ℝ :=
  if f ≤ 1 / (n : ℝ) ^ 4 then 1 else (1 / (n : ℝ) ^ 4) / f

private theorem errFactor_nonneg (d : ℕ) : 0 ≤ errFactor d := by
  unfold errFactor; split_ifs <;> positivity

private theorem errFactor_le_one (d : ℕ) : errFactor d ≤ 1 := by
  unfold errFactor
  split_ifs with h
  · norm_num
  · have hpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith

private theorem superMart_nonneg {n : ℕ} {f : ℝ} (hf : 0 ≤ f) : 0 ≤ superMart n f := by
  unfold superMart
  split_ifs with h
  · norm_num
  · exact div_nonneg (by positivity) hf

private theorem superMart_le_one {n : ℕ} {f : ℝ} : superMart n f ≤ 1 := by
  unfold superMart
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hfpos : 0 < f := lt_of_le_of_lt (by positivity) h
    exact (div_le_one hfpos).mpr h.le

private theorem superMart_step_le {n d : ℕ} {p_false f : ℝ}
    (hp0 : 0 ≤ p_false) (hp1 : p_false ≤ 1) (hp_err : p_false ≤ errFactor d) :
    p_false * superMart n (f * errFactor d) ≤ superMart n f := by
  set x : ℝ := 1 / (n : ℝ) ^ 4
  have hx0 : 0 ≤ x := by positivity
  by_cases hfx : f ≤ x
  · have hsm : superMart n f = 1 := by unfold superMart; simp only [x, hfx, ↓reduceIte]
    rw [hsm]
    have h1 : superMart n (f * errFactor d) ≤ 1 := superMart_le_one
    nlinarith
  · push Not at hfx
    have hfpos : 0 < f := lt_of_le_of_lt hx0 hfx
    have hsm : superMart n f = x / f := by
      unfold superMart; simp only [x, not_le.mpr hfx, ↓reduceIte]
    rw [hsm]
    by_cases hd1 : d ≤ 1
    · have herr : errFactor d = 0 := by unfold errFactor; simp [hd1]
      have hpz : p_false = 0 := le_antisymm (herr ▸ hp_err) hp0
      rw [hpz, zero_mul]; positivity
    · have herr_pos : 0 < errFactor d := by
        unfold errFactor; simp only [hd1, ↓reduceIte]
        have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      unfold superMart
      by_cases hfe : f * errFactor d ≤ x
      · simp only [x, hfe, ↓reduceIte, mul_one]
        have hle : errFactor d ≤ x / f := by rw [le_div_iff₀ hfpos]; linarith
        exact hp_err.trans hle
      · simp only [x, hfe, ↓reduceIte]
        have hprod_pos : 0 < f * errFactor d := mul_pos hfpos herr_pos
        have h1 : p_false * (x / (f * errFactor d)) ≤ errFactor d * (x / (f * errFactor d)) :=
          mul_le_mul_of_nonneg_right hp_err (div_nonneg hx0 hprod_pos.le)
        have h2 : errFactor d * (x / (f * errFactor d)) = x / f := by
          have hne : errFactor d ≠ 0 := ne_of_gt herr_pos
          field_simp [hne]
        linarith

private theorem mul_le_pow_sub_pred {f x : ℝ} {a b : ℕ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : f ≤ x ^ (a - b)) :
    f * x ≤ x ^ (a - (b - 1)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp only [Nat.zero_sub, Nat.sub_zero] at h ⊢
    exact (mul_le_mul_of_nonneg_left hx1 hf0).trans (by rw [mul_one]; exact h)
  · by_cases hle : a ≤ b
    · by_cases heq : a = b
      · subst heq
        have hsub : a - (a - 1) = 1 := by omega
        rw [hsub, pow_one]
        exact (mul_le_mul_of_nonneg_right hf1 hx0).trans (by rw [one_mul])
      · have hsub : a - (b - 1) = 0 := by omega
        rw [hsub, pow_zero]
        exact (mul_le_mul_of_nonneg_right hf1 hx0).trans (by rw [one_mul]; exact hx1)
    · have hsub : a - (b - 1) = (a - b) + 1 := by omega
      rw [hsub, pow_succ]
      exact mul_le_mul_of_nonneg_right h hx0

private theorem inv_sq_pow_le_inv_fourth {n d k : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hk : 2 * Real.log (n : ℝ) / Real.log (d : ℝ) ≤ (k : ℝ)) :
    (1 / (d : ℝ) ^ 2) ^ k ≤ 1 / (n : ℝ) ^ 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have h1 : (1 / (d : ℝ) ^ 2) ^ k = Real.exp (-(2 * (k : ℝ) * Real.log (d : ℝ))) := by
    have hbase : 1 / (d : ℝ) ^ 2 = Real.exp (-(2 * Real.log (d : ℝ))) := by
      rw [Real.exp_neg, show 2 * Real.log (d : ℝ) = (2 : ℕ) * Real.log (d : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hd_pos, one_div]
    rw [hbase, ← Real.exp_nat_mul]; congr 1; ring
  have h2 : 1 / (n : ℝ) ^ 4 = Real.exp (-(4 * Real.log (n : ℝ))) := by
    rw [Real.exp_neg, show 4 * Real.log (n : ℝ) = (4 : ℕ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  rw [h1, h2]
  apply Real.exp_le_exp.mpr
  have hmul : 2 * Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (d : ℝ) := by
    rwa [div_le_iff₀ hlogd_pos] at hk
  linarith

private def GoodInv (G : SimpleGraph V) [DecidableRel G.Adj]
    (α₀ β₀ δ : ℝ) (tr : VertexDeletionTrace V) (Q : Multiset V) (f : V → ℝ) : Prop :=
  let S := tr.active tr.len
  let n := Fintype.card V
  tr.active 0 = Finset.univ ∧
  (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
  (∀ v ∈ S, closedDegreeOn G S v = 1 → 1 ≤ Multiset.count v Q ∨ f v = 0) ∧
  (∀ v ∈ S, 2 ≤ closedDegreeOn G S v →
    (∀ t ≤ tr.len, IsGoodVertexOn G (tr.active t) α₀ β₀ v) →
    f v ≤ (1 / (closedDegreeOn G S v : ℝ) ^ 2) ^
      (initQueueCopies n δ (closedDegreeOn G Finset.univ v) - Multiset.count v Q)) ∧
  (∀ v ∈ S, 2 ≤ closedDegreeOn G S v → ∀ t₀, 1 ≤ t₀ → t₀ ≤ tr.len →
    (∀ t, t₀ ≤ t → t ≤ tr.len → IsGoodVertexOn G (tr.active t) α₀ β₀ v) →
    f v ≤ (1 / (closedDegreeOn G S v : ℝ) ^ 2) ^
      ((∑ i ∈ Finset.Ico (closedDegreeOn G S v) (closedDegreeOn G (tr.active (t₀ - 1)) v),
        delQueueCopies n δ i) - Multiset.count v Q))

private def initTrace (v₀ : V) : VertexDeletionTrace V where
  len := 0
  active _ := Finset.univ
  deleted _ := v₀
  deleted_mem _ ht := absurd ht (Nat.not_lt_zero _)
  step_eq _ ht := absurd ht (Nat.not_lt_zero _)

private theorem goodInv_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (α₀ β₀ δ : ℝ) (v₀ : V) :
    GoodInv G α₀ β₀ δ (initTrace v₀) (initQueue G δ) (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
  · intro v _ hd
    left
    rw [initQueue_count]
    change closedDegreeOn G Finset.univ v = 1 at hd
    rw [hd, initQueueCopies_one]
  · intro v _ _ _
    rw [initQueue_count]
    change (1 : ℝ) ≤ _ ^ (initQueueCopies _ _ _ - initQueueCopies _ _ _)
    simp
  · intro _ _ _ t₀ h1 hle
    change t₀ ≤ 0 at hle
    omega

private theorem goodInv_erase_not_good (G : SimpleGraph V) [DecidableRel G.Adj]
    {α₀ β₀ δ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    {tr : VertexDeletionTrace V} {Q : Multiset V} {f : V → ℝ}
    (hinv : GoodInv G α₀ β₀ δ tr Q f) {v : V}
    (hng : v ∉ tr.active tr.len ∨ ¬ IsGoodVertexOn G (tr.active tr.len) α₀ β₀ v) :
    GoodInv G α₀ β₀ δ tr (Q.erase v) f := by
  obtain ⟨h0, hf, hdeg1, ht0, htpos⟩ := hinv
  have hcnt : ∀ u, u ≠ v → Multiset.count u (Q.erase v) = Multiset.count u Q :=
    fun u huv ↦ Multiset.count_erase_of_ne huv Q
  refine ⟨h0, hf, ?_, ?_, ?_⟩
  · intro u hu hd
    have huv : u ≠ v := by
      intro heq; subst heq
      rcases hng with hns | hng'
      · exact hns hu
      · exact hng' (isGoodVertexOn_of_deg_one G hα₀ hβ₀ hu hd)
    rw [hcnt u huv]; exact hdeg1 u hu hd
  · intro u hu hd hgood
    have huv : u ≠ v := by
      intro heq; subst heq
      rcases hng with hns | hng'
      · exact hns hu
      · exact hng' (hgood tr.len le_rfl)
    rw [hcnt u huv]; exact ht0 u hu hd hgood
  · intro u hu hd t₀ h1 hle hgood
    have huv : u ≠ v := by
      intro heq; subst heq
      rcases hng with hns | hng'
      · exact hns hu
      · exact hng' (hgood tr.len hle le_rfl)
    rw [hcnt u huv]; exact htpos u hu hd t₀ h1 hle hgood

private theorem goodInv_erase_good_false (G : SimpleGraph V) [DecidableRel G.Adj]
    {α₀ β₀ δ : ℝ} {tr : VertexDeletionTrace V} {Q : Multiset V} {f : V → ℝ}
    (hinv : GoodInv G α₀ β₀ δ tr Q f) {v : V} :
    GoodInv G α₀ β₀ δ tr (Q.erase v)
      (Function.update f v (f v * errFactor (closedDegreeOn G (tr.active tr.len) v))) := by
  obtain ⟨h0, hf, hdeg1, ht0, htpos⟩ := hinv
  set S := tr.active tr.len
  set f' := Function.update f v (f v * errFactor (closedDegreeOn G S v))
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases huv : u = v
    · subst huv
      simp only [f', Function.update_self]
      exact ⟨mul_nonneg (hf u).1 (errFactor_nonneg _),
        (mul_le_mul_of_nonneg_right (hf u).2 (errFactor_nonneg _)).trans
          (by rw [one_mul]; exact errFactor_le_one _)⟩
    · simp only [f', Function.update_of_ne huv]; exact hf u
  · intro u hu hd
    by_cases huv : u = v
    · subst huv
      right
      simp only [f', Function.update_self]
      have herr : errFactor (closedDegreeOn G S u) = 0 := by unfold errFactor; simp [S, hd]
      rw [herr, mul_zero]
    · simp only [f', Function.update_of_ne huv, Multiset.count_erase_of_ne huv]
      exact hdeg1 u hu hd
  · intro u hu hd hgood
    change 2 ≤ closedDegreeOn G S u at hd
    by_cases huv : u = v
    · subst huv
      simp only [f', Function.update_self, Multiset.count_erase_self]
      have herr : errFactor (closedDegreeOn G S u) = 1 / (closedDegreeOn G S u : ℝ) ^ 2 := by
        unfold errFactor
        have hnot : ¬ closedDegreeOn G S u ≤ 1 := by omega
        simp [hnot]
      rw [herr]
      have hx1 : 1 / (closedDegreeOn G S u : ℝ) ^ 2 ≤ 1 := by
        have hpos : (0 : ℝ) < (closedDegreeOn G S u : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (closedDegreeOn G S u : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
        nlinarith
      exact mul_le_pow_sub_pred (hf u).1 (hf u).2 (by positivity) hx1 (ht0 u hu hd hgood)
    · simp only [f', Function.update_of_ne huv, Multiset.count_erase_of_ne huv]
      exact ht0 u hu hd hgood
  · intro u hu hd t₀ h1 hle hgood
    change 2 ≤ closedDegreeOn G S u at hd
    by_cases huv : u = v
    · subst huv
      simp only [f', Function.update_self, Multiset.count_erase_self]
      have herr : errFactor (closedDegreeOn G S u) = 1 / (closedDegreeOn G S u : ℝ) ^ 2 := by
        unfold errFactor
        have hnot : ¬ closedDegreeOn G S u ≤ 1 := by omega
        simp [hnot]
      rw [herr]
      have hx1 : 1 / (closedDegreeOn G S u : ℝ) ^ 2 ≤ 1 := by
        have hpos : (0 : ℝ) < (closedDegreeOn G S u : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (closedDegreeOn G S u : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
        nlinarith
      exact mul_le_pow_sub_pred (hf u).1 (hf u).2 (by positivity) hx1
        (htpos u hu hd t₀ h1 hle hgood)
    · simp only [f', Function.update_of_ne huv, Multiset.count_erase_of_ne huv]
      exact htpos u hu hd t₀ h1 hle hgood

private theorem goodInv_remove_cluster (G : SimpleGraph V) [DecidableRel G.Adj]
    {α₀ β₀ δ : ℝ} {tr : VertexDeletionTrace V} {Q : Multiset V} {f : V → ℝ}
    (hinv : GoodInv G α₀ β₀ δ tr Q f) {C : Finset V} (hCS : C ⊆ tr.active tr.len) :
    GoodInv G α₀ β₀ δ (tr.appendCluster hCS)
      (Q + deleteClusterPush G (Fintype.card V) δ (tr.active tr.len) C) f := by
  obtain ⟨h0, hf, hdeg1, ht0, htpos⟩ := hinv
  set S := tr.active tr.len
  set tr' := tr.appendCluster hCS
  set Q' := Q + deleteClusterPush G (Fintype.card V) δ S C
  have hS' : tr'.active tr'.len = S \ C := tr.appendCluster_active_end hCS
  have hlen : tr.len ≤ tr'.len := tr.appendCluster_len_ge hCS
  have h0' : tr'.active 0 = Finset.univ := by
    rw [tr.appendCluster_active_le hCS (Nat.zero_le _), h0]
  have hcnt_Q' : ∀ v ∈ S \ C,
      Multiset.count v Q' = Multiset.count v Q +
        ∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
          delQueueCopies (Fintype.card V) δ i := fun v hv ↦ by
    simp only [Q', Multiset.count_add, deleteClusterPush_count, hv, ↓reduceIte]
  refine ⟨h0', hf, ?_, ?_, ?_⟩
  · intro v hv hd
    rw [hS'] at hv hd
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hle : closedDegreeOn G (S \ C) v ≤ closedDegreeOn G S v :=
      closedDegreeOn_mono sdiff_subset
    by_cases heq : closedDegreeOn G S v = 1
    · rcases hdeg1 v hvS heq with h1 | hf0
      · left; rw [hcnt_Q' v hv]; omega
      · exact Or.inr hf0
    · left
      rw [hcnt_Q' v hv]
      have hmem1 : 1 ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v) := by
        rw [Finset.mem_Ico]; omega
      have hge1 : delQueueCopies (Fintype.card V) δ 1 ≤
          ∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
            delQueueCopies (Fintype.card V) δ i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem1
      rw [delQueueCopies_one] at hge1
      omega
  · intro v hv hd hgood
    rw [hS'] at hv hd ⊢
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hle : closedDegreeOn G (S \ C) v ≤ closedDegreeOn G S v :=
      closedDegreeOn_mono sdiff_subset
    have hgood_old : ∀ t ≤ tr.len, IsGoodVertexOn G (tr.active t) α₀ β₀ v := fun t ht ↦ by
      rw [← tr.appendCluster_active_le hCS ht]
      exact hgood t (ht.trans hlen)
    have hold := ht0 v hvS (hd.trans hle) hgood_old
    have hbase : 1 / (closedDegreeOn G S v : ℝ) ^ 2 ≤ 1 / (closedDegreeOn G (S \ C) v : ℝ) ^ 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcast : (closedDegreeOn G (S \ C) v : ℝ) ≤ (closedDegreeOn G S v : ℝ) :=
        Nat.cast_le.mpr hle
      nlinarith
    have hbase1 : 1 / (closedDegreeOn G (S \ C) v : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (closedDegreeOn G (S \ C) v : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      nlinarith
    have hexp_le :
        initQueueCopies (Fintype.card V) δ (closedDegreeOn G Finset.univ v) -
          Multiset.count v Q' ≤
        initQueueCopies (Fintype.card V) δ (closedDegreeOn G Finset.univ v) -
          Multiset.count v Q := by
      rw [hcnt_Q' v hv]; omega
    exact hold.trans ((pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_of_le_one (by positivity) hbase1 hexp_le))
  · intro v hv hd t₀ h1 hle_t₀ hgood
    rw [hS'] at hv hd ⊢
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hle : closedDegreeOn G (S \ C) v ≤ closedDegreeOn G S v :=
      closedDegreeOn_mono sdiff_subset
    by_cases ht₀_old : t₀ ≤ tr.len
    · have hact : tr'.active (t₀ - 1) = tr.active (t₀ - 1) :=
        tr.appendCluster_active_le hCS (by omega)
      rw [hact]
      have hgood_old : ∀ t, t₀ ≤ t → t ≤ tr.len → IsGoodVertexOn G (tr.active t) α₀ β₀ v :=
        fun t h1' h2' ↦ by
          rw [← tr.appendCluster_active_le hCS h2']
          exact hgood t h1' (h2'.trans hlen)
      have hold := htpos v hvS (hd.trans hle) t₀ h1 ht₀_old hgood_old
      have hdeg_le : closedDegreeOn G S v ≤ closedDegreeOn G (tr.active (t₀ - 1)) v :=
        closedDegreeOn_mono (tr.active_anti (by omega) le_rfl)
      have hsplit :
          (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G (tr.active (t₀ - 1)) v),
            delQueueCopies (Fintype.card V) δ i) =
          (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
            delQueueCopies (Fintype.card V) δ i) +
          (∑ i ∈ Finset.Ico (closedDegreeOn G S v) (closedDegreeOn G (tr.active (t₀ - 1)) v),
            delQueueCopies (Fintype.card V) δ i) :=
        (Finset.sum_Ico_consecutive _ hle hdeg_le).symm
      rw [hsplit, hcnt_Q' v hv, add_comm (Multiset.count v Q), Nat.add_sub_add_left]
      have hbase : 1 / (closedDegreeOn G S v : ℝ) ^ 2 ≤
          1 / (closedDegreeOn G (S \ C) v : ℝ) ^ 2 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hcast : (closedDegreeOn G (S \ C) v : ℝ) ≤ (closedDegreeOn G S v : ℝ) :=
          Nat.cast_le.mpr hle
        nlinarith
      exact hold.trans (pow_le_pow_left₀ (by positivity) hbase _)
    · push Not at ht₀_old
      have hsub : tr'.active (t₀ - 1) ⊆ S := by
        have h1' : tr'.active (t₀ - 1) ⊆ tr'.active tr.len :=
          tr'.active_anti (by omega) (by omega)
        rwa [tr.appendCluster_active_le hCS le_rfl] at h1'
      have hdeg_le : closedDegreeOn G (tr'.active (t₀ - 1)) v ≤ closedDegreeOn G S v :=
        closedDegreeOn_mono hsub
      have hsum_le :
          (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G (tr'.active (t₀ - 1)) v),
            delQueueCopies (Fintype.card V) δ i) ≤ Multiset.count v Q' := by
        rw [hcnt_Q' v hv]
        have hsub_ico :
            Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G (tr'.active (t₀ - 1)) v) ⊆
            Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v) :=
          Finset.Ico_subset_Ico_right hdeg_le
        exact (Finset.sum_le_sum_of_subset hsub_ico).trans (Nat.le_add_left _ _)
      have hsub0 : (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v)
          (closedDegreeOn G (tr'.active (t₀ - 1)) v), delQueueCopies (Fintype.card V) δ i) -
          Multiset.count v Q' = 0 := Nat.sub_eq_zero_of_le hsum_le
      rw [hsub0, pow_zero]
      exact (hf v).2

private theorem goodInv_forces_small_of_hasGood (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {tr : VertexDeletionTrace V} {f : V → ℝ} (hn : 1 ≤ Fintype.card V)
    (hinv : GoodInv G ((2 * ε + 2 * δ) / (1 - ε)) ((2 * ε / (1 - ε) + δ) / (1 + δ)) δ tr 0 f)
    (hgood_cl : HasAvgGoodClusterOn G (tr.active tr.len) ε) :
    ∃ v ∈ tr.active tr.len, f v ≤ 1 / (Fintype.card V : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hCS, hCne, havg⟩ := hgood_cl
  obtain ⟨h0, _, hdeg1, ht0, htpos⟩ := hinv
  obtain ⟨v, hvC, t₀, ht₀_le, hgood_v, hcase⟩ :=
    hit_good_cluster_from_init G tr hCS hCne hε0 hε hδ0 havg
  have hvS : v ∈ tr.active tr.len := hCS hvC
  refine ⟨v, hvS, ?_⟩
  set S := tr.active tr.len
  set n := Fintype.card V
  set d := closedDegreeOn G S v
  have hd_pos : 1 ≤ d := closedDegreeOn_pos hvS
  by_cases hd1 : d = 1
  · rcases hdeg1 v hvS hd1 with h1 | hf0
    · simp at h1
    · rw [hf0]; positivity
  · have hd2 : 2 ≤ d := by omega
    have hlogd_pos : 0 < Real.log (d : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    by_cases ht0_eq : t₀ = 0
    · subst ht0_eq
      have hle_pow := ht0 v hvS hd2 (fun t ht ↦ (hgood_v t (Nat.zero_le t) ht).1)
      simp only [Multiset.count_zero, Nat.sub_zero] at hle_pow
      refine hle_pow.trans (inv_sq_pow_le_inv_fourth hn hd2 ?_)
      have hd0_ge : d ≤ closedDegreeOn G Finset.univ v :=
        h0 ▸ closedDegreeOn_mono (tr.active_anti (Nat.zero_le _) le_rfl)
      have hd0_lt : (closedDegreeOn G Finset.univ v : ℝ) < (1 + δ) * (d : ℝ) :=
        h0 ▸ (hgood_v 0 le_rfl (Nat.zero_le _)).2
      have hdiv_gt1 : (1 : ℝ) < (closedDegreeOn G Finset.univ v : ℝ) / (1 + δ) := by
        rw [one_lt_div (by linarith)]
        have : (2 : ℝ) ≤ (closedDegreeOn G Finset.univ v : ℝ) := by
          exact_mod_cast (hd2.trans hd0_ge)
        linarith
      have hdiv_le_d : (closedDegreeOn G Finset.univ v : ℝ) / (1 + δ) ≤ (d : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hlog_pos : 0 < Real.log ((closedDegreeOn G Finset.univ v : ℝ) / (1 + δ)) :=
        Real.log_pos hdiv_gt1
      have hlog_le : Real.log ((closedDegreeOn G Finset.univ v : ℝ) / (1 + δ)) ≤
          Real.log (d : ℝ) := Real.log_le_log (by linarith) hdiv_le_d
      have hge := initQueueCopies_ge (n := n) (δ := δ) (hd2.trans hd0_ge)
      have h1 : 2 * Real.log (n : ℝ) / Real.log (d : ℝ) ≤
          2 * (1 + δ) * Real.log (n : ℝ) / Real.log (d : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) hlogd_pos.le
      have h2 : 2 * (1 + δ) * Real.log (n : ℝ) / Real.log (d : ℝ) ≤
          2 * (1 + δ) * Real.log (n : ℝ) /
            Real.log ((closedDegreeOn G Finset.univ v : ℝ) / (1 + δ)) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
      linarith
    · have hhits := hcase.resolve_left ht0_eq
      have ht0_pos : 1 ≤ t₀ := Nat.pos_of_ne_zero ht0_eq
      have hle_pow := htpos v hvS hd2 t₀ ht0_pos ht₀_le (fun t h1 h2 ↦ (hgood_v t h1 h2).1)
      simp only [Multiset.count_zero, Nat.sub_zero] at hle_pow
      refine hle_pow.trans (inv_sq_pow_le_inv_fourth hn hd2 ?_)
      have hsub_cnt :
          #((Finset.Ico (t₀ - 1) tr.len).filter fun t ↦
              IsHitVertexOn G (tr.active t) (tr.deleted t)
                ((2 * ε + 2 * δ) / (1 - ε)) ((2 * ε / (1 - ε) + δ) / (1 + δ)) v ∧
              (closedDegreeOn G (tr.active (t + 1)) v : ℝ) < (1 + δ) * (d : ℝ)) ≤
          closedDegreeOn G (tr.active (t₀ - 1)) v - d := by
        rw [← count_neighbor_deletions_eq_deg_sub G tr hvS (by omega)]
        exact Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, ht.2.1.1⟩
      have hdiff_ge : δ * (d : ℝ) ≤ (closedDegreeOn G (tr.active (t₀ - 1)) v - d : ℕ) := by
        have hnat : Nat.ceil (δ * (d : ℝ)) ≤ closedDegreeOn G (tr.active (t₀ - 1)) v - d :=
          (by convert hhits : Nat.ceil (δ * (d : ℝ)) ≤ _).trans hsub_cnt
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hstep_deg : closedDegreeOn G (tr.active (t₀ - 1)) v - 1 ≤
          closedDegreeOn G (tr.active t₀) v := by
        have hact : tr.active t₀ = (tr.active (t₀ - 1)).erase (tr.deleted (t₀ - 1)) := by
          have := tr.step_eq (t₀ - 1) (by omega)
          rwa [show t₀ - 1 + 1 = t₀ by omega] at this
        rw [hact, closedDegreeOn_erase_eq]
        split_ifs <;> omega
      have hdt0_lt : (closedDegreeOn G (tr.active t₀) v : ℝ) < (1 + δ) * (d : ℝ) :=
        (hgood_v t₀ le_rfl ht₀_le).2
      have hterm : ∀ i ∈ Finset.Ico d (closedDegreeOn G (tr.active (t₀ - 1)) v),
          2 * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log (d : ℝ)) ≤
            (delQueueCopies n δ i : ℝ) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hi2 : 2 ≤ i := hd2.trans hi.1
        have hi_le_t0 : i ≤ closedDegreeOn G (tr.active t₀) v := by omega
        have hi_lt : (i : ℝ) < (1 + δ) * (d : ℝ) :=
          lt_of_le_of_lt (Nat.cast_le.mpr hi_le_t0) hdt0_lt
        have hdiv_gt1 : (1 : ℝ) < (i : ℝ) / (1 + δ) := by
          rw [one_lt_div (by linarith)]
          have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
          linarith
        have hdiv_le_d : (i : ℝ) / (1 + δ) ≤ (d : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hlogi_pos : 0 < Real.log ((i : ℝ) / (1 + δ)) := Real.log_pos hdiv_gt1
        have hlogi_le : Real.log ((i : ℝ) / (1 + δ)) ≤ Real.log (d : ℝ) :=
          Real.log_le_log (by linarith) hdiv_le_d
        have hden_le : δ * (i : ℝ) * Real.log ((i : ℝ) / (1 + δ)) ≤
            δ * ((1 + δ) * (d : ℝ)) * Real.log (d : ℝ) := by
          have h1 : δ * (i : ℝ) ≤ δ * ((1 + δ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hi_lt.le hδ0.le
          exact mul_le_mul h1 hlogi_le hlogi_pos.le (by positivity)
        have hfrac : 2 * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log (d : ℝ)) =
            2 * (1 + δ) * Real.log (n : ℝ) / (δ * ((1 + δ) * (d : ℝ)) * Real.log (d : ℝ)) := by
          have h1pδ : 1 + δ ≠ 0 := by linarith
          field_simp [h1pδ]
        rw [hfrac]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
          (delQueueCopies_ge hi2)
      rw [Nat.cast_sum]
      calc
        2 * Real.log (n : ℝ) / Real.log (d : ℝ)
            = (δ * (d : ℝ)) * (2 * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log (d : ℝ))) := by
              have hδne : δ ≠ 0 := ne_of_gt hδ0
              have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hlne : Real.log (d : ℝ) ≠ 0 := ne_of_gt hlogd_pos
              field_simp [hδne, hdne, hlne]
        _ ≤ ((closedDegreeOn G (tr.active (t₀ - 1)) v - d : ℕ) : ℝ) *
              (2 * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hdiff_ge (by positivity)
        _ = ∑ _i ∈ Finset.Ico d (closedDegreeOn G (tr.active (t₀ - 1)) v),
              2 * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log (d : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico d (closedDegreeOn G (tr.active (t₀ - 1)) v),
              (delQueueCopies n δ i : ℝ) := Finset.sum_le_sum hterm

/-- **Lemma `lem:very-good` (L662 / Appendix A.2)**: For any finite graph `G` (`n = |V|`) and any
randomized adaptive adversary `Adv`, Algorithm 4 (`alg:atom-finding`) misses an
`ε²`-good-on-average cluster with probability at most `1 / n^3`. -/
theorem locate_good_cluster_very_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) {ε δ γ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hden : 0 < 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ)) :
    locateMissProb G Adv ε δ γ Finset.univ (initQueue G δ) ≤
      1 / (Fintype.card V : ℝ) ^ 3 := by
  by_cases hn0 : Fintype.card V = 0
  · have hemp : ¬ (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, not_not, Finset.univ_eq_empty_iff]
      exact Fintype.card_eq_zero_iff.mp hn0
    rw [locateMissProb_empty G Adv ε δ γ hemp, hn0]
    simp
  have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  set α := atomAlpha ε δ γ
  set β := atomBeta ε δ γ
  set α₀ := (2 * ε + 2 * δ) / (1 - ε)
  set β₀ := (2 * ε / (1 - ε) + δ) / (1 + δ)
  have hε1 : ε < 1 := by linarith
  have hα_pos : 0 < α := atomAlpha_pos hε0 hε1 hδ0 hγ2
  have hβ_pos : 0 < β := atomBeta_pos hε0 hε1 hδ0 hγ2
  have hβ1 : β ≤ 1 := (atomBeta_lt_one hε1 hδ0 hγ2 hden).le
  have hα₀_eq : α * (1 - 2 * γ) = α₀ := atomAlpha_mul_one_sub_two_gamma hγ2
  have hβ₀_eq : β * (1 - 2 * γ) = β₀ := atomBeta_mul_one_sub_two_gamma hγ2
  have hα₀_nn : 0 ≤ α₀ := by rw [← hα₀_eq]; exact mul_nonneg hα_pos.le (by linarith)
  have hβ₀_nn : 0 ≤ β₀ := by rw [← hβ₀_eq]; exact mul_nonneg hβ_pos.le (by linarith)
  have hα₀_le : α₀ ≤ α := by rw [← hα₀_eq]; nlinarith
  have hβ₀_le : β₀ ≤ β := by rw [← hβ₀_eq]; nlinarith
  have hmain : ∀ (k m : ℕ) (tr : VertexDeletionTrace V) (Q : Multiset V) (f : V → ℝ),
      #(tr.active tr.len) = k → Q.card = m → GoodInv G α₀ β₀ δ tr Q f →
      locateMissProb G Adv ε δ γ (tr.active tr.len) Q ≤
        ∑ u ∈ tr.active tr.len, superMart (Fintype.card V) (f u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_k =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro tr Q f hk hm hinv
        set S := tr.active tr.len
        have hf0 : ∀ u, 0 ≤ f u := fun u ↦ (hinv.2.1 u).1
        by_cases hS : S.Nonempty
        · by_cases hQ : Q ≠ 0
          · rw [locateMissProb_queue_ne_zero G Adv ε δ γ hS hQ]
            set v := popVertex Q hQ
            set Q₁ := Q.erase v
            have hQ₁_lt : Q₁.card < m := hm ▸ card_erase_popVertex Q hQ
            have hidle_bound : ∀ {f₁ : V → ℝ}, GoodInv G α₀ β₀ δ tr Q₁ f₁ →
                (∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
                  if C.Nonempty then
                    locateMissProb G Adv ε δ γ (S \ C)
                      (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                  else locateMissProb G Adv ε δ γ S Q₁) ≤
                ∑ u ∈ S, superMart (Fintype.card V) (f₁ u) := by
              intro f₁ hinv₁
              have hterm : ∀ C : Finset V,
                  ((Adv.onIdle S Q₁) C).toReal *
                    (if C.Nonempty then
                      locateMissProb G Adv ε δ γ (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                    else locateMissProb G Adv ε δ γ S Q₁) ≤
                  ((Adv.onIdle S Q₁) C).toReal *
                    ∑ u ∈ S, superMart (Fintype.card V) (f₁ u) := by
                intro C
                by_cases hsupp : C ∈ (Adv.onIdle S Q₁).support
                · have hCS := Adv.onIdle_valid S Q₁ C hsupp
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  by_cases hCne : C.Nonempty
                  · simp only [hCne, ↓reduceIte]
                    have hlt : #(S \ C) < k :=
                      hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hCS hCne)
                    have hinv' := goodInv_remove_cluster G hinv₁ hCS
                    have hact := tr.appendCluster_active_end hCS
                    have hrec := ih_k #(S \ C) hlt _ (tr.appendCluster hCS)
                      (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) f₁
                      (by rw [hact]) rfl hinv'
                    rw [hact] at hrec
                    exact hrec.trans (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
                      fun u _ _ ↦ superMart_nonneg (hinv₁.2.1 u).1)
                  · simp only [hCne, ↓reduceIte]
                    exact ih_m Q₁.card hQ₁_lt tr Q₁ f₁ hk rfl hinv₁
                · have h0 : (Adv.onIdle S Q₁) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
                  simp [h0]
              exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceDIte]
              by_cases hgood_v : IsGoodVertexOn G S α₀ β₀ v
              · have ⟨hKne, hvK⟩ := cleanOn_mono_mem_self G hα_pos.le hα₀_le hβ₀_le hv
                  ((isGoodVertexOn_iff G S α₀ β₀ v).mp hgood_v)
                rw [dite_eq_left_of_eq_true (eq_true hKne)]
                have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
                  (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                have hrep_le :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      locateMissProb G Adv ε δ γ (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)) ≤
                    ∑ u ∈ S.erase v, superMart (Fintype.card V) (f u) := by
                  have hterm : ∀ C : Finset V,
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        locateMissProb G Adv ε δ γ (S \ C)
                          (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) ≤
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        ∑ u ∈ S.erase v, superMart (Fintype.card V) (f u) := by
                    intro C
                    by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
                    · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
                      have hCne : C.Nonempty := hKne.mono hC.1
                      have hvC : v ∈ C := hC.1 hvK
                      have hsub_er : S \ C ⊆ S.erase v := fun u hu ↦ by
                        obtain ⟨huS, huC⟩ := Finset.mem_sdiff.mp hu
                        exact Finset.mem_erase.mpr ⟨fun huv ↦ huC (huv ▸ hvC), huS⟩
                      have hlt : #(S \ C) < k :=
                        hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hCne)
                      -- Use `f'` on `(tr, Q₁)` so `GoodInv` holds before removing `C`.
                      set f' := Function.update f v (f v * errFactor (closedDegreeOn G S v))
                      have hinv₁ : GoodInv G α₀ β₀ δ tr Q₁ f' :=
                        goodInv_erase_good_false G hinv
                      have hinv' := goodInv_remove_cluster G hinv₁ hC.2
                      have hact := tr.appendCluster_active_end hC.2
                      have hrec := ih_k #(S \ C) hlt _ (tr.appendCluster hC.2)
                        (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) f'
                        (by rw [hact]) rfl hinv'
                      rw [hact] at hrec
                      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                      refine hrec.trans ?_
                      have hcongr : ∑ u ∈ S \ C, superMart (Fintype.card V) (f' u) =
                          ∑ u ∈ S \ C, superMart (Fintype.card V) (f u) :=
                        Finset.sum_congr rfl fun u hu ↦ by
                          have huv : u ≠ v := (Finset.mem_erase.mp (hsub_er hu)).1
                          simp [f', Function.update_of_ne huv]
                      rw [hcongr]
                      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_er
                        fun u _ _ ↦ superMart_nonneg (hf0 u)
                    · have h0 : (Adv.onReport S Q₁ _ hKne hKS) C = 0 := by
                        simpa [PMF.mem_support_iff] using hsupp
                      simp [h0]
                  exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                    rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
                set f' := Function.update f v (f v * errFactor (closedDegreeOn G S v))
                have hinv₁ : GoodInv G α₀ β₀ δ tr Q₁ f' := goodInv_erase_good_false G hinv
                have hidle_le := hidle_bound hinv₁
                have hsplit_f' : ∑ u ∈ S, superMart (Fintype.card V) (f' u) =
                    (∑ u ∈ S.erase v, superMart (Fintype.card V) (f u)) +
                      superMart (Fintype.card V) (f v * errFactor (closedDegreeOn G S v)) := by
                  rw [← Finset.add_sum_erase S _ hv, add_comm]
                  congr 1
                  · exact Finset.sum_congr rfl fun u hu ↦ by
                      simp [f', Function.update_of_ne (Finset.mem_erase.mp hu).1]
                  · simp [f']
                have hsplit_f : ∑ u ∈ S, superMart (Fintype.card V) (f u) =
                    (∑ u ∈ S.erase v, superMart (Fintype.card V) (f u)) +
                      superMart (Fintype.card V) (f v) := by
                  rw [← Finset.add_sum_erase S _ hv, add_comm]
                have hp_add := pmf_bool_sum_one (checkPMF G S α β γ v hv)
                have hp_false_le : (checkPMF G S α β γ v hv false).toReal ≤
                    errFactor (closedDegreeOn G S v) := by
                  by_cases hd1 : closedDegreeOn G S v = 1
                  · rw [checkPMF_false_eq_zero_of_deg_one G hv hd1]
                    exact errFactor_nonneg _
                  · have hd_pos : 1 ≤ closedDegreeOn G S v := closedDegreeOn_pos hv
                    have hnot : ¬ closedDegreeOn G S v ≤ 1 := by omega
                    unfold errFactor; simp only [hnot, ↓reduceIte]
                    have hct := check_true_prob G hα_pos hβ_pos hβ1 hγ0 hγ2 hv
                      (by rw [hα₀_eq, hβ₀_eq]; exact (isGoodVertexOn_iff G S α₀ β₀ v).mp hgood_v)
                    linarith
                have hsm_step :
                    (checkPMF G S α β γ v hv false).toReal *
                      superMart (Fintype.card V) (f v * errFactor (closedDegreeOn G S v)) ≤
                    superMart (Fintype.card V) (f v) :=
                  superMart_step_le ENNReal.toReal_nonneg
                    (by linarith [ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv true)])
                    hp_false_le
                have h1 := mul_le_mul_of_nonneg_left hrep_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv true))
                have h2 := mul_le_mul_of_nonneg_left (hsplit_f' ▸ hidle_le)
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv false))
                rw [hsplit_f]
                have hcomb :
                    (checkPMF G S α β γ v hv true).toReal *
                      (∑ u ∈ S.erase v, superMart (Fintype.card V) (f u)) +
                    (checkPMF G S α β γ v hv false).toReal *
                      ((∑ u ∈ S.erase v, superMart (Fintype.card V) (f u)) +
                        superMart (Fintype.card V) (f v * errFactor (closedDegreeOn G S v))) =
                    ((checkPMF G S α β γ v hv true).toReal +
                      (checkPMF G S α β γ v hv false).toReal) *
                      (∑ u ∈ S.erase v, superMart (Fintype.card V) (f u)) +
                    (checkPMF G S α β γ v hv false).toReal *
                      superMart (Fintype.card V) (f v * errFactor (closedDegreeOn G S v)) := by ring
                rw [hp_add, one_mul] at hcomb
                linarith
              · have hinv₁ : GoodInv G α₀ β₀ δ tr Q₁ f :=
                  goodInv_erase_not_good G hα₀_nn hβ₀_nn hinv (Or.inr hgood_v)
                have hidle_le := hidle_bound hinv₁
                have htrue_le :
                    (let K := cleanOn G S α β (closedNeighborOn G S v)
                     if hKne : K.Nonempty then
                       have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                       ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                         locateMissProb G Adv ε δ γ (S \ C)
                           (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                     else ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
                       if C.Nonempty then
                         locateMissProb G Adv ε δ γ (S \ C)
                           (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                       else locateMissProb G Adv ε δ γ S Q₁) ≤
                    ∑ u ∈ S, superMart (Fintype.card V) (f u) := by
                  dsimp only
                  by_cases hKne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty
                  · simp only [hKne, ↓reduceDIte]
                    have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
                      (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                    have hterm : ∀ C : Finset V,
                        ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                          locateMissProb G Adv ε δ γ (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) ≤
                        ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                          ∑ u ∈ S, superMart (Fintype.card V) (f u) := by
                      intro C
                      by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
                      · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
                        have hCne : C.Nonempty := hKne.mono hC.1
                        have hlt : #(S \ C) < k :=
                          hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hCne)
                        have hinv' := goodInv_remove_cluster G hinv₁ hC.2
                        have hact := tr.appendCluster_active_end hC.2
                        have hrec := ih_k #(S \ C) hlt _ (tr.appendCluster hC.2)
                          (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) f
                          (by rw [hact]) rfl hinv'
                        rw [hact] at hrec
                        exact mul_le_mul_of_nonneg_left (hrec.trans
                          (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
                            fun u _ _ ↦ superMart_nonneg (hf0 u))) ENNReal.toReal_nonneg
                      · have h0 : (Adv.onReport S Q₁ _ hKne hKS) C = 0 := by
                          simpa [PMF.mem_support_iff] using hsupp
                        simp [h0]
                    exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                      rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
                  · simp only [hKne, ↓reduceDIte]; exact hidle_le
                have hp_add := pmf_bool_sum_one (checkPMF G S α β γ v hv)
                have h1 := mul_le_mul_of_nonneg_left htrue_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv true))
                have h2 := mul_le_mul_of_nonneg_left hidle_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv false))
                have hcomb :
                    (checkPMF G S α β γ v hv true).toReal *
                      (∑ u ∈ S, superMart (Fintype.card V) (f u)) +
                    (checkPMF G S α β γ v hv false).toReal *
                      (∑ u ∈ S, superMart (Fintype.card V) (f u)) =
                    ∑ u ∈ S, superMart (Fintype.card V) (f u) := by
                  rw [← add_mul, hp_add, one_mul]
                linarith
            · simp only [hv, ↓reduceDIte]
              exact hidle_bound (goodInv_erase_not_good G hα₀_nn hβ₀_nn hinv (Or.inl hv))
          · push Not at hQ
            subst hQ
            by_cases hhas : HasAvgGoodClusterOn G S ε
            · obtain ⟨v₀, hv₀S, hf_le⟩ :=
                goodInv_forces_small_of_hasGood G hε0 hε hδ0 hδ1 hn hinv hhas
              have hsm1 : superMart (Fintype.card V) (f v₀) = 1 := by
                unfold superMart; simp only [hf_le, ↓reduceIte]
              have hge1 : (1 : ℝ) ≤ ∑ u ∈ S, superMart (Fintype.card V) (f u) := by
                rw [← hsm1]
                exact Finset.single_le_sum (fun u _ ↦ superMart_nonneg (hf0 u)) hv₀S
              exact (locateMissProb_le_one G Adv ε δ γ S 0).trans hge1
            · rw [locateMissProb_queue_empty_of_not_hasGood G Adv ε δ γ hS hhas]
              have hterm : ∀ C : Finset V,
                  ((Adv.onEmptyQueue S hS) C).toReal *
                    locateMissProb G Adv ε δ γ (S \ C)
                      (deleteClusterPush G (Fintype.card V) δ S C) ≤
                  ((Adv.onEmptyQueue S hS) C).toReal *
                    ∑ u ∈ S, superMart (Fintype.card V) (f u) := by
                intro C
                by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
                · have hC := Adv.onEmptyQueue_valid S hS C hsupp
                  have hlt : #(S \ C) < k :=
                    hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
                  have hinv' := goodInv_remove_cluster G hinv hC.2
                  rw [zero_add] at hinv'
                  have hact := tr.appendCluster_active_end hC.2
                  have hrec := ih_k #(S \ C) hlt _ (tr.appendCluster hC.2)
                    (deleteClusterPush G (Fintype.card V) δ S C) f
                    (by rw [hact]) rfl hinv'
                  rw [hact] at hrec
                  exact mul_le_mul_of_nonneg_left (hrec.trans
                    (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
                      fun u _ _ ↦ superMart_nonneg (hf0 u))) ENNReal.toReal_nonneg
                · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by
                    simpa [PMF.mem_support_iff] using hsupp
                  simp [h0]
              exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
        · rw [locateMissProb_empty G Adv ε δ γ hS]
          exact Finset.sum_nonneg fun u _ ↦ superMart_nonneg (hf0 u)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hres := hmain _ _ (initTrace v₀) (initQueue G δ) (fun _ ↦ 1) rfl rfl
    (goodInv_init G α₀ β₀ δ v₀)
  change locateMissProb G Adv ε δ γ Finset.univ (initQueue G δ) ≤
    ∑ _u ∈ (Finset.univ : Finset V), superMart (Fintype.card V) 1 at hres
  refine hres.trans ?_
  have hsm : superMart (Fintype.card V) 1 = 1 / (Fintype.card V : ℝ) ^ 4 := by
    unfold superMart
    by_cases hn1 : Fintype.card V = 1
    · rw [hn1]; norm_num
    · have hlt : 1 / (Fintype.card V : ℝ) ^ 4 < 1 := by
        have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
        have hpow : (2 : ℝ) ^ 4 ≤ (Fintype.card V : ℝ) ^ 4 := by gcongr
        rw [div_lt_one (by positivity)]; linarith
      simp only [not_le.mpr hlt, ↓reduceIte, div_one]
  rw [hsm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have heq : (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 4) =
      1 / (Fintype.card V : ℝ) ^ 3 := by field_simp [hne]
  exact heq.le

end VeryGoodProof


end Papers.arxiv_2603_12052

end
