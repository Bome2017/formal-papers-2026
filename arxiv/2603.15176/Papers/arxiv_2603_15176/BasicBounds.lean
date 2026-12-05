module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15176.K2mProfile
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nash Equilibria, `PoA`, and `PoS` for `0 < α ≤ 2` (`Lemma lemma:basic`, items 3–4)

This module formalizes the Nash-equilibrium characterizations and `PoA`/`PoS` bounds of
`Lemma lemma:basic` (`main.tex:384-388`) and `Theorem theorem:shortest` bullets 1–2
(`main.tex:361-362`), plus `PoS(2, n) = 1` at the threshold `α = 2`.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph Filter Topology
open scoped BigOperators ENNReal

/-! ### Regime `0 < α < 1` (`Lemma lemma:basic` item 3 & `Theorem theorem:shortest` bullet 1) -/

section RegimeLtOne

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Inserting an extra `(target, t)` pair into one player's strategy preserves all existing
edge-time labels in the communication temporal graph. -/
private lemma mem_labels_update_insert (s : Profile V) (u w : V) (t : ℕ) {x y : V} {c : ℕ}
    (hc : c ∈ (commTemporalGraph s).labels s(x, y)) :
    c ∈ (commTemporalGraph (Function.update s u (insert (w, t) (s u)))).labels s(x, y) := by
  rw [mem_commTemporalGraph_labels] at hc ⊢
  refine ⟨hc.1, ?_⟩
  rcases hc.2 with h1 | h2
  · left; by_cases hxu : x = u
    · subst hxu; simp [h1]
    · simp [hxu, h1]
  · right; by_cases hyu : y = u
    · subst hyu; simp [h2]
    · simp [hyu, h2]

omit [Fintype V] in
/-- Preserving all edge-time labels preserves `ValidSteps` along any step list. -/
private lemma validSteps_update_insert (s : Profile V) (u w : V) (t : ℕ) :
    ∀ (x : V) (steps : List (V × ℕ)), ValidSteps (commTemporalGraph s) x steps →
      ValidSteps (commTemporalGraph (Function.update s u (insert (w, t) (s u)))) x steps
  | _, [], _ => trivial
  | _, hd :: tl, ⟨h1, h2⟩ =>
    ⟨mem_labels_update_insert s u w t h1, validSteps_update_insert s u w t hd.1 tl h2⟩

/-- For `0 < α < 1`, every out-Nash equilibrium has complete underlying graph `K_n`
(`main.tex:569-571`). -/
theorem IsOutNash.commGraph_eq_top_of_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Profile V} (hne : IsOutNash α s) :
    (commTemporalGraph s).graph = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_contra hnot
  -- Player `u` adds `(v, 0)`, decreasing `d(u, v)` from `≥ 2` to `1` while paying at most `α < 1`.
  let a' : Strategy V := insert (v, 0) (s u)
  let s' := Function.update s u a'
  have hconn_s := hne.temporallyConnected
  have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') u w) := fun w ↦ by
    obtain ⟨p⟩ := hconn_s u w
    exact ⟨⟨⟨p.steps, p.end_eq, validSteps_update_insert s u v 0 u p.steps p.valid,
      p.strict_times⟩, p.nodup_verts⟩⟩
  have hle := hne u a'
  rw [outPlayerECost_eq_ofReal hα.le (hconn_s u), outPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
    outPlayerCost_eq, outPlayerCost_eq] at hle
  have hcard : ((s' u).card : ℝ) ≤ ((s u).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (v, 0) (s u)
  have hdv_old : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) u v : ℝ) := by
    exact_mod_cast two_le_temporalDist_of_not_adj (hconn_s u v) huv hnot
  have hdv_new : (temporalDist (commTemporalGraph s') u v : ℝ) = 1 := by
    have hadj' : (commTemporalGraph s').graph.Adj u v := by
      rw [commTemporalGraph_adj]
      exact ⟨huv, 0, Or.inl (by simp [s', a'])⟩
    exact_mod_cast temporalDist_eq_one_of_adj hadj'
  have hsum_drop : ∑ w : V, (temporalDist (commTemporalGraph s') u w : ℝ) + 1 ≤
      ∑ w : V, (temporalDist (commTemporalGraph s) u w : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s') u w : ℝ)) (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s) u w : ℝ)) (Finset.mem_univ v)]
    have hrest : ∑ w ∈ Finset.univ.erase v, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
        ∑ w ∈ Finset.univ.erase v, (temporalDist (commTemporalGraph s) u w : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn_s u w)
      have hd := (temporalDist_le_length
        (⟨⟨p.steps, p.end_eq, validSteps_update_insert s u v 0 u p.steps p.valid,
          p.strict_times⟩, p.nodup_verts⟩ :
          TemporalPath (commTemporalGraph s') u w)).trans_eq hp
      exact_mod_cast hd
    linarith
  nlinarith

/-- For `0 < α < 1`, every in-Nash equilibrium has complete underlying graph `K_n`
(`main.tex:569-571`). -/
theorem IsInNash.commGraph_eq_top_of_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {s : Profile V} (hne : IsInNash α s) :
    (commTemporalGraph s).graph = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_contra hnot
  let a' : Strategy V := insert (u, 0) (s v)
  let s' := Function.update s v a'
  have hconn_s := hne.temporallyConnected
  have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') w v) := fun w ↦ by
    obtain ⟨p⟩ := hconn_s w v
    exact ⟨⟨⟨p.steps, p.end_eq, validSteps_update_insert s v u 0 w p.steps p.valid,
      p.strict_times⟩, p.nodup_verts⟩⟩
  have hle := hne v a'
  rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn_s w v), inPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
    inPlayerCost_eq, inPlayerCost_eq] at hle
  have hcard : ((s' v).card : ℝ) ≤ ((s v).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (u, 0) (s v)
  have hdu_old : (2 : ℝ) ≤ (temporalDist (commTemporalGraph s) u v : ℝ) := by
    exact_mod_cast two_le_temporalDist_of_not_adj (hconn_s u v) huv hnot
  have hdu_new : (temporalDist (commTemporalGraph s') u v : ℝ) = 1 := by
    have hadj' : (commTemporalGraph s').graph.Adj u v := by
      rw [commTemporalGraph_adj]
      exact ⟨huv, 0, Or.inr (by simp [s', a'])⟩
    exact_mod_cast temporalDist_eq_one_of_adj hadj'
  have hsum_drop : ∑ w : V, (temporalDist (commTemporalGraph s') w v : ℝ) + 1 ≤
      ∑ w : V, (temporalDist (commTemporalGraph s) w v : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s') w v : ℝ)) (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s) w v : ℝ)) (Finset.mem_univ u)]
    have hrest : ∑ w ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s') w v : ℝ) ≤
        ∑ w ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s) w v : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn_s w v)
      have hd := (temporalDist_le_length
        (⟨⟨p.steps, p.end_eq, validSteps_update_insert s v u 0 w p.steps p.valid,
          p.strict_times⟩, p.nodup_verts⟩ :
          TemporalPath (commTemporalGraph s') w v)).trans_eq hp
      exact_mod_cast hd
    linarith
  nlinarith

/-- For `0 ≤ α ≤ 1`, any simple-labelled complete profile without self-loops or double-bought
edges is an in-Nash equilibrium (`c⁻`). -/
theorem isInNash_of_complete_of_le_one {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {s : Profile V} (hloop : s.NoSelfLoops) (hdbl : s.NoDoubleBought)
    (hsimp : (commTemporalGraph s).IsSimpleLabelling)
    (htop : (commTemporalGraph s).graph = ⊤) :
    IsInNash α s := by
  classical
  intro i a
  let s' := Function.update s i a
  have hconn_s : (commTemporalGraph s).TemporallyConnected := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact ⟨TemporalPath.nil _ u⟩
    · have hadj : (commTemporalGraph s).graph.Adj u v := by rw [htop]; exact huv
      obtain ⟨_, t, ht⟩ := (commTemporalGraph s).adj_iff_labels_nonempty.mp hadj
      exact ⟨TemporalPath.single ht⟩
  by_cases hreach : ∀ j : V, Nonempty (TemporalPath (commTemporalGraph s') j i)
  · rw [inPlayerECost_eq_ofReal hα (fun j ↦ hconn_s j i), inPlayerECost_eq_ofReal hα hreach,
      ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα _ _),
      inPlayerCost_eq, inPlayerCost_eq]
    let owned : Finset V := (s i).image Prod.fst
    let kept : Finset V := owned.filter (fun j : V ↦ ∃ t : ℕ, (j, t) ∈ a)
    have hs_card : (s i).card = owned.card := by
      refine (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).symm
      have hp₁' : p₁ ∈ s i := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ s i := Finset.mem_coe.mp hp₂
      have hne : i ≠ p₁.1 := fun h ↦ hloop i p₁.2 (h ▸ hp₁')
      have hl1 : p₁.2 ∈ (commTemporalGraph s).labels s(i, p₁.1) :=
        (mem_commTemporalGraph_labels s).mpr ⟨hne, Or.inl hp₁'⟩
      have hl2 : p₂.2 ∈ (commTemporalGraph s).labels s(i, p₁.1) :=
        (mem_commTemporalGraph_labels s).mpr ⟨hne, Or.inl (heq ▸ hp₂')⟩
      have hcard1 := hsimp s(i, p₁.1) ((commTemporalGraph s).adj_of_mem_labels hl1)
      exact Prod.ext heq (Finset.card_le_one.mp hcard1.le p₁.2 hl1 p₂.2 hl2)
    have hkept_le : kept.card ≤ a.card := by
      have hsub : kept ⊆ a.image Prod.fst := by
        intro j hj
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨(j, t), ht, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdist_diff : ∑ j : V, (temporalDist (commTemporalGraph s) j i : ℝ) +
        ((owned \ kept).card : ℝ) ≤
        ∑ j : V, (temporalDist (commTemporalGraph s') j i : ℝ) := by
      have hpt : ∀ j : V,
          (temporalDist (commTemporalGraph s) j i : ℝ) + (if j ∈ owned \ kept then 1 else 0) ≤
          (temporalDist (commTemporalGraph s') j i : ℝ) := by
        intro j
        by_cases hji : j = i
        · subst j
          have hnot : i ∉ owned \ kept := fun h ↦ by
            obtain ⟨⟨w, t⟩, hw, heq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
            dsimp only at heq; subst w; exact hloop i t hw
          simp [hnot]
        · have hadj_s : (commTemporalGraph s).graph.Adj j i := by rw [htop]; exact hji
          rw [temporalDist_eq_one_of_adj hadj_s]
          by_cases hmem : j ∈ owned \ kept
          · simp only [hmem, ↓reduceIte]
            rw [Finset.mem_sdiff] at hmem
            obtain ⟨⟨w, t0⟩, hw0, heq0⟩ := Finset.mem_image.mp hmem.1
            dsimp only at heq0; subst heq0
            have hna : ∀ t : ℕ, (w, t) ∉ a := fun t ht ↦
              hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, t, ht⟩)
            have hnot_adj' : ¬ (commTemporalGraph s').graph.Adj w i := by
              rw [commTemporalGraph_adj]
              rintro ⟨_, t, h1 | h2⟩
              · simp only [s', Function.update_of_ne hji] at h1
                have hl0 : t0 ∈ (commTemporalGraph s).labels s(w, i) :=
                  (mem_commTemporalGraph_labels s).mpr ⟨hji, Or.inr hw0⟩
                have hl1 : t ∈ (commTemporalGraph s).labels s(w, i) :=
                  (mem_commTemporalGraph_labels s).mpr ⟨hji, Or.inl h1⟩
                have hcard1 := hsimp s(w, i) ((commTemporalGraph s).adj_of_mem_labels hl0)
                have hteq := Finset.card_le_one.mp hcard1.le t0 hl0 t hl1
                subst hteq
                exact hdbl w i t0 h1 hw0
              · simp only [s', Function.update_self] at h2
                exact hna t h2
            have h2 : 2 ≤ temporalDist (commTemporalGraph s') w i :=
              two_le_temporalDist_of_not_adj (hreach w) hji hnot_adj'
            exact_mod_cast h2
          · simp only [hmem, ↓reduceIte, add_zero]
            have h1 : 1 ≤ temporalDist (commTemporalGraph s') j i :=
              one_le_temporalDist_of_ne (hreach j) hji
            exact_mod_cast h1
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
      rw [Finset.sum_add_distrib] at hsum
      have hcard_sum : (∑ j : V, if j ∈ owned \ kept then (1 : ℝ) else 0) =
          ((owned \ kept).card : ℝ) := by
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      linarith
    have hdiff_card : (owned \ kept).card + kept.card = owned.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have ha_card : (s' i).card = a.card := by simp [s']
    have hcard_ineq : ((s i).card : ℝ) ≤ ((s' i).card : ℝ) + ((owned \ kept).card : ℝ) := by
      have : (s i).card ≤ (s' i).card + (owned \ kept).card := by omega
      exact_mod_cast this
    have hdiff_nonneg : (0 : ℝ) ≤ ((owned \ kept).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have htop' : inPlayerECost α s' i = ⊤ := by
      by_contra hne
      exact hreach (inPlayerECost_ne_top_iff.mp hne)
    rw [htop']
    exact le_top

/-- For `0 ≤ α ≤ 1`, `allZeroCompleteProfile n` is also an in-Nash equilibrium (`c⁻`). -/
theorem isInNash_allZeroComplete_of_le_one {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    IsInNash α (allZeroCompleteProfile n) :=
  isInNash_of_complete_of_le_one hα hα1 (noSelfLoops_allZeroComplete n)
    (noDoubleBought_allZeroComplete n) (isSimpleLabelling_allZeroComplete n)
    (commGraph_allZeroComplete n)

private lemma socialCost_eq_complete_of_simple_top {α : ℝ} {n : ℕ} {s : Profile (Fin n)}
    (hloop : s.NoSelfLoops) (hdbl : s.NoDoubleBought)
    (hsimp : (commTemporalGraph s).IsSimpleLabelling)
    (htop : (commTemporalGraph s).graph = ⊤) :
    socialCost α s = (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) := by
  classical
  rw [socialCost_eq_graphCost hloop hdbl, graphCost_eq]
  have htot : (commTemporalGraph s).totalLabels = n.choose 2 := by
    rw [TemporalGraph.totalLabels_eq_card_edgeFinset_of_simple hsimp]
    have : (commTemporalGraph s).graph.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e; simp [htop]
    rw [this, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hdist : ∑ u : Fin n, ∑ v : Fin n, (temporalDist (commTemporalGraph s) u v : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hrow : ∀ u : Fin n, ∑ v : Fin n, (temporalDist (commTemporalGraph s) u v : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), temporalDist_self]
      have h1 : ∀ v ∈ Finset.univ.erase u,
          (temporalDist (commTemporalGraph s) u v : ℝ) = 1 := fun v hv ↦ by
        have hadj : (commTemporalGraph s).graph.Adj u v := by
          rw [htop, SimpleGraph.top_adj]; exact (Finset.ne_of_mem_erase hv).symm
        exact_mod_cast temporalDist_eq_one_of_adj hadj
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      simp
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ m =>
      simp only [nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [htot, hdist]
  cases n with
  | zero => simp
  | succ m =>
    have h2_nat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hc : ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
      have hR : 2 * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast h2_nat
      linarith
    rw [hc]
    push_cast
    ring

/-- **Lemma `lemma:basic` item 3 & Theorem `theorem:shortest` bullet 1 (`main.tex:361, 386`)**:
for `0 < α < 1` and `n ≥ 2`, `1 = PoS⁺(α, n) = PoA⁺(α, n)` and `1 = PoS⁻(α, n) = PoA⁻(α, n)`. -/
theorem poS_eq_one_and_poA_eq_one_of_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (priceOfStabilityOut α (Fin n) = 1 ∧ priceOfAnarchyOut α (Fin n) = 1) ∧
    (priceOfStabilityIn α (Fin n) = 1 ∧ priceOfAnarchyIn α (Fin n) = 1) := by
  have hopt := optSocialCost_of_le_two hα (by linarith) (by omega : 1 ≤ n)
  have hopt_pos : 0 < optSocialCost α (Fin n) := optSocialCost_pos hα (by simpa using hn)
  have hopt_nonneg : 0 ≤ (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) := by linarith
  have hpoa_out : priceOfAnarchyOut α (Fin n) ≤ 1 := by
    have hle : worstOutNashECost α (Fin n) ≤
        ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) := by
      refine worstOutNashECost_le fun s hs ↦ ?_
      rw [socialECost_eq_ofReal hα.le hs.temporallyConnected,
        socialCost_eq_complete_of_simple_top (hs.noSelfLoops hα) (hs.noDoubleBought hα)
          (hs.isSimpleLabelling hα) (hs.commGraph_eq_top_of_lt_one hα hα1)]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hopt_nonneg, ← hopt] at hr
    rw [priceOfAnarchyOut_eq]
    exact (div_le_one hopt_pos).mpr hr
  have hpoa_in : priceOfAnarchyIn α (Fin n) ≤ 1 := by
    have hle : worstInNashECost α (Fin n) ≤
        ENNReal.ofReal ((α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1)) := by
      refine worstInNashECost_le fun s hs ↦ ?_
      rw [socialECost_eq_ofReal hα.le hs.temporallyConnected,
        socialCost_eq_complete_of_simple_top (hs.noSelfLoops hα) (hs.noDoubleBought hα)
          (hs.isSimpleLabelling hα) (hs.commGraph_eq_top_of_lt_one hα hα1)]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hopt_nonneg, ← hopt] at hr
    rw [priceOfAnarchyIn_eq]
    exact (div_le_one hopt_pos).mpr hr
  have hout := one_le_poS_le_poA_out_fin hα hn
  have hin := one_le_poS_le_poA_in hα (by simpa using hn)
    ⟨allZeroCompleteProfile n, isInNash_allZeroComplete_of_le_one hα.le hα1.le n⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end RegimeLtOne

/-! ### Regime `1 ≤ α ≤ 2` (`Lemma lemma:basic` item 4 & `Theorem theorem:shortest` bullet 2) -/

section RegimeOneToTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `0 < α < 2`, every out-Nash equilibrium has temporal diameter at most `2`
(`main.tex:574-575`). -/
theorem IsOutNash.temporalDist_le_two_of_lt_two {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {s : Profile V} (hne : IsOutNash α s) (u v : V) :
    temporalDist (commTemporalGraph s) u v ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ temporalDist (commTemporalGraph s) u v := by omega
  have huv : u ≠ v := by intro h; subst h; simp at hge3
  let a' : Strategy V := insert (v, 0) (s u)
  let s' := Function.update s u a'
  have hconn_s := hne.temporallyConnected
  have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') u w) := fun w ↦ by
    obtain ⟨p⟩ := hconn_s u w
    exact ⟨⟨⟨p.steps, p.end_eq, validSteps_update_insert s u v 0 u p.steps p.valid,
      p.strict_times⟩, p.nodup_verts⟩⟩
  have hle := hne u a'
  rw [outPlayerECost_eq_ofReal hα.le (hconn_s u), outPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
    outPlayerCost_eq, outPlayerCost_eq] at hle
  have hcard : ((s' u).card : ℝ) ≤ ((s u).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (v, 0) (s u)
  have hdv_new : (temporalDist (commTemporalGraph s') u v : ℝ) = 1 := by
    have hadj' : (commTemporalGraph s').graph.Adj u v := by
      rw [commTemporalGraph_adj]; exact ⟨huv, 0, Or.inl (by simp [s', a'])⟩
    exact_mod_cast temporalDist_eq_one_of_adj hadj'
  have hsum_drop : ∑ w : V, (temporalDist (commTemporalGraph s') u w : ℝ) + 2 ≤
      ∑ w : V, (temporalDist (commTemporalGraph s) u w : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s') u w : ℝ)) (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s) u w : ℝ)) (Finset.mem_univ v)]
    have hrest : ∑ w ∈ Finset.univ.erase v, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
        ∑ w ∈ Finset.univ.erase v, (temporalDist (commTemporalGraph s) u w : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn_s u w)
      have hd := (temporalDist_le_length
        (⟨⟨p.steps, p.end_eq, validSteps_update_insert s u v 0 u p.steps p.valid,
          p.strict_times⟩, p.nodup_verts⟩ :
          TemporalPath (commTemporalGraph s') u w)).trans_eq hp
      exact_mod_cast hd
    have h3R : (3 : ℝ) ≤ (temporalDist (commTemporalGraph s) u v : ℝ) := by exact_mod_cast hge3
    linarith
  nlinarith

/-- For `0 < α < 2`, every in-Nash equilibrium has temporal diameter at most `2`
(`main.tex:574-575`). -/
theorem IsInNash.temporalDist_le_two_of_lt_two {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {s : Profile V} (hne : IsInNash α s) (u v : V) :
    temporalDist (commTemporalGraph s) u v ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ temporalDist (commTemporalGraph s) u v := by omega
  have huv : u ≠ v := by intro h; subst h; simp at hge3
  let a' : Strategy V := insert (u, 0) (s v)
  let s' := Function.update s v a'
  have hconn_s := hne.temporallyConnected
  have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') w v) := fun w ↦ by
    obtain ⟨p⟩ := hconn_s w v
    exact ⟨⟨⟨p.steps, p.end_eq, validSteps_update_insert s v u 0 w p.steps p.valid,
      p.strict_times⟩, p.nodup_verts⟩⟩
  have hle := hne v a'
  rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn_s w v), inPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
    inPlayerCost_eq, inPlayerCost_eq] at hle
  have hcard : ((s' v).card : ℝ) ≤ ((s v).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (u, 0) (s v)
  have hdu_new : (temporalDist (commTemporalGraph s') u v : ℝ) = 1 := by
    have hadj' : (commTemporalGraph s').graph.Adj u v := by
      rw [commTemporalGraph_adj]; exact ⟨huv, 0, Or.inr (by simp [s', a'])⟩
    exact_mod_cast temporalDist_eq_one_of_adj hadj'
  have hsum_drop : ∑ w : V, (temporalDist (commTemporalGraph s') w v : ℝ) + 2 ≤
      ∑ w : V, (temporalDist (commTemporalGraph s) w v : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s') w v : ℝ)) (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ
        (fun w ↦ (temporalDist (commTemporalGraph s) w v : ℝ)) (Finset.mem_univ u)]
    have hrest : ∑ w ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s') w v : ℝ) ≤
        ∑ w ∈ Finset.univ.erase u, (temporalDist (commTemporalGraph s) w v : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn_s w v)
      have hd := (temporalDist_le_length
        (⟨⟨p.steps, p.end_eq, validSteps_update_insert s v u 0 w p.steps p.valid,
          p.strict_times⟩, p.nodup_verts⟩ :
          TemporalPath (commTemporalGraph s') w v)).trans_eq hp
      exact_mod_cast hd
    have h3R : (3 : ℝ) ≤ (temporalDist (commTemporalGraph s) u v : ℝ) := by exact_mod_cast hge3
    linarith
  nlinarith

/-- Helper: in any deviation `s' = Function.update (paperK2mProfile n hn) v a`, the total distance
from (or to) `v` satisfies the bipartisan lower bound showing `paperK2mProfile n hn` is a Nash
equilibrium for ALL `1 ≤ α ≤ 2` (`main.tex:584-593`). -/
private lemma k2m_deviation_bound {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) {n : ℕ} (hn : 4 ≤ n)
    (v : Fin n) (a : Strategy (Fin n))
    (dist_s dist_s' : Fin n → ℕ)
    (hdist_s_self : dist_s v = 0)
    (hdist_s'_self : dist_s' v = 0)
    (hdist_s_adj : ∀ w : Fin n, (completeBipartiteK2m n).Adj v w → dist_s w = 1)
    (hdist_s_nadj : ∀ w : Fin n, w ≠ v → ¬ (completeBipartiteK2m n).Adj v w → dist_s w = 2)
    (hdist_s'_pos : ∀ w : Fin n, w ≠ v → 1 ≤ dist_s' w)
    (hdist_s'_nadj : ∀ w : Fin n, w ≠ v →
      ¬ (commTemporalGraph (Function.update (paperK2mProfile n hn) v a)).graph.Adj v w →
      2 ≤ dist_s' w)
    (hdist_s'_three : ∀ w : Fin n, w ≠ v →
      ¬ (commTemporalGraph (Function.update (paperK2mProfile n hn) v a)).graph.Adj v w →
      (∀ z : Fin n,
        (commTemporalGraph (Function.update (paperK2mProfile n hn) v a)).graph.Adj v z →
        ¬ (commTemporalGraph (Function.update (paperK2mProfile n hn) v a)).graph.Adj z w) →
      3 ≤ dist_s' w) :
    α * ((paperK2mProfile n hn v).card : ℝ) + ∑ w : Fin n, (dist_s w : ℝ) ≤
      α * (a.card : ℝ) + ∑ w : Fin n, (dist_s' w : ℝ) := by
  classical
  let s := paperK2mProfile n hn
  let s' := Function.update s v a
  let N_all : Finset (Fin n) :=
    Finset.univ.filter (fun w : Fin n ↦ (completeBipartiteK2m n).Adj v w)
  let N_keep : Finset (Fin n) :=
    Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ∃ t : ℕ, (v, t) ∈ s w)
  let N_owned : Finset (Fin n) :=
    Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ∃ t : ℕ, (w, t) ∈ s v)
  have hdisj : Disjoint N_keep N_owned := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨_, t1, ht1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, t2, ht2⟩ := (Finset.mem_filter.mp h2).2
    have hlab1 : t1 ∈ (commTemporalGraph s).labels s(v, w) :=
      (mem_commTemporalGraph_labels s).mpr ⟨(Finset.mem_filter.mp h1).2.1.symm, Or.inr ht1⟩
    have hlab2 : t2 ∈ (commTemporalGraph s).labels s(v, w) :=
      (mem_commTemporalGraph_labels s).mpr ⟨(Finset.mem_filter.mp h1).2.1.symm, Or.inl ht2⟩
    have hcard1 := isSimpleLabelling_paperK2m hn s(v,
      w) ((commTemporalGraph s).adj_of_mem_labels hlab1)
    have hteq : t1 = t2 := Finset.card_le_one.mp hcard1.le t1 hlab1 t2 hlab2
    subst hteq
    exact noDoubleBought_paperK2m hn v w t1 ht2 ht1
  have hunion : N_all = N_keep ∪ N_owned := by
    ext w
    simp only [N_all, N_keep, N_owned, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    rw [← commGraph_paperK2m hn, commTemporalGraph_adj]
    constructor
    · rintro ⟨hvw, t, h1 | h2⟩
      · exact Or.inr ⟨hvw.symm, t, h1⟩
      · exact Or.inl ⟨hvw.symm, t, h2⟩
    · rintro (⟨hwv, t, ht⟩ | ⟨hwv, t, ht⟩)
      · exact ⟨hwv.symm, t, Or.inr ht⟩
      · exact ⟨hwv.symm, t, Or.inl ht⟩
  have howned_card : N_owned.card = (s v).card := by
    have himg : N_owned = (s v).image Prod.fst := by
      ext w
      simp only [N_owned, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists]
      constructor
      · rintro ⟨_, t, ht⟩; exact ⟨w, t, ht, rfl⟩
      · rintro ⟨w', t, ht, rfl⟩
        exact ⟨fun heq ↦ noSelfLoops_paperK2m hn v t (heq ▸ ht), t, ht⟩
    rw [himg]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have hp₁' : p₁ ∈ s v := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ s v := Finset.mem_coe.mp hp₂
    have hne : v ≠ p₁.1 := fun h ↦ noSelfLoops_paperK2m hn v p₁.2 (h ▸ hp₁')
    have hl1 : p₁.2 ∈ (commTemporalGraph s).labels s(v, p₁.1) :=
      (mem_commTemporalGraph_labels s).mpr ⟨hne, Or.inl hp₁'⟩
    have hl2 : p₂.2 ∈ (commTemporalGraph s).labels s(v, p₁.1) :=
      (mem_commTemporalGraph_labels s).mpr ⟨hne, Or.inl (heq ▸ hp₂')⟩
    have hcard1 := isSimpleLabelling_paperK2m hn s(v, p₁.1)
      ((commTemporalGraph s).adj_of_mem_labels hl1)
    exact Prod.ext heq (Finset.card_le_one.mp hcard1.le p₁.2 hl1 p₂.2 hl2)
  -- Compute `∑ dist_s w = 2 * (n - 1) - N_all.card`.
  have hsum_s : ∑ w : Fin n, (dist_s w : ℝ) = 2 * ((n : ℝ) - 1) - (N_all.card : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdist_s_self, Nat.cast_zero, zero_add]
    have hsplit : ∑ w ∈ Finset.univ.erase v, (dist_s w : ℝ) =
        ∑ w ∈ N_all, (1 : ℝ) + ∑ w ∈ (Finset.univ.erase v) \ N_all, (2 : ℝ) := by
      have hsub : N_all ⊆ Finset.univ.erase v := fun w hw ↦
        Finset.mem_erase.mpr ⟨((completeBipartiteK2m n).ne_of_adj (Finset.mem_filter.mp hw).2).symm,
          Finset.mem_univ w⟩
      rw [← Finset.sum_sdiff hsub, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        exact_mod_cast hdist_s_adj w (Finset.mem_filter.mp hw).2
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hw
        exact_mod_cast hdist_s_nadj w hw.1.1 (fun h ↦ hw.2 ⟨Finset.mem_univ w, h⟩)
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hsub : N_all ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨((completeBipartiteK2m n).ne_of_adj (Finset.mem_filter.mp hw).2).symm,
        Finset.mem_univ w⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    have hcR : (((Finset.univ.erase v \ N_all).card : ℝ)) + (N_all.card : ℝ) = (n : ℝ) - 1 := by
      have h1 : (((Finset.univ.erase v \ N_all).card + N_all.card : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)] at h1
      simpa using h1
    linarith
  -- Neighbors of `v` in `s'` are `N_keep ∪ N_a`, where `N_a ⊆ a.image Prod.fst` has `|N_a| ≤ |a|`.
  let N_s' : Finset (Fin n) :=
    Finset.univ.filter (fun w : Fin n ↦ (commTemporalGraph s').graph.Adj v w)
  have hNs'_sub : N_s' ⊆ N_keep ∪ a.image Prod.fst := by
    intro w hw
    have hadj := (commTemporalGraph_adj s').mp (Finset.mem_filter.mp hw).2
    rcases hadj with ⟨hvw, t, h1 | h2⟩
    · simp only [s', Function.update_self] at h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, t), h1, rfl⟩)
    · simp only [s', Function.update_of_ne hvw.symm] at h2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw.symm, t, h2⟩)
  have hNs'_card : N_s'.card ≤ N_keep.card + a.card :=
    (Finset.card_le_card hNs'_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  -- General lower bound `∑ dist_s' w ≥ 2 * (n - 1) - N_s'.card`!
  have hsum_s'_base : 2 * ((n : ℝ) - 1) - (N_s'.card : ℝ) ≤ ∑ w : Fin n, (dist_s' w : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdist_s'_self, Nat.cast_zero, zero_add]
    have hsub : N_s' ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨((commTemporalGraph s').graph.ne_of_adj
        (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ w⟩
    rw [← Finset.sum_sdiff hsub]
    have h1 : (N_s'.card : ℝ) ≤ ∑ w ∈ N_s', (dist_s' w : ℝ) := by
      calc (N_s'.card : ℝ) = ∑ _w ∈ N_s', (1 : ℝ) := by simp
        _ ≤ ∑ w ∈ N_s', (dist_s' w : ℝ) := Finset.sum_le_sum fun w hw ↦ by
            exact_mod_cast hdist_s'_pos w (Finset.ne_of_mem_erase (hsub hw))
    have h2 : 2 * (((Finset.univ.erase v \ N_s').card : ℝ)) ≤
        ∑ w ∈ Finset.univ.erase v \ N_s', (dist_s' w : ℝ) := by
      calc 2 * (((Finset.univ.erase v \ N_s').card : ℝ)) =
            ∑ _w ∈ Finset.univ.erase v \ N_s', (2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ w ∈ Finset.univ.erase v \ N_s', (dist_s' w : ℝ) := Finset.sum_le_sum fun w hw ↦ by
            rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hw
            exact_mod_cast hdist_s'_nadj w hw.1.1 (fun h ↦ hw.2 ⟨Finset.mem_univ w, h⟩)
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    have hcR : (((Finset.univ.erase v \ N_s').card : ℝ)) + (N_s'.card : ℝ) = (n : ℝ) - 1 := by
      have h1' : (((Finset.univ.erase v \ N_s').card + N_s'.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)] at h1'
      simpa using h1'
    linarith
  have hNall_card : N_all.card = N_keep.card + (s v).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, howned_card]
  -- Case 1: `(s v).card ≤ a.card` — handled immediately by the base bound!
  by_cases hge : (s v).card ≤ a.card
  · have hgeR : ((s v).card : ℝ) ≤ (a.card : ℝ) := by exact_mod_cast hge
    have hN_ineq : (N_s'.card : ℝ) ≤ (N_all.card : ℝ) + ((a.card : ℝ) - ((s v).card : ℝ)) := by
      have : N_s'.card + (s v).card ≤ N_all.card + a.card := by omega
      have hR : (N_s'.card : ℝ) + ((s v).card : ℝ) ≤ (N_all.card : ℝ) + (a.card : ℝ) := by
        exact_mod_cast this
      linarith
    nlinarith
  -- Case 2: `a.card < (s v).card`!
  -- Helper: adding one extra vertex `w₀ ∉ N_s'` (`w₀ ≠ v`) with `3 ≤ dist_s' w₀` raises the
  -- lower bound by `+1`!
  have hsum_s'_plus_one : ∀ w₀ : Fin n, w₀ ≠ v → w₀ ∉ N_s' → 3 ≤ dist_s' w₀ →
      2 * ((n : ℝ) - 1) - (N_s'.card : ℝ) + 1 ≤ ∑ w : Fin n, (dist_s' w : ℝ) := by
    intro w₀ hw0v hw0_not h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdist_s'_self, Nat.cast_zero, zero_add]
    have hsub : N_s' ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨((commTemporalGraph s').graph.ne_of_adj
        (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ w⟩
    rw [← Finset.sum_sdiff hsub]
    have h1 : (N_s'.card : ℝ) ≤ ∑ w ∈ N_s', (dist_s' w : ℝ) := by
      calc (N_s'.card : ℝ) = ∑ _w ∈ N_s', (1 : ℝ) := by simp
        _ ≤ ∑ w ∈ N_s', (dist_s' w : ℝ) := Finset.sum_le_sum fun w hw ↦ by
            exact_mod_cast hdist_s'_pos w (Finset.ne_of_mem_erase (hsub hw))
    have hw0_in : w₀ ∈ Finset.univ.erase v \ N_s' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw0v, Finset.mem_univ w₀⟩, hw0_not⟩
    have h2 : 2 * (((Finset.univ.erase v \ N_s').card : ℝ)) + 1 ≤
        ∑ w ∈ Finset.univ.erase v \ N_s', (dist_s' w : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hw0_in]
      have hrest : 2 * (((Finset.univ.erase v \ N_s').erase w₀).card : ℝ) ≤
          ∑ w ∈ (Finset.univ.erase v \ N_s').erase w₀, (dist_s' w : ℝ) := by
        calc 2 * (((Finset.univ.erase v \ N_s').erase w₀).card : ℝ) =
              ∑ _w ∈ (Finset.univ.erase v \ N_s').erase w₀, (2 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ w ∈ (Finset.univ.erase v \ N_s').erase w₀, (dist_s' w : ℝ) :=
              Finset.sum_le_sum fun w hw ↦ by
                have hwm := Finset.mem_of_mem_erase hw
                rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hwm
                exact_mod_cast hdist_s'_nadj w hwm.1.1 (fun h ↦ hwm.2 ⟨Finset.mem_univ w, h⟩)
      have herase := Finset.card_erase_add_one hw0_in
      have heraseR : ((((Finset.univ.erase v \ N_s').erase w₀).card : ℝ)) + 1 =
          ((Finset.univ.erase v \ N_s').card : ℝ) := by exact_mod_cast herase
      have h3R : (3 : ℝ) ≤ (dist_s' w₀ : ℝ) := by exact_mod_cast h3
      linarith
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    have hcR : (((Finset.univ.erase v \ N_s').card : ℝ)) + (N_s'.card : ℝ) = (n : ℝ) - 1 := by
      have h1' : (((Finset.univ.erase v \ N_s').card + N_s'.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)] at h1'
      simpa using h1'
    linarith
  -- Notice: for ANY `z ≠ v` and `w ≠ v`, `s'` agrees with `s` (`completeBipartiteK2m n`) on `s(z,
  -- w)`!
  have hadj_other : ∀ {z w : Fin n}, z ≠ v → w ≠ v →
      ((commTemporalGraph s').graph.Adj z w ↔ (completeBipartiteK2m n).Adj z w) := by
    intro z w hzv hwv
    rw [← commGraph_paperK2m hn, commTemporalGraph_adj, commTemporalGraph_adj]
    simp only [s', Function.update_of_ne hzv, Function.update_of_ne hwv]
    rfl
  have hcard_sv := card_paperK2mProfile hn v
  by_cases h1 : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 1
  · -- `|s v| = 1`, so `a.card = 0` (`a = ∅`), and `N_s' = N_keep`!
    simp only [h1, ↓reduceIte] at hcard_sv
    change (s v).card = 1 at hcard_sv
    have ha0 : a.card = 0 := by omega
    have ha_emp : a = ∅ := Finset.card_eq_zero.mp ha0
    -- Pick the unique owned neighbor `w₀ ∈ N_owned`!
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < N_owned.card)
    have hw0_adj_orig : (completeBipartiteK2m n).Adj v w₀ := by
      have : w₀ ∈ N_all := by rw [hunion]; exact Finset.mem_union_right _ hw₀
      exact (Finset.mem_filter.mp this).2
    have hw0_ne : w₀ ≠ v := ((completeBipartiteK2m n).ne_of_adj hw0_adj_orig).symm
    have hw0_not_Ns' : w₀ ∉ N_s' := fun hmem ↦ by
      have hsub' := hNs'_sub hmem
      rw [ha_emp, Finset.image_empty, Finset.union_empty] at hsub'
      exact Finset.disjoint_left.mp hdisj hsub' hw₀
    -- Every neighbor `z` of `v` in `s'` is in `N_keep ⊆ N_all` (opposite side from `v`), so `z` is
    -- on the SAME side as `w₀` in `completeBipartiteK2m n`, hence `¬ Adj z w₀`!
    have hno2 : ∀ z : Fin n, (commTemporalGraph s').graph.Adj v z →
        ¬ (commTemporalGraph s').graph.Adj z w₀ := by
      intro z hvz hzw
      have hz_ne : z ≠ v := ((commTemporalGraph s').graph.ne_of_adj hvz).symm
      have hz_keep : z ∈ N_keep := by
        have hsub' := hNs'_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz⟩)
        simpa [ha_emp] using hsub'
      have hz_adj_orig : (completeBipartiteK2m n).Adj v z := by
        have : z ∈ N_all := by rw [hunion]; exact Finset.mem_union_left _ hz_keep
        exact (Finset.mem_filter.mp this).2
      have hzw_orig : (completeBipartiteK2m n).Adj z w₀ := (hadj_other hz_ne hw0_ne).mp hzw
      rw [completeBipartiteK2m_adj] at hw0_adj_orig hz_adj_orig hzw_orig
      omega
    have h3 : 3 ≤ dist_s' w₀ :=
      hdist_s'_three w₀ hw0_ne (fun h ↦ hw0_not_Ns' (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
        h⟩)) hno2
    have hlb := hsum_s'_plus_one w₀ hw0_ne hw0_not_Ns' h3
    have hNs'_eq : (N_s'.card : ℝ) ≤ (N_all.card : ℝ) - 1 := by
      have : N_s'.card + 1 ≤ N_all.card := by omega
      have hR : (N_s'.card : ℝ) + 1 ≤ (N_all.card : ℝ) := by exact_mod_cast this
      linarith
    rw [hcard_sv, ha0]
    push_cast
    linarith
  · -- `2 < v.1 < n - 1`: `|s v| = 2`, `N_keep = ∅`, `N_all = {0, 1}`!
    simp only [h1, ↓reduceIte] at hcard_sv
    change (s v).card = 2 at hcard_sv
    have hv_mid : 2 < v.1 ∧ v.1 < n - 1 := by omega
    have hNkeep_emp : N_keep = ∅ := by
      have hNall_eq : N_all = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
        ext w
        simp only [N_all, Finset.mem_filter, Finset.mem_univ, true_and, completeBipartiteK2m_adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      have hNall2 : N_all.card = 2 := by
        rw [hNall_eq, Finset.card_pair (by simp [Fin.ext_iff])]
      exact Finset.card_eq_zero.mp (by omega)
    have ha_le1 : a.card ≤ 1 := by omega
    -- Subcase `a.card = 0`: `N_s' = ∅`, so EVERY `w ≠ v` has `dist_s' w ≥ 3`! (Since `n ≥ 5`, `n -
    -- 1 ≥ 4`.)
    by_cases ha0 : a.card = 0
    · have ha_emp : a = ∅ := Finset.card_eq_zero.mp ha0
      have hNs'_emp : N_s' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have := hNs'_sub hw
        simp [hNkeep_emp, ha_emp] at this
      have h3_all : ∀ w : Fin n, w ≠ v → 3 ≤ dist_s' w := fun w hwv ↦
        hdist_s'_three w hwv
          (fun h ↦ by have : w ∈ N_s' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩; simp [hNs'_emp] at this)
          (fun z hvz _ ↦ by have : z ∈ N_s' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz⟩; simp [hNs'_emp] at this)
      have hsum3 : 3 * ((n : ℝ) - 1) ≤ ∑ w : Fin n, (dist_s' w : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdist_s'_self, Nat.cast_zero, zero_add]
        calc 3 * ((n : ℝ) - 1) = ∑ _w ∈ Finset.univ.erase v, (3 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          _ ≤ ∑ w ∈ Finset.univ.erase v, (dist_s' w : ℝ) :=
              Finset.sum_le_sum fun w hw ↦ by exact_mod_cast h3_all w (Finset.ne_of_mem_erase hw)
      have hNall2 : N_all.card = 2 := by rw [hNall_card, hNkeep_emp, Finset.card_empty, hcard_sv]
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
      rw [hcard_sv, ha0, hsum_s, hNall2]
      push_cast
      nlinarith
    · -- Subcase `a.card = 1`: `a = {(w₁, t₁)}`, so `N_s' ⊆ {w₁}`!
      have ha1 : a.card = 1 := by omega
      obtain ⟨⟨w₁, t₁⟩, ha_eq⟩ := Finset.card_eq_one.mp ha1
      have hNs'_sub_w1 : N_s' ⊆ {w₁} := by
        intro w hw
        have := hNs'_sub hw
        simpa [hNkeep_emp, ha_eq] using this
      -- Pick a vertex `w₀ ≠ v, w₁` such that `¬ (completeBipartiteK2m n).Adj w₁ w₀`!
      -- If `w₁.1 < 2`, pick the OTHER hub (`1 - w₁.1`); if `2 ≤ w₁.1`, pick ANY side vertex `w₀ ≠
      -- v, w₁`
      -- (exists since `n ≥ 5`, e.g., `2` or `n - 1`!).
      have hex_w0 : ∃ w₀ : Fin n, w₀ ≠ v ∧ w₀ ≠ w₁ ∧ ¬ (completeBipartiteK2m n).Adj w₁ w₀ := by
        by_cases hw1 : w₁.1 < 2
        · by_cases hw10 : w₁.1 = 0
          · refine ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega,
              by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
            rw [completeBipartiteK2m_adj]; dsimp only; omega
          · refine ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega,
              by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
            rw [completeBipartiteK2m_adj]; dsimp only; omega
        · by_cases hw12 : w₁.1 = 2
          · refine ⟨⟨n - 1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega,
              by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
            rw [completeBipartiteK2m_adj]; dsimp only; omega
          · refine ⟨⟨2, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega,
              by intro h; have := congrArg Fin.val h; simp at this; omega, ?_⟩
            rw [completeBipartiteK2m_adj]; dsimp only; omega
      rcases hex_w0 with ⟨w₀, hw0v, hw0w1, hno_adj⟩
      have hw0_not_Ns' : w₀ ∉ N_s' := fun h ↦ hw0w1 (Finset.mem_singleton.mp (hNs'_sub_w1 h))
      have h3 : 3 ≤ dist_s' w₀ := by
        refine hdist_s'_three w₀ hw0v
          (fun h ↦ hw0_not_Ns' (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, h⟩)) ?_
        intro z hvz hzw
        have hzw1 : z = w₁ := Finset.mem_singleton.mp
          (hNs'_sub_w1 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz⟩))
        subst hzw1
        have hz_ne : z ≠ v := ((commTemporalGraph s').graph.ne_of_adj hvz).symm
        exact hno_adj ((hadj_other hz_ne hw0v).mp hzw)
      have hlb := hsum_s'_plus_one w₀ hw0v hw0_not_Ns' h3
      have hNall2 : N_all.card = 2 := by rw [hNall_card, hNkeep_emp, Finset.card_empty, hcard_sv]
      have hNs'_le1 : (N_s'.card : ℝ) ≤ 1 := by
        have : N_s'.card ≤ 1 := (Finset.card_le_card hNs'_sub_w1).trans (by simp)
        exact_mod_cast this
      rw [hcard_sv, ha1, hsum_s, hNall2]
      push_cast
      linarith

/-- For `1 ≤ α ≤ 2` and `n ≥ 4`, `paperK2mProfile n hn` is an out-Nash equilibrium (`c⁺`)
(`main.tex:584-593`). -/
theorem isOutNash_paperK2m_of_one_le_le_two {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {n : ℕ} (hn : 4 ≤ n) :
    IsOutNash α (paperK2mProfile n hn) := by
  intro v a
  let s := paperK2mProfile n hn
  let s' := Function.update s v a
  by_cases hreach : ∀ w : Fin n, Nonempty (TemporalPath (commTemporalGraph s') v w)
  · have hconn_s := temporallyConnected_paperK2m hn
    rw [outPlayerECost_eq_ofReal (by linarith) (hconn_s v),
      outPlayerECost_eq_ofReal (by linarith) hreach,
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg (by linarith) _ _),
      outPlayerCost_eq, outPlayerCost_eq]
    simp only [s', Function.update_self]
    refine k2m_deviation_bound hα1 hα2 hn v a
      (fun w ↦ temporalDist (commTemporalGraph s) v w)
      (fun w ↦ temporalDist (commTemporalGraph s') v w)
      (temporalDist_self _ v) (temporalDist_self _ v)
      (fun w hadj ↦ temporalDist_eq_one_of_adj (by rw [commGraph_paperK2m hn]; exact hadj))
      (fun w hwv hnadj ↦ le_antisymm (temporalDist_le_two_paperK2m hn v w)
        (two_le_temporalDist_of_not_adj (hconn_s v w) hwv.symm
          (by rw [commGraph_paperK2m hn]; exact hnadj)))
      (fun w hwv ↦ one_le_temporalDist_of_ne (hreach w) hwv.symm)
      (fun w hwv hnadj ↦ two_le_temporalDist_of_not_adj (hreach w) hwv.symm hnadj)
      (fun w hwv hnadj hno2 ↦ ?_)
    obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hreach w)
    rw [← hp]
    cases hsteps : p.steps with
    | nil =>
      have hend := p.end_eq; rw [hsteps] at hend; exact absurd hend hwv.symm
    | cons hd tl =>
      rcases hd with ⟨z, t₁⟩
      have hv := p.valid; rw [hsteps] at hv
      have hadj1 := (commTemporalGraph s').adj_of_mem_labels hv.1
      cases tl with
      | nil =>
        have hzw : z = w := by have hend := p.end_eq; rw [hsteps] at hend; exact hend
        exact absurd (hzw ▸ hadj1) hnadj
      | cons hd2 tl2 =>
        rcases hd2 with ⟨z₂, t₂⟩
        cases tl2 with
        | nil =>
          have hz2w : z₂ = w := by have hend := p.end_eq; rw [hsteps] at hend; exact hend
          have hadj2 := (commTemporalGraph s').adj_of_mem_labels hv.2.1
          exact absurd (hz2w ▸ hadj2) (hno2 z hadj1)
        | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps]
  · have htop : outPlayerECost α s' v = ⊤ := by
      by_contra hne; exact hreach (outPlayerECost_ne_top_iff.mp hne)
    rw [htop]; exact le_top

/-- For `1 ≤ α ≤ 2` and `n ≥ 4`, `paperK2mProfile n hn` is also an in-Nash equilibrium (`c⁻`)
(`main.tex:584-593`). -/
theorem isInNash_paperK2m_of_one_le_le_two {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {n : ℕ} (hn : 4 ≤ n) :
    IsInNash α (paperK2mProfile n hn) := by
  intro v a
  let s := paperK2mProfile n hn
  let s' := Function.update s v a
  by_cases hreach : ∀ w : Fin n, Nonempty (TemporalPath (commTemporalGraph s') w v)
  · have hconn_s := temporallyConnected_paperK2m hn
    rw [inPlayerECost_eq_ofReal (by linarith) (fun w ↦ hconn_s w v),
      inPlayerECost_eq_ofReal (by linarith) hreach,
      ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg (by linarith) _ _),
      inPlayerCost_eq, inPlayerCost_eq]
    simp only [s', Function.update_self]
    refine k2m_deviation_bound hα1 hα2 hn v a
      (fun w ↦ temporalDist (commTemporalGraph s) w v)
      (fun w ↦ temporalDist (commTemporalGraph s') w v)
      (temporalDist_self _ v) (temporalDist_self _ v)
      (fun w hadj ↦ temporalDist_eq_one_of_adj (by rw [commGraph_paperK2m hn]; exact hadj.symm))
      (fun w hwv hnadj ↦ le_antisymm (temporalDist_le_two_paperK2m hn w v)
        (two_le_temporalDist_of_not_adj (hconn_s w v) hwv
          (by rw [commGraph_paperK2m hn]; exact fun h ↦ hnadj h.symm)))
      (fun w hwv ↦ one_le_temporalDist_of_ne (hreach w) hwv)
      (fun w hwv hnadj ↦ two_le_temporalDist_of_not_adj (hreach w) hwv (fun h ↦ hnadj h.symm))
      (fun w hwv hnadj hno2 ↦ ?_)
    obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hreach w)
    rw [← hp]
    cases hsteps : p.steps with
    | nil =>
      have hend := p.end_eq; rw [hsteps] at hend; exact absurd hend hwv
    | cons hd tl =>
      rcases hd with ⟨z, t₁⟩
      have hv := p.valid; rw [hsteps] at hv
      have hadj1 := (commTemporalGraph s').adj_of_mem_labels hv.1
      cases tl with
      | nil =>
        have hzv : z = v := by have hend := p.end_eq; rw [hsteps] at hend; exact hend
        exact absurd (hzv ▸ hadj1).symm hnadj
      | cons hd2 tl2 =>
        rcases hd2 with ⟨z₂, t₂⟩
        cases tl2 with
        | nil =>
          have hz2v : z₂ = v := by have hend := p.end_eq; rw [hsteps] at hend; exact hend
          have hadj2 := (commTemporalGraph s').adj_of_mem_labels hv.2.1
          exact absurd hadj1.symm (hno2 z (hz2v ▸ hadj2).symm)
        | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps]
  · have htop : inPlayerECost α s' v = ⊤ := by
      by_contra hne; exact hreach (inPlayerECost_ne_top_iff.mp hne)
    rw [htop]; exact le_top

/-- Exact `PoA` formula for `1 ≤ α < 2` and `n ≥ 4` (`main.tex:578-582`), under both `c⁺` and
`c⁻`: `PoA(α, n) = (4 n² + 4 (α - 3) n - 8 α + 16) / ((α + 2) n² - (α + 2) n)`. -/
theorem poA_eq_k2m_ratio_of_one_le_lt_two {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {n : ℕ} (hn : 4 ≤ n) :
    priceOfAnarchyOut α (Fin n) =
      (4 * (n : ℝ) ^ 2 + 4 * (α - 3) * (n : ℝ) - 8 * α + 16) /
        ((α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ)) ∧
    priceOfAnarchyIn α (Fin n) =
      (4 * (n : ℝ) ^ 2 + 4 * (α - 3) * (n : ℝ) - 8 * α + 16) /
        ((α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ)) := by
  let W : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1) + (α - 2) * (2 * (n : ℝ) - 4)
  have hW_nonneg : 0 ≤ W := by
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [W]; nlinarith
  have hbound : ∀ {s : Profile (Fin n)},
      (commTemporalGraph s).TemporallyConnected → s.NoSelfLoops → s.NoDoubleBought →
      (commTemporalGraph s).IsSimpleLabelling →
      (∀ u v, temporalDist (commTemporalGraph s) u v ≤ 2) →
      socialCost α s ≤ W := by
    intro s hconn hloop hdbl hsimp hdiam
    classical
    rw [socialCost_eq_graphCost hloop hdbl, graphCost_eq]
    have hsumR := (sum_temporalDist_eq_iff_diam_le_two hconn).mpr hdiam
    rw [Fintype.card_fin, ← (commTemporalGraph s).graph.coe_edgeFinset,
      Set.ncard_coe_finset, Nat.cast_sub (by omega : 1 ≤ n)] at hsumR
    have htot := (commTemporalGraph s).totalLabels_eq_card_edgeFinset_of_simple hsimp
    have hlb := two_mul_card_sub_four_le_totalLabels (by simpa using hn) hconn
    rw [Fintype.card_fin, htot] at hlb
    have hlbR : 2 * (n : ℝ) - 4 ≤ ((commTemporalGraph s).graph.edgeFinset.card : ℝ) := by
      have hc : ((2 * n - 4 : ℕ) : ℝ) ≤ ((commTemporalGraph s).graph.edgeFinset.card : ℝ) := by
        exact_mod_cast hlb
      rw [Nat.cast_sub (by omega : 4 ≤ 2 * n)] at hc
      simpa using hc
    rw [htot, hsumR]
    dsimp only [W]
    push_cast
    nlinarith
  have hworst_out : worstOutNashECost α (Fin n) = ENNReal.ofReal W := by
    apply le_antisymm
    · refine worstOutNashECost_le fun s hs ↦ ?_
      rw [socialECost_eq_ofReal (by linarith) hs.temporallyConnected]
      exact ENNReal.ofReal_le_ofReal (hbound hs.temporallyConnected (hs.noSelfLoops (by linarith))
        (hs.noDoubleBought (by linarith)) (hs.isSimpleLabelling (by linarith))
        (hs.temporalDist_le_two_of_lt_two (by linarith) hα2))
    · have hne := isOutNash_paperK2m_of_one_le_le_two hα1 hα2.le hn
      calc ENNReal.ofReal W = socialECost α (paperK2mProfile n hn) := by
            rw [socialECost_eq_ofReal (by linarith) (temporallyConnected_paperK2m hn),
              socialCost_paperK2m α hn]
        _ ≤ worstOutNashECost α (Fin n) := le_worstOutNashECost hne
  have hworst_in : worstInNashECost α (Fin n) = ENNReal.ofReal W := by
    apply le_antisymm
    · refine worstInNashECost_le fun s hs ↦ ?_
      rw [socialECost_eq_ofReal (by linarith) hs.temporallyConnected]
      exact ENNReal.ofReal_le_ofReal (hbound hs.temporallyConnected (hs.noSelfLoops (by linarith))
        (hs.noDoubleBought (by linarith)) (hs.isSimpleLabelling (by linarith))
        (hs.temporalDist_le_two_of_lt_two (by linarith) hα2))
    · have hne := isInNash_paperK2m_of_one_le_le_two hα1 hα2.le hn
      calc ENNReal.ofReal W = socialECost α (paperK2mProfile n hn) := by
            rw [socialECost_eq_ofReal (by linarith) (temporallyConnected_paperK2m hn),
              socialCost_paperK2m α hn]
        _ ≤ worstInNashECost α (Fin n) := le_worstInNashECost hne
  have hopt := optSocialCost_of_le_two (by linarith) hα2.le (by omega : 1 ≤ n)
  have hratio : W / optSocialCost α (Fin n) =
      (4 * (n : ℝ) ^ 2 + 4 * (α - 3) * (n : ℝ) - 8 * α + 16) /
        ((α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ)) := by
    rw [hopt]
    have hden1 : (α / 2 + 1) * (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    have hden2 : (α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ) ≠ 0 := by
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [div_eq_div_iff hden1 hden2]
    dsimp only [W]
    ring
  rw [priceOfAnarchyOut_eq, priceOfAnarchyIn_eq, hworst_out, hworst_in,
    ENNReal.toReal_ofReal hW_nonneg]
  exact ⟨hratio, hratio⟩

/-- Strict upper bound `PoA(α, n) < 4 / 3` for `1 ≤ α < 2` and `n ≥ 4` (`main.tex:362, 387`). -/
theorem poA_lt_four_thirds_of_one_le_lt_two {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {n : ℕ} (hn : 4 ≤ n) :
    priceOfAnarchyOut α (Fin n) < 4 / 3 ∧ priceOfAnarchyIn α (Fin n) < 4 / 3 := by
  have ⟨hout, hin⟩ := poA_eq_k2m_ratio_of_one_le_lt_two hα1 hα2 hn
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ) := by nlinarith
  have hstrict : (4 * (n : ℝ) ^ 2 + 4 * (α - 3) * (n : ℝ) - 8 * α + 16) /
      ((α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ)) < 4 / 3 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    have hdiff : 4 * ((α + 2) * (n : ℝ) ^ 2 - (α + 2) * (n : ℝ)) -
        3 * (4 * (n : ℝ) ^ 2 + 4 * (α - 3) * (n : ℝ) - 8 * α + 16) =
        4 * (α - 1) * (((n : ℝ) - 2) ^ 2 + 2) + 12 * ((n : ℝ) - 2) := by ring
    have hpos : 0 < 4 * (α - 1) * (((n : ℝ) - 2) ^ 2 + 2) + 12 * ((n : ℝ) - 2) := by nlinarith
    linarith
  exact ⟨hout.symm ▸ hstrict, hin.symm ▸ hstrict⟩

/-- Asymptotic tightness at `α = 1`: `PoA(1, n) → 4 / 3` as `n → ∞` under both `c⁺` and `c⁻`
(`main.tex:362, 387`). -/
theorem tendsto_poA_one_four_thirds :
    Tendsto (fun n : ℕ ↦ priceOfAnarchyOut 1 (Fin n)) atTop (𝓝 (4 / 3 : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ priceOfAnarchyIn 1 (Fin n)) atTop (𝓝 (4 / 3 : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (4 * (n : ℝ) ^ 2 + 4 * ((1 : ℝ) - 3) * (n : ℝ) - 8 * 1 + 16) /
        (((1 : ℝ) + 2) * (n : ℝ) ^ 2 - ((1 : ℝ) + 2) * (n : ℝ))) atTop (𝓝 (4 / 3 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * ((n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using hinv.mul hinv
    have hnum : Tendsto (fun n : ℕ ↦ (4 : ℝ) - 8 * ((n : ℝ))⁻¹ + 8 * (((n : ℝ))⁻¹ * ((n : ℝ))⁻¹))
        atTop (𝓝 (4 : ℝ)) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hinv2)
    have hden : Tendsto (fun n : ℕ ↦ (3 : ℝ) - 3 * ((n : ℝ))⁻¹) atTop (𝓝 (3 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hdiv := hnum.div hden (by norm_num)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hden0 : 3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    simp only [Pi.div_apply]
    field_simp [hn0, hden0]
    ring
  refine ⟨hlim.congr' ?_, hlim.congr' ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    exact (poA_eq_k2m_ratio_of_one_le_lt_two le_rfl (by norm_num) hn).1.symm
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    exact (poA_eq_k2m_ratio_of_one_le_lt_two le_rfl (by norm_num) hn).2.symm

/-- At the threshold `α = 2`, `paperK2mProfile n hn` is both socially optimal and a Nash
equilibrium (`Out` and `In`), so `PoS⁺(2, n) = PoS⁻(2, n) = 1` for all `n ≥ 4`. -/
theorem poS_eq_one_at_two {n : ℕ} (hn : 4 ≤ n) :
    priceOfStabilityOut 2 (Fin n) = 1 ∧ priceOfStabilityIn 2 (Fin n) = 1 := by
  have hopt := optSocialCost_of_two_le (α := 2) le_rfl hn
  have hopt_pos : 0 < optSocialCost 2 (Fin n) :=
    optSocialCost_pos (by norm_num) (by simpa using (by omega : 2 ≤ n))
  have hcost : socialCost 2 (paperK2mProfile n hn) = optSocialCost 2 (Fin n) := by
    rw [socialCost_paperK2m 2 hn, hopt]
  have hout_ne := isOutNash_paperK2m_of_one_le_le_two (α := 2) (by norm_num) le_rfl hn
  have hin_ne := isInNash_paperK2m_of_one_le_le_two (α := 2) (by norm_num) le_rfl hn
  have hle_out : priceOfStabilityOut 2 (Fin n) ≤ 1 := by
    have h1 := bestOutNashECost_le hout_ne
    rw [socialECost_eq_ofReal (by norm_num) (temporallyConnected_paperK2m hn), hcost] at h1
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal hopt_pos.le] at hr
    rw [priceOfStabilityOut_eq]
    exact (div_le_one hopt_pos).mpr hr
  have hle_in : priceOfStabilityIn 2 (Fin n) ≤ 1 := by
    have h1 := bestInNashECost_le hin_ne
    rw [socialECost_eq_ofReal (by norm_num) (temporallyConnected_paperK2m hn), hcost] at h1
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal hopt_pos.le] at hr
    rw [priceOfStabilityIn_eq]
    exact (div_le_one hopt_pos).mpr hr
  have hge_out := (one_le_poS_le_poA_out_fin (α := 2) (by norm_num) (by omega : 2 ≤ n)).1
  have hge_in := (one_le_poS_le_poA_in (α := 2) (by norm_num) (by simpa using (by omega : 2 ≤ n))
    ⟨paperK2mProfile n hn, hin_ne⟩).1
  exact ⟨by linarith, by linarith⟩

end RegimeOneToTwo

end Papers.arxiv_2603_15176
