module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.Defs

import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2610_07546.SingleAmalgamation
import Papers.arxiv_2610_07546.UnitIncidence

/-!
# Old-Color Amalgamation Method for `t₂ = 2 t₁` and the `K_7 → K_{13}` Example

This module formalizes the old-color single-vertex amalgamation method proving sufficiency when
`t₂ = 2 * t₁` (`b ≥ 3` and hence all odd `b ≥ 1`), the universal `K_7 → K_{13}` embedding example
(`t₁ = 1`, `t₂ = 2`, `b = 3`), and explicit standard-axiom witnesses matching the diagrammed
`7`-vertex and `13`-vertex equitable edge-colorings.

All results in this module—including the general embedding theorems
`canEmbed_of_eq_two_mul_ge_three`, `canEmbed_of_eq_two_mul`, and `canEmbed_example_K7_K13`
(via `exists_extending_of_amalg` and `Graph.bahmanianRodger_detachment`) as well as the explicit
diagrammed witnesses `isEquitableSPEdgeColoring_figExpicK7`,
`isEquitableSPEdgeColoring_figExpicK13`, and `embedsInto_figExpicK7_figExpicK13`—are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».canEmbed_of_eq_two_mul_ge_three`,
  `Papers.«arxiv-2610.07546».canEmbed_of_eq_two_mul`: when `t₂ = 2 * t₁` and `b` is odd (`b ≥ 3`,
  and hence all odd `b ≥ 1`), every equitable `(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁b + 1}`
  embeds into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`.
- `Papers.«arxiv-2610.07546».canEmbed_example_K7_K13`: every equitable `(3, 2)`-edge-coloring of
  `K_7` embeds into an equitable `(5, 4)`-edge-coloring of `K_{13}`.
- `Papers.«arxiv-2610.07546».figExpicK7`, `Papers.«arxiv-2610.07546».figExpicK13`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_figExpicK7`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_figExpicK13`,
  `Papers.«arxiv-2610.07546».embedsInto_figExpicK7_figExpicK13`: explicit diagrammed equitable
  `(3, 2)`-edge-coloring of `K_7` and extending `(5, 4)`-edge-coloring of `K_{13}`, verified under
  standard Lean axioms.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 3.2 (`L447–1068`),
including Lemma `\label{obs:Old-color-method-theorem}` (`L455–576`), Example
`\label{oldcolormethodex}` (`L580–612`), and Figure `\label{expic}` (`L615–1068`).
-/

public section

namespace Papers.arxiv_2610_07546

open scoped Graph Sym2

/-! ### Sufficiency when `t₂ = 2 * t₁` (`b ≥ 3` and general odd `b ≥ 1`) -/

private lemma exists_le_sum_eq {α : Type*} (I : Finset α) (f : α → ℕ)
    {k : ℕ} (hk : k ≤ ∑ i ∈ I, f i) :
    ∃ g : α → ℕ, (∀ i ∉ I, g i = 0) ∧ (∀ i, g i ≤ f i) ∧ ∑ i ∈ I, g i = k := by
  classical
  induction I using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hk
    subst hk
    exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ Nat.zero_le _, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hk
    let m := min k (f a)
    have hkm : k - m ≤ ∑ i ∈ s, f i := by omega
    obtain ⟨g', hg'_out, hg'_le, hg'_sum⟩ := ih hkm
    refine ⟨Function.update g' a m, ?_, ?_, ?_⟩
    · intro i hi
      have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
      have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      rw [Function.update_of_ne hia]
      exact hg'_out i his
    · intro i
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        exact min_le_right k (f i)
      · rw [Function.update_of_ne hia]
        exact hg'_le i
    · rw [Finset.sum_insert ha, Function.update_self]
      have hsum_eq : ∑ x ∈ s, Function.update g' a m x = ∑ x ∈ s, g' x :=
        Finset.sum_congr rfl fun x hx ↦
          Function.update_of_ne (fun h : x = a ↦ ha (h ▸ hx)) m g'
      rw [hsum_eq, hg'_sum]
      omega

/-- Old-color amalgamation theorem (`b ≥ 3`, odd `b`, `t₂ = 2 * t₁`): every equitable
`(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`. -/
theorem canEmbed_of_eq_two_mul_ge_three {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : t₂ = 2 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  classical
  subst ht₂
  have hb_odd' : Odd b := hb_odd
  let n₁ := 2 * t₁ * b + 1
  let n₂ := 2 * (2 * t₁) * b + 1
  let s₁ := 2 * t₁ + 1
  let s₂ := 2 * (2 * t₁) + 1
  have hn : n₁ + 2 ≤ n₂ := by dsimp [n₁, n₂]; nlinarith
  have hs : s₁ ≤ s₂ := by dsimp [s₁, s₂]; omega
  let w : Fin n₁ → Fin s₁ := missingColorOf hW₁
  let S : Fin s₁ → Finset (Fin n₁) := fun c ↦ Finset.univ.filter fun x ↦ w x = c
  have hS_odd_pos : ∀ c : Fin s₁, Odd (S c).card ∧ 1 ≤ (S c).card := by
    intro c
    have hset : ({x : Fin n₁ | IsMissingColor W₁ x c} : Set (Fin n₁)) = (S c : Set (Fin n₁)) := by
      ext x
      change IsMissingColor W₁ x c ↔ x ∈ S c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, w]
      exact (isMissingColor_iff_eq_missingColorOf hW₁ x c).trans eq_comm
    have hnc := odd_ncard_missing_and_pos ht₁ (by omega) hb_odd' (by simp) hW₁ c
    rwa [hset, Set.ncard_coe_finset] at hnc
  have hS_sum : ∑ c : Fin s₁, (S c).card = n₁ := by
    have hpart := Finset.card_biUnion (s := (Finset.univ : Finset (Fin s₁))) (t := S)
      (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))
    have hunion : (Finset.univ : Finset (Fin s₁)).biUnion S = Finset.univ := by
      ext x; simp [S]
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  obtain ⟨w₀, -, hw₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin s₁))
    (fun c ↦ (S c).card) ⟨0, Finset.mem_univ 0⟩
  have hw₀_lt_b : (S w₀).card < b := by
    by_contra! hge
    have hle : ∑ _c : Fin s₁, b ≤ ∑ c : Fin s₁, (S c).card :=
      Finset.sum_le_sum fun c _ ↦ hge.trans (hw₀_min c (Finset.mem_univ c))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hS_sum] at hle
    dsimp [s₁, n₁] at hle
    nlinarith
  let avail : Fin s₁ → ℕ := fun c ↦ (S c).card / 2
  have hS_avail : ∀ c : Fin s₁, 2 * avail c + 1 = (S c).card := fun c ↦ by
    obtain ⟨⟨k, hk⟩, _⟩ := hS_odd_pos c
    dsimp [avail]; omega
  rcases hb_odd with ⟨kb, hkb_eq⟩
  have hkb : 1 ≤ kb := by omega
  have havail_sum : ∑ c : Fin s₁, avail c = 2 * (t₁ * kb) := by
    have h2 : ∑ c : Fin s₁, (2 * avail c + 1) = n₁ := by
      simpa [hS_avail] using hS_sum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h2
    dsimp [s₁, n₁] at h2
    have hlin : 2 * ∑ c : Fin s₁, avail c + (2 * t₁ + 1) =
        2 * t₁ * (2 * kb + 1) + 1 := by rw [← hkb_eq]; exact h2
    have hmul : 2 * t₁ * (2 * kb + 1) + 1 = 2 * (2 * (t₁ * kb)) + (2 * t₁ + 1) := by ring
    omega
  have havail_ge : t₁ ≤ ∑ c ∈ (Finset.univ : Finset (Fin s₁)).erase w₀, avail c := by
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin s₁)) avail
      (Finset.mem_univ w₀)).symm
    rw [havail_sum] at hsplit
    have hw₀_eq := hS_avail w₀
    have havw₀ : avail w₀ ≤ kb - 1 := by omega
    have hmul₁ : kb ≤ t₁ * kb := Nat.le_mul_of_pos_left kb ht₁
    have hmul₂ : t₁ ≤ t₁ * kb := Nat.le_mul_of_pos_right t₁ hkb
    omega
  obtain ⟨p, hp_out, hp_le, hp_sum_erase⟩ :=
    exists_le_sum_eq ((Finset.univ : Finset (Fin s₁)).erase w₀) avail havail_ge
  have hpw₀ : p w₀ = 0 := hp_out w₀ (Finset.notMem_erase w₀ Finset.univ)
  have hp_sum : ∑ c : Fin s₁, p c = t₁ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), hpw₀, zero_add, hp_sum_erase]
  have hp_sub : ∀ c : Fin s₁, ∃ Rc ⊆ S c, Rc.card = 2 * p c := fun c ↦
    Finset.exists_subset_card_eq (by have := hp_le c; have := hS_avail c; omega)
  let Rc : Fin s₁ → Finset (Fin n₁) := fun c ↦ (hp_sub c).choose
  have hRc_sub : ∀ c : Fin s₁, Rc c ⊆ S c := fun c ↦ (hp_sub c).choose_spec.1
  have hRc_card : ∀ c : Fin s₁, (Rc c).card = 2 * p c := fun c ↦ (hp_sub c).choose_spec.2
  let R : Finset (Fin n₁) := Finset.univ.biUnion Rc
  have hRc_disj : ((Finset.univ : Finset (Fin s₁)) : Set (Fin s₁)).PairwiseDisjoint Rc := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h₁ := (Finset.mem_filter.mp (hRc_sub c₁ hx₁)).2
    have h₂ := (Finset.mem_filter.mp (hRc_sub c₂ hx₂)).2
    exact h₁.symm.trans h₂
  have hR_card : R.card = 2 * t₁ := by
    rw [Finset.card_biUnion hRc_disj]
    calc ∑ c : Fin s₁, (Rc c).card
        = ∑ c : Fin s₁, 2 * p c := Finset.sum_congr rfl fun c _ ↦ hRc_card c
      _ = 2 * ∑ c : Fin s₁, p c := (Finset.mul_sum _ _ _).symm
      _ = 2 * t₁ := by rw [hp_sum]
  have hR_filter : ∀ c : Fin s₁, R.filter (fun x ↦ w x = c) = Rc c := by
    intro c
    ext x
    simp only [R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨c', hxc'⟩, hwx⟩ ↦ ?_,
      fun hxc ↦ ⟨⟨c, hxc⟩, (Finset.mem_filter.mp (hRc_sub c hxc)).2⟩⟩
    have hwc' : w x = c' := (Finset.mem_filter.mp (hRc_sub c' hxc')).2
    exact hwc'.symm.trans hwx ▸ hxc'
  have hR_not_w₀ : ∀ x ∈ R, w x ≠ w₀ := by
    intro x hx hwx
    have hmem : x ∈ Rc w₀ := hR_filter w₀ ▸ Finset.mem_filter.mpr ⟨hx, hwx⟩
    have hemp : Rc w₀ = ∅ := Finset.card_eq_zero.mp (by rw [hRc_card w₀, hpw₀])
    rw [hemp] at hmem
    exact Finset.notMem_empty x hmem
  let eR : R ≃ Fin (2 * t₁) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hR_card, Fintype.card_fin])
  let c' : Fin n₁ → Fin s₂ := fun x ↦
    if hx : x ∈ R then ⟨s₁ + (eR ⟨x, hx⟩).1, by have := (eR ⟨x, hx⟩).2; dsimp [s₁, s₂]; omega⟩
    else Fin.castLE hs (w x)
  let crossMul : Fin n₁ → Fin s₂ → ℕ := fun x k ↦
    if (s₁ ≤ k.1 ∨ k = Fin.castLE hs (w x)) ∧ k ≠ c' x then b else 0
  let loopMul : Fin s₂ → ℕ := fun k ↦
    if hk : k.1 < s₁ then
      if (⟨k.1, hk⟩ : Fin s₁) = w₀ then 0 else (t₁ * b - p ⟨k.1, hk⟩) * b
    else 0
  have hdiff_eq : n₂ - n₁ = 2 * t₁ * b := by
    dsimp [n₂, n₁]
    rw [show 2 * (2 * t₁) * b = 2 * t₁ * b + 2 * t₁ * b by ring]
    omega
  have hcross : ∀ x : Fin n₁, ∑ k : Fin s₂, crossMul x k = n₂ - n₁ := by
    intro x
    let T : Finset (Fin s₂) :=
      insert (Fin.castLE hs (w x)) (Finset.univ.filter fun k : Fin s₂ ↦ s₁ ≤ k.1)
    have hnotMem : Fin.castLE hs (w x) ∉ Finset.univ.filter (fun k : Fin s₂ ↦ s₁ ≤ k.1) := by
      simp [(w x).2]
    have hCN_card : (Finset.univ.filter fun k : Fin s₂ ↦ s₁ ≤ k.1).card = 2 * t₁ := by
      have hcompl : (Finset.univ.filter fun k : Fin s₂ ↦ ¬ s₁ ≤ k.1) =
          Finset.univ.map (Fin.castLEEmb hs) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s₂))) (fun k : Fin s₂ ↦ s₁ ≤ k.1)
      rw [hcompl] at hadd
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hadd
      dsimp [s₁, s₂] at hadd ⊢
      omega
    have hT_card : T.card = 2 * t₁ + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem, hCN_card]
    have hc'_mem : c' x ∈ T := by
      simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, c']
      split_ifs with hx
      · exact Or.inr (Nat.le_add_right _ _)
      · exact Or.inl rfl
    have hfilt : (Finset.univ.filter fun k : Fin s₂ ↦
        (s₁ ≤ k.1 ∨ k = Fin.castLE hs (w x)) ∧ k ≠ c' x) = T.erase (c' x) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase,
        Finset.mem_insert]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁.symm⟩, fun ⟨h₂, h₁⟩ ↦ ⟨h₁.symm, h₂⟩⟩
    calc ∑ k : Fin s₂, crossMul x k
        = ((Finset.univ.filter fun k : Fin s₂ ↦
            (s₁ ≤ k.1 ∨ k = Fin.castLE hs (w x)) ∧ k ≠ c' x).card) * b := by
          simp [crossMul, Finset.sum_ite]
      _ = (T.erase (c' x)).card * b := by rw [hfilt]
      _ = 2 * t₁ * b := by rw [Finset.card_erase_of_mem hc'_mem, hT_card]; simp
      _ = n₂ - n₁ := hdiff_eq.symm
  have hloops : ∑ k : Fin s₂, loopMul k = (n₂ - n₁).choose 2 := by
    have hsum_emb : ∑ k : Fin s₂, loopMul k = ∑ c₀ : Fin s₁, loopMul (Fin.castLE hs c₀) := by
      change ∑ k : Fin s₂, loopMul k = ∑ c₀ : Fin s₁, loopMul (Fin.castLEEmb hs c₀)
      rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hs) loopMul]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_out ↦ ?_).symm
      have hge : s₁ ≤ k.1 := by
        by_contra hlt
        exact hk_out (Finset.mem_map.mpr ⟨⟨k.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [loopMul, not_lt.mpr hge]
    rw [hsum_emb, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
    have hw₀_zero : loopMul (Fin.castLE hs w₀) = 0 := by simp [loopMul, w₀.2]
    have herase : ∑ c₀ ∈ Finset.univ.erase w₀, loopMul (Fin.castLE hs c₀) =
        ∑ c₀ ∈ Finset.univ.erase w₀, (t₁ * b - p c₀) * b := by
      refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
      have hne : c₀ ≠ w₀ := (Finset.mem_erase.mp hc₀).1
      simp [loopMul, c₀.2, hne]
    have hp_le_tb : ∀ c₀ : Fin s₁, p c₀ ≤ t₁ * b := fun c₀ ↦ by
      have hp_le_t₁ : p c₀ ≤ t₁ := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
      exact hp_le_t₁.trans (Nat.le_mul_of_pos_right t₁ (by omega))
    rw [hw₀_zero, zero_add, herase, ← Finset.sum_mul,
      Finset.sum_tsub_distrib _ (fun c₀ _ ↦ hp_le_tb c₀), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hp_sum_erase, hdiff_eq, show 2 * t₁ * b = 2 * (t₁ * b) by ring,
      choose_two_two_mul]
    have hcard_s₁ : s₁ - 1 = 2 * t₁ := by dsimp [s₁]
    rw [hcard_s₁]
    have hsub : 2 * t₁ * (t₁ * b) - t₁ = t₁ * (2 * (t₁ * b) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        show t₁ * (2 * (t₁ * b)) = 2 * t₁ * (t₁ * b) by ring]
    rw [hsub]
    ring
  obtain ⟨W₂, hdeg, hext⟩ := exists_extending_of_amalg hn hs W₁ crossMul loopMul hcross hloops
  refine (canEmbedTopEquitable_iff_exists_extending (by omega) hs W₁).mpr ⟨W₂, ?_, hext⟩
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 2 * t₁) (b := b)
    (by omega) (by omega) hb_odd' (by simp [n₂]) (by simp [s₂]) W₂ fun u ↦ ?_
  cases hφ : amalgPhi (n₁ := n₁) (n₂ := n₂) u with
  | inl x =>
    refine ⟨c' x, ?_, fun k hk_ne ↦ ?_⟩
    · have happ := hdeg u (c' x)
      rw [hφ, amalgEta_inl, degree_amalgGraph_color_inl] at happ
      have hcm : crossMul x (c' x) = 0 := by simp [crossMul]
      have hg1 : (if hk : (c' x).1 < s₁ then colorIncidence W₁ x ⟨(c' x).1, hk⟩ else 0) = 0 := by
        by_cases hxR : x ∈ R
        · have hc'_ge : ¬ (c' x).1 < s₁ := by simp [c', hxR]
          simp [hc'_ge]
        · have hc'_eq : c' x = Fin.castLE hs (w x) := by simp [c', hxR]
          rw [hc'_eq]
          simp [w, (w x).2]
      rw [hcm, hg1, add_zero] at happ
      exact (Graph.approxDiv_zero_left Nat.one_pos).mp happ
    · have happ := hdeg u k
      rw [hφ, amalgEta_inl, degree_amalgGraph_color_inl] at happ
      have hdeg_b :
          (if hk : k.1 < s₁ then colorIncidence W₁ x ⟨k.1, hk⟩ else 0) +
            crossMul x k = b * 1 := by
        by_cases hk : k.1 < s₁
        · simp only [hk, ↓reduceDIte]
          by_cases hkw : (⟨k.1, hk⟩ : Fin s₁) = w x
          · have hkeq : k = Fin.castLE hs (w x) := Fin.ext (by simpa using congrArg Fin.val hkw)
            have hinc0 : colorIncidence W₁ x ⟨k.1, hk⟩ = 0 := by
              rw [hkw]; exact colorIncidence_missingColorOf hW₁ x
            have hk_ne' : Fin.castLE hs (w x) ≠ c' x := hkeq ▸ hk_ne
            have hcm : crossMul x k = b := by simp [crossMul, hkeq, hk_ne']
            omega
          · have hkne : k ≠ Fin.castLE hs (w x) := fun h ↦
              hkw (Fin.ext (by simpa using congrArg Fin.val h))
            have hinc_b : colorIncidence W₁ x ⟨k.1, hk⟩ = b :=
              colorIncidence_eq_b_of_isEquitableSPEdgeColoring (by simp) hW₁ x
                ((mem_incidentColorSet_iff_ne_missingColorOf hW₁ x _).mpr hkw)
            have hcm : crossMul x k = 0 := by simp [crossMul, not_le.mpr hk, hkne]
            omega
        · have hge : s₁ ≤ k.1 := not_lt.mp hk
          simp [hk, crossMul, hge, hk_ne]
      rw [hdeg_b] at happ
      exact (Graph.approxDiv_iff_eq_of_mul Nat.one_pos).mp happ
  | inr v =>
    cases v
    refine ⟨Fin.castLE hs w₀, ?_, fun k hk_ne ↦ ?_⟩
    · have happ := hdeg u (Fin.castLE hs w₀)
      rw [hφ, amalgEta_inr, degree_amalgGraph_color_inr] at happ
      have hcm0 : ∑ x : Fin n₁, crossMul x (Fin.castLE hs w₀) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        dsimp only [crossMul]
        rw [ite_eq_right_iff]
        rintro ⟨hw₀_or, hne⟩
        have hwx : w₀ = w x :=
          Fin.castLE_injective hs (hw₀_or.resolve_left (not_le.mpr w₀.2))
        have hx_not_R : x ∉ R := fun hxR ↦ hR_not_w₀ x hxR hwx.symm
        exact (hne (by simp [c', hx_not_R, hwx])).elim
      have hlm0 : loopMul (Fin.castLE hs w₀) = 0 := by simp [loopMul, w₀.2]
      rw [hcm0, hlm0, mul_zero, add_zero] at happ
      exact (Graph.approxDiv_zero_left (by omega)).mp happ
    · have happ := hdeg u k
      rw [hφ, amalgEta_inr, degree_amalgGraph_color_inr] at happ
      have hdeg_b :
          (∑ x : Fin n₁, crossMul x k) + 2 * loopMul k = b * (n₂ - n₁) := by
        by_cases hk : k.1 < s₁
        · let c₀ : Fin s₁ := ⟨k.1, hk⟩
          have hc₀_ne : c₀ ≠ w₀ := fun h ↦ hk_ne (Fin.ext (by simpa using congrArg Fin.val h))
          have hkeq : k = Fin.castLE hs c₀ := Fin.ext rfl
          have hfilt_cm : (Finset.univ.filter fun x : Fin n₁ ↦
              (s₁ ≤ k.1 ∨ k = Fin.castLE hs (w x)) ∧ k ≠ c' x) = Rc c₀ := by
            rw [← hR_filter c₀]
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hor, hne⟩
              have hwx : w x = c₀ :=
                Fin.castLE_injective hs ((hor.resolve_left (not_le.mpr hk)).symm.trans hkeq)
              refine ⟨?_, hwx⟩
              by_contra hx_not_R
              exact hne (by simp [c', hx_not_R, hwx, hkeq])
            · rintro ⟨hxR, hwx⟩
              refine ⟨Or.inr (hkeq.trans (congrArg (Fin.castLE hs) hwx.symm)), ?_⟩
              intro heq
              have hval := congrArg Fin.val heq
              simp only [c', hxR, ↓reduceDIte] at hval
              omega
          have hcm : ∑ x : Fin n₁, crossMul x k = 2 * p c₀ * b := by
            simp only [crossMul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, hfilt_cm, hRc_card]
          have hlm : loopMul k = (t₁ * b - p c₀) * b := by simp [loopMul, hk, c₀, hc₀_ne]
          have hp_le_tb : p c₀ ≤ t₁ * b := by
            have : p c₀ ≤ t₁ := by
              rw [← hp_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
            exact this.trans (Nat.le_mul_of_pos_right t₁ (by omega))
          rw [hcm, hlm, hdiff_eq]
          zify [hp_le_tb]
          ring
        · have hge : s₁ ≤ k.1 := not_lt.mp hk
          let d : Fin (2 * t₁) := ⟨k.1 - s₁, by dsimp [s₁, s₂] at hge ⊢; omega⟩
          let x₀ : Fin n₁ := (eR.symm d).1
          have hfilt_cm : (Finset.univ.filter fun x : Fin n₁ ↦
              (s₁ ≤ k.1 ∨ k = Fin.castLE hs (w x)) ∧ k ≠ c' x) = Finset.univ.erase x₀ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hge, true_or,
              Finset.mem_erase, ne_eq, and_true]
            refine not_congr ⟨fun hkeq ↦ ?_, fun hxeq ↦ ?_⟩
            · dsimp [c'] at hkeq
              split_ifs at hkeq with hxR
              · have hd : eR ⟨x, hxR⟩ = d := Fin.ext (by
                  have hval := congrArg Fin.val hkeq
                  dsimp [d] at hval ⊢; omega)
                have hsub := eR.eq_symm_apply.mpr hd
                exact congrArg Subtype.val hsub
              · have hval := congrArg Fin.val hkeq
                simp only [Fin.val_castLE] at hval
                have := (w x).2
                omega
            · subst hxeq
              have hxR : x₀ ∈ R := (eR.symm d).2
              have hsub : (⟨x₀, hxR⟩ : R) = eR.symm d := Subtype.ext rfl
              simp only [c', hxR, ↓reduceDIte, hsub, Equiv.apply_symm_apply]
              exact Fin.ext (by dsimp [d]; omega)
          have hcm : ∑ x : Fin n₁, crossMul x k = 2 * t₁ * b * b := by
            simp only [crossMul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, hfilt_cm,
              Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
            dsimp [n₁]
          have hlm : loopMul k = 0 := by simp [loopMul, hk]
          rw [hcm, hlm, mul_zero, add_zero, hdiff_eq]
          ring
      rw [hdeg_b] at happ
      exact (Graph.approxDiv_iff_eq_of_mul (by omega)).mp happ

/-- Sufficiency for all odd `b ≥ 1` when `t₂ = 2 * t₁`: every equitable
`(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`. -/
theorem canEmbed_of_eq_two_mul {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : t₂ = 2 * t₁)
    (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  rcases eq_or_lt_of_le hb with rfl | hgt
  · have aux : ∀ {n₁ n₂ : ℕ} (_ : n₁ = 2 * t₁ + 1) (_ : n₂ = 2 * t₂ + 1)
        {W : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin (2 * t₁ + 1))},
        IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W →
        CanEmbedTopEquitable n₂ (2 * t₂ + 1) (2 * t₂) W := by
      rintro _ _ rfl rfl W hW
      exact (canEmbed_iff_of_b_eq_one ht₁ (by omega) hW).mpr (by omega)
    exact aux (by ring) (by ring) hW₁
  · have hb3 : 3 ≤ b := by
      rcases hb_odd with ⟨k, rfl⟩
      omega
    exact canEmbed_of_eq_two_mul_ge_three ht₁ ht₂ hb3 hb_odd hW₁

/-! ### `K_7 → K_{13}` example and explicit standard-axiom witnesses -/

/-- Every equitable `(3, 2)`-edge-coloring of `K_7` embeds into an equitable `(5, 4)`-edge-coloring
of `K_{13}` (`t₁ = 1`, `t₂ = 2`, `b = 3`). -/
theorem canEmbed_example_K7_K13
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3)}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ 3 2 W₁) :
    CanEmbedTopEquitable 13 5 4 W₁ :=
  canEmbed_of_eq_two_mul_ge_three (t₁ := 1) (t₂ := 2) (b := 3)
    le_rfl rfl le_rfl ⟨1, rfl⟩ hW₁

private def figExpicK7Fun (u v : Fin 7) : Fin 3 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if b < 4 then 0
  else if a = 0 ∨ 4 ≤ a then 1
  else 2

private lemma figExpicK7Fun_symm : ∀ u v : Fin 7, figExpicK7Fun v u = figExpicK7Fun u v := by
  decide

/-- Explicit `(3, 2)`-edge-coloring of `K_7` on `Fin 7` with palette `Fin 3` (`0 = red`,
`1 = blue`, `2 = green`). -/
def figExpicK7 : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ figExpicK7Fun u v)
    (fun u v _ ↦ figExpicK7Fun_symm u v)

private def figExpicK13Fun (u v : Fin 13) : Fin 5 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if b < 7 then
    if b < 4 then 0
    else if a = 0 ∨ 4 ≤ a then 1
    else 2
  else if a < 7 then
    if b < 10 then
      if a = 5 then 0
      else if a = 2 ∨ a = 4 ∨ a = 6 then 4
      else 3
    else
      if a = 4 then 0
      else if a = 2 ∨ a = 5 ∨ a = 6 then 3
      else 4
  else
    if b < 10 ∨ 10 ≤ a then 0 else 1

private lemma figExpicK13Fun_symm : ∀ u v : Fin 13, figExpicK13Fun v u = figExpicK13Fun u v := by
  decide

/-- Explicit `(5, 4)`-edge-coloring of `K_{13}` on `Fin 13` with palette `Fin 5` (`0 = red`,
`1 = blue`, `2 = green`, `3 = purple`, `4 = gold`) extending `figExpicK7`. -/
def figExpicK13 : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ figExpicK13Fun u v)
    (fun u v _ ↦ figExpicK13Fun_symm u v)

/-- `figExpicK7` is an equitable `(3, 2)`-edge-coloring of `K_7`, proved under standard Lean
axioms. -/
theorem isEquitableSPEdgeColoring_figExpicK7 :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 7)) 3 2 figExpicK7 := by
  have hmiss : ∀ u : Fin 7, ∃ c₀ : Fin 3,
      ((Finset.univ : Finset (Fin 7)).filter fun v ↦ u ≠ v ∧ figExpicK7Fun u v = c₀).card = 0 ∧
      ∀ i : Fin 3, i ≠ c₀ →
        ((Finset.univ : Finset (Fin 7)).filter fun v ↦
          u ≠ v ∧ figExpicK7Fun u v = i).card = 3 := by
    decide
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 1) (b := 3) le_rfl
    (by omega) ⟨1, rfl⟩ (by simp) (by simp) figExpicK7 fun u ↦ ?_
  obtain ⟨c₀, hc₀, hother⟩ := hmiss u
  exact ⟨c₀, (colorIncidence_mk_fin figExpicK7Fun figExpicK7Fun_symm u c₀).trans hc₀,
    fun i hi ↦ (colorIncidence_mk_fin figExpicK7Fun figExpicK7Fun_symm u i).trans (hother i hi)⟩

/-- `figExpicK13` is an equitable `(5, 4)`-edge-coloring of `K_{13}`, proved under standard Lean
axioms. -/
theorem isEquitableSPEdgeColoring_figExpicK13 :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 13)) 5 4 figExpicK13 := by
  have hmiss : ∀ u : Fin 13, ∃ c₀ : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun v ↦ u ≠ v ∧ figExpicK13Fun u v = c₀).card = 0 ∧
      ∀ i : Fin 5, i ≠ c₀ →
        ((Finset.univ : Finset (Fin 13)).filter fun v ↦
          u ≠ v ∧ figExpicK13Fun u v = i).card = 3 := by
    decide
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 2) (b := 3) (by omega)
    (by omega) ⟨1, rfl⟩ (by simp) (by simp) figExpicK13 fun u ↦ ?_
  obtain ⟨c₀, hc₀, hother⟩ := hmiss u
  exact ⟨c₀, (colorIncidence_mk_fin figExpicK13Fun figExpicK13Fun_symm u c₀).trans hc₀,
    fun i hi ↦ (colorIncidence_mk_fin figExpicK13Fun figExpicK13Fun_symm u i).trans (hother i hi)⟩

/-- `figExpicK7` embeds as an induced properly edge-colored `K_7` subgraph into `figExpicK13`,
proved under standard Lean axioms. -/
theorem embedsInto_figExpicK7_figExpicK13 : EmbedsInto figExpicK7 figExpicK13 := by
  have hext : ∀ i j : Fin 7,
      figExpicK13Fun (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) =
        Fin.castLE (by omega) (figExpicK7Fun i j) := by
    decide
  let ι : (⊤ : SimpleGraph (Fin 7)) ↪g (⊤ : SimpleGraph (Fin 13)) :=
    ⟨Fin.castLEEmb (by omega), by simp⟩
  rw [embedsInto_iff]
  refine ⟨ι, Fin.castLEEmb (by omega), isColoringEmbedding_iff.mpr ⟨⟨⟨7, by omega⟩, ?_⟩,
    SimpleGraph.EdgeLabeling.ext_get fun i j _ ↦ hext i j⟩⟩
  rintro ⟨i, hi⟩
  have hlt : (ι i).1 < 7 := i.2
  have h7 : (⟨7, by omega⟩ : Fin 13).1 = 7 := rfl
  rw [hi, h7] at hlt
  omega

end Papers.arxiv_2610_07546
