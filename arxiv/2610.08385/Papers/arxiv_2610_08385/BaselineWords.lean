module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_08385.ConstituentWords

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List

/-!
# Baseline Constituent Words

Formalization of the explicit baseline constituent word construction from Section 1 of Andrei
Smolensky, *Cayley graph diameters for fixed cycle types are eventually quasipolynomial*
(`arXiv:2610.08385`):

For any `r ≥ 2` and `ℓ ∈ J` (`ℓ ≥ 2`), `baselineWord` constructs a constituent word on
`Fin (r * (ℓ - 1) + 1)` with `r + 1` factors (all `ℓ`-cycles), resource vector
`Pi.single ⟨ℓ, hℓ⟩ (r + 1)`, and target cycle type `r ^ (ℓ - 1)` satisfying
`(r + 1) * (ℓ - 1) = delta J (Pi.single ⟨ℓ, hℓ⟩ (r + 1))`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».baselineWord`,
  `Papers.«arxiv-2610.08385».baselineWord_length`,
  `Papers.«arxiv-2610.08385».baselineWord_all_len`,
  `Papers.«arxiv-2610.08385».baselineWord_resourceVec`,
  `Papers.«arxiv-2610.08385».baselineWord_hasTargetType`,
  `Papers.«arxiv-2610.08385».baselineWord_target_eq_delta`,
  `Papers.«arxiv-2610.08385».exists_baselineWord`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Baseline word lemma (`\label{lemma:baseline_word}`,
    `\label{eq:baseline-word-target-cycle-count}`, `L152–L174`).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. Baseline Words -/

section BaselineWord

private def baselineBlockList (r ℓ : ℕ) (j : Fin r) : List (Fin (r * (ℓ - 1) + 1)) :=
  List.ofFn fun t : Fin ℓ ↦
    ⟨j.1 * (ℓ - 1) + t.1, by
      have h1 : (j.1 + 1) * (ℓ - 1) ≤ r * (ℓ - 1) := Nat.mul_le_mul_right _ j.isLt
      have h2 : t.1 ≤ ℓ - 1 := Nat.le_sub_one_of_lt t.isLt
      have h3 : (j.1 + 1) * (ℓ - 1) = j.1 * (ℓ - 1) + (ℓ - 1) := Nat.succ_mul _ _
      omega⟩

private lemma baselineBlockList_nodup (r ℓ : ℕ) (j : Fin r) :
    (baselineBlockList r ℓ j).Nodup := by
  rw [baselineBlockList, List.nodup_ofFn]
  intro t₁ t₂ h
  have hval : j.1 * (ℓ - 1) + t₁.1 = j.1 * (ℓ - 1) + t₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private def baselineBlock (r ℓ : ℕ) (j : Fin r) : Perm (Fin (r * (ℓ - 1) + 1)) :=
  (baselineBlockList r ℓ j).formPerm

private lemma baselineBlock_isCycle {r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (j : Fin r) :
    (baselineBlock r ℓ j).IsCycle :=
  List.isCycle_formPerm (baselineBlockList_nodup r ℓ j) (by simp [baselineBlockList, hℓ2])

private lemma baselineBlock_card_support {r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (j : Fin r) :
    #(baselineBlock r ℓ j).support = ℓ := by
  have hnodup := baselineBlockList_nodup r ℓ j
  have hne : ∀ x, baselineBlockList r ℓ j ≠ [x] := fun x h ↦ by
    have := congrArg List.length h
    simp [baselineBlockList] at this
    omega
  rw [baselineBlock, List.support_formPerm_of_nodup _ hnodup hne,
    List.toFinset_card_of_nodup hnodup]
  simp [baselineBlockList]

private lemma baselineBlock_apply_lt {r ℓ : ℕ} (j : Fin r) (x : Fin (r * (ℓ - 1) + 1))
    (hlo : j.1 * (ℓ - 1) ≤ x.1) (hhi : x.1 < (j.1 + 1) * (ℓ - 1)) :
    (baselineBlock r ℓ j x).1 = x.1 + 1 := by
  have hmul : (j.1 + 1) * (ℓ - 1) = j.1 * (ℓ - 1) + (ℓ - 1) := Nat.succ_mul _ _
  set i := x.1 - j.1 * (ℓ - 1)
  have hi_lt : i + 1 < ℓ := by omega
  have hi : i < (baselineBlockList r ℓ j).length := by simp [baselineBlockList]; omega
  have hx_eq : x = (baselineBlockList r ℓ j)[i] := by
    apply Fin.ext
    simp [baselineBlockList, i]
    omega
  rw [baselineBlock, hx_eq,
    List.formPerm_apply_lt_getElem _ (baselineBlockList_nodup r ℓ j) i (by
      simp [baselineBlockList]; omega)]
  simp [baselineBlockList, i]
  omega

private lemma baselineBlock_apply_last {r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (j : Fin r)
    (x : Fin (r * (ℓ - 1) + 1)) (hx : x.1 = (j.1 + 1) * (ℓ - 1)) :
    (baselineBlock r ℓ j x).1 = j.1 * (ℓ - 1) := by
  have hmul : (j.1 + 1) * (ℓ - 1) = j.1 * (ℓ - 1) + (ℓ - 1) := Nat.succ_mul _ _
  have hi : ℓ - 1 < (baselineBlockList r ℓ j).length := by simp [baselineBlockList]; omega
  have hx_eq : x = (baselineBlockList r ℓ j)[ℓ - 1] := by
    apply Fin.ext
    simp [baselineBlockList]
    omega
  rw [baselineBlock, hx_eq,
    List.formPerm_apply_getElem _ (baselineBlockList_nodup r ℓ j) (ℓ - 1) hi]
  have hmod : (ℓ - 1 + 1) % ℓ = 0 := by
    rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  simp [baselineBlockList, hmod]

private lemma baselineBlock_apply_other {r ℓ : ℕ} (j : Fin r) (x : Fin (r * (ℓ - 1) + 1))
    (hout : x.1 < j.1 * (ℓ - 1) ∨ (j.1 + 1) * (ℓ - 1) < x.1) :
    baselineBlock r ℓ j x = x := by
  refine List.formPerm_apply_of_notMem ?_
  simp only [baselineBlockList, List.mem_ofFn, not_exists]
  intro t ht
  have hval : j.1 * (ℓ - 1) + t.1 = x.1 := congrArg Fin.val ht
  have hmul : (j.1 + 1) * (ℓ - 1) = j.1 * (ℓ - 1) + (ℓ - 1) := Nat.succ_mul _ _
  have ht_le : t.1 ≤ ℓ - 1 := Nat.le_sub_one_of_lt t.isLt
  omega

private lemma prod_suffix_blocks_apply {r ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    ∀ (m : ℕ), m ≤ r → ∀ (x : Fin (r * (ℓ - 1) + 1)),
      let k := r - m
      let P : Perm (Fin (r * (ℓ - 1) + 1)) :=
        (((List.finRange r).drop k).map (baselineBlock r ℓ)).prod
      (x.1 < k * (ℓ - 1) → (P x).1 = x.1) ∧
      (k * (ℓ - 1) ≤ x.1 → x.1 < r * (ℓ - 1) → (P x).1 = x.1 + 1) ∧
      (x.1 = r * (ℓ - 1) → (P x).1 = k * (ℓ - 1))
  | 0, _, x => by
    have hdrop : (List.finRange r).drop r = [] := List.drop_eq_nil_of_le (by simp)
    rw [Nat.sub_zero]
    dsimp only
    rw [hdrop, List.map_nil, List.prod_nil, Perm.one_apply]
    exact ⟨fun _ ↦ rfl, fun h1 h2 ↦ (not_lt.mpr h1 h2).elim, fun hx ↦ hx⟩
  | m + 1, hm, x => by
    have ih := prod_suffix_blocks_apply hℓ2 m (Nat.le_of_succ_le hm) x
    set k := r - (m + 1)
    have hk_lt : k < r := by omega
    have hk_succ : k + 1 = r - m := by omega
    have hdrop :
        (List.finRange r).drop k = ⟨k, hk_lt⟩ :: (List.finRange r).drop (k + 1) := by
      rw [← List.getElem_cons_drop (i := k) (by simp [hk_lt])]
      simp
    set P' : Perm (Fin (r * (ℓ - 1) + 1)) :=
      (((List.finRange r).drop (k + 1)).map (baselineBlock r ℓ)).prod
    have hP : (((List.finRange r).drop k).map (baselineBlock r ℓ)).prod =
        baselineBlock r ℓ ⟨k, hk_lt⟩ * P' := by
      rw [hdrop, List.map_cons, List.prod_cons]
    dsimp only
    rw [hP]
    rw [← hk_succ] at ih
    refine ⟨fun hx ↦ ?_, fun hlo hhi ↦ ?_, fun hx ↦ ?_⟩
    · have hx1 : x.1 < (k + 1) * (ℓ - 1) := by
        have : k * (ℓ - 1) ≤ (k + 1) * (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
        omega
      have hP'x : P' x = x := Fin.ext (ih.1 hx1)
      rw [Perm.mul_apply, hP'x, baselineBlock_apply_other ⟨k, hk_lt⟩ x (Or.inl hx)]
    · by_cases hmid : x.1 < (k + 1) * (ℓ - 1)
      · have hP'x : P' x = x := Fin.ext (ih.1 hmid)
        rw [Perm.mul_apply, hP'x]
        exact baselineBlock_apply_lt ⟨k, hk_lt⟩ x hlo hmid
      · push Not at hmid
        have hP'x : (P' x).1 = x.1 + 1 := ih.2.1 hmid hhi
        have hgt : ((⟨k, hk_lt⟩ : Fin r).1 + 1) * (ℓ - 1) < (P' x).1 := by
          dsimp only
          omega
        rw [Perm.mul_apply, baselineBlock_apply_other ⟨k, hk_lt⟩ (P' x) (Or.inr hgt), hP'x]
    · have hP'x : (P' x).1 = (k + 1) * (ℓ - 1) := ih.2.2 hx
      rw [Perm.mul_apply]
      exact baselineBlock_apply_last hℓ2 ⟨k, hk_lt⟩ (P' x) hP'x

private def baselineTransversalList (r ℓ : ℕ) : List (Fin (r * (ℓ - 1) + 1)) :=
  List.ofFn fun k : Fin ℓ ↦
    ⟨k.1 * r, by
      have h1 : k.1 * r ≤ (ℓ - 1) * r := Nat.mul_le_mul_right r (Nat.le_sub_one_of_lt k.isLt)
      rw [mul_comm (ℓ - 1) r] at h1
      omega⟩

private lemma baselineTransversalList_nodup {r ℓ : ℕ} (hr : 2 ≤ r) :
    (baselineTransversalList r ℓ).Nodup := by
  rw [baselineTransversalList, List.nodup_ofFn]
  intro k₁ k₂ h
  have hval : k₁.1 * r = k₂.1 * r := congrArg Fin.val h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval)

private def baselineTransversal (r ℓ : ℕ) : Perm (Fin (r * (ℓ - 1) + 1)) :=
  (baselineTransversalList r ℓ).formPerm

private lemma baselineTransversal_isCycle {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ2 : 2 ≤ ℓ) :
    (baselineTransversal r ℓ).IsCycle :=
  List.isCycle_formPerm (baselineTransversalList_nodup hr)
    (by simp [baselineTransversalList, hℓ2])

private lemma baselineTransversal_card_support {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ2 : 2 ≤ ℓ) :
    #(baselineTransversal r ℓ).support = ℓ := by
  have hnodup := baselineTransversalList_nodup (ℓ := ℓ) hr
  have hne : ∀ x, baselineTransversalList r ℓ ≠ [x] := fun x h ↦ by
    have := congrArg List.length h
    simp [baselineTransversalList] at this
    omega
  rw [baselineTransversal, List.support_formPerm_of_nodup _ hnodup hne,
    List.toFinset_card_of_nodup hnodup]
  simp [baselineTransversalList]

private lemma baselineTransversal_inv_apply_zero {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ2 : 2 ≤ ℓ) :
    ((baselineTransversal r ℓ)⁻¹ ⟨0, Nat.zero_lt_succ _⟩).1 = r * (ℓ - 1) := by
  have hi : ℓ - 1 < (baselineTransversalList r ℓ).length := by
    simp [baselineTransversalList]; omega
  have hT : baselineTransversal r ℓ ⟨r * (ℓ - 1), Nat.lt_succ_self _⟩ =
      ⟨0, Nat.zero_lt_succ _⟩ := by
    have hidx : (⟨r * (ℓ - 1), Nat.lt_succ_self _⟩ : Fin (r * (ℓ - 1) + 1)) =
        (baselineTransversalList r ℓ)[ℓ - 1] := by
      apply Fin.ext
      simp [baselineTransversalList, mul_comm]
    rw [baselineTransversal, hidx,
      List.formPerm_apply_getElem _ (baselineTransversalList_nodup hr) (ℓ - 1) hi]
    have hmod : (ℓ - 1 + 1) % ℓ = 0 := by
      rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
    apply Fin.ext
    simp [baselineTransversalList, hmod]
  have hinv : (baselineTransversal r ℓ)⁻¹ ⟨0, Nat.zero_lt_succ _⟩ =
      ⟨r * (ℓ - 1), Nat.lt_succ_self _⟩ := by
    rw [Perm.inv_eq_iff_eq, hT]
  rw [hinv]

private lemma baselineTransversal_inv_apply_succ_mul {r ℓ : ℕ} (hr : 2 ≤ r)
    (k : ℕ) (hk : k < ℓ - 1) (y : Fin (r * (ℓ - 1) + 1)) (hy : y.1 = (k + 1) * r) :
    ((baselineTransversal r ℓ)⁻¹ y).1 = k * r := by
  have hlt : k * r < r * (ℓ - 1) + 1 := by
    have : k * r ≤ (ℓ - 1) * r := Nat.mul_le_mul_right r (Nat.le_of_lt hk)
    rw [mul_comm (ℓ - 1) r] at this
    omega
  have hT : baselineTransversal r ℓ ⟨k * r, hlt⟩ = y := by
    have hidx : (⟨k * r, hlt⟩ : Fin (r * (ℓ - 1) + 1)) =
        (baselineTransversalList r ℓ)[k]'(by simp [baselineTransversalList]; omega) := by
      apply Fin.ext
      simp [baselineTransversalList]
    rw [baselineTransversal, hidx,
      List.formPerm_apply_lt_getElem _ (baselineTransversalList_nodup hr) k (by
        simp [baselineTransversalList]; omega)]
    apply Fin.ext
    simp [baselineTransversalList, hy]
  have hinv : (baselineTransversal r ℓ)⁻¹ y = ⟨k * r, hlt⟩ := by
    rw [Perm.inv_eq_iff_eq, hT]
  rw [hinv]

private lemma baselineTransversal_inv_apply_mod_ne_zero {r ℓ : ℕ}
    (y : Fin (r * (ℓ - 1) + 1)) (hy : y.1 % r ≠ 0) :
    (baselineTransversal r ℓ)⁻¹ y = y := by
  have hT : baselineTransversal r ℓ y = y := by
    refine List.formPerm_apply_of_notMem ?_
    simp only [baselineTransversalList, List.mem_ofFn, not_exists]
    intro k hk
    have hval : k.1 * r = y.1 := congrArg Fin.val hk
    exact hy (by rw [← hval, Nat.mul_mod_left])
  rw [Perm.inv_eq_iff_eq, hT]

private def baselineTargetList (r ℓ : ℕ) (k : Fin (ℓ - 1)) : List (Fin (r * (ℓ - 1) + 1)) :=
  List.ofFn fun t : Fin r ↦
    ⟨k.1 * r + t.1, by
      have h1 : (k.1 + 1) * r ≤ (ℓ - 1) * r := Nat.mul_le_mul_right r k.isLt
      rw [mul_comm (ℓ - 1) r, Nat.succ_mul] at h1
      omega⟩

private lemma baselineTargetList_nodup (r ℓ : ℕ) (k : Fin (ℓ - 1)) :
    (baselineTargetList r ℓ k).Nodup := by
  rw [baselineTargetList, List.nodup_ofFn]
  intro t₁ t₂ h
  have hval : k.1 * r + t₁.1 = k.1 * r + t₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private def baselineTargetCycle (r ℓ : ℕ) (k : Fin (ℓ - 1)) : Perm (Fin (r * (ℓ - 1) + 1)) :=
  (baselineTargetList r ℓ k).formPerm

private lemma baselineTargetCycle_cycleType {r ℓ : ℕ} (hr : 2 ≤ r) (k : Fin (ℓ - 1)) :
    (baselineTargetCycle r ℓ k).cycleType = {r} := by
  have hnodup := baselineTargetList_nodup r ℓ k
  have hcyc : (baselineTargetCycle r ℓ k).IsCycle :=
    List.isCycle_formPerm hnodup (by simp [baselineTargetList, hr])
  have hne : ∀ x, baselineTargetList r ℓ k ≠ [x] := fun x h ↦ by
    have := congrArg List.length h
    simp [baselineTargetList] at this
    omega
  have hcard : #(baselineTargetCycle r ℓ k).support = r := by
    rw [baselineTargetCycle, List.support_formPerm_of_nodup _ hnodup hne,
      List.toFinset_card_of_nodup hnodup]
    simp [baselineTargetList]
  rw [hcyc.cycleType, hcard]

private lemma baselineTargetCycle_disjoint {r ℓ : ℕ} (hr : 2 ≤ r) {k₁ k₂ : Fin (ℓ - 1)}
    (hne : k₁ ≠ k₂) :
    Equiv.Perm.Disjoint (baselineTargetCycle r ℓ k₁) (baselineTargetCycle r ℓ k₂) := by
  rw [baselineTargetCycle, baselineTargetCycle,
    List.formPerm_disjoint_iff (baselineTargetList_nodup r ℓ k₁)
      (baselineTargetList_nodup r ℓ k₂) (by simp [baselineTargetList, hr])
      (by simp [baselineTargetList, hr])]
  intro x hx₁ hx₂
  simp only [baselineTargetList, List.mem_ofFn] at hx₁ hx₂
  obtain ⟨t₁, ht₁⟩ := hx₁
  obtain ⟨t₂, ht₂⟩ := hx₂
  have heq : k₁.1 * r + t₁.1 = k₂.1 * r + t₂.1 := (congrArg Fin.val ht₁).trans
    (congrArg Fin.val ht₂).symm
  have hdiv : (k₁.1 * r + t₁.1) / r = (k₂.1 * r + t₂.1) / r := congrArg (· / r) heq
  rw [mul_comm k₁.1 r, mul_comm k₂.1 r, Nat.mul_add_div (by omega),
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt] at hdiv
  exact hne (Fin.ext (by omega))

private lemma disjoint_list_prod_right {α : Type*} (a : Perm α) :
    ∀ ls : List (Perm α), (∀ b ∈ ls, Equiv.Perm.Disjoint a b) →
      Equiv.Perm.Disjoint a ls.prod
  | [], _ => fun _ ↦ Or.inr (by simp)
  | b :: bs, h => by
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right
      (disjoint_list_prod_right a bs fun c hc ↦ h c (List.mem_cons_of_mem _ hc))

private lemma list_prod_cycleType_of_pairwise_disjoint {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ l : List (Perm α), l.Pairwise Equiv.Perm.Disjoint →
      l.prod.cycleType = (l.map Perm.cycleType).sum
  | [], _ => by simp
  | a :: ls, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : Equiv.Perm.Disjoint a ls.prod := disjoint_list_prod_right a ls hp.1
    rw [List.prod_cons, hdisj.cycleType_mul,
      list_prod_cycleType_of_pairwise_disjoint ls hp.2, List.map_cons, List.sum_cons]

private lemma list_prod_apply_of_unique_active {α : Type*} (l : List (Perm α)) (i : ℕ)
    (hi : i < l.length) (x : α)
    (hother : ∀ j (hj : j < l.length), j ≠ i → l[j] x = x ∧ l[j] (l[i] x) = l[i] x) :
    l.prod x = l[i] x := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hdrop : (l.drop (i + 1)).prod x = x := by
    refine list_prod_apply_eq_self_of_forall_fixed _ fun g hg ↦ ?_
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop]
    exact (hother (i + 1 + m) (by rw [List.length_drop] at hm; omega) (by omega)).1
  have htake : (l.take i).prod (l[i] x) = l[i] x := by
    refine list_prod_apply_eq_self_of_forall_fixed _ fun g hg ↦ ?_
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
    rw [List.getElem_take]
    exact (hother m (by rw [List.length_take] at hm; omega)
      (by rw [List.length_take] at hm; omega)).2
  conv_lhs => rw [hsplit]
  rw [List.prod_append, List.prod_cons, Perm.mul_apply, Perm.mul_apply, hdrop, htake]

/-- The explicit baseline constituent word on `Fin (r * (ℓ - 1) + 1)` using `r + 1` cycles of
length `ℓ` whose product has cycle type `r ^ (ℓ - 1)`. -/
def baselineWord (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J) (hℓ2 : 2 ≤ ℓ) :
    ConstituentWord J (Fin (r * (ℓ - 1) + 1)) where
  factors := (baselineTransversal r ℓ)⁻¹ :: (List.finRange r).map (baselineBlock r ℓ)
  isCycle := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (baselineTransversal_isCycle hr hℓ2).inv
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'
      exact baselineBlock_isCycle hℓ2 j
  length_mem := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [Perm.support_inv, baselineTransversal_card_support hr hℓ2]
      exact hℓ
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'
      rw [baselineBlock_card_support hℓ2 j]
      exact hℓ

/-- The baseline word has `r + 1` factors. -/
theorem baselineWord_length (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J) (hℓ2 : 2 ≤ ℓ) :
    (baselineWord J hr hℓ hℓ2).factors.length = r + 1 := by
  simp [baselineWord]

/-- Every factor of `baselineWord` is an `ℓ`-cycle. -/
theorem baselineWord_all_len (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J) (hℓ2 : 2 ≤ ℓ) :
    ∀ a ∈ (baselineWord J hr hℓ hℓ2).factors, #a.support = ℓ := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · rw [Perm.support_inv, baselineTransversal_card_support hr hℓ2]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'
    exact baselineBlock_card_support hℓ2 j

/-- The resource vector of `baselineWord` is `Pi.single ⟨ℓ, hℓ⟩ (r + 1)`. -/
theorem baselineWord_resourceVec (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J)
    (hℓ2 : 2 ≤ ℓ) :
    (baselineWord J hr hℓ hℓ2).resourceVec = Pi.single ⟨ℓ, hℓ⟩ (r + 1) := by
  ext m
  rw [ConstituentWord.resourceVec_apply, ConstituentWord.resource_def]
  by_cases hm : m = ⟨ℓ, hℓ⟩
  · subst hm
    rw [Pi.single_eq_same, List.countP_eq_length.mpr (fun a ha ↦ by
      simp [baselineWord_all_len J hr hℓ hℓ2 a ha])]
    exact baselineWord_length J hr hℓ hℓ2
  · rw [Pi.single_eq_of_ne hm, List.countP_eq_zero]
    intro a ha
    have hlen := baselineWord_all_len J hr hℓ hℓ2 a ha
    have hne : ℓ ≠ m.1 := fun h ↦ hm (Subtype.ext h.symm)
    simp [hlen, hne]

/-- The baseline word realizes target cycle type `r ^ (ℓ - 1)`. -/
theorem baselineWord_hasTargetType (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J)
    (hℓ2 : 2 ≤ ℓ) : (baselineWord J hr hℓ hℓ2).HasTargetType r (ℓ - 1) := by
  rw [ConstituentWord.hasTargetType_iff]
  set cs : List (Perm (Fin (r * (ℓ - 1) + 1))) :=
    (List.finRange (ℓ - 1)).map (baselineTargetCycle r ℓ)
  have hval_eq : (baselineWord J hr hℓ hℓ2).val = cs.prod := by
    ext x
    rw [ConstituentWord.val_def, baselineWord, List.prod_cons, Perm.mul_apply]
    have hP := prod_suffix_blocks_apply (r := r) hℓ2 r le_rfl x
    simp only [Nat.sub_self, List.drop_zero, Nat.zero_mul] at hP
    by_cases hlast : x.1 = r * (ℓ - 1)
    · have hPx : (((List.finRange r).map (baselineBlock r ℓ)).prod x) =
          ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (hP.2.2 hlast)
      rw [hPx, baselineTransversal_inv_apply_zero hr hℓ2]
      refine hlast.symm.trans (congrArg Fin.val (list_prod_apply_eq_self_of_forall_fixed cs
        fun g hg ↦ ?_)).symm
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
      refine List.formPerm_apply_of_notMem ?_
      simp only [baselineTargetList, List.mem_ofFn, not_exists]
      intro t ht
      have h1 : (k.1 + 1) * r ≤ (ℓ - 1) * r := Nat.mul_le_mul_right r k.isLt
      rw [mul_comm (ℓ - 1) r, Nat.succ_mul] at h1
      have h2 : k.1 * r + t.1 = x.1 := congrArg Fin.val ht
      omega
    · have hx_lt : x.1 < r * (ℓ - 1) := by omega
      have hPx : (((List.finRange r).map (baselineBlock r ℓ)).prod x).1 = x.1 + 1 :=
        hP.2.1 (Nat.zero_le _) hx_lt
      set k := x.1 / r
      set t := x.1 % r
      have hk_lt : k < ℓ - 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [mul_comm (ℓ - 1) r]
        exact hx_lt
      have ht_lt : t < r := Nat.mod_lt x.1 (by omega)
      have hx_decomp : x.1 = k * r + t :=
        calc
          x.1 = r * k + t := (Nat.div_add_mod x.1 r).symm
          _ = k * r + t := by rw [mul_comm]
      have hcs_len : cs.length = ℓ - 1 := by simp [cs]
      have hcs_get : cs[k]'(by rw [hcs_len]; exact hk_lt) =
          baselineTargetCycle r ℓ ⟨k, hk_lt⟩ := by
        simp [cs]
      have htarget_apply : (baselineTargetCycle r ℓ ⟨k, hk_lt⟩ x).1 =
          if t + 1 < r then x.1 + 1 else k * r := by
        have hx_idx : x = (baselineTargetList r ℓ ⟨k, hk_lt⟩)[t]'(by
            simp [baselineTargetList, ht_lt]) := by
          apply Fin.ext
          simp [baselineTargetList, hx_decomp]
        rw [baselineTargetCycle, hx_idx,
          List.formPerm_apply_getElem _ (baselineTargetList_nodup r ℓ ⟨k, hk_lt⟩) t
            (by simp [baselineTargetList, ht_lt])]
        split_ifs with ht1
        · have hmod : (t + 1) % r = t + 1 := Nat.mod_eq_of_lt ht1
          simp [baselineTargetList, hmod, add_assoc]
        · have hmod : (t + 1) % r = 0 := by simp [show t + 1 = r by omega]
          simp [baselineTargetList, hmod]
      have hcs_apply : cs.prod x = (cs[k]'(by rw [hcs_len]; exact hk_lt)) x := by
        refine list_prod_apply_of_unique_active cs k (by rw [hcs_len]; exact hk_lt) x
            fun j hj hjne ↦ ?_
        have hj_lt : j < ℓ - 1 := by omega
        have hcsj : cs[j] = baselineTargetCycle r ℓ ⟨j, hj_lt⟩ := by simp [cs]
        have hnot_mem : ∀ y : Fin (r * (ℓ - 1) + 1), y.1 / r = k →
            y ∉ baselineTargetList r ℓ ⟨j, hj_lt⟩ := by
          intro y hy hmem
          simp only [baselineTargetList, List.mem_ofFn] at hmem
          obtain ⟨s, hs⟩ := hmem
          have hval : j * r + s.1 = y.1 := congrArg Fin.val hs
          have hdiv : (j * r + s.1) / r = j := by
            rw [mul_comm j r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, add_zero]
          rw [hval, hy] at hdiv
          exact hjne hdiv.symm
        rw [hcsj, hcs_get]
        refine ⟨List.formPerm_apply_of_notMem (hnot_mem x rfl),
          List.formPerm_apply_of_notMem (hnot_mem _ ?_)⟩
        rw [htarget_apply]
        split_ifs with ht1
        · rw [hx_decomp, add_assoc, mul_comm k r, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt ht1, add_zero]
        · rw [Nat.mul_div_cancel k (by omega)]
      rw [hcs_apply, hcs_get, htarget_apply]
      split_ifs with ht1
      · have hmod_ne : (((List.finRange r).map (baselineBlock r ℓ)).prod x).1 % r ≠ 0 := by
          rw [hPx, hx_decomp, add_assoc, mul_comm k r, Nat.mul_add_mod, Nat.mod_eq_of_lt ht1]
          omega
        rw [baselineTransversal_inv_apply_mod_ne_zero _ hmod_ne, hPx]
      · have hy_eq : (((List.finRange r).map (baselineBlock r ℓ)).prod x).1 = (k + 1) * r := by
          rw [hPx, hx_decomp, Nat.succ_mul]
          omega
        exact baselineTransversal_inv_apply_succ_mul hr k hk_lt _ hy_eq
  have hpair : cs.Pairwise Equiv.Perm.Disjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (ℓ - 1)).imp fun hne ↦ baselineTargetCycle_disjoint hr hne
  rw [hval_eq, list_prod_cycleType_of_pairwise_disjoint cs hpair]
  have hmap : cs.map Perm.cycleType = List.replicate (ℓ - 1) ({r} : Multiset ℕ) := by
    simp only [cs, List.map_map]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp [baselineTargetCycle_cycleType hr]
  rw [hmap, List.sum_replicate, Multiset.nsmul_singleton]

/-- The baseline word satisfies `(r + 1) * (ℓ - 1) = delta J (Pi.single ⟨ℓ, hℓ⟩ (r + 1))`. -/
theorem baselineWord_target_eq_delta (J : Finset ℕ) {r ℓ : ℕ} (hℓ : ℓ ∈ J) :
    (r + 1) * (ℓ - 1) = delta J (Pi.single ⟨ℓ, hℓ⟩ (r + 1)) := by
  rw [delta_single, mul_comm]

/-- Existence of a baseline constituent word for every `ℓ ∈ J` (`ℓ ≥ 2`) and `r ≥ 2`. -/
theorem exists_baselineWord (J : Finset ℕ) {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : ℓ ∈ J) (hℓ2 : 2 ≤ ℓ) :
    ∃ w : ConstituentWord J (Fin (r * (ℓ - 1) + 1)),
      w.factors.length = r + 1 ∧
      (∀ a ∈ w.factors, #a.support = ℓ) ∧
      w.resourceVec = Pi.single ⟨ℓ, hℓ⟩ (r + 1) ∧
      w.HasTargetType r (ℓ - 1) ∧
      (r + 1) * (ℓ - 1) = delta J w.resourceVec :=
  ⟨baselineWord J hr hℓ hℓ2,
    baselineWord_length J hr hℓ hℓ2,
    baselineWord_all_len J hr hℓ hℓ2,
    baselineWord_resourceVec J hr hℓ hℓ2,
    baselineWord_hasTargetType J hr hℓ hℓ2,
    by rw [baselineWord_resourceVec, baselineWord_target_eq_delta J hℓ]⟩

end BaselineWord

end Papers.arxiv_2610_08385
