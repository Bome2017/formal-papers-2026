module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.DyckMotzkin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Avoiding 111, 121, and 212 (Contiguous Blocks)

Formalization of Theorem `\label{thm: 121-212}` in Section 5 (`\label{sec:111-double}`) of
Kassie Archer and Robert P. Laudone, *Pattern restricted parking functions with limited
preferences* (`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».avoidingCount_121_212_eq_sum`:
  Theorem `\label{thm: 121-212}`, expressing $p_n(111, 121, 212)$ as
  $\sum_{k=0}^n (n-k)!\, a_{n,k}$ via block permutations and
  `weaklyIncreasingParkingEquivDyckWord`.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 5 (`\label{sec:111-double}`), lines 317–323 (`\label{thm: 121-212}`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Local contiguous-block helpers -/

section Helpers

private lemma iso_lt_of {α : Type*} [LT α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] < σ[s]) :
    w r < w s :=
  ((isOrderIsomorphic_def _ _).mp h r s).mpr hrs

private lemma iso_eq_of {α : Type*} [LinearOrder α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] = σ[s]) :
    w r = w s :=
  le_antisymm
    (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h s r).mp hlt; omega)
    (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h r s).mp hlt; omega)

private lemma strictMono_three {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    StrictMono ![i₀, i₁, i₂] := fun r s hrs ↦ by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) | exact h01 | exact h12 | exact lt_trans h01 h12

private lemma not_avoids_of_three {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) (p₀ p₁ p₂ : ℕ)
    (hiso : ∀ r s : Fin 3, x (![i, j, k] r) < x (![i, j, k] s) ↔
      [p₀, p₁, p₂][r.1] < [p₀, p₁, p₂][s.1]) :
    ¬ AvoidsList x [p₀, p₁, p₂] := fun h ↦
  avoidsList_iff.mp h ⟨![i, j, k], strictMono_three hij hjk,
    fun r s ↦ by simpa [Fin.getElem_fin] using hiso r s⟩

private lemma card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun p : Fin n ↦ p.1 < k).card = k := by
  trans (Finset.univ : Finset (Fin k)).card
  · exact (Finset.card_bij (fun (t : Fin k) _ ↦ (⟨t.1, by omega⟩ : Fin n))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
  · rw [Finset.card_univ, Fintype.card_fin]

private lemma filter_eq_lt_of_downward {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hd : ∀ i j : Fin N, i ≤ j → P j → P i) :
    Finset.univ.filter P =
      Finset.univ.filter fun i : Fin N ↦ i.1 < (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  have hsub : S ⊆ Finset.univ.filter fun i : Fin N ↦ i.1 < S.card := fun q hq ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle : (Finset.univ.filter fun i : Fin N ↦ i.1 < q.1 + 1) ⊆ S := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hd i q (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hq).2⟩
    have hcard := Finset.card_le_card hle
    rw [card_filter_lt (by have := q.isLt; omega)] at hcard; exact hcard
  refine Finset.eq_of_subset_of_card_le hsub (le_of_eq ?_)
  rw [card_filter_lt (by simpa [Fintype.card_fin] using Finset.card_le_univ S)]

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (g : Fin n → α) (a : α) :
    (List.ofFn g).count a = (Finset.univ.filter fun j : Fin n ↦ g j = a).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    simp only [beq_iff_eq]; omega

end Helpers

/-! ### Theorem `\label{thm: 121-212}`: `{111, 121, 212}` and Motzkin double-run counts -/

section Theorem121_212

private def IsContig {n : ℕ} (x : Fin n → Fin n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → x i = x k → x j = x i

private lemma avoids_121_212_iff {n : ℕ} (x : Fin n → Fin n) :
    (∀ τ ∈ ({pat111, pat121, pat212} : Set (List ℕ)), AvoidsList x τ) ↔
      HasLimitedPreferences 2 x ∧ IsContig x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    show pat111 = List.replicate (2 + 1) 1 by rfl,
    ← hasLimitedPreferences_iff_avoidsList_replicate 2 x]
  constructor
  · rintro ⟨h1, h121, h212⟩
    refine ⟨h1, fun i j k hij hjk heq ↦ by_contra fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact not_avoids_of_three x hij hjk 2 1 2 (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [← heq, hlt, not_lt_of_gt hlt]) h212
    · exact not_avoids_of_three x hij hjk 1 2 1 (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [← heq, hlt, not_lt_of_gt hlt]) h121
  · rintro ⟨h1, hc⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
      have h02 := iso_eq_of hiso (r := 0) (s := 2) (by decide)
      have h01 := iso_lt_of hiso (r := 0) (s := 1) (by decide)
      exact h01.ne (hc (e 0) (e 1) (e 2) (he (by decide)) (he (by decide)) h02).symm
    · rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
      have h02 := iso_eq_of hiso (r := 0) (s := 2) (by decide)
      have h10 := iso_lt_of hiso (r := 1) (s := 0) (by decide)
      exact h10.ne (hc (e 0) (e 1) (e 2) (he (by decide)) (he (by decide)) h02)

private def IsContigList {α : Type*} (L : List α) : Prop :=
  ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → L[i] = L[k] → L[j] = L[i]

private lemma isContig_iff_list {n : ℕ} (x : Fin n → Fin n) :
    IsContig x ↔ IsContigList (List.ofFn x) := by
  simp only [IsContig, IsContigList, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i j k hi hj hk hij hjk ↦ h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk,
    fun h i j k hij hjk ↦ h i.1 j.1 k.1 i.isLt j.isLt k.isLt hij hjk⟩

private def flatBlocks {α : Type*} (c : α → ℕ) (bs : List α) : List α :=
  bs.flatMap fun a ↦ List.replicate (c a) a

private lemma count_flatBlocks {α : Type*} [DecidableEq α] (c : α → ℕ) (bs : List α)
    (hbs : bs.Nodup) (a : α) : (flatBlocks c bs).count a = if a ∈ bs then c a else 0 := by
  induction bs with
  | nil => simp [flatBlocks]
  | cons b t ih =>
    rw [List.nodup_cons] at hbs
    rw [flatBlocks, List.flatMap_cons, List.count_append, List.count_replicate,
      show t.flatMap (fun x ↦ List.replicate (c x) x) = flatBlocks c t from rfl, ih hbs.2]
    by_cases hba : b = a
    · subst hba; simp [hbs.1]
    · simp [hba, Ne.symm hba]

private lemma isContigList_replicate_append {α : Type*} (k : ℕ) (a : α) (rest : List α)
    (hnot : a ∉ rest) (hrest : IsContigList rest) :
    IsContigList (List.replicate k a ++ rest) := by
  intro i j r hi hj hr hij hjr hir
  simp only [List.length_append, List.length_replicate] at hi hj hr
  by_cases hic : i < k
  · have h1 : (List.replicate k a ++ rest)[i] = a := by
      rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hic)]
      simp only [List.getElem_replicate]
    have hrc : r < k := by
      by_contra hrge
      have hle : (List.replicate k a).length ≤ r := by simp only [List.length_replicate]; omega
      have h2 : (List.replicate k a ++ rest)[r] = rest[r - k]'(by omega) := by
        rw [List.getElem_append_right hle]; simp only [List.length_replicate]
      have hmem := List.getElem_mem (l := rest) (n := r - k) (by omega)
      rw [← h2, ← hir, h1] at hmem; exact hnot hmem
    have hkc : (List.replicate k a).length > r := by simp only [List.length_replicate]; exact hrc
    rw [List.getElem_append_left (lt_trans hjr hkc),
      List.getElem_append_left (lt_trans (lt_trans hij hjr) hkc)]
    simp only [List.getElem_replicate]
  · have hle1 : (List.replicate k a).length ≤ i := by simp only [List.length_replicate]; omega
    have hle2 : (List.replicate k a).length ≤ j := by simp only [List.length_replicate]; omega
    have hle3 : (List.replicate k a).length ≤ r := by simp only [List.length_replicate]; omega
    rw [List.getElem_append_right hle1, List.getElem_append_right hle3] at hir
    rw [List.getElem_append_right hle2, List.getElem_append_right hle1]
    simp only [List.length_replicate] at hir ⊢
    exact hrest (i - k) (j - k) (r - k) (by omega) (by omega) (by omega)
      (by omega) (by omega) hir

private lemma isContigList_flatBlocks {α : Type*} (c : α → ℕ) (bs : List α) (hbs : bs.Nodup) :
    IsContigList (flatBlocks c bs) := by
  induction bs with
  | nil => intro i _ _ hi; simp [flatBlocks] at hi
  | cons b t ih =>
    rw [List.nodup_cons] at hbs
    refine isContigList_replicate_append (c b) b (flatBlocks c t) (fun hmem ↦ hbs.1 ?_) (ih hbs.2)
    rw [flatBlocks, List.mem_flatMap] at hmem
    rcases hmem with ⟨x, hx, hrep⟩; exact (List.mem_replicate.mp hrep).2 ▸ hx

private lemma flatBlocks_inj {α : Type*} (c : α → ℕ) :
    ∀ {bs₁ bs₂ : List α}, (∀ a ∈ bs₁, 0 < c a) → (∀ a ∈ bs₂, 0 < c a) →
      flatBlocks c bs₁ = flatBlocks c bs₂ → bs₁ = bs₂ := by
  intro bs₁; induction bs₁ with
  | nil =>
    intro bs₂ _ hc₂ heq; cases bs₂ with
    | nil => rfl
    | cons b t =>
      have hlen := congrArg List.length heq
      simp only [flatBlocks, List.length_flatMap, List.flatMap_nil, List.length_nil,
        List.map_cons, List.length_replicate, List.sum_cons] at hlen
      have := hc₂ b List.mem_cons_self; omega
  | cons a₁ t₁ ih =>
    intro bs₂ hc₁ hc₂ heq; cases bs₂ with
    | nil =>
      have hlen := congrArg List.length heq
      simp only [flatBlocks, List.length_flatMap, List.flatMap_nil, List.length_nil,
        List.map_cons, List.length_replicate, List.sum_cons] at hlen
      have := hc₁ a₁ List.mem_cons_self; omega
    | cons a₂ t₂ =>
      have hp1 : 0 < c a₁ := hc₁ a₁ List.mem_cons_self
      have hp2 : 0 < c a₂ := hc₂ a₂ List.mem_cons_self
      have ha : a₁ = a₂ := by
        have h0 := congrArg (fun L : List α ↦ L[0]?) heq
        have h1 : (flatBlocks c (a₁ :: t₁))[0]? = some a₁ := by
          rw [flatBlocks, List.flatMap_cons,
            List.getElem?_append_left (by simp only [List.length_replicate]; exact hp1)]
          simp only [List.getElem?_replicate, hp1, ↓reduceIte]
        have h2 : (flatBlocks c (a₂ :: t₂))[0]? = some a₂ := by
          rw [flatBlocks, List.flatMap_cons,
            List.getElem?_append_left (by simp only [List.length_replicate]; exact hp2)]
          simp only [List.getElem?_replicate, hp2, ↓reduceIte]
        rw [h1, h2] at h0; exact Option.some.inj h0
      subst ha
      have hdrop := congrArg (List.drop (c a₁)) heq
      have hd1 : (flatBlocks c (a₁ :: t₁)).drop (c a₁) = flatBlocks c t₁ := by
        rw [flatBlocks, List.flatMap_cons, List.drop_append_of_le_length (by simp)]
        simp [flatBlocks]
      have hd2 : (flatBlocks c (a₁ :: t₂)).drop (c a₁) = flatBlocks c t₂ := by
        rw [flatBlocks, List.flatMap_cons, List.drop_append_of_le_length (by simp)]
        simp [flatBlocks]
      rw [hd1, hd2] at hdrop
      exact congrArg (a₁ :: ·) (ih (fun a ha ↦ hc₁ a (List.mem_cons_of_mem _ ha))
        (fun a ha ↦ hc₂ a (List.mem_cons_of_mem _ ha)) hdrop)

private lemma exists_flatBlocks_of_isContigList {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (L : List α), L.length = m → IsContigList L →
      ∃ bs : List α, bs.Nodup ∧ (∀ a, a ∈ bs ↔ a ∈ L) ∧ L = flatBlocks L.count bs := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro L hlen hcontig
    cases L with
    | nil => exact ⟨[], List.nodup_nil, fun _ ↦ by simp, rfl⟩
    | cons a rest =>
      let L' := a :: rest; let k := L'.count a
      have hkpos : 0 < k := List.count_pos_iff.mpr List.mem_cons_self
      have hk_le : k ≤ L'.length := List.count_le_length
      have hm_eq : L'.length = m := hlen
      have hcardA : (Finset.univ.filter fun i : Fin L'.length ↦ L'[i.1] = a).card = k := by
        rw [← count_ofFn_eq_card_filter (fun i : Fin L'.length ↦ L'[i.1]) a]
        congr 1; exact List.ext_getElem (by simp only [List.length_ofFn]) fun i _ _ ↦ by
          simp only [List.getElem_ofFn]
      have hdown : ∀ i j : Fin L'.length, i ≤ j → L'[j.1] = a → L'[i.1] = a := fun i j hij hj ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact hj
        · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · simp only [hi0]; rfl
          · exact hcontig 0 i.1 j.1 (by simp) i.isLt j.isLt hipos hlt (by simpa using hj.symm)
      have hA := filter_eq_lt_of_downward (fun i : Fin L'.length ↦ L'[i.1] = a) hdown
      rw [hcardA] at hA
      have hiff : ∀ i (hi : i < L'.length), L'[i] = a ↔ i < k := fun i hi ↦ by
        simpa using Finset.ext_iff.mp hA ⟨i, hi⟩
      have htake : L'.take k = List.replicate k a := List.ext_getElem (by simp [hk_le])
        fun i h1 _ ↦ by simp only [List.length_take, hk_le, min_eq_left] at h1; exact
          (by simpa using (hiff i (lt_of_lt_of_le h1 hk_le)).mpr h1)
      have hnot_drop : a ∉ L'.drop k := fun hmem ↦ by
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_drop, List.getElem_drop] at hj hget
        have := (hiff (k + j) (by omega)).mp hget; omega
      have hsplit : L' = List.replicate k a ++ L'.drop k := by rw [← htake, List.take_append_drop]
      have hdl : (L'.drop k).length = L'.length - k := List.length_drop
      have hcontig_drop : IsContigList (L'.drop k) := fun i j r hi hj hr hij hjr heq ↦ by
        rw [hdl] at hi hj hr; simp only [List.getElem_drop] at heq ⊢
        exact hcontig (k + i) (k + j) (k + r) (by omega) (by omega) (by omega)
          (by omega) (by omega) heq
      obtain ⟨bs', hnd', hmem', heq'⟩ := ih (L'.drop k).length
        (by rw [hdl, hm_eq]; omega) (L'.drop k) rfl hcontig_drop
      have hcnt_eq : ∀ b ∈ bs', L'.count b = (L'.drop k).count b := fun b hb ↦ by
        have hne : b ≠ a := fun hba ↦ hnot_drop (hba ▸ (hmem' b).mp hb)
        conv_lhs => rw [hsplit]
        simp [List.count_append, List.count_replicate, hne.symm]
      refine ⟨a :: bs', List.nodup_cons.mpr ⟨fun ha ↦ hnot_drop ((hmem' a).mp ha), hnd'⟩,
        fun x ↦ ?_, ?_⟩
      · change x ∈ a :: bs' ↔ x ∈ L'; rw [List.mem_cons, hmem']
        conv_rhs => rw [hsplit, List.mem_append, List.mem_replicate]
        exact ⟨fun h ↦ h.elim (fun rfl ↦ Or.inl ⟨hkpos.ne', rfl⟩) Or.inr,
          fun h ↦ h.elim (fun ⟨_, hxa⟩ ↦ Or.inl hxa) Or.inr⟩
      · change L' = flatBlocks L'.count (a :: bs')
        conv_lhs => rw [hsplit, heq']
        have hsub : flatBlocks (L'.drop k).count bs' = flatBlocks L'.count bs' :=
          List.flatMap_congr fun b hb ↦ by dsimp only; rw [hcnt_eq b hb]
        rw [hsub]; rfl

private lemma card_contig_fiber_eq_factorial {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n)
    [DecidablePred fun x : Fin n → Fin n ↦ occupationCount x = c ∧ IsContig x] :
    let B := Finset.univ.filter fun j : Fin n ↦ 0 < c j
    (Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c ∧ IsContig x).card =
      B.card.factorial := by
  classical
  intro B
  let eB : Fin B.card ≃ B := (B.orderIsoOfFin rfl).toEquiv
  let πOf : Equiv.Perm (Fin B.card) → Fin B.card → Fin n := fun σ r ↦ (eB (σ r)).1
  have hπ_inj : ∀ σ, Function.Injective (πOf σ) :=
    fun σ _ _ h ↦ σ.injective (eB.injective (Subtype.ext h))
  have hπ_mem : ∀ σ r, πOf σ r ∈ B := fun σ r ↦ (eB (σ r)).2
  have hlen : ∀ σ : Equiv.Perm (Fin B.card), (flatBlocks c (List.ofFn (πOf σ))).length = n := by
    intro σ
    rw [flatBlocks, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, List.length_replicate]
    trans ∑ v ∈ B, c v
    · rw [← Finset.sum_coe_sort B]; exact Equiv.sum_comp (σ.trans eB) (fun v : B ↦ c v.1)
    · rw [Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
        exact hv, ← Finsupp.degree_eq_sum]; exact hc
  let wordOf : Equiv.Perm (Fin B.card) → (Fin n → Fin n) := fun σ i ↦
    (flatBlocks c (List.ofFn (πOf σ)))[i.1]'(i.isLt.trans_eq (hlen σ).symm)
  have hofFn : ∀ σ, List.ofFn (wordOf σ) = flatBlocks c (List.ofFn (πOf σ)) := fun σ ↦
    List.ext_getElem (by simp [hlen σ]) fun i h1 _ ↦ by simp [wordOf]
  rw [show B.card.factorial = (Finset.univ : Finset (Equiv.Perm (Fin B.card))).card by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
  refine (Finset.card_bij (fun σ _ ↦ wordOf σ) (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ heq ↦ ?_)
    (fun x hx ↦ ?_)).symm
  · have hnd : (List.ofFn (πOf σ)).Nodup := List.nodup_ofFn.mpr fun _ _ h ↦ hπ_inj σ h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      (isContig_iff_list _).mpr (hofFn σ ▸ isContigList_flatBlocks c _ hnd)⟩
    ext j; rw [occupationCount_apply, ← count_ofFn_eq_card_filter, hofFn,
      count_flatBlocks c _ hnd j]
    by_cases hj : j ∈ B
    · have hmem : j ∈ List.ofFn (πOf σ) :=
        List.mem_ofFn.mpr ⟨σ.symm (eB.symm ⟨j, hj⟩), by simp [πOf]⟩
      simp [hmem]
    · have hnot : j ∉ List.ofFn (πOf σ) := by
        rintro h; obtain ⟨r, rfl⟩ := List.mem_ofFn.mp h; exact hj (hπ_mem σ r)
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
      simp [hnot, hj]
  · have heqL : flatBlocks c (List.ofFn (πOf σ₁)) = flatBlocks c (List.ofFn (πOf σ₂)) := by
      rw [← hofFn σ₁, ← hofFn σ₂, heq]
    have hpos : ∀ σ a, a ∈ List.ofFn (πOf σ) → 0 < c a := fun σ a ha ↦ by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha; exact (Finset.mem_filter.mp (hπ_mem σ r)).2
    have hbs := List.ofFn_injective (flatBlocks_inj c (hpos σ₁) (hpos σ₂) heqL)
    exact Equiv.ext fun r ↦ eB.injective (Subtype.ext (congrFun hbs r))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨bs, hnd, hmem, hflat⟩ := exists_flatBlocks_of_isContigList n (List.ofFn x)
      (List.length_ofFn) ((isContig_iff_list x).mp hx.2)
    have hcnt : ∀ j : Fin n, (List.ofFn x).count j = c j := fun j ↦ by
      rw [count_ofFn_eq_card_filter, ← occupationCount_apply, hx.1]
    have hflat_c : List.ofFn x = flatBlocks c bs := by
      rw [hflat, flatBlocks, flatBlocks]; exact List.flatMap_congr fun a _ ↦ by rw [hcnt a]
    have hbs_B : ∀ a : Fin n, a ∈ bs ↔ a ∈ B := fun a ↦ by
      rw [hmem, ← List.count_pos_iff, hcnt a]; simp [B]
    let f : Fin bs.length → B := fun i ↦ ⟨bs[i.1], (hbs_B _).mp (List.getElem_mem i.isLt)⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      (List.nodup_iff_injective_getElem.mp hnd) (Subtype.ext_iff.mp h)
    have hf_surj : Function.Surjective f := fun v ↦ by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hbs_B v.1).mpr v.2)
      exact ⟨⟨i, hi⟩, Subtype.ext hget⟩
    let e : Fin bs.length ≃ B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hcard : B.card = bs.length := by simpa [Fintype.card_fin] using Fintype.card_congr e.symm
    let σ : Equiv.Perm (Fin B.card) := (finCongr hcard).trans (e.trans eB.symm)
    have hπbs : List.ofFn (πOf σ) = bs := List.ext_getElem (by simp [hcard]) fun i h1 h2 ↦ by
      simp only [List.getElem_ofFn, πOf, σ, Equiv.trans_apply, eB.apply_symm_apply]; rfl
    refine ⟨σ, Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hL := (hofFn σ).trans (by rw [hπbs, ← hflat_c])
    simpa using congrArg (fun L : List (Fin n) ↦ L[i.1]?) hL

private lemma two_mul_count_two_le_sum (xs : List ℕ) : 2 * xs.count 2 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, List.sum_cons]
    by_cases ha : a = 2
    · subst ha; simp; omega
    · simp [ha]; omega

/-- Theorem `\label{thm: 121-212}`: for all $n \ge 0$ (in particular $n \ge 1$),
$p_n(111, 121, 212) = \sum_{k=0}^n (n - k)!\, a_{n,k}$. -/
theorem avoidingCount_121_212_eq_sum (n : ℕ) :
    avoidingCount n {pat111, pat121, pat212} =
      ∑ k ∈ Finset.range (n + 1), (n - k).factorial * dyckDoubleCount n k := by
  classical
  let A := avoidingParkingFunctions n {pat111, pat121, pat212}
  let C := A.image occupationCount
  have hA_mem : ∀ x : Fin n → Fin n, x ∈ A ↔
      IsParkingFunction x ∧ HasLimitedPreferences 2 x ∧ IsContig x := fun x ↦ by
    simp only [A, mem_avoidingParkingFunctions, avoids_121_212_iff]
  have hC_mem : ∀ c : Fin n →₀ ℕ, c ∈ C ↔ IsParkingCount c ∧ ∀ j : Fin n, c j ≤ 2 := fun c ↦ by
    simp only [C, Finset.mem_image, hA_mem]
    constructor
    · rintro ⟨x, ⟨hpf, hlim, _⟩, rfl⟩
      exact ⟨(isParkingFunction_iff_isParkingCount x).mp hpf,
        fun j ↦ (hasLimitedPreferences_def 2 x ▸ hlim) j⟩
    · rintro ⟨hc1, hc2⟩
      have hc_eq : (Finset.univ.filter fun x : Fin n → Fin n ↦
          occupationCount x = c ∧ IsContig x).card =
          (Finset.univ.filter fun j : Fin n ↦ 0 < c j).card.factorial :=
        card_contig_fiber_eq_factorial c ((isParkingCount_iff).mp hc1).1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hc_eq ▸ Nat.factorial_pos _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨x, ⟨(isParkingFunction_iff_isParkingCount x).mpr (hx.1.symm ▸ hc1),
        by rw [hasLimitedPreferences_def, hx.1]; exact hc2, hx.2⟩, hx.1⟩
  have hA_card : avoidingCount n {pat111, pat121, pat212} =
      ∑ c ∈ C, (Finset.univ.filter fun j : Fin n ↦ 0 < c j).card.factorial := by
    rw [avoidingCount_def, Finset.card_eq_sum_card_fiberwise (s := A) (t := C) fun x hx ↦
      Finset.mem_image_of_mem _ hx]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hc1, hc2⟩ := (hC_mem c).mp hc
    rw [(by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA_mem]; exact
      ⟨fun ⟨⟨_, _, hc'⟩, ho⟩ ↦ ⟨ho, hc'⟩, fun ⟨ho, hc'⟩ ↦
        ⟨⟨(isParkingFunction_iff_isParkingCount x).mpr (ho.symm ▸ hc1),
          by rw [hasLimitedPreferences_def, ho]; exact hc2, hc'⟩, ho⟩⟩ :
      A.filter (fun x ↦ occupationCount x = c) =
        Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c ∧ IsContig x),
      card_contig_fiber_eq_factorial c ((isParkingCount_iff).mp hc1).1]
  let D₂ : Finset { p : DyckWord // p.semilength = n } :=
    Finset.univ.filter fun p ↦ ∀ r ∈ uRuns p.1.toList, r ≤ 2
  let φ : { p : DyckWord // p.semilength = n } → Fin n →₀ ℕ := fun p ↦
    occupationCount ((weaklyIncreasingParkingEquivDyckWord n).symm p).1
  have hφ_info : ∀ p ∈ D₂,
      (IsParkingFunction ((weaklyIncreasingParkingEquivDyckWord n).symm p).1 ∧
        ∀ j : Fin n, φ p j ≤ 2) ∧
      (uRuns p.1.toList).count 2 = (Finset.univ.filter fun j : Fin n ↦ φ p j = 2).card := by
    intro p hp
    let w := (weaklyIncreasingParkingEquivDyckWord n).symm p
    have hpx : (weaklyIncreasingParkingEquivDyckWord n w).1 = p.1 :=
      congrArg Subtype.val ((weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p)
    refine ⟨⟨(mem_weaklyIncreasingParkingFunctions.mp w.2).1, fun j ↦
      (hasLimitedPreferences_def 2 w.1 ▸ (hasLimitedPreferences_iff_forall_mem_uRuns_le 2 n w).mpr
        (hpx ▸ (Finset.mem_filter.mp hp).2)) j⟩, ?_⟩
    rw [← hpx, count_uRuns_weaklyIncreasingParkingEquivDyckWord n w (by omega : 1 ≤ 2)]
  have hC_eq_D : ∑ c ∈ C, (Finset.univ.filter fun j : Fin n ↦ 0 < c j).card.factorial =
      ∑ p ∈ D₂, (n - (uRuns p.1.toList).count 2).factorial := by
    symm
    refine Finset.sum_bij (fun p _ ↦ φ p) (fun p hp ↦ (hC_mem _).mpr
        ⟨(isParkingFunction_iff_isParkingCount _).mp (hφ_info p hp).1.1, (hφ_info p hp).1.2⟩)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun p hp ↦ ?_)
    · let w₁ := (weaklyIncreasingParkingEquivDyckWord n).symm p₁
      let w₂ := (weaklyIncreasingParkingEquivDyckWord n).symm p₂
      have hlist : List.ofFn w₁.1 = List.ofFn w₂.1 :=
        List.Perm.eq_of_pairwise'
          (mem_weaklyIncreasingParkingFunctions.mp w₁.2).2.sortedLE_ofFn.pairwise
          (mem_weaklyIncreasingParkingFunctions.mp w₂.2).2.sortedLE_ofFn.pairwise
          (List.perm_iff_count.mpr fun j ↦ by
            rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter,
              ← occupationCount_apply, ← occupationCount_apply]
            exact congrArg (fun f : Fin n →₀ ℕ ↦ f j) h)
      exact (weaklyIncreasingParkingEquivDyckWord n).symm.injective
        (Subtype.ext (List.ofFn_injective hlist))
    · obtain ⟨x, hx, hocc⟩ := Finset.mem_image.mp hc
      let w0 : Fin n → Fin n := x ∘ Tuple.sort x
      have hw0_mem : w0 ∈ weaklyIncreasingParkingFunctions n :=
        mem_weaklyIncreasingParkingFunctions.mpr
          ⟨(isParkingFunction_comp_equiv x (Tuple.sort x)).mpr ((hA_mem x).mp hx).1,
            Tuple.monotone_sort x⟩
      have hw0_occ : occupationCount w0 = c := hocc ▸ occupationCount_comp_equiv x (Tuple.sort x)
      refine ⟨weaklyIncreasingParkingEquivDyckWord n ⟨w0, hw0_mem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hasLimitedPreferences_iff_forall_mem_uRuns_le 2 n ⟨w0, hw0_mem⟩).mp
            (by rw [hasLimitedPreferences_def, hw0_occ]; exact ((hC_mem c).mp hc).2)⟩, ?_⟩
      dsimp only [φ]
      rw [(weaklyIncreasingParkingEquivDyckWord n).symm_apply_apply]
      exact hw0_occ
    · obtain ⟨⟨_, hlim⟩, hcnt2⟩ := hφ_info p hp
      have hsum : ∑ j : Fin n, φ p j = n :=
        sum_occupationCount ((weaklyIncreasingParkingEquivDyckWord n).symm p).1
      have hstep : ∀ j : Fin n,
          φ p j = (if 0 < φ p j then 1 else 0) + (if φ p j = 2 then 1 else 0) := fun j ↦ by
        have := hlim j; rcases (by omega : φ p j = 0 ∨ φ p j = 1 ∨ φ p j = 2) with h | h | h <;>
          simp [h]
      have hsplit : n = (Finset.univ.filter fun j : Fin n ↦ 0 < φ p j).card +
          (Finset.univ.filter fun j : Fin n ↦ φ p j = 2).card := by
        conv_lhs => rw [← hsum]
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_add_distrib,
          ← Finset.card_filter, ← Finset.card_filter]
      exact congrArg Nat.factorial (by rw [hcnt2]; omega)
  rw [hA_card, hC_eq_D, ← Finset.sum_fiberwise_of_maps_to (s := D₂) (t := Finset.range (n + 1))
    (g := fun p ↦ (uRuns p.1.toList).count 2) fun p _ ↦ Finset.mem_range.mpr (by
      have hsum : (uRuns p.1.toList).sum = n := by rw [sum_uRuns]; exact p.2
      have := two_mul_count_two_le_sum (uRuns p.1.toList); omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
    Finset.sum_const, smul_eq_mul, mul_comm, dyckDoubleCount_def]
  congr 2; ext p; simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and]

end Theorem121_212

end Papers.arxiv_2610_02489
