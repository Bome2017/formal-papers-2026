module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.HallMatching

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Capacity-Two Hall Assignment Lemma (`arXiv:2608.06073`)

Formalization of the capacity-two Hall assignment lemma from Section 2
of Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.exists_capacityTwo_map_of_hall`: capacity-two Hall assignment lemma
  giving `f : Q → P` with all loads at most `2`, exactly `def(G)` vertices of load `2`, and
  `|Q| - def(G)` used vertices.

## Source correspondence

- `final3__2_.tex` (, lines 113–135):
  `exists_capacityTwo_map_of_hall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

open Finset

private def IsCapTwoMap {P Q : Type*} [Fintype Q] [DecidableEq P]
    (E : P → Q → Prop) (f : Q → P) : Prop :=
  (∀ q : Q, E (f q) q) ∧ ∀ p : P, (Finset.univ.filter fun q : Q ↦ f q = p).card ≤ 2

private lemma exists_capTwoMap_of_hall {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (E : P → Q → Prop)
    (hHall : ∀ Y : Finset Q, Y.card ≤ 2 * (Y.biUnion (bipartiteNbrs E)).card) :
    ∃ f : Q → P, IsCapTwoMap E f := by
  classical
  let t₂ : Q → Finset (P ⊕ P) := fun q ↦ (bipartiteNbrs E q).disjSum (bipartiteNbrs E q)
  have hbi : ∀ Y : Finset Q,
      Y.biUnion t₂ = (Y.biUnion (bipartiteNbrs E)).disjSum (Y.biUnion (bipartiteNbrs E)) := by
    intro Y
    ext z
    rcases z with p | p <;> simp [t₂]
  have hHall₂ : ∀ Y : Finset Q, Y.card ≤ (Y.biUnion t₂).card := by
    intro Y
    have hle := hHall Y
    rw [hbi Y, Finset.card_disjSum]
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t₂).mp hHall₂
  let f : Q → P := fun q ↦ Sum.elim id id (φ q)
  refine ⟨f, ?_, ?_⟩
  · intro q
    have hmem := hφ_mem q
    cases hq : φ q with
    | inl p =>
      rw [hq] at hmem
      have hp : p ∈ bipartiteNbrs E q := by simpa [t₂] using hmem
      simpa [f, hq] using (mem_bipartiteNbrs E q p).mp hp
    | inr p =>
      rw [hq] at hmem
      have hp : p ∈ bipartiteNbrs E q := by simpa [t₂] using hmem
      simpa [f, hq] using (mem_bipartiteNbrs E q p).mp hp
  · intro p
    have hsub : (Finset.univ.filter fun q : Q ↦ f q = p).image φ ⊆
        ({Sum.inl p, Sum.inr p} : Finset (P ⊕ P)) := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hfq : f q = p := (Finset.mem_filter.mp hq).2
      cases hφq : φ q with
      | inl p' =>
        have hp' : p' = p := by simpa [f, hφq] using hfq
        simp [hp']
      | inr p' =>
        have hp' : p' = p := by simpa [f, hφq] using hfq
        simp [hp']
    calc
      (Finset.univ.filter fun q : Q ↦ f q = p).card
          = ((Finset.univ.filter fun q : Q ↦ f q = p).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ ({Sum.inl p, Sum.inr p} : Finset (P ⊕ P)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private lemma card_image_add_card_loadTwo {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (f : Q → P) (hload : ∀ p : P, (Finset.univ.filter fun q : Q ↦ f q = p).card ≤ 2) :
    (Finset.univ.image f).card +
      (Finset.univ.filter fun p : P ↦
        (Finset.univ.filter fun q : Q ↦ f q = p).card = 2).card = Fintype.card Q := by
  let S : Finset P := Finset.univ.image f
  let load : P → ℕ := fun p ↦ (Finset.univ.filter fun q : Q ↦ f q = p).card
  have hQ : Fintype.card Q = ∑ p ∈ S, load p := by
    rw [← Finset.card_univ]
    simpa [S, load] using Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset Q))
      (t := S) fun q _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ q)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p ↦ load p = 2) load
  have hcards := Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ load p = 2)
  have hS₂ : S.filter (fun p ↦ load p = 2) = Finset.univ.filter (fun p ↦ load p = 2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hp
    have hpos : 0 < load p := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩
  have hsum₂ : ∑ p ∈ S.filter (fun p ↦ load p = 2), load p =
      2 * (S.filter (fun p ↦ load p = 2)).card := by
    rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2]
    simp [Finset.sum_const, mul_comm]
  have hsum₁ : ∑ p ∈ S.filter (fun p ↦ ¬ load p = 2), load p =
      (S.filter (fun p ↦ ¬ load p = 2)).card := by
    have h1 : ∀ p ∈ S.filter (fun p ↦ ¬ load p = 2), load p = 1 := by
      intro p hp
      obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, _, hfq⟩ := Finset.mem_image.mp hpS
      have hpos : 0 < load p := Finset.card_pos.mpr
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hfq⟩⟩
      have hle : load p ≤ 2 := hload p
      omega
    rw [Finset.sum_congr rfl h1]
    simp
  rw [hS₂] at hsplit hcards hsum₂
  rw [hsum₂, hsum₁] at hsplit
  change #S + (Finset.univ.filter fun p : P ↦ load p = 2).card = Fintype.card Q
  omega

private lemma exists_least_nat (P : ℕ → Prop) :
    ∀ n : ℕ, P n → ∃ r ≤ n, P r ∧ ∀ j < r, ¬ P j := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : ∃ j < n, P j
    · obtain ⟨j, hj, hpj⟩ := h
      obtain ⟨r, hrj, hpr, hmin⟩ := ih j hj hpj
      exact ⟨r, le_trans hrj (Nat.le_of_lt hj), hpr, hmin⟩
    · push Not at h
      exact ⟨n, le_rfl, hn, h⟩

private noncomputable def augReassign {P Q : Type*} (f : Q → P)
    {r : ℕ} (q : Fin (r + 1) → Q) (p : Fin (r + 1) → P) (x : Q) : P :=
  @dite P (∃ i : Fin (r + 1), q i = x) (Classical.propDecidable _)
    (fun hx ↦ p (Classical.choose hx)) (fun _ ↦ f x)

private lemma augReassign_apply_chain {P Q : Type*} (f : Q → P) {r : ℕ}
    {q : Fin (r + 1) → Q} (p : Fin (r + 1) → P) (hq_inj : Function.Injective q)
    (i : Fin (r + 1)) :
    augReassign f q p (q i) = p i := by
  classical
  have hx : ∃ j : Fin (r + 1), q j = q i := ⟨i, rfl⟩
  simp only [augReassign, hx, ↓reduceDIte]
  congr 1
  exact hq_inj (Classical.choose_spec hx)

private lemma augReassign_apply_not_mem {P Q : Type*} (f : Q → P) {r : ℕ}
    (q : Fin (r + 1) → Q) (p : Fin (r + 1) → P)
    {x : Q} (hx : ∀ i : Fin (r + 1), q i ≠ x) :
    augReassign f q p x = f x := by
  classical
  have hnot : ¬ ∃ i : Fin (r + 1), q i = x := by
    rintro ⟨i, hi⟩
    exact hx i hi
  simp only [augReassign, hnot, ↓reduceDIte]

private lemma isCapTwoMap_augReassign {P Q : Type*} [Fintype Q] [DecidableEq P]
    (E : P → Q → Prop) (f : Q → P) (hf : IsCapTwoMap E f)
    (m : Finset.univ.image f → Q)
    (hm_spec : ∀ p : Finset.univ.image f, f (m p) = p.1)
    (D : Finset Q) (g : D → P) (hgE : ∀ q : D, E (g q) q.1)
    (r : ℕ) (q : Fin (r + 1) → Q) (p : Fin (r + 1) → P)
    (hq_inj : Function.Injective q) (hp_inj : Function.Injective p)
    (hqg : ∀ i : Fin (r + 1), ∃ hq : q i ∈ D, g ⟨q i, hq⟩ = p i)
    (hpm : ∀ i : Fin r, ∃ hp : p i.castSucc ∈ Finset.univ.image f,
      q i.succ = m ⟨p i.castSucc, hp⟩)
    (hplast_notS : p ⟨r, Nat.lt_succ_self r⟩ ∉ Finset.univ.image f) :
    IsCapTwoMap E (augReassign f q p) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : ∃ i : Fin (r + 1), q i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [augReassign_apply_chain f p hq_inj i]
      obtain ⟨hqD, hgi⟩ := hqg i
      rw [← hgi]
      exact hgE ⟨q i, hqD⟩
    · push Not at hx
      rw [augReassign_apply_not_mem f q p hx]
      exact hf.1 x
  · intro y
    by_cases hy : ∃ i : Fin (r + 1), p i = y
    · obtain ⟨i, rfl⟩ := hy
      by_cases hi_last : i.val = r
      · have hp_notS : p i ∉ Finset.univ.image f := by
          have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hi_last
          rw [hi_eq]
          exact hplast_notS
        have hsub : (Finset.univ.filter fun x : Q ↦ augReassign f q p x = p i) ⊆ {q i} := by
          intro x hx
          have hfx : augReassign f q p x = p i := (Finset.mem_filter.mp hx).2
          by_cases hxq : ∃ k : Fin (r + 1), q k = x
          · obtain ⟨k, rfl⟩ := hxq
            rw [augReassign_apply_chain f p hq_inj k] at hfx
            rw [hp_inj hfx]
            simp
          · push Not at hxq
            rw [augReassign_apply_not_mem f q p hxq] at hfx
            exact False.elim (hp_notS (hfx ▸ Finset.mem_image_of_mem f (Finset.mem_univ x)))
        calc
          (Finset.univ.filter fun x : Q ↦ augReassign f q p x = p i).card ≤
              ({q i} : Finset Q).card := Finset.card_le_card hsub
          _ ≤ 2 := by simp
      · have hir : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi_last
        let j : Fin r := ⟨i.val, hir⟩
        have hj_cast : j.castSucc = i := Fin.ext rfl
        obtain ⟨hpS, hqj⟩ := hpm j
        have hfqj : f (q j.succ) = p i := by
          rw [hqj, hm_spec ⟨p j.castSucc, hpS⟩]
          exact congrArg p hj_cast
        have hqj_mem : q j.succ ∈ Finset.univ.filter fun x : Q ↦ f x = p i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfqj⟩
        have hsub : (Finset.univ.filter fun x : Q ↦ augReassign f q p x = p i) ⊆
            insert (q i) ((Finset.univ.filter fun x : Q ↦ f x = p i).erase (q j.succ)) := by
          intro x hx
          have hfx : augReassign f q p x = p i := (Finset.mem_filter.mp hx).2
          by_cases hxq : ∃ k : Fin (r + 1), q k = x
          · obtain ⟨k, rfl⟩ := hxq
            rw [augReassign_apply_chain f p hq_inj k] at hfx
            rw [hp_inj hfx]
            exact Finset.mem_insert_self _ _
          · push Not at hxq
            rw [augReassign_apply_not_mem f q p hxq] at hfx
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
            · exact (hxq j.succ).symm
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩
        have hcard_erase :
            ((Finset.univ.filter fun x : Q ↦ f x = p i).erase (q j.succ)).card + 1 =
              (Finset.univ.filter fun x : Q ↦ f x = p i).card :=
          Finset.card_erase_add_one hqj_mem
        have hle1 : (Finset.univ.filter fun x : Q ↦ augReassign f q p x = p i).card ≤
            ((Finset.univ.filter fun x : Q ↦ f x = p i).erase (q j.succ)).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hle2 := hf.2 (p i)
        omega
    · push Not at hy
      have hsub : (Finset.univ.filter fun x : Q ↦ augReassign f q p x = y) ⊆
          Finset.univ.filter fun x : Q ↦ f x = y := by
        intro x hx
        have hfx : augReassign f q p x = y := (Finset.mem_filter.mp hx).2
        have hxq : ∀ k : Fin (r + 1), q k ≠ x := by
          intro k hkx
          rw [← hkx, augReassign_apply_chain f p hq_inj k] at hfx
          exact hy k hfx
        rw [augReassign_apply_not_mem f q p hxq] at hfx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩
      exact (Finset.card_le_card hsub).trans (hf.2 y)

private lemma card_image_lt_augReassign {P Q : Type*} [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (f : Q → P)
    (m : Finset.univ.image f → Q)
    (hm_spec : ∀ p : Finset.univ.image f, f (m p) = p.1)
    (D_M D : Finset Q) (hm_mem : ∀ p : Finset.univ.image f, m p ∈ D_M)
    (r : ℕ) (q : Fin (r + 1) → Q) (p : Fin (r + 1) → P)
    (hq_inj : Function.Injective q) (hq0 : q 0 ∈ D \ D_M)
    (hpm : ∀ i : Fin r, ∃ hp : p i.castSucc ∈ Finset.univ.image f,
      q i.succ = m ⟨p i.castSucc, hp⟩)
    (hplast_notS : p ⟨r, Nat.lt_succ_self r⟩ ∉ Finset.univ.image f) :
    (Finset.univ.image f).card < (Finset.univ.image (augReassign f q p)).card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro y hy
    by_cases hyp : ∃ i : Fin (r + 1), p i = y
    · obtain ⟨i, rfl⟩ := hyp
      exact Finset.mem_image.mpr
        ⟨q i, Finset.mem_univ _, augReassign_apply_chain f p hq_inj i⟩
    · push Not at hyp
      have hxq : ∀ k : Fin (r + 1), q k ≠ m ⟨y, hy⟩ := by
        intro k hmk
        rcases k with ⟨kval, hklt⟩
        cases kval with
        | zero =>
          have h0 : (⟨0, hklt⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
          rw [h0] at hmk
          have hmemM : m ⟨y, hy⟩ ∈ D_M := hm_mem ⟨y, hy⟩
          rw [← hmk] at hmemM
          exact (Finset.mem_sdiff.mp hq0).2 hmemM
        | succ k' =>
          have hk'_lt : k' < r := Nat.succ_lt_succ_iff.mp hklt
          let j : Fin r := ⟨k', hk'_lt⟩
          have hj_eq : (⟨k' + 1, hklt⟩ : Fin (r + 1)) = j.succ := Fin.ext rfl
          rw [hj_eq] at hmk
          obtain ⟨hpS, hqj⟩ := hpm j
          have hfy : y = p j.castSucc := by
            calc
              y = f (m ⟨y, hy⟩) := (hm_spec ⟨y, hy⟩).symm
              _ = f (q j.succ) := by rw [hmk]
              _ = f (m ⟨p j.castSucc, hpS⟩) := by rw [hqj]
              _ = p j.castSucc := hm_spec ⟨p j.castSucc, hpS⟩
          exact hyp j.castSucc hfy.symm
      refine Finset.mem_image.mpr ⟨m ⟨y, hy⟩, Finset.mem_univ _, ?_⟩
      rw [augReassign_apply_not_mem f q p hxq, hm_spec ⟨y, hy⟩]
  · intro heq
    have hmem : p ⟨r, Nat.lt_succ_self r⟩ ∈ Finset.univ.image (augReassign f q p) :=
      Finset.mem_image.mpr ⟨q ⟨r, Nat.lt_succ_self r⟩, Finset.mem_univ _,
        augReassign_apply_chain f p hq_inj _⟩
    rw [← heq] at hmem
    exact hplast_notS hmem

private lemma exists_strictly_larger_capTwoMap {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] (E : P → Q → Prop) (f : Q → P) (hf : IsCapTwoMap E f)
    (hlt : (Finset.univ.image f).card < bipartiteMatchingNum E) :
    ∃ f' : Q → P, IsCapTwoMap E f' ∧
      (Finset.univ.image f).card < (Finset.univ.image f').card := by
  classical
  let S : Finset P := Finset.univ.image f
  have hrep : ∀ p : S, ∃ q : Q, f q = p.1 := by
    intro p
    obtain ⟨q, _, hfq⟩ := Finset.mem_image.mp p.2
    exact ⟨q, hfq⟩
  let m : S → Q := fun p ↦ Classical.choose (hrep p)
  have hm_spec : ∀ p : S, f (m p) = p.1 := fun p ↦ Classical.choose_spec (hrep p)
  have hm_inj : Function.Injective m := by
    intro p₁ p₂ hp
    apply Subtype.ext
    rw [← hm_spec p₁, ← hm_spec p₂, hp]
  let D_M : Finset Q := (Finset.univ : Finset S).image m
  have hm_mem : ∀ p : S, m p ∈ D_M := fun p ↦ Finset.mem_image_of_mem m (Finset.mem_univ p)
  have hDM_card : #D_M = #S := by
    rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
  obtain ⟨D, g, hg_inj, hgE, hD_card⟩ := exists_partialInjective_card_eq_bipartiteMatchingNum E
  have hcard_lt : #D_M < #D := by simpa [hDM_card, hD_card, S] using hlt
  obtain ⟨n, -, hstab⟩ := exists_augReachQ_stable D_M D S m g
  obtain ⟨pk, hpk_reach, hpk_notS⟩ :=
    exists_augReachP_notMem D_M D S m g hm_inj hm_mem hg_inj hcard_lt n hstab
  obtain ⟨r, -, hr_mem, hr_min⟩ :=
    exists_least_nat (fun j ↦ pk ∈ augReachP D_M D S m g j) n hpk_reach
  obtain ⟨q, p, hq0, hqg, hpm, hplast, hqreach, hpreach⟩ :=
    exists_chain_of_augReachP D_M D S m g r pk hr_mem hr_min
  have hq_inj : Function.Injective q := by
    intro i₁ i₂ hqeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_i | hgt_i
    · exact (hqreach i₂).2 i₁.1 hlt_i (hqeq ▸ (hqreach i₁).1)
    · exact (hqreach i₁).2 i₂.1 hgt_i (hqeq.symm ▸ (hqreach i₂).1)
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ hpeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_i | hgt_i
    · exact (hpreach i₂).2 i₁.1 hlt_i (hpeq ▸ (hpreach i₁).1)
    · exact (hpreach i₁).2 i₂.1 hgt_i (hpeq.symm ▸ (hpreach i₂).1)
  exact ⟨augReassign f q p,
    isCapTwoMap_augReassign E f hf m hm_spec D g hgE r q p hq_inj hp_inj hqg hpm
      (hplast ▸ hpk_notS),
    card_image_lt_augReassign f m hm_spec D_M D hm_mem r q p hq_inj hq0 hpm
      (hplast ▸ hpk_notS)⟩

/-- Capacity-two Hall assignment lemma: if every `Y ⊆ Q` satisfies `|Y| ≤ 2 * |Γ(Y)|`, then there
is an assignment `f : Q → P` along `E` whose loads `|f⁻¹(p)|` are at most `2`, with exactly
`Finset.hallDeficiency (bipartiteNbrs E)` vertices of load `2` and
`Fintype.card Q - Finset.hallDeficiency (bipartiteNbrs E)` used vertices. -/
theorem exists_capacityTwo_map_of_hall {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (E : P → Q → Prop)
    (hHall : ∀ Y : Finset Q, Y.card ≤ 2 * (Y.biUnion (bipartiteNbrs E)).card) :
    ∃ f : Q → P,
      (∀ q : Q, E (f q) q) ∧
      (∀ p : P, (Finset.univ.filter fun q : Q ↦ f q = p).card ≤ 2) ∧
      (Finset.univ.filter fun p : P ↦
        (Finset.univ.filter fun q : Q ↦ f q = p).card = 2).card =
          Finset.hallDeficiency (bipartiteNbrs E) ∧
      (Finset.univ.filter fun p : P ↦
        (Finset.univ.filter fun q : Q ↦ f q = p).Nonempty).card =
          Fintype.card Q - Finset.hallDeficiency (bipartiteNbrs E) := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_capTwoMap_of_hall E hHall
  let sizes : Finset ℕ := (Finset.range (Fintype.card P + 1)).filter fun k ↦
    ∃ f : Q → P, IsCapTwoMap E f ∧ (Finset.univ.image f).card = k
  have hsizes_ne : sizes.Nonempty := by
    refine ⟨(Finset.univ.image f₀).card, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), f₀, hf₀, rfl⟩
  obtain ⟨kMax, hkMax_mem, hkMax_eq⟩ := Finset.exists_mem_eq_sup sizes hsizes_ne id
  obtain ⟨f, hf, hfk⟩ := (Finset.mem_filter.mp hkMax_mem).2
  let S : Finset P := Finset.univ.image f
  have hS_le : #S ≤ bipartiteMatchingNum E := by
    have hrep : ∀ p : S, ∃ q : Q, f q = p.1 := by
      intro p
      obtain ⟨q, _, hfq⟩ := Finset.mem_image.mp p.2
      exact ⟨q, hfq⟩
    let m : S → Q := fun p ↦ Classical.choose (hrep p)
    have hm_spec : ∀ p : S, f (m p) = p.1 := fun p ↦ Classical.choose_spec (hrep p)
    have hm_inj : Function.Injective m := by
      intro p₁ p₂ hp
      apply Subtype.ext
      rw [← hm_spec p₁, ← hm_spec p₂, hp]
    let D_M : Finset Q := (Finset.univ : Finset S).image m
    have hDM_card : #D_M = #S := by
      rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
    have hfM_inj : Function.Injective (fun q : D_M ↦ f q.1) := by
      intro q₁ q₂ hq
      obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp q₁.2
      obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp q₂.2
      have hp_eq : p₁ = p₂ := Subtype.ext (by
        rw [← hm_spec p₁, ← hm_spec p₂, hp₁, hp₂]
        exact hq)
      exact Subtype.ext (by rw [← hp₁, ← hp₂, hp_eq])
    rw [← hDM_card]
    exact card_le_bipartiteMatchingNum E (fun q : D_M ↦ f q.1) hfM_inj fun q ↦ hf.1 q.1
  have hS_not_lt : ¬ #S < bipartiteMatchingNum E := by
    intro hlt
    obtain ⟨f', hf', hlt'⟩ := exists_strictly_larger_capTwoMap E f hf hlt
    have hmem' : (Finset.univ.image f').card ∈ sizes :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), f', hf', rfl⟩
    have hle' : (Finset.univ.image f').card ≤ kMax := by
      change (Finset.univ.image f').card ≤ id kMax
      rw [← hkMax_eq]
      exact Finset.le_sup (f := id) hmem'
    omega
  have hS_eq_nu : #S = bipartiteMatchingNum E := le_antisymm hS_le (not_lt.mp hS_not_lt)
  have hS_eq_sub : #S = Fintype.card Q - Finset.hallDeficiency (bipartiteNbrs E) := by
    have hadd := bipartiteMatchingNum_add_hallDeficiency E
    omega
  have hload_sum : #S + (Finset.univ.filter fun p : P ↦
      (Finset.univ.filter fun q : Q ↦ f q = p).card = 2).card = Fintype.card Q :=
    card_image_add_card_loadTwo f hf.2
  have hS_filter : (Finset.univ.filter fun p : P ↦
      (Finset.univ.filter fun q : Q ↦ f q = p).Nonempty) = S := by
    ext p
    simp [S, Finset.Nonempty]
  refine ⟨f, hf.1, hf.2, ?_, ?_⟩
  · have hbd : Finset.hallDeficiency (bipartiteNbrs E) ≤ Fintype.card Q :=
      Finset.hallDeficiency_le_card (bipartiteNbrs E)
    omega
  · rw [hS_filter]
    exact hS_eq_sub

end Papers.arxiv_2608_06073
