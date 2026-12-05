module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jerzy Kąkol,
   "Pointwise function spaces over compacta are not weak Banach spaces", arXiv:2608.17549,
   https://arxiv.org/abs/2608.17549. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Nth

/-!
# Countable Uniform $\Delta$-System Lemma

This file formalizes the countable $k$-uniform $\Delta$-system lemma (Erdős–Rado) as used in
Kania and Kąkol, *Pointwise function spaces over compacta are not weak Banach spaces*
(`arXiv:2608.17549`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_17549.lem_delta_system`: Countable $k$-uniform $\Delta$-system lemma,
  producing a strictly increasing subsequence `(F (σ j))`, finite root `A` with `A.ncard < k`,
  and pairwise disjoint nonempty finite petals `P j = F (σ j) \ A` disjoint from `A` with
  `F (σ j) = A ∪ P j`.

## Source correspondence

* `lem_delta_system` corresponds to Lemma `lem:delta-system`
  (`main.tex`, lines 213–232).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17549

open scoped Function

/-- **Countable $k$-uniform $\Delta$-system lemma** (Erdős–Rado): every sequence of pairwise
distinct $k$-element subsets of `α` admits a strictly increasing subsequence `(F (σ j))` of
the form `F (σ j) = A ∪ P j`, where `A` is a finite root with `A.ncard < k` and the petals
`P j` are pairwise disjoint nonempty finite sets disjoint from `A`
(with `P j = F (σ j) \ A`). -/
theorem lem_delta_system {α : Type*} (k : ℕ) {F : ℕ → Set α}
    (hfin : ∀ n, (F n).Finite) (hcard : ∀ n, (F n).ncard = k) (hinj : Function.Injective F) :
    ∃ (σ : ℕ → ℕ) (A : Set α) (P : ℕ → Set α),
      StrictMono σ ∧ A.Finite ∧ A.ncard < k ∧
        (∀ j, (P j).Finite ∧ (P j).Nonempty) ∧ (∀ j, Disjoint A (P j)) ∧
        Pairwise (Disjoint on P) ∧ ∀ j, F (σ j) = A ∪ P j ∧ P j = F (σ j) \ A := by
  classical
  induction k generalizing F with
  | zero =>
    have h0 : F 0 = ∅ := (Set.ncard_eq_zero (hfin 0)).mp (hcard 0)
    have h1 : F 1 = ∅ := (Set.ncard_eq_zero (hfin 1)).mp (hcard 1)
    exact absurd (hinj (h0.trans h1.symm)) (by decide)
  | succ k ih =>
    rcases k with _ | k
    · refine ⟨id, ∅, F, strictMono_id, Set.finite_empty, by simp, ?_, ?_, ?_, ?_⟩
      · intro j
        refine ⟨hfin j, Set.nonempty_of_ncard_ne_zero ?_⟩
        rw [hcard j]
        decide
      · intro j
        exact disjoint_bot_left
      · intro i j hij
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard i)
        obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (hcard j)
        have hab : a ≠ b := by
          rintro rfl
          exact hij (hinj (ha.trans hb.symm))
        change Disjoint (F i) (F j)
        rw [ha, hb]
        exact Set.disjoint_singleton.mpr hab
      · intro j
        simp
    · by_cases hex : ∃ x : α, {n : ℕ | x ∈ F n}.Infinite
      · obtain ⟨x, hx⟩ := hex
        let τ : ℕ → ℕ := Nat.nth (fun n ↦ x ∈ F n)
        have hτ_mono : StrictMono τ := Nat.nth_strictMono hx
        have hx_mem : ∀ n, x ∈ F (τ n) := Nat.nth_mem_of_infinite hx
        let F' : ℕ → Set α := fun n ↦ F (τ n) \ {x}
        have hfin' : ∀ n, (F' n).Finite := fun n ↦ (hfin (τ n)).sdiff
        have hcard' : ∀ n, (F' n).ncard = k + 1 := by
          intro n
          rw [Set.ncard_sdiff_singleton_of_mem (hx_mem n), hcard (τ n)]
          omega
        have hinj' : Function.Injective F' := by
          intro m n hmn
          have hFm : insert x (F' m) = F (τ m) := by
            ext y
            by_cases hy : y = x <;> simp [F', hy, hx_mem m]
          have hFn : insert x (F' n) = F (τ n) := by
            ext y
            by_cases hy : y = x <;> simp [F', hy, hx_mem n]
          have hEq : F (τ m) = F (τ n) := hFm.symm.trans (congrArg (insert x) hmn |>.trans hFn)
          exact hτ_mono.injective (hinj hEq)
        obtain ⟨σ', A', P', hσ', hA'fin, hA'card, hP', hdisj', hpair', heq'⟩ :=
          ih hfin' hcard' hinj'
        have hx_not_P' : ∀ j, x ∉ P' j := by
          intro j hxP
          have hxF' : x ∈ F' (σ' j) := by
            rw [(heq' j).1]
            exact Or.inr hxP
          exact hxF'.2 rfl
        refine ⟨τ ∘ σ', insert x A', P', hτ_mono.comp hσ', hA'fin.insert x, ?_, hP', ?_, hpair',
          ?_⟩
        · exact (Set.ncard_insert_le x A').trans_lt (Nat.add_lt_add_right hA'card 1)
        · intro j
          exact Set.disjoint_insert_left.mpr ⟨hx_not_P' j, hdisj' j⟩
        · intro j
          constructor
          · ext y
            have hF'eq := (heq' j).1
            constructor
            · intro hy
              by_cases hyx : y = x
              · subst hyx
                exact Or.inl (Set.mem_insert _ _)
              · have hyF' : y ∈ F' (σ' j) := ⟨hy, hyx⟩
                rw [hF'eq] at hyF'
                rcases hyF' with hyA' | hyP'
                · exact Or.inl (Set.mem_insert_of_mem x hyA')
                · exact Or.inr hyP'
            · rintro ((rfl | hyA') | hyP')
              · exact hx_mem (σ' j)
              · have hyF' : y ∈ F' (σ' j) := by
                  rw [hF'eq]
                  exact Or.inl hyA'
                exact hyF'.1
              · have hyF' : y ∈ F' (σ' j) := by
                  rw [hF'eq]
                  exact Or.inr hyP'
                exact hyF'.1
          · ext y
            have hP'eq := (heq' j).2
            constructor
            · intro hyP'
              have hyF' : y ∈ F' (σ' j) \ A' := hP'eq ▸ hyP'
              refine ⟨hyF'.1.1, ?_⟩
              rintro (rfl | hyA')
              · exact hyF'.1.2 rfl
              · exact hyF'.2 hyA'
            · rintro ⟨hyF, hy_not_ins⟩
              rw [hP'eq]
              refine ⟨⟨hyF, fun hyx ↦ hy_not_ins (Or.inl hyx)⟩,
                fun hyA' ↦ hy_not_ins (Or.inr hyA')⟩
      · have hfin_mem : ∀ x : α, {n : ℕ | x ∈ F n}.Finite :=
          fun x ↦ Set.not_infinite.mp fun h ↦ hex ⟨x, h⟩
        have hstep :
            ∀ l : List ℕ, ∃ n : ℕ, (∀ m ∈ l, m < n) ∧ ∀ m ∈ l, Disjoint (F n) (F m) := by
          intro l
          let bad : Set ℕ :=
            (⋃ m ∈ {m : ℕ | m ∈ l}, Set.Iic m) ∪
              ⋃ x ∈ (⋃ m ∈ {m : ℕ | m ∈ l}, F m), {n : ℕ | x ∈ F n}
          have hbad : bad.Finite := by
            refine (l.finite_toSet.biUnion fun m _ ↦ Set.finite_Iic m).union ?_
            exact (l.finite_toSet.biUnion fun m _ ↦ hfin m).biUnion fun x _ ↦ hfin_mem x
          obtain ⟨n, hn⟩ := hbad.exists_notMem
          refine ⟨n, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
          · by_contra hle
            exact hn (Or.inl (Set.mem_iUnion₂.mpr ⟨m, hm, not_lt.mp hle⟩))
          · rw [Set.disjoint_left]
            intro x hxn hxm
            exact hn (Or.inr (Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion₂.mpr ⟨m, hm, hxm⟩, hxn⟩))
        let next : List ℕ → ℕ := fun l ↦ Classical.choose (hstep l)
        let seq : ℕ → List ℕ := Nat.rec [] (fun _ acc ↦ acc ++ [next acc])
        let σ : ℕ → ℕ := fun j ↦ next (seq j)
        have hmem_seq : ∀ j m, m ∈ seq j ↔ ∃ i < j, m = σ i := by
          intro j
          induction j with
          | zero => simp [seq]
          | succ j ihj =>
            intro m
            change m ∈ seq j ++ [σ j] ↔ ∃ i < j + 1, m = σ i
            rw [List.mem_append, List.mem_singleton, ihj]
            constructor
            · rintro (⟨i, hi, rfl⟩ | rfl)
              · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
              · exact ⟨j, Nat.lt_succ_self j, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
              · exact Or.inl ⟨i, hi, rfl⟩
              · exact Or.inr rfl
        have hσ_mono : StrictMono σ := by
          intro i j hij
          exact (Classical.choose_spec (hstep (seq j))).1 (σ i)
            ((hmem_seq j (σ i)).mpr ⟨i, hij, rfl⟩)
        have hpair : Pairwise (Disjoint on fun j ↦ F (σ j)) := by
          intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · exact ((Classical.choose_spec (hstep (seq j))).2 (σ i)
              ((hmem_seq j (σ i)).mpr ⟨i, h, rfl⟩)).symm
          · exact (Classical.choose_spec (hstep (seq i))).2 (σ j)
              ((hmem_seq i (σ j)).mpr ⟨j, h, rfl⟩)
        refine ⟨σ, ∅, fun j ↦ F (σ j), hσ_mono, Set.finite_empty, by simp, ?_, ?_, hpair, ?_⟩
        · intro j
          refine ⟨hfin (σ j), Set.nonempty_of_ncard_ne_zero ?_⟩
          rw [hcard (σ j)]
          exact Nat.succ_ne_zero _
        · intro j
          exact disjoint_bot_left
        · intro j
          simp

end Papers.arxiv_2608_17549
