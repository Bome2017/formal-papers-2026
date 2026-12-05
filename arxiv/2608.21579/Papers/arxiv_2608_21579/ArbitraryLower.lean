module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21579.ComparisonTree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Arbitrary Rankings

This module formalizes the `Ω(n log n + n k)` query-complexity lower bound for any possibly
randomized proper learner on unrestricted rankings over `n ≥ 3` items in the presence of at most
`k` untruthful counterexamples for Noga Alon, Shay Moran, and Shlomo Moran, *Sorting from
Counterexamples* (`arXiv:2608.21579v1`, Section 4.2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.CompTree.map`: lifts a comparison tree along an item embedding
  `ι : Fin m ↪ Fin n` and leaf extension `Equiv.Perm (Fin m) → Equiv.Perm (Fin n)`.
* `Papers.arxiv_2608_21579.mergeSortCompTree`: consistent MergeSort comparison tree on `2 ^ a`
  items with `minDepth ≥ (a * 2 ^ a) / 2`.
* `Papers.arxiv_2608_21579.arbitrary_sorting_lower_bound`: `Ω(n log n)` truthful lower bound.
* `Papers.arxiv_2608_21579.cyclePerm`: cyclic linear orders breaking one edge of the `n`-cycle.
* `Papers.arxiv_2608_21579.arbitrary_condorcet_lower_bound`: `Ω(n k)` lower bound from the
  Condorcet cycle.
* `Papers.arxiv_2608_21579.arbitrary_rankings_lower_bound`: combined `Ω(n log n + n k)` lower
  bound (`Theorem 4.5` / ).

## Source correspondence

* Section 4.2: `main.tex`
  (lines 1547–1753).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory
open scoped ENNReal

universe u

/-! ### Lifting comparison trees along item embeddings -/

/-- Lift a comparison tree `T` on `Fin m` along an embedding `ι : Fin m ↪ Fin n` and a leaf
mapping `f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)`. -/
def CompTree.map {m n : ℕ} (ι : Fin m ↪ Fin n)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)) : CompTree m → CompTree n
  | .leaf τ => .leaf (f τ)
  | .node i j hne l r => .node (ι i) (ι j) (ι.injective.ne hne) (l.map ι f) (r.map ι f)

@[simp]
theorem CompTree.map_leaf {m n : ℕ} (ι : Fin m ↪ Fin n)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    (CompTree.leaf τ).map ι f = .leaf (f τ) := by rfl

@[simp]
theorem CompTree.map_node {m n : ℕ} (ι : Fin m ↪ Fin n)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)) (i j : Fin m) (hne : i ≠ j)
    (l r : CompTree m) :
    (CompTree.node i j hne l r).map ι f =
      .node (ι i) (ι j) (ι.injective.ne hne) (l.map ι f) (r.map ι f) := by rfl

@[simp]
theorem CompTree.minDepth_map {m n : ℕ} (ι : Fin m ↪ Fin n)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)) (T : CompTree m) :
    (T.map ι f).minDepth = T.minDepth := by
  induction T with
  | leaf _ => simp
  | node _ _ _ _ _ ihl ihr => simp [ihl, ihr]

theorem CompTree.allLeaves_map_of {m n : ℕ} {ι : Fin m ↪ Fin n}
    {f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)} {P : Equiv.Perm (Fin n) → Prop}
    {T : CompTree m} (hT : T.AllLeaves (fun τ ↦ P (f τ))) :
    (T.map ι f).AllLeaves P := by
  induction T with
  | leaf _ =>
    rw [CompTree.map_leaf, CompTree.allLeaves_leaf]
    rwa [CompTree.allLeaves_leaf] at hT
  | node i j hne l r ihl ihr =>
    rw [CompTree.map_node, CompTree.allLeaves_node]
    rw [CompTree.allLeaves_node] at hT
    exact ⟨ihl hT.1, ihr hT.2⟩

theorem CompTree.isConsistent_map {m n : ℕ} {ι : Fin m ↪ Fin n}
    {f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)}
    (hf : ∀ (τ : Equiv.Perm (Fin m)) (i j : Fin m),
      Precedes (f τ) (ι i) (ι j) ↔ Precedes τ i j)
    {T : CompTree m} (hT : T.IsConsistent) : (T.map ι f).IsConsistent := by
  induction T with
  | leaf _ => simp
  | node i j hne l r ihl ihr =>
    rw [CompTree.map_node, CompTree.isConsistent_node]
    rw [CompTree.isConsistent_node] at hT
    refine ⟨?_, ?_, ihl hT.2.2.1, ihr hT.2.2.2⟩
    · exact CompTree.allLeaves_map_of (hT.1.mono fun τ hτ ↦ (hf τ i j).mpr hτ)
    · exact CompTree.allLeaves_map_of (hT.2.1.mono fun τ hτ ↦ (hf τ j i).mpr hτ)

/-! ### MergeSort balanced comparison tree and `Ω(n log n)` lower bound -/

/-- Build the permutation on `Fin m` whose position-to-item list is `l` (`π r = l[r]`). -/
noncomputable def permOfList {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) (hlen : l.length = m) :
    Equiv.Perm (Fin m) :=
  let g : Fin m → Fin m := fun r ↦ l[r.1]'(hlen.symm ▸ r.2)
  have hinj : Function.Injective g := fun r s hrs ↦ by
    have heq := (List.Nodup.getElem_inj_iff hl).mp hrs
    exact Fin.ext heq
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)

private lemma pairwise_precedes_permOfList {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (hlen : l.length = m) : l.Pairwise (Precedes (permOfList l hl hlen)) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  let π := permOfList l hl hlen
  have hpa : π ⟨a, hlen ▸ ha⟩ = l[a] := rfl
  have hpb : π ⟨b, hlen ▸ hb⟩ = l[b] := rfl
  change Precedes π l[a] l[b]
  rw [precedes_iff, ← hpa, ← hpb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Fin.lt_def.mpr hab

private lemma nodup_merge_left {m : ℕ} {a b : Fin m} {t₁ t₂ : List (Fin m)}
    (hnd : ((a :: t₁) ++ b :: t₂).Nodup) : (t₁ ++ b :: t₂).Nodup :=
  (List.nodup_cons.mp hnd).2

private lemma nodup_merge_right {m : ℕ} {a b : Fin m} {t₁ t₂ : List (Fin m)}
    (hnd : ((a :: t₁) ++ b :: t₂).Nodup) : ((a :: t₁) ++ t₂).Nodup := by
  have hperm : List.Perm ((a :: t₁) ++ b :: t₂) (b :: ((a :: t₁) ++ t₂)) := List.perm_middle
  exact (List.nodup_cons.mp ((hperm.nodup_iff).mp hnd)).2

/-- Continuation-passing comparison tree for merging two disjoint `Nodup` lists `l₁` and `l₂`. -/
def mergeTree {m : ℕ} :
    (l₁ l₂ : List (Fin m)) → (l₁ ++ l₂).Nodup → (List (Fin m) → CompTree m) → CompTree m
  | [], l₂, _, cont => cont l₂
  | a :: t₁, [], _, cont => cont (a :: t₁)
  | a :: t₁, b :: t₂, hnd, cont =>
      have hne : a ≠ b := by
        rintro rfl
        have hmem : a ∈ t₁ ++ a :: t₂ := List.mem_append_right t₁ List.mem_cons_self
        exact (List.nodup_cons.mp hnd).1 hmem
      .node a b hne
        (mergeTree t₁ (b :: t₂) (nodup_merge_left hnd) fun merged ↦ cont (a :: merged))
        (mergeTree (a :: t₁) t₂ (nodup_merge_right hnd) fun merged ↦ cont (b :: merged))
termination_by l₁ l₂ => l₁.length + l₂.length

private lemma allLeaves_mergeTree {m : ℕ} (Q : Equiv.Perm (Fin m) → Prop) :
    ∀ (l₁ l₂ : List (Fin m)) (hnd : (l₁ ++ l₂).Nodup) (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res (l₁ ++ l₂) → List.Sublist l₁ res → List.Sublist l₂ res →
        (cont res).AllLeaves Q) →
      (mergeTree l₁ l₂ hnd cont).AllLeaves Q
  | [], l₂, _, cont, hcont => by
      simpa [mergeTree] using hcont l₂ List.Perm.rfl (List.nil_sublist l₂) (List.Sublist.refl l₂)
  | a :: t₁, [], _, cont, hcont => by
      simpa [mergeTree] using hcont (a :: t₁) (by simp) (List.Sublist.refl _) (List.nil_sublist _)
  | a :: t₁, b :: t₂, hnd, cont, hcont => by
      simp only [mergeTree, CompTree.allLeaves_node]
      constructor
      · apply allLeaves_mergeTree Q t₁ (b :: t₂) (nodup_merge_left hnd) _
          fun merged hm hs1 hs2 ↦ ?_
        exact hcont (a :: merged) (hm.cons a) (hs1.cons_cons a) (hs2.cons a)
      · apply allLeaves_mergeTree Q (a :: t₁) t₂ (nodup_merge_right hnd) _
          fun merged hm hs1 hs2 ↦ ?_
        have hperm : List.Perm (b :: merged) ((a :: t₁) ++ b :: t₂) :=
          (hm.cons b).trans List.perm_middle.symm
        exact hcont (b :: merged) hperm (hs1.cons b) (hs2.cons_cons b)
termination_by l₁ l₂ => l₁.length + l₂.length

private lemma minDepth_mergeTree {m : ℕ} (D : ℕ) :
    ∀ (l₁ l₂ : List (Fin m)) (hnd : (l₁ ++ l₂).Nodup) (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res (l₁ ++ l₂) → D ≤ (cont res).minDepth) →
      min l₁.length l₂.length + D ≤ (mergeTree l₁ l₂ hnd cont).minDepth
  | [], l₂, _, cont, hcont => by
      simpa [mergeTree] using hcont l₂ List.Perm.rfl
  | a :: t₁, [], _, cont, hcont => by
      simpa [mergeTree] using hcont (a :: t₁) (by simp)
  | a :: t₁, b :: t₂, hnd, cont, hcont => by
      simp only [mergeTree, CompTree.minDepth_node]
      have hl := minDepth_mergeTree D t₁ (b :: t₂) (nodup_merge_left hnd) _ fun merged hm ↦
        hcont (a :: merged) (hm.cons a)
      have hr := minDepth_mergeTree D (a :: t₁) t₂ (nodup_merge_right hnd) _ fun merged hm ↦
        hcont (b :: merged) ((hm.cons b).trans List.perm_middle.symm)
      simp only [List.length_cons] at hl hr ⊢
      omega
termination_by l₁ l₂ => l₁.length + l₂.length

private lemma isConsistent_mergeTree {m : ℕ} :
    ∀ (l₁ l₂ : List (Fin m)) (hnd : (l₁ ++ l₂).Nodup) (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res (l₁ ++ l₂) →
        (cont res).IsConsistent ∧ (cont res).AllLeaves (fun π ↦ res.Pairwise (Precedes π))) →
      (mergeTree l₁ l₂ hnd cont).IsConsistent
  | [], l₂, _, cont, hcont => by
      simpa [mergeTree] using (hcont l₂ List.Perm.rfl).1
  | a :: t₁, [], _, cont, hcont => by
      simpa [mergeTree] using (hcont (a :: t₁) (by simp)).1
  | a :: t₁, b :: t₂, hnd, cont, hcont => by
      simp only [mergeTree, CompTree.isConsistent_node]
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply allLeaves_mergeTree _ t₁ (b :: t₂) (nodup_merge_left hnd) _
          fun merged hm _ _ ↦ ?_
        refine (hcont (a :: merged) (hm.cons a)).2.mono fun π hpw ↦ ?_
        have hb : b ∈ merged := hm.mem_iff.mpr (List.mem_append_right t₁ List.mem_cons_self)
        exact (List.pairwise_cons.mp hpw).1 b hb
      · apply allLeaves_mergeTree _ (a :: t₁) t₂ (nodup_merge_right hnd) _
          fun merged hm _ _ ↦ ?_
        refine (hcont (b :: merged) ((hm.cons b).trans List.perm_middle.symm)).2.mono
          fun π hpw ↦ ?_
        have ha : a ∈ merged := hm.mem_iff.mpr (List.mem_append_left t₂ List.mem_cons_self)
        exact (List.pairwise_cons.mp hpw).1 a ha
      · apply isConsistent_mergeTree t₁ (b :: t₂) (nodup_merge_left hnd) _ fun merged hm ↦ ?_
        have h := hcont (a :: merged) (hm.cons a)
        exact ⟨h.1, h.2.mono fun π hpw ↦ (List.pairwise_cons.mp hpw).2⟩
      · apply isConsistent_mergeTree (a :: t₁) t₂ (nodup_merge_right hnd) _ fun merged hm ↦ ?_
        have h := hcont (b :: merged) ((hm.cons b).trans List.perm_middle.symm)
        exact ⟨h.1, h.2.mono fun π hpw ↦ (List.pairwise_cons.mp hpw).2⟩
termination_by l₁ l₂ => l₁.length + l₂.length

/-- Continuation-passing MergeSort comparison tree on a duplicate-free list `l : List (Fin m)`. -/
def mergeSortTree {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (cont : List (Fin m) → CompTree m) : CompTree m :=
  if hlen : l.length ≤ 1 then cont l
  else
    let k := l.length / 2
    let l₁ := l.take k
    let l₂ := l.drop k
    have hlt1 : l₁.length < l.length := by
      rw [List.length_take, min_eq_left (Nat.div_le_self _ _)]; omega
    have hlt2 : l₂.length < l.length := by
      rw [List.length_drop]; omega
    have hl₁ : l₁.Nodup := hl.sublist (List.take_sublist k l)
    have hl₂ : l₂.Nodup := hl.sublist (List.drop_sublist k l)
    mergeSortTree l₁ hl₁ fun s₁ ↦
      mergeSortTree l₂ hl₂ fun s₂ ↦
        if hnd : (s₁ ++ s₂).Nodup then mergeTree s₁ s₂ hnd cont else cont l
termination_by l.length

private lemma allLeaves_mergeSortTree {m : ℕ} (Q : Equiv.Perm (Fin m) → Prop) :
    ∀ (N : ℕ) (l : List (Fin m)), l.length ≤ N → ∀ (hl : l.Nodup)
      (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res l → (cont res).AllLeaves Q) →
      (mergeSortTree l hl cont).AllLeaves Q
  | N, l, hlen, hl, cont, hcont => by
    rw [mergeSortTree]
    split_ifs with h1
    · exact hcont l List.Perm.rfl
    · have hN : 1 ≤ N := by omega
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      let k := l.length / 2
      let l₁ := l.take k
      let l₂ := l.drop k
      have hlen1 : l₁.length ≤ N' := by
        rw [List.length_take, min_eq_left (Nat.div_le_self _ _)]; omega
      have hlen2 : l₂.length ≤ N' := by
        rw [List.length_drop]; omega
      apply allLeaves_mergeSortTree Q N' l₁ hlen1 _ _ fun s₁ hs1 ↦ ?_
      apply allLeaves_mergeSortTree Q N' l₂ hlen2 _ _ fun s₂ hs2 ↦ ?_
      have hperm : List.Perm (s₁ ++ s₂) l := (hs1.append hs2).trans (by rw [List.take_append_drop])
      have hnd : (s₁ ++ s₂).Nodup := hperm.nodup_iff.mpr hl
      simp only [hnd, ↓reduceDIte]
      exact allLeaves_mergeTree Q s₁ s₂ hnd cont fun res hres _ _ ↦ hcont res (hres.trans hperm)

private lemma isConsistent_mergeSortTree {m : ℕ} :
    ∀ (N : ℕ) (l : List (Fin m)), l.length ≤ N → ∀ (hl : l.Nodup)
      (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res l →
        (cont res).IsConsistent ∧ (cont res).AllLeaves (fun π ↦ res.Pairwise (Precedes π))) →
      (mergeSortTree l hl cont).IsConsistent
  | N, l, hlen, hl, cont, hcont => by
    rw [mergeSortTree]
    split_ifs with h1
    · exact (hcont l List.Perm.rfl).1
    · have hN : 1 ≤ N := by omega
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      let k := l.length / 2
      let l₁ := l.take k
      let l₂ := l.drop k
      have hlen1 : l₁.length ≤ N' := by
        rw [List.length_take, min_eq_left (Nat.div_le_self _ _)]; omega
      have hlen2 : l₂.length ≤ N' := by
        rw [List.length_drop]; omega
      apply isConsistent_mergeSortTree N' l₁ hlen1 _ _ fun s₁ hs1 ↦ ?_
      refine ⟨?_, ?_⟩
      · apply isConsistent_mergeSortTree N' l₂ hlen2 _ _ fun s₂ hs2 ↦ ?_
        have hperm : List.Perm (s₁ ++ s₂) l :=
          (hs1.append hs2).trans (by rw [List.take_append_drop])
        have hnd : (s₁ ++ s₂).Nodup := hperm.nodup_iff.mpr hl
        simp only [hnd, ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · exact isConsistent_mergeTree s₁ s₂ hnd cont fun res hres ↦
            hcont res (hres.trans hperm)
        · exact allLeaves_mergeTree _ s₁ s₂ hnd cont fun res hres _ hs2_sub ↦
            (hcont res (hres.trans hperm)).2.mono fun π hpw ↦ hpw.sublist hs2_sub
      · apply allLeaves_mergeSortTree _ N' l₂ hlen2 _ _ fun s₂ hs2 ↦ ?_
        have hperm : List.Perm (s₁ ++ s₂) l :=
          (hs1.append hs2).trans (by rw [List.take_append_drop])
        have hnd : (s₁ ++ s₂).Nodup := hperm.nodup_iff.mpr hl
        simp only [hnd, ↓reduceDIte]
        exact allLeaves_mergeTree _ s₁ s₂ hnd cont fun res hres hs1_sub _ ↦
          (hcont res (hres.trans hperm)).2.mono fun π hpw ↦ hpw.sublist hs1_sub

private lemma minDepth_mergeSortTree {m : ℕ} :
    ∀ (a D : ℕ) (l : List (Fin m)), l.length = 2 ^ a → ∀ (hl : l.Nodup)
      (cont : List (Fin m) → CompTree m),
      (∀ res, List.Perm res l → D ≤ (cont res).minDepth) →
      (a * 2 ^ a) / 2 + D ≤ (mergeSortTree l hl cont).minDepth
  | 0, D, l, hlen, hl, cont, hcont => by
      have hl1 : l.length ≤ 1 := by simp [hlen]
      rw [mergeSortTree]
      simp only [hl1, ↓reduceDIte]
      simpa using hcont l List.Perm.rfl
  | a + 1, D, l, hlen, hl, cont, hcont => by
      have hgt1 : ¬ l.length ≤ 1 := by
        have hp : 2 ≤ 2 ^ (a + 1) := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
          rw [pow_succ]; omega
        omega
      rw [mergeSortTree]
      simp only [hgt1, ↓reduceDIte]
      let k := l.length / 2
      have hk : k = 2 ^ a := by dsimp [k]; rw [hlen, pow_succ]; omega
      have hlen1 : (l.take k).length = 2 ^ a := by
        rw [List.length_take, min_eq_left (by dsimp [k]; exact Nat.div_le_self _ _), hk]
      have hlen2 : (l.drop k).length = 2 ^ a := by
        rw [List.length_drop, hlen, hk, pow_succ]; omega
      have hdiv : (a + 1) * 2 ^ (a + 1) / 2 =
          (a * 2 ^ a) / 2 + ((a * 2 ^ a) / 2 + 2 ^ a) := by
        have heven : 2 ∣ a * 2 ^ a := by
          cases a with
          | zero => simp
          | succ b => rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
        obtain ⟨q, hq⟩ := heven
        rw [pow_succ, show (a + 1) * (2 ^ a * 2) = 2 * ((a + 1) * 2 ^ a) by ring,
          Nat.mul_div_right _ two_pos, hq, Nat.mul_div_right _ two_pos]
        linarith [show (a + 1) * 2 ^ a = a * 2 ^ a + 2 ^ a by ring]
      have hdiv' : (a + 1) * 2 ^ (a + 1) / 2 + D =
          (a * 2 ^ a) / 2 + ((a * 2 ^ a) / 2 + (2 ^ a + D)) := by
        rw [hdiv]; ring
      rw [hdiv']
      refine minDepth_mergeSortTree a ((a * 2 ^ a) / 2 + (2 ^ a + D)) (l.take k) hlen1 _ _
        fun s₁ hs1 ↦ ?_
      refine minDepth_mergeSortTree a (2 ^ a + D) (l.drop k) hlen2 _ _ fun s₂ hs2 ↦ ?_
      have hperm : List.Perm (s₁ ++ s₂) l := (hs1.append hs2).trans (by rw [List.take_append_drop])
      have hnd : (s₁ ++ s₂).Nodup := hperm.nodup_iff.mpr hl
      simp only [hnd, ↓reduceDIte]
      have hs1_len : s₁.length = 2 ^ a := hs1.length_eq.trans hlen1
      have hs2_len : s₂.length = 2 ^ a := hs2.length_eq.trans hlen2
      have hmin := minDepth_mergeTree D s₁ s₂ hnd cont fun res hres ↦
        hcont res (hres.trans hperm)
      simpa [hs1_len, hs2_len] using hmin

/-- MergeSort comparison tree on `2 ^ a` items `Fin (2 ^ a)`. -/
noncomputable def mergeSortCompTree (a : ℕ) : CompTree (2 ^ a) :=
  mergeSortTree (List.finRange (2 ^ a)) (List.nodup_finRange (2 ^ a)) fun res ↦ by
    classical
    exact if h : res.Nodup ∧ res.length = 2 ^ a then .leaf (permOfList res h.1 h.2)
      else .leaf 1

theorem isConsistent_mergeSortCompTree (a : ℕ) : (mergeSortCompTree a).IsConsistent := by
  classical
  refine isConsistent_mergeSortTree (2 ^ a) (List.finRange (2 ^ a))
    (List.length_finRange.le) (List.nodup_finRange (2 ^ a)) _ fun res hres ↦ ?_
  have hnd : res.Nodup := hres.nodup_iff.mpr (List.nodup_finRange (2 ^ a))
  have hlen : res.length = 2 ^ a := hres.length_eq.trans List.length_finRange
  have hif : (if h : res.Nodup ∧ res.length = 2 ^ a then CompTree.leaf (permOfList res h.1 h.2)
      else CompTree.leaf 1) = CompTree.leaf (permOfList res hnd hlen) := by
    simp only [hnd, hlen, and_self, ↓reduceDIte]
  rw [hif, CompTree.allLeaves_leaf]
  exact ⟨CompTree.isConsistent_leaf _, pairwise_precedes_permOfList res hnd hlen⟩

theorem minDepth_mergeSortCompTree (a : ℕ) :
    (a * 2 ^ a) / 2 ≤ (mergeSortCompTree a).minDepth := by
  classical
  have h := minDepth_mergeSortTree a 0 (List.finRange (2 ^ a))
    List.length_finRange (List.nodup_finRange (2 ^ a))
    (fun res ↦ if h : res.Nodup ∧ res.length = 2 ^ a then CompTree.leaf (permOfList res h.1 h.2)
      else CompTree.leaf 1)
    (fun _ _ ↦ Nat.zero_le _)
  simpa [mergeSortCompTree] using h

private lemma exists_pow_two_le_and_lt {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n < 2
    · exact ⟨0, by omega, by omega⟩
    · have hhalf : 1 ≤ n / 2 := by omega
      obtain ⟨b, hb1, hb2⟩ := ih (n / 2) (by omega) hhalf
      refine ⟨b + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

theorem arbitrary_sorting_lower_bound_pow_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ, 2 ^ a ≤ n ∧
      (1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) ≤
        (((a * 2 ^ a) / 2 : ℕ) : ℝ) / 2 := by
  obtain ⟨a, ha_le, ha_lt⟩ := exists_pow_two_le_and_lt (by omega : 1 ≤ n)
  refine ⟨a, ha_le, ?_⟩
  have heven : 2 ∣ a * 2 ^ a := by
    cases a with
    | zero => simp
    | succ b => rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
  obtain ⟨q, hq⟩ := heven
  have hq_cast : (((a * 2 ^ a) / 2 : ℕ) : ℝ) = ((a : ℝ) * (2 : ℝ) ^ a) / 2 := by
    rw [hq, Nat.mul_div_right _ two_pos]
    have hmul : (2 : ℝ) * (q : ℝ) = (a : ℝ) * (2 : ℝ) ^ a := by exact_mod_cast hq.symm
    linarith
  rw [hq_cast]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htarget : (n : ℝ) * Real.log (n : ℝ) ≤ 3 * Real.log 2 * ((a : ℝ) * (2 : ℝ) ^ a) := by
    by_cases ha1 : a ≤ 1
    · have ha_eq : a = 1 := by
        have : a ≠ 0 := by rintro rfl; simp at ha_lt; omega
        omega
      subst ha_eq
      rcases (show n = 2 ∨ n = 3 by simp at ha_lt; omega) with rfl | rfl
      · have : (2 : ℝ) * Real.log 2 ≤ 3 * Real.log 2 * ((1 : ℝ) * (2 : ℝ) ^ 1) := by
          linarith
        simpa using this
      · have hlog34 : Real.log (3 : ℝ) < Real.log (4 : ℝ) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have : (3 : ℝ) * Real.log 3 ≤ 3 * Real.log 2 * ((1 : ℝ) * (2 : ℝ) ^ 1) := by
          linarith
        simpa using this
    · have ha2 : 2 ≤ a := by omega
      have hna : Real.log (n : ℝ) ≤ ((a : ℝ) + 1) * Real.log 2 := by
        have hlt : (n : ℝ) < (2 : ℝ) ^ (a + 1) := by exact_mod_cast ha_lt
        have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (n : ℝ)) hlt
        rw [Real.log_pow] at hlog_lt
        push_cast at hlog_lt
        exact hlog_lt.le
      have ha_ratio : (a : ℝ) + 1 ≤ (3 / 2 : ℝ) * (a : ℝ) := by
        have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        linarith
      have hna2 : (n : ℝ) < 2 * (2 : ℝ) ^ a := by
        have hlt : (n : ℝ) < (2 : ℝ) ^ (a + 1) := by exact_mod_cast ha_lt
        simpa [pow_succ, mul_comm] using hlt
      calc (n : ℝ) * Real.log (n : ℝ)
        _ ≤ (n : ℝ) * (((a : ℝ) + 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hna (Nat.cast_nonneg n)
        _ ≤ (2 * (2 : ℝ) ^ a) * (((3 / 2 : ℝ) * (a : ℝ)) * Real.log 2) :=
            mul_le_mul hna2.le (mul_le_mul_of_nonneg_right ha_ratio hlog2_pos.le)
              (by positivity) (by positivity)
        _ = 3 * Real.log 2 * ((a : ℝ) * (2 : ℝ) ^ a) := by ring
  have hmul := mul_le_mul_of_nonneg_left htarget (by positivity : 0 ≤ 1 / (12 * Real.log 2))
  have hrhs : (1 / (12 * Real.log 2)) * (3 * Real.log 2 * ((a : ℝ) * (2 : ℝ) ^ a)) =
      ((a : ℝ) * (2 : ℝ) ^ a / 2) / 2 := by
    field_simp
    ring
  linarith

/-- `Ω(n log n)` truthful lower bound for any possibly randomized proper learner on arbitrary
rankings over `n ≥ 2` items. -/
theorem arbitrary_sorting_lower_bound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) :
    ENNReal.ofReal ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ)) ≤
      worstCaseExpectedQueries Set.univ k μ L := by
  obtain ⟨a, ha_le, hbound⟩ := arbitrary_sorting_lower_bound_pow_bound hn
  let m := 2 ^ a
  let ι : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 ha_le⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  let extendPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin n) := fun τ ↦
    { toFun := fun i ↦ if h : i.1 < m then ι (τ ⟨i.1, h⟩) else i
      invFun := fun i ↦ if h : i.1 < m then ι (τ.symm ⟨i.1, h⟩) else i
      left_inv := fun i ↦ by
        dsimp
        by_cases h : i.1 < m
        · have h1 : (ι (τ ⟨i.1, h⟩)).1 < m := (τ ⟨i.1, h⟩).2
          simp only [h, h1, ↓reduceDIte]
          apply Fin.ext
          change (τ.symm (τ ⟨i.1, h⟩)).1 = i.1
          rw [Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte]
      right_inv := fun i ↦ by
        dsimp
        by_cases h : i.1 < m
        · have h1 : (ι (τ.symm ⟨i.1, h⟩)).1 < m := (τ.symm ⟨i.1, h⟩).2
          simp only [h, h1, ↓reduceDIte]
          apply Fin.ext
          change (τ (τ.symm ⟨i.1, h⟩)).1 = i.1
          rw [Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte] }
  have hext_prec : ∀ (τ : Equiv.Perm (Fin m)) (i j : Fin m),
      Precedes (extendPerm τ) (ι i) (ι j) ↔ Precedes τ i j := fun τ i j ↦ by
    have hsymm : ∀ r : Fin m, (extendPerm τ).symm (ι r) = ι (τ.symm r) := fun r ↦ by
      change (if h : (ι r).1 < m then ι (τ.symm ⟨(ι r).1, h⟩) else ι r) = ι (τ.symm r)
      have hr : (ι r).1 < m := r.2
      simp only [hr, ↓reduceDIte]
      exact congrArg (fun x ↦ ι (τ.symm x)) (Fin.ext rfl)
    simp only [precedes_iff, hsymm]
    exact Fin.lt_def
  let T : CompTree n := (mergeSortCompTree a).map ι extendPerm
  have hT_cons : T.IsConsistent :=
    CompTree.isConsistent_map hext_prec (isConsistent_mergeSortCompTree a)
  have hT_all : T.AllLeaves (· ∈ (Set.univ : Set (Equiv.Perm (Fin n)))) :=
    CompTree.allLeaves_map_of (by
      have htrue : ∀ S : CompTree m, S.AllLeaves (fun _ ↦ True) := fun S ↦ by
        induction S with
        | leaf _ => rw [CompTree.allLeaves_leaf]; trivial
        | node _ _ _ _ _ ihl ihr => rw [CompTree.allLeaves_node]; exact ⟨ihl, ihr⟩
      exact htrue (mergeSortCompTree a))
  obtain ⟨target, ht, O, hO, hq⟩ :=
    CompTree.exists_target_expectedQueryCount_ge hT_cons hT_all k μ hL
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hq.trans (le_worstCaseExpectedQueries ht hO))
  have hmin : (((a * 2 ^ a) / 2 : ℕ) : ℝ) ≤ (T.minDepth : ℝ) := by
    exact_mod_cast (CompTree.minDepth_map ι extendPerm (mergeSortCompTree a)).symm ▸
      minDepth_mergeSortCompTree a
  linarith

/-! ### Condorcet cycle and `Ω(n k)` lower bound -/

/-- The `r`-th linear order obtained by deleting edge `r → (r + 1) mod m` from the directed
`m`-cycle `0 → 1 → ⋯ → m - 1 → 0`, ordering `(r + 1) ≺ (r + 2) ≺ ⋯ ≺ r`. -/
def cyclePerm (m : ℕ) (hm : 2 ≤ m) (r : Fin m) : Equiv.Perm (Fin m) :=
  have : NeZero m := ⟨by omega⟩
  Equiv.addRight (r + 1)

theorem precedes_cyclePerm {m : ℕ} (hm : 2 ≤ m) {r s : Fin m} (hne : r ≠ s) :
    Precedes (cyclePerm m hm r) s (nextMod m hm s) := by
  have : NeZero m := ⟨by omega⟩
  rw [precedes_iff]
  have hsymm : ∀ x : Fin m, ((cyclePerm m hm r).symm x).1 = (x.1 + (m - 1 - r.1)) % m :=
    fun x ↦ by
      let y : Fin m := ⟨(x.1 + (m - 1 - r.1)) % m, Nat.mod_lt _ (by omega)⟩
      have hinv : (cyclePerm m hm r).symm x = y := by
        rw [Equiv.symm_apply_eq]
        change x = y + (r + 1)
        apply Fin.ext
        have h1 : (1 : Fin m).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hadd : (y + (r + 1)).1 = (x.1 + (m - 1 - r.1) + (r.1 + 1)) % m := by
          simp only [Fin.val_add, h1, y]
          rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have hsum : x.1 + (m - 1 - r.1) + (r.1 + 1) = x.1 + m := by
          have := r.2; omega
        rw [hadd, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      exact congrArg Fin.val hinv
  rw [Fin.lt_def, hsymm s, hsymm (nextMod m hm s), val_nextMod]
  let d : ℕ := (s.1 + (m - 1 - r.1)) % m
  have hd_lt : d < m := Nat.mod_lt _ (by omega)
  have hd_ne : d ≠ m - 1 := by
    intro heq
    apply hne
    apply Fin.ext
    dsimp only [d] at heq
    by_cases hs : s.1 + (m - 1 - r.1) < m
    · rw [Nat.mod_eq_of_lt hs] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega)] at heq
      have hlt2 : s.1 + (m - 1 - r.1) - m < m := by omega
      rw [Nat.mod_eq_of_lt hlt2] at heq; omega
  have hnext : ((s.1 + 1) % m + (m - 1 - r.1)) % m = d + 1 := by
    rw [Nat.mod_add_mod, show (s.1 + 1) + (m - 1 - r.1) = (s.1 + (m - 1 - r.1)) + 1 by omega,
      Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
    change (d + 1) % m = d + 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [hnext]
  omega

/-- `Ω(n k)` lower bound from the `n`-item Condorcet cycle for `n ≥ 2`. -/
theorem arbitrary_condorcet_lower_bound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → DetLearner n}
    (hL : IsMeasurableLearner L) :
    ENNReal.ofReal (((n : ℝ) + 1) * ((k : ℝ) + 1) / 2) ≤
      worstCaseExpectedQueries Set.univ k μ L := by
  obtain ⟨target, ht, O, hO, hq⟩ := condorcet_subset_lower_bound hn
    (Function.Embedding.refl (Fin n)) (cyclePerm n hn) (fun _ ↦ Set.mem_univ _)
    (fun _ _ hne ↦ precedes_cyclePerm hn hne) k μ hL
  exact hq.trans (le_worstCaseExpectedQueries ht hO)

/-! ### Main Theorem 4.5: `Ω(n log n + n k)` lower bound for arbitrary rankings -/

/-- **Lower bound for learning arbitrary rankings (`Theorem 4.5`)**: there is a universal constant
`c > 0` such that for every `n ≥ 3`, every `k ≥ 0`, and every measurable randomized proper learner
`L`, there exist a target ranking and an admissible `k`-lie oracle requiring at least
`c * (n log n + n k)` expected queries. -/
theorem arbitrary_rankings_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 3 ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {L : Ω → DetLearner n}, IsMeasurableLearner L →
        ENNReal.ofReal (c * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ))) ≤
          worstCaseExpectedQueries Set.univ k μ L := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_lt : 1 / (24 * Real.log 2) ≤ 1 / 4 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have h2log2 : 1 < 2 * Real.log 2 := by
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog4
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / (24 * Real.log 2), by positivity, fun n k hn Ω _ μ _ L hL ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hsort := arbitrary_sorting_lower_bound hn2 k μ hL
  have hcyc := arbitrary_condorcet_lower_bound hn2 k μ hL
  have hterm2 : ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) ≤
      worstCaseExpectedQueries Set.univ k μ L := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcyc
    have hnk : (n : ℝ) * (k : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have hmax : ENNReal.ofReal ((1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
      (1 / 4 : ℝ) * (n : ℝ) * (k : ℝ)) ≤ worstCaseExpectedQueries Set.univ k μ L := by
    have havg : (1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
        (1 / 4 : ℝ) * (n : ℝ) * (k : ℝ) ≤
        max ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
          ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) := by
      have hle := add_le_add (le_max_left ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
          ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)))
        (le_max_right ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
          ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)))
      have hhalf : (1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) =
          2 * ((1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    refine (ENNReal.ofReal_le_ofReal havg).trans ?_
    rcases le_total ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact hterm2
    · rw [max_eq_left hle]; exact hsort
  refine (ENNReal.ofReal_le_ofReal ?_).trans hmax
  have hnk_nonneg : 0 ≤ (n : ℝ) * (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hc_lt hnk_nonneg
  have hdist : (1 / (24 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ)) =
      (1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
      (1 / (24 * Real.log 2)) * ((n : ℝ) * (k : ℝ)) := by ring
  rw [hdist]
  linarith

end Papers.arxiv_2608_21579
