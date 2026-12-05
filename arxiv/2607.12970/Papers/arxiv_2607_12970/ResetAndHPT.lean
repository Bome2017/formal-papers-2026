module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Ding, "Preservation and definability
   for the fluted fragment", arXiv:2607.12970, https://arxiv.org/abs/2607.12970. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12970.Defs
public import Papers.arxiv_2607_12970.TypesAndForest

/-!
# Disjoint-Copy Reset Lemma and Homomorphism Preservation Theorems

This module formalizes Sections 3.3, 3.4, and 3.5 of the paper: the disjoint-copy reset lemma
comparing `A ⊎ ⨄_{i=1}^{n+1} C_A^n` against `⨄_{i=1}^{n+1} C_A^n` by a rank-`n` fluted
bisimulation, the equirank homomorphism preservation theorem over all structures, the
forest-query normal form corollary, and the finite-structure homomorphism preservation theorem.

## Main declarations

- `exists_unused_copy_D`, `exists_unused_copy_ADag`: pigeonhole availability of an unused copy
  among `n + 1` copies after fewer than `n` moves.
- `disjoint_copy_reset_bisimilar`, `disjoint_copy_reset`, `disjoint_copy_reset_in`: the
  disjoint-copy reset lemma (`lem:reset`) and its universe-aligned version.
- `canonical_in_class`, `canonical_in_class_forest`: canonical forests remain in any
  homomorphism-preserved fluted class (`lem:canonical-in-class`).
- `theta_entails`: characteristic sentences of models entail `φ` (`cor:theta-entails`).
- `homomorphism_preservation`: equirank homomorphism preservation over all structures
  (`thm:hpt-main`).
- `forest_normal_form`: forest-query normal form for homomorphism-preserved sentences
  (`cor:forest-normal-form`).
- `canonical_in_class_fin`, `canonical_in_class_forest_fin`, `theta_entails_fin`,
  `finite_homomorphism_preservation`: equirank homomorphism preservation over finite structures
  (`thm:finite-hpt`).

## Source correspondence

- `main.tex` (`arXiv:2607.12970`):
  - Section 3.3 (`sec:reset`): `lem:reset`.
  - Section 3.4 (`sec:hpt-proof`): `lem:canonical-in-class`, `cor:theta-entails`,
    `thm:hpt-main`, `cor:forest-normal-form`.
  - Section 3.5 (`sec:finite-hpt`): `thm:finite-hpt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12970

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Section 3.3: Disjoint-Copy Reset Lemma -/

section DisjointCopyReset

/-- For `m < n`, any `m`-tuple in `CopyUnion (n + 1) C` misses at least one copy index. -/
theorem exists_unused_copy_D {C : Type w'} {n m : ℕ}
    (w : Fin m → CopyUnion (n + 1) C) (hm : m < n) :
    ∃ i : Fin (n + 1), ∀ j : Fin m, (w j).idx ≠ i := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.image (fun j : Fin m ↦ (w j).idx)
  have hcard : S.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    calc S.card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
      _ < n + 1 := by omega
      _ = (Finset.univ : Finset (Fin (n + 1))).card := (Finset.card_fin (n + 1)).symm
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨i, fun j hj ↦ hi ?_⟩
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩

/-- For `m < n`, any `m`-tuple in `SumStruct A (CopyUnion (n + 1) C)` misses at least one copy
of `C`. -/
theorem exists_unused_copy_ADag {A : Type w} {C : Type w'} {n m : ℕ}
    (u : Fin m → SumStruct A (CopyUnion (n + 1) C)) (hm : m < n) :
    ∃ i : Fin (n + 1), ∀ j : Fin m, ∀ c : C, u j ≠ SumStruct.inr ⟨i, c⟩ := by
  classical
  let f : Fin m → Fin (n + 1) := fun j ↦
    match (u j).val with
    | Sum.inl _ => ⟨0, Nat.succ_pos n⟩
    | Sum.inr p => p.idx
  let S : Finset (Fin (n + 1)) := Finset.univ.image f
  have hcard : S.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    calc S.card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
      _ < n + 1 := by omega
      _ = (Finset.univ : Finset (Fin (n + 1))).card := (Finset.card_fin (n + 1)).symm
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨i, fun j c hj ↦ hi ?_⟩
  refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩
  simp [f, hj]

private lemma sumStruct_eq_inl_or_inr {A : Type w} {D : Type w'} (x : SumStruct A D) :
    (∃ a : A, x = SumStruct.inl a) ∨ (∃ d : D, x = SumStruct.inr d) := by
  rcases h : x.val with a | d
  · exact Or.inl ⟨a, SumStruct.ext (by rw [h, SumStruct.inl_val])⟩
  · exact Or.inr ⟨d, SumStruct.ext (by rw [h, SumStruct.inr_val])⟩

private lemma sumStruct_inl_ne_inr {A : Type w} {D : Type w'} (a : A) (d : D) :
    (SumStruct.inl a : SumStruct A D) ≠ SumStruct.inr d := by
  intro h
  have hv := congrArg SumStruct.val h
  rw [SumStruct.inl_val, SumStruct.inr_val] at hv
  exact nomatch hv

private lemma sumStruct_inr_inj {A : Type w} {D : Type w'} {d₁ d₂ : D}
    (h : (SumStruct.inr d₁ : SumStruct A D) = SumStruct.inr d₂) : d₁ = d₂ := by
  have hv := congrArg SumStruct.val h
  rw [SumStruct.inr_val, SumStruct.inr_val] at hv
  exact Sum.inr.inj hv

private lemma sumStruct_inl_inj {A : Type w} {D : Type w'} {a₁ a₂ : A}
    (h : (SumStruct.inl a₁ : SumStruct A D) = SumStruct.inl a₂) : a₁ = a₂ := by
  have hv := congrArg SumStruct.val h
  rw [SumStruct.inl_val, SumStruct.inl_val] at hv
  exact Sum.inl.inj hv

/-- Two elements of `SumStruct A (CopyUnion k C)` lie in the same disjoint-union component. -/
private def SameCompA {A : Type w} {C : Type w'} {k : ℕ}
    (x y : SumStruct A (CopyUnion k C)) : Prop :=
  (∃ a₁ a₂ : A, x = SumStruct.inl a₁ ∧ y = SumStruct.inl a₂) ∨
  (∃ (i : Fin k) (c₁ c₂ : C), x = SumStruct.inr ⟨i, c₁⟩ ∧ y = SumStruct.inr ⟨i, c₂⟩)

private lemma not_sameCompA_inl_inr {A : Type w} {C : Type w'} {k : ℕ}
    (a : A) (p : CopyUnion k C) :
    ¬ SameCompA (SumStruct.inl a) (SumStruct.inr p) := by
  rintro (⟨_, _, _, h2⟩ | ⟨_, _, _, h1, _⟩)
  · exact sumStruct_inl_ne_inr _ _ h2.symm
  · exact sumStruct_inl_ne_inr _ _ h1

private lemma not_sameCompA_inr_inl {A : Type w} {C : Type w'} {k : ℕ}
    (p : CopyUnion k C) (a : A) :
    ¬ SameCompA (SumStruct.inr p) (SumStruct.inl a) := by
  rintro (⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩)
  · exact sumStruct_inl_ne_inr _ _ h1.symm
  · exact sumStruct_inl_ne_inr _ _ h2

private lemma not_sameCompA_inr_inr_of_ne {A : Type w} {C : Type w'} {k : ℕ}
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (c₁ c₂ : C) :
    ¬ SameCompA (A := A) (SumStruct.inr ⟨i₁, c₁⟩) (SumStruct.inr ⟨i₂, c₂⟩) := by
  rintro (⟨_, _, h1, _⟩ | ⟨i, _, _, h1, h2⟩)
  · exact sumStruct_inl_ne_inr _ _ h1.symm
  · have hi1 : i₁ = i := congrArg CopyUnion.idx (sumStruct_inr_inj h1)
    have hi2 : i₂ = i := congrArg CopyUnion.idx (sumStruct_inr_inj h2)
    exact hne (hi1.trans hi2.symm)

private lemma not_relMap_sumStruct_of_not_sameCompA {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} {C : Type w'} [L.Structure A] [L.Structure C] {k r : ℕ}
    (R : L.Relations r) (xs : Fin r → SumStruct A (CopyUnion k C))
    (j₁ j₂ : Fin r) (hcut : ¬ SameCompA (xs j₁) (xs j₂)) :
    ¬ Structure.RelMap R xs := by
  intro hR
  rw [sumStruct_relMap_iff] at hR
  rcases hR with ⟨y, hy, _⟩ | ⟨z, hz, hRz⟩
  · exact hcut (Or.inl ⟨y j₁, y j₂, hy j₁, hy j₂⟩)
  · rw [copyUnion_relMap_iff] at hRz
    obtain ⟨i, hi, _⟩ := hRz
    have hz1 : z j₁ = ⟨i, (z j₁).val⟩ := CopyUnion.ext (hi j₁) rfl
    have hz2 : z j₂ = ⟨i, (z j₂).val⟩ := CopyUnion.ext (hi j₂) rfl
    exact hcut (Or.inr ⟨i, (z j₁).val, (z j₂).val, hz1 ▸ hz j₁, hz2 ▸ hz j₂⟩)

private lemma not_relMap_copyUnion_of_cut {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} [L.Structure A] {n k r : ℕ}
    (R : L.Relations r) (ys : Fin r → CopyUnion k (ForestNode L A n))
    (j : Fin r) (hj : j.1 + 1 < r)
    (hcut : (ys j).idx ≠ (ys ⟨j.1 + 1, hj⟩).idx ∨
      ¬ ForestParent (ys j).val (ys ⟨j.1 + 1, hj⟩).val) :
    ¬ Structure.RelMap R ys := by
  intro hR
  obtain ⟨i, hi, hpar⟩ := break_copy_union R ys hR
  rcases hcut with hidx | hnp
  · exact hidx ((hi j).trans (hi ⟨j.1 + 1, hj⟩).symm)
  · exact hnp (hpar j hj)

/-- Active-suffix copy configuration for the disjoint-copy reset certificate. -/
private def IsCopyConfig {L : Language.{u, v}} {A : Type w} [L.Structure A] {n ℓ : ℕ}
    (u_suf : Fin ℓ → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w_suf : Fin ℓ → CopyUnion (n + 1) (ForestNode L A n)) : Prop :=
  ∃ (iA iD : Fin (n + 1)) (c : Fin ℓ → ForestNode L A n),
    (∀ t, u_suf t = SumStruct.inr ⟨iA, c t⟩) ∧ (∀ t, w_suf t = ⟨iD, c t⟩)

/-- Active-suffix `A`-branch configuration for the disjoint-copy reset certificate. -/
private def IsABranchConfig {L : Language.{u, v}} {A : Type w} [L.Structure A] {n ℓ : ℕ}
    (hℓ : 1 ≤ ℓ)
    (u_suf : Fin ℓ → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w_suf : Fin ℓ → CopyUnion (n + 1) (ForestNode L A n)) : Prop :=
  ∃ (a : Fin ℓ → A) (iD : Fin (n + 1)) (v : Fin ℓ → ForestNode L A n),
    (∀ t, u_suf t = SumStruct.inl (a t)) ∧
    (∀ t, w_suf t = ⟨iD, v t⟩) ∧
    ForestIsRoot (v ⟨0, hℓ⟩) ∧
    (∀ (t : Fin ℓ) (ht : t.1 + 1 < ℓ), ForestParent (v t) (v ⟨t.1 + 1, ht⟩)) ∧
    typeCode L A (n - ℓ) a = typeCode L A (n - ℓ) (fun t ↦ forestLabel (v t))

/-- Certificate relation for the rank-`n` fluted bisimulation in `lem:reset`. -/
private def ResetCert {L : Language.{u, v}} {A : Type w} [L.Structure A] (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n))) →
      (Fin m → CopyUnion (n + 1) (ForestNode L A n)) → Prop
  | 0, _, _ => True
  | m + 1, u, w =>
      ∃ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m + 1),
        (∀ hlt : ℓ < m + 1,
          let ip : Fin (m + 1) := ⟨m + 1 - ℓ - 1, by omega⟩
          let ic : Fin (m + 1) := ⟨m + 1 - ℓ, by omega⟩
          ¬ SameCompA (u ip) (u ic) ∧
            ((w ip).idx ≠ (w ic).idx ∨ ¬ ForestParent (w ip).val (w ic).val)) ∧
        (IsCopyConfig (suffixTuple hℓm u) (suffixTuple hℓm w) ∨
          IsABranchConfig hℓ1 (suffixTuple hℓm u) (suffixTuple hℓm w))

private lemma resetCert_snoc_singleton_copy {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n m : ℕ} (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (iA iD : Fin (n + 1)) (c : ForestNode L A n)
    (hcut : ∀ hm : 0 < m,
      ¬ SameCompA (u ⟨m - 1, by omega⟩) (SumStruct.inr ⟨iA, c⟩) ∧
        ((w ⟨m - 1, by omega⟩).idx ≠ iD ∨ ¬ ForestParent (w ⟨m - 1, by omega⟩).val c)) :
    ResetCert n (Fin.snoc u (SumStruct.inr ⟨iA, c⟩)) (Fin.snoc w ⟨iD, c⟩) := by
  refine ⟨1, le_refl 1, Nat.succ_pos m, ?_, Or.inl ?_⟩
  · intro hlt
    have hm : 0 < m := by omega
    have hip : (⟨m + 1 - 1 - 1, by omega⟩ : Fin (m + 1)) =
        (⟨m - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
    have hic : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    dsimp only
    rw [hip, hic, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    exact hcut hm
  · refine ⟨iA, iD, ![c], ?_, ?_⟩
    · intro t
      rw [suffixTuple_snoc_one]
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      rfl
    · intro t
      rw [suffixTuple_snoc_one]
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      rfl

private lemma resetCert_snoc_singleton_branch {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n m : ℕ} (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (a : A) (iD : Fin (n + 1)) (v : ForestNode L A n)
    (hroot : ForestIsRoot v)
    (htp : typeCode L A (n - 1) ![a] = typeCode L A (n - 1) ![forestLabel v])
    (hcut : ∀ hm : 0 < m,
      ¬ SameCompA (u ⟨m - 1, by omega⟩) (SumStruct.inl a) ∧
        ((w ⟨m - 1, by omega⟩).idx ≠ iD ∨ ¬ ForestParent (w ⟨m - 1, by omega⟩).val v)) :
    ResetCert n (Fin.snoc u (SumStruct.inl a)) (Fin.snoc w ⟨iD, v⟩) := by
  refine ⟨1, le_refl 1, Nat.succ_pos m, ?_, Or.inr ?_⟩
  · intro hlt
    have hm : 0 < m := by omega
    have hip : (⟨m + 1 - 1 - 1, by omega⟩ : Fin (m + 1)) =
        (⟨m - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
    have hic : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    dsimp only
    rw [hip, hic, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    exact hcut hm
  · refine ⟨![a], iD, ![v], ?_, ?_, hroot, fun t ht ↦ by omega, ?_⟩
    · intro t
      rw [suffixTuple_snoc_one]
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      rfl
    · intro t
      rw [suffixTuple_snoc_one]
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      rfl
    · have hfun : (fun t : Fin 1 ↦ forestLabel (![v] t)) = ![forestLabel v] := by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        rfl
      rw [hfun]
      exact htp

private lemma resetCert_snoc_extend_copy {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n m ℓ : ℕ} (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hcut : ∀ hlt : ℓ < m,
      ¬ SameCompA (u ⟨m - ℓ - 1, by omega⟩) (u ⟨m - ℓ, by omega⟩) ∧
        ((w ⟨m - ℓ - 1, by omega⟩).idx ≠ (w ⟨m - ℓ, by omega⟩).idx ∨
          ¬ ForestParent (w ⟨m - ℓ - 1, by omega⟩).val (w ⟨m - ℓ, by omega⟩).val))
    {iA iD : Fin (n + 1)} {c : Fin ℓ → ForestNode L A n}
    (hu : ∀ t, suffixTuple hℓm u t = SumStruct.inr ⟨iA, c t⟩)
    (hw : ∀ t, suffixTuple hℓm w t = ⟨iD, c t⟩)
    (c' : ForestNode L A n) :
    ResetCert n (Fin.snoc u (SumStruct.inr ⟨iA, c'⟩)) (Fin.snoc w ⟨iD, c'⟩) := by
  refine ⟨ℓ + 1, Nat.succ_pos ℓ, Nat.succ_le_succ hℓm, ?_, Or.inl ?_⟩
  · intro hlt
    have hlt' : ℓ < m := by omega
    have hip : (⟨m + 1 - (ℓ + 1) - 1, by omega⟩ : Fin (m + 1)) =
        (⟨m - ℓ - 1, by omega⟩ : Fin m).castSucc := by
      apply Fin.ext; dsimp; omega
    have hic : (⟨m + 1 - (ℓ + 1), by omega⟩ : Fin (m + 1)) =
        (⟨m - ℓ, by omega⟩ : Fin m).castSucc := by
      apply Fin.ext; dsimp; omega
    dsimp only
    rw [hip, hic, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hcut hlt'
  · refine ⟨iA, iD, Fin.snoc c c', ?_, ?_⟩
    · intro t
      rw [suffixTuple_snoc_of_pos hℓm]
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hu j]
    · intro t
      rw [suffixTuple_snoc_of_pos hℓm]
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hw j]

private lemma resetCert_snoc_extend_branch {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n m ℓ : ℕ} (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hcut : ∀ hlt : ℓ < m,
      ¬ SameCompA (u ⟨m - ℓ - 1, by omega⟩) (u ⟨m - ℓ, by omega⟩) ∧
        ((w ⟨m - ℓ - 1, by omega⟩).idx ≠ (w ⟨m - ℓ, by omega⟩).idx ∨
          ¬ ForestParent (w ⟨m - ℓ - 1, by omega⟩).val (w ⟨m - ℓ, by omega⟩).val))
    {a : Fin ℓ → A} {iD : Fin (n + 1)} {v : Fin ℓ → ForestNode L A n}
    (hu : ∀ t, suffixTuple hℓm u t = SumStruct.inl (a t))
    (hw : ∀ t, suffixTuple hℓm w t = ⟨iD, v t⟩)
    (hroot : ForestIsRoot (v ⟨0, hℓ1⟩))
    (hchain : ∀ (t : Fin ℓ) (ht : t.1 + 1 < ℓ), ForestParent (v t) (v ⟨t.1 + 1, ht⟩))
    (a' : A) (v' : ForestNode L A n)
    (hpar : ForestParent (v ⟨ℓ - 1, by omega⟩) v')
    (htp : typeCode L A (n - (ℓ + 1)) (Fin.snoc a a') =
      typeCode L A (n - (ℓ + 1)) (Fin.snoc (fun t ↦ forestLabel (v t)) (forestLabel v'))) :
    ResetCert n (Fin.snoc u (SumStruct.inl a')) (Fin.snoc w ⟨iD, v'⟩) := by
  refine ⟨ℓ + 1, Nat.succ_pos ℓ, Nat.succ_le_succ hℓm, ?_, Or.inr ?_⟩
  · intro hlt
    have hlt' : ℓ < m := by omega
    have hip : (⟨m + 1 - (ℓ + 1) - 1, by omega⟩ : Fin (m + 1)) =
        (⟨m - ℓ - 1, by omega⟩ : Fin m).castSucc := by
      apply Fin.ext; dsimp; omega
    have hic : (⟨m + 1 - (ℓ + 1), by omega⟩ : Fin (m + 1)) =
        (⟨m - ℓ, by omega⟩ : Fin m).castSucc := by
      apply Fin.ext; dsimp; omega
    dsimp only
    rw [hip, hic, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hcut hlt'
  · refine ⟨Fin.snoc a a', iD, Fin.snoc v v', ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [suffixTuple_snoc_of_pos hℓm]
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hu j]
    · intro t
      rw [suffixTuple_snoc_of_pos hℓm]
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hw j]
    · have h0 : (⟨0, Nat.succ_pos ℓ⟩ : Fin (ℓ + 1)) = (⟨0, hℓ1⟩ : Fin ℓ).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hroot
    · intro t ht
      by_cases hlt : t.1 + 1 < ℓ
      · have hv1 : Fin.snoc (α := fun _ ↦ ForestNode L A n) v v' t = v ⟨t.1, by omega⟩ := by
          have h1 : t = (⟨t.1, by omega⟩ : Fin ℓ).castSucc := Fin.ext rfl
          exact (congrArg (Fin.snoc (α := fun _ ↦ ForestNode L A n) v v') h1).trans
            (Fin.snoc_castSucc _ _ _)
        have hv2 : Fin.snoc (α := fun _ ↦ ForestNode L A n) v v' ⟨t.1 + 1, ht⟩ =
            v ⟨t.1 + 1, hlt⟩ := by
          have h2 : (⟨t.1 + 1, ht⟩ : Fin (ℓ + 1)) = (⟨t.1 + 1, hlt⟩ : Fin ℓ).castSucc := Fin.ext rfl
          exact (congrArg (Fin.snoc (α := fun _ ↦ ForestNode L A n) v v') h2).trans
            (Fin.snoc_castSucc _ _ _)
        rw [hv1, hv2]
        exact hchain ⟨t.1, by omega⟩ hlt
      · have hv1 : Fin.snoc (α := fun _ ↦ ForestNode L A n) v v' t = v ⟨ℓ - 1, by omega⟩ := by
          have h1 : t = (⟨ℓ - 1, by omega⟩ : Fin ℓ).castSucc := by
            apply Fin.ext; dsimp; omega
          exact (congrArg (Fin.snoc (α := fun _ ↦ ForestNode L A n) v v') h1).trans
            (Fin.snoc_castSucc _ _ _)
        have hv2 : Fin.snoc (α := fun _ ↦ ForestNode L A n) v v' ⟨t.1 + 1, ht⟩ = v' := by
          have h2 : (⟨t.1 + 1, ht⟩ : Fin (ℓ + 1)) = Fin.last ℓ := by
            apply Fin.ext; dsimp; omega
          exact (congrArg (Fin.snoc (α := fun _ ↦ ForestNode L A n) v v') h2).trans
            (Fin.snoc_last _ _)
        rw [hv1, hv2]
        exact hpar
    · have hfun : (fun t ↦ forestLabel (Fin.snoc (α := fun _ ↦ ForestNode L A n) v v' t)) =
          Fin.snoc (fun t ↦ forestLabel (v t)) (forestLabel v') := by
        ext t
        refine Fin.lastCases ?_ ?_ t
        · simp
        · intro j; simp
      rw [hfun]
      exact htp

private lemma resetCert_forth {L : Language.{u, v}} {A : Type w} [L.Structure A] {n m : ℕ}
    (hm : m < n)
    (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (hcert : ResetCert n u w)
    (x : SumStruct A (CopyUnion (n + 1) (ForestNode L A n))) :
    ∃ y : CopyUnion (n + 1) (ForestNode L A n),
      ResetCert n (Fin.snoc u x) (Fin.snoc w y) := by
  cases m with
  | zero =>
      rcases sumStruct_eq_inl_or_inr x with ⟨a', rfl⟩ | ⟨⟨iA', c'⟩, rfl⟩
      · obtain ⟨v, hroot, htp⟩ := forestNode_exists_root (L := L) (A := A) (by omega : 1 ≤ n) a'
        refine ⟨⟨⟨0, Nat.succ_pos n⟩, v⟩, ?_⟩
        exact resetCert_snoc_singleton_branch u w a' ⟨0, Nat.succ_pos n⟩ v hroot htp
          (fun h0 ↦ by omega)
      · refine ⟨⟨⟨0, Nat.succ_pos n⟩, c'⟩, ?_⟩
        exact resetCert_snoc_singleton_copy u w iA' ⟨0, Nat.succ_pos n⟩ c' (fun h0 ↦ by omega)
  | succ m' =>
      obtain ⟨ℓ, hℓ1, hℓm, hcut, hcfg⟩ := hcert
      have hlast_idx : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) =
          ⟨m' + 1 - ℓ + (ℓ - 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rcases hcfg with ⟨iA, iD, c, hu, hw⟩ | ⟨a, iD, v, hu, hw, hroot, hchain, htp⟩
      · have hulast : u ⟨m' + 1 - 1, by omega⟩ = SumStruct.inr ⟨iA, c ⟨ℓ - 1, by omega⟩⟩ := by
          rw [hlast_idx, ← suffixTuple_apply hℓm u ⟨ℓ - 1, by omega⟩]
          exact hu ⟨ℓ - 1, by omega⟩
        rcases sumStruct_eq_inl_or_inr x with ⟨a', rfl⟩ | ⟨⟨iA', c'⟩, rfl⟩
        · obtain ⟨iD_new, hiD_new⟩ := exists_unused_copy_D w hm
          obtain ⟨v', hroot', htp'⟩ :=
            forestNode_exists_root (L := L) (A := A) (by omega : 1 ≤ n) a'
          refine ⟨⟨iD_new, v'⟩, ?_⟩
          refine resetCert_snoc_singleton_branch u w a' iD_new v' hroot' htp' (fun _ ↦ ⟨?_, ?_⟩)
          · rw [hulast]
            exact not_sameCompA_inr_inl _ _
          · exact Or.inl (hiD_new ⟨m' + 1 - 1, by omega⟩)
        · by_cases hidx : iA' = iA
          · subst hidx
            refine ⟨⟨iD, c'⟩, ?_⟩
            exact resetCert_snoc_extend_copy u w hℓ1 hℓm hcut hu hw c'
          · obtain ⟨iD_new, hiD_new⟩ := exists_unused_copy_D w hm
            refine ⟨⟨iD_new, c'⟩, ?_⟩
            refine resetCert_snoc_singleton_copy u w iA' iD_new c' (fun _ ↦ ⟨?_, ?_⟩)
            · rw [hulast]
              exact not_sameCompA_inr_inr_of_ne (Ne.symm hidx) _ _
            · exact Or.inl (hiD_new ⟨m' + 1 - 1, by omega⟩)
      · have hulast : u ⟨m' + 1 - 1, by omega⟩ = SumStruct.inl (a ⟨ℓ - 1, by omega⟩) := by
          rw [hlast_idx, ← suffixTuple_apply hℓm u ⟨ℓ - 1, by omega⟩]
          exact hu ⟨ℓ - 1, by omega⟩
        rcases sumStruct_eq_inl_or_inr x with ⟨a', rfl⟩ | ⟨⟨iA', c'⟩, rfl⟩
        · obtain ⟨v', hpar, htp'⟩ :=
            forestNode_exists_child hℓ1 (by omega : ℓ < n) v hroot hchain a htp a'
          refine ⟨⟨iD, v'⟩, ?_⟩
          exact resetCert_snoc_extend_branch u w hℓ1 hℓm hcut hu hw hroot hchain a' v' hpar htp'
        · obtain ⟨iD_new, hiD_new⟩ := exists_unused_copy_D w hm
          refine ⟨⟨iD_new, c'⟩, ?_⟩
          refine resetCert_snoc_singleton_copy u w iA' iD_new c' (fun _ ↦ ⟨?_, ?_⟩)
          · rw [hulast]
            exact not_sameCompA_inl_inr _ _
          · exact Or.inl (hiD_new ⟨m' + 1 - 1, by omega⟩)

private lemma resetCert_back {L : Language.{u, v}} {A : Type w} [L.Structure A] {n m : ℕ}
    (hm : m < n)
    (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (hcert : ResetCert n u w)
    (y : CopyUnion (n + 1) (ForestNode L A n)) :
    ∃ x : SumStruct A (CopyUnion (n + 1) (ForestNode L A n)),
      ResetCert n (Fin.snoc u x) (Fin.snoc w y) := by
  classical
  rcases y with ⟨iD', v'⟩
  cases m with
  | zero =>
      refine ⟨SumStruct.inr ⟨⟨0, Nat.succ_pos n⟩, v'⟩, ?_⟩
      exact resetCert_snoc_singleton_copy u w ⟨0, Nat.succ_pos n⟩ iD' v' (fun h0 ↦ by omega)
  | succ m' =>
      obtain ⟨ℓ, hℓ1, hℓm, hcut, hcfg⟩ := hcert
      have hlast_idx : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) =
          ⟨m' + 1 - ℓ + (ℓ - 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rcases hcfg with ⟨iA, iD, c, hu, hw⟩ | ⟨a, iD, v, hu, hw, hroot, hchain, htp⟩
      · have hulast : u ⟨m' + 1 - 1, by omega⟩ = SumStruct.inr ⟨iA, c ⟨ℓ - 1, by omega⟩⟩ := by
          rw [hlast_idx, ← suffixTuple_apply hℓm u ⟨ℓ - 1, by omega⟩]
          exact hu ⟨ℓ - 1, by omega⟩
        have hwlast : w ⟨m' + 1 - 1, by omega⟩ = ⟨iD, c ⟨ℓ - 1, by omega⟩⟩ := by
          rw [hlast_idx, ← suffixTuple_apply hℓm w ⟨ℓ - 1, by omega⟩]
          exact hw ⟨ℓ - 1, by omega⟩
        by_cases hidx : iD' = iD
        · subst hidx
          refine ⟨SumStruct.inr ⟨iA, v'⟩, ?_⟩
          exact resetCert_snoc_extend_copy u w hℓ1 hℓm hcut hu hw v'
        · obtain ⟨iA_new, hiA_new⟩ := exists_unused_copy_ADag u hm
          have hneA : iA ≠ iA_new := by
            intro heq
            subst heq
            exact hiA_new ⟨m' + 1 - 1, by omega⟩ (c ⟨ℓ - 1, by omega⟩) hulast
          refine ⟨SumStruct.inr ⟨iA_new, v'⟩, ?_⟩
          refine resetCert_snoc_singleton_copy u w iA_new iD' v' (fun _ ↦ ⟨?_, ?_⟩)
          · rw [hulast]
            exact not_sameCompA_inr_inr_of_ne hneA _ _
          · rw [hwlast]
            exact Or.inl (Ne.symm hidx)
      · have hulast : u ⟨m' + 1 - 1, by omega⟩ = SumStruct.inl (a ⟨ℓ - 1, by omega⟩) := by
          rw [hlast_idx, ← suffixTuple_apply hℓm u ⟨ℓ - 1, by omega⟩]
          exact hu ⟨ℓ - 1, by omega⟩
        have hwlast : w ⟨m' + 1 - 1, by omega⟩ = ⟨iD, v ⟨ℓ - 1, by omega⟩⟩ := by
          rw [hlast_idx, ← suffixTuple_apply hℓm w ⟨ℓ - 1, by omega⟩]
          exact hw ⟨ℓ - 1, by omega⟩
        by_cases hcont : iD' = iD ∧ ForestParent (v ⟨ℓ - 1, by omega⟩) v'
        · obtain ⟨rfl, hpar⟩ := hcont
          obtain ⟨a', htp'⟩ := forestNode_child_back (by omega : ℓ < n) a v htp v'
          refine ⟨SumStruct.inl a', ?_⟩
          exact resetCert_snoc_extend_branch u w hℓ1 hℓm hcut hu hw hroot hchain a' v' hpar htp'
        · obtain ⟨iA_new, _⟩ := exists_unused_copy_ADag u hm
          refine ⟨SumStruct.inr ⟨iA_new, v'⟩, ?_⟩
          refine resetCert_snoc_singleton_copy u w iA_new iD' v' (fun _ ↦ ⟨?_, ?_⟩)
          · rw [hulast]
            exact not_sameCompA_inl_inr _ _
          · rw [hwlast]
            by_cases hidx : iD = iD'
            · exact Or.inr (fun hpar ↦ hcont ⟨hidx.symm, hpar⟩)
            · exact Or.inl hidx

private lemma resetCert_atomic_harmony {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {A : Type w} [L.Structure A] {n m : ℕ}
    (u : Fin m → SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
    (w : Fin m → CopyUnion (n + 1) (ForestNode L A n))
    (hcert : ResetCert n u w) {r : ℕ} (hr : r ≤ m) (R : L.Relations r) :
    Structure.RelMap R (suffixTuple hr u) ↔ Structure.RelMap R (suffixTuple hr w) := by
  cases r with
  | zero => exact isEmptyElim R
  | succ r' =>
      cases m with
      | zero => omega
      | succ m' =>
          obtain ⟨ℓ, hℓ1, hℓm, hcut, hcfg⟩ := hcert
          by_cases hrℓ : r' + 1 ≤ ℓ
          · have hu_suf : suffixTuple hr u = suffixTuple hrℓ (suffixTuple hℓm u) :=
              (suffixTuple_suffixTuple hℓm hrℓ u).symm
            have hw_suf : suffixTuple hr w = suffixTuple hrℓ (suffixTuple hℓm w) :=
              (suffixTuple_suffixTuple hℓm hrℓ w).symm
            rw [hu_suf, hw_suf]
            rcases hcfg with ⟨iA, iD, c, hu, hw⟩ | ⟨a, iD, v, hu, hw, _, hchain, htp⟩
            · have h1 : suffixTuple hrℓ (suffixTuple hℓm u) =
                  fun j ↦ SumStruct.inr ⟨iA, suffixTuple hrℓ c j⟩ := by
                funext j
                rw [suffixTuple_apply, hu, suffixTuple_apply]
              have h2 : suffixTuple hrℓ (suffixTuple hℓm w) =
                  fun j ↦ ⟨iD, suffixTuple hrℓ c j⟩ := by
                funext j
                rw [suffixTuple_apply, hw, suffixTuple_apply]
              rw [h1, h2, sumStruct_relMap_inr_iff, copyUnion_relMap_iff, copyUnion_relMap_iff]
              constructor
              · rintro ⟨_, _, hR⟩
                exact ⟨iD, fun _ ↦ rfl, hR⟩
              · rintro ⟨_, _, hR⟩
                exact ⟨iA, fun _ ↦ rfl, hR⟩
            · have h1 : suffixTuple hrℓ (suffixTuple hℓm u) =
                  fun j ↦ SumStruct.inl (suffixTuple hrℓ a j) := by
                funext j
                rw [suffixTuple_apply, hu, suffixTuple_apply]
              have h2 : suffixTuple hrℓ (suffixTuple hℓm w) =
                  fun j ↦ ⟨iD, suffixTuple hrℓ v j⟩ := by
                funext j
                rw [suffixTuple_apply, hw, suffixTuple_apply]
              rw [h1, h2, sumStruct_relMap_inl_iff, copyUnion_relMap_iff]
              have hat : atomicType L A a = atomicType L A (fun t ↦ forestLabel (v t)) := by
                have h := congrArg typeCodeAt htp
                simpa [typeCodeAt_typeCode] using h
              let α : At L ℓ := ⟨⟨r' + 1, Nat.lt_succ_of_le hrℓ⟩, R⟩
              have hrel_at : Structure.RelMap R (suffixTuple hrℓ a) ↔
                  Structure.RelMap R (suffixTuple hrℓ (fun t ↦ forestLabel (v t))) := by
                have hmem : α ∈ atomicType L A a ↔
                    α ∈ atomicType L A (fun t ↦ forestLabel (v t)) := by
                  rw [hat]
                simpa [α, mem_atomicType_iff] using hmem
              rw [hrel_at, ← local_exact hrℓ v hchain R]
              constructor
              · intro hR
                exact ⟨iD, fun _ ↦ rfl, hR⟩
              · rintro ⟨_, _, hR⟩
                exact hR
          · have hlt : ℓ < m' + 1 := by omega
            obtain ⟨hcutA, hcutD⟩ := hcut hlt
            let jp : Fin (r' + 1) := ⟨r' + 1 - ℓ - 1, by omega⟩
            let jc : Fin (r' + 1) := ⟨r' + 1 - ℓ, by omega⟩
            have hjlt : jp.1 + 1 < r' + 1 := by dsimp [jp]; omega
            have hjc : jc = ⟨jp.1 + 1, hjlt⟩ := by apply Fin.ext; dsimp [jp, jc]; omega
            have hu_jp : suffixTuple hr u jp = u ⟨m' + 1 - ℓ - 1, by omega⟩ := by
              rw [suffixTuple_apply]
              congr 1; apply Fin.ext; dsimp [jp]; omega
            have hu_jc : suffixTuple hr u jc = u ⟨m' + 1 - ℓ, by omega⟩ := by
              rw [suffixTuple_apply]
              congr 1; apply Fin.ext; dsimp [jc]; omega
            have hw_jp : suffixTuple hr w jp = w ⟨m' + 1 - ℓ - 1, by omega⟩ := by
              rw [suffixTuple_apply]
              congr 1; apply Fin.ext; dsimp [jp]; omega
            have hw_jc : suffixTuple hr w ⟨jp.1 + 1, hjlt⟩ = w ⟨m' + 1 - ℓ, by omega⟩ := by
              rw [← hjc, suffixTuple_apply]
              congr 1; apply Fin.ext; dsimp [jc]; omega
            have hfalseA : ¬ Structure.RelMap R (suffixTuple hr u) := by
              refine not_relMap_sumStruct_of_not_sameCompA R (suffixTuple hr u) jp jc ?_
              rw [hu_jp, hu_jc]
              exact hcutA
            have hfalseD : ¬ Structure.RelMap R (suffixTuple hr w) := by
              refine not_relMap_copyUnion_of_cut R (suffixTuple hr w) jp hjlt ?_
              rw [hw_jp, hw_jc]
              exact hcutD
            exact ⟨fun h ↦ False.elim (hfalseA h), fun h ↦ False.elim (hfalseD h)⟩

/-- Disjoint-copy reset bisimulation (`lem:reset`): `A ⊎ ⨄_{i=1}^{n+1} C_A^n` and
`⨄_{i=1}^{n+1} C_A^n` are rank-`n` fluted bisimilar at the empty tuple. -/
theorem disjoint_copy_reset_bisimilar (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] (A : Type w) [L.Structure A] (n : ℕ) :
    FlutedBisimilar (L := L) n
      (A := SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
      (B := CopyUnion (n + 1) (ForestNode L A n)) Fin.elim0 Fin.elim0 := by
  rw [flutedBisimilar_iff]
  refine ⟨{
    rel := fun j m u w ↦ m ≤ n ∧ j.1 = n - m ∧ ResetCert n u w
    nonempty_top := ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le n, rfl, trivial⟩
    atomic_harmony := fun _ _ u w ⟨_, _, hcert⟩ _ hr R ↦
      resetCert_atomic_harmony u w hcert hr R
    forth := fun j hj m u w ⟨hmle, hj_eq, hcert⟩ x ↦ by
      have hm : m < n := by dsimp at hj_eq; omega
      obtain ⟨y, hy⟩ := resetCert_forth hm u w hcert x
      exact ⟨y, by omega, by dsimp at hj_eq ⊢; omega, hy⟩
    back := fun j hj m u w ⟨hmle, hj_eq, hcert⟩ y ↦ by
      have hm : m < n := by dsimp at hj_eq; omega
      obtain ⟨x, hx⟩ := resetCert_back hm u w hcert y
      exact ⟨x, by omega, by dsimp at hj_eq ⊢; omega, hx⟩
  }, Nat.zero_le n, rfl, trivial⟩

/-- Disjoint-copy reset equivalence (`lem:reset`): `A ⊎ ⨄_{i=1}^{n+1} C_A^n ≡_n^FL
⨄_{i=1}^{n+1} C_A^n`. -/
theorem disjoint_copy_reset (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] (A : Type w) [L.Structure A] (n : ℕ) :
    FlutedRankEquiv L n
      (SumStruct A (CopyUnion (n + 1) (ForestNode L A n)))
      (CopyUnion (n + 1) (ForestNode L A n)) :=
  flutedRankEquiv_of_bisimilar (disjoint_copy_reset_bisimilar L A n)

private noncomputable def copyUnionEquiv {L : Language.{u, v}} [L.IsRelational]
    {C₁ : Type w} {C₂ : Type w'} [L.Structure C₁] [L.Structure C₂]
    (k : ℕ) (e : C₁ ≃[L] C₂) : CopyUnion k C₁ ≃[L] CopyUnion k C₂ where
  toFun p := ⟨p.idx, e p.val⟩
  invFun p := ⟨p.idx, e.symm p.val⟩
  left_inv p := by simp
  right_inv p := by simp
  map_fun' f := isEmptyElim f
  map_rel' R xs := by
    simp only [copyUnion_relMap_iff]
    constructor
    · rintro ⟨i, hi, hR⟩
      refine ⟨i, hi, ?_⟩
      exact (e.map_rel R (fun j ↦ (xs j).val)).1 hR
    · rintro ⟨i, hi, hR⟩
      refine ⟨i, hi, ?_⟩
      exact (e.map_rel R (fun j ↦ (xs j).val)).2 hR

private noncomputable def sumStructEquivRight {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} {D₁ : Type w} {D₂ : Type w'} [L.Structure A] [L.Structure D₁] [L.Structure D₂]
    (e : D₁ ≃[L] D₂) : SumStruct A D₁ ≃[L] SumStruct A D₂ where
  toFun x := Sum.elim SumStruct.inl (fun d ↦ SumStruct.inr (e d)) x.val
  invFun x := Sum.elim SumStruct.inl (fun d ↦ SumStruct.inr (e.symm d)) x.val
  left_inv x := by
    rcases sumStruct_eq_inl_or_inr x with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;> simp
  right_inv x := by
    rcases sumStruct_eq_inl_or_inr x with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;> simp
  map_fun' f := isEmptyElim f
  map_rel' R xs := by
    simp only [sumStruct_relMap_iff]
    constructor
    · rintro (⟨y, hy, hR⟩ | ⟨z, hz, hR⟩)
      · refine Or.inl ⟨y, fun j ↦ ?_, hR⟩
        have h := hy j
        rcases sumStruct_eq_inl_or_inr (xs j) with ⟨a, ha⟩ | ⟨d, hd⟩
        · simp only [Function.comp_apply, ha, SumStruct.inl_val, Sum.elim_inl] at h
          rw [ha, sumStruct_inl_inj h]
        · simp only [Function.comp_apply, hd, SumStruct.inr_val, Sum.elim_inr] at h
          exact False.elim (sumStruct_inl_ne_inr _ _ h.symm)
      · refine Or.inr ⟨fun j ↦ e.symm (z j), fun j ↦ ?_, ?_⟩
        · have h := hz j
          rcases sumStruct_eq_inl_or_inr (xs j) with ⟨a, ha⟩ | ⟨d, hd⟩
          · simp only [Function.comp_apply, ha, SumStruct.inl_val, Sum.elim_inl] at h
            exact False.elim (sumStruct_inl_ne_inr _ _ h)
          · simp only [Function.comp_apply, hd, SumStruct.inr_val, Sum.elim_inr] at h
            have hed : e d = z j := sumStruct_inr_inj h
            rw [hd]
            dsimp only
            rw [← hed]
            simp
        · have hz' : (fun j ↦ e (e.symm (z j))) = z := by ext j; simp
          have hrel := (e.map_rel R (fun j ↦ e.symm (z j))).1
          exact hrel (by rwa [show (e ∘ fun j ↦ e.symm (z j)) = z from hz'])
    · rintro (⟨y, hy, hR⟩ | ⟨z, hz, hR⟩)
      · refine Or.inl ⟨y, fun j ↦ ?_, hR⟩
        simp [hy j]
      · refine Or.inr ⟨fun j ↦ e (z j), fun j ↦ ?_, ?_⟩
        · simp [hz j]
        · exact (e.map_rel R z).2 hR

/-- Universe-aligned disjoint-copy reset equivalence (`lem:reset`) using `CanonicalForestIn`
so that every intermediate structure resides in `Type w`. -/
theorem disjoint_copy_reset_in (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) :
    FlutedRankEquiv L n
      (SumStruct A (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n)))
      (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n)) := by
  rw [flutedRankEquiv_iff]
  intro φ hφ
  let eD : CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n) ≃[L]
      CopyUnion (n + 1) (ForestNode L A n) :=
    copyUnionEquiv (n + 1) (canonicalForestEquiv L A n)
  let eA : SumStruct A (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n)) ≃[L]
      SumStruct A (CopyUnion (n + 1) (ForestNode L A n)) :=
    sumStructEquivRight eD
  rw [← FlutedFormula.realizeStruct_equiv eA φ,
    (flutedRankEquiv_iff.1 (disjoint_copy_reset L A n)) φ hφ,
    FlutedFormula.realizeStruct_equiv eD φ]

end DisjointCopyReset

/-! ### Section 3.4: Homomorphism Preservation Theorem -/

section HomomorphismPreservation

/-- Canonical forests remain in any homomorphism-preserved fluted class (`lem:canonical-in-class`),
stated on the universe-aligned copy `CanonicalForestIn`. -/
theorem canonical_in_class (L : Language.{u, v}) [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ r, L.Relations r)] {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.PreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    (hA : φ.RealizeStruct A) :
    φ.RealizeStruct (CanonicalForestIn.{u, v, w} L A φ.quantifierRank) := by
  let n := φ.quantifierRank
  have : Nonempty (CanonicalForestIn.{u, v, w} L A n) := canonicalForestIn_nonempty L A hn
  have hADag : φ.RealizeStruct
      (SumStruct A (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n))) :=
    FlutedFormula.preservedUnderHom_iff.1 hHom (SumStruct.inlHom A _) hA
  have hD : φ.RealizeStruct (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n)) :=
    ((flutedRankEquiv_iff.1 (disjoint_copy_reset_in L A n)) φ (le_refl n)).1 hADag
  exact FlutedFormula.preservedUnderHom_iff.1 hHom (CopyUnion.foldHom (n + 1) _) hD

/-- Canonical forests `ForestNode L A n` remain in any homomorphism-preserved fluted class
(`lem:canonical-in-class`). -/
theorem canonical_in_class_forest (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)]
    {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.PreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    (hA : φ.RealizeStruct A) :
    φ.RealizeStruct (ForestNode L A φ.quantifierRank) :=
  (FlutedFormula.realizeStruct_equiv (canonicalForestEquiv L A φ.quantifierRank) φ).2
    (canonical_in_class L hn hHom A hA)

/-- Characteristic sentences of models entail `φ` (`cor:theta-entails`). -/
theorem theta_entails (L : Language.{u, v}) [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ r, L.Relations r)] {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.PreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    (hA : φ.RealizeStruct A) (B : Type w) [L.Structure B] [Nonempty B]
    (hB : (posCharSentence L A φ.quantifierRank).RealizeStruct B) :
    φ.RealizeStruct B := by
  have : Nonempty (CanonicalForestIn.{u, v, w} L A φ.quantifierRank) :=
    canonicalForestIn_nonempty L A hn
  obtain ⟨h⟩ := (canonical_query_in L A hn).1 hB
  exact FlutedFormula.preservedUnderHom_iff.1 hHom h (canonical_in_class L hn hHom A hA)

private noncomputable def typeCodeList (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (n : ℕ) (T : Set (TypeCode L 0 n)) : List (TypeCode L 0 n) :=
  T.toFinite.toFinset.toList

private lemma mem_typeCodeList_iff (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (n : ℕ) (T : Set (TypeCode L 0 n)) (t : TypeCode L 0 n) :
    t ∈ typeCodeList L n T ↔ t ∈ T := by
  dsimp only [typeCodeList]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]

private lemma bigOr_charFormula_isEP_and_qr (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (n : ℕ) (ts : List (TypeCode L 0 n)) :
    (FlutedFormula.bigOr (ts.map fun t ↦ charFormula L 0 n t)).IsExistentialPositive ∧
      (FlutedFormula.bigOr (ts.map fun t ↦ charFormula L 0 n t)).quantifierRank ≤ n := by
  refine ⟨FlutedFormula.isExistentialPositive_bigOr ?_, FlutedFormula.quantifierRank_bigOr_le ?_⟩
  · intro χ hχ
    rw [List.mem_map] at hχ
    obtain ⟨t, _, rfl⟩ := hχ
    exact charFormula_isExistentialPositive L 0 n t
  · intro χ hχ
    rw [List.mem_map] at hχ
    obtain ⟨t, _, rfl⟩ := hχ
    exact charFormula_quantifierRank_le L 0 n t

private lemma realizeStruct_bigOr_charFormula_iff (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (n : ℕ) (T : Set (TypeCode L 0 n))
    (B : Type w) [L.Structure B] :
    (FlutedFormula.bigOr ((typeCodeList L n T).map fun t ↦ charFormula L 0 n t)).RealizeStruct B ↔
      ∃ t ∈ T, (charFormula L 0 n t).RealizeStruct B := by
  simp only [FlutedFormula.realizeStruct_bigOr, List.mem_map, mem_typeCodeList_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hBt⟩
    exact ⟨t, ht, hBt⟩
  · rintro ⟨t, ht, hBt⟩
    exact ⟨charFormula L 0 n t, ⟨t, ht, rfl⟩, hBt⟩

/-- Homomorphism preservation theorem for the fluted fragment (`thm:hpt-main`): over all
non-empty structures, a fluted sentence is preserved under homomorphisms if and only if it is
equivalent to an existential-positive fluted sentence of at most the same quantifier rank. -/
theorem homomorphism_preservation (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)] (φ : FlutedSentence L) :
    φ.PreservedUnderHom.{u, v, w} ↔
      ∃ ψ : FlutedSentence L,
        ψ.IsExistentialPositive ∧ ψ.quantifierRank ≤ φ.quantifierRank ∧
          φ.Equiv.{u, v, w} ψ := by
  classical
  constructor
  · intro hHom
    by_cases hn0 : φ.quantifierRank = 0
    · obtain ⟨b, hb⟩ := FlutedFormula.exists_equiv_top_or_bot_of_qr_zero.{u, v, w} φ hn0
      cases b with
      | false =>
          refine ⟨.bot, .bot, by simp, ?_⟩
          rw [FlutedFormula.equiv_iff]
          intro A _ _
          simpa using hb A
      | true =>
          refine ⟨.top, .top, by simp, ?_⟩
          rw [FlutedFormula.equiv_iff]
          intro A _ _
          simpa using hb A
    · have hn : 1 ≤ φ.quantifierRank := by omega
      by_cases hsat :
          ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A), φ.RealizeStruct A
      · let n := φ.quantifierRank
        let T : Set (TypeCode L 0 n) :=
          { t | ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A),
              φ.RealizeStruct A ∧ typeCode L A n Fin.elim0 = t }
        let ts := typeCodeList L n T
        obtain ⟨hEP, hqr⟩ := bigOr_charFormula_isEP_and_qr L n ts
        refine ⟨FlutedFormula.bigOr (ts.map fun t ↦ charFormula L 0 n t), hEP, hqr, ?_⟩
        rw [FlutedFormula.equiv_iff]
        intro B _ _
        rw [realizeStruct_bigOr_charFormula_iff]
        constructor
        · intro hB
          refine ⟨typeCode L B n Fin.elim0, ⟨B, inferInstance, inferInstance, hB, rfl⟩, ?_⟩
          rw [← charFormulaOf_def, ← posCharSentence_def]
          exact posCharSentence_realize L B n
        · rintro ⟨t, ⟨A, instA, hneA, hA, rfl⟩, hBt⟩
          rw [← charFormulaOf_def, ← posCharSentence_def] at hBt
          exact theta_entails L hn hHom A hA B hBt
      · refine ⟨.bot, .bot, by simp, ?_⟩
        rw [FlutedFormula.equiv_iff]
        intro A _ _
        simp only [FlutedFormula.realizeStruct_bot, iff_false]
        intro hA
        exact hsat ⟨A, inferInstance, inferInstance, hA⟩
  · rintro ⟨ψ, hEP, _, hEq⟩
    rw [FlutedFormula.preservedUnderHom_iff]
    intro A B _ _ _ _ h hA
    have hEq' := FlutedFormula.equiv_iff.1 hEq
    exact (hEq' B).2 (FlutedFormula.preservedUnderHom_iff.1
      (FlutedFormula.preservedUnderHom_of_isExistentialPositive hEP) h ((hEq' A).1 hA))

/-- Forest-query normal form (`cor:forest-normal-form`): every satisfiable homomorphism-preserved
fluted sentence of quantifier rank `n ≥ 1` is equivalent to a finite non-empty disjunction of
primitive-positive characteristic sentences of models, whose canonical structures are finite
forests of height at most `n` with all relation tuples lying on consecutive downward chains. -/
theorem forest_normal_form (L : Language.{u, v}) [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ r, L.Relations r)] {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.PreservedUnderHom.{u, v, w}) :
    (∀ (A : Type w) [L.Structure A] [Nonempty A], ¬ φ.RealizeStruct A) ∨
      ∃ (s : ℕ), 1 ≤ s ∧
        ∃ (A : Fin s → Type w) (inst : ∀ i, L.Structure (A i)),
          (∀ i, Nonempty (A i)) ∧
          (∀ i, let _ := inst i; φ.RealizeStruct (A i)) ∧
          φ.Equiv.{u, v, w}
            (FlutedFormula.bigOr (List.ofFn fun i : Fin s ↦
              let _ := inst i; posCharSentence L (A i) φ.quantifierRank)) ∧
          (∀ i, let _ := inst i;
            (posCharSentence L (A i) φ.quantifierRank).IsPrimitivePositive ∧
              (posCharSentence L (A i) φ.quantifierRank).quantifierRank ≤ φ.quantifierRank) ∧
          (∀ i, let _ := inst i;
            Finite (ForestNode L (A i) φ.quantifierRank) ∧
              (∀ v : ForestNode L (A i) φ.quantifierRank,
                forestDepth v < φ.quantifierRank) ∧
              (∀ {r : ℕ} (R : L.Relations r) (xs : Fin r → ForestNode L (A i) φ.quantifierRank),
                Structure.RelMap R xs →
                ∀ (j : Fin r) (hj : j.1 + 1 < r),
                  ForestParent (xs j) (xs ⟨j.1 + 1, hj⟩))) := by
  classical
  by_cases hsat : ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A), φ.RealizeStruct A
  · right
    let n := φ.quantifierRank
    let T : Set (TypeCode L 0 n) :=
      { t | ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A),
          φ.RealizeStruct A ∧ typeCode L A n Fin.elim0 = t }
    let ts := typeCodeList L n T
    have hne_ts : ts ≠ [] := by
      intro hnil
      obtain ⟨A₀, _, _, hA₀⟩ := hsat
      have hmem : typeCode L A₀ n Fin.elim0 ∈ ts :=
        (mem_typeCodeList_iff L n T _).2 ⟨A₀, inferInstance, inferInstance, hA₀, rfl⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    have hs_pos : 1 ≤ ts.length := Nat.pos_of_ne_zero (List.length_pos_iff.2 hne_ts).ne'
    have hex : ∀ i : Fin ts.length,
        ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A),
          φ.RealizeStruct A ∧ typeCode L A n Fin.elim0 = ts.get i := fun i ↦
      (mem_typeCodeList_iff L n T (ts.get i)).1 (List.get_mem ts i)
    let A : Fin ts.length → Type w := fun i ↦ (hex i).choose
    let inst : ∀ i, L.Structure (A i) := fun i ↦ (hex i).choose_spec.choose
    have hne : ∀ i, Nonempty (A i) := fun i ↦ (hex i).choose_spec.choose_spec.choose
    have hSatA : ∀ i, let _ := inst i; φ.RealizeStruct (A i) := fun i ↦
      (hex i).choose_spec.choose_spec.choose_spec.1
    have hTpA : ∀ i, let _ := inst i; typeCode L (A i) n Fin.elim0 = ts.get i := fun i ↦
      (hex i).choose_spec.choose_spec.choose_spec.2
    refine ⟨ts.length, hs_pos, A, inst, hne, hSatA, ?_, ?_, ?_⟩
    · rw [FlutedFormula.equiv_iff]
      intro B _ _
      simp only [FlutedFormula.realizeStruct_bigOr, List.mem_ofFn]
      constructor
      · intro hB
        have hmem : typeCode L B n Fin.elim0 ∈ ts :=
          (mem_typeCodeList_iff L n T _).2 ⟨B, inferInstance, inferInstance, hB, rfl⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
        refine ⟨let _ := inst i; posCharSentence L (A i) n, ⟨i, rfl⟩, ?_⟩
        let _ := inst i
        rw [posCharSentence_def, charFormulaOf_def, hTpA i, hi, ← charFormulaOf_def,
          ← posCharSentence_def]
        exact posCharSentence_realize L B n
      · rintro ⟨_, ⟨i, rfl⟩, hBi⟩
        let _ := inst i
        have := hne i
        exact theta_entails L hn hHom (A i) (hSatA i) B hBi
    · intro i
      let _ := inst i
      exact ⟨posCharSentence_isPrimitivePositive L (A i) n,
        posCharSentence_quantifierRank_le L (A i) n⟩
    · intro i
      let _ := inst i
      refine ⟨forestNode_finite L (A i) n, fun v ↦ forestDepth_lt v, ?_⟩
      intro r R xs hR
      exact ((forestNode_relMap_iff R xs).1 hR).1
  · left
    intro A _ _ hA
    exact hsat ⟨A, inferInstance, inferInstance, hA⟩

end HomomorphismPreservation

/-! ### Section 3.5: Finite Homomorphism Preservation Theorem -/

section FiniteHomomorphismPreservation

/-- Finite-structure version of `lem:canonical-in-class`: for a finite model `A` of a
finitely homomorphism-preserved sentence `φ`, `CanonicalForestIn L A n` satisfies `φ`. -/
theorem canonical_in_class_fin (L : Language.{u, v}) [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ r, L.Relations r)] {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.FinPreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    [Finite A] (hA : φ.RealizeStruct A) :
    φ.RealizeStruct (CanonicalForestIn.{u, v, w} L A φ.quantifierRank) := by
  let n := φ.quantifierRank
  have : Nonempty (CanonicalForestIn.{u, v, w} L A n) := canonicalForestIn_nonempty L A hn
  have hADag : φ.RealizeStruct
      (SumStruct A (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n))) :=
    FlutedFormula.finPreservedUnderHom_iff.1 hHom (SumStruct.inlHom A _) hA
  have hD : φ.RealizeStruct (CopyUnion (n + 1) (CanonicalForestIn.{u, v, w} L A n)) :=
    ((flutedRankEquiv_iff.1 (disjoint_copy_reset_in L A n)) φ (le_refl n)).1 hADag
  exact FlutedFormula.finPreservedUnderHom_iff.1 hHom (CopyUnion.foldHom (n + 1) _) hD

/-- Finite-structure version of `lem:canonical-in-class` on `ForestNode L A n`. -/
theorem canonical_in_class_forest_fin (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)]
    {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.FinPreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    [Finite A] (hA : φ.RealizeStruct A) :
    φ.RealizeStruct (ForestNode L A φ.quantifierRank) :=
  (FlutedFormula.realizeStruct_equiv (canonicalForestEquiv L A φ.quantifierRank) φ).2
    (canonical_in_class_fin L hn hHom A hA)

/-- Finite-structure version of `cor:theta-entails`: characteristic sentences of finite models
entail `φ` over finite structures. -/
theorem theta_entails_fin (L : Language.{u, v}) [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ r, L.Relations r)] {φ : FlutedSentence L} (hn : 1 ≤ φ.quantifierRank)
    (hHom : φ.FinPreservedUnderHom.{u, v, w}) (A : Type w) [L.Structure A] [Nonempty A]
    [Finite A] (hA : φ.RealizeStruct A) (B : Type w) [L.Structure B] [Nonempty B] [Finite B]
    (hB : (posCharSentence L A φ.quantifierRank).RealizeStruct B) :
    φ.RealizeStruct B := by
  have : Nonempty (CanonicalForestIn.{u, v, w} L A φ.quantifierRank) :=
    canonicalForestIn_nonempty L A hn
  obtain ⟨h⟩ := (canonical_query_in L A hn).1 hB
  exact FlutedFormula.finPreservedUnderHom_iff.1 hHom h (canonical_in_class_fin L hn hHom A hA)

/-- Finite homomorphism preservation theorem for the fluted fragment (`thm:finite-hpt`): over
finite non-empty structures, a fluted sentence is preserved under homomorphisms if and only if it
is equivalent over finite structures to an existential-positive fluted sentence of at most the
same quantifier rank. -/
theorem finite_homomorphism_preservation (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)] (φ : FlutedSentence L) :
    φ.FinPreservedUnderHom.{u, v, w} ↔
      ∃ ψ : FlutedSentence L,
        ψ.IsExistentialPositive ∧ ψ.quantifierRank ≤ φ.quantifierRank ∧
          φ.FinEquiv.{u, v, w} ψ := by
  classical
  constructor
  · intro hHom
    by_cases hn0 : φ.quantifierRank = 0
    · obtain ⟨b, hb⟩ := FlutedFormula.exists_equiv_top_or_bot_of_qr_zero.{u, v, w} φ hn0
      cases b with
      | false =>
          refine ⟨.bot, .bot, by simp, ?_⟩
          rw [FlutedFormula.finEquiv_iff]
          intro A _ _ _
          simpa using hb A
      | true =>
          refine ⟨.top, .top, by simp, ?_⟩
          rw [FlutedFormula.finEquiv_iff]
          intro A _ _ _
          simpa using hb A
    · have hn : 1 ≤ φ.quantifierRank := by omega
      by_cases hsat :
          ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A) (_ : Finite A), φ.RealizeStruct A
      · let n := φ.quantifierRank
        let T : Set (TypeCode L 0 n) :=
          { t | ∃ (A : Type w) (_ : L.Structure A) (_ : Nonempty A) (_ : Finite A),
              φ.RealizeStruct A ∧ typeCode L A n Fin.elim0 = t }
        let ts := typeCodeList L n T
        obtain ⟨hEP, hqr⟩ := bigOr_charFormula_isEP_and_qr L n ts
        refine ⟨FlutedFormula.bigOr (ts.map fun t ↦ charFormula L 0 n t), hEP, hqr, ?_⟩
        rw [FlutedFormula.finEquiv_iff]
        intro B _ _ _
        rw [realizeStruct_bigOr_charFormula_iff]
        constructor
        · intro hB
          refine ⟨typeCode L B n Fin.elim0,
            ⟨B, inferInstance, inferInstance, inferInstance, hB, rfl⟩, ?_⟩
          rw [← charFormulaOf_def, ← posCharSentence_def]
          exact posCharSentence_realize L B n
        · rintro ⟨t, ⟨A, instA, hneA, hfinA, hA, rfl⟩, hBt⟩
          rw [← charFormulaOf_def, ← posCharSentence_def] at hBt
          exact theta_entails_fin L hn hHom A hA B hBt
      · refine ⟨.bot, .bot, by simp, ?_⟩
        rw [FlutedFormula.finEquiv_iff]
        intro A _ _ _
        simp only [FlutedFormula.realizeStruct_bot, iff_false]
        intro hA
        exact hsat ⟨A, inferInstance, inferInstance, inferInstance, hA⟩
  · rintro ⟨ψ, hEP, _, hEq⟩
    rw [FlutedFormula.finPreservedUnderHom_iff]
    intro A B _ _ _ _ _ _ h hA
    have hEq' := FlutedFormula.finEquiv_iff.1 hEq
    exact (hEq' B).2 (FlutedFormula.preservedUnderHom_iff.1
      (FlutedFormula.preservedUnderHom_of_isExistentialPositive hEP) h ((hEq' A).1 hA))

end FiniteHomomorphismPreservation

end Papers.arxiv_2607_12970
