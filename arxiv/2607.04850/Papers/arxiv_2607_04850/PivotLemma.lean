module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04850.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Subspace–Partition Pivot Lemma and Stifled Block Extensions

This module establishes the linear-matroid / partition-matroid intersection pivot lemma over
`ZMod 2` and the resulting stifled block extension lemma used in the parity decision tree lifting
simulation (`Papers.arxiv_2607_04850.PDTLifting`, Theorem 1.1 of *Subcube Stifling*,
`arXiv:2607.04850`).

## Main definitions

* `Papers.arxiv_2607_04850.blockOf`: outer block index of a flattened coordinate
  `p : Fin (n * m)`.
* `Papers.arxiv_2607_04850.suppBlocks`: subspace of vectors in `W ≤ (T × Fin m → ZMod 2)`
  supported on blocks in `S : Finset T`.
* `Papers.arxiv_2607_04850.flatSuppBlocks`: subspace of vectors in
  `V ≤ (Fin (n * m) → ZMod 2)` supported on blocks in `S : Finset (Fin n)`.

## Main results

* `Papers.arxiv_2607_04850.exists_pivotSet_of_dim_suppBlocks_le`: if
  `dim(W ∩ supp(S)) ≤ k · |S|` for every subset of blocks `S ⊆ T`, then there is a pivot set
  `Piv ⊆ T × Fin m` with at most `k` pivots per block on which restriction of `W` is injective.
* `Papers.arxiv_2607_04850.exists_stifled_block_solution`: given a `k`-stifled gadget `g` and
  a subspace `W` obeying the block-dimension bound on `T`, any target outputs `y : T → Bool` and
  linear parity functional `c : W →ₗ[ZMod 2] ZMod 2` are jointly realized by an assignment
  `x : T → BitString m`.
-/

public section

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Finset

/-! ### Block indexing and block-supported subspaces -/

/-- Outer block index of a flattened coordinate `p : Fin (n * m)`. -/
def blockOf {n m : ℕ} (p : Fin (n * m)) : Fin n :=
  (finProdFinEquiv.symm p).1

theorem blockOf_pair {n m : ℕ} (i : Fin n) (j : Fin m) :
    blockOf (finProdFinEquiv (i, j)) = i := by
  simp [blockOf]

/-- Subspace of vectors in `W ≤ (T × Fin m → ZMod 2)` supported on blocks in `S`. -/
def suppBlocks {T : Type*} {m : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2)) (S : Finset T) :
    Submodule (ZMod 2) (T × Fin m → ZMod 2) :=
  W ⊓ Submodule.pi {p : T × Fin m | p.1 ∉ S} (fun _ => (⊥ : Submodule (ZMod 2) (ZMod 2)))

theorem mem_suppBlocks {T : Type*} {m : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {S : Finset T} {v : T × Fin m → ZMod 2} :
    v ∈ suppBlocks W S ↔ v ∈ W ∧ ∀ p : T × Fin m, p.1 ∉ S → v p = 0 := by
  simp [suppBlocks, Submodule.mem_pi]

/-- Support of a flattened vector on coordinates in blocks `S : Finset (Fin n)`. -/
def flatSuppBlocks {n m : ℕ} (V : Submodule (ZMod 2) (Fin (n * m) → ZMod 2))
    (S : Finset (Fin n)) : Submodule (ZMod 2) (Fin (n * m) → ZMod 2) :=
  V ⊓ Submodule.pi {p : Fin (n * m) | blockOf p ∉ S}
    (fun _ => (⊥ : Submodule (ZMod 2) (ZMod 2)))

theorem mem_flatSuppBlocks {n m : ℕ} {V : Submodule (ZMod 2) (Fin (n * m) → ZMod 2)}
    {S : Finset (Fin n)} {v : Fin (n * m) → ZMod 2} :
    v ∈ flatSuppBlocks V S ↔ v ∈ V ∧ ∀ p : Fin (n * m), blockOf p ∉ S → v p = 0 := by
  simp [flatSuppBlocks, Submodule.mem_pi]

/-! ### Augmenting-path machinery for linear × partition matroid intersection -/

private def coordEval {T : Type*} {m : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2)) (p : T × Fin m) : W →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj p).comp W.subtype

private def spanEval {T : Type*} {m : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2)) (I : Finset (T × Fin m)) :
    Submodule (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun p : ↑I => coordEval W p.1)

private def HasMEdge {T : Type*} {m : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2)) (I : Finset (T × Fin m))
    (hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1))
    (y : ↑I) (e : T × Fin m) : Prop :=
  ∃ he : coordEval W e ∈ spanEval W I, (Module.Basis.span hI_ind).repr ⟨coordEval W e, he⟩ y ≠ 0

private def IsAugPath {T : Type*} {m : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2)) (I : Finset (T × Fin m))
    (hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1))
    (r : ℕ) (e : Fin (r + 1) → T × Fin m) (y : Fin r → ↑I) : Prop :=
  (e 0 ∉ I ∧ coordEval W (e 0) ∉ spanEval W I) ∧
  (∀ j : Fin (r + 1), e j ∉ I) ∧
  (∀ j : Fin r, (e j.castSucc).1 = (y j).1.1) ∧
  (∀ j : Fin r, HasMEdge W I hI_ind (y j) (e j.succ))

private def InX₂ {T : Type*} [DecidableEq T] {m : ℕ}
    (k : ℕ) (I : Finset (T × Fin m)) (e : T × Fin m) : Prop :=
  e ∉ I ∧ #(I.filter fun p => p.1 = e.1) < k

private theorem min_aug_mem_span {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r'))) :
    ∀ j : Fin (r + 1), 0 < j.1 → coordEval W (e j) ∈ spanEval W I := by
  obtain ⟨_, he_notI, hblock_eq, hmedge⟩ := hpath
  intro j hj
  by_contra hnot
  let r' := r - j.1
  have hr'_lt : r' < r := by omega
  let e' : Fin (r' + 1) → T × Fin m := fun t => e ⟨j.1 + t.1, by omega⟩
  let y' : Fin r' → ↑I := fun t => y ⟨j.1 + t.1, by omega⟩
  apply hmin r' hr'_lt
  refine ⟨e', y', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨he_notI ⟨j.1, j.2⟩, by simpa [e'] using hnot⟩
  · intro t; exact he_notI _
  · intro t; exact hblock_eq ⟨j.1 + t.1, by omega⟩
  · intro t
    have h1 := hmedge ⟨j.1 + t.1, by omega⟩
    have hfe : e' t.succ = e (⟨j.1 + t.1, by omega⟩ : Fin r).succ :=
      congrArg e (Fin.ext (by dsimp [e']; omega))
    simpa [y', hfe] using h1
  · have hlast : e' (Fin.last r') = e (Fin.last r) :=
      congrArg e (Fin.ext (by dsimp [e', r']; omega))
    rwa [hlast]

private theorem min_aug_no_shortcut {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r'))) :
    ∀ (a : Fin r) (b : Fin (r + 1)), a.1 + 1 < b.1 → ¬ HasMEdge W I hI_ind (y a) (e b) := by
  obtain ⟨he0_X1, he_notI, hblock_eq, hmedge⟩ := hpath
  intro a b hab hme
  let r' := a.1 + 1 + (r - b.1)
  have hr'_lt : r' < r := by omega
  let e' : Fin (r' + 1) → T × Fin m := fun t =>
    if ht : t.1 ≤ a.1 then e ⟨t.1, by omega⟩
    else e ⟨b.1 + (t.1 - (a.1 + 1)), by omega⟩
  let y' : Fin r' → ↑I := fun t =>
    if ht : t.1 ≤ a.1 then y ⟨t.1, by omega⟩
    else y ⟨b.1 + (t.1 - (a.1 + 1)), by omega⟩
  apply hmin r' hr'_lt
  refine ⟨e', y', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [e', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact he0_X1
  · intro t; dsimp [e']; split_ifs <;> exact he_notI _
  · intro t
    dsimp only [e', y', Fin.val_castSucc]
    by_cases ht : t.1 ≤ a.1
    · simp only [ht, ↓reduceDIte]
      exact hblock_eq ⟨t.1, by omega⟩
    · simp only [ht, ↓reduceDIte]
      exact hblock_eq ⟨b.1 + (t.1 - (a.1 + 1)), by omega⟩
  · intro t
    dsimp only [e', y', Fin.val_succ]
    by_cases ht1 : t.1 < a.1
    · have ht_le : t.1 ≤ a.1 := ht1.le
      have hts : t.1 + 1 ≤ a.1 := by omega
      simp only [ht_le, hts, ↓reduceDIte]
      exact hmedge ⟨t.1, by omega⟩
    · by_cases ht2 : t.1 = a.1
      · have ht_le : t.1 ≤ a.1 := ht2.le
        have hts : ¬ t.1 + 1 ≤ a.1 := by omega
        simp only [ht_le, hts, ↓reduceDIte]
        have hya : (⟨t.1, by omega⟩ : Fin r) = a := Fin.ext ht2
        have heb : (⟨b.1 + (t.1 + 1 - (a.1 + 1)), by omega⟩ : Fin (r + 1)) = b :=
          Fin.ext (by dsimp only; omega)
        rw [hya, heb]
        exact hme
      · have ht_gt : ¬ t.1 ≤ a.1 := by omega
        have hts : ¬ t.1 + 1 ≤ a.1 := by omega
        simp only [ht_gt, hts, ↓reduceDIte]
        have h1 := hmedge ⟨b.1 + (t.1 - (a.1 + 1)), by omega⟩
        have hfe : (⟨b.1 + (t.1 + 1 - (a.1 + 1)), by omega⟩ : Fin (r + 1)) =
            (⟨b.1 + (t.1 - (a.1 + 1)), by omega⟩ : Fin r).succ :=
          Fin.ext (by dsimp; omega)
        rw [hfe]
        exact h1
  · have hlast : ¬ r' ≤ a.1 := by omega
    simp only [e', Fin.val_last, hlast, ↓reduceDIte]
    have hfin : (⟨b.1 + (r' - (a.1 + 1)), by omega⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by dsimp [r']; omega)
    rw [hfin]; exact he_last

private theorem min_aug_e_inj_aux {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r')))
    {a b : Fin (r + 1)} (hlt : a.1 < b.1) (hab : e a = e b) : False := by
  obtain ⟨he0_X1, he_notI, hblock_eq, hmedge⟩ := hpath
  let r' := a.1 + (r - b.1)
  have hr'_lt : r' < r := by omega
  let e' : Fin (r' + 1) → T × Fin m := fun t =>
    if ht : t.1 ≤ a.1 then e ⟨t.1, by omega⟩
    else e ⟨b.1 + (t.1 - a.1), by omega⟩
  let y' : Fin r' → ↑I := fun t =>
    if ht : t.1 < a.1 then y ⟨t.1, by omega⟩
    else y ⟨b.1 + (t.1 - a.1), by omega⟩
  apply hmin r' hr'_lt
  refine ⟨e', y', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [e', Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact he0_X1
  · intro t; dsimp [e']; split_ifs <;> exact he_notI _
  · intro t
    dsimp only [e', y', Fin.val_castSucc]
    by_cases ht1 : t.1 < a.1
    · simp only [ht1.le, ht1, ↓reduceDIte]
      exact hblock_eq ⟨t.1, by omega⟩
    · by_cases ht2 : t.1 = a.1
      · simp only [ht2.le, ht1, ↓reduceDIte]
        have hea : (⟨t.1, by omega⟩ : Fin (r + 1)) = a := Fin.ext ht2
        have heb : (⟨b.1 + (t.1 - a.1), by omega⟩ : Fin r).castSucc = b :=
          Fin.ext (by simp [ht2])
        have h1 := hblock_eq ⟨b.1 + (t.1 - a.1), by omega⟩
        rw [heb] at h1
        rw [hea, hab]
        exact h1
      · have hle : ¬ t.1 ≤ a.1 := by omega
        simp only [hle, ht1, ↓reduceDIte]
        exact hblock_eq ⟨b.1 + (t.1 - a.1), by omega⟩
  · intro t
    dsimp only [e', y', Fin.val_succ]
    by_cases ht1 : t.1 < a.1
    · have hts : t.1 + 1 ≤ a.1 := by omega
      simp only [ht1, hts, ↓reduceDIte]
      exact hmedge ⟨t.1, by omega⟩
    · have hts : ¬ t.1 + 1 ≤ a.1 := by omega
      simp only [ht1, hts, ↓reduceDIte]
      have h1 := hmedge ⟨b.1 + (t.1 - a.1), by omega⟩
      have hfe : (⟨b.1 + (t.1 + 1 - a.1), by omega⟩ : Fin (r + 1)) =
          (⟨b.1 + (t.1 - a.1), by omega⟩ : Fin r).succ :=
        Fin.ext (by dsimp; omega)
      rw [hfe]
      exact h1
  · by_cases hlast : r' ≤ a.1
    · have hrb : b.1 = r := by omega
      have hfin : (⟨r', by omega⟩ : Fin (r + 1)) = a := Fin.ext (by dsimp only [r']; omega)
      simp only [e', Fin.val_last, hlast, ↓reduceDIte, hfin, hab]
      have hb_last : b = Fin.last r := Fin.ext hrb
      rw [hb_last]; exact he_last
    · simp only [e', Fin.val_last, hlast, ↓reduceDIte]
      have hfin : (⟨b.1 + (r' - a.1), by omega⟩ : Fin (r + 1)) = Fin.last r :=
        Fin.ext (by dsimp [r']; omega)
      rw [hfin]; exact he_last

private theorem min_aug_e_inj {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r'))) :
    Function.Injective e := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact (min_aug_e_inj_aux hpath he_last hmin hlt hab).elim
  · exact Fin.ext heq
  · exact (min_aug_e_inj_aux hpath he_last hmin hgt hab.symm).elim

private theorem min_aug_y_inj_aux {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r')))
    {a b : Fin r} (hlt : a.1 < b.1) (hab : y a = y b) : False := by
  obtain ⟨he0_X1, he_notI, hblock_eq, hmedge⟩ := hpath
  let r' := a.1 + (r - b.1)
  have hr'_lt : r' < r := by omega
  let e' : Fin (r' + 1) → T × Fin m := fun t =>
    if ht : t.1 ≤ a.1 then e ⟨t.1, by omega⟩
    else e ⟨b.1 + (t.1 - a.1), by omega⟩
  let y' : Fin r' → ↑I := fun t =>
    if ht : t.1 < a.1 then y ⟨t.1, by omega⟩
    else y ⟨b.1 + (t.1 - a.1), by omega⟩
  apply hmin r' hr'_lt
  refine ⟨e', y', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [e', Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact he0_X1
  · intro t; dsimp [e']; split_ifs <;> exact he_notI _
  · intro t
    dsimp only [e', y', Fin.val_castSucc]
    by_cases ht1 : t.1 < a.1
    · simp only [ht1.le, ht1, ↓reduceDIte]
      exact hblock_eq ⟨t.1, by omega⟩
    · by_cases ht2 : t.1 = a.1
      · simp only [ht2.le, ht1, ↓reduceDIte]
        have hea : (⟨t.1, by omega⟩ : Fin (r + 1)) = a.castSucc := Fin.ext ht2
        have hyb : (⟨b.1 + (t.1 - a.1), by omega⟩ : Fin r) = b := Fin.ext (by dsimp only; omega)
        rw [hea, hyb, ← hab]
        exact hblock_eq a
      · have hle : ¬ t.1 ≤ a.1 := by omega
        simp only [hle, ht1, ↓reduceDIte]
        exact hblock_eq ⟨b.1 + (t.1 - a.1), by omega⟩
  · intro t
    dsimp only [e', y', Fin.val_succ]
    by_cases ht1 : t.1 < a.1
    · have hts : t.1 + 1 ≤ a.1 := by omega
      simp only [ht1, hts, ↓reduceDIte]
      exact hmedge ⟨t.1, by omega⟩
    · have hts : ¬ t.1 + 1 ≤ a.1 := by omega
      simp only [ht1, hts, ↓reduceDIte]
      have h1 := hmedge ⟨b.1 + (t.1 - a.1), by omega⟩
      have hfe : (⟨b.1 + (t.1 + 1 - a.1), by omega⟩ : Fin (r + 1)) =
          (⟨b.1 + (t.1 - a.1), by omega⟩ : Fin r).succ :=
        Fin.ext (by dsimp; omega)
      rw [hfe]
      exact h1
  · have hlast : ¬ r' ≤ a.1 := by omega
    simp only [e', Fin.val_last, hlast, ↓reduceDIte]
    have hfin : (⟨b.1 + (r' - a.1), by omega⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by dsimp [r']; omega)
    rw [hfin]; exact he_last

private theorem min_aug_y_inj {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    {hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)}
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r'))) :
    Function.Injective y := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact (min_aug_y_inj_aux hpath he_last hmin hlt hab).elim
  · exact Fin.ext heq
  · exact (min_aug_y_inj_aux hpath he_last hmin hgt hab.symm).elim

private theorem augment_of_min_path {T : Type*} [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)} {I : Finset (T × Fin m)}
    (hI_part : ∀ i : T, #(I.filter fun p => p.1 = i) ≤ k)
    (hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1))
    {r : ℕ} {e : Fin (r + 1) → T × Fin m} {y : Fin r → ↑I}
    (hpath : IsAugPath W I hI_ind r e y) (he_last : InX₂ k I (e (Fin.last r)))
    (hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
      IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r'))) :
    ∃ I' : Finset (T × Fin m),
      #I' = #I + 1 ∧
      (∀ i : T, #(I'.filter fun p => p.1 = i) ≤ k) ∧
      LinearIndependent (ZMod 2) (fun p : ↑I' => coordEval W p.1) := by
  classical
  have he_mem_span := min_aug_mem_span hpath he_last hmin
  have hno_short := min_aug_no_shortcut hpath he_last hmin
  have he_inj := min_aug_e_inj hpath he_last hmin
  have hy_inj := min_aug_y_inj hpath he_last hmin
  obtain ⟨he0_X1, he_notI, hblock_eq, hmedge⟩ := hpath
  let BI : Module.Basis (↑I) (ZMod 2) (spanEval W I) := Module.Basis.span hI_ind
  let remY : Finset (T × Fin m) := Finset.univ.image fun j : Fin r => (y j).1
  let addE : Finset (T × Fin m) := Finset.univ.image e
  let I' : Finset (T × Fin m) := (I \ remY) ∪ addE
  have hremY_sub : remY ⊆ I := by
    intro p hp; obtain ⟨j, _, rfl⟩ := mem_image.mp hp; exact (y j).2
  have hdisj_I_addE : Disjoint I addE := by
    rw [Finset.disjoint_left]
    intro p hpI hpE
    obtain ⟨j, _, rfl⟩ := mem_image.mp hpE
    exact he_notI j hpI
  have hdisj_rem_add : Disjoint (I \ remY) addE :=
    Disjoint.mono_left sdiff_subset hdisj_I_addE
  have hcard_remY : #remY = r := by
    rw [card_image_of_injective _ (fun a b h => hy_inj (Subtype.ext h)), card_univ,
      Fintype.card_fin]
  have hcard_addE : #addE = r + 1 := by
    rw [card_image_of_injective _ he_inj, card_univ, Fintype.card_fin]
  have hcard_I' : #I' = #I + 1 := by
    rw [card_union_of_disjoint hdisj_rem_add, card_sdiff_of_subset hremY_sub, hcard_remY,
      hcard_addE]
    have hr_le : r ≤ #I := hcard_remY ▸ Finset.card_le_card hremY_sub
    omega
  have hI'_part : ∀ i : T, #(I'.filter fun p => p.1 = i) ≤ k := by
    intro i
    have hdisj_i : Disjoint ((I \ remY).filter fun p => p.1 = i)
        (addE.filter fun p => p.1 = i) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_rem_add
    have hsplit : #(I'.filter fun p => p.1 = i) =
        #((I \ remY).filter fun p => p.1 = i) + #(addE.filter fun p => p.1 = i) := by
      rw [filter_union, card_union_of_disjoint hdisj_i]
    have hsub_i : (remY.filter fun p => p.1 = i) ⊆ (I.filter fun p => p.1 = i) :=
      filter_subset_filter _ hremY_sub
    have hsdiff_i : (I \ remY).filter (fun p => p.1 = i) =
        (I.filter fun p => p.1 = i) \ (remY.filter fun p => p.1 = i) := by
      ext p; simp only [mem_filter, mem_sdiff]; tauto
    have hcard_sdiff_i : #((I \ remY).filter fun p => p.1 = i) =
        #(I.filter fun p => p.1 = i) - #(remY.filter fun p => p.1 = i) := by
      rw [hsdiff_i, card_sdiff_of_subset hsub_i]
    have hcard_rem_i : #(remY.filter fun p => p.1 = i) =
        #(Finset.univ.filter fun j : Fin r => (y j).1.1 = i) := by
      refine Finset.card_bij (fun p hp => (mem_image.mp (mem_filter.mp hp).1).choose)
        ?_ ?_ ?_
      · intro p hp
        have hspec := (mem_image.mp (mem_filter.mp hp).1).choose_spec
        exact mem_filter.mpr ⟨mem_univ _, by rw [hspec.2]; exact (mem_filter.mp hp).2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (mem_image.mp (mem_filter.mp hp₁).1).choose_spec.2
        have h2 := (mem_image.mp (mem_filter.mp hp₂).1).choose_spec.2
        rw [← h1, h, h2]
      · intro j hj
        have hmem_im : (y j).1 ∈ remY := mem_image.mpr ⟨j, mem_univ j, rfl⟩
        refine ⟨(y j).1, mem_filter.mpr ⟨hmem_im, (mem_filter.mp hj).2⟩, ?_⟩
        have hspec := (mem_image.mp hmem_im).choose_spec.2
        exact hy_inj (Subtype.ext hspec)
    have hcard_add_i : #(addE.filter fun p => p.1 = i) =
        #(Finset.univ.filter fun j : Fin (r + 1) => (e j).1 = i) := by
      refine Finset.card_bij (fun p hp => (mem_image.mp (mem_filter.mp hp).1).choose)
        ?_ ?_ ?_
      · intro p hp
        have hspec := (mem_image.mp (mem_filter.mp hp).1).choose_spec
        exact mem_filter.mpr ⟨mem_univ _, by rw [hspec.2]; exact (mem_filter.mp hp).2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (mem_image.mp (mem_filter.mp hp₁).1).choose_spec.2
        have h2 := (mem_image.mp (mem_filter.mp hp₂).1).choose_spec.2
        rw [← h1, h, h2]
      · intro j hj
        have hmem_im : e j ∈ addE := mem_image.mpr ⟨j, mem_univ j, rfl⟩
        refine ⟨e j, mem_filter.mpr ⟨hmem_im, (mem_filter.mp hj).2⟩, ?_⟩
        have hspec := (mem_image.mp hmem_im).choose_spec.2
        exact he_inj hspec
    have hcmp_add : #(Finset.univ.filter fun j : Fin (r + 1) => (e j).1 = i) =
        #(Finset.univ.filter fun j : Fin r => (y j).1.1 = i) +
        (if (e (Fin.last r)).1 = i then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      refine sum_congr rfl fun j _ => by rw [hblock_eq j]
    have hle_rem : #(remY.filter fun p => p.1 = i) ≤ #(I.filter fun p => p.1 = i) :=
      Finset.card_le_card hsub_i
    rw [hsplit, hcard_sdiff_i, hcard_add_i, hcmp_add, ← hcard_rem_i]
    by_cases hi : (e (Fin.last r)).1 = i
    · simp only [hi, ↓reduceIte]
      have hlt_k : #(I.filter fun p => p.1 = i) < k := by rw [← hi]; exact he_last.2
      omega
    · simp only [hi, ↓reduceIte, add_zero]
      have := hI_part i
      omega
  have hI'_ind : LinearIndependent (ZMod 2) (fun p : ↑I' => coordEval W p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let α : T × Fin m → ZMod 2 := fun p => if hp : p ∈ I' then g ⟨p, hp⟩ else 0
    let β : Fin (r + 1) → ZMod 2 := fun j => α (e j)
    have hsum_split : ∑ p : ↑I', g p • coordEval W p.1 =
        (∑ p ∈ I \ remY, α p • coordEval W p) + ∑ j : Fin (r + 1), β j • coordEval W (e j) := by
      have hrew : ∑ p : ↑I', g p • coordEval W p.1 = ∑ p : ↑I', α p.1 • coordEval W p.1 :=
        sum_congr rfl fun p _ => by simp [α, p.2]
      rw [hrew, Finset.sum_coe_sort I' (fun p => α p • coordEval W p),
        Finset.sum_union hdisj_rem_add]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
    have hzero : (∑ p ∈ I \ remY, α p • coordEval W p) +
        ∑ j : Fin (r + 1), β j • coordEval W (e j) = 0 := hsum_split.symm.trans hg
    have hβ0 : β 0 = 0 := by
      by_contra hnz
      have hrest_mem : (∑ p ∈ I \ remY, α p • coordEval W p) +
          ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)), β j • coordEval W (e j) ∈ spanEval W I := by
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun p hp => ?_)
          (Submodule.sum_mem _ fun j hj => ?_)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, (mem_sdiff.mp hp).1⟩, rfl⟩)
        · have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => (mem_erase.mp hj).1 (Fin.ext h0))
          exact Submodule.smul_mem _ _ (he_mem_span j hj0)
      have he0_eq : β 0 • coordEval W (e 0) = -((∑ p ∈ I \ remY, α p • coordEval W p) +
          ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)), β j • coordEval W (e j)) := by
        have h1 : ∑ j : Fin (r + 1), β j • coordEval W (e j) =
            β 0 • coordEval W (e 0) +
              ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)), β j • coordEval W (e j) :=
          (Finset.add_sum_erase _ _ (mem_univ 0)).symm
        rw [h1] at hzero
        have h2 : β 0 • coordEval W (e 0) + ((∑ p ∈ I \ remY, α p • coordEval W p) +
            ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)), β j • coordEval W (e j)) = 0 := by
          abel_nf at hzero ⊢; exact hzero
        exact eq_neg_of_add_eq_zero_left h2
      have hβ0_one : β 0 = 1 := by
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this (β 0) hnz
      rw [hβ0_one, one_smul] at he0_eq
      exact he0_X1.2 (he0_eq ▸ Submodule.neg_mem _ hrest_mem)
    have hβ_succ : ∀ (t : ℕ) (ht : t < r), β ⟨t + 1, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        let a : Fin r := ⟨t, ht⟩
        have hexpand : ∀ j : Fin r, coordEval W (e j.succ) =
            ∑ q : ↑I, BI.repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩ q •
              coordEval W q.1 := fun j => by
          have hrep := BI.sum_repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩
          have hval := congrArg Subtype.val hrep
          have hb : ∀ q : ↑I, (BI q).1 = coordEval W q.1 := fun q =>
            congrArg Subtype.val (Module.Basis.span_apply hI_ind q)
          simpa [hb] using hval.symm
        have hcomb : ∑ q : ↑I,
            ((if q.1 ∈ I \ remY then α q.1 else 0) +
              ∑ j : Fin r, β j.succ *
                BI.repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩ q) •
              coordEval W q.1 = 0 := by
          have hpart1 : ∑ q : ↑I, (if q.1 ∈ I \ remY then α q.1 else 0) • coordEval W q.1 =
              ∑ p ∈ I \ remY, α p • coordEval W p := by
            rw [Finset.sum_coe_sort I
              (fun p => (if p ∈ I \ remY then α p else 0) • coordEval W p)]
            simp_rw [ite_smul, zero_smul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext p; simp only [mem_filter, mem_sdiff]; tauto
          have hpart2 : ∑ q : ↑I,
              (∑ j : Fin r, β j.succ *
                BI.repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩ q) •
                coordEval W q.1 =
              ∑ j : Fin (r + 1), β j • coordEval W (e j) := by
            rw [Fin.sum_univ_succ, hβ0, zero_smul, zero_add]
            simp_rw [Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun j _ => by rw [← Finset.smul_sum, ← hexpand j]
          simp_rw [add_smul, Finset.sum_add_distrib, hpart1, hpart2]
          exact hzero
        have hcoeff_a := Fintype.linearIndependent_iff.mp hI_ind _ hcomb (y a)
        have hnot_sdiff : (y a).1 ∉ I \ remY := fun h =>
          (mem_sdiff.mp h).2 (mem_image.mpr ⟨a, mem_univ a, rfl⟩)
        simp only [hnot_sdiff, ↓reduceIte, zero_add] at hcoeff_a
        have hsingle : ∑ j : Fin r, β j.succ *
            BI.repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩ (y a) =
            β a.succ *
              BI.repr ⟨coordEval W (e a.succ), he_mem_span a.succ (Nat.succ_pos _)⟩ (y a) := by
          refine Finset.sum_eq_single a (fun j _ hja => ?_) (fun h => (h (mem_univ a)).elim)
          by_cases hlt : j.1 < a.1
          · have h0 := ih j.1 hlt j.2
            have hjeq : (⟨j.1 + 1, by omega⟩ : Fin (r + 1)) = j.succ := Fin.ext rfl
            rw [hjeq] at h0
            rw [h0, zero_mul]
          · have hgt : a.1 + 1 < j.succ.1 := by
              have : j.1 ≠ a.1 := fun h => hja (Fin.ext h)
              simp only [Fin.val_succ]; omega
            have h0 :
                BI.repr ⟨coordEval W (e j.succ), he_mem_span j.succ (Nat.succ_pos _)⟩
                  (y a) = 0 := by
              by_contra hnz
              exact hno_short a j.succ hgt ⟨he_mem_span j.succ (Nat.succ_pos _), hnz⟩
            rw [h0, mul_zero]
        rw [hsingle] at hcoeff_a
        have hdiag :
            BI.repr ⟨coordEval W (e a.succ), he_mem_span a.succ (Nat.succ_pos _)⟩ (y a) ≠ 0 :=
          (hmedge a).2
        rcases mul_eq_zero.mp hcoeff_a with hβa | hcontra
        · exact hβa
        · exact (hdiag hcontra).elim
    have hβ_all : ∀ j : Fin (r + 1), β j = 0 := fun j => by
      rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
      · have : j = 0 := Fin.ext h0; rw [this]; exact hβ0
      · have hlt : j.1 - 1 < r := by omega
        have h1 := hβ_succ (j.1 - 1) hlt
        have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp only; omega)
        rwa [hjeq] at h1
    have hα_rem : ∀ p ∈ I \ remY, α p = 0 := by
      have hsum_I : ∑ q : ↑I, (if q.1 ∈ I \ remY then α q.1 else 0) • coordEval W q.1 = 0 := by
        have h1 : ∑ q : ↑I, (if q.1 ∈ I \ remY then α q.1 else 0) • coordEval W q.1 =
            ∑ p ∈ I \ remY, α p • coordEval W p := by
          rw [Finset.sum_coe_sort I
            (fun p => (if p ∈ I \ remY then α p else 0) • coordEval W p)]
          simp_rw [ite_smul, zero_smul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp only [mem_filter, mem_sdiff]; tauto
        rw [h1]
        have h2 : ∑ j : Fin (r + 1), β j • coordEval W (e j) = 0 :=
          sum_eq_zero fun j _ => by rw [hβ_all j, zero_smul]
        rw [h2, add_zero] at hzero
        exact hzero
      intro p hp
      have hq := Fintype.linearIndependent_iff.mp hI_ind _ hsum_I ⟨p, (mem_sdiff.mp hp).1⟩
      simpa [hp] using hq
    intro p
    rcases mem_union.mp p.2 with hp1 | hp2
    · have h1 := hα_rem p.1 hp1
      simpa [α, p.2] using h1
    · obtain ⟨j, _, hj⟩ := mem_image.mp hp2
      have h1 := hβ_all j
      simp only [β, α, hj, p.2, ↓reduceDIte] at h1
      exact h1
  exact ⟨I', hcard_I', hI'_part, hI'_ind⟩

private theorem dim_le_of_no_augment {T : Type*} [Finite T] [DecidableEq T] {m k : ℕ}
    {W : Submodule (ZMod 2) (T × Fin m → ZMod 2)}
    (hdim : ∀ S : Finset T, Module.finrank (ZMod 2) (suppBlocks W S) ≤ k * #S)
    {I : Finset (T × Fin m)}
    (hI_part : ∀ i : T, #(I.filter fun p => p.1 = i) ≤ k)
    (hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1))
    (hnoAug : ∀ e : T × Fin m, InX₂ k I e →
      ¬ ∃ (r : ℕ) (ef : Fin (r + 1) → T × Fin m) (yf : Fin r → ↑I),
        IsAugPath W I hI_ind r ef yf ∧ ef (Fin.last r) = e) :
    Module.finrank (ZMod 2) W ≤ #I := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let BI : Module.Basis (↑I) (ZMod 2) (spanEval W I) := Module.Basis.span hI_ind
  let ReachesE : T × Fin m → Prop := fun eEnd =>
    ∃ (r : ℕ) (ef : Fin (r + 1) → T × Fin m) (yf : Fin r → ↑I),
      IsAugPath W I hI_ind r ef yf ∧ ef (Fin.last r) = eEnd
  let S : Finset T := Finset.univ.filter fun i => ∃ e : T × Fin m, ReachesE e ∧ e.1 = i
  let RI : Finset ↑I := Finset.univ.filter fun y => y.1.1 ∈ S
  have hRI_card : #RI = k * #S := by
    have hfib : #RI = ∑ i ∈ S, #(I.filter fun p => p.1 = i) := by
      have hbij : #RI = #(I.filter fun p => p.1 ∈ S) := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro p hp
          exact ⟨⟨p, (mem_filter.mp hp).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
      rw [hbij, ← Finset.sum_card_fiberwise_eq_card_filter]
    have hfull_i : ∀ i ∈ S, #(I.filter fun p => p.1 = i) = k := by
      intro i hi
      obtain ⟨e, heR, hei⟩ := (mem_filter.mp hi).2
      have he_notX2 : ¬ InX₂ k I e := fun hx2 => hnoAug e hx2 heR
      obtain ⟨r, ef, yf, hpath, rfl⟩ := heR
      have hnotI : ef (Fin.last r) ∉ I := hpath.2.1 (Fin.last r)
      have hnotlt : ¬ #(I.filter fun p => p.1 = (ef (Fin.last r)).1) < k :=
        fun hlt => he_notX2 ⟨hnotI, hlt⟩
      rw [hei] at hnotlt
      have hle := hI_part i
      omega
    rw [hfib, sum_congr rfl hfull_i, sum_const, smul_eq_mul, mul_comm]
  let restI : Finset ↑I := Finset.univ \ RI
  have hev_outside : ∀ e : T × Fin m, e.1 ∉ S →
      coordEval W e ∈ Submodule.span (ZMod 2) (Set.range fun q : ↑restI => coordEval W q.1.1) := by
    intro e heS
    by_cases heI : e ∈ I
    · have hmem : ⟨e, heI⟩ ∈ restI := by
        simp only [restI, mem_sdiff, mem_univ, true_and, RI, mem_filter]
        exact heS
      exact Submodule.subset_span ⟨⟨⟨e, heI⟩, hmem⟩, rfl⟩
    · have hnotR : ¬ ReachesE e := fun hR =>
        heS (mem_filter.mpr ⟨mem_univ _, e, hR, rfl⟩)
      have hmem_span : coordEval W e ∈ spanEval W I := by
        by_contra hnot
        apply hnotR
        refine ⟨0, fun _ => e, fun j => Fin.elim0 j,
          ⟨⟨heI, hnot⟩, fun _ => heI, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, rfl⟩
      have hrep := BI.sum_repr ⟨coordEval W e, hmem_span⟩
      have hval : coordEval W e = ∑ q : ↑I, BI.repr ⟨coordEval W e, hmem_span⟩ q •
          coordEval W q.1 := by
        have hb : ∀ q : ↑I, (BI q).1 = coordEval W q.1 := fun q =>
          congrArg Subtype.val (Module.Basis.span_apply hI_ind q)
        simpa [hb] using (congrArg Subtype.val hrep).symm
      have hzero_RI : ∀ q ∈ RI, BI.repr ⟨coordEval W e, hmem_span⟩ q = 0 := by
        intro q hq
        by_contra hnz
        have hqS : q.1.1 ∈ S := (mem_filter.mp hq).2
        obtain ⟨e₀, ⟨r, ef, yf, hpath, he_end⟩, he₀_blk⟩ := (mem_filter.mp hqS).2
        apply hnotR
        let ef' : Fin (r + 1 + 1) → T × Fin m := Fin.snoc ef e
        let yf' : Fin (r + 1) → ↑I := Fin.snoc yf q
        refine ⟨r + 1, ef', yf', ⟨?_, ?_, ?_, ?_⟩, by simp [ef']⟩
        · simp only [ef']; exact hpath.1
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [ef', heI]
          · intro j'; simp [ef', hpath.2.1 j']
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [ef', yf', Fin.snoc_last]
            rw [Fin.snoc_castSucc, he_end, he₀_blk]
          · intro j'
            simp only [ef', yf', Fin.snoc_castSucc]
            exact hpath.2.2.1 j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [ef', yf', Fin.snoc_last, Fin.succ_last]
            exact ⟨hmem_span, hnz⟩
          · intro j'
            simp only [ef', yf', Fin.snoc_castSucc]
            rw [show j'.castSucc.succ = j'.succ.castSucc by rfl, Fin.snoc_castSucc]
            exact hpath.2.2.2 j'
      rw [hval]
      refine Submodule.sum_mem _ fun q _ => ?_
      by_cases hqRI : q ∈ RI
      · rw [hzero_RI q hqRI, zero_smul]; exact Submodule.zero_mem _
      · have hq_rest : q ∈ restI := mem_sdiff.mpr ⟨mem_univ q, hqRI⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq_rest⟩, rfl⟩)
  let φ : W →ₗ[ZMod 2] (↑restI → ZMod 2) :=
    { toFun := fun w q => w.1 q.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤
      Module.finrank (ZMod 2) (suppBlocks W S) := by
    let ι : LinearMap.ker φ →ₗ[ZMod 2] suppBlocks W S :=
      { toFun := fun w => ⟨w.1.1, mem_suppBlocks.mpr ⟨w.1.2, fun p hp => by
          have hmem := hev_outside p hp
          change coordEval W p w.1 = 0
          have hker : ∀ q : ↑restI, coordEval W q.1.1 w.1 = 0 := fun q => congrFun w.2 q
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨q, rfl⟩; exact hker q
          · simp
          · intro _ _ _ _ ha hb; simp [ha, hb]
          · intro c _ _ ha; simp [ha]⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun u : suppBlocks W S => u.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hι_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrng_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ #restI := by
    calc Module.finrank (ZMod 2) (LinearMap.range φ)
        ≤ Module.finrank (ZMod 2) (↑restI → ZMod 2) := Submodule.finrank_le _
      _ = #restI := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hrest_card : #restI = #I - k * #S := by
    rw [card_sdiff_of_subset (subset_univ RI), card_univ, Fintype.card_coe, hRI_card]
  have hRI_le_I : k * #S ≤ #I := by
    rw [← hRI_card]
    exact (Finset.card_le_univ RI).trans_eq (Fintype.card_coe I)
  have hdimS := hdim S
  omega

/-- **Subspace–partition pivot lemma** over `ZMod 2`: if `W ≤ (T × Fin m → ZMod 2)` satisfies
`dim(W ∩ supp(S)) ≤ k · |S|` for every subset of blocks `S ⊆ T`, then there is a pivot set
`Piv ⊆ T × Fin m` with at most `k` pivots per block such that restricting `W` to `Piv` is
injective. -/
theorem exists_pivotSet_of_dim_suppBlocks_le
    {T : Type*} [Finite T] [DecidableEq T] {m k : ℕ}
    (W : Submodule (ZMod 2) (T × Fin m → ZMod 2))
    (hdim : ∀ S : Finset T, Module.finrank (ZMod 2) (suppBlocks W S) ≤ k * #S) :
    ∃ Piv : Finset (T × Fin m),
      (∀ i : T, #(Piv.filter fun p => p.1 = i) ≤ k) ∧
      ∀ w ∈ W, (∀ p ∈ Piv, w p = 0) → w = 0 := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let Good : Finset (T × Fin m) → Prop := fun I =>
    (∀ i : T, #(I.filter fun p => p.1 = i) ≤ k) ∧
    LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1)
  have hGood_empty : Good ∅ := ⟨fun _ => by simp, linearIndependent_empty_type⟩
  let goodSets : Finset (Finset (T × Fin m)) := Finset.univ.filter Good
  have hne : goodSets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, hGood_empty⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image goodSets Finset.card hne
  have hI_good : Good I := (mem_filter.mp hI_mem).2
  have hI_part : ∀ i : T, #(I.filter fun p => p.1 = i) ≤ k := hI_good.1
  have hI_ind : LinearIndependent (ZMod 2) (fun p : ↑I => coordEval W p.1) := hI_good.2
  have hI_full : Module.finrank (ZMod 2) W ≤ #I := by
    by_cases hAug : ∃ (eEnd : T × Fin m), InX₂ k I eEnd ∧
        ∃ (r : ℕ) (ef : Fin (r + 1) → T × Fin m) (yf : Fin r → ↑I),
          IsAugPath W I hI_ind r ef yf ∧ ef (Fin.last r) = eEnd
    · have hex : ∃ r : ℕ, ∃ (ef : Fin (r + 1) → T × Fin m) (yf : Fin r → ↑I),
          IsAugPath W I hI_ind r ef yf ∧ InX₂ k I (ef (Fin.last r)) := by
        obtain ⟨eEnd, heX₂, r, ef, yf, hpath, rfl⟩ := hAug
        exact ⟨r, ef, yf, hpath, heX₂⟩
      let r : ℕ := Nat.find hex
      obtain ⟨ef, yf, hpath, he_last⟩ := Nat.find_spec hex
      have hmin : ∀ r' < r, ¬ ∃ (e' : Fin (r' + 1) → T × Fin m) (y' : Fin r' → ↑I),
          IsAugPath W I hI_ind r' e' y' ∧ InX₂ k I (e' (Fin.last r')) := fun r' hr' =>
        Nat.find_min hex hr'
      obtain ⟨I', hcard_I', hI'_part, hI'_ind⟩ :=
        augment_of_min_path hI_part hI_ind hpath he_last hmin
      have hI'_mem : I' ∈ goodSets := mem_filter.mpr ⟨mem_univ _, hI'_part, hI'_ind⟩
      have hle := hI_max I' hI'_mem
      omega
    · push Not at hAug
      exact dim_le_of_no_augment hdim hI_part hI_ind
        (fun e he ⟨r, ef, yf, hp, hl⟩ => hAug e he r ef yf hp hl)
  refine ⟨I, hI_part, fun w hw hzero => ?_⟩
  have hspan_top : spanEval W I = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [spanEval, finrank_span_eq_card hI_ind, Fintype.card_coe]
    have hdual : Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) W := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    rw [hdual]
    exact hI_full
  have hker_bot : ∀ p : T × Fin m, w p = 0 := by
    intro p
    have hmem : coordEval W p ∈ spanEval W I := by rw [hspan_top]; trivial
    change coordEval W p ⟨w, hw⟩ = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨q, rfl⟩; exact hzero q.1 q.2
    · simp
    · intro _ _ _ _ ha hb; simp [ha, hb]
    · intro c _ _ ha; simp [ha]
  funext p
  exact hker_bot p

/-! ### Stifled block extension across linear parity constraints -/

/-- Given a `k`-stifled gadget `g : BooleanFunction m`, a subset of blocks `T ⊆ Fin n`, a
subspace `W ≤ flatSuppBlocks ⊤ T` with `dim(W ∩ supp(S)) ≤ k · |S|` for every `S ⊆ T`, a linear
functional `c : W →ₗ[ZMod 2] ZMod 2`, and target output bits `y : T → Bool`, there exists an
assignment `x : T → BitString m` such that `g (x i) = y i` for all `i ∈ T` and
`∑ i ∈ T, ⟨w_i, x_i⟩ = c w` for all `w ∈ W`. -/
theorem exists_stifled_block_solution {n m k : ℕ} {g : BooleanFunction m}
    (hg : IsStifled g k) (T : Finset (Fin n))
    (W : Submodule (ZMod 2) (Fin (n * m) → ZMod 2))
    (hW_supp : ∀ w ∈ W, ∀ p : Fin (n * m), blockOf p ∉ T → w p = 0)
    (hW_dim : ∀ S ⊆ T, Module.finrank (ZMod 2) (flatSuppBlocks W S) ≤ k * #S)
    (c : W →ₗ[ZMod 2] ZMod 2) (y : T → Bool) :
    ∃ x : T → BitString m,
      (∀ i : T, g (x i) = y i) ∧
      ∀ w : W, ∑ i : T, ∑ j : Fin m,
        w.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (x i) j = c w := by
  classical
  let emb : (↑T × Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (n * m) → ZMod 2) :=
    { toFun := fun u p =>
        if h : blockOf p ∈ T then
          u (⟨blockOf p, h⟩, (finProdFinEquiv.symm p).2)
        else 0
      map_add' := fun u v => by funext p; by_cases hp : blockOf p ∈ T <;> simp [hp]
      map_smul' := fun a u => by funext p; by_cases hp : blockOf p ∈ T <;> simp [hp] }
  let res : (Fin (n * m) → ZMod 2) →ₗ[ZMod 2] (↑T × Fin m → ZMod 2) :=
    { toFun := fun v q => v (finProdFinEquiv (q.1.1, q.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hemb_res : ∀ w ∈ W, emb (res w) = w := by
    intro w hw
    funext p
    dsimp only [emb, res, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : blockOf p ∈ T
    · simp only [hp, ↓reduceDIte]
      have hpair : finProdFinEquiv (blockOf p, (finProdFinEquiv.symm p).2) = p :=
        Equiv.apply_symm_apply finProdFinEquiv p
      rw [hpair]
    · simp only [hp, ↓reduceDIte]
      exact (hW_supp w hw p hp).symm
  have hres_inj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, res w₁ = res w₂ → w₁ = w₂ := fun w₁ h1 w₂ h2 h => by
    rw [← hemb_res w₁ h1, ← hemb_res w₂ h2, h]
  let W' : Submodule (ZMod 2) (↑T × Fin m → ZMod 2) := W.map res
  have hW'_dim : ∀ S : Finset ↑T, Module.finrank (ZMod 2) (suppBlocks W' S) ≤ k * #S := by
    intro S
    let S' : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'_sub : S' ⊆ T := by
      intro i hi; obtain ⟨a, _, rfl⟩ := mem_map.mp hi; exact a.2
    have hS'_card : #S' = #S := card_map _
    let φ : suppBlocks W' S →ₗ[ZMod 2] flatSuppBlocks W S' :=
      { toFun := fun u => ⟨emb u.1, by
          obtain ⟨⟨w, hw, hw_eq⟩, hzero⟩ := mem_suppBlocks.mp u.2
          rw [← hw_eq, hemb_res w hw]
          refine mem_flatSuppBlocks.mpr ⟨hw, fun p hp => ?_⟩
          by_cases hpT : blockOf p ∈ T
          · have hnotS : ⟨blockOf p, hpT⟩ ∉ S := fun hs =>
              hp (mem_map.mpr ⟨⟨_, hpT⟩, hs, rfl⟩)
            have h0 := hzero (⟨blockOf p, hpT⟩, (finProdFinEquiv.symm p).2) hnotS
            rw [← hw_eq] at h0
            dsimp only [res, LinearMap.coe_mk, AddHom.coe_mk] at h0
            simpa only [blockOf, Prod.mk.eta, Equiv.apply_symm_apply] using h0
          · exact hW_supp w hw p hpT⟩
        map_add' := fun u v => Subtype.ext (map_add emb u.1 v.1)
        map_smul' := fun r u => Subtype.ext (map_smul emb r u.1) }
    have hφ_inj : Function.Injective φ := fun a b h => by
      apply Subtype.ext
      have hval : emb a.1 = emb b.1 := congrArg Subtype.val h
      obtain ⟨w₁, hw₁, ha⟩ := (mem_suppBlocks.mp a.2).1
      obtain ⟨w₂, hw₂, hb⟩ := (mem_suppBlocks.mp b.2).1
      rw [← ha, ← hb] at hval ⊢
      rw [hemb_res w₁ hw₁, hemb_res w₂ hw₂] at hval
      rw [hval]
    calc Module.finrank (ZMod 2) (suppBlocks W' S)
        ≤ Module.finrank (ZMod 2) (flatSuppBlocks W S') :=
          LinearMap.finrank_le_finrank_of_injective hφ_inj
      _ ≤ k * #S' := hW_dim S' hS'_sub
      _ = k * #S := by rw [hS'_card]
  obtain ⟨Piv, hPiv_part, hPiv_inj⟩ := exists_pivotSet_of_dim_suppBlocks_le W' hW'_dim
  let pivCoord : ↑T → Finset (Fin m) := fun i =>
    Finset.univ.filter fun j : Fin m => (i, j) ∈ Piv
  have hpivCoord_card : ∀ i : ↑T, #(pivCoord i) ≤ k := by
    intro i
    have hbij : #(pivCoord i) = #(Piv.filter fun p => p.1 = i) := by
      refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).2, rfl⟩
      · intro j₁ _ j₂ _ h; exact congrArg Prod.snd h
      · intro p hp
        obtain ⟨hpP, hpi⟩ := mem_filter.mp hp
        refine ⟨p.2, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hpi.symm rfl⟩
        rwa [← hpi]
    rw [hbij]; exact hPiv_part i
  have hstif : ∀ i : ↑T, ∃ z : ((pivCoord i)ᶜ : Finset (Fin m)) → Bool,
      ∀ u : pivCoord i → Bool, restrictOutside g (pivCoord i) z u = y i :=
    fun i => hg (pivCoord i) (hpivCoord_card i) (y i)
  choose z hz using hstif
  let R : W →ₗ[ZMod 2] (↑Piv → ZMod 2) :=
    { toFun := fun w q => w.1 (finProdFinEquiv (q.1.1.1, q.1.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR_inj : Function.Injective R := by
    intro w₁ w₂ h
    have hsub : w₁.1 - w₂.1 ∈ W := Submodule.sub_mem _ w₁.2 w₂.2
    have hres0 : res (w₁.1 - w₂.1) = 0 := hPiv_inj _ ⟨w₁.1 - w₂.1, hsub, rfl⟩ fun p hp => by
      have hp' := congrFun h ⟨p, hp⟩
      simp only [R, LinearMap.coe_mk, AddHom.coe_mk] at hp'
      simp [res, hp']
    have heq := hres_inj (w₁.1 - w₂.1) hsub 0 (Submodule.zero_mem _) (by simpa using hres0)
    exact Subtype.ext (sub_eq_zero.mp heq)
  let fixBits : ↑T → Fin m → ZMod 2 := fun i j =>
    if hj : j ∈ pivCoord i then 0
    else bitStringEquivZMod2 m (patchString (pivCoord i) (fun _ => false) (z i)) j
  let cFix : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => ∑ i : ↑T, ∑ j : Fin m, w.1 (finProdFinEquiv (i.1, j)) * fixBits i j
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun a u => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
          RingHom.id_apply] }
  let target : LinearMap.range R →ₗ[ZMod 2] ZMod 2 :=
    (c - cFix).comp (LinearEquiv.ofInjective R hR_inj).symm.toLinearMap
  obtain ⟨extF, hextF⟩ := target.exists_extend
  let uPiv : ↑Piv → ZMod 2 := fun q => extF (Pi.single q 1)
  have huPiv_eq : ∀ w : W, ∑ q : ↑Piv, R w q * uPiv q = (c - cFix) w := by
    intro w
    have hRw : R w = ∑ q : ↑Piv, R w q • Pi.single q (1 : ZMod 2) := by
      ext q'
      simp [Finset.sum_apply, Pi.single_apply]
    have heval : extF (R w) = ∑ q : ↑Piv, R w q * uPiv q := by
      conv_lhs => rw [hRw]
      simp [map_sum, map_smul, uPiv]
    rw [← heval]
    have hcomp := congrFun (congrArg DFunLike.coe hextF) ⟨R w, w, rfl⟩
    have hsymm : (LinearEquiv.ofInjective R hR_inj).symm ⟨R w, w, rfl⟩ = w :=
      (LinearEquiv.ofInjective R hR_inj).symm_apply_apply w
    simpa [target, hsymm] using hcomp
  let x : ↑T → BitString m := fun i =>
    patchString (pivCoord i)
      (fun j => (bitStringEquivZMod2 1).symm (fun _ : Fin 1 =>
        uPiv ⟨(i, j.1), (mem_filter.mp j.2).2⟩) 0)
      (z i)
  refine ⟨x, fun i => by simpa [x, restrictOutside_apply] using hz i _, fun w => ?_⟩
  have hbit_eq : ∀ (i : ↑T) (j : Fin m),
      bitStringEquivZMod2 m (x i) j =
        (if hj : (i, j) ∈ Piv then uPiv ⟨(i, j), hj⟩ else 0) + fixBits i j := by
    intro i j
    by_cases hj : (i, j) ∈ Piv
    · have hjc : j ∈ pivCoord i := mem_filter.mpr ⟨mem_univ j, hj⟩
      simp only [hj, ↓reduceDIte, fixBits, hjc, add_zero, x]
      have hp := patchString_of_mem (S := pivCoord i)
        (y := fun j : pivCoord i => (bitStringEquivZMod2 1).symm
          (fun _ : Fin 1 => uPiv ⟨(i, j.1), (mem_filter.mp j.2).2⟩) 0)
        (c := z i) hjc
      have hsymm := congrFun ((bitStringEquivZMod2 1).apply_symm_apply
        (fun _ : Fin 1 => uPiv ⟨(i, j), hj⟩)) 0
      rw [bitStringEquivZMod2_apply, hp]
      simpa [bitStringEquivZMod2_apply] using hsymm
    · have hjc : j ∉ pivCoord i := fun h => hj (mem_filter.mp h).2
      simp only [hj, ↓reduceDIte, zero_add, fixBits, hjc, x]
      have hp1 := patchString_of_notMem (S := pivCoord i)
        (y := fun j : pivCoord i => (bitStringEquivZMod2 1).symm
          (fun _ : Fin 1 => uPiv ⟨(i, j.1), (mem_filter.mp j.2).2⟩) 0)
        (c := z i) hjc
      have hp2 := patchString_of_notMem (S := pivCoord i)
        (y := fun _ : pivCoord i => false) (c := z i) hjc
      simp [bitStringEquivZMod2_apply, hp1, hp2]
  have hsplit : ∑ i : ↑T, ∑ j : Fin m,
      w.1 (finProdFinEquiv (i.1, j)) * bitStringEquivZMod2 m (x i) j =
      (∑ q : ↑Piv, R w q * uPiv q) + cFix w := by
    simp_rw [hbit_eq, mul_add, sum_add_distrib]
    congr 1
    have hprod : (∑ i : ↑T, ∑ j : Fin m,
        w.1 (finProdFinEquiv (i.1, j)) *
          (if hp : (i, j) ∈ Piv then uPiv ⟨(i, j), hp⟩ else 0)) =
        ∑ p : ↑T × Fin m,
          w.1 (finProdFinEquiv (p.1.1, p.2)) *
            (if hp : p ∈ Piv then uPiv ⟨p, hp⟩ else 0) :=
      (Fintype.sum_prod_type fun p : ↑T × Fin m =>
        w.1 (finProdFinEquiv (p.1.1, p.2)) *
          if hp : p ∈ Piv then uPiv ⟨p, hp⟩ else 0).symm
    rw [hprod]
    have hfilt : ∑ p : ↑T × Fin m,
        w.1 (finProdFinEquiv (p.1.1, p.2)) * (if hp : p ∈ Piv then uPiv ⟨p, hp⟩ else 0) =
        ∑ p ∈ Piv,
          w.1 (finProdFinEquiv (p.1.1, p.2)) * (if hp : p ∈ Piv then uPiv ⟨p, hp⟩ else 0) := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun p : ↑T × Fin m => p ∈ Piv)]
      have h0 : ∑ p ∈ Finset.univ.filter (fun p : ↑T × Fin m => p ∉ Piv),
          w.1 (finProdFinEquiv (p.1.1, p.2)) * (if hp : p ∈ Piv then uPiv ⟨p, hp⟩ else 0) = 0 :=
        sum_eq_zero fun p hp => by simp [(mem_filter.mp hp).2]
      rw [h0, add_zero]
      refine Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
    rw [hfilt, ← Finset.sum_coe_sort Piv]
    refine sum_congr rfl fun q _ => by simp [R, q.2]
  rw [hsplit, huPiv_eq w]
  simp

end Papers.arxiv_2607_04850
