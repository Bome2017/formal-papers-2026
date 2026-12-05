module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.PseudoweightPositiveDuality

/-!
# Single-Level Pseudoweight Subgraphs of $k$-ary de Bruijn Digraphs

This module re-exports the single-level pseudoweight core (`PseudoweightSingleLevelCore`) and
positive Eulerian cases (`PseudoweightPositiveBasic`, `PseudoweightPositiveDuality`) from
Section 5 of Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences*
(`arXiv:2607.22350v4`), and provides necklace sets (`necklaceSet`) and block-tuple helpers
(`blockTuple3`, `blockTuple4`).

## Source correspondence

Corresponds to Definition 1.3 (`necklaceClass`, `necklaceSet`, `IsCyclicShiftOf`, realized via
Mathlib's `Cycle`), Definition 5.1, Lemma 2.1(ii), Lemma 5.3, and the positive Eulerian cases
(i)–(iv) of Theorem 5.4 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section PseudoWeightSingleLevelEulerian

/-- Definition 1.3 (Necklace): the cyclic-shift equivalence class `[a]` of a $k$-ary $n$-tuple
`a` within $B_k(n-1)$. -/
@[expose]
def necklaceSet {k n : ℕ} (a : KTuple k n) : Set (KTuple k n) :=
  { b | IsCyclicShiftOf a b }

lemma necklaceSet_def {k n : ℕ} (a : KTuple k n) :
    necklaceSet a = { b | IsCyclicShiftOf a b } :=
  rfl

@[simp]
lemma mem_necklaceSet {k n : ℕ} {a b : KTuple k n} :
    b ∈ necklaceSet a ↔ IsCyclicShiftOf a b :=
  .rfl

lemma mem_necklaceSet_iff_necklaceClass {k n : ℕ} {a b : KTuple k n} :
    b ∈ necklaceSet a ↔ necklaceClass b = necklaceClass a :=
  eq_comm

lemma isCyclicShiftOf_symm_coord_count {k n : ℕ} (hn : 1 ≤ n)
    {a b : KTuple k n} (h : IsCyclicShiftOf a b) (c : ZMod k) :
    (Finset.univ.filter fun i : Fin n ↦ coord a i = c).card =
      (Finset.univ.filter fun i : Fin n ↦ coord b i = c).card :=
  (h.coord_count hn (fun x ↦ x = c)).symm

lemma pseudoWeight_eq_iff_twoPseudoWeight_eq {k n : ℕ} (a : KTuple k n) (t : ℕ) :
    pseudoWeight a = (t : ℚ) / 2 ↔ twoPseudoWeight a = t := by
  have hq := two_mul_pseudoWeight a
  constructor
  · intro ha
    rw[ha] at hq
    ring_nf at hq
    exact_mod_cast hq.symm
  · intro ht
    rw[ht] at hq
    linarith

lemma exists_tuple_of_pseudoWeightSubgraph_isEulerian {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (r : ℚ) (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r)) :
    ∃ a : KTuple k n, pseudoWeight a = r := by
  obtain ⟨⟨v, u, huv | huv⟩, _, _⟩ := hEul
  · exact ⟨edgeTuple hn v u, le_antisymm huv.2.2 huv.2.1⟩
  · exact ⟨edgeTuple hn u v, le_antisymm huv.2.2 huv.2.1⟩

/-- Helper $k$-ary $n$-tuple with `s` copies of `x`, one copy of `y` at index `s`, and `z`
thereafter. -/
@[expose]
def blockTuple3 {k n : ℕ} (s : ℕ) (x y z : ZMod k) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if i.1 < s then x else if i.1 = s then y else z

lemma blockTuple3_def {k n : ℕ} (s : ℕ) (x y z : ZMod k) :
    blockTuple3 (n := n) s x y z =
      tupleOfFn fun i : Fin n ↦
        if i.1 < s then x else if i.1 = s then y else z :=
  rfl

lemma twoPseudoWeight_blockTuple3 {k n : ℕ} (s : ℕ) (hs : s < n) (x y z : ZMod k) :
    twoPseudoWeight (blockTuple3 (n := n) s x y z) =
      s * twoPseudoSymbolWeight k x + twoPseudoSymbolWeight k y +
        (n - s - 1) * twoPseudoSymbolWeight k z := by
  rw [twoPseudoWeight_def]
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < s
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s < i.1
  have hsplit : (Finset.univ : Finset (Fin n)) = A ∪ ({⟨s, hs⟩} ∪ B) := by
    ext i; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]; omega
  have hdisj1 : Disjoint A ({⟨s, hs⟩} ∪ B) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hdisj2 : Disjoint ({⟨s, hs⟩} : Finset (Fin n)) B := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [B, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2; omega
  have hcardA : A.card = s := by
    rw [← Finset.card_range s]
    exact Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (by simpa [A] using hi)) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        by simp [A, Finset.mem_range.mp hj], rfl⟩)
  have hcardB : B.card = n - s - 1 := by
    rw [← Finset.card_range (n - s - 1)]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - (s + 1)) ?_ ?_ ?_
    · intro i hi; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by have := i.2; omega)
    · intro i₁ hi₁ i₂ hi₂ h; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j + s + 1, by omega⟩, by simp [B]⟩
  have hsumA : ∑ i ∈ A, twoPseudoSymbolWeight k (coord (blockTuple3 (n := n) s x y z) i) =
      s * twoPseudoSymbolWeight k x := by
    have hc : ∀ i ∈ A, twoPseudoSymbolWeight k (coord (blockTuple3 (n := n) s x y z) i) =
        twoPseudoSymbolWeight k x := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [blockTuple3, hi]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hcardA, smul_eq_mul]
  have hsumB : ∑ i ∈ B, twoPseudoSymbolWeight k (coord (blockTuple3 (n := n) s x y z) i) =
      (n - s - 1) * twoPseudoSymbolWeight k z := by
    have hc : ∀ i ∈ B, twoPseudoSymbolWeight k (coord (blockTuple3 (n := n) s x y z) i) =
        twoPseudoSymbolWeight k z := fun i hi ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [blockTuple3, show ¬(i.1 < s) by omega, show i.1 ≠ s by omega]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hcardB, smul_eq_mul]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hsumA, hsumB]
  simp [blockTuple3]; ring

/-- Helper $k$-ary $n$-tuple with `s` copies of `x`, `y` at index `s`, `w` at index `s + 1`,
and `z` thereafter. -/
@[expose]
def blockTuple4 {k n : ℕ} (s : ℕ) (x y w z : ZMod k) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if i.1 < s then x else if i.1 = s then y else if i.1 = s + 1 then w else z

lemma blockTuple4_def {k n : ℕ} (s : ℕ) (x y w z : ZMod k) :
    blockTuple4 (n := n) s x y w z =
      tupleOfFn fun i : Fin n ↦
        if i.1 < s then x else if i.1 = s then y else if i.1 = s + 1 then w else z :=
  rfl

lemma twoPseudoWeight_blockTuple4 {k n : ℕ} (s : ℕ) (hs : s + 1 < n)
    (x y w z : ZMod k) :
    twoPseudoWeight (blockTuple4 (n := n) s x y w z) =
      s * twoPseudoSymbolWeight k x + twoPseudoSymbolWeight k y +
        twoPseudoSymbolWeight k w + (n - s - 2) * twoPseudoSymbolWeight k z := by
  rw [twoPseudoWeight_def]
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < s
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s + 1 < i.1
  have hsplit : (Finset.univ : Finset (Fin n)) =
      A ∪ ({⟨s, by omega⟩} ∪ ({⟨s + 1, hs⟩} ∪ B)) := by
    ext i; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]; omega
  have hdisj1 : Disjoint A ({⟨s, by omega⟩} ∪ ({⟨s + 1, hs⟩} ∪ B)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hdisj2 : Disjoint ({⟨s, by omega⟩} : Finset (Fin n)) ({⟨s + 1, hs⟩} ∪ B) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [B, Finset.mem_singleton, Fin.ext_iff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2; omega
  have hdisj3 : Disjoint ({⟨s + 1, hs⟩} : Finset (Fin n)) B :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [B, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2; omega
  have hcardA : A.card = s := by
    rw [← Finset.card_range s]
    exact Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (by simpa [A] using hi)) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        by simp [A, Finset.mem_range.mp hj], rfl⟩)
  have hcardB : B.card = n - s - 2 := by
    rw [← Finset.card_range (n - s - 2)]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - (s + 2)) ?_ ?_ ?_
    · intro i hi; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by have := i.2; omega)
    · intro i₁ hi₁ i₂ hi₂ h; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j + s + 2, by omega⟩, by simp [B]⟩
  have hsumA : ∑ i ∈ A, twoPseudoSymbolWeight k (coord (blockTuple4 (n := n) s x y w z) i) =
      s * twoPseudoSymbolWeight k x := by
    have hc : ∀ i ∈ A, twoPseudoSymbolWeight k (coord (blockTuple4 (n := n) s x y w z) i) =
        twoPseudoSymbolWeight k x := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [blockTuple4, hi]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hcardA, smul_eq_mul]
  have hsumB : ∑ i ∈ B, twoPseudoSymbolWeight k (coord (blockTuple4 (n := n) s x y w z) i) =
      (n - s - 2) * twoPseudoSymbolWeight k z := by
    have hc : ∀ i ∈ B, twoPseudoSymbolWeight k (coord (blockTuple4 (n := n) s x y w z) i) =
        twoPseudoSymbolWeight k z := fun i hi ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [blockTuple4, show ¬(i.1 < s) by omega, show i.1 ≠ s by omega,
        show i.1 ≠ s + 1 by omega]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hcardB, smul_eq_mul]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj3,
    Finset.sum_singleton, Finset.sum_singleton, hsumA, hsumB]
  simp [blockTuple4]; ring

lemma twoPseudoSymbolWeight_natCast {k : ℕ} (hk : 3 ≤ k) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m < k) :
    twoPseudoSymbolWeight k (m : ZMod k) = 2 * m := by
  have : NeZero k := ⟨by omega⟩
  have hnz : (m : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw[ZMod.val_natCast_of_lt hmk, ZMod.val_zero] at this; omega
  simp[twoPseudoSymbolWeight_def, hnz, ZMod.val_natCast_of_lt hmk]

lemma twoPseudoSymbolWeight_one {k : ℕ} (hk : 3 ≤ k) :
    twoPseudoSymbolWeight k (1 : ZMod k) = 2 := by
  simpa using twoPseudoSymbolWeight_natCast hk 1 (by omega) (by omega)

lemma twoPseudoSymbolWeight_two {k : ℕ} (hk : 3 ≤ k) :
    twoPseudoSymbolWeight k (2 : ZMod k) = 4 := by
  simpa using twoPseudoSymbolWeight_natCast hk 2 (by omega) (by omega)

end PseudoWeightSingleLevelEulerian

end Papers.arxiv_2607_22350
