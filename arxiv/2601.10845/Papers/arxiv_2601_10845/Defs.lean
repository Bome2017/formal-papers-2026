module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Core Definitions and Prime-Avoidance Utilities for $n$-Total Graphs

Core definitions and prime-avoidance lemmas for M. AbiHabib and A. Badawi,
*The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`).

## Main declarations

* `Papers.arxiv_2601_10845.nTotalGraph`, `nTotalGraph_def`, `nTotalGraph_adj`,
  `nTotalGraph_induce_adj`: the $n$-total graph `n-TG(R)` on `(R, D)`.
* `Papers.arxiv_2601_10845.minSpanSize`, `minSpanSize_def`, `minSpanSize_spec`,
  `minSpanSize_le`, `le_minSpanSize`: minimum cardinality of a finite subset of `D` spanning `⊤`.
* `Papers.arxiv_2601_10845.exists_mem_notMem_iUnion_of_pairwise_incomparable`,
  `exists_mem_iInter_notMem_of_pairwise_incomparable`,
  `iUnion_prime_eq_ideal_iff_exists_greatest`: finite prime-union avoidance lemmas.
-/

public section

namespace Papers.arxiv_2601_10845

section NTotalGraph

variable (R : Type*) [Monoid R] [AddCommMagma R] (D : Set R) (n : ℕ)

/-- The $n$-total graph `n-TG(R)` over `(R, D)`: two distinct elements `x, y : R` are adjacent
iff `x ^ n + y ^ n ∈ D`. -/
@[expose]
def nTotalGraph : SimpleGraph R where
  Adj x y := x ≠ y ∧ x ^ n + y ^ n ∈ D
  symm := ⟨fun x y ⟨hne, hmem⟩ ↦ ⟨hne.symm, add_comm (x ^ n) (y ^ n) ▸ hmem⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `nTotalGraph`. -/
theorem nTotalGraph_def (x y : R) :
    (nTotalGraph R D n).Adj x y = (x ≠ y ∧ x ^ n + y ^ n ∈ D) := rfl

/-- Logical characterization of adjacency in `nTotalGraph`. -/
@[simp, grind =]
theorem nTotalGraph_adj {x y : R} :
    (nTotalGraph R D n).Adj x y ↔ x ≠ y ∧ x ^ n + y ^ n ∈ D := Iff.rfl

/-- Decidability of adjacency in `nTotalGraph`. -/
instance instDecidableRelNTotalGraphAdj [DecidableEq R] [∀ x : R, Decidable (x ∈ D)] :
    DecidableRel (nTotalGraph R D n).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

variable {R D n}

/-- Adjacency in an induced subgraph of `nTotalGraph`. -/
theorem nTotalGraph_induce_adj {S : Set R} {x y : S} :
    ((nTotalGraph R D n).induce S).Adj x y ↔
      (x : R) ≠ (y : R) ∧ (x : R) ^ n + (y : R) ^ n ∈ D := by
  simp

end NTotalGraph

section SpanSize

/-- The minimum cardinality of a finite family of elements in `D` generating the unit ideal `⊤`
in `R`, defaulting to `0` when no such finite family exists. -/
@[expose]
noncomputable def minSpanSize (R : Type*) [CommRing R] (D : Set R) : ℕ :=
  sInf {m : ℕ | ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤}

/-- Definitional expansion of `minSpanSize`. -/
theorem minSpanSize_def (R : Type*) [CommRing R] (D : Set R) :
    minSpanSize R D =
      sInf {m : ℕ | ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤} :=
  rfl

/-- If some finite family of elements in `D` spans `⊤`, then `minSpanSize R D` is
attained by such a family. -/
theorem minSpanSize_spec {R : Type*} [CommRing R] {D : Set R}
    (h : ∃ m : ℕ, ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤) :
    ∃ x : Fin (minSpanSize R D) → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤ :=
  Nat.sInf_mem
    (s := {m : ℕ | ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤}) h

/-- Any finite family of elements in `D` spanning `⊤` gives an upper bound on
`minSpanSize R D`. -/
theorem minSpanSize_le {R : Type*} [CommRing R] {D : Set R} {m : ℕ} {x : Fin m → R}
    (hxD : ∀ r, x r ∈ D) (hxspan : Ideal.span (Set.range x) = ⊤) :
    minSpanSize R D ≤ m :=
  Nat.sInf_le ⟨x, hxD, hxspan⟩

/-- Lower-bound principle for `minSpanSize R D` when the defining set is nonempty. -/
theorem le_minSpanSize {R : Type*} [CommRing R] {D : Set R} {k : ℕ}
    (h : ∃ m : ℕ, ∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤)
    (hk : ∀ m : ℕ, (∃ x : Fin m → R, (∀ r, x r ∈ D) ∧ Ideal.span (Set.range x) = ⊤) → k ≤ m) :
    k ≤ minSpanSize R D :=
  le_csInf h hk

end SpanSize

section PrimeAvoidance

variable {R ι : Type*} [CommRing R]

/-- In a finite family of pairwise incomparable prime ideals, each ideal contains an element
outside the union of all the others. -/
theorem exists_mem_notMem_iUnion_of_pairwise_incomparable [Finite ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime) (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) (i₀ : ι) :
    ∃ x ∈ P i₀, ∀ j, j ≠ i₀ → x ∉ P j := by
  classical
  let s : Set ι := {j | j ≠ i₀}
  have hs : s.Finite := Set.toFinite s
  by_contra! hsub
  have hcover : (P i₀ : Set R) ⊆ ⋃ j ∈ s, (P j : Set R) := by
    intro x hx
    obtain ⟨j, hjne, hxj⟩ := hsub x hx
    exact Set.mem_biUnion hjne hxj
  obtain ⟨j, hjs, hle⟩ :=
    (Ideal.subset_union_prime_finite hs i₀ i₀ (fun i _ _ _ ↦ hP i)).mp hcover
  exact hincomp hjs.symm hle

/-- In a finite family of pairwise incomparable prime ideals, the intersection of all ideals other
than `P i₀` is not contained in `P i₀`. -/
theorem exists_mem_iInter_notMem_of_pairwise_incomparable [Finite ι]
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j)) (i₀ : ι) :
    ∃ y : R, (∀ j, j ≠ i₀ → y ∈ P j) ∧ y ∉ P i₀ := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.erase i₀
  have hprod : ∏ j ∈ s, P j ≤ ⨅ j ∈ s, P j := by
    rw [le_iInf₂_iff]
    intro j hj
    exact Ideal.prod_le_inf.trans (Finset.inf_le hj)
  by_contra! hmem
  have hle_i₀ : ∏ j ∈ s, P j ≤ P i₀ := by
    refine hprod.trans fun x hx ↦ ?_
    rw [Submodule.mem_iInf] at hx
    exact hmem x fun j hj ↦ by
      have := hx j
      rw [Submodule.mem_iInf] at this
      exact this (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  rw [(hP i₀).prod_le] at hle_i₀
  obtain ⟨j, hjs, hjle⟩ := hle_i₀
  exact hincomp (Finset.ne_of_mem_erase hjs) hjle

/-- A finite nonempty union of prime ideals equals an ideal iff the family has a greatest
element under inclusion. -/
theorem iUnion_prime_eq_ideal_iff_exists_greatest [Finite ι] [Nonempty ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime) :
    (∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R)) ↔ ∃ i₀ : ι, ∀ j, P j ≤ P i₀ := by
  constructor
  · rintro ⟨I, hI⟩
    have hsub : (I : Set R) ⊆ ⋃ i ∈ (Set.univ : Set ι), (P i : Set R) := by
      intro x hx
      rw [hI, Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      exact Set.mem_biUnion (Set.mem_univ i) hi
    obtain ⟨i₀, _, hi₀⟩ :=
      (Ideal.subset_union_prime_finite (Set.toFinite Set.univ) (Classical.arbitrary ι)
        (Classical.arbitrary ι) (fun i _ _ _ ↦ hP i)).mp hsub
    refine ⟨i₀, fun j x hx ↦ ?_⟩
    have hxI : x ∈ I := by
      rw [← SetLike.mem_coe, hI, Set.mem_iUnion]
      exact ⟨j, hx⟩
    exact hi₀ hxI
  · rintro ⟨i₀, hi₀⟩
    refine ⟨P i₀, Set.Subset.antisymm (fun x hx ↦ Set.mem_iUnion.mpr ⟨i₀, hx⟩) ?_⟩
    intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact hi₀ j hj

end PrimeAvoidance

end Papers.arxiv_2601_10845
