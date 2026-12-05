module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Sign

/-!
# Cut Maps, Formal Closures, and Endpoint Identities

This module formalizes the elementary combinatorics of cut maps, their spanning subdigraphs in
two-generator Cayley digraphs on `ZMod q`, their formal permutation closures, Hamiltonian cut
spectra, integer subset distance, endpoint divisor bounds, cut reflection symmetry, parity
constraints, degenerate distances, and the odd central cut spectrum.

## Main declarations

* `Papers.arxiv_2610_03763.natDist`, `Papers.arxiv_2610_03763.setDist`:
  integer/natural distance and least-absolute-difference distance between finite subsets of `ℕ`.
* `Papers.arxiv_2610_03763.cutMap`, `Papers.arxiv_2610_03763.cutDigraph`,
  `Papers.arxiv_2610_03763.cutDigraph_le_cayley`:
  partial cut map `R_{D,s}` and its spanning Cayley subdigraph on `ZMod q`.
* `Papers.arxiv_2610_03763.transPerm`, `Papers.arxiv_2610_03763.backwardCycle`,
  `Papers.arxiv_2610_03763.cutClosure`, `Papers.arxiv_2610_03763.cutSpectrum`,
  `Papers.arxiv_2610_03763.cutProfile`,
  `Papers.arxiv_2610_03763.mem_cutSpectrum_iff_orbitCount_eq_one`:
  formal permutation closure `Q_{D,s} = T_{D+1} * τ_s`, cycle count characterization of
  Hamiltonian cuts, and closed-component profile `j_D(s)`.
* `Papers.arxiv_2610_03763.min_cutSpectrum`, `Papers.arxiv_2610_03763.max_cutSpectrum`,
  `Papers.arxiv_2610_03763.cutSpectrum_neg_sub_one`,
  `Papers.arxiv_2610_03763.mod_two_eq_of_mem_cutSpectrum`,
  `Papers.arxiv_2610_03763.cutSpectrum_zero`, `Papers.arxiv_2610_03763.cutSpectrum_neg_one`,
  `Papers.arxiv_2610_03763.setDist_cutSpectrum_zero`,
  `Papers.arxiv_2610_03763.setDist_cutSpectrum_neg_one`,
  `Papers.arxiv_2610_03763.cutSpectrum_central`:
  endpoint divisors, cut-reflection symmetry, parity identity, degenerate cut spectra and
  distances, and the odd central cut spectrum.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{eq:cut}`: `cutMap`, `cutDigraph`, `cutDigraph_le_cayley`, `cutMap_injOn_ne_zero`,
  `image_cutMap_ne_zero`.
* `\label{eq:Q}`: `transPerm`, `backwardCycle`, `cutClosure`, `cutClosure_zero`,
  `cutMap_eq_some_cutClosure`.
* `\label{eq:cycle-test}`: `cutSpectrum`, `cutProfile`,
  `mem_cutSpectrum_iff_orbitCount_eq_one`, `cutProfile_eq_zero_iff`.
* `\label{lem:endpoints}`, `\label{eq:parity}`:
  `gcd_val_eq_gcd_intLift`, `nonempty_cutSpectrum`, `min_cutSpectrum`, `cutSpectrum_neg_sub_one`,
  `max_cutSpectrum`, `mod_two_eq_of_mem_cutSpectrum`, `cutSpectrum_zero`, `cutSpectrum_neg_one`.
* `\label{eq:degenerate-distance}`: `setDist_cutSpectrum_zero`, `setDist_cutSpectrum_neg_one`.
* Section 4.3 central spectrum: `cutSpectrum_central`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Subset Distance on Natural Numbers -/

section SubsetDistance

/-- Absolute difference `|a - b|` between natural numbers `a` and `b`. -/
def natDist (a b : ℕ) : ℕ := Int.natAbs ((a : ℤ) - (b : ℤ))

/-- Definitional unfolding of `natDist`. -/
lemma natDist_def (a b : ℕ) : natDist a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := rfl

/-- The distance from a natural number to itself is zero. -/
@[simp, grind =] theorem natDist_self (a : ℕ) : natDist a a = 0 := by
  simp [natDist]

/-- Symmetry of `natDist`. -/
theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  rw [natDist, natDist, ← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `natDist`. -/
theorem natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  simpa only [natDist, sub_add_sub_cancel] using
    Int.natAbs_add_le ((a : ℤ) - (b : ℤ)) ((b : ℤ) - (c : ℤ))

/-- `natDist a b = 0` if and only if `a = b`. -/
@[simp] theorem natDist_eq_zero_iff (a b : ℕ) : natDist a b = 0 ↔ a = b := by
  simp [natDist, sub_eq_zero]

/-- Explicit `max - min` formula for `natDist`. -/
theorem natDist_eq_max_sub_min (a b : ℕ) : natDist a b = max a b - min a b := by
  rw [natDist]; omega

/-- Formula for `natDist a b` when `a ≤ b`. -/
theorem natDist_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  rw [natDist]; omega

/-- Formula for `natDist a b` when `b ≤ a`. -/
theorem natDist_of_ge {a b : ℕ} (h : b ≤ a) : natDist a b = a - b := by
  rw [natDist]; omega

/-- Distance from `0` on the left is `b`. -/
@[simp] theorem natDist_zero_left (b : ℕ) : natDist 0 b = b := by
  rw [natDist_of_le (Nat.zero_le b), Nat.sub_zero]

/-- Distance from `0` on the right is `a`. -/
@[simp] theorem natDist_zero_right (a : ℕ) : natDist a 0 = a := by
  rw [natDist_of_ge (Nat.zero_le a), Nat.sub_zero]

/-- Reflection `n ↦ m - n` preserves `natDist` on `[0, m]`. -/
theorem natDist_sub_sub {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    natDist (m - a) (m - b) = natDist a b := by
  rw [natDist, natDist]; omega

/-- Least absolute difference `dist(A, B)` between two finite sets of natural numbers, defaulting
to `0` when either set is empty. -/
def setDist (A B : Finset ℕ) : ℕ :=
  if h : (A ×ˢ B).Nonempty then ((A ×ˢ B).image fun p ↦ natDist p.1 p.2).min' (h.image _) else 0

/-- Definitional unfolding of `setDist`. -/
lemma setDist_def (A B : Finset ℕ) :
    setDist A B =
      if h : (A ×ˢ B).Nonempty then ((A ×ˢ B).image fun p ↦ natDist p.1 p.2).min' (h.image _)
      else 0 := rfl

/-- Symmetry of `setDist`. -/
theorem setDist_comm (A B : Finset ℕ) : setDist A B = setDist B A := by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · have hAB : (A ×ˢ B).Nonempty := hA.product hB
    have hBA : (B ×ˢ A).Nonempty := hB.product hA
    simp only [setDist, hAB, hBA, ↓reduceDIte]
    have himg : (A ×ˢ B).image (fun p ↦ natDist p.1 p.2) =
        (B ×ˢ A).image (fun p ↦ natDist p.1 p.2) := by
      ext d
      simp only [mem_image, mem_product, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hd⟩ ↦ ⟨b, a, ⟨hb, ha⟩, (natDist_comm a b).symm.trans hd⟩,
        fun ⟨b, a, ⟨hb, ha⟩, hd⟩ ↦ ⟨a, b, ⟨ha, hb⟩, (natDist_comm b a).symm.trans hd⟩⟩
    congr 1
  · have h1 : ¬ (A ×ˢ B).Nonempty := fun ⟨p, hp⟩ ↦ hB ⟨p.2, (mem_product.mp hp).2⟩
    have h2 : ¬ (B ×ˢ A).Nonempty := fun ⟨p, hp⟩ ↦ hB ⟨p.1, (mem_product.mp hp).1⟩
    simp [setDist, h1, h2]
  · have h1 : ¬ (A ×ˢ B).Nonempty := fun ⟨p, hp⟩ ↦ hA ⟨p.1, (mem_product.mp hp).1⟩
    have h2 : ¬ (B ×ˢ A).Nonempty := fun ⟨p, hp⟩ ↦ hA ⟨p.2, (mem_product.mp hp).2⟩
    simp [setDist, h1, h2]
  · have h1 : ¬ (A ×ˢ B).Nonempty := fun ⟨p, hp⟩ ↦ hA ⟨p.1, (mem_product.mp hp).1⟩
    have h2 : ¬ (B ×ˢ A).Nonempty := fun ⟨p, hp⟩ ↦ hB ⟨p.1, (mem_product.mp hp).1⟩
    simp [setDist, h1, h2]

/-- For nonempty finite sets `A` and `B`, `setDist A B` is attained by some pair `a ∈ A`,
`b ∈ B`. -/
theorem exists_mem_natDist_eq_setDist {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, natDist a b = setDist A B := by
  have hAB : (A ×ˢ B).Nonempty := hA.product hB
  have hmem := min'_mem ((A ×ˢ B).image fun p ↦ natDist p.1 p.2) (hAB.image _)
  rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, hEq⟩
  rcases mem_product.mp hab with ⟨ha, hb⟩
  exact ⟨a, ha, b, hb, by simp [setDist, hAB, hEq]⟩

/-- For any `a ∈ A` and `b ∈ B`, `setDist A B ≤ natDist a b`. -/
theorem setDist_le_natDist {A B : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ natDist a b := by
  have hAB : (A ×ˢ B).Nonempty := ⟨(a, b), mem_product.mpr ⟨ha, hb⟩⟩
  simp only [setDist, hAB, ↓reduceDIte]
  exact min'_le _ _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)

/-- Lower bound characterization for `setDist A B` when `A` and `B` are nonempty. -/
theorem le_setDist_iff {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℕ} :
    d ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, d ≤ natDist a b := by
  refine ⟨fun hd a ha b hb ↦ hd.trans (setDist_le_natDist ha hb), fun h ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hEq⟩ := exists_mem_natDist_eq_setDist hA hB
  rw [← hEq]
  exact h a ha b hb

/-- Exact characterization of `setDist A B = d` when `A` and `B` are nonempty. -/
theorem setDist_eq_iff {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℕ} :
    setDist A B = d ↔
      (∀ a ∈ A, ∀ b ∈ B, d ≤ natDist a b) ∧ ∃ a ∈ A, ∃ b ∈ B, natDist a b = d := by
  constructor
  · rintro rfl
    exact ⟨fun a ha b hb ↦ setDist_le_natDist ha hb, exists_mem_natDist_eq_setDist hA hB⟩
  · rintro ⟨hle, a, ha, b, hb, hEq⟩
    exact le_antisymm (hEq ▸ setDist_le_natDist ha hb) ((le_setDist_iff hA hB).mpr hle)

/-- Two nonempty finite subsets of `ℕ` have distance zero if and only if they intersect. -/
theorem setDist_eq_zero_iff {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist A B = 0 ↔ (A ∩ B).Nonempty := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hEq⟩ := exists_mem_natDist_eq_setDist hA hB
    rw [h, natDist_eq_zero_iff] at hEq
    subst hEq
    exact ⟨a, mem_inter.mpr ⟨ha, hb⟩⟩
  · rintro ⟨a, ha⟩
    rcases mem_inter.mp ha with ⟨haA, haB⟩
    exact Nat.eq_zero_of_le_zero ((natDist_self a) ▸ setDist_le_natDist haA haB)

/-- Distance from a singleton `{a}` to a nonempty set `B`. -/
theorem setDist_singleton_left {a : ℕ} {B : Finset ℕ} (hB : B.Nonempty) :
    setDist {a} B = (B.image (natDist a)).min' (hB.image _) := by
  have h1B : ({a} ×ˢ B).Nonempty := (singleton_nonempty a).product hB
  simp only [setDist, h1B, ↓reduceDIte]
  congr 1
  ext d
  simp

/-- Distance from a nonempty set `A` to a singleton `{b}`. -/
theorem setDist_singleton_right {A : Finset ℕ} (hA : A.Nonempty) {b : ℕ} :
    setDist A {b} = (A.image fun a ↦ natDist a b).min' (hA.image _) := by
  rw [setDist_comm, setDist_singleton_left hA]
  congr 1
  ext d
  simp [natDist_comm]

/-- Distance between two singletons `{a}` and `{b}` equals `natDist a b`. -/
@[simp] theorem setDist_singleton_singleton (a b : ℕ) : setDist {a} {b} = natDist a b := by
  rw [setDist_singleton_left (singleton_nonempty b)]
  simp

/-- When `a` lies at or below every element of `B`, `setDist {a} B = B.min' hB - a`. -/
theorem setDist_singleton_left_of_forall_le {a : ℕ} {B : Finset ℕ} (hB : B.Nonempty)
    (hle : ∀ b ∈ B, a ≤ b) : setDist {a} B = B.min' hB - a := by
  refine (setDist_eq_iff (singleton_nonempty a) hB).mpr ⟨?_, a, mem_singleton_self a, B.min' hB,
    min'_mem B hB, natDist_of_le (hle _ (min'_mem B hB))⟩
  intro x hx b hb
  rw [mem_singleton.mp hx, natDist_of_le (hle b hb)]
  exact Nat.sub_le_sub_right (min'_le B b hb) a

/-- When every element of `A` lies at or below `b`, `setDist A {b} = b - A.max' hA`. -/
theorem setDist_singleton_right_of_forall_le {A : Finset ℕ} (hA : A.Nonempty) {b : ℕ}
    (hle : ∀ a ∈ A, a ≤ b) : setDist A {b} = b - A.max' hA := by
  refine (setDist_eq_iff hA (singleton_nonempty b)).mpr ⟨?_, A.max' hA, max'_mem A hA, b,
    mem_singleton_self b, natDist_of_le (hle _ (max'_mem A hA))⟩
  intro a ha y hy
  rw [mem_singleton.mp hy, natDist_of_le (hle a ha)]
  exact Nat.sub_le_sub_left (le_max' A a ha) b

/-- Monotonicity of `setDist` under nonempty subset inclusion. -/
theorem setDist_mono {A₁ A₂ B₁ B₂ : Finset ℕ} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : setDist A₂ B₂ ≤ setDist A₁ B₁ := by
  obtain ⟨a, ha, b, hb, hEq⟩ := exists_mem_natDist_eq_setDist hA₁ hB₁
  rw [← hEq]
  exact setDist_le_natDist (hA ha) (hB hb)

/-- Order-reversing reflection `n ↦ m - n` preserves `setDist` on subsets of `[0, m]`. -/
theorem setDist_image_sub {m : ℕ} {A B : Finset ℕ} (hA : ∀ a ∈ A, a ≤ m)
    (hB : ∀ b ∈ B, b ≤ m) :
    setDist (A.image fun a ↦ m - a) (B.image fun b ↦ m - b) = setDist A B := by
  by_cases hAe : A.Nonempty <;> by_cases hBe : B.Nonempty
  · have hAi : (A.image fun a ↦ m - a).Nonempty := hAe.image _
    have hBi : (B.image fun b ↦ m - b).Nonempty := hBe.image _
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, b, hb, hEq⟩ := exists_mem_natDist_eq_setDist hAe hBe
      rw [← hEq, ← natDist_sub_sub (hA a ha) (hB b hb)]
      exact setDist_le_natDist (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    · obtain ⟨a', ha', b', hb', hEq⟩ := exists_mem_natDist_eq_setDist hAi hBi
      rcases mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases mem_image.mp hb' with ⟨b, hb, rfl⟩
      rw [← hEq, natDist_sub_sub (hA a ha) (hB b hb)]
      exact setDist_le_natDist ha hb
  · rw [not_nonempty_iff_eq_empty.mp hBe]
    simp [setDist]
  · rw [not_nonempty_iff_eq_empty.mp hAe]
    simp [setDist]
  · rw [not_nonempty_iff_eq_empty.mp hAe]
    simp [setDist]

end SubsetDistance

/-! ### Section 2: Partial Cut Map and Spanning Cut Digraph -/

section CutMapAndDigraph

/-- The partial cut map `R_{D,s}` on `ZMod q`: undefined (`none`) at `0`, sending `z` with
`1 ≤ z.val < s` to `z + D`, and sending `z` with `s ≤ z.val < q` to `z + D + 1`. -/
def cutMap (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) (z : ZMod q) : Option (ZMod q) :=
  if z = 0 then none
  else if ((ZMod.finEquiv q).symm z : ℕ) < s then some (z + D)
  else some (z + D + 1)

/-- Definitional unfolding of `cutMap`. -/
lemma cutMap_def (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) (z : ZMod q) :
    cutMap q D s z =
      if z = 0 then none
      else if z.val < s then some (z + D)
      else some (z + D + 1) := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- At `0`, the partial cut map `cutMap` is undefined (`none`). -/
@[simp] theorem cutMap_zero (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutMap q D s 0 = none := by simp [cutMap_def]

/-- Evaluation of `cutMap` on a nonzero residue below the cut `s`. -/
theorem cutMap_of_ne_zero_of_val_lt {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} {z : ZMod q}
    (hz : z ≠ 0) (hs : z.val < s) : cutMap q D s z = some (z + D) := by
  simp [cutMap_def, hz, hs]

/-- Evaluation of `cutMap` on a nonzero residue at or above the cut `s`. -/
theorem cutMap_of_ne_zero_of_le_val {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} {z : ZMod q}
    (hz : z ≠ 0) (hs : s ≤ z.val) : cutMap q D s z = some (z + D + 1) := by
  simp [cutMap_def, hz, Nat.not_lt.mpr hs]

/-- The directed graph `cutDigraph q D s` on `ZMod q` whose arcs are `(z, w)` whenever
`cutMap q D s z = some w`. -/
def cutDigraph (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) : Digraph (ZMod q) where
  Adj z w := cutMap q D s z = some w

/-- Definitional unfolding of `cutDigraph`. -/
lemma cutDigraph_def (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutDigraph q D s = ⟨fun z w ↦ cutMap q D s z = some w⟩ := rfl

/-- Adjacency characterization for `cutDigraph`. -/
@[simp, grind =] theorem cutDigraph_adj {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    {z w : ZMod q} : (cutDigraph q D s).Adj z w ↔ cutMap q D s z = some w := .rfl

/-- Every arc `(z, w)` of `cutDigraph q D s` has additive difference `w - z` equal to `D` or
`D + 1`. -/
theorem cutDigraph_adj_sub {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} {z w : ZMod q}
    (h : (cutDigraph q D s).Adj z w) : w - z = D ∨ w - z = D + 1 := by
  rw [cutDigraph_adj, cutMap_def] at h
  split_ifs at h with hz hlt
  · left; have hw := Option.some.inj h; rw [← hw]; ring
  · right; have hw := Option.some.inj h; rw [← hw]; ring

/-- `cutDigraph q D s` embeds into the additive Cayley digraph on `ZMod q` with connection set
`{D, D + 1}`. -/
theorem cutDigraph_le_cayley (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    ∀ z w : ZMod q, (cutDigraph q D s).Adj z w →
      (Digraph.cayley (Multiplicative (ZMod q))
        {Multiplicative.ofAdd D, Multiplicative.ofAdd (D + 1)}).Adj
        (Multiplicative.ofAdd z) (Multiplicative.ofAdd w) := by
  intro z w h
  rw [Digraph.cayley_adj]
  have hsub : (Multiplicative.ofAdd z)⁻¹ * Multiplicative.ofAdd w =
      Multiplicative.ofAdd (w - z) := by
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  rw [hsub]
  rcases cutDigraph_adj_sub h with hD | hD1
  · left; rw [hD]
  · right; rw [hD1]; rfl

/-- The vertex `0` has outdegree zero in `cutDigraph q D s`. -/
@[simp] theorem outDegree_cutDigraph_zero (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    (cutDigraph q D s).outDegree 0 = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]
  intro w h
  rw [cutDigraph_adj, cutMap_zero] at h
  simp at h

/-- Every nonzero vertex has outdegree `1` in `cutDigraph q D s`. -/
theorem outDegree_cutDigraph_of_ne_zero {q : ℕ} [NeZero q] (D : ZMod q) (s : ℕ) {z : ZMod q}
    (hz : z ≠ 0) : (cutDigraph q D s).outDegree z = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  by_cases hlt : z.val < s
  · have hfilt : (univ.filter fun w : ZMod q ↦ (cutDigraph q D s).Adj z w) = {z + D} := by
      ext w
      simp [cutDigraph_adj, cutMap_of_ne_zero_of_val_lt hz hlt, eq_comm]
    rw [hfilt, card_singleton]
  · have hfilt : (univ.filter fun w : ZMod q ↦ (cutDigraph q D s).Adj z w) = {z + D + 1} := by
      ext w
      simp [cutDigraph_adj, cutMap_of_ne_zero_of_le_val hz (Nat.not_lt.mp hlt), eq_comm]
    rw [hfilt, card_singleton]

end CutMapAndDigraph

/-! ### Section 3: Formal Permutation Closure and Cycle Test -/

section ClosureAndCycleTest

/-- Right translation `z ↦ z + v` as a permutation of `ZMod q`. -/
def transPerm (q : ℕ) (v : ZMod q) : Equiv.Perm (ZMod q) := Equiv.addRight v

/-- Definitional unfolding of `transPerm`. -/
lemma transPerm_def (q : ℕ) (v : ZMod q) : transPerm q v = Equiv.addRight v := rfl

/-- Action of `transPerm q v`. -/
@[simp, grind =] theorem transPerm_apply (q : ℕ) (v z : ZMod q) :
    transPerm q v z = z + v := rfl

/-- Action of `(transPerm q v)⁻¹`. -/
@[simp] theorem transPerm_symm_apply (q : ℕ) (v z : ZMod q) :
    (transPerm q v)⁻¹ z = z - v := by
  change (Equiv.addRight v).symm z = z - v
  simp [sub_eq_add_neg]

private lemma val_sub_one_of_ne_zero {q : ℕ} [NeZero q] {z : ZMod q} (hz : z ≠ 0) :
    (z - 1).val = z.val - 1 := by
  have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero (fun h ↦ hz ((ZMod.val_eq_zero z).mp h))
  have hlt : z.val - 1 < q := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z)
  have hcast : ((z.val - 1 : ℕ) : ZMod q) = z - 1 := by
    rw [Nat.cast_sub hzpos, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma val_add_one_of_lt {q : ℕ} [NeZero q] {z : ZMod q} (hz : z.val + 1 < q) :
    (z + 1).val = z.val + 1 := by
  have hcast : ((z.val + 1 : ℕ) : ZMod q) = z + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt hz]

private lemma backwardCycle_left_inv {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (z : ZMod q) :
    (fun w : ZMod q ↦ if w.val < s - 1 then w + 1 else if w.val = s - 1 then 0 else w)
      (if z = 0 then ((s - 1 : ℕ) : ZMod q) else if z.val < s then z - 1 else z) = z := by
  split_ifs with hz hlt
  · subst hz
    have hltq : s - 1 < q := by omega
    have hval : (((s - 1 : ℕ) : ZMod q)).val = s - 1 := ZMod.val_natCast_of_lt hltq
    simp [hval]
  · have hval : (z - 1).val = z.val - 1 := val_sub_one_of_ne_zero hz
    have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero (fun h ↦ hz ((ZMod.val_eq_zero z).mp h))
    dsimp only
    split_ifs <;> first | omega | ring
  · have hle : s ≤ z.val := Nat.not_lt.mp hlt
    dsimp only
    split_ifs <;> first | omega | rfl

private lemma backwardCycle_right_inv {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (z : ZMod q) :
    (fun w : ZMod q ↦ if w = 0 then ((s - 1 : ℕ) : ZMod q) else if w.val < s then w - 1 else w)
      (if z.val < s - 1 then z + 1 else if z.val = s - 1 then 0 else z) = z := by
  split_ifs with hlt heq
  · have hltq : z.val + 1 < q := by omega
    have hval : (z + 1).val = z.val + 1 := val_add_one_of_lt hltq
    have hne : z + 1 ≠ 0 := fun h ↦ by
      have h0 : (z + 1).val = 0 := (ZMod.val_eq_zero _).mpr h
      omega
    dsimp only
    split_ifs <;> first | exact absurd ‹_› hne | omega | ring
  · simp [← heq]
  · have hle : s ≤ z.val := by omega
    have hne : z ≠ 0 := fun h ↦ by
      have h0 : z.val = 0 := (ZMod.val_eq_zero _).mpr h
      omega
    dsimp only
    split_ifs <;> first | exact absurd ‹_› hne | omega | rfl

/-- The backward `s`-cycle `τ_s = (s - 1, s - 2, ..., 1, 0)` on `ZMod q` (sending `0 ↦ s - 1`,
`z ↦ z - 1` for `1 ≤ z.val < s`, and fixing `z` with `s ≤ z.val`) when `1 ≤ s ≤ q`, and `1`
otherwise. -/
def backwardCycle (q : ℕ) [NeZero q] (s : ℕ) : Equiv.Perm (ZMod q) :=
  if h : 1 ≤ s ∧ s ≤ q then
    { toFun := fun z ↦
        if z = 0 then ((s - 1 : ℕ) : ZMod q) else if z.val < s then z - 1 else z
      invFun := fun z ↦
        if z.val < s - 1 then z + 1 else if z.val = s - 1 then 0 else z
      left_inv := by exact backwardCycle_left_inv h.1 h.2
      right_inv := by exact backwardCycle_right_inv h.1 h.2 }
  else 1

/-- Definitional unfolding of `backwardCycle` in range `1 ≤ s ≤ q`. -/
lemma backwardCycle_apply_of_mem {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q)
    (z : ZMod q) :
    backwardCycle q s z =
      if z = 0 then ((s - 1 : ℕ) : ZMod q)
      else if z.val < s then z - 1
      else z := by
  simp [backwardCycle, hs1, hsq]

/-- At `s = 1`, `backwardCycle q 1` is the identity permutation. -/
@[simp] theorem backwardCycle_one (q : ℕ) [NeZero q] : backwardCycle q 1 = 1 := by
  ext z
  have h1q : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [backwardCycle_apply_of_mem le_rfl h1q]
  split_ifs with hz hlt
  · simp [hz]
  · exfalso
    have : z.val ≠ 0 := fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
    omega
  · rfl

/-- Evaluation of `backwardCycle q s` at `0` for `1 ≤ s ≤ q`. -/
theorem backwardCycle_zero {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    backwardCycle q s 0 = ((s - 1 : ℕ) : ZMod q) := by
  simp [backwardCycle_apply_of_mem hs1 hsq]

/-- Evaluation of `backwardCycle q s` at a nonzero residue `< s`. -/
theorem backwardCycle_of_ne_zero_of_val_lt {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q)
    {z : ZMod q} (hz : z ≠ 0) (hlt : z.val < s) : backwardCycle q s z = z - 1 := by
  simp [backwardCycle_apply_of_mem hs1 hsq, hz, hlt]

/-- Evaluation of `backwardCycle q s` at a residue `≥ s`. -/
theorem backwardCycle_of_le_val {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q)
    {z : ZMod q} (hle : s ≤ z.val) : backwardCycle q s z = z := by
  have hz : z ≠ 0 := fun h ↦ by
    have h0 : z.val = 0 := (ZMod.val_eq_zero z).mpr h
    omega
  simp [backwardCycle_apply_of_mem hs1 hsq, hz, Nat.not_lt.mpr hle]

/-- Increasing `s` by `1` multiplies `backwardCycle q k` on the right by the transposition
`Equiv.swap 0 (k : ZMod q)`. -/
theorem backwardCycle_succ_eq_mul_swap {q : ℕ} [NeZero q] {k : ℕ} (hk1 : 1 ≤ k)
    (hkq : k + 1 ≤ q) :
    backwardCycle q (k + 1) = backwardCycle q k * Equiv.swap (0 : ZMod q) (k : ZMod q) := by
  ext z
  have hk_lt : k < q := by omega
  have hkq' : k ≤ q := hk_lt.le
  have hvalk : (k : ZMod q).val = k := ZMod.val_natCast_of_lt hk_lt
  have hk_ne : (k : ZMod q) ≠ 0 := fun h ↦ by
    have h0 : (k : ZMod q).val = 0 := (ZMod.val_eq_zero _).mpr h
    omega
  rw [Equiv.Perm.mul_apply]
  by_cases hz0 : z = 0
  · subst hz0
    rw [backwardCycle_zero (by omega) hkq, Equiv.swap_apply_left,
      backwardCycle_of_le_val hk1 hkq' (by rw [hvalk])]
    rfl
  · by_cases hzk : z = (k : ZMod q)
    · subst hzk
      rw [backwardCycle_of_ne_zero_of_val_lt (by omega) hkq hk_ne (by rw [hvalk]; omega),
        Equiv.swap_apply_right, backwardCycle_zero hk1 hkq', Nat.cast_sub hk1]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hz0 hzk]
      have hzval_ne : z.val ≠ k := fun h ↦ hzk (ZMod.val_injective q (by rw [h, hvalk]))
      by_cases hlt : z.val < k
      · rw [backwardCycle_of_ne_zero_of_val_lt (by omega) hkq hz0 (by omega),
          backwardCycle_of_ne_zero_of_val_lt hk1 hkq' hz0 hlt]
      · rw [backwardCycle_of_le_val (by omega) hkq (by omega),
          backwardCycle_of_le_val hk1 hkq' (by omega)]

/-- The number of orbits of `backwardCycle q s` on `ZMod q` is `q + 1 - s` for `1 ≤ s ≤ q`. -/
theorem orbitCount_backwardCycle {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    TauCeti.orbitCount (backwardCycle q s) = q + 1 - s := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [TauCeti.orbitCount_one, Nat.card_eq_fintype_card, ZMod.card]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkq : k ≤ q := by omega
      have ihk := ih hk1 hkq
      have hfix : backwardCycle q k (k : ZMod q) = (k : ZMod q) :=
        backwardCycle_of_le_val hk1 hkq (by rw [ZMod.val_natCast_of_lt (by omega)])
      have hne : (0 : ZMod q) ≠ (k : ZMod q) := fun h ↦ by
        have h0 : (k : ZMod q).val = 0 := (ZMod.val_eq_zero _).mpr h.symm
        rw [ZMod.val_natCast_of_lt (by omega)] at h0
        omega
      have hstep := TauCeti.orbitCount_mul_swap_add_one hfix hne
      rw [← backwardCycle_succ_eq_mul_swap hk1 hsq] at hstep
      omega

/-- The sign of `backwardCycle q s` is `(-1) ^ (s - 1)` for `1 ≤ s ≤ q`. -/
theorem sign_backwardCycle {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    Equiv.Perm.sign (backwardCycle q s) = (-1 : ℤˣ) ^ (s - 1) := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, orbitCount_backwardCycle hs1 hsq,
    ZMod.card]
  congr 1
  omega

/-- The formal permutation closure `Q_{D,s} = T_{D+1} * τ_s` of the partial cut map `R_{D,s}`. -/
def cutClosure (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) : Equiv.Perm (ZMod q) :=
  transPerm q (D + 1) * backwardCycle q s

/-- Definitional unfolding of `cutClosure`. -/
lemma cutClosure_def (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutClosure q D s = transPerm q (D + 1) * backwardCycle q s := rfl

/-- At `0`, `cutClosure q D s 0 = D + (s : ZMod q)` whenever `1 ≤ s ≤ q`. -/
theorem cutClosure_zero {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    cutClosure q D s 0 = D + (s : ZMod q) := by
  rw [cutClosure, Equiv.Perm.mul_apply, backwardCycle_zero hs1 hsq, transPerm_apply,
    Nat.cast_sub hs1, Nat.cast_one]
  ring

/-- On every nonzero vertex `z ≠ 0`, `cutMap q D s z = some (cutClosure q D s z)` for
`1 ≤ s ≤ q`. -/
theorem cutMap_eq_some_cutClosure {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s)
    (hsq : s ≤ q) {z : ZMod q} (hz : z ≠ 0) :
    cutMap q D s z = some (cutClosure q D s z) := by
  rw [cutClosure, Equiv.Perm.mul_apply, transPerm_apply]
  by_cases hlt : z.val < s
  · rw [cutMap_of_ne_zero_of_val_lt hz hlt, backwardCycle_of_ne_zero_of_val_lt hs1 hsq hz hlt]
    congr 1
    ring
  · have hle : s ≤ z.val := Nat.not_lt.mp hlt
    rw [cutMap_of_ne_zero_of_le_val hz hle, backwardCycle_of_le_val hs1 hsq hle]
    congr 1
    ring

/-- Increasing `s` by `1` multiplies `cutClosure q D k` on the right by
`Equiv.swap 0 (k : ZMod q)`. -/
theorem cutClosure_succ_eq_mul_swap {q : ℕ} [NeZero q] (D : ZMod q) {k : ℕ} (hk1 : 1 ≤ k)
    (hkq : k + 1 ≤ q) :
    cutClosure q D (k + 1) = cutClosure q D k * Equiv.swap (0 : ZMod q) (k : ZMod q) := by
  rw [cutClosure, backwardCycle_succ_eq_mul_swap hk1 hkq, ← mul_assoc, ← cutClosure]

/-- For `1 ≤ s ≤ q`, `cutMap q D s` is injective on `{z : ZMod q | z ≠ 0}`. -/
theorem cutMap_injOn_ne_zero {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s)
    (hsq : s ≤ q) : Set.InjOn (cutMap q D s) {z : ZMod q | z ≠ 0} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  rw [cutMap_eq_some_cutClosure D hs1 hsq hz₁, cutMap_eq_some_cutClosure D hs1 hsq hz₂] at hEq
  exact (cutClosure q D s).injective (Option.some.inj hEq)

/-- For `1 ≤ s ≤ q`, a vertex `w` has an incoming arc in `cutDigraph q D s` if and only if
`w ≠ D + (s : ZMod q)`. -/
theorem exists_adj_cutDigraph_iff {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s)
    (hsq : s ≤ q) (w : ZMod q) :
    (∃ z : ZMod q, (cutDigraph q D s).Adj z w) ↔ w ≠ D + (s : ZMod q) := by
  constructor
  · rintro ⟨z, hz⟩ hw
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [cutDigraph_adj, cutMap_zero] at hz
      simp at hz
    rw [cutDigraph_adj, cutMap_eq_some_cutClosure D hs1 hsq hz0] at hz
    have hEq := Option.some.inj hz
    rw [hw, ← cutClosure_zero D hs1 hsq] at hEq
    exact hz0 ((cutClosure q D s).injective hEq)
  · intro hw
    let z : ZMod q := (cutClosure q D s)⁻¹ w
    have hz0 : z ≠ 0 := by
      intro h0
      apply hw
      calc
        w = cutClosure q D s z := ((cutClosure q D s).apply_symm_apply w).symm
        _ = cutClosure q D s 0 := by rw [h0]
        _ = D + (s : ZMod q) := cutClosure_zero D hs1 hsq
    refine ⟨z, ?_⟩
    rw [cutDigraph_adj, cutMap_eq_some_cutClosure D hs1 hsq hz0]
    simp [z]

/-- For `1 ≤ s ≤ q`, `D + (s : ZMod q)` is the unique vertex of indegree `0` in
`cutDigraph q D s`. -/
theorem inDegree_cutDigraph_eq_zero_iff {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s)
    (hsq : s ≤ q) (w : ZMod q) :
    (cutDigraph q D s).inDegree w = 0 ↔ w = D + (s : ZMod q) := by
  rw [Digraph.inDegree_eq_zero_iff]
  simpa [not_exists] using (exists_adj_cutDigraph_iff D hs1 hsq w).not

/-- For `1 ≤ s ≤ q`, the image of `{z : ZMod q | z ≠ 0}` under `cutMap q D s` is
`some '' {w : ZMod q | w ≠ D + (s : ZMod q)}`. -/
theorem image_cutMap_ne_zero {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    cutMap q D s '' {z : ZMod q | z ≠ 0} = some '' {w : ZMod q | w ≠ D + (s : ZMod q)} := by
  ext o
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [cutMap_eq_some_cutClosure D hs1 hsq hz]
    refine ⟨cutClosure q D s z, ?_, rfl⟩
    intro hw
    rw [← cutClosure_zero D hs1 hsq] at hw
    exact hz ((cutClosure q D s).injective hw)
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ := (exists_adj_cutDigraph_iff D hs1 hsq w).mpr hw
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [cutDigraph_adj, cutMap_zero] at hz
      simp at hz
    exact ⟨z, hz0, hz⟩

/-- The Hamiltonian cut spectrum `Z_q(D)`: the set of `s ∈ {1, ..., q}` for which
`cutDigraph q D s` contains a directed Hamilton path. -/
noncomputable def cutSpectrum (q : ℕ) [NeZero q] (D : ZMod q) : Finset ℕ := by
  classical exact (Finset.Icc 1 q).filter fun s ↦ (cutDigraph q D s).HasDirectedHamiltonPath

/-- Definitional unfolding of `cutSpectrum`. -/
lemma cutSpectrum_def (q : ℕ) [NeZero q] (D : ZMod q) :
    cutSpectrum q D = by
      classical exact (Finset.Icc 1 q).filter fun s ↦ (cutDigraph q D s).HasDirectedHamiltonPath :=
  rfl

/-- The cycle profile `j_D(s) = cyc(Q_{D,s}) - 1`, counting the closed components of `R_{D,s}`. -/
noncomputable def cutProfile (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) : ℕ :=
  TauCeti.orbitCount (cutClosure q D s) - 1

/-- Definitional unfolding of `cutProfile`. -/
lemma cutProfile_def (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutProfile q D s = TauCeti.orbitCount (cutClosure q D s) - 1 := rfl

/-- Every permutation closure `cutClosure q D s` on `ZMod q` has at least one orbit. -/
theorem one_le_orbitCount_cutClosure (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    1 ≤ TauCeti.orbitCount (cutClosure q D s) :=
  (cutClosure q D s).orbitCount_pos

/-- `cutProfile q D s = 0` if and only if `cutClosure q D s` has a single orbit. -/
theorem cutProfile_eq_zero_iff (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutProfile q D s = 0 ↔ TauCeti.orbitCount (cutClosure q D s) = 1 := by
  have hpos := one_le_orbitCount_cutClosure q D s
  rw [cutProfile_def]
  omega

/-- For `1 ≤ s ≤ q`, `cutDigraph q D s` has a directed Hamilton path if and only if
`cutClosure q D s` is a single cycle (`orbitCount = 1`). -/
theorem hasDirectedHamiltonPath_cutDigraph_iff_orbitCount_eq_one {q : ℕ} [NeZero q]
    (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    (cutDigraph q D s).HasDirectedHamiltonPath ↔ TauCeti.orbitCount (cutClosure q D s) = 1 := by
  let Q := cutClosure q D s
  constructor
  · intro hham
    rw [Digraph.hasDirectedHamiltonPath_iff] at hham
    rcases hham with ⟨_, ψ, hψ⟩
    let φ : Fin q ≃ ZMod q := (finCongr (ZMod.card q)).symm.trans ψ
    have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hstep : ∀ (i : ℕ) (hi : i + 1 < q),
        φ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ 0 ∧
          Q (φ ⟨i, Nat.lt_of_succ_lt hi⟩) = φ ⟨i + 1, hi⟩ := by
      intro i hi
      have hadj : (cutDigraph q D s).Adj (φ ⟨i, Nat.lt_of_succ_lt hi⟩) (φ ⟨i + 1, hi⟩) := by
        simpa [φ] using hψ i (by simpa [ZMod.card] using hi)
      have hne : φ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ 0 := by
        intro h0
        rw [cutDigraph_adj, h0, cutMap_zero] at hadj
        simp at hadj
      rw [cutDigraph_adj, cutMap_eq_some_cutClosure D hs1 hsq hne] at hadj
      exact ⟨hne, Option.some.inj hadj⟩
    have hfirst : φ ⟨0, hqpos⟩ = Q 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := φ.surjective (Q 0)
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · apply hne
        have hk' : k = ⟨0, hqpos⟩ := Fin.ext hk0
        rw [hk'] at hk
        exact hk
      · have hk1 : k.val - 1 + 1 < q := by omega
        have hstepk := (hstep (k.val - 1) hk1).2
        have hidx : (⟨k.val - 1 + 1, hk1⟩ : Fin q) = k := Fin.ext (Nat.sub_add_cancel hkpos)
        rw [hidx, hk] at hstepk
        exact (hstep (k.val - 1) hk1).1 (Q.injective hstepk)
    have hiter : ∀ (i : ℕ) (hi : i < q), φ ⟨i, hi⟩ = (Q ^ (i + 1)) 0 := by
      intro i hi
      induction i with
      | zero =>
        rw [zero_add, pow_one]
        exact hfirst
      | succ i ih =>
        have hi' : i < q := Nat.lt_of_succ_lt hi
        rw [← (hstep i hi).2, ih hi', ← Equiv.Perm.mul_apply, ← pow_succ']
    refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    obtain ⟨ix, rfl⟩ := φ.surjective x
    obtain ⟨iy, rfl⟩ := φ.surjective y
    have h0x : Q.SameCycle 0 (φ ix) := by
      refine ⟨((ix.val + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, hiter ix.val ix.isLt]
    have h0y : Q.SameCycle 0 (φ iy) := by
      refine ⟨((iy.val + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, hiter iy.val iy.isLt]
    exact h0x.symm.trans h0y
  · intro horb
    have hall : ∀ x y : ZMod q, Q.SameCycle x y :=
      TauCeti.orbitCount_le_one_iff.mp horb.le
    have hper : Function.minimalPeriod Q 0 = q := by
      rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle Q (hall 0),
        Nat.card_eq_fintype_card, ZMod.card]
    let f : Fin q → ZMod q := fun i ↦ (Q ^ (i.val + 1)) 0
    have hinj : Function.Injective f := by
      intro i j hEq
      have hpow : Q^[i.val + 1] 0 = Q^[j.val + 1] 0 := by
        simpa [f, Equiv.Perm.coe_pow] using hEq
      have hpow' : Q (Q^[i.val] 0) = Q (Q^[j.val] 0) := by
        simpa [Function.iterate_succ_apply'] using hpow
      have hper_inj : Function.Injective (fun k : Fin q ↦ Q^[k.val] 0) := by
        intro a b hab
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
          (by rw [hper]; exact a.isLt) (by rw [hper]; exact b.isLt) hab)
      exact hper_inj (Q.injective hpow')
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩
    let ψ : Fin (Fintype.card (ZMod q)) ≃ ZMod q :=
      (finCongr (ZMod.card q)).trans (Equiv.ofBijective f hbij)
    rw [Digraph.hasDirectedHamiltonPath_iff]
    refine ⟨⟨0⟩, ψ, fun i hi ↦ ?_⟩
    have hiq : i + 1 < q := by simpa [ZMod.card] using hi
    have hne : ψ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ 0 := by
      intro h0
      have hiter0 : Q^[i + 1] 0 = 0 := by
        simpa [ψ, f, Equiv.Perm.coe_pow] using h0
      have hdvd : Function.minimalPeriod Q 0 ∣ (i + 1) :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hiter0
      rw [hper] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.succ_pos i) hdvd) (Nat.not_le_of_lt hiq)
    rw [cutDigraph_adj, cutMap_eq_some_cutClosure D hs1 hsq hne]
    congr 1
    change Q (f ⟨i, Nat.lt_of_succ_lt hiq⟩) = f ⟨i + 1, hiq⟩
    simp only [f, pow_succ', Equiv.Perm.mul_apply]

/-- Cycle-count membership test for `cutSpectrum q D`. -/
theorem mem_cutSpectrum_iff_orbitCount_eq_one {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} :
    s ∈ cutSpectrum q D ↔ s ∈ Finset.Icc 1 q ∧ TauCeti.orbitCount (cutClosure q D s) = 1 := by
  classical
  rw [cutSpectrum, mem_filter]
  refine and_congr_right fun hs ↦ ?_
  rw [mem_Icc] at hs
  exact hasDirectedHamiltonPath_cutDigraph_iff_orbitCount_eq_one D hs.1 hs.2

/-- Explicit bounds and cycle-count characterization of `s ∈ cutSpectrum q D`. -/
theorem mem_cutSpectrum_iff {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} :
    s ∈ cutSpectrum q D ↔ 1 ≤ s ∧ s ≤ q ∧ TauCeti.orbitCount (cutClosure q D s) = 1 := by
  rw [mem_cutSpectrum_iff_orbitCount_eq_one, mem_Icc, and_assoc]

/-- Zero-profile characterization of `s ∈ cutSpectrum q D`. -/
theorem mem_cutSpectrum_iff_cutProfile_eq_zero {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ} :
    s ∈ cutSpectrum q D ↔ 1 ≤ s ∧ s ≤ q ∧ cutProfile q D s = 0 := by
  rw [mem_cutSpectrum_iff, cutProfile_eq_zero_iff]

end ClosureAndCycleTest

/-! ### Section 4: Endpoint Divisors, Reflection, Parity, and Special Spectra -/

section EndpointIdentities

/-- For any integer lift `n : ℤ` of `D : ZMod q`, `Nat.gcd q D.val = Int.gcd (q : ℤ) n`. -/
theorem gcd_val_eq_gcd_intLift {q : ℕ} [NeZero q] (D : ZMod q) {n : ℤ}
    (hn : (n : ZMod q) = D) : Nat.gcd q D.val = Int.gcd (q : ℤ) n := by
  have hzero : ((n - (D.val : ℤ) : ℤ) : ZMod q) = 0 := by simp [hn]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hzero
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Int.dvd_gcd_iff]
    refine ⟨Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q D.val), ?_⟩
    have hq : ((Nat.gcd q D.val : ℕ) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q D.val)
    have hv : ((Nat.gcd q D.val : ℕ) : ℤ) ∣ (D.val : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q D.val)
    rw [show n = (D.val : ℤ) + (q : ℤ) * k by omega]
    exact dvd_add hv (dvd_mul_of_dvd_left hq k)
  · rw [Nat.dvd_gcd_iff]
    refine ⟨Int.ofNat_dvd.mp (Int.gcd_dvd_left (q : ℤ) n), Int.ofNat_dvd.mp ?_⟩
    rw [show (D.val : ℤ) = n - (q : ℤ) * k by omega]
    exact dvd_sub (Int.gcd_dvd_right (q : ℤ) n)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left (q : ℤ) n) k)

/-- Negating a residue in `ZMod q` preserves `Nat.gcd q ·.val`. -/
theorem gcd_neg_val {q : ℕ} [NeZero q] (D : ZMod q) :
    Nat.gcd q (-D).val = Nat.gcd q D.val := by
  rw [gcd_val_eq_gcd_intLift (-D) (n := -(D.val : ℤ)) (by simp), Int.gcd_neg]
  exact (gcd_val_eq_gcd_intLift D (n := (D.val : ℤ)) (by simp)).symm

private lemma transPerm_zpow_apply (q : ℕ) (v x : ZMod q) (k : ℤ) :
    ((transPerm q v) ^ k) x = x + (k : ZMod q) * v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, transPerm_apply, ih]
    push_cast; ring
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      transPerm_symm_apply, ih]
    push_cast; ring

/-- Two residues lie in the same cycle of `transPerm q v` iff they are congruent modulo
`Nat.gcd q v.val`. -/
theorem sameCycle_transPerm_iff {q : ℕ} [NeZero q] (v x y : ZMod q) :
    (transPerm q v).SameCycle x y ↔ x.val % Nat.gcd q v.val = y.val % Nat.gcd q v.val := by
  set d := Nat.gcd q v.val
  constructor
  · rintro ⟨k, hk⟩
    rw [transPerm_zpow_apply] at hk
    have hz : (((y.val : ℤ) - x.val - k * v.val : ℤ) : ZMod q) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val, ← hk]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
    have hdq : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q v.val)
    have hdv : (d : ℤ) ∣ (v.val : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q v.val)
    have hd_sub : (d : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) := by
      rw [show (y.val : ℤ) - x.val = (q : ℤ) * m + k * v.val by omega]
      exact dvd_add (dvd_mul_of_dvd_left hdq m) (dvd_mul_of_dvd_right hdv k)
    have hmod : (y.val : ℤ) % (d : ℤ) = (x.val : ℤ) % (d : ℤ) :=
      Int.ModEq.eq (Int.modEq_iff_dvd.mpr hd_sub).symm
    exact_mod_cast hmod.symm
  · intro hmod
    have hd_sub : (d : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hmod)
    obtain ⟨m, hm⟩ := hd_sub
    have hbez : (d : ℤ) = (q : ℤ) * Nat.gcdA q v.val + (v.val : ℤ) * Nat.gcdB q v.val := by
      simpa [d] using Nat.gcd_eq_gcd_ab q v.val
    refine ⟨m * Nat.gcdB q v.val, ?_⟩
    rw [transPerm_zpow_apply]
    have hmul : (y.val : ℤ) - x.val - (m * Nat.gcdB q v.val) * v.val =
        (q : ℤ) * (m * Nat.gcdA q v.val) := by
      calc
        (y.val : ℤ) - x.val - (m * Nat.gcdB q v.val) * v.val
            = (d : ℤ) * m - (m * Nat.gcdB q v.val) * v.val := by rw [hm]
        _ = m * ((q : ℤ) * Nat.gcdA q v.val + (v.val : ℤ) * Nat.gcdB q v.val) -
              (m * Nat.gcdB q v.val) * v.val := by rw [hbez]; ring
        _ = (q : ℤ) * (m * Nat.gcdA q v.val) := by ring
    have hz : (((y.val : ℤ) - x.val - (m * Nat.gcdB q v.val) * v.val : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ⟨m * Nat.gcdA q v.val, hmul⟩
    have hz' : y - x - ((m * Nat.gcdB q v.val : ℤ) : ZMod q) * v = 0 := by
      simpa using hz
    have hsub0 : x + ((m * Nat.gcdB q v.val : ℤ) : ZMod q) * v - y = 0 := by
      calc
        x + ((m * Nat.gcdB q v.val : ℤ) : ZMod q) * v - y
            = -(y - x - ((m * Nat.gcdB q v.val : ℤ) : ZMod q) * v) := by ring
        _ = 0 := by rw [hz', neg_zero]
    exact eq_of_sub_eq_zero hsub0

/-- The number of orbits of `transPerm q v` on `ZMod q` is `Nat.gcd q v.val`. -/
theorem orbitCount_transPerm {q : ℕ} [NeZero q] (v : ZMod q) :
    TauCeti.orbitCount (transPerm q v) = Nat.gcd q v.val := by
  set d := Nat.gcd q v.val
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left v.val hqpos
  have hdq : d ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q v.val)
  let e : Quotient (Equiv.Perm.SameCycle.setoid (transPerm q v)) ≃ Fin d :=
    Equiv.ofBijective
      (Quotient.lift (fun x : ZMod q ↦ ⟨x.val % d, Nat.mod_lt _ hdpos⟩)
        fun x y h ↦ Fin.ext ((sameCycle_transPerm_iff v x y).mp h))
      ⟨fun c₁ c₂ h ↦ Quotient.inductionOn₂ c₁ c₂ (fun x y hxy ↦
          Quotient.sound ((sameCycle_transPerm_iff v x y).mpr (congrArg Fin.val hxy))) h,
        fun r ↦ ⟨Quotient.mk _ (r.val : ZMod q), Fin.ext (by
          change (r.val : ZMod q).val % d = r.val
          rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le r.isLt hdq), Nat.mod_eq_of_lt r.isLt])⟩⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The sign of `transPerm q v` is `(-1) ^ (q - Nat.gcd q v.val)`. -/
theorem sign_transPerm {q : ℕ} [NeZero q] (v : ZMod q) :
    Equiv.Perm.sign (transPerm q v) = (-1 : ℤˣ) ^ (q - Nat.gcd q v.val) := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, orbitCount_transPerm, ZMod.card]

private lemma sameCycle_mul_swap_not_mem {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hnab : ¬ σ.SameCycle a b) :
    (∀ {x : α}, ¬ (σ.SameCycle x a ∨ σ.SameCycle x b) → ∀ k : ℤ,
      ((σ * Equiv.swap a b) ^ k) x = (σ ^ k) x ∧
        ¬ (σ.SameCycle ((σ ^ k) x) a ∨ σ.SameCycle ((σ ^ k) x) b)) ∧
    ((σ * Equiv.swap a b).SameCycle a b ∧
      ∀ {x : α}, (σ.SameCycle x a ∨ σ.SameCycle x b) → (σ * Equiv.swap a b).SameCycle x b) := by
  let τ := σ * Equiv.swap a b
  let P : α → Prop := fun x ↦ σ.SameCycle x a ∨ σ.SameCycle x b
  have hinv : ∀ {x : α}, ¬ P x → τ x = σ x ∧ τ⁻¹ x = σ⁻¹ x ∧ ¬ P (σ x) ∧ ¬ P (σ⁻¹ x) := by
    intro x hx
    have hxa : x ≠ a := fun h ↦ hx (.inl (h ▸ .refl σ x))
    have hxb : x ≠ b := fun h ↦ hx (.inr (h ▸ .refl σ x))
    have h_step : σ.SameCycle (σ x) x := ⟨-1, by simp⟩
    have h_back : σ.SameCycle (σ⁻¹ x) x := ⟨1, by simp⟩
    have hs : ¬ P (σ x) := fun h ↦ hx (h.imp (h_step.symm.trans) (h_step.symm.trans))
    have hsi : ¬ P (σ⁻¹ x) := fun h ↦ hx (h.imp (h_back.symm.trans) (h_back.symm.trans))
    have hsia : σ⁻¹ x ≠ a := fun h ↦ hsi (.inl (h ▸ .refl σ _))
    have hsib : σ⁻¹ x ≠ b := fun h ↦ hsi (.inr (h ▸ .refl σ _))
    refine ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb], ?_, hs, hsi⟩
    rw [show τ⁻¹ = Equiv.swap a b * σ⁻¹ by simp [τ, mul_inv_rev], Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hsia hsib]
  have hzpow : ∀ {x : α}, ¬ P x → ∀ k : ℤ, (τ ^ k) x = (σ ^ k) x ∧ ¬ P ((σ ^ k) x) := by
    intro x hx k
    induction k using Int.induction_on with
    | zero => simpa using hx
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
      exact ⟨(hinv ih.2).1, (hinv ih.2).2.2.1⟩
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
      exact ⟨(hinv ih.2).2.1, (hinv ih.2).2.2.2⟩
  have hmerge_side : ∀ (u v : α), ¬ σ.SameCycle u v →
      (∀ x, σ.SameCycle x u → (σ * Equiv.swap u v).SameCycle x v) ∧
      (σ * Equiv.swap u v).SameCycle u v := by
    intro u v huv
    let τ' := σ * Equiv.swap u v
    have hper : u ∈ Function.periodicPts σ := by
      refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
    set m := Function.minimalPeriod σ u
    have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hwalk : ∀ i : ℕ, 1 ≤ i → i ≤ m → (τ' ^ i) v = (σ ^ i) u := by
      intro i hi1 him
      induction i with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0; simp [τ']
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hjlt : j < m := by omega
          have hne_u : (σ ^ j) u ≠ u := by
            intro hEq
            have hpt : Function.IsPeriodicPt (σ : α → α) j u := by
              simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hEq
            have hdvd : m ∣ j := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hpt
            exact absurd (Nat.le_of_dvd hj1 hdvd) (Nat.not_le_of_lt hjlt)
          have hne_v : (σ ^ j) u ≠ v := fun hEq ↦ huv ⟨(j : ℤ), by simpa using hEq⟩
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih hj1 hjlt.le]
          change τ' ((σ ^ j) u) = σ ((σ ^ j) u)
          simp [τ', Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
    have hba : τ'.SameCycle v u := by
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast, hwalk m hmpos le_rfl, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    refine ⟨fun x hx ↦ ?_, hba.symm⟩
    obtain ⟨n, hn⟩ := hx.symm.exists_nat_pow_eq
    have hr : (σ ^ (n % m)) u = x := by
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := (σ : α → α)) (x := u) (n := n)
      rwa [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, hn] at hmod
    by_cases hr0 : n % m = 0
    · rw [hr0, pow_zero, Equiv.Perm.one_apply] at hr; rw [← hr]; exact hba.symm
    · refine ⟨-((n % m : ℕ) : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast, ← hr, ← hwalk (n % m) (Nat.pos_of_ne_zero hr0)
        (Nat.mod_lt _ hmpos).le]
      change ((τ' ^ (n % m))⁻¹) ((τ' ^ (n % m)) v) = v
      simp
  have h1 := hmerge_side a b hnab
  have h2 := hmerge_side b a (fun h ↦ hnab h.symm)
  refine ⟨hzpow, h1.2, fun {x} hx ↦ hx.elim (h1.1 x) fun hxb ↦ ?_⟩
  rw [Equiv.swap_comm] at h2
  exact (h2.1 x hxb).trans h1.2

private lemma sameCycle_mul_swap_iff_and_orbitCount {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hnab : ¬ σ.SameCycle a b) :
    (∀ u v : α, (σ * Equiv.swap a b).SameCycle u v ↔ σ.SameCycle u v ∨
      ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b))) ∧
    TauCeti.orbitCount (σ * Equiv.swap a b) + 1 = TauCeti.orbitCount σ := by
  have haux := sameCycle_mul_swap_not_mem hnab
  have hiff : ∀ u v : α, (σ * Equiv.swap a b).SameCycle u v ↔ σ.SameCycle u v ∨
      ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b)) := by
    intro u v
    constructor
    · rintro ⟨k, hk⟩
      by_cases hu : σ.SameCycle u a ∨ σ.SameCycle u b
      · right; refine ⟨hu, ?_⟩
        by_contra hv
        have hback := (haux.1 hv (-k)).2
        have hinv : ((σ * Equiv.swap a b) ^ (-k)) v = u := by
          rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Equiv.Perm.one_apply]
        rw [(haux.1 hv (-k)).1.symm, hinv] at hback
        exact hback hu
      · left; refine ⟨k, ?_⟩
        rw [← (haux.1 hu k).1, hk]
    · rintro (huv | ⟨hu, hv⟩)
      · by_cases hu : σ.SameCycle u a ∨ σ.SameCycle u b
        · have hv : σ.SameCycle v a ∨ σ.SameCycle v b := hu.imp huv.symm.trans huv.symm.trans
          exact (haux.2.2 hu).trans (haux.2.2 hv).symm
        · obtain ⟨k, rfl⟩ := huv; exact ⟨k, (haux.1 hu k).1⟩
      · exact (haux.2.2 hu).trans (haux.2.2 hv).symm
  refine ⟨hiff, TauCeti.orbitCount_add_one_of_merge (fun h ↦ (hiff _ _).mpr (.inl h))
    (fun h ↦ (hiff _ _).mp h) haux.2.1 hnab⟩

/-- For `1 ≤ s ≤ d₁ = Nat.gcd q (D + 1).val`, `cutClosure q D s` merges the first `s` cosets
of `transPerm q (D + 1)` into one cycle and leaves the remaining `d₁ - s` cosets intact. -/
theorem orbitCount_cutClosure_of_le {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s)
    (hsd : s ≤ Nat.gcd q (D + 1).val) :
    TauCeti.orbitCount (cutClosure q D s) = Nat.gcd q (D + 1).val + 1 - s ∧
    ∀ x y : ZMod q, (cutClosure q D s).SameCycle x y ↔
      (x.val % Nat.gcd q (D + 1).val < s ∧ y.val % Nat.gcd q (D + 1).val < s) ∨
      (s ≤ x.val % Nat.gcd q (D + 1).val ∧
        x.val % Nat.gcd q (D + 1).val = y.val % Nat.gcd q (D + 1).val) := by
  set d₁ := Nat.gcd q (D + 1).val
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdq : d₁ ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q (D + 1).val)
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨by simp [cutClosure, orbitCount_transPerm, d₁], fun x y ↦ ?_⟩
      rw [cutClosure, backwardCycle_one, mul_one, sameCycle_transPerm_iff]
      change x.val % d₁ = y.val % d₁ ↔ _
      omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨ih_cnt, ih_sc⟩ := ih hk1 (by omega)
      have hk_lt : k < d₁ := by omega
      have hkq1 : k + 1 ≤ q := hsd.trans hdq
      have hvalk : (k : ZMod q).val = k := ZMod.val_natCast_of_lt (lt_of_lt_of_le hk_lt hdq)
      have hnab : ¬ (cutClosure q D k).SameCycle 0 (k : ZMod q) := by
        rw [ih_sc, hvalk, ZMod.val_zero, Nat.zero_mod, Nat.mod_eq_of_lt hk_lt]
        omega
      obtain ⟨hiff, hcnt⟩ := sameCycle_mul_swap_iff_and_orbitCount hnab
      rw [← cutClosure_succ_eq_mul_swap D hk1 hkq1] at hiff hcnt
      refine ⟨?_, fun x y ↦ ?_⟩
      · have : TauCeti.orbitCount (cutClosure q D k) = d₁ + 1 - k := ih_cnt
        have hkd : k + 1 ≤ d₁ := hsd
        omega
      · simp only [hiff, ih_sc, hvalk, ZMod.val_zero, Nat.zero_mod, Nat.mod_eq_of_lt hk_lt]
        omega

/-- Every Hamiltonian cut spectrum `cutSpectrum q D` is nonempty, containing
`Nat.gcd q (D + 1).val`. -/
theorem nonempty_cutSpectrum (q : ℕ) [NeZero q] (D : ZMod q) :
    (cutSpectrum q D).Nonempty := by
  set d₁ := Nat.gcd q (D + 1).val
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
  have hdq : d₁ ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q (D + 1).val)
  exact ⟨d₁, mem_cutSpectrum_iff.mpr
    ⟨hd1, hdq, by rw [(orbitCount_cutClosure_of_le D hd1 le_rfl).1]; omega⟩⟩

/-- The minimum element of `cutSpectrum q D` is `Nat.gcd q (D + 1).val`. -/
theorem min_cutSpectrum (q : ℕ) [NeZero q] (D : ZMod q) :
    (cutSpectrum q D).min' (nonempty_cutSpectrum q D) = Nat.gcd q (D + 1).val := by
  set d₁ := Nat.gcd q (D + 1).val
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
  have hdq : d₁ ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q (D + 1).val)
  have hmem : d₁ ∈ cutSpectrum q D := mem_cutSpectrum_iff.mpr
    ⟨hd1, hdq, by rw [(orbitCount_cutClosure_of_le D hd1 le_rfl).1]; omega⟩
  refine le_antisymm (min'_le _ _ hmem) ?_
  by_contra hlt
  set s := (cutSpectrum q D).min' (nonempty_cutSpectrum q D)
  have hs_mem := min'_mem (cutSpectrum q D) (nonempty_cutSpectrum q D)
  obtain ⟨hs1, _, horb⟩ := mem_cutSpectrum_iff.mp hs_mem
  have hcnt := (orbitCount_cutClosure_of_le D hs1 (Nat.not_le.mp hlt).le).1
  omega

/-- Negation `z ↦ -z` is a digraph isomorphism from `cutDigraph q D s` to
`cutDigraph q (-D - 1) (q + 1 - s)` whenever `s ≤ q`. -/
def cutDigraphNegIso {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hsq : s ≤ q) :
    (cutDigraph q D s).Iso (cutDigraph q (-D - 1) (q + 1 - s)) where
  toFun z := -z
  invFun z := -z
  left_inv z := neg_neg z
  right_inv z := neg_neg z
  map_rel_iff' := by
    intro z w
    change (cutDigraph q (-D - 1) (q + 1 - s)).Adj (-z) (-w) ↔ (cutDigraph q D s).Adj z w
    simp only [cutDigraph_adj]
    by_cases hz : z = 0
    · subst hz; simp
    · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      have : NeZero z := ⟨hz⟩
      have hnz_val : (-z).val = q - z.val := ZMod.val_neg_of_ne_zero z
      have hz_lt : z.val < q := ZMod.val_lt z
      by_cases hlt : z.val < s
      · have hle : q + 1 - s ≤ (-z).val := by omega
        rw [cutMap_of_ne_zero_of_val_lt hz hlt, cutMap_of_ne_zero_of_le_val hnz hle]
        simp only [Option.some.injEq]
        exact ⟨fun h ↦ neg_inj.mp (by rw [← h]; ring),
          fun h ↦ by rw [← h]; ring⟩
      · have hlt' : (-z).val < q + 1 - s := by omega
        rw [cutMap_of_ne_zero_of_le_val hz (Nat.not_lt.mp hlt),
          cutMap_of_ne_zero_of_val_lt hnz hlt']
        simp only [Option.some.injEq]
        exact ⟨fun h ↦ neg_inj.mp (by rw [← h]; ring),
          fun h ↦ by rw [← h]; ring⟩

private lemma hasDirectedHamiltonPath_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : D.HasDirectedHamiltonPath) :
    E.HasDirectedHamiltonPath := by
  rw [Digraph.hasDirectedHamiltonPath_iff] at hD ⊢
  rcases hD with ⟨⟨v₀⟩, ψ, hψ⟩
  refine ⟨⟨φ v₀⟩, (finCongr (Fintype.card_congr φ.toEquiv).symm).trans (ψ.trans φ.toEquiv),
    fun i hi ↦ ?_⟩
  have hi' : i + 1 < Fintype.card V := by rwa [Fintype.card_congr φ.toEquiv]
  simpa [Equiv.trans_apply] using φ.map_rel_iff.mpr (hψ i hi')

/-- Cut-reflection membership identity: `s ∈ cutSpectrum q (-D - 1)` iff `1 ≤ s ≤ q` and
`q + 1 - s ∈ cutSpectrum q D`. -/
theorem mem_cutSpectrum_neg_sub_one_iff {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} :
    s ∈ cutSpectrum q (-D - 1) ↔ 1 ≤ s ∧ s ≤ q ∧ q + 1 - s ∈ cutSpectrum q D := by
  classical
  simp only [cutSpectrum, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hs1, hsq⟩, hham⟩
    refine ⟨hs1, hsq, ⟨by omega, by omega⟩, ?_⟩
    have hD' : (-(-D - 1) - 1 : ZMod q) = D := by ring
    simpa [hD'] using hasDirectedHamiltonPath_of_iso (cutDigraphNegIso (-D - 1) hsq) hham
  · rintro ⟨hs1, hsq, ⟨_, _⟩, hham⟩
    refine ⟨⟨hs1, hsq⟩, ?_⟩
    have hsq' : q + 1 - (q + 1 - s) = s := by omega
    simpa [hsq'] using hasDirectedHamiltonPath_of_iso
      (cutDigraphNegIso D (s := q + 1 - s) (by omega)) hham

/-- Cut-reflection identity: `cutSpectrum q (-D - 1) = (cutSpectrum q D).image (fun s ↦ q + 1 - s)`.
-/
theorem cutSpectrum_neg_sub_one (q : ℕ) [NeZero q] (D : ZMod q) :
    cutSpectrum q (-D - 1) = (cutSpectrum q D).image (fun s ↦ q + 1 - s) := by
  ext s
  rw [mem_cutSpectrum_neg_sub_one_iff, mem_image]
  constructor
  · rintro ⟨hs1, hsq, hmem⟩
    exact ⟨q + 1 - s, hmem, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht1, htq, _⟩ := mem_cutSpectrum_iff.mp ht
    refine ⟨by omega, by omega, ?_⟩
    simpa [show q + 1 - (q + 1 - t) = t by omega] using ht

/-- Cut-reflection preserves `setDist` between Hamiltonian cut spectra. -/
theorem setDist_cutSpectrum_neg_sub_one (q : ℕ) [NeZero q] (A C : ZMod q) :
    setDist (cutSpectrum q (-A - 1)) (cutSpectrum q (-C - 1)) =
      setDist (cutSpectrum q A) (cutSpectrum q C) := by
  rw [cutSpectrum_neg_sub_one q A, cutSpectrum_neg_sub_one q C]
  exact setDist_image_sub (fun s hs ↦ le_trans (mem_cutSpectrum_iff.mp hs).2.1 (Nat.le_succ q))
    (fun s hs ↦ le_trans (mem_cutSpectrum_iff.mp hs).2.1 (Nat.le_succ q))

/-- The maximum element of `cutSpectrum q D` is `q + 1 - Nat.gcd q D.val`. -/
theorem max_cutSpectrum (q : ℕ) [NeZero q] (D : ZMod q) :
    (cutSpectrum q D).max' (nonempty_cutSpectrum q D) = q + 1 - Nat.gcd q D.val := by
  have hD' : -(-D - 1) - 1 = D := by ring
  have hspec : cutSpectrum q D = (cutSpectrum q (-D - 1)).image (fun s ↦ q + 1 - s) := by
    rw [← cutSpectrum_neg_sub_one q (-D - 1), hD']
  have hmin : (cutSpectrum q (-D - 1)).min' (nonempty_cutSpectrum q (-D - 1)) =
      Nat.gcd q D.val := by
    rw [min_cutSpectrum, show (-D - 1 + 1 : ZMod q) = -D by ring, gcd_neg_val]
  have hmem : q + 1 - Nat.gcd q D.val ∈ cutSpectrum q D := by
    rw [hspec, mem_image]
    exact ⟨Nat.gcd q D.val, hmin ▸ min'_mem _ _, rfl⟩
  refine le_antisymm (max'_le _ _ _ fun s hs ↦ ?_) (le_max' _ _ hmem)
  rw [hspec, mem_image] at hs
  rcases hs with ⟨t, ht, rfl⟩
  have htle : Nat.gcd q D.val ≤ t := hmin ▸ min'_le _ t ht
  exact Nat.sub_le_sub_left htle (q + 1)

/-- Parity identity: every `s ∈ cutSpectrum q D` has the same parity as `Nat.gcd q (D + 1).val`.
-/
theorem mod_two_eq_of_mem_cutSpectrum {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) : s % 2 = Nat.gcd q (D + 1).val % 2 := by
  obtain ⟨hs1, hsq, horb⟩ := mem_cutSpectrum_iff.mp hs
  set d₁ := Nat.gcd q (D + 1).val
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
  have hdq : d₁ ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q (D + 1).val)
  have hsign_cls : Equiv.Perm.sign (cutClosure q D s) = (-1 : ℤˣ) ^ (q - 1) := by
    rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, horb, ZMod.card]
  have hsign_prod : Equiv.Perm.sign (cutClosure q D s) =
      (-1 : ℤˣ) ^ (q - d₁) * (-1 : ℤˣ) ^ (s - 1) := by
    rw [cutClosure, map_mul, sign_transPerm, sign_backwardCycle hs1 hsq]
  rw [← pow_add, hsign_cls] at hsign_prod
  have hz : (-1 : ℤ) ^ (q - 1) = (-1 : ℤ) ^ ((q - d₁) + (s - 1)) := by
    simpa using congrArg Units.val hsign_prod
  have hpow2 : ∀ n : ℕ, (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := fun n ↦ by
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  rw [hpow2, hpow2] at hz
  have hmod : (q - 1) % 2 = ((q - d₁) + (s - 1)) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (q - 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one ((q - d₁) + (s - 1)) with h2 | h2 <;>
      simp_all
  omega

/-- Parity identity in sum form: `Even (s + Nat.gcd q (D + 1).val)` for every
`s ∈ cutSpectrum q D`. -/
theorem even_add_gcd_of_mem_cutSpectrum {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) : Even (s + Nat.gcd q (D + 1).val) := by
  have h := mod_two_eq_of_mem_cutSpectrum hs
  rw [Nat.even_iff]
  omega

/-- The degenerate cut spectrum at `D = 0` is `{1}`. -/
@[simp] theorem cutSpectrum_zero (q : ℕ) [NeZero q] : cutSpectrum q 0 = {1} := by
  ext s
  constructor
  · intro hs
    have hmin : 1 ≤ s := by
      have h := min'_le (cutSpectrum q 0) s hs
      rw [min_cutSpectrum, zero_add, ZMod.val_one_eq_one_mod] at h
      have hgcd : Nat.gcd q (1 % q) = 1 := by
        rcases eq_or_ne q 1 with rfl | hq1
        · decide
        · rw [Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩),
            Nat.gcd_one_right]
      omega
    have hmax : s ≤ 1 := by
      have h := le_max' (cutSpectrum q 0) s hs
      rw [max_cutSpectrum, ZMod.val_zero, Nat.gcd_zero_right] at h
      omega
    rw [mem_singleton]
    omega
  · intro hs
    rw [mem_singleton.mp hs]
    have hmem := min'_mem (cutSpectrum q 0) (nonempty_cutSpectrum q 0)
    rw [min_cutSpectrum, zero_add, ZMod.val_one_eq_one_mod] at hmem
    rcases eq_or_ne q 1 with rfl | hq1
    · simpa using hmem
    · rwa [Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩),
        Nat.gcd_one_right] at hmem

/-- The degenerate cut spectrum at `D = -1` is `{q}`. -/
@[simp] theorem cutSpectrum_neg_one (q : ℕ) [NeZero q] : cutSpectrum q (-1) = {q} := by
  ext s
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hgcd : Nat.gcd q (-1 : ZMod q).val = 1 := by
    rw [gcd_neg_val, ZMod.val_one_eq_one_mod]
    rcases eq_or_ne q 1 with rfl | hq1
    · decide
    · rw [Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩),
        Nat.gcd_one_right]
  constructor
  · intro hs
    have hmin : q ≤ s := by
      have h := min'_le (cutSpectrum q (-1)) s hs
      rw [min_cutSpectrum, neg_add_cancel, ZMod.val_zero, Nat.gcd_zero_right] at h
      exact h
    have hmax : s ≤ q := by
      have h := le_max' (cutSpectrum q (-1)) s hs
      rw [max_cutSpectrum, hgcd] at h
      omega
    rw [mem_singleton]
    omega
  · intro hs
    rw [mem_singleton.mp hs]
    have hmem := min'_mem (cutSpectrum q (-1)) (nonempty_cutSpectrum q (-1))
    rwa [min_cutSpectrum, neg_add_cancel, ZMod.val_zero, Nat.gcd_zero_right] at hmem

/-- Degenerate distance formula at `D = 0`: `setDist (cutSpectrum q 0) (cutSpectrum q D) =
Nat.gcd q (D + 1).val - 1`. -/
theorem setDist_cutSpectrum_zero (q : ℕ) [NeZero q] (D : ZMod q) :
    setDist (cutSpectrum q 0) (cutSpectrum q D) = Nat.gcd q (D + 1).val - 1 := by
  rw [cutSpectrum_zero, setDist_singleton_left_of_forall_le (nonempty_cutSpectrum q D)
    fun s hs ↦ (mem_cutSpectrum_iff.mp hs).1, min_cutSpectrum]

/-- Degenerate distance formula at `D = -1`: `setDist (cutSpectrum q (-1)) (cutSpectrum q D) =
Nat.gcd q D.val - 1`. -/
theorem setDist_cutSpectrum_neg_one (q : ℕ) [NeZero q] (D : ZMod q) :
    setDist (cutSpectrum q (-1)) (cutSpectrum q D) = Nat.gcd q D.val - 1 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left D.val hqpos
  have hdq : Nat.gcd q D.val ≤ q := Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q D.val)
  rw [cutSpectrum_neg_one, setDist_comm, setDist_singleton_right_of_forall_le
    (nonempty_cutSpectrum q D) fun s hs ↦ (mem_cutSpectrum_iff.mp hs).2.1, max_cutSpectrum]
  omega

/-- For odd `q ≥ 3` and the central coefficient `c = ((q - 1) / 2 : ℕ) : ZMod q`, the cut
spectrum is `cutSpectrum q c = {1, q}`. -/
theorem cutSpectrum_central {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : Odd q) :
    cutSpectrum q (((q - 1) / 2 : ℕ) : ZMod q) = {1, q} := by
  set c : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)
  have hq2 : q = 2 * ((q - 1) / 2) + 1 := by
    obtain ⟨m, rfl⟩ := hqodd; omega
  have hc_rel : 2 * c + 1 = 0 := by
    have hcast : ((2 * ((q - 1) / 2) + 1 : ℕ) : ZMod q) = 0 := by
      rw [← hq2, ZMod.natCast_self]
    simpa [c, Nat.cast_add, Nat.cast_mul] using hcast
  have hneg_c : -c - 1 = c := by
    calc
      -c - 1 = (2 * c + 1) + (-c - 1) := by rw [hc_rel, zero_add]
      _ = c := by ring
  have hgcd_c : Nat.gcd q c.val = 1 := by
    have hcval : c.val = (q - 1) / 2 := ZMod.val_natCast_of_lt (by omega)
    rw [hcval]
    have hdvd : Nat.gcd q ((q - 1) / 2) ∣ 1 := by
      have hq' := Nat.gcd_dvd_left q ((q - 1) / 2)
      have hc' := Nat.gcd_dvd_right q ((q - 1) / 2)
      nth_rw 3 [hq2] at hq'
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hc' 2)).mp hq'
    exact Nat.dvd_one.mp hdvd
  have hgcd_c1 : Nat.gcd q (c + 1).val = 1 := by
    have hc1 : c + 1 = -c := by
      calc
        c + 1 = (c + 1) - (2 * c + 1) := by rw [hc_rel, sub_zero]
        _ = -c := by ring
    rw [hc1, gcd_neg_val, hgcd_c]
  have hmem1 : 1 ∈ cutSpectrum q c := by
    have h := min'_mem (cutSpectrum q c) (nonempty_cutSpectrum q c)
    rwa [min_cutSpectrum, hgcd_c1] at h
  have hmemq : q ∈ cutSpectrum q c := by
    have h := max'_mem (cutSpectrum q c) (nonempty_cutSpectrum q c)
    rw [max_cutSpectrum, hgcd_c] at h
    simpa using h
  have hno_mid : ∀ s : ℕ, 1 < s → s ≤ (q + 1) / 2 → s ∉ cutSpectrum q c := by
    intro s hs1 hshalf hs
    obtain ⟨_, hsq, horb⟩ := mem_cutSpectrum_iff.mp hs
    let Q := cutClosure q c s
    let z₁ : ZMod q := ((s - 1 : ℕ) : ZMod q)
    have hz1_val : z₁.val = s - 1 := ZMod.val_natCast_of_lt (by omega)
    have hz1_ne : z₁ ≠ 0 := fun h ↦ by
      have : z₁.val = 0 := (ZMod.val_eq_zero _).mpr h
      omega
    have hz1_lt : z₁.val < s := by omega
    have hz2_lt : (s - 1) + (q - 1) / 2 < q := by omega
    have hz2_ge : s ≤ (s - 1) + (q - 1) / 2 := by omega
    have hz2_val : (z₁ + c).val = (s - 1) + (q - 1) / 2 := by
      have hcast : (((s - 1) + (q - 1) / 2 : ℕ) : ZMod q) = z₁ + c := by
        simp [z₁, c]
      rw [← hcast, ZMod.val_natCast_of_lt hz2_lt]
    have hz2_ne : z₁ + c ≠ 0 := fun h ↦ by
      have : (z₁ + c).val = 0 := (ZMod.val_eq_zero _).mpr h
      omega
    have hQ1 : Q z₁ = z₁ + c := by
      apply Option.some.inj
      rw [← cutMap_eq_some_cutClosure c (by omega) hsq hz1_ne,
        cutMap_of_ne_zero_of_val_lt hz1_ne hz1_lt]
    have hQ2 : Q (z₁ + c) = z₁ := by
      have hmap := cutMap_eq_some_cutClosure c (by omega) hsq hz2_ne
      rw [cutMap_of_ne_zero_of_le_val hz2_ne (by omega)] at hmap
      have hsum : (z₁ + c) + c + 1 = z₁ := by
        calc
          (z₁ + c) + c + 1 = z₁ + (2 * c + 1) := by ring
          _ = z₁ := by rw [hc_rel, add_zero]
      rw [hsum] at hmap
      exact (Option.some.inj hmap).symm
    have hpow : ∀ k : ℤ, (Q ^ k) z₁ = z₁ ∨ (Q ^ k) z₁ = z₁ + c := by
      intro k
      induction k using Int.induction_on with
      | zero => left; simp
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h, hQ1]
        · left; rw [h, hQ2]
      | pred m ih =>
        have hQi1 : Q⁻¹ z₁ = z₁ + c := by apply Q.injective; simp [hQ2]
        have hQi2 : Q⁻¹ (z₁ + c) = z₁ := by apply Q.injective; simp [hQ1]
        rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h, hQi1]
        · left; rw [h, hQi2]
    have hsc : Q.SameCycle z₁ 0 := TauCeti.orbitCount_le_one_iff.mp horb.le z₁ 0
    rcases hsc with ⟨k, hk⟩
    rcases hpow k with h | h <;> rw [h] at hk
    · exact hz1_ne hk
    · exact hz2_ne hk
  ext s
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hs
    obtain ⟨hs1, hsq, _⟩ := mem_cutSpectrum_iff.mp hs
    by_contra hne
    push Not at hne
    by_cases hle : s ≤ (q + 1) / 2
    · exact hno_mid s (by omega) hle hs
    · have hs' : q + 1 - s ∈ cutSpectrum q c := by
        rw [← hneg_c, mem_cutSpectrum_neg_sub_one_iff]
        refine ⟨by omega, by omega, ?_⟩
        simpa [show q + 1 - (q + 1 - s) = s by omega] using hs
      exact hno_mid (q + 1 - s) (by omega) (by omega) hs'
  · rintro (rfl | rfl) <;> assumption

end EndpointIdentities

end Papers.arxiv_2610_03763
