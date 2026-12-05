module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "Cantor's Powerset Theorem,
   Graph-Theoretically", arXiv:2602.13663 (v2), https://arxiv.org/abs/2602.13663, DOI:
   https://doi.org/10.1080/00255572.2026.2648570. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13663.Defs
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.SymmDiff
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Order

/-!
# Cantor's Powerset Theorem, Graph-Theoretically

This module (in `namespace Papers.arxiv_2602_13663`) formalizes all theorems, proofs, inclusion
identities, and corollaries of Saeed Salehi, "Cantor's Powerset Theorem, Graph-Theoretically"
(`arXiv:2602.13663v2`).

## Main declarations

- **Pigeonhole and cardinality proofs** (`card_range_outNeighborSet_le`,
  `exists_set_ne_outNeighborSet_of_finite`, `mk_range_outNeighborSet_lt_mk_set`,
  `exists_set_ne_outNeighborSet`): non-surjectivity of `D.outNeighborSet : V → Set V` via
  finite counting ($n < 2^n$) and general cardinalities ($|V| < 2^{|V|}$).
- **Cantor's diagonal argument** (`mem_symmDiff_outNeighborSet_antiDiag`,
  `antiDiag_ne_outNeighborSet`): symmetric-difference separation proving $\mathcal{D} \neq
  \mathsf{Out}(v)$ for every vertex $v$.
- **Generalized non-outgoing proofs** (`antiDiagNat_subset_outNeighborSet_imp`,
  `antiDiagNat_ne_outNeighborSet`, `antiDiagInf_subset_outNeighborSet_imp`,
  `antiDiagInf_ne_outNeighborSet`, `antiDiagSet_subset_outNeighborSet_imp`,
  `antiDiagSet_ne_outNeighborSet`): proofs that $\mathcal{D}_x \subseteq \mathsf{Out}(v) \implies
  \mathsf{Out}(v) \not\subseteq \mathcal{D}_x$, and hence $\mathcal{D}_x \neq \mathsf{Out}(v)$,
  for $x \in \{n, \infty, S\}$ ($S \neq \emptyset$).
- **Inclusion and intersection laws** (`antiDiagInf_subset_antiDiagNat`,
  `antiDiagNat_subset_antiDiag`, `antiDiagSet_eq_biInter`, `antiDiagSet_singleton`): proofs of
  $\mathcal{D}_\infty \subseteq \mathcal{D}_n \subseteq \mathcal{D}$ and $\mathcal{D}_S =
  \bigcap_{n \in S} \mathcal{D}_n$.
- **Cantor's powerset theorem corollaries** (`cantor_not_surjective_of_antiDiag`,
  `cantor_not_surjective_of_antiDiagNat`, `cantor_not_surjective_of_antiDiagInf`,
  `cantor_not_surjective_of_antiDiagSet`) and finite non-vacuity/separation/sharpness witnesses
  (`witnessDigraph`, `witnessDigraph_separations`, `sharpness_empty_set_complete_fin_two`).

## Source correspondence

- `arXiv-Cantor-graph.tex` (`arXiv:2602.13663v2`):
  - Lines 64–65: `card_range_outNeighborSet_le`, `exists_set_ne_outNeighborSet_of_finite`,
    `mk_range_outNeighborSet_lt_mk_set`, `exists_set_ne_outNeighborSet`.
  - Lines 75–88: `mem_symmDiff_outNeighborSet_antiDiag`, `antiDiag_ne_outNeighborSet`.
  - Lines 113–131: `antiDiagNat_subset_outNeighborSet_imp`, `antiDiagNat_ne_outNeighborSet`,
    `antiDiagInf_subset_outNeighborSet_imp`, `antiDiagInf_ne_outNeighborSet`,
    `antiDiagSet_subset_outNeighborSet_imp`, `antiDiagSet_ne_outNeighborSet`.
  - Lines 134–136: `antiDiagInf_subset_antiDiagNat`, `antiDiagNat_subset_antiDiag`,
    `antiDiagSet_eq_biInter`.
  - Title (line 47): `cantor_not_surjective_of_antiDiag`, `cantor_not_surjective_of_antiDiagNat`,
    `cantor_not_surjective_of_antiDiagInf`, `cantor_not_surjective_of_antiDiagSet`.
-/

public section

namespace Papers.arxiv_2602_13663

open Cardinal
open scoped symmDiff

section CardinalityArguments

variable {V : Type*}

/-- For a finite vertex type `V`, there are at most `Fintype.card V` outgoing sets in `D`. -/
theorem card_range_outNeighborSet_le [Fintype V] (D : Digraph V) :
    Nat.card (Set.range D.outNeighborSet) ≤ Fintype.card V := by
  calc
    Nat.card (Set.range D.outNeighborSet) ≤ Nat.card V :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Fintype.card V := Nat.card_eq_fintype_card

/-- Finite pigeonhole argument: on a finite vertex type `V`, there exists a subset of `V` that
is not the outgoing set of any vertex. -/
theorem exists_set_ne_outNeighborSet_of_finite [Finite V] (D : Digraph V) :
    ∃ U : Set V, ∀ v : V, U ≠ D.outNeighborSet v := by
  have : Fintype V := Fintype.ofFinite V
  by_contra h
  push Not at h
  have hrange : Set.range D.outNeighborSet = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun U ↦ by
      obtain ⟨v, hv⟩ := h U
      exact ⟨v, hv.symm⟩
  have hcard : Nat.card (Set V) ≤ Fintype.card V := by
    calc
      Nat.card (Set V) = Nat.card (Set.univ : Set (Set V)) :=
        Nat.card_congr (Equiv.Set.univ (Set V)).symm
      _ = Nat.card (Set.range D.outNeighborSet) := by rw [hrange]
      _ ≤ Fintype.card V := card_range_outNeighborSet_le D
  rw [Nat.card_eq_fintype_card, Fintype.card_set] at hcard
  exact (Nat.lt_two_pow_self).not_ge hcard

/-- General cardinality comparison: the collection of outgoing sets has strictly smaller
cardinality than `Set V`. -/
theorem mk_range_outNeighborSet_lt_mk_set (D : Digraph V) :
    #(Set.range D.outNeighborSet) < #(Set V) := by
  calc
    #(Set.range D.outNeighborSet) ≤ #V := Cardinal.mk_range_le
    _ < 2 ^ #V := Cardinal.cantor #V
    _ = #(Set V) := Cardinal.mk_set.symm

/-- General cardinality argument: for any vertex type `V`, there exists a subset of `V` that is
not the outgoing set of any vertex. -/
theorem exists_set_ne_outNeighborSet (D : Digraph V) :
    ∃ U : Set V, ∀ v : V, U ≠ D.outNeighborSet v := by
  by_contra h
  push Not at h
  have hrange : Set.range D.outNeighborSet = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun U ↦ by
      obtain ⟨v, hv⟩ := h U
      exact ⟨v, hv.symm⟩
  have heq : #(Set.range D.outNeighborSet) = #(Set V) := by
    rw [hrange, Cardinal.mk_univ]
  exact (mk_range_outNeighborSet_lt_mk_set D).ne heq

end CardinalityArguments

section CantorDiagonal

variable {V : Type*}

/-- Every vertex `v` belongs to the symmetric difference
`(D.outNeighborSet v \ antiDiag D) ∪ (antiDiag D \ D.outNeighborSet v)`. -/
theorem mem_symmDiff_outNeighborSet_antiDiag (D : Digraph V) (v : V) :
    v ∈ D.outNeighborSet v ∆ antiDiag D := by
  rw [Set.mem_symmDiff]
  by_cases hv : D.Adj v v
  · exact .inl ⟨hv, by simp [hv]⟩
  · exact .inr ⟨by simp [hv], hv⟩

/-- Cantor's anti-diagonal set `antiDiag D` is not the outgoing set of any vertex in `D`. -/
theorem antiDiag_ne_outNeighborSet (D : Digraph V) (v : V) :
    antiDiag D ≠ D.outNeighborSet v := by
  intro heq
  have hv := mem_symmDiff_outNeighborSet_antiDiag D v
  rw [← heq, symmDiff_self] at hv
  exact hv

end CantorDiagonal

section GeneralizedNonOutgoing

variable {V : Type*}

private lemma not_mem_antiDiagNat_of_adj_self {D : Digraph V} {n : ℕ} {v : V}
    (hv : D.Adj v v) : v ∉ antiDiagNat D n := by
  rw [mem_antiDiagNat_iff_not_exists_fin, not_not]
  exact ⟨fun _ ↦ v, rfl, rfl, fun _ ↦ hv⟩

private lemma not_mem_antiDiagInf_of_adj_self {D : Digraph V} {v : V}
    (hv : D.Adj v v) : v ∉ antiDiagInf D := by
  rw [mem_antiDiagInf_iff, not_not]
  refine ⟨fun _ ↦ v, ?_⟩
  rw [isInfiniteWalkFrom_iff]
  exact ⟨rfl, fun _ ↦ hv⟩

private lemma not_mem_antiDiagSet_of_adj_self {D : Digraph V} {S : Set ℕ} (hS : S.Nonempty)
    {v : V} (hv : D.Adj v v) : v ∉ antiDiagSet D S := by
  rw [mem_antiDiagSet_iff]
  rintro ⟨hpos, hzero⟩
  obtain ⟨n, hnS⟩ := hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hzero hnS hv
  · exact hpos n hnS hn (mem_walkOutSet_iff_exists_fin.mpr ⟨fun _ ↦ v, rfl, rfl, fun _ ↦ hv⟩)

private lemma rotate_closed_fin_walk {D : Digraph V} {n : ℕ} {v : V}
    (w : Fin (n + 2) → V) (hw0 : w 0 = v) (hwlast : w (Fin.last (n + 1)) = v)
    (hwadj : ∀ i : Fin (n + 1), D.Adj (w i.castSucc) (w i.succ)) :
    D.Adj v (w 1) ∧
      ∃ w' : Fin (n + 2) → V,
        w' 0 = w 1 ∧ w' (Fin.last (n + 1)) = w 1 ∧
          ∀ i : Fin (n + 1), D.Adj (w' i.castSucc) (w' i.succ) := by
  refine ⟨?_, ?_⟩
  · have h0 : (0 : Fin (n + 1)).succ = 1 := rfl
    simpa [hw0, h0] using hwadj 0
  · let w' : Fin (n + 2) → V := fun i ↦
      if h : i.val ≤ n then w ⟨i.val + 1, by omega⟩ else w 1
    refine ⟨w', ?_, ?_, ?_⟩
    · simp [w']
    · simp [w', Fin.last]
    · intro i
      by_cases hi : i.val < n
      · have h1 : i.castSucc.val ≤ n := Nat.le_of_lt hi
        have h2 : i.succ.val ≤ n := hi
        dsimp only [w']
        simp only [h1, h2, ↓reduceDIte]
        exact hwadj ⟨i.val + 1, by omega⟩
      · have hik : i.val = n := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hi) i.isLt
        have h1 : i.castSucc.val ≤ n := by simp [hik]
        have h2 : ¬ i.succ.val ≤ n := by simp [hik]
        dsimp only [w']
        simp only [h1, h2, ↓reduceDIte]
        have hlast : (⟨i.castSucc.val + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
          ext
          simp [hik]
        rw [hlast, hwlast, ← hw0]
        have h0 : (0 : Fin (n + 1)).succ = 1 := rfl
        simpa [h0] using hwadj 0

/-- For any `n : ℕ` and vertex `v`, `antiDiagNat D n ⊆ D.outNeighborSet v` implies
`¬ D.outNeighborSet v ⊆ antiDiagNat D n`. -/
theorem antiDiagNat_subset_outNeighborSet_imp (D : Digraph V) (n : ℕ) (v : V)
    (hsub : antiDiagNat D n ⊆ D.outNeighborSet v) :
    ¬ D.outNeighborSet v ⊆ antiDiagNat D n := by
  intro hsup
  by_cases hv : D.Adj v v
  · exact not_mem_antiDiagNat_of_adj_self hv (hsup hv)
  · have hv_not_out : v ∉ D.outNeighborSet v := hv
    have hv_not_D : v ∉ antiDiagNat D n := fun hvD ↦ hv_not_out (hsub hvD)
    rw [mem_antiDiagNat_iff_not_exists_fin, not_not] at hv_not_D
    obtain ⟨w, hw0, hwlast, hwadj⟩ := hv_not_D
    rcases Nat.eq_zero_or_pos n with rfl | _
    · have hvv : D.Adj (w 0) (w (Fin.last 1)) := hwadj 0
      rw [hw0, hwlast] at hvv
      exact hv hvv
    · obtain ⟨hvw1, w', hw'0, hw'last, hw'adj⟩ := rotate_closed_fin_walk w hw0 hwlast hwadj
      have hw1_not_D : w 1 ∉ antiDiagNat D n :=
        fun hw1D ↦ mem_antiDiagNat_iff_not_exists_fin.mp hw1D ⟨w', hw'0, hw'last, hw'adj⟩
      exact hw1_not_D (hsup hvw1)

/-- None of the Quine sets `antiDiagNat D n` can equal `D.outNeighborSet v`. -/
theorem antiDiagNat_ne_outNeighborSet (D : Digraph V) (n : ℕ) (v : V) :
    antiDiagNat D n ≠ D.outNeighborSet v := fun heq ↦
  antiDiagNat_subset_outNeighborSet_imp D n v heq.subset heq.symm.subset

/-- For any vertex `v`, `antiDiagInf D ⊆ D.outNeighborSet v` implies
`¬ D.outNeighborSet v ⊆ antiDiagInf D`. -/
theorem antiDiagInf_subset_outNeighborSet_imp (D : Digraph V) (v : V)
    (hsub : antiDiagInf D ⊆ D.outNeighborSet v) :
    ¬ D.outNeighborSet v ⊆ antiDiagInf D := by
  intro hsup
  by_cases hv : D.Adj v v
  · exact not_mem_antiDiagInf_of_adj_self hv (hsup hv)
  · have hv_not_out : v ∉ D.outNeighborSet v := hv
    have hv_not_D : v ∉ antiDiagInf D := fun hvD ↦ hv_not_out (hsub hvD)
    rw [mem_antiDiagInf_iff, not_not] at hv_not_D
    obtain ⟨f, hf⟩ := hv_not_D
    rw [isInfiniteWalkFrom_iff] at hf
    obtain ⟨hf0, hfadj⟩ := hf
    have hvw1 : f 1 ∈ D.outNeighborSet v := by
      simpa [hf0] using hfadj 0
    have hw1_not_D : f 1 ∉ antiDiagInf D := by
      rw [mem_antiDiagInf_iff, not_not]
      refine ⟨fun i ↦ f (i + 1), ?_⟩
      rw [isInfiniteWalkFrom_iff]
      exact ⟨rfl, fun i ↦ hfadj (i + 1)⟩
    exact hw1_not_D (hsup hvw1)

/-- Raja's set `antiDiagInf D` cannot equal `D.outNeighborSet v` for any vertex `v`. -/
theorem antiDiagInf_ne_outNeighborSet (D : Digraph V) (v : V) :
    antiDiagInf D ≠ D.outNeighborSet v := fun heq ↦
  antiDiagInf_subset_outNeighborSet_imp D v heq.subset heq.symm.subset

/-- For any nonempty set `S : Set ℕ` and vertex `v`, `antiDiagSet D S ⊆ D.outNeighborSet v`
implies `¬ D.outNeighborSet v ⊆ antiDiagSet D S`. -/
theorem antiDiagSet_subset_outNeighborSet_imp (D : Digraph V) {S : Set ℕ} (hS : S.Nonempty) (v : V)
    (hsub : antiDiagSet D S ⊆ D.outNeighborSet v) :
    ¬ D.outNeighborSet v ⊆ antiDiagSet D S := by
  intro hsup
  by_cases hv : D.Adj v v
  · exact not_mem_antiDiagSet_of_adj_self hS hv (hsup hv)
  · have hv_not_out : v ∉ D.outNeighborSet v := hv
    have hv_not_D : v ∉ antiDiagSet D S := fun hvD ↦ hv_not_out (hsub hvD)
    obtain ⟨n, hnS, hn, hwalk⟩ : ∃ n ∈ S, 0 < n ∧ v ∈ D.walkOutSet (n + 1) v := by
      by_contra hnone
      apply hv_not_D
      rw [mem_antiDiagSet_iff]
      exact ⟨fun n hnS hn hwalk ↦ hnone ⟨n, hnS, hn, hwalk⟩, fun _ ↦ hv⟩
    obtain ⟨w, hw0, hwlast, hwadj⟩ := mem_walkOutSet_iff_exists_fin.mp hwalk
    obtain ⟨hvw1, w', hw'0, hw'last, hw'adj⟩ := rotate_closed_fin_walk w hw0 hwlast hwadj
    have hw1_not_D : w 1 ∉ antiDiagSet D S := by
      rw [mem_antiDiagSet_iff]
      rintro ⟨hpos, -⟩
      exact hpos n hnS hn (mem_walkOutSet_iff_exists_fin.mpr ⟨w', hw'0, hw'last, hw'adj⟩)
    exact hw1_not_D (hsup hvw1)

/-- For any nonempty set `S : Set ℕ`, Salehi's set `antiDiagSet D S` cannot equal
`D.outNeighborSet v` for any vertex `v`. -/
theorem antiDiagSet_ne_outNeighborSet (D : Digraph V) {S : Set ℕ} (hS : S.Nonempty) (v : V) :
    antiDiagSet D S ≠ D.outNeighborSet v := fun heq ↦
  antiDiagSet_subset_outNeighborSet_imp D hS v heq.subset heq.symm.subset

end GeneralizedNonOutgoing

section InclusionsAndIntersection

variable {V : Type*}

/-- Every vertex without an infinite outgoing walk has no closed walk of length `n + 1`, so
$\mathcal{D}_\infty \subseteq \mathcal{D}_n$ for every `n : ℕ`. -/
theorem antiDiagInf_subset_antiDiagNat (D : Digraph V) (n : ℕ) :
    antiDiagInf D ⊆ antiDiagNat D n := by
  intro v hv
  by_contra hv_not
  rw [mem_antiDiagNat_iff_not_exists_fin, not_not] at hv_not
  obtain ⟨w, hw0, hwlast, hwadj⟩ := hv_not
  let f : ℕ → V := fun k ↦ w ⟨k % (n + 1), Nat.lt_succ_of_lt (Nat.mod_lt k (Nat.succ_pos n))⟩
  rw [mem_antiDiagInf_iff] at hv
  apply hv
  refine ⟨f, ?_⟩
  rw [isInfiniteWalkFrom_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa [f] using hw0
  · set r : ℕ := k % (n + 1)
    have hr : r < n + 1 := Nat.mod_lt k (Nat.succ_pos n)
    by_cases hrn : r < n
    · have hmod : (k + 1) % (n + 1) = r + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 1),
          Nat.mod_eq_of_lt (by omega : k % (n + 1) + 1 < n + 1)]
      have hidx :
          (⟨(k + 1) % (n + 1), Nat.lt_succ_of_lt (Nat.mod_lt (k + 1) (Nat.succ_pos n))⟩ :
            Fin (n + 2)) = (⟨r, hr⟩ : Fin (n + 1)).succ := by
        ext
        simp [hmod]
      dsimp only [f]
      rw [hidx]
      exact hwadj ⟨r, hr⟩
    · have hr_eq : r = n := by omega
      have hmod : (k + 1) % (n + 1) = 0 := by
        by_cases hn : n = 0
        · subst hn
          exact Nat.mod_one (k + 1)
        · have hk : k % (n + 1) + 1 = n + 1 := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 1), hk, Nat.mod_self]
      have hidx1 : (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by
        ext
        simp [hr_eq]
      have hidx2 :
          (⟨(k + 1) % (n + 1), Nat.lt_succ_of_lt (Nat.mod_lt (k + 1) (Nat.succ_pos n))⟩ :
            Fin (n + 2)) = 0 := by
        ext
        simp [hmod]
      dsimp only [f]
      rw [hidx1, hidx2, hw0, ← hwlast]
      exact hwadj (Fin.last n)

/-- Every vertex in `antiDiagNat D n` is unlooped, so $\mathcal{D}_n \subseteq \mathcal{D}$ for
every `n : ℕ`. -/
theorem antiDiagNat_subset_antiDiag (D : Digraph V) (n : ℕ) :
    antiDiagNat D n ⊆ antiDiag D := by
  intro v hv
  rw [mem_antiDiag_iff]
  intro hvv
  exact not_mem_antiDiagNat_of_adj_self hvv hv

/-- Characterization of Salehi's set as an intersection: $\mathcal{D}_S = \bigcap_{n \in S}
\mathcal{D}_n$ with the convention $\mathcal{D}_0 = \mathcal{D}$. -/
theorem antiDiagSet_eq_biInter (D : Digraph V) (S : Set ℕ) :
    antiDiagSet D S = ⋂ n ∈ S, antiDiagNat D n := by
  ext v
  simp only [mem_antiDiagSet_iff, Set.mem_iInter, mem_antiDiagNat_iff]
  constructor
  · rintro ⟨hpos, hzero⟩ n hnS
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [Digraph.walkOutSet_one] using hzero hnS
    · exact hpos n hnS hn
  · intro hall
    refine ⟨fun n hnS _ ↦ hall n hnS, fun h0 ↦ ?_⟩
    have h0' := hall 0 h0
    simpa [Digraph.walkOutSet_one] using h0'

/-- On a singleton `{n}`, `antiDiagSet D {n}` reduces to `antiDiagNat D n`. -/
@[simp]
theorem antiDiagSet_singleton (D : Digraph V) (n : ℕ) :
    antiDiagSet D {n} = antiDiagNat D n := by
  rw [antiDiagSet_eq_biInter]
  simp

/-- Consequently, $\mathcal{D}_\infty \subseteq \mathcal{D}_S$ for every `S : Set ℕ`. -/
theorem antiDiagInf_subset_antiDiagSet (D : Digraph V) (S : Set ℕ) :
    antiDiagInf D ⊆ antiDiagSet D S := by
  rw [antiDiagSet_eq_biInter]
  exact Set.subset_iInter₂ fun n _ ↦ antiDiagInf_subset_antiDiagNat D n

end InclusionsAndIntersection

section CantorPowersetCorollaries

variable {V : Type*}

/-- Cantor's powerset theorem via Cantor's anti-diagonal set on `memDigraph f`. -/
theorem cantor_not_surjective_of_antiDiag (f : V → Set V) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf (antiDiag (memDigraph f))
  exact antiDiag_ne_outNeighborSet (memDigraph f) v
    (hv.symm.trans (outNeighborSet_memDigraph f v).symm)

/-- Cantor's powerset theorem via Quine's anti-diagonal set `antiDiagNat (memDigraph f) n`. -/
theorem cantor_not_surjective_of_antiDiagNat (n : ℕ) (f : V → Set V) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf (antiDiagNat (memDigraph f) n)
  exact antiDiagNat_ne_outNeighborSet (memDigraph f) n v
    (hv.symm.trans (outNeighborSet_memDigraph f v).symm)

/-- Cantor's powerset theorem via Raja's anti-diagonal set `antiDiagInf (memDigraph f)`. -/
theorem cantor_not_surjective_of_antiDiagInf (f : V → Set V) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf (antiDiagInf (memDigraph f))
  exact antiDiagInf_ne_outNeighborSet (memDigraph f) v
    (hv.symm.trans (outNeighborSet_memDigraph f v).symm)

/-- Cantor's powerset theorem via Salehi's anti-diagonal set `antiDiagSet (memDigraph f) S` for
any nonempty `S : Set ℕ`. -/
theorem cantor_not_surjective_of_antiDiagSet {S : Set ℕ} (hS : S.Nonempty) (f : V → Set V) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf (antiDiagSet (memDigraph f) S)
  exact antiDiagSet_ne_outNeighborSet (memDigraph f) hS v
    (hv.symm.trans (outNeighborSet_memDigraph f v).symm)

end CantorPowersetCorollaries

section Witnesses

/-- A 5-vertex witness digraph separating $\mathcal{D}_\infty$, $\mathcal{D}_n$, and
$\mathcal{D}$: `0 → 0` (loop), `1 ↔ 2` (2-cycle), `3 → 1` (source entering the 2-cycle),
and `4` (isolated sink). -/
def witnessDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1)

/-- Adjacency characterization for `witnessDigraph`. -/
@[simp]
theorem witnessDigraph_adj (u v : Fin 5) :
    witnessDigraph.Adj u v ↔
      (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) := by
  rw [witnessDigraph]

/-- Joint non-vacuity and strict-inclusion separation witness on `witnessDigraph : Digraph (Fin 5)`:
- `Fin 5` is nonempty,
- `0 ∉ antiDiag witnessDigraph` (looped vertex),
- `1 ∈ antiDiag witnessDigraph \ antiDiagNat witnessDigraph 1` (unlooped, in 2-cycle),
- `1 ∈ antiDiagNat witnessDigraph 2` (no closed walk of length 3),
- `3 ∈ antiDiagNat witnessDigraph n` for all `n : ℕ`, yet `3 ∉ antiDiagInf witnessDigraph`,
- `4 ∈ antiDiagInf witnessDigraph` (sink). -/
theorem witnessDigraph_separations :
    Nonempty (Fin 5) ∧
      (0 ∉ antiDiag witnessDigraph) ∧
      (1 ∈ antiDiag witnessDigraph ∧ 1 ∉ antiDiagNat witnessDigraph 1) ∧
      (1 ∈ antiDiagNat witnessDigraph 2) ∧
      ((∀ n : ℕ, 3 ∈ antiDiagNat witnessDigraph n) ∧ 3 ∉ antiDiagInf witnessDigraph) ∧
      (4 ∈ antiDiagInf witnessDigraph) := by
  refine ⟨⟨0⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro h1
    rw [mem_antiDiagNat_one_iff] at h1
    exact h1 ⟨2, by simp, by simp⟩
  · rw [mem_antiDiagNat_iff_not_exists_fin]
    rintro ⟨w, hw0, hw3, hwadj⟩
    have h01 : witnessDigraph.Adj 1 (w 1) := by simpa [hw0] using hwadj 0
    have hw1 : w 1 = 2 := by
      simp only [witnessDigraph_adj] at h01
      omega
    have h12 : witnessDigraph.Adj 2 (w 2) := by simpa [hw1] using hwadj 1
    have hw2 : w 2 = 1 := by
      simp only [witnessDigraph_adj] at h12
      omega
    have h23 : witnessDigraph.Adj (w 2) (w (Fin.last 3)) := hwadj 2
    rw [hw2, hw3] at h23
    simp at h23
  · intro n
    rw [mem_antiDiagNat_iff_not_exists_fin]
    rintro ⟨w, -, hwlast, hwadj⟩
    have hinc : witnessDigraph.Adj (w (Fin.last n).castSucc) 3 := by
      have hs : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      simpa [hs, hwlast] using hwadj (Fin.last n)
    simp only [witnessDigraph_adj] at hinc
    omega
  · rw [mem_antiDiagInf_iff, not_not]
    let f : ℕ → Fin 5 := fun k ↦ if k = 0 then 3 else if k % 2 = 1 then 1 else 2
    refine ⟨f, ?_⟩
    rw [isInfiniteWalkFrom_iff]
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i with
    | zero => simp [f]
    | succ i =>
      by_cases hi : (i + 1) % 2 = 1
      · have hi2 : (i + 2) % 2 ≠ 1 := by omega
        simp [f, hi, hi2]
      · have hi2 : (i + 2) % 2 = 1 := by omega
        simp [f, hi, hi2]
  · rw [mem_antiDiagInf_iff]
    rintro ⟨f, hf⟩
    rw [isInfiniteWalkFrom_iff] at hf
    obtain ⟨hf0, hfadj⟩ := hf
    have h41 : witnessDigraph.Adj 4 (f 1) := by simpa [hf0] using hfadj 0
    simp at h41

/-- Sharpness of `S.Nonempty` in `antiDiagSet_subset_outNeighborSet_imp` and
`antiDiagSet_ne_outNeighborSet`: on `(⊤ : Digraph (Fin 2))`, `antiDiagSet ⊤ ∅` equals
`(⊤ : Digraph (Fin 2)).outNeighborSet 0`. -/
theorem sharpness_empty_set_complete_fin_two :
    antiDiagSet (⊤ : Digraph (Fin 2)) ∅ = (⊤ : Digraph (Fin 2)).outNeighborSet 0 := by
  ext v
  simp

end Witnesses

end Papers.arxiv_2602_13663
