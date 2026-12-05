module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Jameson, James A. Sellers, "A uniform
   proof approach for congruences modulo 3 for partitions with $k$-colored odd parts",
   arXiv:2609.19440, https://arxiv.org/abs/2609.19440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Vector
public import Mathlib.RingTheory.PowerSeries.Expand
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Overpartition.Basic

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Sym.Card
import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Partitions with $k$-Colored Odd Parts and Their Generating Series

This module formalizes the combinatorial foundations and generating-function identities of
Marie Jameson and James A. Sellers, *A uniform proof approach for congruences modulo 3 for
partitions with $k$-colored odd parts* (`arXiv:2609.19440`), under standard Lean axioms:

- **Combinatorial model (`OddColoredPartition`, `oddColoredPartitionCount`)**:
  `OddColoredPartition k n` represents a partition of `n` in which even parts carry a single
  uncolored label (`none : Option (Fin k)`) and odd parts carry one of `k` colors
  (`some c : Option (Fin k)`). Decomposing by the underlying unlabeled partition
  `p : Nat.Partition n` and unordered color multisets `Sym (Fin k) (p.parts.count i)` on odd part
  sizes `i` yields a canonical equivalence `oddColoredPartitionEquiv`, a `Fintype` instance, and
  the counting function `oddColoredPartitionCount k n` ($a_k(n)$).
- **Generating series and $q$-Pochhammer products (`oddColoredPartitionSeries`, `fSeries`,
  `fInvSeries`)**:
  `oddColoredPartitionSeries R k` ($\phi_k(q) = \sum_{n=0}^{\infty} a_k(n) q^n$) is identified with
  `Nat.Partition.genFun` at the multichoose character (`oddColoredPartitionSeries_eq_genFun`),
  yielding the pentagonal identity `oddColoredPartitionSeries_mul_pentagonalSeries_pow`, the
  rational $q$-series factorization `oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow`
  ($\phi_k(q) = f_2^{k-1} / f_1^k$ for $k \ge 1$), and the convergent infinite product
  `oddColoredPartitionSeries_eq_tprod` in `PowerSeries.WithPiTopology`.
- **Specializations and small values**:
  `oddColoredPartitionCount_one` ($a_1(n) = p(n)$), `oddColoredPartitionCount_two`
  ($a_2(n) = \overline{p}(n)$), and `oddColoredPartitionCount_five_one` ($a_5(1) = 5$).

## Main declarations

- `Papers.arxiv_2609_19440.OddColoredPartition`: combinatorial structure of partitions of `n`
  with uncolored even parts and `k`-colored odd parts.
- `Papers.arxiv_2609_19440.oddColoredPartitionEquiv`: fiberwise equivalence with unlabeled
  partitions decorated by `Sym (Fin k)` color multisets on odd parts.
- `Papers.arxiv_2609_19440.oddColoredPartitionCount`: the partition count $a_k(n)$, with
  `coeff_oddColoredPartitionCount_zero`, `oddColoredPartitionCount_one`,
  `oddColoredPartitionCount_two`, and `oddColoredPartitionCount_five_one`.
- `Papers.arxiv_2609_19440.oddColoredPartitionSeries`: formal power series
  $\phi_k(q) \in R\llbracket X \rrbracket$.
- `Papers.arxiv_2609_19440.fSeries`, `Papers.arxiv_2609_19440.fInvSeries`: the $q$-series
  $f_j = \prod_{n=1}^{\infty} (1 - q^{jn})$ and its multiplicative inverse $f_j^{-1}$.
- `Papers.arxiv_2609_19440.oddColoredPartitionSeries_eq_genFun`,
  `Papers.arxiv_2609_19440.oddColoredPartitionSeries_mul_pentagonalSeries_pow`,
  `Papers.arxiv_2609_19440.oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow`,
  `Papers.arxiv_2609_19440.oddColoredPartitionSeries_eq_tprod`: generating-series and infinite
  product identities for $a_k(n)$ when $1 \le k$.

## Source correspondence

Source file: `Jameson_Sellers_ak_RamJ_16Sept2026.tex`:

- `\label{section:intro}`, definition of $a_k(n)$ and equation `\label{ak_genfn}`:
  `OddColoredPartition`, `oddColoredPartitionCount`, `oddColoredPartitionSeries`,
  `oddColoredPartitionSeries_eq_genFun`, `oddColoredPartitionSeries_mul_pentagonalSeries_pow`,
  `oddColoredPartitionSeries_eq_tprod`.
- `\label{section:intro}`, specializations $a_1(n) = p(n)$ and $a_2(n) = \overline{p}(n)$:
  `oddColoredPartitionCount_one`, `oddColoredPartitionCount_two`,
  `oddColoredPartitionCount_five_one`.
- `\label{sec:preliminaries}`, definitions of $f_j$ and $\phi_k(q) = f_2^{k-1} / f_1^k$:
  `fSeries`, `fInvSeries`, `fSeries_mul_fInvSeries`, `fInvSeries_mul_fSeries`, `isUnit_fSeries`,
  `fSeries_eq_tprod`, `oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow`.

## Formalization Notes

None.
-/

open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2609_19440

@[expose] public section

/-! ### Combinatorial Model of Partitions with $k$-Colored Odd Parts -/

/-- A partition of `n` in which even parts have a single color (`none`) and odd parts are colored
with one of `k` colors (`some c` for `c : Fin k`). -/
@[ext]
structure OddColoredPartition (k n : ℕ) where
  /-- Multiset of colored parts `(size, color)`. -/
  parts : Multiset (ℕ × Option (Fin k))
  /-- Every part has positive size. -/
  parts_pos : ∀ p ∈ parts, 0 < p.1
  /-- A part is even if and only if its color tag is `none`. -/
  color_spec : ∀ p ∈ parts, (Even p.1 ↔ p.2 = none)
  /-- The sizes of all parts sum to `n`. -/
  parts_sum : (parts.map Prod.fst).sum = n
deriving DecidableEq

/-- Underlying unlabeled integer partition obtained by forgetting part colors. -/
def OddColoredPartition.toPartition {k n : ℕ} (P : OddColoredPartition k n) : Nat.Partition n where
  parts := P.parts.map Prod.fst
  parts_pos := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hi
    exact P.parts_pos p hp
  parts_sum := by exact P.parts_sum

@[simp]
theorem OddColoredPartition.toPartition_parts {k n : ℕ} (P : OddColoredPartition k n) :
    P.toPartition.parts = P.parts.map Prod.fst :=
  rfl

/-- Color-choice type on a single part of size `i` occurring with multiplicity `m`: a unique
uncolored token `PUnit` when `i` is even, and an unordered `m`-tuple `Sym (Fin k) m` of colors in
`Fin k` when `i` is odd. -/
abbrev PartColorChoice (k i m : ℕ) : Type :=
  if Even i then PUnit else Sym (Fin k) m

/-- Decidable equality on `PartColorChoice k i m`. -/
instance instDecidableEqPartColorChoice (k i m : ℕ) :
    DecidableEq (PartColorChoice k i m) := by
  dsimp [PartColorChoice]
  split_ifs <;> infer_instance

/-- Finite-type instance on `PartColorChoice k i m`. -/
instance instFintypePartColorChoice (k i m : ℕ) :
    Fintype (PartColorChoice k i m) := by
  dsimp [PartColorChoice]
  split_ifs <;> infer_instance

end

public section

private theorem card_partColorChoice (k i m : ℕ) :
    @Fintype.card (PartColorChoice k i m) (instFintypePartColorChoice k i m) =
      if Even i then 1 else Nat.multichoose k m := by
  unfold PartColorChoice instFintypePartColorChoice
  split_ifs
  · exact Fintype.card_punit
  · rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]

private def extractOddColors {k : ℕ} (M : Multiset (ℕ × Option (Fin k))) (i : ℕ) :
    Multiset (Fin k) :=
  M.filterMap fun p ↦ if i = p.1 then p.2 else none

private theorem card_extractOddColors {k : ℕ} (M : Multiset (ℕ × Option (Fin k)))
    (hspec : ∀ p ∈ M, (Even p.1 ↔ p.2 = none)) {i : ℕ} (hi : ¬ Even i) :
    (extractOddColors M i).card = (M.map Prod.fst).count i := by
  unfold extractOddColors
  induction M using Multiset.induction with
  | empty => simp
  | cons p M ih =>
    have hspecM : ∀ q ∈ M, (Even q.1 ↔ q.2 = none) :=
      fun q hq ↦ hspec q (Multiset.mem_cons_of_mem hq)
    have hp_spec : Even p.1 ↔ p.2 = none := hspec p (Multiset.mem_cons_self p M)
    rw [Multiset.filterMap_cons, Multiset.map_cons, Multiset.count_cons]
    by_cases hpi : i = p.1
    · rw [ite_eq_left hpi]
      obtain ⟨m, hm⟩ := p
      dsimp at hpi hp_spec ⊢
      subst hpi
      cases hm with
      | none => exact absurd (hp_spec.mpr rfl) hi
      | some c => simp [ih hspecM]
    · rw [ite_eq_right hpi]
      simpa [hpi] using ih hspecM

private theorem count_extractOddColors {k : ℕ} (M : Multiset (ℕ × Option (Fin k)))
    (i : ℕ) (c : Fin k) :
    (extractOddColors M i).count c = M.count (i, some c) := by
  unfold extractOddColors
  induction M using Multiset.induction with
  | empty => simp
  | cons p M ih =>
    rw [Multiset.filterMap_cons]
    by_cases hpi : i = p.1
    · rw [ite_eq_left hpi]
      obtain ⟨m, hm⟩ := p
      dsimp at hpi ⊢
      subst hpi
      cases hm with
      | none =>
        simpa [Multiset.count_cons_of_ne] using ih
      | some c' =>
        simp [Multiset.count_cons, ih, Prod.ext_iff]
    · rw [ite_eq_right hpi]
      have hne : (i, some c) ≠ p := fun heq ↦ hpi (congrArg Prod.fst heq)
      simpa [Multiset.count_cons_of_ne hne] using ih

private def extractPartChoice {k : ℕ} (M : Multiset (ℕ × Option (Fin k)))
    (hspec : ∀ p ∈ M, (Even p.1 ↔ p.2 = none)) (i : ℕ) :
    PartColorChoice k i ((M.map Prod.fst).count i) :=
  if he : Even i then
    cast (ite_eq_left he).symm PUnit.unit
  else
    cast (ite_eq_right he).symm
      (Sym.mk (extractOddColors M i) (by exact card_extractOddColors M hspec he))

private def partChoiceMultiset {k : ℕ} (i m : ℕ) (ch : PartColorChoice k i m) :
    Multiset (ℕ × Option (Fin k)) :=
  if he : Even i then
    Multiset.replicate m (i, none)
  else
    (cast (ite_eq_right he) ch : Sym (Fin k) m).1.map fun c ↦ (i, some c)

private theorem mem_partChoiceMultiset_iff {k i m : ℕ} {ch : PartColorChoice k i m}
    {q : ℕ × Option (Fin k)} (hq : q ∈ partChoiceMultiset i m ch) :
    q.1 = i ∧ (Even i ↔ q.2 = none) := by
  unfold partChoiceMultiset at hq
  by_cases he : Even i
  · rw [dite_eq_left he, Multiset.mem_replicate] at hq
    obtain ⟨_, rfl⟩ := hq
    exact ⟨rfl, ⟨fun _ ↦ rfl, fun _ ↦ he⟩⟩
  · rw [dite_eq_right he, Multiset.mem_map] at hq
    obtain ⟨c, _, rfl⟩ := hq
    exact ⟨rfl, ⟨fun h ↦ absurd h he, fun h ↦ by cases h⟩⟩

private theorem card_partChoiceMultiset {k i m : ℕ} (ch : PartColorChoice k i m) :
    (partChoiceMultiset i m ch).card = m := by
  unfold partChoiceMultiset
  by_cases he : Even i
  · rw [dite_eq_left he]
    exact Multiset.card_replicate m (i, none)
  · rw [dite_eq_right he, Multiset.card_map]
    exact (cast (ite_eq_right he) ch : Sym (Fin k) m).2

private theorem filter_fst_partChoiceMultiset_self {k i m : ℕ} (ch : PartColorChoice k i m) :
    (partChoiceMultiset i m ch).filter (fun q ↦ i = q.1) = partChoiceMultiset i m ch :=
  Multiset.filter_eq_self.mpr fun _ hq ↦ (mem_partChoiceMultiset_iff hq).1.symm

private theorem filter_fst_partChoiceMultiset_of_ne {k i j m : ℕ} (ch : PartColorChoice k i m)
    (hij : i ≠ j) :
    (partChoiceMultiset i m ch).filter (fun q ↦ j = q.1) = 0 :=
  Multiset.filter_eq_nil.mpr fun _ hq heq ↦ hij (heq.trans (mem_partChoiceMultiset_iff hq).1).symm

private theorem count_partChoiceMultiset_of_ne {k i j m : ℕ} (ch : PartColorChoice k i m)
    (hij : i ≠ j) (o : Option (Fin k)) :
    (partChoiceMultiset i m ch).count (j, o) = 0 :=
  Multiset.count_eq_zero.mpr fun hq ↦ hij (mem_partChoiceMultiset_iff hq).1.symm

private theorem count_partChoiceMultiset_self_even {k i m : ℕ} (he : Even i)
    (ch : PartColorChoice k i m) (o : Option (Fin k)) :
    (partChoiceMultiset i m ch).count (i, o) = if o = none then m else 0 := by
  unfold partChoiceMultiset
  rw [dite_eq_left he, Multiset.count_replicate]
  by_cases ho : o = none
  · subst ho; simp
  · simp [ho, eq_comm]

private theorem count_partChoiceMultiset_extract_odd {k : ℕ}
    (M : Multiset (ℕ × Option (Fin k))) (hspec : ∀ p ∈ M, (Even p.1 ↔ p.2 = none))
    {i : ℕ} (he : ¬ Even i) (o : Option (Fin k)) :
    (partChoiceMultiset i ((M.map Prod.fst).count i) (extractPartChoice M hspec i)).count (i, o) =
      M.count (i, o) := by
  unfold partChoiceMultiset extractPartChoice
  rw [dite_eq_right he, dite_eq_right he]
  have heq_type : PartColorChoice k i ((M.map Prod.fst).count i) =
      Sym (Fin k) ((M.map Prod.fst).count i) := ite_eq_right he
  have hcast :
      cast heq_type (cast heq_type.symm
        (Sym.mk (extractOddColors M i) (by exact card_extractOddColors M hspec he))) =
      Sym.mk (extractOddColors M i) (by exact card_extractOddColors M hspec he) := by
    rw [cast_cast, cast_eq]
  rw [hcast]
  cases o with
  | none =>
    have h1 :
        Multiset.count (i, (none : Option (Fin k)))
          ((extractOddColors M i).map fun c ↦ (i, some c)) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      obtain ⟨c, _, hc⟩ := Multiset.mem_map.mp hmem
      cases hc
    have h2 : M.count (i, none) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      exact he ((hspec (i, none) hm).mpr rfl)
    exact h1.trans h2.symm
  | some c =>
    dsimp
    rw [Multiset.count_map_eq_count' (fun c' : Fin k ↦ (i, some c')) _
      (fun a b h ↦ Option.some.inj (Prod.mk.inj h).2), count_extractOddColors]

private def coloredPartsOfFiber {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)) :
    Multiset (ℕ × Option (Fin k)) :=
  p.parts.toFinset.attach.val.bind fun i ↦ partChoiceMultiset i.1 (p.parts.count i.1) (f i)

private theorem mem_coloredPartsOfFiber_pos {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1))
    {q : ℕ × Option (Fin k)} (hq : q ∈ coloredPartsOfFiber p f) :
    0 < q.1 := by
  unfold coloredPartsOfFiber at hq
  obtain ⟨⟨i, hi⟩, _, hqi⟩ := Multiset.mem_bind.mp hq
  obtain ⟨hq1, _⟩ := mem_partChoiceMultiset_iff hqi
  rw [hq1]
  exact p.parts_pos (Multiset.mem_toFinset.mp hi)

private theorem mem_coloredPartsOfFiber_spec {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1))
    {q : ℕ × Option (Fin k)} (hq : q ∈ coloredPartsOfFiber p f) :
    Even q.1 ↔ q.2 = none := by
  unfold coloredPartsOfFiber at hq
  obtain ⟨_, _, hqi⟩ := Multiset.mem_bind.mp hq
  obtain ⟨hq1, hspec⟩ := mem_partChoiceMultiset_iff hqi
  rwa [hq1]

private theorem map_fst_coloredPartsOfFiber {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)) :
    (coloredPartsOfFiber p f).map Prod.fst = p.parts := by
  ext j
  rw [Multiset.count_map]
  unfold coloredPartsOfFiber
  rw [Multiset.filter_bind, Multiset.card_bind]
  change ∑ i ∈ p.parts.toFinset.attach,
    ((partChoiceMultiset i.1 (p.parts.count i.1) (f i)).filter (fun q ↦ j = q.1)).card =
    p.parts.count j
  by_cases hj : j ∈ p.parts.toFinset
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · rw [filter_fst_partChoiceMultiset_self, card_partChoiceMultiset]
    · intro i _ hij
      have hne : i.1 ≠ j := fun h ↦ hij (Subtype.ext h)
      rw [filter_fst_partChoiceMultiset_of_ne _ hne, Multiset.card_zero]
    · intro hnot
      exact absurd (Finset.mem_attach _ ⟨j, hj⟩) hnot
  · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
    rw [filter_fst_partChoiceMultiset_of_ne _ hne, Multiset.card_zero]

private theorem count_coloredPartsOfFiber {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1))
    (j : ℕ) (o : Option (Fin k)) :
    (coloredPartsOfFiber p f).count (j, o) =
      if hj : j ∈ p.parts.toFinset then
        (partChoiceMultiset j (p.parts.count j) (f ⟨j, hj⟩)).count (j, o)
      else 0 := by
  unfold coloredPartsOfFiber
  rw [Multiset.count_bind]
  change ∑ i ∈ p.parts.toFinset.attach,
    (partChoiceMultiset i.1 (p.parts.count i.1) (f i)).count (j, o) = _
  by_cases hj : j ∈ p.parts.toFinset
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · intro i _ hij
      exact count_partChoiceMultiset_of_ne _ (fun h ↦ hij (Subtype.ext h)) o
    · intro hnot
      exact absurd (Finset.mem_attach _ ⟨j, hj⟩) hnot
  · rw [dite_eq_right hj]
    exact Finset.sum_eq_zero fun i _ ↦
      count_partChoiceMultiset_of_ne _ (fun h ↦ hj (by rw [← h]; exact i.2)) o

private theorem heq_sym_of_val_eq {α : Type*} {a b : ℕ} (hab : a = b) (s : Sym α a) (t : Sym α b)
    (hval : s.1 = t.1) : HEq s t := by
  subst hab
  exact heq_of_eq (Sym.ext hval)

private theorem extractPartChoice_coloredPartsOfFiber {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1))
    (hspec : ∀ q ∈ coloredPartsOfFiber p f, (Even q.1 ↔ q.2 = none))
    (i : {i // i ∈ p.parts.toFinset}) :
    HEq (extractPartChoice (coloredPartsOfFiber p f) hspec i.1) (f i) := by
  rcases i with ⟨i, hi⟩
  have hcnt : ((coloredPartsOfFiber p f).map Prod.fst).count i = p.parts.count i :=
    congrArg (fun m ↦ Multiset.count i m) (map_fst_coloredPartsOfFiber p f)
  unfold extractPartChoice
  by_cases he : Even i
  · rw [dite_eq_left he]
    refine (cast_heq _ PUnit.unit).trans ?_
    exact Subsingleton.helim (ite_eq_left he).symm PUnit.unit (f ⟨i, hi⟩)
  · rw [dite_eq_right he]
    refine (cast_heq _ _).trans ?_
    let s : Sym (Fin k) (p.parts.count i) := cast (ite_eq_right he) (f ⟨i, hi⟩)
    have hs_heq : HEq s (f ⟨i, hi⟩) := cast_heq (ite_eq_right he) (f ⟨i, hi⟩)
    refine (heq_sym_of_val_eq hcnt _ s ?_).trans hs_heq
    ext c
    dsimp
    rw [count_extractOddColors, count_coloredPartsOfFiber, dite_eq_left hi]
    have hch_eq : partChoiceMultiset i (p.parts.count i) (f ⟨i, hi⟩) =
        s.1.map fun c' ↦ (i, some c') := by
      unfold partChoiceMultiset
      rw [dite_eq_right he]
    rw [hch_eq]
    exact Multiset.count_map_eq_count' (fun c' : Fin k ↦ (i, some c')) s.1
      (fun a b h ↦ Option.some.inj (Prod.mk.inj h).2) c

private def ofFiber {k n : ℕ} (p : Nat.Partition n)
    (f : ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)) :
    OddColoredPartition k n where
  parts := coloredPartsOfFiber p f
  parts_pos := by exact fun _ hq ↦ mem_coloredPartsOfFiber_pos p f hq
  color_spec := by exact fun _ hq ↦ mem_coloredPartsOfFiber_spec p f hq
  parts_sum := by rw [map_fst_coloredPartsOfFiber, p.parts_sum]

private theorem subtype_val_eq_of_heq {α : Type*} {P Q : α → Prop} (hPQ : P = Q)
    {x : {a // P a}} {y : {a // Q a}} (hxy : HEq x y) : x.1 = y.1 := by
  subst hPQ
  exact congrArg Subtype.val (eq_of_heq hxy)

private theorem left_inv_oddColoredPartition {k n : ℕ} (P : OddColoredPartition k n) :
    ofFiber P.toPartition (fun i ↦ extractPartChoice P.parts P.color_spec i.1) = P := by
  ext ⟨j, o⟩
  let f : ∀ i : {i // i ∈ P.toPartition.parts.toFinset},
      PartColorChoice k i.1 (P.toPartition.parts.count i.1) :=
    fun i ↦ extractPartChoice P.parts P.color_spec i.1
  change (coloredPartsOfFiber P.toPartition f).count (j, o) = P.parts.count (j, o)
  rw [count_coloredPartsOfFiber]
  by_cases hj : j ∈ P.toPartition.parts.toFinset
  · rw [dite_eq_left hj]
    by_cases he : Even j
    · rw [count_partChoiceMultiset_self_even he]
      by_cases ho : o = none
      · subst ho
        rw [ite_eq_left rfl, OddColoredPartition.toPartition_parts, Multiset.count_map]
        have hfilter : P.parts.filter (fun p ↦ j = p.1) =
            Multiset.replicate (P.parts.count (j, none)) (j, none) := by
          ext ⟨j', o'⟩
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases hjj : j = j'
          · subst hjj
            by_cases hm : (j, o') ∈ P.parts
            · have ho' : o' = none := (P.color_spec (j, o') hm).mp he
              subst ho'; simp
            · have hc0 : P.parts.count (j, o') = 0 := Multiset.count_eq_zero.mpr hm
              by_cases hon : o' = none
              · subst hon; simp [hc0]
              · simp [hc0, Ne.symm hon, Prod.ext_iff]
          · simp [hjj, Prod.ext_iff]
        rw [hfilter, Multiset.card_replicate]
      · rw [ite_eq_right ho, eq_comm, Multiset.count_eq_zero]
        intro hm
        exact ho ((P.color_spec (j, o) hm).mp he)
    · exact count_partChoiceMultiset_extract_odd P.parts P.color_spec he o
  · rw [dite_eq_right hj, eq_comm, Multiset.count_eq_zero]
    intro hm
    apply hj
    rw [OddColoredPartition.toPartition_parts, Multiset.mem_toFinset, Multiset.mem_map]
    exact ⟨(j, o), hm, rfl⟩

private theorem right_inv_oddColoredPartition {k n : ℕ}
    (x : Σ p : Nat.Partition n,
      ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)) :
    (⟨(ofFiber x.1 x.2).toPartition,
      fun i ↦ extractPartChoice (ofFiber x.1 x.2).parts (ofFiber x.1 x.2).color_spec i.1⟩ :
      Σ p : Nat.Partition n,
        ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)) = x := by
  obtain ⟨p, f⟩ := x
  have hp : (ofFiber p f).toPartition = p := Nat.Partition.ext (map_fst_coloredPartsOfFiber p f)
  refine Sigma.ext hp ?_
  change HEq (fun i : {i // i ∈ (ofFiber p f).toPartition.parts.toFinset} ↦
    extractPartChoice (ofFiber p f).parts (ofFiber p f).color_spec i.1) f
  refine Function.hfunext (by rw [hp]) fun i j hij ↦ ?_
  have hij_val : i.1 = j.1 := subtype_val_eq_of_heq (by rw [hp]) hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  dsimp at hij_val ⊢
  subst hij_val
  exact extractPartChoice_coloredPartsOfFiber p f (ofFiber p f).color_spec ⟨iv, hjv⟩

/-- Canonical equivalence between `OddColoredPartition k n` and pairs `(p, f)` consisting of an
unlabeled partition `p : Nat.Partition n` together with, for each distinct part size `i` of `p`,
`if Even i.1 then PUnit else Sym (Fin k) (p.parts.count i.1)`. -/
def oddColoredPartitionEquiv (k n : ℕ) :
    OddColoredPartition k n ≃
      Σ p : Nat.Partition n,
        ∀ i : {i // i ∈ p.parts.toFinset},
          if Even i.1 then PUnit else Sym (Fin k) (p.parts.count i.1) where
  toFun P := ⟨P.toPartition, fun i ↦ extractPartChoice P.parts P.color_spec i.1⟩
  invFun x := ofFiber x.1 x.2
  left_inv := by exact left_inv_oddColoredPartition
  right_inv := by exact right_inv_oddColoredPartition

/-- The first component of `oddColoredPartitionEquiv k n P` is the underlying unlabeled partition
`P.toPartition`. -/
@[simp]
theorem oddColoredPartitionEquiv_apply_fst (k n : ℕ) (P : OddColoredPartition k n) :
    (oddColoredPartitionEquiv k n P).1 = P.toPartition := by
  dsimp [oddColoredPartitionEquiv]
  rfl

/-- Applying `toPartition` to `(oddColoredPartitionEquiv k n).symm x` recovers `x.1`. -/
@[simp]
theorem oddColoredPartitionEquiv_symm_apply_toPartition (k n : ℕ)
    (x : Σ p : Nat.Partition n,
      ∀ i : {i // i ∈ p.parts.toFinset},
        if Even i.1 then PUnit else Sym (Fin k) (p.parts.count i.1)) :
    ((oddColoredPartitionEquiv k n).symm x).toPartition = x.1 := by
  dsimp [oddColoredPartitionEquiv]
  exact Nat.Partition.ext (map_fst_coloredPartsOfFiber x.1 x.2)

/-- Forgetting part colors on `(oddColoredPartitionEquiv k n).symm x` recovers `x.1.parts`. -/
@[simp]
theorem oddColoredPartitionEquiv_symm_apply_parts_map_fst (k n : ℕ)
    (x : Σ p : Nat.Partition n,
      ∀ i : {i // i ∈ p.parts.toFinset},
        if Even i.1 then PUnit else Sym (Fin k) (p.parts.count i.1)) :
    ((oddColoredPartitionEquiv k n).symm x).parts.map Prod.fst = x.1.parts := by
  dsimp [oddColoredPartitionEquiv]
  exact map_fst_coloredPartsOfFiber x.1 x.2

/-- Finite-type instance on `OddColoredPartition k n` induced by `oddColoredPartitionEquiv`. -/
instance instFintypeOddColoredPartition (k n : ℕ) :
    Fintype (OddColoredPartition k n) :=
  Fintype.ofEquiv
    (Σ p : Nat.Partition n,
      ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1))
    (oddColoredPartitionEquiv k n).symm

end

@[expose] public section

/-- The number $a_k(n)$ of partitions of `n` in which even parts come in one color and odd parts
may be colored with one of `k` colors. -/
noncomputable def oddColoredPartitionCount (k n : ℕ) : ℕ :=
  Fintype.card (OddColoredPartition k n)

/-- Definitional unfolding of `oddColoredPartitionCount`. -/
theorem oddColoredPartitionCount_def (k n : ℕ) :
    oddColoredPartitionCount k n = Fintype.card (OddColoredPartition k n) :=
  rfl

/-- Fiberwise formula expressing $a_k(n)$ as a sum over unlabeled partitions `p : Nat.Partition n`
of products of `Nat.multichoose k (p.parts.count i)` over odd part sizes `i` of `p`. -/
theorem oddColoredPartitionCount_eq_sum_partition (k n : ℕ) :
    oddColoredPartitionCount k n =
      ∑ p : Nat.Partition n,
        ∏ i ∈ p.parts.toFinset,
          if Even i then 1 else Nat.multichoose k (p.parts.count i) := by
  rw [oddColoredPartitionCount_def,
    Fintype.card_congr
      (oddColoredPartitionEquiv k n :
        OddColoredPartition k n ≃
          Σ p : Nat.Partition n,
            ∀ i : {i // i ∈ p.parts.toFinset}, PartColorChoice k i.1 (p.parts.count i.1)),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_pi]
  conv_lhs =>
    arg 2
    ext i
    rw [card_partColorChoice k i.1 (p.parts.count i.1)]
  exact Finset.prod_coe_sort p.parts.toFinset
    (fun i ↦ if Even i then 1 else Nat.multichoose k (p.parts.count i))

/-- There is a unique partition of `0` with `k`-colored odd parts (the empty partition), so
$a_k(0) = 1$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem coeff_oddColoredPartitionCount_zero (k : ℕ) :
    oddColoredPartitionCount k 0 = 1 := by
  rw [oddColoredPartitionCount_eq_sum_partition]
  simp

/-! ### Generating Series $\phi_k(q)$ and Auxiliary $q$-Series $f_j$, $f_j^{-1}$ -/

section GeneratingSeries

/-- Ordinary generating series
$\phi_k(X) = \sum_{n=0}^{\infty} a_k(n) X^n \in R\llbracket X \rrbracket$
of partitions with `k`-colored odd parts. -/
noncomputable def oddColoredPartitionSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddColoredPartitionCount k n : R)

/-- Definitional unfolding of `oddColoredPartitionSeries`. -/
theorem oddColoredPartitionSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    oddColoredPartitionSeries R k = PowerSeries.mk fun n ↦ (oddColoredPartitionCount k n : R) :=
  rfl

@[simp, grind =]
theorem coeff_oddColoredPartitionSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (oddColoredPartitionSeries R k).coeff n = (oddColoredPartitionCount k n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_oddColoredPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    (oddColoredPartitionSeries R k).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddColoredPartitionSeries,
    coeff_oddColoredPartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_oddColoredPartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (oddColoredPartitionSeries R k) = oddColoredPartitionSeries S k := by
  ext n
  simp

/-- Over any commutative semiring `R`, `oddColoredPartitionSeries R k` agrees with
`Nat.Partition.genFun` evaluated at the character sending `(i, c)` to `1` when `i` is even and to
`Nat.multichoose k c` when `i` is odd. -/
theorem oddColoredPartitionSeries_eq_genFun (R : Type*) [CommSemiring R] (k : ℕ) :
    oddColoredPartitionSeries R k =
      Nat.Partition.genFun
        (fun i c ↦ if Even i then (1 : R) else (Nat.multichoose k c : R)) := by
  ext n
  rw [coeff_oddColoredPartitionSeries, Nat.Partition.coeff_genFun,
    oddColoredPartitionCount_eq_sum_partition, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Multiset.toFinsupp_apply]
  split_ifs <;> simp

end GeneratingSeries

section QSeries
variable (R : Type*) [CommRing R]

/-- The $q$-series $f_j := \prod_{n=1}^{\infty} (1 - X^{jn}) \in R\llbracket X \rrbracket$ for
$j \ne 0$, defined as the `j`-fold expansion of Euler's pentagonal series. -/
noncomputable def fSeries (j : ℕ) (hj : j ≠ 0) : R⟦X⟧ :=
  PowerSeries.expand j hj (PowerSeries.pentagonalSeries R)

/-- Definitional unfolding of `fSeries`. -/
theorem fSeries_def (j : ℕ) (hj : j ≠ 0) :
    fSeries R j hj = PowerSeries.expand j hj (PowerSeries.pentagonalSeries R) :=
  rfl

@[simp]
theorem constantCoeff_fSeries (j : ℕ) (hj : j ≠ 0) :
    (fSeries R j hj).constantCoeff = 1 := by
  rw [fSeries_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

@[simp]
theorem map_fSeries {S : Type*} [CommRing S] (φ : R →+* S) (j : ℕ) (hj : j ≠ 0) :
    PowerSeries.map φ (fSeries R j hj) = fSeries S j hj := by
  rw [fSeries_def, fSeries_def, PowerSeries.map_expand]
  congr 1
  ext m
  rw [PowerSeries.coeff_map]
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hm
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hm,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hm, map_zero]

/-- The reciprocal $q$-series $f_j^{-1} := \prod_{n=1}^{\infty} (1 - X^{jn})^{-1} \in
R\llbracket X \rrbracket$ for $j \ne 0$, defined as the `j`-fold expansion of
`Nat.Partition.partitionSeries R`. -/
noncomputable def fInvSeries (j : ℕ) (hj : j ≠ 0) : R⟦X⟧ :=
  PowerSeries.expand j hj (Nat.Partition.partitionSeries R)

/-- Definitional unfolding of `fInvSeries`. -/
theorem fInvSeries_def (j : ℕ) (hj : j ≠ 0) :
    fInvSeries R j hj = PowerSeries.expand j hj (Nat.Partition.partitionSeries R) :=
  rfl

@[simp]
theorem constantCoeff_fInvSeries (j : ℕ) (hj : j ≠ 0) :
    (fInvSeries R j hj).constantCoeff = 1 := by
  rw [fInvSeries_def, PowerSeries.constantCoeff_expand, Nat.Partition.constantCoeff_partitionSeries]

@[simp]
theorem map_fInvSeries {S : Type*} [CommRing S] (φ : R →+* S) (j : ℕ) (hj : j ≠ 0) :
    PowerSeries.map φ (fInvSeries R j hj) = fInvSeries S j hj := by
  rw [fInvSeries_def, fInvSeries_def, PowerSeries.map_expand, Nat.Partition.map_partitionSeries]

/-- Multiplicative reciprocity $f_j \cdot f_j^{-1} = 1$ in $R\llbracket X \rrbracket$. -/
theorem fSeries_mul_fInvSeries (j : ℕ) (hj : j ≠ 0) :
    fSeries R j hj * fInvSeries R j hj = 1 := by
  rw [fSeries_def, fInvSeries_def, ← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries,
    map_one]

/-- Commuted multiplicative reciprocity $f_j^{-1} \cdot f_j = 1$ in $R\llbracket X \rrbracket$. -/
theorem fInvSeries_mul_fSeries (j : ℕ) (hj : j ≠ 0) :
    fInvSeries R j hj * fSeries R j hj = 1 := by
  rw [mul_comm, fSeries_mul_fInvSeries]

/-- Every $q$-series `fSeries R j hj` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_fSeries (j : ℕ) (hj : j ≠ 0) : IsUnit (fSeries R j hj) :=
  .of_mul_eq_one (fInvSeries R j hj) (fSeries_mul_fInvSeries R j hj)

/-- Infinite product representation $f_j = \prod_{n=0}^{\infty} (1 - X^{j(n+1)})$ in
`PowerSeries.WithPiTopology` over any Hausdorff commutative ring `R`. -/
theorem fSeries_eq_tprod [TopologicalSpace R] [T2Space R] (j : ℕ) (hj : j ≠ 0) :
    fSeries R j hj = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (j * (n + 1))) := by
  rw [fSeries_def, PowerSeries.expand_pentagonalSeries_eq_tprod hj]

end QSeries

/-! ### Generating-Function and Infinite-Product Identities for $\phi_k(q)$ -/

section GeneratingFunctionIdentities

private noncomputable def multichooseSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun c ↦ (Nat.multichoose k c : R)

private theorem multichooseSeries_zero (R : Type*) [Semiring R] :
    multichooseSeries R 0 = 1 := by
  ext c
  rw [multichooseSeries, PowerSeries.coeff_mk]
  cases c with
  | zero => simp
  | succ c => simp

private theorem multichooseSeries_succ_mul_one_sub_X (R : Type*) [CommRing R] (k : ℕ) :
    multichooseSeries R (k + 1) * (1 - X) = multichooseSeries R k := by
  ext c
  rw [mul_sub, mul_one, map_sub]
  cases c with
  | zero =>
    simp [multichooseSeries]
  | succ c =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [multichooseSeries, PowerSeries.coeff_mk]
    rw [Nat.multichoose_succ_succ, Nat.cast_add]
    ring

private theorem multichooseSeries_mul_one_sub_X_pow (R : Type*) [CommRing R] (k : ℕ) :
    multichooseSeries R k * (1 - X) ^ k = 1 := by
  induction k with
  | zero => simp [multichooseSeries_zero]
  | succ k ih =>
    calc multichooseSeries R (k + 1) * (1 - X) ^ (k + 1)
        = (multichooseSeries R (k + 1) * (1 - X)) * (1 - X) ^ k := by rw [pow_succ']; ring
      _ = multichooseSeries R k * (1 - X) ^ k := by rw [multichooseSeries_succ_mul_one_sub_X]
      _ = 1 := ih

private theorem one_add_tsum_multichoose_eq_expand {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (1 : R⟦X⟧) + ∑' j : ℕ, (Nat.multichoose k (j + 1) : R) • (X : R⟦X⟧) ^ (m * (j + 1)) =
      expand m hm (multichooseSeries R k) := by
  let w : ℕ → ℕ → R := fun _ c ↦ (Nat.multichoose k c : R)
  have hsum : Summable fun j : ℕ ↦ w m (j + 1) • (X : R⟦X⟧) ^ (m * (j + 1)) :=
    Nat.Partition.summable_genFun_term' w hm
  ext n
  rw [map_add, hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R n),
    PowerSeries.coeff_expand m hm]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [multichooseSeries, hm]
  · rw [PowerSeries.coeff_one, ite_eq_right hn0, zero_add]
    by_cases hdvd : m ∣ n
    · obtain ⟨c, rfl⟩ := hdvd
      have hc0 : c ≠ 0 := right_ne_zero_of_mul hn0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hc0
      rw [ite_eq_left ⟨j + 1, rfl⟩, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm),
        multichooseSeries, PowerSeries.coeff_mk, tsum_eq_single j]
      · simp [w, PowerSeries.coeff_X_pow]
      · intro b hb
        have hne : m * (j + 1) ≠ m * (b + 1) := by
          intro heq
          exact hb (Nat.add_right_cancel (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) heq)).symm
        simp [w, PowerSeries.coeff_X_pow, hne]
    · rw [ite_eq_right hdvd]
      have hzero : (fun b : ℕ ↦ (PowerSeries.coeff n) (w m (b + 1) • (X : R⟦X⟧) ^ (m * (b + 1)))) =
          fun _ ↦ (0 : R) := by
        ext1 b
        have hne : n ≠ m * (b + 1) := fun h ↦ hdvd ⟨b + 1, h⟩
        simp [w, PowerSeries.coeff_X_pow, hne]
      rw [hzero, tsum_zero]

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

/-- Pentagonal generating-function identity for $a_k(n)$: for $1 \le k$ and any commutative ring
`R`, multiplying $\phi_k(X)$ by $(X; X)_{\infty}^k$ yields $(X^2; X^2)_{\infty}^{k - 1}$. -/
theorem oddColoredPartitionSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k * (PowerSeries.pentagonalSeries R) ^ k =
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ (k - 1) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if Even i then (1 : R) else (Nat.multichoose k c : R)
  have hgen :
      HasProd (fun i : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)))
        (oddColoredPartitionSeries R k) := by
    rw [oddColoredPartitionSeries_eq_genFun]
    exact Nat.Partition.hasProd_genFun w
  have hpent_pow : HasProd (fun i : ℕ ↦ (1 - (X : R⟦X⟧) ^ (i + 1)) ^ k)
      ((PowerSeries.pentagonalSeries R) ^ k) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).pow k
  have hmul := hgen.mul hpent_pow
  have hfactor :
      (fun i : ℕ ↦
        ((1 : R⟦X⟧) + ∑' j : ℕ, w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) *
          (1 - X ^ (i + 1)) ^ k) =
      (fun i : ℕ ↦ if Even (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) ^ (k - 1) else 1) := by
    ext1 i
    have hi0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
    by_cases he : Even (i + 1)
    · rw [ite_eq_left he]
      have hw : (fun j : ℕ ↦ w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          fun j : ℕ ↦ (Nat.multichoose 1 (j + 1) : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        ext1 j
        simp [w, he]
      rw [hw, one_add_tsum_multichoose_eq_expand 1 hi0]
      have hk1 : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk1, pow_add, pow_one, ← mul_assoc]
      have hexp1 : expand (i + 1) hi0 (multichooseSeries R 1) * (1 - X ^ (i + 1)) = 1 := by
        have h1 := congrArg (expand (i + 1) hi0) (multichooseSeries_mul_one_sub_X_pow R 1)
        simpa [pow_one] using h1
      rw [hexp1, one_mul]
    · rw [ite_eq_right he]
      have hw : (fun j : ℕ ↦ w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          fun j : ℕ ↦ (Nat.multichoose k (j + 1) : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        ext1 j
        simp [w, he]
      rw [hw, one_add_tsum_multichoose_eq_expand k hi0]
      have h1 := congrArg (expand (i + 1) hi0) (multichooseSeries_mul_one_sub_X_pow R k)
      simpa using h1
  rw [hfactor] at hmul
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hcomp : HasProd (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) ^ (k - 1))
      (oddColoredPartitionSeries R k * (PowerSeries.pentagonalSeries R) ^ k) := by
    refine ((hinj.hasProd_iff ?_).mpr hmul).congr_fun fun n ↦ ?_
    · intro i hi
      have hnot_even : ¬ Even (i + 1) := by
        rintro ⟨m, hm⟩
        rcases m with _ | m
        · omega
        · exact hi ⟨m, by dsimp; omega⟩
      simp [hnot_even]
    · dsimp
      have hev : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
      rw [ite_eq_left hev]
      congr 2
  have hrhs : HasProd (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) ^ (k - 1))
      ((PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ (k - 1)) := by
    have hexp2 : HasProd (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * (n + 1))))
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) :=
      (PowerSeries.hasProd_expand_comp
        (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) 2 (NeZero.ne 2)).congr_fun fun n ↦ by
        simp [← pow_mul]
    exact hexp2.pow (k - 1)
  exact hcomp.unique hrhs

/-- Rational $q$-series identity $\phi_k(q) = f_2^{k - 1} f_1^{-k}$ for $1 \le k$ over any
commutative ring `R`. -/
theorem oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow (R : Type*) [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k =
      fSeries R 2 (NeZero.ne 2) ^ (k - 1) * fInvSeries R 1 one_ne_zero ^ k := by
  have hunit : fSeries R 1 one_ne_zero ^ k * fInvSeries R 1 one_ne_zero ^ k = 1 := by
    rw [← mul_pow, fSeries_mul_fInvSeries, one_pow]
  calc oddColoredPartitionSeries R k
      = oddColoredPartitionSeries R k *
          (fSeries R 1 one_ne_zero ^ k * fInvSeries R 1 one_ne_zero ^ k) := by
          rw [hunit, mul_one]
    _ = (oddColoredPartitionSeries R k * (PowerSeries.pentagonalSeries R) ^ k) *
          fInvSeries R 1 one_ne_zero ^ k := by
          rw [fSeries_def, PowerSeries.expand_one_apply, mul_assoc]
    _ = fSeries R 2 (NeZero.ne 2) ^ (k - 1) * fInvSeries R 1 one_ne_zero ^ k := by
          rw [oddColoredPartitionSeries_mul_pentagonalSeries_pow R hk, fSeries_def]

/-- Infinite product convergence
$\prod_{n=0}^{\infty} (1 - X^{2(n+1)})^{k-1} (1 - X^{n+1})^{-k} = \phi_k(X)$ in
`PowerSeries.WithPiTopology` for $1 \le k$. -/
theorem hasProd_oddColoredPartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 1 ≤ k) :
    HasProd
      (fun n : ℕ ↦
        (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) ^ (k - 1) *
          (Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1))) ^ k)
      (oddColoredPartitionSeries R k) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hf2 : HasProd (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) ^ (k - 1))
      (fSeries R 2 (NeZero.ne 2) ^ (k - 1)) := by
    rw [fSeries_def]
    exact ((PowerSeries.hasProd_expand_comp
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) 2 (NeZero.ne 2)).congr_fun fun n ↦ by
      simp [← pow_mul]).pow (k - 1)
  have hpart : HasProd (fun n : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1)))
      (fInvSeries R 1 one_ne_zero) := by
    rw [fInvSeries_def, PowerSeries.expand_one_apply]
    refine (Nat.Partition.hasProd_partitionSeries R).congr_fun fun n ↦ ?_
    refine eq_ringInverse_of_mul_eq_one (R := R) ?_
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  have hmul := hf2.mul (hpart.pow k)
  rw [← oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow R hk] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product identity
$\phi_k(X) = \prod_{n=0}^{\infty} (1 - X^{2(n+1)})^{k-1} (1 - X^{n+1})^{-k}$ in
`PowerSeries.WithPiTopology` over any Hausdorff commutative ring `R` for $1 \le k$. -/
theorem oddColoredPartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    oddColoredPartitionSeries R k =
      ∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) ^ (k - 1) *
          (Ring.inverse (1 - (X : R⟦X⟧) ^ (n + 1))) ^ k :=
  (hasProd_oddColoredPartitionSeries R hk).tprod_eq.symm

end GeneratingFunctionIdentities

/-! ### Specializations ($k = 1$, $k = 2$) and Small-Value Verification -/

/-- When $k = 1$, odd parts have a single color just like even parts, so $a_1(n) = p(n)$. -/
theorem oddColoredPartitionCount_one (n : ℕ) :
    oddColoredPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rw [oddColoredPartitionCount_eq_sum_partition]
  simp

/-- Generating-series specialization $\phi_1(X) = \sum_{n=0}^{\infty} p(n) X^n$. -/
@[simp]
theorem oddColoredPartitionSeries_one (R : Type*) [Semiring R] :
    oddColoredPartitionSeries R 1 = Nat.Partition.partitionSeries R := by
  ext n
  simp [oddColoredPartitionCount_one]

/-- When $k = 2$, the count $a_2(n)$ equals the overpartition count $\overline{p}(n)$. -/
theorem oddColoredPartitionCount_two (n : ℕ) :
    oddColoredPartitionCount 2 n = Nat.Partition.overpartitionCount n := by
  suffices hseries : oddColoredPartitionSeries ℤ 2 = Nat.Partition.overpartitionSeries ℤ by
    simpa only [coeff_oddColoredPartitionSeries, Nat.Partition.coeff_overpartitionSeries,
      Nat.cast_inj] using congrArg (PowerSeries.coeff n) hseries
  refine ((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul_right_cancel ?_
  rw [oddColoredPartitionSeries_mul_pentagonalSeries_pow ℤ (by omega : 1 ≤ 2),
    show 2 - 1 = 1 by rfl, pow_one, Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq]

/-- For every $k \in \mathbb{N}$, a partition of $1$ consists of a single odd part $1$, so
$a_k(1) = k$. -/
@[simp]
theorem oddColoredPartitionCount_one_right (k : ℕ) :
    oddColoredPartitionCount k 1 = k := by
  rw [oddColoredPartitionCount_eq_sum_partition, Fintype.sum_unique]
  simp

/-- Small-value sanity check: for $k = 5$ colors and $n = 1$, $a_5(1) = 5$. -/
theorem oddColoredPartitionCount_five_one :
    oddColoredPartitionCount 5 1 = 5 :=
  oddColoredPartitionCount_one_right 5

end

end Papers.arxiv_2609_19440
