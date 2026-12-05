module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Garg, "A note on partitions in the
   image of pre$_2$", arXiv:2606.02683, https://arxiv.org/abs/2606.02683. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partitions in the Image of $\mathrm{pre}_k$ and $\mathrm{pre}_2$

This module defines the Ballantine--Beck--Merca map `prePartition` ($\mathrm{pre}_k(\lambda)$) on
integer partitions `Nat.Partition`, the image finset `preImage` ($\mathrm{Pre}_k(n)$) and count
`preCount` ($\mathrm{pre}_k(n)$), and their $k = 2$ specializations `pre2Image` and `pre2Count`.
It also establishes the baseline lower bound `one_le_pre2Count` via $(n) = \mathrm{pre}_2(n, 1)$,
the criterion reducing `2 ≤ pre2Count n` (or `pre2Count n = 1`) to exhibiting or ruling out
partitions $\lambda$ with at least three parts and $\mathrm{esymm}_2(\lambda) = n$, and the exact
pairwise-product evaluations for $(a, 1, \dots, 1)$ and $(a, 2, 2)$.

## Main declarations

- `Papers.arxiv_2606_02683.prePartition`, `prePartition_parts`, `card_prePartition_parts`,
  `prePartition_zero_parts`, `prePartition_one_parts`, `prePartition_eq_zero_of_card_lt`:
  the partition of $\mathrm{esymm}_k(\lambda)$ whose parts are all products of $k$ distinct parts
  of $\lambda$.
- `Papers.arxiv_2606_02683.preImage`, `mem_preImage_iff`,
  `mem_preImage_iff_exists_of_pos`, `mem_preImage_of_esymm_eq`, `preCount`, `preCount_def`,
  `pre2Image`, `pre2Count`: image finsets and counts for $\mathrm{pre}_k$ and $\mathrm{pre}_2$.
- `Papers.arxiv_2606_02683.indiscrete_mem_pre2Image`, `one_le_pre2Count`:
  the singleton partition $(n)$ lies in $\mathrm{Pre}_2(n)$ for every $n \ge 1$.
- `Papers.arxiv_2606_02683.two_le_pre2Count_of_three_parts`,
  `pre2Count_eq_one_of_forall_three_parts_ne`: reduction to partitions $\lambda$ with at least
  three parts.
- `Papers.arxiv_2606_02683.esymm_two_cons_replicate_one`,
  `prePartition_two_cons_replicate_one`, `esymm_two_cons_two_two`, `prePartition_two_cons_two_two`:
  exact pairwise-product formulas for $(a, 1, \dots, 1)$ and $(a, 2, 2)$.

## Source correspondence

Source file: `arxiv_problem3.tex` (`arXiv:2606.02683`):

- Section 1 (Definition of $\mathrm{pre}_k(\lambda)$ and $\mathrm{pre}_2(n)$):
  `prePartition`, `preImage`, `preCount`, `pre2Image`, `pre2Count`.
- Section 2, paragraph 1 (`\label{thm:main}` setup):
  `indiscrete_mem_pre2Image`, `one_le_pre2Count`.
- Section 2, paragraph 2 ($\ge 3$-part reduction):
  `two_le_pre2Count_of_three_parts`, `pre2Count_eq_one_of_forall_three_parts_ne`.
- Section 2, paragraph 3 (pairwise-product observations for $(a, 1, \dots, 1)$ and $(a, 2, 2)$):
  `esymm_two_cons_replicate_one`, `prePartition_two_cons_replicate_one`,
  `esymm_two_cons_two_two`, `prePartition_two_cons_two_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02683

/-! ### The $\mathrm{pre}_k$ map and image counts -/

private theorem multiset_prod_pos {s : Multiset ℕ} (hs : ∀ {i}, i ∈ s → 0 < i) :
    0 < s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (hs (Multiset.mem_cons_self a s))
      (ih fun hx ↦ hs (Multiset.mem_cons_of_mem hx))

private theorem prod_powersetCard_pos {k : ℕ} {s : Multiset ℕ} (hs : ∀ {i}, i ∈ s → 0 < i)
    {p : ℕ} (hp : p ∈ (s.powersetCard k).map Multiset.prod) : 0 < p := by
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
  rw [Multiset.mem_powersetCard] at ht
  exact multiset_prod_pos fun hx ↦ hs (Multiset.mem_of_le ht.1 hx)

/-- The Ballantine--Beck--Merca map $\mathrm{pre}_k(\lambda)$ sending an integer partition `lam`
to the partition of `lam.parts.esymm k` whose parts are all products of $k$-element submultisets
of the parts of `lam`. -/
def prePartition (k : ℕ) {m : ℕ} (lam : Nat.Partition m) :
    Nat.Partition (lam.parts.esymm k) where
  parts := (lam.parts.powersetCard k).map Multiset.prod
  parts_pos := prod_powersetCard_pos lam.parts_pos
  parts_sum := rfl

/-- The parts of `prePartition k lam` are the products of $k$-element submultisets of
`lam.parts`. -/
@[simp, grind =]
theorem prePartition_parts (k : ℕ) {m : ℕ} (lam : Nat.Partition m) :
    (prePartition k lam).parts = (lam.parts.powersetCard k).map Multiset.prod := by
  rw [prePartition]

/-- The number of parts of `prePartition k lam` is `Nat.choose lam.parts.card k`. -/
theorem card_prePartition_parts (k : ℕ) {m : ℕ} (lam : Nat.Partition m) :
    (prePartition k lam).parts.card = lam.parts.card.choose k := by
  simp [prePartition_parts]

/-- For `k = 0`, `prePartition 0 lam` is the single-part partition `{1}`. -/
theorem prePartition_zero_parts {m : ℕ} (lam : Nat.Partition m) :
    (prePartition 0 lam).parts = {1} := by
  simp [prePartition_parts]

/-- For `k = 1`, `prePartition 1 lam` has the same parts as `lam`. -/
theorem prePartition_one_parts {m : ℕ} (lam : Nat.Partition m) :
    (prePartition 1 lam).parts = lam.parts := by
  simp [prePartition_parts, Multiset.powersetCard_one]

/-- When `lam` has fewer than `k` parts, `prePartition k lam` has no parts and
`lam.parts.esymm k = 0`. -/
theorem prePartition_eq_zero_of_card_lt {k m : ℕ} (lam : Nat.Partition m)
    (h : lam.parts.card < k) :
    (prePartition k lam).parts = 0 ∧ lam.parts.esymm k = 0 := by
  have hpow : lam.parts.powersetCard k = 0 := Multiset.powersetCard_eq_empty k h
  refine ⟨by simp [prePartition_parts, hpow], ?_⟩
  have hsum := (prePartition k lam).parts_sum
  rw [prePartition_parts, hpow, Multiset.map_zero, Multiset.sum_zero] at hsum
  exact hsum.symm

/-- The finset of partitions of `n` that arise as `prePartition k lam` for some integer partition
`lam` having at least `k` parts. -/
noncomputable def preImage (k n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter fun μ ↦
    ∃ (m : ℕ) (lam : Nat.Partition m),
      k ≤ lam.parts.card ∧ μ.parts = (prePartition k lam).parts

/-- Characterization of membership in `preImage k n`. -/
@[simp, grind =]
theorem mem_preImage_iff {k n : ℕ} {μ : Nat.Partition n} :
    μ ∈ preImage k n ↔
      ∃ (m : ℕ) (lam : Nat.Partition m),
        k ≤ lam.parts.card ∧ μ.parts = (prePartition k lam).parts := by
  classical
  simp [preImage]

/-- For `n ≥ 1`, membership in `preImage k n` is equivalent to arising as `prePartition k lam`
without explicitly restricting `k ≤ lam.parts.card`, because any partition with fewer than `k`
parts gives `esymm k = 0 ≠ n`. -/
theorem mem_preImage_iff_exists_of_pos {k n : ℕ} (hn : 1 ≤ n)
    {μ : Nat.Partition n} :
    μ ∈ preImage k n ↔
      ∃ (m : ℕ) (lam : Nat.Partition m), μ.parts = (prePartition k lam).parts := by
  rw [mem_preImage_iff]
  constructor
  · rintro ⟨m, lam, -, hparts⟩
    exact ⟨m, lam, hparts⟩
  · rintro ⟨m, lam, hparts⟩
    refine ⟨m, lam, ?_, hparts⟩
    by_contra! hlt
    have hzero := (prePartition_eq_zero_of_card_lt lam hlt).1
    have hsum := μ.parts_sum
    rw [hparts, hzero, Multiset.sum_zero] at hsum
    omega

/-- Any partition `lam` with at least `k` parts and `lam.parts.esymm k = n` produces an element
of `preImage k n` whose parts equal `(prePartition k lam).parts`. -/
theorem mem_preImage_of_esymm_eq {k n m : ℕ} (lam : Nat.Partition m) (hk : k ≤ lam.parts.card)
    (hsum : lam.parts.esymm k = n) :
    ∃ μ ∈ preImage k n, μ.parts = (prePartition k lam).parts := by
  refine ⟨Equiv.cast (congrArg Nat.Partition hsum) (prePartition k lam), ?_, ?_⟩
  · rw [mem_preImage_iff]
    exact ⟨m, lam, hk, TauCeti.parts_equivCast hsum (prePartition k lam)⟩
  · exact TauCeti.parts_equivCast hsum (prePartition k lam)

/-- The number of partitions of `n` lying in the image of `pre_k`. -/
noncomputable def preCount (k n : ℕ) : ℕ :=
  (preImage k n).card

/-- Definitional unfolding of `preCount`. -/
theorem preCount_def (k n : ℕ) : preCount k n = (preImage k n).card := by
  rw [preCount]

/-- The finset $\mathrm{Pre}_2(n)$ of partitions of `n` in the image of $\mathrm{pre}_2$. -/
noncomputable def pre2Image (n : ℕ) : Finset (Nat.Partition n) :=
  preImage 2 n

/-- Definitional unfolding of `pre2Image`. -/
theorem pre2Image_def (n : ℕ) : pre2Image n = preImage 2 n := by
  rw [pre2Image]

/-- Characterization of membership in `pre2Image n`. -/
@[simp, grind =]
theorem mem_pre2Image_iff {n : ℕ} {μ : Nat.Partition n} :
    μ ∈ pre2Image n ↔
      ∃ (m : ℕ) (lam : Nat.Partition m),
        2 ≤ lam.parts.card ∧ μ.parts = (prePartition 2 lam).parts := by
  rw [pre2Image_def, mem_preImage_iff]

/-- The count $\mathrm{pre}_2(n)$ of partitions of `n` in the image of $\mathrm{pre}_2$. -/
noncomputable def pre2Count (n : ℕ) : ℕ :=
  preCount 2 n

/-- Definitional unfolding of `pre2Count`. -/
theorem pre2Count_def (n : ℕ) : pre2Count n = preCount 2 n := by
  rw [pre2Count]

/-- `pre2Count n` equals the cardinality of `pre2Image n`. -/
theorem pre2Count_eq_card (n : ℕ) : pre2Count n = (pre2Image n).card := by
  rw [pre2Count_def, preCount_def, pre2Image_def]

/-- At `n = 0`, no partition with at least two parts can have pairwise products summing to `0`,
so `pre2Image 0` is empty and `pre2Count 0 = 0`. -/
@[simp]
theorem pre2Image_zero : pre2Image 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [mem_pre2Image_iff] at hμ
  obtain ⟨m, lam, hk, hparts⟩ := hμ
  have hcard : (prePartition 2 lam).parts.card = lam.parts.card.choose 2 :=
    card_prePartition_parts 2 lam
  have hpos_card : 0 < (prePartition 2 lam).parts.card := by
    rw [hcard]
    exact Nat.choose_pos hk
  obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_card
  have hp_pos : 0 < p := (prePartition 2 lam).parts_pos hp
  have hp_le : p ≤ (prePartition 2 lam).parts.sum := Multiset.le_sum_of_mem hp
  have hsum : (prePartition 2 lam).parts.sum = 0 := by
    rw [← hparts]
    exact μ.parts_sum
  omega

/-- At `n = 0`, `pre2Count 0 = 0`. -/
@[simp]
theorem pre2Count_zero : pre2Count 0 = 0 := by
  simp [pre2Count_eq_card]

/-! ### Pairwise-product computations and basic lower bounds -/

/-- Exact formula for `powersetCard 2` on a two-element multiset `{a, b}`. -/
theorem powersetCard_two_pair (a b : ℕ) :
    ({a, b} : Multiset ℕ).powersetCard 2 = {{a, b}} := by
  rw [Multiset.insert_eq_cons, Multiset.powersetCard_cons]
  have hzero : ({b} : Multiset ℕ).powersetCard 2 = 0 :=
    Multiset.powersetCard_eq_empty 2 (by simp)
  have hone : ({b} : Multiset ℕ).powersetCard 1 = {{b}} := by
    rw [Multiset.powersetCard_one]
    simp
  rw [hzero, hone, zero_add]
  simp

/-- Elementary symmetric sum of degree `2` for a two-part multiset `{a, b}`. -/
theorem esymm_two_pair (a b : ℕ) :
    ({a, b} : Multiset ℕ).esymm 2 = a * b := by
  rw [Multiset.esymm, powersetCard_two_pair]
  simp

/-- For every `n ≥ 1`, $\mathrm{pre}_2(n, 1) = (n)$, so the singleton partition
`Nat.Partition.indiscrete n` belongs to `pre2Image n`. -/
theorem indiscrete_mem_pre2Image {n : ℕ} (hn : 1 ≤ n) :
    Nat.Partition.indiscrete n ∈ pre2Image n := by
  rw [mem_pre2Image_iff]
  refine ⟨n - 1 + 2, TauCeti.Nat.Partition.singletonSecondRow (n - 1), ?_, ?_⟩
  · rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  · have hn_sub : n - 1 + 1 = n := by omega
    rw [Nat.Partition.indiscrete_parts (by omega), prePartition_parts,
      TauCeti.Nat.Partition.singletonSecondRow_parts, hn_sub, powersetCard_two_pair]
    simp

/-- For every `n ≥ 1`, `1 ≤ pre2Count n`. -/
theorem one_le_pre2Count {n : ℕ} (hn : 1 ≤ n) : 1 ≤ pre2Count n := by
  rw [pre2Count_eq_card, Finset.one_le_card]
  exact ⟨Nat.Partition.indiscrete n, indiscrete_mem_pre2Image hn⟩

/-- Every partition of `n ≥ 1` with exactly one part equals `Nat.Partition.indiscrete n`. -/
theorem eq_indiscrete_of_card_parts_eq_one {n : ℕ} (hn : 1 ≤ n) {μ : Nat.Partition n}
    (hcard : μ.parts.card = 1) : μ = Nat.Partition.indiscrete n := by
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard
  have hsum : x = n := by
    have := μ.parts_sum
    rw [hx, Multiset.sum_singleton] at this
    exact this
  ext
  rw [hx, hsum, Nat.Partition.indiscrete_parts (by omega)]

/-- Any element of `pre2Image n` (for `n ≥ 1`) other than `Nat.Partition.indiscrete n` must arise
from a partition `lam` with at least three parts. -/
theorem three_le_card_parts_of_mem_pre2Image_ne {n : ℕ} (hn : 1 ≤ n) {μ : Nat.Partition n}
    (hμ : μ ∈ pre2Image n) (hne : μ ≠ Nat.Partition.indiscrete n) :
    ∃ (m : ℕ) (lam : Nat.Partition m),
      3 ≤ lam.parts.card ∧ lam.parts.esymm 2 = n ∧ μ.parts = (prePartition 2 lam).parts := by
  rw [mem_pre2Image_iff] at hμ
  obtain ⟨m, lam, hk, hparts⟩ := hμ
  refine ⟨m, lam, ?_, ?_, hparts⟩
  · by_contra! hlt
    have hcard2 : lam.parts.card = 2 := by omega
    have hμ_card : μ.parts.card = 1 := by
      rw [hparts, card_prePartition_parts, hcard2]
      decide
    exact hne (eq_indiscrete_of_card_parts_eq_one hn hμ_card)
  · have h1 := (prePartition 2 lam).parts_sum
    have h2 := μ.parts_sum
    rw [← hparts, h2] at h1
    exact h1.symm

/-- If `n ≥ 1` and there exists a partition `lam` with at least three parts whose pairwise
products sum to `n`, then `prePartition 2 lam` has at least three parts, hence differs from `(n)`
and yields `2 ≤ pre2Count n`. -/
theorem two_le_pre2Count_of_three_parts {n m : ℕ} (hn : 1 ≤ n) (lam : Nat.Partition m)
    (hcard : 3 ≤ lam.parts.card) (hsum : lam.parts.esymm 2 = n) :
    2 ≤ pre2Count n := by
  obtain ⟨μ, hμ_mem, hμ_parts⟩ := mem_preImage_of_esymm_eq lam (by omega) hsum
  have hμ_card : 3 ≤ μ.parts.card := by
    rw [hμ_parts, card_prePartition_parts]
    calc
      3 = Nat.choose 3 2 := by decide
      _ ≤ lam.parts.card.choose 2 := Nat.choose_le_choose 2 hcard
  have hind_card : (Nat.Partition.indiscrete n).parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts (by omega)]
    simp
  have hne : μ ≠ Nat.Partition.indiscrete n := by
    intro heq
    rw [heq, hind_card] at hμ_card
    omega
  rw [pre2Count_eq_card]
  have hsub : ({Nat.Partition.indiscrete n, μ} : Finset (Nat.Partition n)) ⊆ pre2Image n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact indiscrete_mem_pre2Image hn
    · exact hμ_mem
  have hcard2 : ({Nat.Partition.indiscrete n, μ} : Finset (Nat.Partition n)).card = 2 :=
    Finset.card_pair hne.symm
  calc
    2 = ({Nat.Partition.indiscrete n, μ} : Finset (Nat.Partition n)).card := hcard2.symm
    _ ≤ (pre2Image n).card := Finset.card_le_card hsub

/-- If `n ≥ 1` and no partition `lam` with at least three parts satisfies
`lam.parts.esymm 2 = n`, then `pre2Count n = 1`. -/
theorem pre2Count_eq_one_of_forall_three_parts_ne {n : ℕ} (hn : 1 ≤ n)
    (hno : ∀ (m : ℕ) (lam : Nat.Partition m), 3 ≤ lam.parts.card → lam.parts.esymm 2 ≠ n) :
    pre2Count n = 1 := by
  have hsub : pre2Image n = {Nat.Partition.indiscrete n} := by
    ext μ
    simp only [Finset.mem_singleton]
    constructor
    · intro hμ
      by_contra hne
      obtain ⟨m, lam, hcard, hsum, -⟩ := three_le_card_parts_of_mem_pre2Image_ne hn hμ hne
      exact hno m lam hcard hsum
    · rintro rfl
      exact indiscrete_mem_pre2Image hn
  rw [pre2Count_eq_card, hsub, Finset.card_singleton]

/-! ### Explicit evaluations for $(a, 1, \dots, 1)$ and $(a, 2, 2)$ -/

private theorem powersetCard_two_replicate_one (r : ℕ) :
    ((Multiset.replicate r (1 : ℕ)).powersetCard 2).map Multiset.prod =
      Multiset.replicate (r.choose 2) 1 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨?_, ?_⟩
  · simp
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
    rw [Multiset.mem_powersetCard] at ht
    apply Multiset.prod_eq_one
    intro x hx
    exact Multiset.eq_of_mem_replicate (Multiset.mem_of_le ht.1 hx)

private theorem powersetCard_one_replicate_one_map_cons_prod (a r : ℕ) :
    (((Multiset.replicate r (1 : ℕ)).powersetCard 1).map (Multiset.cons a)).map Multiset.prod =
      Multiset.replicate r a := by
  rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
  have hfun : ((Multiset.prod ∘ Multiset.cons a) ∘ (singleton : ℕ → Multiset ℕ)) =
      fun x ↦ a * x := by
    funext x
    simp
  rw [hfun, Multiset.map_replicate, mul_one]

/-- Exact formula for the parts of $\mathrm{pre}_2$ applied to `a ::ₘ Multiset.replicate r 1`:
the part `a` occurs `r` times and the part `1` occurs `r.choose 2` times. -/
theorem prePartition_two_cons_replicate_one_parts {m a r : ℕ} (lam : Nat.Partition m)
    (hparts : lam.parts = a ::ₘ Multiset.replicate r 1) :
    (prePartition 2 lam).parts = Multiset.replicate r a + Multiset.replicate (r.choose 2) 1 := by
  rw [prePartition_parts, hparts, Multiset.powersetCard_cons, Multiset.map_add,
    powersetCard_two_replicate_one, powersetCard_one_replicate_one_map_cons_prod, add_comm]

/-- For any `a r : ℕ`, the degree-`2` elementary symmetric sum of `a ::ₘ Multiset.replicate r 1`
equals `a * r + r.choose 2`. -/
theorem esymm_two_cons_replicate_one (a r : ℕ) :
    (a ::ₘ Multiset.replicate r (1 : ℕ)).esymm 2 = a * r + r.choose 2 := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    powersetCard_two_replicate_one, powersetCard_one_replicate_one_map_cons_prod]
  simp [add_comm, mul_comm]

/-- For a partition `lam` with parts `a ::ₘ Multiset.replicate r 1`, `prePartition 2 lam` has
parts `Multiset.replicate r a + Multiset.replicate (r.choose 2) 1` and sum
`a * r + r.choose 2`. -/
theorem prePartition_two_cons_replicate_one {m a r : ℕ} (lam : Nat.Partition m)
    (hparts : lam.parts = a ::ₘ Multiset.replicate r 1) :
    (prePartition 2 lam).parts = Multiset.replicate r a + Multiset.replicate (r.choose 2) 1 ∧
      lam.parts.esymm 2 = a * r + r.choose 2 :=
  ⟨prePartition_two_cons_replicate_one_parts lam hparts,
    hparts ▸ esymm_two_cons_replicate_one a r⟩

/-- Exact formula for `((a ::ₘ {2, 2}).powersetCard 2).map Multiset.prod = {2 * a, 2 * a, 4}`. -/
theorem prePartition_two_cons_two_two_parts {m a : ℕ} (lam : Nat.Partition m)
    (hparts : lam.parts = a ::ₘ {2, 2}) :
    (prePartition 2 lam).parts = {2 * a, 2 * a, 4} := by
  rw [prePartition_parts, hparts, Multiset.powersetCard_cons, Multiset.map_add]
  have h22 : ({2, 2} : Multiset ℕ).powersetCard 2 = {{2, 2}} := powersetCard_two_pair 2 2
  have h21 : ({2, 2} : Multiset ℕ).powersetCard 1 = {{2}, {2}} := by
    rw [Multiset.powersetCard_one, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.insert_eq_cons]
  rw [h22, h21]
  simp only [Multiset.map_singleton, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.prod_cons, Multiset.prod_singleton, Nat.mul_comm a 2]
  rw [add_comm]
  simp

/-- Elementary symmetric sum of degree `2` for `a ::ₘ {2, 2}` equals `4 * a + 4`. -/
theorem esymm_two_cons_two_two (a : ℕ) :
    (a ::ₘ ({2, 2} : Multiset ℕ)).esymm 2 = 4 * a + 4 := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
  have h22 : ({2, 2} : Multiset ℕ).powersetCard 2 = {{2, 2}} := powersetCard_two_pair 2 2
  have h21 : ({2, 2} : Multiset ℕ).powersetCard 1 = {{2}, {2}} := by
    rw [Multiset.powersetCard_one, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.insert_eq_cons]
  rw [h22, h21]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton, Multiset.sum_cons]
  omega

/-- Combined statement for `lam` with parts `a ::ₘ {2, 2}`: `prePartition 2 lam` has parts
`{2 * a, 2 * a, 4}` and sum `4 * a + 4`. -/
theorem prePartition_two_cons_two_two {m a : ℕ} (lam : Nat.Partition m)
    (hparts : lam.parts = a ::ₘ {2, 2}) :
    (prePartition 2 lam).parts = {2 * a, 2 * a, 4} ∧ lam.parts.esymm 2 = 4 * a + 4 :=
  ⟨prePartition_two_cons_two_two_parts lam hparts, hparts ▸ esymm_two_cons_two_two a⟩

/-- Concrete non-vacuity sanity check on `prePartition 2` for `(2, 2, 1)` and `(1, 1, 1)`. -/
theorem prePartition_basic_witnesses :
    ((2 ::ₘ ({2, 1} : Multiset ℕ)).powersetCard 2).map Multiset.prod = {4, 2, 2} ∧
      (2 ::ₘ ({2, 1} : Multiset ℕ)).esymm 2 = 8 ∧
      (TauCeti.Nat.Partition.ones 3).parts.esymm 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · rw [TauCeti.Nat.Partition.ones_parts]
    decide

end Papers.arxiv_2606_02683
