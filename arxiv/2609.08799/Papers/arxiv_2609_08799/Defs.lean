module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.PartitionDefs

import Mathlib.Data.Nat.Log

/-!
# Conjugate `(m, q)`-ary Partitions and Generating Operator Alphabets

This file defines the bundled `ConjAryPartition` type and its multiplicity, partial-sum,
conjugation, and trivial-partition API, together with the `(R, M)` / `(S, J)` operator alphabets
and the Section 1 concrete examples from Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`).

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition`: bundled structure for nonempty conjugate
  `(m, q)`-ary partitions, with `mult`, `maxExp`, `totalMult`, `partialSum`, `totalMultExp`,
  `conjugate`, `trivial`, `ofPowMults`, and `equivSubtype`.
- `Papers.arxiv_2609_08799.ConjAryPartition.RMOp`,
  `Papers.arxiv_2609_08799.ConjAryPartition.SJOp`: generating operator alphabets together with
  `RMOp.swap`, `rmToSJ`, `sjToRM`, and `List.replicate` count lemmas.
- Concrete examples: `Papers.arxiv_2609_08799.ConjAryPartition.example_3_ary_15`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_ary_64`, and
  `Papers.arxiv_2609_08799.ConjAryPartition.example_3_2_ary_12`.

## Source correspondence

- Definition 1.2: `Papers.arxiv_2609_08799.ConjAryPartition`.
- Proposition 1.3: `Papers.arxiv_2609_08799.ConjAryPartition.exists_partialSum_eq_pow`.
- Section 1 examples: `Papers.arxiv_2609_08799.ConjAryPartition.example_3_ary_15`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_ary_64`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_3_2_ary_12`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799

/-- A nonempty **conjugate `(m, q)`-ary partition**: a partition of a positive integer `size`
whose parts are powers of `m` and whose conjugate's parts are powers of `q`. -/
structure ConjAryPartition (m q : ℕ) where
  /-- The positive integer being partitioned. -/
  size : ℕ
  /-- The underlying partition of `size`. -/
  partition : Nat.Partition size
  /-- Proof that `size` is positive. -/
  size_pos : 0 < size
  /-- Proof that the partition is `m`-ary. -/
  isMAry : IsMAry m partition
  /-- Proof that the conjugate partition is `q`-ary. -/
  isConjQAry : IsMAry q partition.conjugate

namespace ConjAryPartition

/-- Two conjugate `(m, q)`-ary partitions are equal if their underlying multisets of parts are
equal. -/
@[ext]
theorem ext {m q : ℕ} {μ₁ μ₂ : ConjAryPartition m q}
    (h : μ₁.partition.parts = μ₂.partition.parts) : μ₁ = μ₂ := by
  rcases μ₁ with ⟨s₁, p₁, hp₁, hm₁, hq₁⟩
  rcases μ₂ with ⟨s₂, p₂, hp₂, hm₂, hq₂⟩
  have hsize : s₁ = s₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, h]
  subst hsize
  obtain rfl : p₁ = p₂ := Nat.Partition.ext h
  rfl

/-- The underlying partition of a `ConjAryPartition m q` satisfies `IsConjMAry m q`. -/
theorem isConjMAry {m q : ℕ} (μ : ConjAryPartition m q) : IsConjMAry m q μ.partition :=
  isConjMAry_def.mpr ⟨μ.isMAry, μ.isConjQAry⟩

/-- The multiplicity `a_i` of `m ^ i` in `μ`. -/
def mult {m q : ℕ} (μ : ConjAryPartition m q) (i : ℕ) : ℕ :=
  powMultiplicity m μ.partition i

/-- Definitional equation for `ConjAryPartition.mult`. -/
theorem mult_def {m q : ℕ} (μ : ConjAryPartition m q) (i : ℕ) :
    μ.mult i = powMultiplicity m μ.partition i := by rfl

/-- Two conjugate `(m, q)`-ary partitions are equal if all their power multiplicities agree. -/
theorem ext_mult {m q : ℕ} {μ₁ μ₂ : ConjAryPartition m q}
    (h : ∀ i, μ₁.mult i = μ₂.mult i) : μ₁ = μ₂ := by
  apply ext
  apply Multiset.ext.mpr
  intro x
  by_cases hx : ∃ i, x = m ^ i
  · obtain ⟨i, rfl⟩ := hx
    have hi := h i
    rwa [mult_def, mult_def, powMultiplicity_def, powMultiplicity_def] at hi
  · have h1 : x ∉ μ₁.partition.parts := fun hmem ↦ hx (isMAry_iff.mp μ₁.isMAry x hmem)
    have h2 : x ∉ μ₂.partition.parts := fun hmem ↦ hx (isMAry_iff.mp μ₂.isMAry x hmem)
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]

/-- The largest exponent `k` such that `m ^ k` appears as a part of `μ`. -/
def maxExp {m q : ℕ} (μ : ConjAryPartition m q) : ℕ :=
  maxPowExp m μ.partition

/-- Definitional equation for `ConjAryPartition.maxExp`. -/
theorem maxExp_def {m q : ℕ} (μ : ConjAryPartition m q) :
    μ.maxExp = maxPowExp m μ.partition := by rfl

/-- For `2 ≤ m`, the top multiplicity `μ.mult μ.maxExp` is positive. -/
theorem mult_maxExp_pos {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    0 < μ.mult μ.maxExp :=
  powMultiplicity_maxPowExp_pos hm μ.size_pos μ.isMAry

/-- For `2 ≤ m`, every exponent strictly above `μ.maxExp` has multiplicity `0`. -/
theorem mult_eq_zero_of_gt_maxExp {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q)
    {i : ℕ} (hi : μ.maxExp < i) : μ.mult i = 0 :=
  powMultiplicity_eq_zero_of_gt_maxPowExp hm hi

/-- For `2 ≤ m`, `∑ i ∈ Finset.range (μ.maxExp + 1), μ.mult i * m ^ i = μ.size`. -/
theorem sum_mult_mul_pow {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    ∑ i ∈ Finset.range (μ.maxExp + 1), μ.mult i * m ^ i = μ.size :=
  sum_powMultiplicity_mul_pow hm μ.isMAry

/-- The total number of parts of `μ` (sum of all multiplicities). -/
def totalMult {m q : ℕ} (μ : ConjAryPartition m q) : ℕ :=
  μ.partition.parts.card

/-- Definitional equation for `ConjAryPartition.totalMult`. -/
theorem totalMult_def {m q : ℕ} (μ : ConjAryPartition m q) :
    μ.totalMult = μ.partition.parts.card := by rfl

/-- For `2 ≤ m`, `∑ i ∈ Finset.range (μ.maxExp + 1), μ.mult i = μ.totalMult`. -/
theorem sum_mult_eq_totalMult {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    ∑ i ∈ Finset.range (μ.maxExp + 1), μ.mult i = μ.totalMult :=
  sum_powMultiplicity_eq_card hm μ.isMAry

/-- The partial sum of multiplicities `∑ i ∈ Finset.Icc r μ.maxExp, μ.mult i`. -/
def partialSum {m q : ℕ} (μ : ConjAryPartition m q) (r : ℕ) : ℕ :=
  partialPowSum m μ.partition μ.maxExp r

/-- Definitional equation for `ConjAryPartition.partialSum`. -/
theorem partialSum_def {m q : ℕ} (μ : ConjAryPartition m q) (r : ℕ) :
    μ.partialSum r = partialPowSum m μ.partition μ.maxExp r := by rfl

/-- For `2 ≤ m` and `r ≤ μ.maxExp`, the partial sum `μ.partialSum r` is a power of `q`. -/
theorem exists_partialSum_eq_pow {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q)
    {r : ℕ} (hr : r ≤ μ.maxExp) : ∃ t : ℕ, μ.partialSum r = q ^ t :=
  (isConjMAry_iff_partialPowSum hm μ.size_pos μ.isMAry).mp μ.isConjMAry r hr

/-- For `r ≤ μ.maxExp`, `μ.partialSum r = μ.mult r + μ.partialSum (r + 1)`. -/
theorem partialSum_eq_add_partialSum_succ {m q : ℕ} (μ : ConjAryPartition m q)
    {r : ℕ} (hr : r ≤ μ.maxExp) :
    μ.partialSum r = μ.mult r + μ.partialSum (r + 1) :=
  partialPowSum_eq_add_succ μ.partition hr

/-- For `2 ≤ m`, the total number of parts equals `μ.partialSum 0`. -/
theorem totalMult_eq_partialSum_zero {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    μ.totalMult = μ.partialSum 0 := by
  rw [← sum_mult_eq_totalMult hm μ, partialSum_def, partialPowSum_def]
  congr 1; ext i; simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]

/-- The total number of parts of a conjugate `(m, q)`-ary partition is a power of `q`. -/
theorem exists_totalMult_eq_pow {m q : ℕ} (μ : ConjAryPartition m q) :
    ∃ t : ℕ, μ.totalMult = q ^ t := by
  have hne : μ.partition.parts ≠ 0 := fun h0 ↦ by
    have hsum := μ.partition.parts_sum
    rw [h0, Multiset.sum_zero] at hsum; have := μ.size_pos; omega
  have hmem : μ.totalMult ∈ μ.partition.conjugate.parts := by
    rw [mem_conjugate_parts_iff_exists_colLen]
    exact ⟨Multiset.card_pos.mpr hne, 0, YoungDiagram.colLen_zero_ofPartition μ.partition⟩
  exact isMAry_iff.mp μ.isConjQAry _ hmem

private def exactLog (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : ℕ :=
  if q ≤ n then exactLog q hq (n / q) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

private lemma exactLog_pow (q : ℕ) (hq : 2 ≤ q) (t : ℕ) :
    exactLog q hq (q ^ t) = t := by
  induction t with
  | zero => rw [exactLog]; simp; omega
  | succ t ih =>
    rw [exactLog]
    have hge : q ≤ q ^ (t + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left q (Nat.pow_pos (by omega))
    have hdiv : q ^ (t + 1) / q = q ^ t := by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    simp [hge, hdiv, ih]

/-- The unique exponent `t` such that `μ.totalMult = q ^ t` (for `2 ≤ q`). -/
def totalMultExp {m q : ℕ} (μ : ConjAryPartition m q) (hq : 2 ≤ q) : ℕ :=
  exactLog q hq μ.totalMult

/-- For `2 ≤ q`, `q ^ μ.totalMultExp hq = μ.totalMult`. -/
@[simp]
theorem pow_totalMultExp {m q : ℕ} (μ : ConjAryPartition m q) (hq : 2 ≤ q) :
    q ^ μ.totalMultExp hq = μ.totalMult := by
  obtain ⟨t, ht⟩ := exists_totalMult_eq_pow μ
  rw [totalMultExp, ht, exactLog_pow]

/-- Characterization of `μ.totalMultExp hq = t` for `2 ≤ q`. -/
theorem totalMultExp_eq_iff {m q : ℕ} (μ : ConjAryPartition m q) (hq : 2 ≤ q) {t : ℕ} :
    μ.totalMultExp hq = t ↔ μ.totalMult = q ^ t := by
  constructor
  · rintro rfl
    exact (pow_totalMultExp μ hq).symm
  · intro ht
    have h := (pow_totalMultExp μ hq).trans ht
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp h.le)
      ((Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp h.ge)

/-- Conjugation sends a conjugate `(m, q)`-ary partition to a conjugate `(q, m)`-ary partition. -/
def conjugate {m q : ℕ} (μ : ConjAryPartition m q) : ConjAryPartition q m where
  size := μ.size
  partition := μ.partition.conjugate
  size_pos := μ.size_pos
  isMAry := μ.isConjQAry
  isConjQAry := by rw [Nat.Partition.conjugate_conjugate]; exact μ.isMAry

/-- Conjugation preserves the size of a `ConjAryPartition`. -/
@[simp]
theorem conjugate_size {m q : ℕ} (μ : ConjAryPartition m q) : μ.conjugate.size = μ.size := by rfl

/-- The parts of `μ.conjugate` equal the parts of `μ.partition.conjugate`. -/
@[simp]
theorem conjugate_partition_parts {m q : ℕ} (μ : ConjAryPartition m q) :
    μ.conjugate.partition.parts = μ.partition.conjugate.parts := by rfl

/-- Conjugation on `ConjAryPartition` is an involution. -/
@[simp]
theorem conjugate_conjugate {m q : ℕ} (μ : ConjAryPartition m q) :
    μ.conjugate.conjugate = μ := by apply ext; simp [conjugate]

/-- For `2 ≤ q`, the largest exponent of `μ.conjugate` equals the total-multiplicity exponent
of `μ`. -/
theorem conjugate_maxExp_eq_totalMultExp {m q : ℕ} (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    μ.conjugate.maxExp = μ.totalMultExp hq := by
  rw [maxExp_def]
  dsimp only [conjugate]
  rw [maxPowExp_eq_iff hq μ.size_pos μ.isConjQAry]
  have hpos : 0 < μ.totalMult := by
    rw [← pow_totalMultExp μ hq]
    exact Nat.pow_pos (by omega : 0 < q)
  constructor
  · rw [pow_totalMultExp μ hq, mem_conjugate_parts_iff_exists_colLen]
    exact ⟨hpos, 0, YoungDiagram.colLen_zero_ofPartition μ.partition⟩
  · intro i hi
    rw [mem_conjugate_parts_iff_exists_colLen] at hi
    obtain ⟨_, j, hj⟩ := hi
    have hle : q ^ i ≤ q ^ μ.totalMultExp hq := by
      calc
        q ^ i = (YoungDiagram.ofPartition μ.partition).colLen j := hj.symm
        _ ≤ (YoungDiagram.ofPartition μ.partition).colLen 0 :=
          (YoungDiagram.ofPartition μ.partition).colLen_anti 0 j (Nat.zero_le j)
        _ = μ.totalMult := YoungDiagram.colLen_zero_ofPartition μ.partition
        _ = q ^ μ.totalMultExp hq := (pow_totalMultExp μ hq).symm
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hle

/-- For `2 ≤ m`, the total-multiplicity exponent of `μ.conjugate` equals `μ.maxExp`. -/
theorem conjugate_totalMultExp_eq_maxExp {m q : ℕ} (hm : 2 ≤ m)
    (μ : ConjAryPartition m q) :
    μ.conjugate.totalMultExp hm = μ.maxExp := by
  have h := conjugate_maxExp_eq_totalMultExp hm μ.conjugate
  rw [conjugate_conjugate] at h
  exact h.symm

/-- The trivial conjugate `(m, q)`-ary partition `(1)_m` of `1`. -/
def trivial (m q : ℕ) : ConjAryPartition m q where
  size := 1
  partition := Nat.Partition.indiscrete 1
  size_pos := Nat.one_pos
  isMAry := isMAry_of_one m _
  isConjQAry := isMAry_of_one q _

/-- The size of the trivial partition `(1)_m` is `1`. -/
@[simp]
theorem size_trivial (m q : ℕ) : (trivial m q).size = 1 := by rfl

/-- The conjugate of the trivial partition `(1)_m` is the trivial partition `(1)_q`. -/
@[simp]
theorem conjugate_trivial (m q : ℕ) :
    (trivial m q).conjugate = trivial q m := by apply ext; simp [conjugate, trivial]

/-- For `2 ≤ m`, the largest exponent of the trivial partition `(1)_m` is `0`. -/
theorem maxExp_trivial {m q : ℕ} (hm : 2 ≤ m) : (trivial m q).maxExp = 0 := by
  rw [maxExp_def]
  dsimp only [trivial]
  rw [maxPowExp_eq_iff hm Nat.one_pos (isMAry_of_one m _)]
  constructor
  · simp
  · intro i hi
    simp only [Nat.Partition.partition_one_parts, Multiset.mem_singleton] at hi
    by_contra hne
    have hlt : 1 < m ^ i := Nat.one_lt_pow (by omega : i ≠ 0) (by omega : 1 < m)
    omega

/-- For `2 ≤ q`, the total-multiplicity exponent of the trivial partition `(1)_m` is `0`. -/
theorem totalMultExp_trivial {m q : ℕ} (hq : 2 ≤ q) :
    (trivial m q).totalMultExp hq = 0 := by
  rw [totalMultExp_eq_iff _ hq]; simp [totalMult_def, trivial]

/-- For `2 ≤ m`, the multiplicity of `m ^ i` in the trivial partition `(1)_m` is `1` if `i = 0`
and `0` otherwise. -/
theorem mult_trivial {m q : ℕ} (hm : 2 ≤ m) (i : ℕ) :
    (trivial m q).mult i = if i = 0 then 1 else 0 := by
  rw [mult_def, powMultiplicity_def]
  dsimp only [trivial]
  rw [Nat.Partition.partition_one_parts]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, show m ≠ 1 by omega]

/-- The total number of parts of the trivial partition `(1)_m` is `1`. -/
theorem totalMult_trivial (m q : ℕ) :
    (trivial m q).totalMult = 1 := by simp [totalMult_def, trivial]

/-- Construct a `ConjAryPartition m q` from a multiplicity sequence `a`, top exponent `k` with
`0 < a k`, and the partial-sum power condition. -/
def ofPowMults {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k)
    (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) : ConjAryPartition m q where
  size := ∑ i ∈ Finset.range (k + 1), a i * m ^ i
  partition := Papers.arxiv_2609_08799.ofPowMults (by omega : 1 ≤ m) k a
  size_pos := lt_of_lt_of_le (Nat.mul_pos hak (Nat.pow_pos (by omega : 0 < m)))
    (Finset.single_le_sum (f := fun i ↦ a i * m ^ i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  isMAry := isMAry_ofPowMults (by omega : 1 ≤ m) k a
  isConjQAry := ((isConjMAry_ofPowMults_iff hm k a hak).mpr hsum).conjugate_isMAry

/-- The size of `ConjAryPartition.ofPowMults` is `∑ i ∈ Finset.range (k + 1), a i * m ^ i`. -/
@[simp]
theorem ofPowMults_size {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k)
    (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) :
    (ofPowMults hm k a hak hsum).size = ∑ i ∈ Finset.range (k + 1), a i * m ^ i := by rfl

/-- The multiplicity of `m ^ i` in `ConjAryPartition.ofPowMults` is `a i` for `i ≤ k` and `0`
otherwise. -/
theorem ofPowMults_mult {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k)
    (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) (i : ℕ) :
    (ofPowMults hm k a hak hsum).mult i = if i ≤ k then a i else 0 :=
  powMultiplicity_ofPowMults hm k a i

/-- The largest exponent in `ConjAryPartition.ofPowMults` is `k`. -/
theorem ofPowMults_maxExp {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k)
    (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) :
    (ofPowMults hm k a hak hsum).maxExp = k :=
  maxPowExp_ofPowMults hm k a hak

/-- The total number of parts of `ConjAryPartition.ofPowMults` is
`∑ i ∈ Finset.range (k + 1), a i`. -/
theorem ofPowMults_totalMult {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k)
    (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) :
    (ofPowMults hm k a hak hsum).totalMult = ∑ i ∈ Finset.range (k + 1), a i :=
  card_parts_ofPowMults (by omega : 1 ≤ m) k a

/-- Equivalence between conjugate `(m, q)`-ary partitions of fixed positive size `n` and the
subtype `{ p : Nat.Partition n // IsConjMAry m q p }`. -/
def equivSubtype (m q n : ℕ) (hn : 0 < n) :
    { μ : ConjAryPartition m q // μ.size = n } ≃
      { p : Nat.Partition n // IsConjMAry m q p } where
  toFun x :=
    ⟨Equiv.cast (congrArg Nat.Partition x.2) x.1.partition, by
      rcases x with ⟨⟨s, p, _, hm, hq⟩, rfl⟩
      exact isConjMAry_def.mpr ⟨hm, hq⟩⟩
  invFun p := ⟨⟨n, p.1, hn, p.2.isMAry, p.2.conjugate_isMAry⟩, rfl⟩
  left_inv x := by rcases x with ⟨⟨s, p, _, hm, hq⟩, rfl⟩; rfl
  right_inv p := by rcases p with ⟨p, hp⟩; rfl

@[simp]
theorem equivSubtype_apply_parts {m q n : ℕ} (hn : 0 < n)
    (x : { μ : ConjAryPartition m q // μ.size = n }) :
    (equivSubtype m q n hn x).1.parts = x.1.partition.parts := by
  rcases x with ⟨⟨s, p, _, hm, hq⟩, rfl⟩
  rfl

@[simp]
theorem equivSubtype_symm_apply_parts {m q n : ℕ} (hn : 0 < n)
    (p : { p : Nat.Partition n // IsConjMAry m q p }) :
    ((equivSubtype m q n hn).symm p).1.partition.parts = p.1.parts := by rfl

section OperatorAlphabets

/-- Generating operators of the `(R, M)` pair. -/
inductive RMOp : Type
  | R
  | M
  deriving DecidableEq, Repr

/-- Swap `RMOp.R` and `RMOp.M`. -/
@[expose]
def RMOp.swap : RMOp → RMOp
  | .R => .M
  | .M => .R

@[simp]
theorem RMOp.swap_R : RMOp.swap .R = .M := rfl

@[simp]
theorem RMOp.swap_M : RMOp.swap .M = .R := rfl

@[simp]
theorem RMOp.swap_swap (op : RMOp) : op.swap.swap = op := by cases op <;> rfl

/-- `RMOp.swap` is injective. -/
theorem RMOp.swap_injective : Function.Injective RMOp.swap := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Generating operators of the `(S, J)` pair. -/
inductive SJOp : Type
  | S
  | J
  deriving DecidableEq, Repr

/-- Map `RMOp` to its conjugate dual `SJOp` (`R ↦ S`, `M ↦ J`). -/
@[expose]
def rmToSJ : RMOp → SJOp
  | .R => .S
  | .M => .J

/-- Map `SJOp` back to `RMOp` (`S ↦ R`, `J ↦ M`). -/
@[expose]
def sjToRM : SJOp → RMOp
  | .S => .R
  | .J => .M

@[simp]
theorem rmToSJ_R : rmToSJ .R = .S := rfl

@[simp]
theorem rmToSJ_M : rmToSJ .M = .J := rfl

@[simp]
theorem sjToRM_S : sjToRM .S = .R := rfl

@[simp]
theorem sjToRM_J : sjToRM .J = .M := rfl

@[simp]
theorem sjToRM_rmToSJ (op : RMOp) : sjToRM (rmToSJ op) = op := by cases op <;> rfl

@[simp]
theorem rmToSJ_sjToRM (op : SJOp) : rmToSJ (sjToRM op) = op := by cases op <;> rfl

@[simp]
theorem count_M_replicate_R (t : ℕ) :
    (List.replicate t RMOp.R).count .M = 0 := by rw [List.count_replicate]; rfl

/-- The count of `RMOp.M` in `List.replicate s RMOp.M` equals `s`. -/
theorem count_M_replicate_M (s : ℕ) :
    (List.replicate s RMOp.M).count .M = s := by rw [List.count_replicate]; rfl

@[simp]
theorem count_R_replicate_M (s : ℕ) :
    (List.replicate s RMOp.M).count .R = 0 := by rw [List.count_replicate]; rfl

/-- The count of `RMOp.R` in `List.replicate t RMOp.R` equals `t`. -/
theorem count_R_replicate_R (t : ℕ) :
    (List.replicate t RMOp.R).count .R = t := by rw [List.count_replicate]; rfl

end OperatorAlphabets

section Examples

private lemma colLen_ofPowMults_zero {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ)
    (hak : 0 < a k) (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) :
    (YoungDiagram.ofPartition (ofPowMults hm k a hak hsum).partition).colLen 0 =
      ∑ i ∈ Finset.Icc 0 k, a i := by
  rw [colLen_ofPartition_zero_of_isMAry hm (ofPowMults hm k a hak hsum).isMAry,
    ← maxExp_def, ofPowMults_maxExp]
  exact partialPowSum_ofPowMults hm k a 0

private lemma colLen_ofPowMults_between {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ)
    (hak : 0 < a k) (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t)
    {r j : ℕ} (hr1 : 1 ≤ r) (hj1 : m ^ (r - 1) ≤ j) (hj2 : j < m ^ r) :
    (YoungDiagram.ofPartition (ofPowMults hm k a hak hsum).partition).colLen j =
      ∑ i ∈ Finset.Icc r k, a i := by
  rw [colLen_ofPartition_of_isMAry_between hm (ofPowMults hm k a hak hsum).isMAry hr1 hj1 hj2,
    ← maxExp_def, ofPowMults_maxExp]
  exact partialPowSum_ofPowMults hm k a r

private lemma conjugate_mult_of_colLen {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q)
    {k : ℕ} (hmax : μ.maxExp = k) {f : ℕ → ℕ}
    (hcol : ∀ j < m ^ k, (YoungDiagram.ofPartition μ.partition).colLen j = f j)
    (hq : 1 ≤ q) (i : ℕ) :
    μ.conjugate.mult i = ((Finset.range (m ^ k)).filter fun j ↦ f j = q ^ i).card := by
  rw [mult_def, powMultiplicity_def, conjugate_partition_parts,
    count_conjugate_parts_eq hm μ.isMAry (Nat.pow_pos (by omega)), ← maxExp_def, hmax]
  exact congrArg Finset.card
    (Finset.filter_congr fun j hj ↦ by rw [hcol j (Finset.mem_range.mp hj)])

private lemma card_filter_eq_zero_of_lt {n : ℕ} {f : ℕ → ℕ} {b : ℕ}
    (hf : ∀ j < n, f j < b) : ((Finset.range n).filter fun j ↦ f j = b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j hj ↦ (hf j (Finset.mem_range.mp hj)).ne

/-- Concrete example: `(1, 2, 0)_3` is a `3`-ary CMP of `15` whose conjugate is `(3, 6)_3`. -/
theorem example_3_ary_15 :
    ∃ μ : ConjAryPartition 3 3,
      μ.size = 15 ∧
      (∀ i, μ.mult i = match i with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 0) ∧
      (∀ i, μ.conjugate.mult i = match i with | 0 => 6 | 1 => 3 | _ => 0) := by
  let a : ℕ → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 0
  have hsum : ∀ r ≤ 2, ∃ t : ℕ, ∑ i ∈ Finset.Icc r 2, a i = 3 ^ t := fun r hr ↦ by
    rcases r with _ | _ | _ | r <;>
      [exact ⟨1, by decide⟩; exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; omega]
  let μ : ConjAryPartition 3 3 := ofPowMults (by omega) 2 a (by simp [a]) hsum
  refine ⟨μ, by simp [μ, ofPowMults_size, a, Finset.sum_range_succ], ?_, ?_⟩
  · intro i; rw [ofPowMults_mult]; rcases i with _ | _ | _ | i <;> simp [a]
  · intro i
    have hcol : ∀ j < 3 ^ 2, (YoungDiagram.ofPartition μ.partition).colLen j =
        if j < 3 then 3 else 1 := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; rw [colLen_ofPowMults_zero (by omega) 2 a (by simp [a]) hsum]; decide
      · by_cases hj3 : j < 3
        · simp only [hj3, ↓reduceIte]
          rw [colLen_ofPowMults_between (by omega) 2 a (by simp [a]) hsum (r := 1)
            (by omega) (by omega) hj3]; decide
        · simp only [hj3, ↓reduceIte]
          rw [colLen_ofPowMults_between (by omega) 2 a (by simp [a]) hsum (r := 2)
            (by omega) (by omega) hj]; decide
    rw [conjugate_mult_of_colLen (by omega) μ (ofPowMults_maxExp _ _ _ _ _) hcol (by omega) i]
    rcases i with _ | _ | i <;> [decide; decide; skip]
    exact card_filter_eq_zero_of_lt fun j _ ↦ by
      have hpos : 0 < 3 ^ i := Nat.pow_pos (by omega)
      split_ifs <;> omega

/-- Concrete example: `(16, 0)_4` is a `4`-ary CMP of `64` whose conjugate is `(4, 0, 0)_4`. -/
theorem example_4_ary_64 :
    ∃ μ : ConjAryPartition 4 4,
      μ.size = 64 ∧
      (∀ i, μ.mult i = match i with | 0 => 0 | 1 => 16 | _ => 0) ∧
      (∀ i, μ.conjugate.mult i = match i with | 0 => 0 | 1 => 0 | 2 => 4 | _ => 0) := by
  let a : ℕ → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 16 | _ => 0
  have hsum : ∀ r ≤ 1, ∃ t : ℕ, ∑ i ∈ Finset.Icc r 1, a i = 4 ^ t := fun r hr ↦ by
    rcases r with _ | _ | r <;> [exact ⟨2, by decide⟩; exact ⟨2, by decide⟩; omega]
  let μ : ConjAryPartition 4 4 := ofPowMults (by omega) 1 a (by simp [a]) hsum
  refine ⟨μ, by simp [μ, ofPowMults_size, a, Finset.sum_range_succ], ?_, ?_⟩
  · intro i; rw [ofPowMults_mult]; rcases i with _ | _ | i <;> simp [a]
  · intro i
    have hcol : ∀ j < 4 ^ 1, (YoungDiagram.ofPartition μ.partition).colLen j = 16 := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; rw [colLen_ofPowMults_zero (by omega) 1 a (by simp [a]) hsum]; decide
      · rw [colLen_ofPowMults_between (by omega) 1 a (by simp [a]) hsum (r := 1)
          (by omega) (by omega) hj]; decide
    rw [conjugate_mult_of_colLen (by omega) μ (ofPowMults_maxExp _ _ _ _ _) hcol (by omega) i]
    rcases i with _ | _ | _ | i <;> [simp; simp; simp; skip]
    exact card_filter_eq_zero_of_lt fun _ _ ↦ by
      have hpos : 0 < 4 ^ i := Nat.pow_pos (by omega)
      omega

/-- Concrete example: `(2, 6)_3` is a conjugate `(3, 2)`-ary partition of `12` whose conjugate is
`(1, 0, 2, 0)_2`. -/
theorem example_3_2_ary_12 :
    ∃ μ : ConjAryPartition 3 2,
      μ.size = 12 ∧
      (∀ i, μ.mult i = match i with | 0 => 6 | 1 => 2 | _ => 0) ∧
      (∀ i, μ.conjugate.mult i = match i with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | _ => 0) := by
  let a : ℕ → ℕ := fun i ↦ match i with | 0 => 6 | 1 => 2 | _ => 0
  have hsum : ∀ r ≤ 1, ∃ t : ℕ, ∑ i ∈ Finset.Icc r 1, a i = 2 ^ t := fun r hr ↦ by
    rcases r with _ | _ | r <;> [exact ⟨3, by decide⟩; exact ⟨1, by decide⟩; omega]
  let μ : ConjAryPartition 3 2 := ofPowMults (by omega) 1 a (by simp [a]) hsum
  refine ⟨μ, by simp [μ, ofPowMults_size, a, Finset.sum_range_succ], ?_, ?_⟩
  · intro i; rw [ofPowMults_mult]; rcases i with _ | _ | i <;> simp [a]
  · intro i
    have hcol : ∀ j < 3 ^ 1, (YoungDiagram.ofPartition μ.partition).colLen j =
        if j = 0 then 8 else 2 := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]
        rw [colLen_ofPowMults_zero (by omega) 1 a (by simp [a]) hsum]; decide
      · simp only [hj0, ↓reduceIte]
        rw [colLen_ofPowMults_between (by omega) 1 a (by simp [a]) hsum (r := 1)
          (by omega) (by omega) hj]; decide
    rw [conjugate_mult_of_colLen (by omega) μ (ofPowMults_maxExp _ _ _ _ _) hcol (by omega) i]
    rcases i with _ | _ | _ | _ | i <;> [decide; decide; decide; decide; skip]
    exact card_filter_eq_zero_of_lt fun j _ ↦ by
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      split_ifs <;> omega

end Examples

end ConjAryPartition

end Papers.arxiv_2609_08799
