module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Partition-Theoretic Definitions for Prime, Power, and Plane Partitions

Definitions and basic structural APIs for the partition counting functions and asymptotic
constants introduced in Section 1 of Asaf Cohen Antonir and Asaf Shapira,
*An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`).

## Main declarations

- Unrestricted and prime integer partitions:
  - `Papers.arxiv_2606_06068.partitionCount`,
    `Papers.arxiv_2606_06068.one_le_partitionCount`.
  - `Papers.arxiv_2606_06068.primePartitionCount`,
    `Papers.arxiv_2606_06068.one_le_primePartitionCount_of_ne_one`.
- Generalized $\sigma$-restricted partitions:
  - `Papers.arxiv_2606_06068.SigmaPartition`, `Papers.arxiv_2606_06068.equivSortedList`,
    `Papers.arxiv_2606_06068.sigmaPartitionCard`, `Papers.arxiv_2606_06068.sigmaPartitionCount`,
    `Papers.arxiv_2606_06068.finite_sigmaPartition`,
    `Papers.arxiv_2606_06068.finite_sigmaPartition_of_tendsto`,
    `Papers.arxiv_2606_06068.sigmaPartitionCard_eq_coe_sigmaPartitionCount`,
    `Papers.arxiv_2606_06068.sigmaPartitionCount_eq_restrictedCount_of_strictMono`.
- Prime and $d$-th power sequences and partition counts:
  - `Papers.arxiv_2606_06068.primeSeq`, `Papers.arxiv_2606_06068.strictMono_primeSeq`,
    `Papers.arxiv_2606_06068.range_primeSeq`, `Papers.arxiv_2606_06068.primeSeq_tendsto_atTop`,
    `Papers.arxiv_2606_06068.primePartitionCount_eq_sigmaPartitionCount`.
  - `Papers.arxiv_2606_06068.powerSeq`, `Papers.arxiv_2606_06068.monotone_powerSeq`,
    `Papers.arxiv_2606_06068.powerSeq_tendsto_atTop`, `Papers.arxiv_2606_06068.powerSeq_nat`,
    `Papers.arxiv_2606_06068.powerPartitionCount`,
    `Papers.arxiv_2606_06068.one_le_powerPartitionCount`,
    `Papers.arxiv_2606_06068.powerPartitionCount_one_eq_partitionCount`,
    `Papers.arxiv_2606_06068.powerPartitionCount_nat_eq_restrictedCount`,
    `Papers.arxiv_2606_06068.powerPartitionConst`,
    `Papers.arxiv_2606_06068.powerPartitionConst_pos`,
    `Papers.arxiv_2606_06068.powerPartitionConst_one`,
    `Papers.arxiv_2606_06068.riemannZeta_re_eq_tsum`,
    `Papers.arxiv_2606_06068.riemannZeta_three_re_eq_tsum`.
- Plane partitions:
  - `Papers.arxiv_2606_06068.planePartitionCount`,
    `Papers.arxiv_2606_06068.one_le_planePartitionCount`,
    `Papers.arxiv_2606_06068.planePartitionConst`,
    `Papers.arxiv_2606_06068.planePartitionConst_pos`.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 1:
  - $p(n)$: `Papers.arxiv_2606_06068.partitionCount`.
  - $p_A(n)$: `Nat.Partition.restrictedCount` (reused from
    `PaperLib.Combinatorics.Partition.Restricted`).
  - $pp(n) = p_{\mathcal{P}}(n)$: `Papers.arxiv_2606_06068.primePartitionCount`.
  - $p_\sigma(n)$: `Papers.arxiv_2606_06068.SigmaPartition`,
    `Papers.arxiv_2606_06068.sigmaPartitionCard`, `Papers.arxiv_2606_06068.sigmaPartitionCount`.
  - $p_d(n)$ and $c_d$: `Papers.arxiv_2606_06068.powerSeq`,
    `Papers.arxiv_2606_06068.powerPartitionCount`,
    `Papers.arxiv_2606_06068.powerPartitionConst`.
  - $\mathrm{PL}(n)$ and $(27\zeta(3)/4)^{1/3}$:
    `Papers.arxiv_2606_06068.planePartitionCount`,
    `Papers.arxiv_2606_06068.planePartitionConst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06068

open Nat.Partition

/-! ### Unrestricted and prime partitions -/

/-- The unrestricted integer partition function $p(n)$, counting partitions of $n$. -/
noncomputable def partitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Explicit cardinality formula for `partitionCount`. -/
theorem partitionCount_def (n : ℕ) :
    partitionCount n = Fintype.card (Nat.Partition n) := by rfl

/-- There is $1$ partition of $0$. -/
@[simp] theorem partitionCount_zero : partitionCount 0 = 1 := by
  exact Fintype.card_unique

/-- There is $1$ partition of $1$. -/
@[simp] theorem partitionCount_one : partitionCount 1 = 1 := by
  exact Fintype.card_unique

/-- Every nonnegative integer $n$ admits at least one partition. -/
theorem one_le_partitionCount (n : ℕ) : 1 ≤ partitionCount n := by
  exact Fintype.card_pos

/-- The prime partition function $pp(n) = p_{\mathcal{P}}(n)$, counting partitions of $n$ into
prime parts via `Nat.Partition.restrictedCount`. -/
noncomputable def primePartitionCount (n : ℕ) : ℕ :=
  Nat.Partition.restrictedCount {p : ℕ | p.Prime} n

/-- Explicit restricted-count formula for `primePartitionCount`. -/
theorem primePartitionCount_def (n : ℕ) :
    primePartitionCount n = Nat.Partition.restrictedCount {p : ℕ | p.Prime} n := by rfl

/-- There is $1$ prime partition of $0$ (the empty partition). -/
@[simp] theorem primePartitionCount_zero : primePartitionCount 0 = 1 := by
  exact Nat.Partition.restrictedCount_zero _

/-- There are $0$ prime partitions of $1$. -/
@[simp] theorem primePartitionCount_one : primePartitionCount 1 = 0 := by
  rw [primePartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
  have : IsEmpty {p : Nat.Partition 1 // ∀ a ∈ p.parts, a ∈ {q : ℕ | q.Prime}} :=
    ⟨fun p ↦ Nat.not_prime_one (p.2 1 (by simp))⟩
  exact Nat.card_of_isEmpty

/-- There is $1$ prime partition of $2$ (namely $2$). -/
@[simp] theorem primePartitionCount_two : primePartitionCount 2 = 1 := by
  rw [primePartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
  have hmem : ∀ a ∈ (indiscrete 2).parts, a ∈ {q : ℕ | q.Prime} := by
    intro a ha
    rw [indiscrete_parts (by decide), Multiset.mem_singleton] at ha
    simpa [ha] using Nat.prime_two
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨indiscrete 2, hmem⟩, fun p ↦ Subtype.ext ?_⟩
  ext1
  rw [indiscrete_parts (by decide)]
  have hpart : ∀ a ∈ p.1.parts, a = 2 := fun a ha ↦ by
    have hp : Nat.Prime a := p.2 a ha
    have hle : a ≤ 2 := p.1.le_of_mem_parts ha
    have hge : 2 ≤ a := hp.two_le
    omega
  have hrep : p.1.parts = Multiset.replicate p.1.parts.card 2 :=
    Multiset.eq_replicate_card.mpr hpart
  have hsum := congrArg Multiset.sum hrep
  rw [p.1.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hcard : p.1.parts.card = 1 := by omega
  rw [hrep, hcard, Multiset.replicate_one]

/-- There is $1$ prime partition of $3$ (namely $3$). -/
@[simp] theorem primePartitionCount_three : primePartitionCount 3 = 1 := by
  rw [primePartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
  have hmem : ∀ a ∈ (indiscrete 3).parts, a ∈ {q : ℕ | q.Prime} := by
    intro a ha
    rw [indiscrete_parts (by decide), Multiset.mem_singleton] at ha
    simpa [ha] using Nat.prime_three
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨indiscrete 3, hmem⟩, fun p ↦ Subtype.ext ?_⟩
  ext1
  rw [indiscrete_parts (by decide)]
  have hpart : ∀ a ∈ p.1.parts, a = 3 := fun a ha ↦ by
    have hp : Nat.Prime a := p.2 a ha
    have hle : a ≤ 3 := p.1.le_of_mem_parts ha
    have hge : 2 ≤ a := hp.two_le
    by_contra hne
    have ha2 : a = 2 := by omega
    subst ha2
    have hcons := congrArg Multiset.sum (Multiset.cons_erase ha)
    rw [p.1.parts_sum, Multiset.sum_cons] at hcons
    have h1 : (p.1.parts.erase 2).sum = 1 := by omega
    have hne0 : p.1.parts.erase 2 ≠ 0 := fun h0 ↦ by simp [h0] at h1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hbp : Nat.Prime b := p.2 b (Multiset.erase_subset 2 p.1.parts hb)
    have hble : b ≤ 1 := h1 ▸ Multiset.le_sum_of_mem hb
    have hbge : 2 ≤ b := hbp.two_le
    omega
  have hrep : p.1.parts = Multiset.replicate p.1.parts.card 3 :=
    Multiset.eq_replicate_card.mpr hpart
  have hsum := congrArg Multiset.sum hrep
  rw [p.1.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hcard : p.1.parts.card = 1 := by omega
  rw [hrep, hcard, Multiset.replicate_one]

/-- There are $2$ prime partitions of $5$ (namely $5$ and $3 + 2$). -/
@[simp] theorem primePartitionCount_five : primePartitionCount 5 = 2 := by
  rw [primePartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
  let p5 : Nat.Partition 5 := indiscrete 5
  let p32 : Nat.Partition 5 := ⟨{3, 2}, by decide, by decide⟩
  have hp5 : ∀ a ∈ p5.parts, a ∈ {q : ℕ | q.Prime} := fun a ha ↦ by
    rw [indiscrete_parts (by decide), Multiset.mem_singleton] at ha
    simpa [ha] using Nat.prime_five
  have hp32 : ∀ a ∈ p32.parts, a ∈ {q : ℕ | q.Prime} := fun a ha ↦ by
    simp only [p32, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.prime_three
    · exact Nat.prime_two
  have hne : (⟨p5, hp5⟩ : {p : Nat.Partition 5 // ∀ a ∈ p.parts, a ∈ {q : ℕ | q.Prime}}) ≠
      ⟨p32, hp32⟩ := fun h ↦ by
    have hparts : p5.parts = p32.parts := congrArg (fun x ↦ x.1.parts) h
    have hmem : (5 : ℕ) ∈ p32.parts := hparts ▸ by simp [p5]
    simp [p32] at hmem
  refine Nat.card_eq_two_iff.mpr
    ⟨⟨p5, hp5⟩, ⟨p32, hp32⟩, hne, Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h5 : 5 ∈ p.1.parts
  · left
    apply Subtype.ext
    ext1
    have hcons := congrArg Multiset.sum (Multiset.cons_erase h5)
    rw [p.1.parts_sum, Multiset.sum_cons] at hcons
    have h0 : (p.1.parts.erase 5).sum = 0 := by omega
    have he : p.1.parts.erase 5 = 0 := Multiset.eq_zero_of_forall_notMem fun b hb ↦ by
      have hpos := p.1.parts_pos (Multiset.erase_subset 5 p.1.parts hb)
      have hble : b ≤ 0 := h0 ▸ Multiset.le_sum_of_mem hb
      omega
    have hparts : p.1.parts = {5} := by
      rw [← Multiset.cons_erase h5, he]
      rfl
    simpa [p5, indiscrete_parts] using hparts
  · right
    have h3 : 3 ∈ p.1.parts := by
      by_contra h3
      have honly2 : ∀ a ∈ p.1.parts, a = 2 := fun a ha ↦ by
        have hp : Nat.Prime a := p.2 a ha
        have hle : a ≤ 5 := p.1.le_of_mem_parts ha
        have h4 : a ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
        have hge : 2 ≤ a := hp.two_le
        have hne5 : a ≠ 5 := fun h5' ↦ h5 (h5' ▸ ha)
        have hne3 : a ≠ 3 := fun h3' ↦ h3 (h3' ▸ ha)
        omega
      have hrep := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr honly2)
      rw [p.1.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hrep
      omega
    have hcons := congrArg Multiset.sum (Multiset.cons_erase h3)
    rw [p.1.parts_sum, Multiset.sum_cons] at hcons
    have hsum2 : (p.1.parts.erase 3).sum = 2 := by omega
    have honly2 : ∀ b ∈ p.1.parts.erase 3, b = 2 := fun b hb ↦ by
      have hbp : Nat.Prime b := p.2 b (Multiset.erase_subset 3 p.1.parts hb)
      have hble : b ≤ 2 := hsum2 ▸ Multiset.le_sum_of_mem hb
      have hbge : 2 ≤ b := hbp.two_le
      omega
    have hrep := Multiset.eq_replicate_card.mpr honly2
    have hcard : (p.1.parts.erase 3).card = 1 := by
      have hs := congrArg Multiset.sum hrep
      rw [hsum2, Multiset.sum_replicate, smul_eq_mul] at hs
      omega
    rw [hcard, Multiset.replicate_one] at hrep
    apply Subtype.ext
    ext1
    rw [← Multiset.cons_erase h3, hrep]
    rfl

/-- Every natural number $n \neq 1$ has at least one prime partition, constructed using sums
$2 + \cdots + 2$ when $n$ is even and $3 + 2 + \cdots + 2$ when $n \ge 3$ is odd. -/
theorem one_le_primePartitionCount_of_ne_one : ∀ n : ℕ, n ≠ 1 → 1 ≤ primePartitionCount n
  | 0, _ => by simp
  | 1, hn => absurd rfl hn
  | n + 2, _ => by
    rw [primePartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
    rcases Nat.even_or_odd (n + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · let hp : Nat.Partition (n + 2) :=
        ⟨Multiset.replicate k 2, fun {a} ha ↦ by
          rw [Multiset.mem_replicate] at ha; omega,
          by rw [Multiset.sum_replicate, smul_eq_mul]; omega⟩
      have hmem : ∀ a ∈ hp.parts, a ∈ {q : ℕ | q.Prime} := fun a ha ↦ by
        change a ∈ Multiset.replicate k 2 at ha
        rw [Multiset.mem_replicate] at ha
        simpa [ha.2] using Nat.prime_two
      have : Nonempty {p : Nat.Partition (n + 2) // ∀ a ∈ p.parts, a ∈ {q : ℕ | q.Prime}} :=
        ⟨⟨hp, hmem⟩⟩
      exact Nat.card_pos
    · have hkpos : 1 ≤ k := by omega
      let hp : Nat.Partition (n + 2) :=
        ⟨3 ::ₘ Multiset.replicate (k - 1) 2, fun {a} ha ↦ by
          rw [Multiset.mem_cons, Multiset.mem_replicate] at ha
          rcases ha with rfl | ha <;> omega,
          by
            rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
            omega⟩
      have hmem : ∀ a ∈ hp.parts, a ∈ {q : ℕ | q.Prime} := fun a ha ↦ by
        change a ∈ 3 ::ₘ Multiset.replicate (k - 1) 2 at ha
        rw [Multiset.mem_cons, Multiset.mem_replicate] at ha
        rcases ha with rfl | ha
        · exact Nat.prime_three
        · simpa [ha.2] using Nat.prime_two
      have : Nonempty {p : Nat.Partition (n + 2) // ∀ a ∈ p.parts, a ∈ {q : ℕ | q.Prime}} :=
        ⟨⟨hp, hmem⟩⟩
      exact Nat.card_pos

/-! ### Generalized $\sigma$-restricted partitions -/

/-- A $\sigma$-restricted partition of $n$, represented as a finite multiset of positive integer
indices $a \in \mathbb{N}_+$ whose $\sigma$-images sum to $n$. -/
@[expose] def SigmaPartition (σ : ℕ+ → ℕ+) (n : ℕ) : Type :=
  {m : Multiset ℕ+ // (m.map fun a ↦ (σ a : ℕ)).sum = n}

/-- Explicit subtype characterization of `SigmaPartition`. -/
theorem sigmaPartition_def (σ : ℕ+ → ℕ+) (n : ℕ) :
    SigmaPartition σ n = {m : Multiset ℕ+ // (m.map fun a ↦ (σ a : ℕ)).sum = n} := by rfl

/-- Bijection between `SigmaPartition σ n` and non-decreasing finite sequences
$a_1 \le a_2 \le \dots \le a_k$ in $\mathbb{N}_+$ satisfying $\sum_{i=1}^k \sigma(a_i) = n$. -/
def equivSortedList (σ : ℕ+ → ℕ+) (n : ℕ) :
    SigmaPartition σ n ≃
      {l : List ℕ+ // l.Pairwise (· ≤ ·) ∧ (l.map fun a ↦ (σ a : ℕ)).sum = n} where
  toFun m :=
    ⟨m.1.sort (· ≤ ·), Multiset.pairwise_sort m.1 (· ≤ ·), by
      have hs : ((m.1.sort (· ≤ ·) : List ℕ+) : Multiset ℕ+) = m.1 :=
        Multiset.sort_eq m.1 (· ≤ ·)
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hs]
      exact m.2⟩
  invFun l :=
    ⟨(l.1 : Multiset ℕ+), by
      rw [Multiset.map_coe, Multiset.sum_coe]
      exact l.2.2⟩
  left_inv m := Subtype.ext (Multiset.sort_eq m.1 (· ≤ ·))
  right_inv l := Subtype.ext (by
    dsimp only
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) l.2.1)

/-- The underlying sorted list of `equivSortedList σ n m` is `m.1.sort (· ≤ ·)`. -/
@[simp, grind =] theorem equivSortedList_apply (σ : ℕ+ → ℕ+) (n : ℕ) (m : SigmaPartition σ n) :
    (equivSortedList σ n m).1 = m.1.sort (· ≤ ·) := by rfl

/-- The underlying multiset of `(equivSortedList σ n).symm l` is `(l.1 : Multiset ℕ+)`. -/
@[simp, grind =] theorem equivSortedList_symm_apply (σ : ℕ+ → ℕ+) (n : ℕ)
    (l : {l : List ℕ+ // l.Pairwise (· ≤ ·) ∧ (l.map fun a ↦ (σ a : ℕ)).sum = n}) :
    ((equivSortedList σ n).symm l).1 = (l.1 : Multiset ℕ+) := by rfl

/-- Extended-natural cardinality of $\sigma$-restricted partitions of $n$. -/
noncomputable def sigmaPartitionCard (σ : ℕ+ → ℕ+) (n : ℕ) : ℕ∞ :=
  ENat.card (SigmaPartition σ n)

/-- Explicit cardinality formula for `sigmaPartitionCard`. -/
theorem sigmaPartitionCard_def (σ : ℕ+ → ℕ+) (n : ℕ) :
    sigmaPartitionCard σ n = ENat.card (SigmaPartition σ n) := by rfl

private lemma sigmaPartition_zero_eq_zero (σ : ℕ+ → ℕ+) (m : SigmaPartition σ 0) : m.1 = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
  have hmem : (σ a : ℕ) ∈ m.1.map fun b ↦ (σ b : ℕ) := Multiset.mem_map_of_mem _ ha
  have hle : (σ a : ℕ) ≤ 0 := m.2 ▸ Multiset.le_sum_of_mem hmem
  exact absurd hle (not_le_of_gt (σ a).pos)

/-- For every $\sigma : \mathbb{N}_+ \to \mathbb{N}_+$, the unique $\sigma$-partition of $0$
is the empty multiset, so `sigmaPartitionCard σ 0 = 1`. -/
@[simp] theorem sigmaPartitionCard_zero (σ : ℕ+ → ℕ+) : sigmaPartitionCard σ 0 = 1 := by
  have : Unique (SigmaPartition σ 0) :=
    ⟨⟨0, by simp⟩, fun m ↦ Subtype.ext (sigmaPartition_zero_eq_zero σ m)⟩
  simp [sigmaPartitionCard_def]

/-- The $\sigma$-restricted partition function $p_\sigma(n)$, counting $\sigma$-partitions of
$n$ (returning $0$ if infinitely many exist). -/
noncomputable def sigmaPartitionCount (σ : ℕ+ → ℕ+) (n : ℕ) : ℕ :=
  Nat.card (SigmaPartition σ n)

/-- Explicit cardinality formula for `sigmaPartitionCount`. -/
theorem sigmaPartitionCount_def (σ : ℕ+ → ℕ+) (n : ℕ) :
    sigmaPartitionCount σ n = Nat.card (SigmaPartition σ n) := by rfl

/-- For every $\sigma : \mathbb{N}_+ \to \mathbb{N}_+$, `sigmaPartitionCount σ 0 = 1`. -/
@[simp] theorem sigmaPartitionCount_zero (σ : ℕ+ → ℕ+) : sigmaPartitionCount σ 0 = 1 := by
  have : Unique (SigmaPartition σ 0) :=
    ⟨⟨0, by simp⟩, fun m ↦ Subtype.ext (sigmaPartition_zero_eq_zero σ m)⟩
  exact Nat.card_unique

/-- Whenever every sublevel set $\{s \in \mathbb{N}_+ \mid \sigma(s) \le m\}$ is finite,
there are only finitely many $\sigma$-partitions of $n$. -/
theorem finite_sigmaPartition {σ : ℕ+ → ℕ+}
    (hσ : ∀ m : ℕ, {s : ℕ+ | (σ s : ℕ) ≤ m}.Finite) (n : ℕ) :
    Finite (SigmaPartition σ n) := by
  have hfinT : Finite {s : ℕ+ // (σ s : ℕ) ≤ n} := hσ n
  have hcard_le (m : SigmaPartition σ n) : m.1.card ≤ n := by
    have hns : m.1.card • 1 ≤ (m.1.map fun a ↦ (σ a : ℕ)).sum := by
      rw [← Multiset.card_map (fun a ↦ (σ a : ℕ)) m.1]
      refine Multiset.card_nsmul_le_sum fun x hx ↦ ?_
      rw [Multiset.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact (σ a).pos
    simpa [m.2] using hns
  let f : SigmaPartition σ n → ({s : ℕ+ // (σ s : ℕ) ≤ n} → Fin (n + 1)) :=
    fun m s ↦ ⟨m.1.count s.1, Nat.lt_succ_of_le ((Multiset.count_le_card s.1 m.1).trans
      (hcard_le m))⟩
  refine Finite.of_injective f fun m₁ m₂ h ↦ ?_
  refine Subtype.ext (Multiset.ext.mpr fun s ↦ ?_)
  by_cases hs : (σ s : ℕ) ≤ n
  · exact congrArg Fin.val (congrFun h ⟨s, hs⟩)
  · have hm (m : SigmaPartition σ n) : s ∉ m.1 := fun hmem ↦ by
      have hle : (σ s : ℕ) ≤ n :=
        m.2 ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun a ↦ (σ a : ℕ)) hmem)
      exact hs hle
    rw [Multiset.count_eq_zero_of_notMem (hm m₁), Multiset.count_eq_zero_of_notMem (hm m₂)]

/-- Whenever $\sigma(s) \to \infty$ as $s \to \infty$, there are only finitely many
$\sigma$-partitions of any $n$. -/
theorem finite_sigmaPartition_of_tendsto {σ : ℕ+ → ℕ+}
    (hσ : Filter.Tendsto (fun s : ℕ+ ↦ (σ s : ℕ)) Filter.atTop Filter.atTop) (n : ℕ) :
    Finite (SigmaPartition σ n) := by
  refine finite_sigmaPartition (fun m ↦ ?_) n
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hσ (m + 1)
  have hsub : {s : ℕ+ | (σ s : ℕ) ≤ m} ⊆ PNat.val ⁻¹' Set.Iio (B : ℕ) := by
    intro s hs
    by_contra hnot
    have hge : B ≤ s := not_lt.mp hnot
    have := hB s hge
    simp only [Set.mem_ofPred_eq] at hs
    omega
  exact ((Set.finite_Iio (B : ℕ)).preimage PNat.coe_injective.injOn).subset hsub

/-- Under finite sublevel fibers, the extended cardinality `sigmaPartitionCard σ n` equals
the natural-number count `(sigmaPartitionCount σ n : ℕ∞)`. -/
theorem sigmaPartitionCard_eq_coe_sigmaPartitionCount {σ : ℕ+ → ℕ+}
    (hσ : ∀ m : ℕ, {s : ℕ+ | (σ s : ℕ) ≤ m}.Finite) (n : ℕ) :
    sigmaPartitionCard σ n = sigmaPartitionCount σ n := by
  have hfin : Finite (SigmaPartition σ n) := finite_sigmaPartition hσ n
  rw [sigmaPartitionCard_def, sigmaPartitionCount_def, ← ENat.toNat_card]
  exact (ENat.natCast_toNat ENat.card_lt_top_of_finite.ne).symm

/-- If $\sigma : \mathbb{N}_+ \to \mathbb{N}_+$ is strictly increasing, then $p_\sigma(n)$
equals the restricted partition function $p_A(n)$ for $A = \mathrm{range}(\sigma)$. -/
theorem sigmaPartitionCount_eq_restrictedCount_of_strictMono {σ : ℕ+ → ℕ+} (hσ : StrictMono σ)
    (n : ℕ) :
    sigmaPartitionCount σ n =
      Nat.Partition.restrictedCount (Set.range fun s : ℕ+ ↦ (σ s : ℕ)) n := by
  classical
  rw [sigmaPartitionCount_def, Nat.Partition.restrictedCount_def, Set.ncard_ofPred]
  have hinj : Function.Injective (fun s : ℕ+ ↦ (σ s : ℕ)) :=
    PNat.coe_injective.comp hσ.injective
  let inv : ℕ → ℕ+ := fun a ↦ if h : ∃ s : ℕ+, (σ s : ℕ) = a then h.choose else 1
  have hinv_spec (a : ℕ) (ha : a ∈ Set.range fun s : ℕ+ ↦ (σ s : ℕ)) : (σ (inv a) : ℕ) = a := by
    have hex : ∃ s : ℕ+, (σ s : ℕ) = a := ha
    simp only [inv, dite_eq_left hex]
    exact hex.choose_spec
  have hinv_left (s : ℕ+) : inv (σ s : ℕ) = s := by
    have hex : ∃ t : ℕ+, (σ t : ℕ) = (σ s : ℕ) := ⟨s, rfl⟩
    simp only [inv, dite_eq_left hex]
    exact hinj hex.choose_spec
  refine Nat.card_congr
    { toFun := fun m ↦
        ⟨⟨m.1.map fun a ↦ (σ a : ℕ), fun ha ↦ by
            rw [Multiset.mem_map] at ha
            obtain ⟨a, _, rfl⟩ := ha
            exact (σ a).pos, m.2⟩,
          fun a ha ↦ by
            rw [Multiset.mem_map] at ha
            obtain ⟨s, _, rfl⟩ := ha
            exact ⟨s, rfl⟩⟩
      invFun := fun p ↦
        ⟨p.1.parts.map inv, by
          rw [Multiset.map_map]
          have hmap : p.1.parts.map ((fun a ↦ (σ a : ℕ)) ∘ inv) = p.1.parts := by
            conv_rhs => rw [← Multiset.map_id p.1.parts]
            exact Multiset.map_congr rfl fun a ha ↦ hinv_spec a (p.2 a ha)
          rw [hmap, p.1.parts_sum]⟩
      left_inv := fun m ↦ by
        refine Subtype.ext ?_
        simp only [Multiset.map_map, Function.comp_def, hinv_left, Multiset.map_id']
      right_inv := fun p ↦ by
        refine Subtype.ext (Nat.Partition.ext ?_)
        simp only [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id p.1.parts]
        exact Multiset.map_congr rfl fun a ha ↦ hinv_spec a (p.2 a ha) }

/-! ### Prime sequence and prime-partition equivalence -/

/-- The strictly increasing enumeration of the prime numbers indexed by $\mathbb{N}_+$
(`primeSeq 1 = 2`, `primeSeq 2 = 3`, ...). -/
noncomputable def primeSeq : ℕ+ → ℕ+ :=
  fun s ↦ ⟨Nat.nth Nat.Prime ((s : ℕ) - 1), (Nat.prime_nth_prime ((s : ℕ) - 1)).pos⟩

/-- Explicit definition of `primeSeq`. -/
theorem primeSeq_def (s : ℕ+) :
    primeSeq s = ⟨Nat.nth Nat.Prime ((s : ℕ) - 1), (Nat.prime_nth_prime ((s : ℕ) - 1)).pos⟩ := by
  rfl

/-- Coercion of `primeSeq s` to `ℕ` is the `((s : ℕ) - 1)`-th prime. -/
@[simp, grind =] theorem coe_primeSeq (s : ℕ+) :
    (primeSeq s : ℕ) = Nat.nth Nat.Prime ((s : ℕ) - 1) := by rfl

/-- Every value of `primeSeq` is prime. -/
theorem prime_primeSeq (s : ℕ+) : (primeSeq s : ℕ).Prime := by
  exact Nat.prime_nth_prime _

/-- The first value of `primeSeq` is `2`. -/
@[simp] theorem primeSeq_one : primeSeq 1 = 2 := by
  apply PNat.eq
  simp

/-- `primeSeq` is strictly monotone on $\mathbb{N}_+$. -/
theorem strictMono_primeSeq : StrictMono primeSeq := by
  intro a b hab
  have hsub : (a : ℕ) - 1 < (b : ℕ) - 1 := by
    have ha : 1 ≤ (a : ℕ) := a.pos
    have hlt : (a : ℕ) < (b : ℕ) := hab
    omega
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hsub

/-- The range of `primeSeq` as a subset of $\mathbb{N}$ is the set of all primes. -/
theorem range_primeSeq : Set.range (fun s : ℕ+ ↦ (primeSeq s : ℕ)) = {p : ℕ | p.Prime} := by
  ext p
  simp only [Set.mem_range, coe_primeSeq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, rfl⟩
    exact Nat.prime_nth_prime _
  · intro hp
    refine ⟨⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩, ?_⟩
    simp [Nat.nth_count hp]

/-- `primeSeq` tends to `Filter.atTop` along `Filter.atTop`. -/
theorem primeSeq_tendsto_atTop :
    Filter.Tendsto (fun s : ℕ+ ↦ (primeSeq s : ℕ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨max N 1, by positivity⟩, fun s hs ↦ ?_⟩
  have hs_le : N ≤ (s : ℕ) := (le_max_left N 1).trans hs
  have hnth := Nat.add_two_le_nth_prime ((s : ℕ) - 1)
  have hs1 : 1 ≤ (s : ℕ) := s.pos
  rw [coe_primeSeq]
  omega

/-- The prime partition function $pp(n)$ coincides with the $\sigma$-restricted partition
count $p_{\sigma}(n)$ for $\sigma = \mathrm{primeSeq}$. -/
theorem primePartitionCount_eq_sigmaPartitionCount (n : ℕ) :
    primePartitionCount n = sigmaPartitionCount primeSeq n := by
  rw [primePartitionCount_def, sigmaPartitionCount_eq_restrictedCount_of_strictMono
    strictMono_primeSeq, range_primeSeq]

/-! ### Power sequence, $d$-th power partitions, and asymptotic constant -/

/-- The sequence $\sigma_d(s) = \lfloor s^d \rfloor : \mathbb{N}_+ \to \mathbb{N}_+$ for $d > 0$.
-/
noncomputable def powerSeq (d : ℝ) (hd : 0 < d) (s : ℕ+) : ℕ+ :=
  ⟨Nat.floor ((s : ℝ) ^ d), Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast s.pos) hd.le)⟩

/-- Explicit definition of `powerSeq`. -/
theorem powerSeq_def (d : ℝ) (hd : 0 < d) (s : ℕ+) :
    powerSeq d hd s =
      ⟨Nat.floor ((s : ℝ) ^ d),
        Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast s.pos) hd.le)⟩ := by rfl

/-- Coercion of `powerSeq d hd s` to `ℕ` is `⌊(s : ℝ) ^ d⌋₊`. -/
@[simp, grind =] theorem coe_powerSeq (d : ℝ) (hd : 0 < d) (s : ℕ+) :
    (powerSeq d hd s : ℕ) = Nat.floor ((s : ℝ) ^ d) := by rfl

/-- For every $d > 0$, `powerSeq d hd 1 = 1`. -/
@[simp] theorem powerSeq_one (d : ℝ) (hd : 0 < d) : powerSeq d hd 1 = 1 := by
  apply PNat.eq
  simp

/-- For every $d > 0$, `powerSeq d hd` is monotone (non-decreasing) on $\mathbb{N}_+$. -/
theorem monotone_powerSeq (d : ℝ) (hd : 0 < d) : Monotone (powerSeq d hd) := by
  intro a b hab
  change Nat.floor ((a : ℝ) ^ d) ≤ Nat.floor ((b : ℝ) ^ d)
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) hd.le)

/-- For every $d > 0$, `powerSeq d hd` tends to `Filter.atTop` along `Filter.atTop`. -/
theorem powerSeq_tendsto_atTop (d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun s : ℕ+ ↦ (powerSeq d hd s : ℕ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ?_
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hd) (N : ℝ)
  let B : ℕ+ := ⟨max (Nat.ceil M) 1, by positivity⟩
  refine ⟨B, fun s hs ↦ ?_⟩
  have hMs : M ≤ (s : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_left (Nat.ceil M) 1
    have h3 : (B : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  exact Nat.le_floor (hM (s : ℝ) hMs)

/-- When $d \ge 1$ is a natural number, `powerSeq (d : ℝ) _ s` equals `s ^ d`. -/
theorem powerSeq_nat (d : ℕ) (hd : 1 ≤ d) (s : ℕ+) :
    powerSeq (d : ℝ) (by positivity) s = s ^ d := by
  apply PNat.eq
  rw [coe_powerSeq, Real.rpow_natCast]
  norm_cast
  exact Nat.floor_natCast _

/-- The $d$-th power partition function $p_d(n) = p_{\sigma_d}(n)$ for $\sigma_d(s) = \lfloor
s^d \rfloor$ and $d > 0$. -/
noncomputable def powerPartitionCount (d : ℝ) (hd : 0 < d) (n : ℕ) : ℕ :=
  sigmaPartitionCount (powerSeq d hd) n

/-- Explicit $\sigma$-partition formula for `powerPartitionCount`. -/
theorem powerPartitionCount_def (d : ℝ) (hd : 0 < d) (n : ℕ) :
    powerPartitionCount d hd n = sigmaPartitionCount (powerSeq d hd) n := by rfl

/-- For every $d > 0$, `powerPartitionCount d hd 0 = 1`. -/
@[simp] theorem powerPartitionCount_zero (d : ℝ) (hd : 0 < d) :
    powerPartitionCount d hd 0 = 1 := by
  exact sigmaPartitionCount_zero _

/-- For every $d > 0$ and $n \in \mathbb{N}$, $1 \le p_d(n)$, witnessed by $1 + \cdots + 1$. -/
theorem one_le_powerPartitionCount (d : ℝ) (hd : 0 < d) (n : ℕ) :
    1 ≤ powerPartitionCount d hd n := by
  rw [powerPartitionCount_def, sigmaPartitionCount_def]
  have hfin : Finite (SigmaPartition (powerSeq d hd) n) :=
    finite_sigmaPartition_of_tendsto (powerSeq_tendsto_atTop d hd) n
  have hm : ((Multiset.replicate n (1 : ℕ+)).map fun a ↦ (powerSeq d hd a : ℕ)).sum = n := by
    simp
  have hne : Nonempty (SigmaPartition (powerSeq d hd) n) := ⟨⟨Multiset.replicate n 1, hm⟩⟩
  exact Nat.card_pos

/-- For $d = 1$, $p_1(n)$ agrees with the unrestricted partition function $p(n)$. -/
theorem powerPartitionCount_one_eq_partitionCount (n : ℕ) :
    powerPartitionCount 1 zero_lt_one n = partitionCount n := by
  have hseq (s : ℕ+) : powerSeq 1 zero_lt_one s = s := by
    simpa using powerSeq_nat 1 le_rfl s
  have hsm : StrictMono (powerSeq 1 zero_lt_one) := fun a b hab ↦ by
    simpa [hseq] using hab
  have hrng : Set.range (fun s : ℕ+ ↦ (powerSeq 1 zero_lt_one s : ℕ)) = {m : ℕ | 0 < m} := by
    ext m
    simp only [Set.mem_range, hseq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.pos, fun hm ↦ ⟨⟨m, hm⟩, rfl⟩⟩
  rw [powerPartitionCount_def, sigmaPartitionCount_eq_restrictedCount_of_strictMono hsm n, hrng,
    Nat.Partition.restrictedCount_def, Set.ncard_ofPred, partitionCount_def,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun p a ha ↦ p.parts_pos ha)

/-- When $d \ge 1$ is a positive integer, $p_d(n)$ equals the $A$-restricted partition function
$p_A(n)$ for $A = \{s^d \mid s \in \mathbb{N}_+\}$. -/
theorem powerPartitionCount_nat_eq_restrictedCount (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    powerPartitionCount (d : ℝ) (by positivity) n =
      Nat.Partition.restrictedCount (Set.range fun s : ℕ+ ↦ (s : ℕ) ^ d) n := by
  have hsm : StrictMono (powerSeq (d : ℝ) (by positivity)) := fun a b hab ↦ by
    rw [powerSeq_nat d hd a, powerSeq_nat d hd b]
    exact Nat.pow_lt_pow_left hab (by omega)
  have hrng : Set.range (fun s : ℕ+ ↦ (powerSeq (d : ℝ) (by positivity) s : ℕ)) =
      Set.range (fun s : ℕ+ ↦ (s : ℕ) ^ d) := by
    ext m
    simp [powerSeq_nat d hd]
  rw [powerPartitionCount_def, sigmaPartitionCount_eq_restrictedCount_of_strictMono hsm n, hrng]

/-- The asymptotic constant
$c_d = (d + 1)\left(\frac{1}{d} \cdot \Gamma\left(1 + \frac{1}{d}\right) \cdot
\zeta\left(1 + \frac{1}{d}\right)\right)^{d / (d + 1)}$
in the exponent of $\log p_d(n)$. -/
noncomputable def powerPartitionConst (d : ℝ) : ℝ :=
  (d + 1) *
    ((1 / d) * Real.Gamma (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) ^ (d / (d + 1))

/-- Explicit formula for `powerPartitionConst`. -/
theorem powerPartitionConst_def (d : ℝ) :
    powerPartitionConst d =
      (d + 1) *
        ((1 / d) * Real.Gamma (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) ^
          (d / (d + 1)) := by rfl

/-- Real Dirichlet series representation $\zeta(s) = \sum_{n=0}^\infty \frac{1}{(n+1)^s}$ for all
real $s > 1$. -/
theorem riemannZeta_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ s := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq.symm
  rw [Real.rpow_neg (by positivity), one_div]
  push_cast
  rfl

/-- Real Dirichlet series representation $\zeta(3) = \sum_{n=0}^\infty \frac{1}{(n+1)^3}$. -/
theorem riemannZeta_three_re_eq_tsum :
    (riemannZeta 3).re = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  have h := riemannZeta_re_eq_tsum (s := 3) (by norm_num)
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3] at h
  rw [h]
  refine tsum_congr fun n ↦ ?_
  norm_cast

/-- For every $d > 0$, the power-partition asymptotic constant $c_d$ is strictly positive. -/
theorem powerPartitionConst_pos {d : ℝ} (hd : 0 < d) : 0 < powerPartitionConst d := by
  rw [powerPartitionConst_def]
  have hs : 1 < 1 + 1 / d := by linarith [one_div_pos.mpr hd]
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hζ : 1 ≤ (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
    simpa using le_hasSum hsum 0 fun j _ ↦ by positivity
  have hΓ : 0 < Real.Gamma (1 + 1 / d) := Real.Gamma_pos_of_pos (by positivity)
  have hbase : 0 < (1 / d) * Real.Gamma (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
    positivity
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hbase _)

/-- At $d = 1$, `powerPartitionConst 1` equals Erdős's constant $\pi \sqrt{2 / 3}$. -/
theorem powerPartitionConst_one : powerPartitionConst 1 = Real.pi * Real.sqrt (2 / 3) := by
  rw [powerPartitionConst_def]
  have h1 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
  have h2 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  have hΓ : Real.Gamma 2 = 1 := by simp
  have hζ : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2c, riemannZeta_two, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [h1, h2, one_div_one, one_mul, hΓ, one_mul, hζ, ← Real.sqrt_eq_rpow]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  calc
    (1 + 1 : ℝ) * Real.sqrt (Real.pi ^ 2 / 6)
        = Real.sqrt (2 ^ 2) * Real.sqrt (Real.pi ^ 2 / 6) := by
          rw [Real.sqrt_sq (by norm_num)]; norm_num
    _ = Real.sqrt (2 ^ 2 * (Real.pi ^ 2 / 6)) := by
          rw [← Real.sqrt_mul (by positivity)]
    _ = Real.sqrt (Real.pi ^ 2 * (2 / 3)) := by ring_nf
    _ = Real.sqrt (Real.pi ^ 2) * Real.sqrt (2 / 3) := Real.sqrt_mul (sq_nonneg _) _
    _ = Real.pi * Real.sqrt (2 / 3) := by rw [Real.sqrt_sq hpi]

/-! ### Plane partition count and asymptotic constant -/

/-- The plane partition function $\mathrm{PL}(n)$, counting plane partitions of volume $n$. -/
noncomputable def planePartitionCount (n : ℕ) : ℕ :=
  Nat.card {π : PlanePartition // π.volume = n}

/-- Explicit cardinality formula for `planePartitionCount`. -/
theorem planePartitionCount_def (n : ℕ) :
    planePartitionCount n = Nat.card {π : PlanePartition // π.volume = n} := by rfl

/-- There is $1$ plane partition of volume $0$. -/
@[simp] theorem planePartitionCount_zero : planePartitionCount 0 = 1 := by
  exact PlanePartition.natCard_volume_zero

/-- There is $1$ plane partition of volume $1$. -/
@[simp] theorem planePartitionCount_one : planePartitionCount 1 = 1 := by
  exact PlanePartition.natCard_volume_one

/-- There are $3$ plane partitions of volume $2$. -/
@[simp] theorem planePartitionCount_two : planePartitionCount 2 = 3 := by
  exact PlanePartition.natCard_volume_two

/-- There are $6$ plane partitions of volume $3$. -/
@[simp] theorem planePartitionCount_three : planePartitionCount 3 = 6 := by
  exact PlanePartition.natCard_volume_three

/-- Every nonnegative integer $n$ admits at least one plane partition of volume $n$. -/
theorem one_le_planePartitionCount (n : ℕ) : 1 ≤ planePartitionCount n := by
  rw [planePartitionCount_def]
  let π : PlanePartition :=
    ⟨fun i j ↦ if i = 0 ∧ j = 0 then n else 0,
      fun _ _ _ _ _ _ ↦ by split_ifs <;> omega,
      (Set.finite_singleton (0, 0)).subset fun ⟨_, _⟩ h ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_forall] at h
        exact Prod.ext h.1.1 h.1.2⟩
  have hfit : π.FitsInBox 1 1 n :=
    PlanePartition.fitsInBox_iff.mpr
      ⟨fun i j ↦ by simp [π]; split_ifs <;> omega,
        fun i j hij ↦ by simp [π]; omega⟩
  have hvol : π.volume = n := by
    rw [π.volume_eq_sum_range_of_fitsInBox hfit]
    simp [π]
  have hne : Nonempty {π : PlanePartition // π.volume = n} := ⟨⟨π, hvol⟩⟩
  exact Nat.card_pos

/-- The asymptotic constant $(27\zeta(3)/4)^{1/3}$ in the exponent of $\log \mathrm{PL}(n)$. -/
noncomputable def planePartitionConst : ℝ :=
  (27 * (riemannZeta 3).re / 4) ^ (1 / 3 : ℝ)

/-- Explicit formula for `planePartitionConst`. -/
theorem planePartitionConst_def :
    planePartitionConst = (27 * (riemannZeta 3).re / 4) ^ (1 / 3 : ℝ) := by rfl

/-- The plane-partition asymptotic constant $(27\zeta(3)/4)^{1/3}$ is strictly positive. -/
theorem planePartitionConst_pos : 0 < planePartitionConst := by
  rw [planePartitionConst_def]
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3) (by norm_num)
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3] at hsum
  have hζ : 1 ≤ (riemannZeta 3).re := by
    simpa using le_hasSum hsum 0 fun j _ ↦ by positivity
  exact Real.rpow_pos_of_pos (by linarith) _

end Papers.arxiv_2606_06068
