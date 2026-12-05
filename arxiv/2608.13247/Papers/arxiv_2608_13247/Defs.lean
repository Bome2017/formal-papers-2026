module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.ArborPolytope

import Mathlib.Order.Interval.Finset.Nat

/-!
# Octopus Arbors, Lopsided Octopus Arbors, and Lattice-Point Tuple Sets

This module formalizes the octopus and lopsided octopus arbor families and their integer
lattice-point sets from Krishna Menon, *"Gamma-positivity for octopuses: a bijective proof"*,
`arXiv:2608.13247v1`:

1. **Octopus block trees, strict arbors, and integer lattice tuples** (Section 1 and Section 2):
   for $0 \le k \le n$, the octopus $\tau_{n, k}$ on `Fin n` has root block
   $\{i \in \mathrm{Fin}\, n \mid k \le i\}$ of cardinality $n - k$ and $k$ singleton leaf blocks
   $\{j\}$ for $j < k$ (`Papers.arxiv_2608_13247.octopusBlockTree` for all $0 \le k \le n$, and
   `Papers.arxiv_2608_13247.octopusArbor` for $k < n$), whose integer lattice points
   $\mathcal{Q}_{\tau_{n, k}} \cap \mathbb{Z}^n$ coincide with the tuple set $\mathcal{T}_{n, k}$
   (`Papers.arxiv_2608_13247.octopusTuples`, `Papers.arxiv_2608_13247.octopusTupleFinset`).
2. **Lopsided octopus block trees, strict arbors, specialization at $k_2 = 0$, and integer
   lattice tuples** (Section 3): for $k_1 + 2 k_2 \le n$, the lopsided octopus $\tau_{n, k_1, k_2}$
   on `Fin n` has root block $\{i \in \mathrm{Fin}\, n \mid k_1 + 2 k_2 \le i\}$, $k_1$ singleton
   leaves, and $k_2$ adjacent doubleton leaves $\{k_1 + 2 j, k_1 + 2 j + 1\}$
   (`Papers.arxiv_2608_13247.lopsidedOctopusBlockTree`,
   `Papers.arxiv_2608_13247.lopsidedOctopusArbor`, and the ten-element benchmark arbor
   `Papers.arxiv_2608_13247.example31Arbor` for $\tau_{10, 3, 2}$), specializing at $k_2 = 0$
   to usual octopuses and cutting out the integer tuple set $\mathcal{T}_{n, k_1, k_2}$
   (`Papers.arxiv_2608_13247.lopsidedOctopusTuples`,
   `Papers.arxiv_2608_13247.lopsidedOctopusTupleFinset`).

## Main declarations

- `Papers.arxiv_2608_13247.octopusRootBlock`,
  `Papers.arxiv_2608_13247.octopusLeafBlock`,
  `Papers.arxiv_2608_13247.octopusBlockTree`,
  `Papers.arxiv_2608_13247.octopusArbor`,
  `Papers.arxiv_2608_13247.octopusTuples`,
  `Papers.arxiv_2608_13247.octopusTupleFinset`,
  `Papers.arxiv_2608_13247.octopusBlockTree_intPoints_eq`,
  `Papers.arxiv_2608_13247.octopusArbor_intPoints_eq`
- `Papers.arxiv_2608_13247.lopsidedPairLeft`,
  `Papers.arxiv_2608_13247.lopsidedPairRight`,
  `Papers.arxiv_2608_13247.lopsidedRootBlock`,
  `Papers.arxiv_2608_13247.lopsidedLeafBlock`,
  `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor`,
  `Papers.arxiv_2608_13247.example31Arbor`,
  `Papers.arxiv_2608_13247.lopsidedOctopusTuples`,
  `Papers.arxiv_2608_13247.lopsidedOctopusTupleFinset`,
  `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree_intPoints_eq`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor_intPoints_eq`,
  `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree_zero_hPoly`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor_zero_hPoly`

## Source correspondence

- `arXiv:2608.13247v1`, Section 1 (Preliminaries, definition of $\tau_{n, k}$) and Section 2
  (`\label{proofsec}`, definition of $\mathcal{T}_{n, k}$): `octopusRootBlock`, `octopusLeafBlock`,
  `octopusBlockTree`, `octopusArbor`, `octopusTuples`, `octopusTupleFinset`,
  `octopusBlockTree_intPoints_eq`, `octopusArbor_intPoints_eq`.
- `arXiv:2608.13247v1`, Section 3 (`\label{lopsec}`, definition of $\tau_{n, k_1, k_2}$,
  specialization $k_2 = 0$, and definition of $\mathcal{T}_{n, k_1, k_2}$):
  `lopsidedPairLeft`, `lopsidedPairRight`, `lopsidedRootBlock`, `lopsidedLeafBlock`,
  `lopsidedOctopusBlockTree`, `lopsidedOctopusArbor`, `example31Arbor`, `lopsidedOctopusTuples`,
  `lopsidedOctopusTupleFinset`, `lopsidedOctopusBlockTree_intPoints_eq`,
  `lopsidedOctopusArbor_intPoints_eq`, `lopsidedOctopusBlockTree_zero_polytope`,
  `lopsidedOctopusBlockTree_zero_intPoints`, `lopsidedOctopusBlockTree_zero_latticeFinset`,
  `lopsidedOctopusBlockTree_zero_hPoly`, `lopsidedOctopusArbor_zero_hPoly`.

## Formalization Notes

- For $k = n$ (and $k_1 + 2 k_2 = n$ in Section 3), the root set $[k + 1, n]$ is empty, whereas
  Section 1 defines an arbor using blocks of a set partition (nonempty parts). Modeling the full
  range $0 \le k \le n$ via `Combinatorics.BlockTree (Fin n)` (`octopusBlockTree`,
  `lopsidedOctopusBlockTree`) and the strict arbor case $k < n$ via `Combinatorics.Arbor (Fin n)`
  (`octopusArbor`, `lopsidedOctopusArbor`) covers both regimes uniformly with identical lattice
  points and generating polynomials whenever $k < n$.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Octopus arbors, block trees, and integer tuple set $\mathcal{T}_{n, k}$ -/

section Octopus

/-- The root block $\{i \in \mathrm{Fin}\, n \mid k \le i\}$ of the octopus $\tau_{n, k}$ on
`Fin n` (0-indexed counterpart of $[k + 1, n]$). -/
def octopusRootBlock (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ k ≤ i.1

/-- Definitional expansion of `octopusRootBlock`. -/
theorem octopusRootBlock_def (n k : ℕ) :
    octopusRootBlock n k = Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 :=
  rfl

/-- Membership characterization for `octopusRootBlock`. -/
@[simp, grind =]
theorem mem_octopusRootBlock {n k : ℕ} {i : Fin n} :
    i ∈ octopusRootBlock n k ↔ k ≤ i.1 := by
  simp [octopusRootBlock]

/-- For $k \le n$, the octopus root block `octopusRootBlock n k` has cardinality $n - k$. -/
@[simp]
theorem card_octopusRootBlock {n k : ℕ} (hk : k ≤ n) :
    (octopusRootBlock n k).card = n - k := by
  symm
  rw [← Fintype.card_fin (n - k), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin (n - k)) _ ↦ (⟨k + j.1, by omega⟩ : Fin n))
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext <| by have := congrArg Fin.val h; dsimp at this; omega)
    fun i hi ↦ ?_
  rw [mem_octopusRootBlock] at hi
  exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext <| by dsimp; omega⟩

/-- The $j$-th singleton leaf block $\{j\}$ (`j : Fin k`) of the octopus $\tau_{n, k}$ on
`Fin n`. -/
def octopusLeafBlock {n k : ℕ} (hk : k ≤ n) (j : Fin k) : Finset (Fin n) :=
  {⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩}

/-- Definitional expansion of `octopusLeafBlock`. -/
theorem octopusLeafBlock_def {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    octopusLeafBlock hk j = {⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩} :=
  rfl

/-- Membership characterization for `octopusLeafBlock`. -/
@[simp, grind =]
theorem mem_octopusLeafBlock {n k : ℕ} {hk : k ≤ n} {j : Fin k} {i : Fin n} :
    i ∈ octopusLeafBlock hk j ↔ i = ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ :=
  Finset.mem_singleton

/-- Every singleton leaf block of an octopus has cardinality `1`. -/
@[simp]
theorem card_octopusLeafBlock {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    (octopusLeafBlock hk j).card = 1 :=
  Finset.card_singleton _

/-- Summing a function over `octopusLeafBlock hk j` evaluates it at the singleton leaf element. -/
@[simp]
theorem sum_octopusLeafBlock {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n) (j : Fin k)
    (f : Fin n → M) :
    ∑ i ∈ octopusLeafBlock hk j, f i = f ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ :=
  Finset.sum_singleton f _

private lemma octopus_existsUnique_mem_block {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    ∃! v : Option (Fin k), i ∈ Option.elim v (octopusRootBlock n k) (octopusLeafBlock hk) := by
  by_cases hik : i.1 < k
  · refine ⟨some ⟨i.1, hik⟩, by simp, ?_⟩
    rintro (_ | j) hw
    · simp only [Option.elim_none, mem_octopusRootBlock] at hw; omega
    · simp only [Option.elim_some, mem_octopusLeafBlock, Fin.ext_iff] at hw
      exact congrArg some (Fin.ext hw.symm)
  · refine ⟨none, by simp only [Option.elim_none, mem_octopusRootBlock]; omega, ?_⟩
    rintro (_ | j) hw
    · rfl
    · simp only [Option.elim_some, mem_octopusLeafBlock, Fin.ext_iff] at hw; omega

/-- The octopus block tree $\tau_{n, k}$ on `Fin n` for $0 \le k \le n$, with root block
`octopusRootBlock n k` and singleton leaf blocks `octopusLeafBlock hk j` for `j : Fin k`. -/
def octopusBlockTree (n k : ℕ) (hk : k ≤ n) : BlockTree (Fin n) :=
  BlockTree.starOfBlocks (octopusRootBlock n k) (octopusLeafBlock hk)
    (by exact octopus_existsUnique_mem_block hk)

/-- Explicit inequality characterization of the octopus polytope $\mathcal{Q}_{\tau_{n, k}}$ in
$\mathbb{R}^n$ for $0 \le k \le n$. -/
theorem mem_polytope_octopusBlockTree {n k : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} :
    x ∈ (octopusBlockTree n k hk).polytope ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k → x i ≤ 1) ∧ ∑ i : Fin n, x i ≤ n := by
  rw [octopusBlockTree, BlockTree.mem_polytope_starOfBlocks, Fintype.card_fin]
  refine and_congr_right' ?_
  rw [and_comm]
  refine and_congr_left' ⟨fun h i hik ↦ ?_, fun h j ↦ ?_⟩
  · simpa using h ⟨i.1, hik⟩
  · simpa using h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ j.2

private lemma octopusBlockTree_block_nonempty {n k : ℕ} (hkn : k < n)
    (v : (octopusBlockTree n k hkn.le).Vert) :
    ((octopusBlockTree n k hkn.le).block v).Nonempty := by
  cases v with
  | none =>
    exact ⟨⟨k, hkn⟩, by change ⟨k, hkn⟩ ∈ octopusRootBlock n k; simp⟩
  | some j =>
    exact ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hkn.le⟩,
      by change ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn.le⟩ ∈ octopusLeafBlock hkn.le j; simp⟩

/-- The strict octopus arbor $\tau_{n, k}$ on `Fin n` for $k < n$, obtained from
`octopusBlockTree n k hkn.le` via `BlockTree.toArbor`. -/
def octopusArbor (n k : ℕ) (hkn : k < n) : Arbor (Fin n) :=
  (octopusBlockTree n k hkn.le).toArbor (by exact octopusBlockTree_block_nonempty hkn)

/-- The polytope of `octopusArbor n k hkn` agrees with that of `octopusBlockTree n k hkn.le`. -/
@[simp]
theorem octopusArbor_polytope {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).polytope = (octopusBlockTree n k hkn.le).polytope :=
  BlockTree.toArbor_polytope _ _

/-- The integer lattice point set of `octopusArbor n k hkn` agrees with that of
`octopusBlockTree n k hkn.le`. -/
@[simp]
theorem octopusArbor_intPoints {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).intPoints = (octopusBlockTree n k hkn.le).intPoints :=
  BlockTree.toArbor_intPoints _ _

/-- The `Finset` of integer lattice points of `octopusArbor n k hkn` agrees with that of
`octopusBlockTree n k hkn.le`. -/
@[simp]
theorem octopusArbor_latticeFinset {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).latticeFinset = (octopusBlockTree n k hkn.le).latticeFinset :=
  BlockTree.toArbor_latticeFinset _ _

/-- Chapoton's generating polynomial `hPoly` of `octopusArbor n k hkn` agrees with that of
`octopusBlockTree n k hkn.le`. -/
@[simp]
theorem octopusArbor_hPoly (R : Type*) [Semiring R] {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).hPoly R = (octopusBlockTree n k hkn.le).hPoly R :=
  BlockTree.toArbor_hPoly R _ _

/-- The integer tuple set $\mathcal{T}_{n, k} \subseteq \mathbb{Z}^n$ consisting of nonnegative
integer tuples $x : \mathrm{Fin}\, n \to \mathbb{Z}$ satisfying $x_i \le 1$ for $i < k$ and
$\sum_{i = 0}^{n - 1} x_i \le n$. -/
def octopusTuples (n k : ℕ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ |
    (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k → x i ≤ 1) ∧ ∑ i : Fin n, x i ≤ n}

/-- Definitional expansion of `octopusTuples`. -/
theorem octopusTuples_def (n k : ℕ) :
    octopusTuples n k = {x : Fin n → ℤ |
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k → x i ≤ 1) ∧ ∑ i : Fin n, x i ≤ n} :=
  rfl

/-- Membership characterization for `octopusTuples`. -/
@[simp, grind =]
theorem mem_octopusTuples {n k : ℕ} {x : Fin n → ℤ} :
    x ∈ octopusTuples n k ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k → x i ≤ 1) ∧ ∑ i : Fin n, x i ≤ n :=
  Iff.rfl

/-- For $0 \le k \le n$, the integer lattice points of `octopusBlockTree n k hk` coincide with
`octopusTuples n k`. -/
theorem octopusBlockTree_intPoints_eq {n k : ℕ} (hk : k ≤ n) :
    (octopusBlockTree n k hk).intPoints = octopusTuples n k := by
  ext x
  rw [← BlockTree.mem_latticeFinset_iff_mem_intPoints, octopusBlockTree,
    BlockTree.mem_latticeFinset_starOfBlocks, Fintype.card_fin, mem_octopusTuples]
  refine and_congr_right' ?_
  rw [and_comm]
  refine and_congr_left' ⟨fun h i hik ↦ ?_, fun h j ↦ ?_⟩
  · simpa using h ⟨i.1, hik⟩
  · simpa using h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ j.2

/-- For $k < n$, the integer lattice points of the strict arbor `octopusArbor n k hkn` coincide
with `octopusTuples n k`. -/
theorem octopusArbor_intPoints_eq {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).intPoints = octopusTuples n k := by
  rw [octopusArbor_intPoints, octopusBlockTree_intPoints_eq]

/-- The finite set $\mathcal{T}_{n, k}$ of integer lattice tuples of the octopus $\tau_{n, k}$ for
$0 \le k \le n$. -/
noncomputable def octopusTupleFinset (n k : ℕ) (hk : k ≤ n) : Finset (Fin n → ℤ) :=
  (octopusBlockTree n k hk).latticeFinset

/-- Definitional expansion of `octopusTupleFinset`. -/
theorem octopusTupleFinset_def (n k : ℕ) (hk : k ≤ n) :
    octopusTupleFinset n k hk = (octopusBlockTree n k hk).latticeFinset :=
  rfl

/-- Explicit integer inequality characterization of membership in `octopusTupleFinset n k hk`. -/
@[simp, grind =]
theorem mem_octopusTupleFinset {n k : ℕ} (hk : k ≤ n) {x : Fin n → ℤ} :
    x ∈ octopusTupleFinset n k hk ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k → x i ≤ 1) ∧ ∑ i : Fin n, x i ≤ n := by
  rw [octopusTupleFinset_def, BlockTree.mem_latticeFinset_iff_mem_intPoints,
    octopusBlockTree_intPoints_eq, mem_octopusTuples]

/-- Coercing `octopusTupleFinset n k hk` to `Set (Fin n → ℤ)` recovers `octopusTuples n k`. -/
@[simp]
theorem coe_octopusTupleFinset {n k : ℕ} (hk : k ≤ n) :
    (octopusTupleFinset n k hk : Set (Fin n → ℤ)) = octopusTuples n k := by
  rw [octopusTupleFinset_def, BlockTree.coe_latticeFinset, octopusBlockTree_intPoints_eq]

/-- Expansion of `(octopusBlockTree n k hk).hPoly R` as a sum over `octopusTupleFinset n k hk`. -/
theorem octopusBlockTree_hPoly_eq_sum_octopusTupleFinset (R : Type*) [Semiring R] {n k : ℕ}
    (hk : k ≤ n) :
    (octopusBlockTree n k hk).hPoly R =
      ∑ x ∈ octopusTupleFinset n k hk, (X : R[X]) ^ nonzeroCount x := by
  rw [BlockTree.hPoly_def, octopusTupleFinset_def]

/-- Expansion of `(octopusArbor n k hkn).hPoly R` as a sum over `octopusTupleFinset n k hkn.le`. -/
theorem octopusArbor_hPoly_eq_sum_octopusTupleFinset (R : Type*) [Semiring R] {n k : ℕ}
    (hkn : k < n) :
    (octopusArbor n k hkn).hPoly R =
      ∑ x ∈ octopusTupleFinset n k hkn.le, (X : R[X]) ^ nonzeroCount x := by
  rw [octopusArbor_hPoly, octopusBlockTree_hPoly_eq_sum_octopusTupleFinset]

end Octopus

/-! ### 2. Lopsided octopus arbors, block trees, $k_2 = 0$, and $\mathcal{T}_{n, k_1, k_2}$ -/

section LopsidedOctopus

/-- Left element $k_1 + 2 j$ of the $j$-th doubleton leaf block of the lopsided octopus
$\tau_{n, k_1, k_2}$ on `Fin n` (0-indexed counterpart of $k_1 + 2 j - 1$ for $j \in [k_2]$). -/
def lopsidedPairLeft {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) : Fin n :=
  ⟨k₁ + 2 * j.1, by omega⟩

/-- Right element $k_1 + 2 j + 1$ of the $j$-th doubleton leaf block of the lopsided octopus
$\tau_{n, k_1, k_2}$ on `Fin n` (0-indexed counterpart of $k_1 + 2 j$ for $j \in [k_2]$). -/
def lopsidedPairRight {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) : Fin n :=
  ⟨k₁ + 2 * j.1 + 1, by omega⟩

/-- Underlying natural number value of `lopsidedPairLeft hk j`. -/
@[simp]
theorem val_lopsidedPairLeft {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    (lopsidedPairLeft hk j).1 = k₁ + 2 * j.1 :=
  rfl

/-- Underlying natural number value of `lopsidedPairRight hk j`. -/
@[simp]
theorem val_lopsidedPairRight {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    (lopsidedPairRight hk j).1 = k₁ + 2 * j.1 + 1 :=
  rfl

/-- In every doubleton leaf pair, the left index is strictly smaller than the right index. -/
theorem lopsidedPairLeft_lt_right {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    lopsidedPairLeft hk j < lopsidedPairRight hk j := by
  change k₁ + 2 * j.1 < k₁ + 2 * j.1 + 1; omega

/-- In every doubleton leaf pair, the left and right indices are distinct. -/
theorem lopsidedPairLeft_ne_right {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    lopsidedPairLeft hk j ≠ lopsidedPairRight hk j :=
  (lopsidedPairLeft_lt_right hk j).ne

/-- Left pair indices are injective across `j : Fin k₂`. -/
theorem lopsidedPairLeft_injective {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    Function.Injective (lopsidedPairLeft hk) := fun _ _ h ↦ by
  have hval := congrArg Fin.val h; simp only [val_lopsidedPairLeft] at hval; ext; omega

/-- Right pair indices are injective across `j : Fin k₂`. -/
theorem lopsidedPairRight_injective {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    Function.Injective (lopsidedPairRight hk) := fun _ _ h ↦ by
  have hval := congrArg Fin.val h; simp only [val_lopsidedPairRight] at hval; ext; omega

/-- Equality of `lopsidedPairLeft` indices reduces to equality of pair labels. -/
@[simp]
theorem lopsidedPairLeft_inj {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {j₁ j₂ : Fin k₂} :
    lopsidedPairLeft hk j₁ = lopsidedPairLeft hk j₂ ↔ j₁ = j₂ :=
  (lopsidedPairLeft_injective hk).eq_iff

/-- Equality of `lopsidedPairRight` indices reduces to equality of pair labels. -/
@[simp]
theorem lopsidedPairRight_inj {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {j₁ j₂ : Fin k₂} :
    lopsidedPairRight hk j₁ = lopsidedPairRight hk j₂ ↔ j₁ = j₂ :=
  (lopsidedPairRight_injective hk).eq_iff

/-- No left pair index ever equals a right pair index (their offsets from `k₁` have opposite
parities). -/
@[simp]
theorem lopsidedPairLeft_ne_lopsidedPairRight {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (j₁ j₂ : Fin k₂) : lopsidedPairLeft hk j₁ ≠ lopsidedPairRight hk j₂ := fun h ↦ by
  have hval := congrArg Fin.val h
  simp only [val_lopsidedPairLeft, val_lopsidedPairRight] at hval; omega

/-- No right pair index ever equals a left pair index. -/
@[simp]
theorem lopsidedPairRight_ne_lopsidedPairLeft {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (j₁ j₂ : Fin k₂) : lopsidedPairRight hk j₁ ≠ lopsidedPairLeft hk j₂ :=
  (lopsidedPairLeft_ne_lopsidedPairRight hk j₂ j₁).symm

/-- Lower bound `k₁ ≤ (lopsidedPairLeft hk j).1`. -/
theorem le_val_lopsidedPairLeft {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    k₁ ≤ (lopsidedPairLeft hk j).1 := by simp only [val_lopsidedPairLeft]; omega

/-- Upper bound `(lopsidedPairLeft hk j).1 < k₁ + 2 * k₂`. -/
theorem val_lopsidedPairLeft_lt {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    (lopsidedPairLeft hk j).1 < k₁ + 2 * k₂ := by simp only [val_lopsidedPairLeft]; omega

/-- Lower bound `k₁ ≤ (lopsidedPairRight hk j).1`. -/
theorem le_val_lopsidedPairRight {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    k₁ ≤ (lopsidedPairRight hk j).1 := by simp only [val_lopsidedPairRight]; omega

/-- Upper bound `(lopsidedPairRight hk j).1 < k₁ + 2 * k₂`. -/
theorem val_lopsidedPairRight_lt {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    (lopsidedPairRight hk j).1 < k₁ + 2 * k₂ := by simp only [val_lopsidedPairRight]; omega

/-- Distinct pair indices `j₁ ≠ j₂` determine disjoint doubleton subsets of `Fin n`. -/
theorem disjoint_lopsidedPair {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {j₁ j₂ : Fin k₂}
    (hne : j₁ ≠ j₂) :
    Disjoint ({lopsidedPairLeft hk j₁, lopsidedPairRight hk j₁} : Finset (Fin n))
      {lopsidedPairLeft hk j₂, lopsidedPairRight hk j₂} := by
  simp [Finset.disjoint_left, hne]

/-- Every index `i : Fin n` in the range `k₁ ≤ i.1 < k₁ + 2 * k₂` is either the left or right
member of a doubleton pair `j : Fin k₂`. -/
theorem exists_lopsidedPair_of_bounds {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {i : Fin n}
    (hlo : k₁ ≤ i.1) (hhi : i.1 < k₁ + 2 * k₂) :
    ∃ j : Fin k₂, i = lopsidedPairLeft hk j ∨ i = lopsidedPairRight hk j := by
  refine ⟨⟨(i.1 - k₁) / 2, by omega⟩, ?_⟩
  by_cases hpar : (i.1 - k₁) % 2 = 0
  · exact Or.inl <| Fin.ext <| by simp only [val_lopsidedPairLeft]; omega
  · exact Or.inr <| Fin.ext <| by simp only [val_lopsidedPairRight]; omega

/-- The root block $\{i \in \mathrm{Fin}\, n \mid k_1 + 2 k_2 \le i\}$ of the lopsided octopus
$\tau_{n, k_1, k_2}$ on `Fin n`. -/
def lopsidedRootBlock (n k₁ k₂ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ k₁ + 2 * k₂ ≤ i.1

/-- Definitional expansion of `lopsidedRootBlock`. -/
theorem lopsidedRootBlock_def (n k₁ k₂ : ℕ) :
    lopsidedRootBlock n k₁ k₂ = Finset.univ.filter fun i : Fin n ↦ k₁ + 2 * k₂ ≤ i.1 :=
  rfl

/-- `lopsidedRootBlock n k₁ k₂` coincides with `octopusRootBlock n (k₁ + 2 * k₂)`. -/
theorem lopsidedRootBlock_eq_octopusRootBlock (n k₁ k₂ : ℕ) :
    lopsidedRootBlock n k₁ k₂ = octopusRootBlock n (k₁ + 2 * k₂) :=
  rfl

/-- Membership characterization for `lopsidedRootBlock`. -/
@[simp, grind =]
theorem mem_lopsidedRootBlock {n k₁ k₂ : ℕ} {i : Fin n} :
    i ∈ lopsidedRootBlock n k₁ k₂ ↔ k₁ + 2 * k₂ ≤ i.1 := by
  simp [lopsidedRootBlock]

/-- For $k_1 + 2 k_2 \le n$, the root block of $\tau_{n, k_1, k_2}$ has cardinality
$n - (k_1 + 2 k_2)$. -/
@[simp]
theorem card_lopsidedRootBlock {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedRootBlock n k₁ k₂).card = n - (k₁ + 2 * k₂) :=
  card_octopusRootBlock hk

/-- Leaf block assignment for the lopsided octopus $\tau_{n, k_1, k_2}$, sending `Sum.inl i`
(`i : Fin k₁`) to the singleton $\{i\}$ and `Sum.inr j` (`j : Fin k₂`) to the doubleton
`{lopsidedPairLeft hk j, lopsidedPairRight hk j}`. -/
def lopsidedLeafBlock {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    Fin k₁ ⊕ Fin k₂ → Finset (Fin n)
  | Sum.inl i => {⟨i.1, by omega⟩}
  | Sum.inr j => {lopsidedPairLeft hk j, lopsidedPairRight hk j}

/-- Singleton leaf evaluation of `lopsidedLeafBlock` on `Sum.inl i`. -/
@[simp]
theorem lopsidedLeafBlock_inl {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (i : Fin k₁) :
    lopsidedLeafBlock hk (Sum.inl i) = {⟨i.1, by omega⟩} :=
  rfl

/-- Doubleton leaf evaluation of `lopsidedLeafBlock` on `Sum.inr j`. -/
@[simp]
theorem lopsidedLeafBlock_inr {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    lopsidedLeafBlock hk (Sum.inr j) = {lopsidedPairLeft hk j, lopsidedPairRight hk j} :=
  rfl

/-- Singleton leaves of `lopsidedLeafBlock` have cardinality `1`. -/
theorem card_lopsidedLeafBlock_inl {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (i : Fin k₁) :
    (lopsidedLeafBlock hk (Sum.inl i)).card = 1 :=
  Finset.card_singleton _

/-- Doubleton leaves of `lopsidedLeafBlock` have cardinality `2`. -/
theorem card_lopsidedLeafBlock_inr {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : Fin k₂) :
    (lopsidedLeafBlock hk (Sum.inr j)).card = 2 :=
  Finset.card_pair (lopsidedPairLeft_ne_right hk j)

private lemma lopsided_existsUnique_mem_block {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (i : Fin n) :
    ∃! v : Option (Fin k₁ ⊕ Fin k₂),
      i ∈ Option.elim v (lopsidedRootBlock n k₁ k₂) (lopsidedLeafBlock hk) := by
  by_cases hi1 : i.1 < k₁
  · refine ⟨some (Sum.inl ⟨i.1, hi1⟩), by simp, ?_⟩
    rintro (_ | (a | j)) hw
    · simp only [Option.elim_none, mem_lopsidedRootBlock] at hw
      omega
    · simp only [Option.elim_some, lopsidedLeafBlock_inl, Finset.mem_singleton,
        Fin.ext_iff] at hw
      exact congrArg (some ∘ Sum.inl) (Fin.ext hw.symm)
    · simp only [Option.elim_some, lopsidedLeafBlock_inr, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, val_lopsidedPairLeft, val_lopsidedPairRight] at hw
      omega
  · by_cases hi2 : i.1 < k₁ + 2 * k₂
    · obtain ⟨j, hj⟩ := exists_lopsidedPair_of_bounds hk (by omega) hi2
      refine ⟨some (Sum.inr j), ?_, ?_⟩
      · simp only [Option.elim_some, lopsidedLeafBlock_inr, Finset.mem_insert,
          Finset.mem_singleton]
        exact hj
      · rintro (_ | (a | j')) hw
        · simp only [Option.elim_none, mem_lopsidedRootBlock] at hw
          omega
        · simp only [Option.elim_some, lopsidedLeafBlock_inl, Finset.mem_singleton,
            Fin.ext_iff] at hw
          omega
        · simp only [Option.elim_some, lopsidedLeafBlock_inr, Finset.mem_insert,
            Finset.mem_singleton] at hw
          apply congrArg (some ∘ Sum.inr)
          ext
          rcases hj with rfl | rfl <;> rcases hw with hw | hw
          · exact congrArg Fin.val ((lopsidedPairLeft_injective hk hw).symm)
          · exact absurd hw (lopsidedPairLeft_ne_lopsidedPairRight hk j j')
          · exact absurd hw (lopsidedPairRight_ne_lopsidedPairLeft hk j j')
          · exact congrArg Fin.val ((lopsidedPairRight_injective hk hw).symm)
    · refine ⟨none, ?_, ?_⟩
      · simp only [Option.elim_none, mem_lopsidedRootBlock]
        omega
      · rintro (_ | (a | j)) hw
        · rfl
        · simp only [Option.elim_some, lopsidedLeafBlock_inl, Finset.mem_singleton,
            Fin.ext_iff] at hw
          omega
        · simp only [Option.elim_some, lopsidedLeafBlock_inr, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, val_lopsidedPairLeft, val_lopsidedPairRight] at hw
          omega

/-- The lopsided octopus block tree $\tau_{n, k_1, k_2}$ on `Fin n` for $k_1 + 2 k_2 \le n$, with
root block `lopsidedRootBlock n k₁ k₂` and leaf blocks `lopsidedLeafBlock hk`. -/
def lopsidedOctopusBlockTree (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) : BlockTree (Fin n) :=
  BlockTree.starOfBlocks (lopsidedRootBlock n k₁ k₂) (lopsidedLeafBlock hk)
    (by exact lopsided_existsUnique_mem_block hk)

/-- Explicit inequality characterization of the lopsided octopus polytope
$\mathcal{Q}_{\tau_{n, k_1, k_2}}$ in $\mathbb{R}^n$ for $k_1 + 2 k_2 \le n$. -/
theorem mem_polytope_lopsidedOctopusBlockTree {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {x : Fin n → ℝ} :
    x ∈ (lopsidedOctopusBlockTree n k₁ k₂ hk).polytope ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k₁ → x i ≤ 1) ∧ (∑ i : Fin n, x i ≤ n) ∧
        ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2 := by
  rw [lopsidedOctopusBlockTree, BlockTree.mem_polytope_starOfBlocks, Fintype.card_fin, Sum.forall]
  refine and_congr_right' ?_
  have hinl : (∀ a : Fin k₁,
        ∑ i ∈ lopsidedLeafBlock hk (Sum.inl a), x i ≤
          (lopsidedLeafBlock hk (Sum.inl a)).card) ↔
      ∀ i : Fin n, i.1 < k₁ → x i ≤ 1 := by
    refine ⟨fun h i hi ↦ ?_, fun h a ↦ ?_⟩
    · simpa using h ⟨i.1, hi⟩
    · simpa using h ⟨a.1, by omega⟩ a.2
  have hinr : (∀ j : Fin k₂,
        ∑ i ∈ lopsidedLeafBlock hk (Sum.inr j), x i ≤
          (lopsidedLeafBlock hk (Sum.inr j)).card) ↔
      ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2 := by
    refine forall_congr' fun j ↦ ?_
    rw [lopsidedLeafBlock_inr, Finset.sum_pair (lopsidedPairLeft_ne_right hk j),
      Finset.card_pair (lopsidedPairLeft_ne_right hk j)]
    norm_num
  rw [hinl, hinr]
  tauto

private lemma lopsidedOctopusBlockTree_block_nonempty {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n)
    (v : (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).Vert) :
    ((lopsidedOctopusBlockTree n k₁ k₂ hkn.le).block v).Nonempty := by
  rcases v with _ | (a | j)
  · exact ⟨⟨k₁ + 2 * k₂, hkn⟩,
      by change ⟨k₁ + 2 * k₂, hkn⟩ ∈ lopsidedRootBlock n k₁ k₂; simp⟩
  · exact ⟨⟨a.1, by omega⟩,
      by change ⟨a.1, by omega⟩ ∈ lopsidedLeafBlock hkn.le (Sum.inl a); simp⟩
  · exact ⟨lopsidedPairLeft hkn.le j,
      by change lopsidedPairLeft hkn.le j ∈ lopsidedLeafBlock hkn.le (Sum.inr j); simp⟩

/-- The strict lopsided octopus arbor $\tau_{n, k_1, k_2}$ on `Fin n` for $k_1 + 2 k_2 < n$,
obtained from `lopsidedOctopusBlockTree n k₁ k₂ hkn.le` via `BlockTree.toArbor`. -/
def lopsidedOctopusArbor (n k₁ k₂ : ℕ) (hkn : k₁ + 2 * k₂ < n) : Arbor (Fin n) :=
  (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).toArbor
    (by exact lopsidedOctopusBlockTree_block_nonempty hkn)

/-- The polytope of `lopsidedOctopusArbor n k₁ k₂ hkn` agrees with that of
`lopsidedOctopusBlockTree n k₁ k₂ hkn.le`. -/
@[simp]
theorem lopsidedOctopusArbor_polytope {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).polytope =
      (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).polytope :=
  BlockTree.toArbor_polytope _ _

/-- The integer lattice point set of `lopsidedOctopusArbor n k₁ k₂ hkn` agrees with that of
`lopsidedOctopusBlockTree n k₁ k₂ hkn.le`. -/
@[simp]
theorem lopsidedOctopusArbor_intPoints {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).intPoints =
      (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).intPoints :=
  BlockTree.toArbor_intPoints _ _

/-- The `Finset` of integer lattice points of `lopsidedOctopusArbor n k₁ k₂ hkn` agrees with that
of `lopsidedOctopusBlockTree n k₁ k₂ hkn.le`. -/
@[simp]
theorem lopsidedOctopusArbor_latticeFinset {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).latticeFinset =
      (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).latticeFinset :=
  BlockTree.toArbor_latticeFinset _ _

/-- Chapoton's generating polynomial `hPoly` of `lopsidedOctopusArbor n k₁ k₂ hkn` agrees with that
of `lopsidedOctopusBlockTree n k₁ k₂ hkn.le`. -/
@[simp]
theorem lopsidedOctopusArbor_hPoly (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R =
      (lopsidedOctopusBlockTree n k₁ k₂ hkn.le).hPoly R :=
  BlockTree.toArbor_hPoly R _ _

/-- The concrete ten-element lopsided octopus arbor $\tau_{10, 3, 2}$ on `Fin 10`, with root
$\{7, 8, 9\}$ (0-indexed $[8, 10]$), singleton leaves $\{0\}, \{1\}, \{2\}$, and doubleton leaves
$\{3, 4\}, \{5, 6\}$. -/
def example31Arbor : Arbor (Fin 10) :=
  lopsidedOctopusArbor 10 3 2 (by decide)

/-- The integer tuple set $\mathcal{T}_{n, k_1, k_2} \subseteq \mathbb{Z}^n$ of the lopsided
octopus $\tau_{n, k_1, k_2}$: tuples in `octopusTuples n k₁` additionally satisfying
$x_{k_1 + 2 j} + x_{k_1 + 2 j + 1} \le 2$ for every $j \in \mathrm{Fin}\, k_2$. -/
def lopsidedOctopusTuples (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ |
    x ∈ octopusTuples n k₁ ∧
      ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2}

/-- Definitional expansion of `lopsidedOctopusTuples`. -/
theorem lopsidedOctopusTuples_def (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) :
    lopsidedOctopusTuples n k₁ k₂ hk = {x : Fin n → ℤ |
      x ∈ octopusTuples n k₁ ∧
        ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2} :=
  rfl

/-- Membership characterization for `lopsidedOctopusTuples`. -/
@[simp, grind =]
theorem mem_lopsidedOctopusTuples {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {x : Fin n → ℤ} :
    x ∈ lopsidedOctopusTuples n k₁ k₂ hk ↔
      x ∈ octopusTuples n k₁ ∧
        ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2 :=
  Iff.rfl

/-- For $k_1 + 2 k_2 \le n$, the integer lattice points of `lopsidedOctopusBlockTree n k₁ k₂ hk`
coincide with `lopsidedOctopusTuples n k₁ k₂ hk`. -/
theorem lopsidedOctopusBlockTree_intPoints_eq {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusBlockTree n k₁ k₂ hk).intPoints = lopsidedOctopusTuples n k₁ k₂ hk := by
  ext x
  rw [← BlockTree.mem_latticeFinset_iff_mem_intPoints, lopsidedOctopusBlockTree,
    BlockTree.mem_latticeFinset_starOfBlocks, Fintype.card_fin, Sum.forall,
    mem_lopsidedOctopusTuples, mem_octopusTuples]
  have hinl : (∀ a : Fin k₁,
        ∑ i ∈ lopsidedLeafBlock hk (Sum.inl a), x i ≤
          (lopsidedLeafBlock hk (Sum.inl a)).card) ↔
      ∀ i : Fin n, i.1 < k₁ → x i ≤ 1 := by
    refine ⟨fun h i hi ↦ ?_, fun h a ↦ ?_⟩
    · simpa using h ⟨i.1, hi⟩
    · simpa using h ⟨a.1, by omega⟩ a.2
  have hinr : (∀ j : Fin k₂,
        ∑ i ∈ lopsidedLeafBlock hk (Sum.inr j), x i ≤
          (lopsidedLeafBlock hk (Sum.inr j)).card) ↔
      ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2 := by
    refine forall_congr' fun j ↦ ?_
    rw [lopsidedLeafBlock_inr, Finset.sum_pair (lopsidedPairLeft_ne_right hk j),
      Finset.card_pair (lopsidedPairLeft_ne_right hk j)]
    norm_num
  rw [hinl, hinr]
  tauto

/-- For $k_1 + 2 k_2 < n$, the integer lattice points of the strict arbor
`lopsidedOctopusArbor n k₁ k₂ hkn` coincide with `lopsidedOctopusTuples n k₁ k₂ hkn.le`. -/
theorem lopsidedOctopusArbor_intPoints_eq {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).intPoints = lopsidedOctopusTuples n k₁ k₂ hkn.le := by
  rw [lopsidedOctopusArbor_intPoints, lopsidedOctopusBlockTree_intPoints_eq]

/-- Concrete benchmark check on `example31Arbor` ($\tau_{10, 3, 2}$): the tuple
$(1, 0, 0, 2, 0, 1, 0, 2, 0, 3)$ lies in `example31Arbor.intPoints`. -/
theorem example32Tuple_mem_example31Arbor_intPoints :
    (![1, 0, 0, 2, 0, 1, 0, 2, 0, 3] : Fin 10 → ℤ) ∈ example31Arbor.intPoints := by
  rw [example31Arbor, lopsidedOctopusArbor_intPoints_eq, mem_lopsidedOctopusTuples,
    mem_octopusTuples]
  refine ⟨⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩, fun j ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> revert hi <;> decide
  · decide
  · fin_cases j <;> decide

/-- The finite set $\mathcal{T}_{n, k_1, k_2}$ of integer lattice tuples of the lopsided octopus
$\tau_{n, k_1, k_2}$ for $k_1 + 2 k_2 \le n$. -/
noncomputable def lopsidedOctopusTupleFinset (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) :
    Finset (Fin n → ℤ) :=
  (lopsidedOctopusBlockTree n k₁ k₂ hk).latticeFinset

/-- Definitional expansion of `lopsidedOctopusTupleFinset`. -/
theorem lopsidedOctopusTupleFinset_def (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) :
    lopsidedOctopusTupleFinset n k₁ k₂ hk =
      (lopsidedOctopusBlockTree n k₁ k₂ hk).latticeFinset :=
  rfl

/-- Explicit integer inequality characterization of membership in
`lopsidedOctopusTupleFinset n k₁ k₂ hk`. -/
@[simp, grind =]
theorem mem_lopsidedOctopusTupleFinset {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {x : Fin n → ℤ} :
    x ∈ lopsidedOctopusTupleFinset n k₁ k₂ hk ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, i.1 < k₁ → x i ≤ 1) ∧ (∑ i : Fin n, x i ≤ n) ∧
        ∀ j : Fin k₂, x (lopsidedPairLeft hk j) + x (lopsidedPairRight hk j) ≤ 2 := by
  rw [lopsidedOctopusTupleFinset_def, BlockTree.mem_latticeFinset_iff_mem_intPoints,
    lopsidedOctopusBlockTree_intPoints_eq, mem_lopsidedOctopusTuples, mem_octopusTuples]
  tauto

/-- Coercing `lopsidedOctopusTupleFinset n k₁ k₂ hk` to `Set (Fin n → ℤ)` recovers
`lopsidedOctopusTuples n k₁ k₂ hk`. -/
@[simp]
theorem coe_lopsidedOctopusTupleFinset {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusTupleFinset n k₁ k₂ hk : Set (Fin n → ℤ)) =
      lopsidedOctopusTuples n k₁ k₂ hk := by
  rw [lopsidedOctopusTupleFinset_def, BlockTree.coe_latticeFinset,
    lopsidedOctopusBlockTree_intPoints_eq]

/-- Expansion of `(lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R` as a sum over
`lopsidedOctopusTupleFinset n k₁ k₂ hk`. -/
theorem lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedOctopusTupleFinset (R : Type*) [Semiring R]
    {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R =
      ∑ x ∈ lopsidedOctopusTupleFinset n k₁ k₂ hk, (X : R[X]) ^ nonzeroCount x := by
  rw [BlockTree.hPoly_def, lopsidedOctopusTupleFinset_def]

/-- Expansion of `(lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R` as a sum over
`lopsidedOctopusTupleFinset n k₁ k₂ hkn.le`. -/
theorem lopsidedOctopusArbor_hPoly_eq_sum_lopsidedOctopusTupleFinset (R : Type*) [Semiring R]
    {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R =
      ∑ x ∈ lopsidedOctopusTupleFinset n k₁ k₂ hkn.le, (X : R[X]) ^ nonzeroCount x := by
  rw [lopsidedOctopusArbor_hPoly, lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedOctopusTupleFinset]

/-- At $k_2 = 0$, the lopsided octopus tuple set $\mathcal{T}_{n, k_1, 0}$ reduces to the usual
octopus tuple set $\mathcal{T}_{n, k_1}$. -/
@[simp]
theorem lopsidedOctopusTuples_zero {n k₁ : ℕ} (hk : k₁ + 2 * 0 ≤ n) :
    lopsidedOctopusTuples n k₁ 0 hk = octopusTuples n k₁ := by
  ext x
  simp

/-- At $k_2 = 0$, the polytope of `lopsidedOctopusBlockTree n k₁ 0 hk` coincides with that of
`octopusBlockTree n k₁`. -/
theorem lopsidedOctopusBlockTree_zero_polytope {n k₁ : ℕ} (hk : k₁ + 2 * 0 ≤ n) :
    (lopsidedOctopusBlockTree n k₁ 0 hk).polytope =
      (octopusBlockTree n k₁ (by omega)).polytope := by
  ext x
  rw [mem_polytope_lopsidedOctopusBlockTree, mem_polytope_octopusBlockTree]
  simp

/-- At $k_2 = 0$, the integer lattice points of `lopsidedOctopusBlockTree n k₁ 0 hk` coincide with
those of `octopusBlockTree n k₁`. -/
theorem lopsidedOctopusBlockTree_zero_intPoints {n k₁ : ℕ} (hk : k₁ + 2 * 0 ≤ n) :
    (lopsidedOctopusBlockTree n k₁ 0 hk).intPoints =
      (octopusBlockTree n k₁ (by omega)).intPoints := by
  rw [lopsidedOctopusBlockTree_intPoints_eq, octopusBlockTree_intPoints_eq,
    lopsidedOctopusTuples_zero]

/-- At $k_2 = 0$, the lattice `Finset` of `lopsidedOctopusBlockTree n k₁ 0 hk` coincides with that
of `octopusBlockTree n k₁`. -/
theorem lopsidedOctopusBlockTree_zero_latticeFinset {n k₁ : ℕ} (hk : k₁ + 2 * 0 ≤ n) :
    (lopsidedOctopusBlockTree n k₁ 0 hk).latticeFinset =
      (octopusBlockTree n k₁ (by omega)).latticeFinset := by
  ext x
  rw [BlockTree.mem_latticeFinset_iff_mem_intPoints, BlockTree.mem_latticeFinset_iff_mem_intPoints,
    lopsidedOctopusBlockTree_zero_intPoints]

/-- At $k_2 = 0$, Chapoton's generating polynomial `hPoly` of `lopsidedOctopusBlockTree n k₁ 0 hk`
coincides with that of `octopusBlockTree n k₁`. -/
theorem lopsidedOctopusBlockTree_zero_hPoly (R : Type*) [Semiring R] {n k₁ : ℕ}
    (hk : k₁ + 2 * 0 ≤ n) :
    (lopsidedOctopusBlockTree n k₁ 0 hk).hPoly R =
      (octopusBlockTree n k₁ (by omega)).hPoly R := by
  rw [BlockTree.hPoly_def, BlockTree.hPoly_def, lopsidedOctopusBlockTree_zero_latticeFinset]

/-- At $k_2 = 0$ with $k_1 < n$, Chapoton's generating polynomial `hPoly` of the strict arbor
`lopsidedOctopusArbor n k₁ 0 hkn` coincides with that of `octopusArbor n k₁`. -/
theorem lopsidedOctopusArbor_zero_hPoly (R : Type*) [Semiring R] {n k₁ : ℕ}
    (hkn : k₁ + 2 * 0 < n) :
    (lopsidedOctopusArbor n k₁ 0 hkn).hPoly R =
      (octopusArbor n k₁ (by omega)).hPoly R := by
  rw [lopsidedOctopusArbor_hPoly, octopusArbor_hPoly, lopsidedOctopusBlockTree_zero_hPoly]

end LopsidedOctopus

end Papers.arxiv_2608_13247
