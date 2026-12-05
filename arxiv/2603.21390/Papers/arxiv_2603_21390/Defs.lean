module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Atomic Decompositions, Atomic Operator Channel, and $\mathfrak{N}$-Induced Distance

Foundational definitions, equational API, and concrete witnesses for atomic decompositions in the
subspace lattice $\mathcal{L}(V)$ over a division ring $F$ (and finite field $\mathbb{F}_q$):

1. **Atoms and atomic decompositions (`Section 3.1`, `Section 4.1`)**: atoms of `Submodule F V`
   (`isAtom_submodule_iff_finrank_eq_one`), finite atomic decompositions
   (`IsAtomicDecomposition`), minimal atomic decompositions (`IsMinAtomicDecomposition`), and
   redundant atomic decompositions (`IsRedundantAtomicDecomposition`).
2. **Unordered bases and counting invariants (`Section 3.3`, `Section 8`)**: finite unordered
   bases (`IsUnorderedBasis`), associated atom sets (`atomSetOfFinset`), the equivalence relation
   identifying bases with the same atom set (`basisAtomSetoid`), the minimal atomic decomposition
   count $\mathfrak{N}(S)$ (`minAtomicCount`), and the closed-form formula $f(n)$
   (`atomicDecompCount`).
3. **Atomic Operator Channel (`Section 4.3`)**: channel configurations (`AtomicOperatorChannel`)
   bundling a transmitted subspace, a redundant atomic input decomposition, surviving atoms, and
   disjoint inserted atoms, together with the induced error space, received subspace, erasure count,
   and surviving subspace.
4. **$\mathfrak{N}$-induced distance, code parameters, error costs, and decoders
   (`Section 5.2`, `Section 6`, `Section 7`, `Section 9`)**: `atomicDist`, `atomicMinDist`,
   `atomicErasureCost`, `atomicInsertionCost`, `atomicTotalError`, `IsSubspaceMinDistDecoder`,
   and `IsAtomicMinDistDecoder`.
5. **Concrete witnesses**: positive and negative witnesses for `IsMinAtomicDecomposition` on
   $\mathbb{F}_2^2$, and an `AtomicOperatorChannel` witness on $\mathbb{F}_2^3$.

## Main declarations

- `Papers.arxiv_2603_21390.isAtom_submodule_iff_finrank_eq_one`,
  `Papers.arxiv_2603_21390.IsAtomicDecomposition`,
  `Papers.arxiv_2603_21390.isAtomicDecomposition_def`,
  `Papers.arxiv_2603_21390.isAtomicDecomposition_iff`,
  `Papers.arxiv_2603_21390.isAtomicDecomposition_empty_iff`,
  `Papers.arxiv_2603_21390.IsAtomicDecomposition.le_of_mem`,
  `Papers.arxiv_2603_21390.IsAtomicDecomposition.finrank_eq_one_of_mem`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition`,
  `Papers.arxiv_2603_21390.isMinAtomicDecomposition_def`,
  `Papers.arxiv_2603_21390.isMinAtomicDecomposition_iff`,
  `Papers.arxiv_2603_21390.isMinAtomicDecomposition_empty_bot`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition.isAtomicDecomposition`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition.eq_empty_of_bot`,
  `Papers.arxiv_2603_21390.IsRedundantAtomicDecomposition`,
  `Papers.arxiv_2603_21390.isRedundantAtomicDecomposition_def`,
  `Papers.arxiv_2603_21390.isRedundantAtomicDecomposition_iff`: atoms and atomic decompositions.
- `Papers.arxiv_2603_21390.IsUnorderedBasis`, `Papers.arxiv_2603_21390.isUnorderedBasis_def`,
  `Papers.arxiv_2603_21390.isUnorderedBasis_iff`,
  `Papers.arxiv_2603_21390.isUnorderedBasis_empty_iff`,
  `Papers.arxiv_2603_21390.IsUnorderedBasis.card_eq_finrank`,
  `Papers.arxiv_2603_21390.IsUnorderedBasis.ne_zero_of_mem`,
  `Papers.arxiv_2603_21390.atomSetOfFinset`, `Papers.arxiv_2603_21390.atomSetOfFinset_def`,
  `Papers.arxiv_2603_21390.mem_atomSetOfFinset`,
  `Papers.arxiv_2603_21390.atomSetOfFinset_empty`,
  `Papers.arxiv_2603_21390.basisAtomSetoid`, `Papers.arxiv_2603_21390.basisAtomSetoid_iff`,
  `Papers.arxiv_2603_21390.minAtomicCount`, `Papers.arxiv_2603_21390.minAtomicCount_def`,
  `Papers.arxiv_2603_21390.minAtomicCount_bot`, `Papers.arxiv_2603_21390.atomicDecompCount`,
  `Papers.arxiv_2603_21390.atomicDecompCount_def`,
  `Papers.arxiv_2603_21390.atomicDecompCount_zero`,
  `Papers.arxiv_2603_21390.atomicDecompCount_one`: unordered bases, atom-set equivalence,
  and counting maps.
- `Papers.arxiv_2603_21390.AtomicOperatorChannel`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.errorSpace`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.errorSpace_def`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.received`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.received_def`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.numErasures`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.numErasures_def`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.survivingSubspace`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.survivingSubspace_def`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.survivingSubspace_le_transmitted`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.survivingSubspace_le_received`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.surviving_atoms_sup_le_transmitted`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.surviving_atoms_sup_le_survivingSubspace`:
  Atomic Operator Channel structure and derived subspace/erasure quantities.
- `Papers.arxiv_2603_21390.atomicDist`, `Papers.arxiv_2603_21390.atomicDist_def`,
  `Papers.arxiv_2603_21390.atomicDist_self`,
  `Papers.arxiv_2603_21390.atomicDist_comm`, `Papers.arxiv_2603_21390.atomicMinDist`,
  `Papers.arxiv_2603_21390.atomicMinDist_def`,
  `Papers.arxiv_2603_21390.atomicErasureCost`, `Papers.arxiv_2603_21390.atomicErasureCost_def`,
  `Papers.arxiv_2603_21390.atomicInsertionCost`,
  `Papers.arxiv_2603_21390.atomicInsertionCost_def`,
  `Papers.arxiv_2603_21390.atomicTotalError`, `Papers.arxiv_2603_21390.atomicTotalError_def`,
  `Papers.arxiv_2603_21390.IsSubspaceMinDistDecoder`,
  `Papers.arxiv_2603_21390.isSubspaceMinDistDecoder_def`,
  `Papers.arxiv_2603_21390.isSubspaceMinDistDecoder_iff`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder`,
  `Papers.arxiv_2603_21390.isAtomicMinDistDecoder_def`,
  `Papers.arxiv_2603_21390.isAtomicMinDistDecoder_iff`:
  $\mathfrak{N}$-induced distance, minimum distance, atomic error measures, and decoders.
- `Papers.arxiv_2603_21390.exists_isMinAtomicDecomposition_fin_two_zmod_two`,
  `Papers.arxiv_2603_21390.exists_not_isMinAtomicDecomposition_fin_two_zmod_two`,
  `Papers.arxiv_2603_21390.exists_atomicOperatorChannel_fin_three_zmod_two`: concrete witnesses.

## Source correspondence

- `arXiv:2603.21390`:
  - Section 3.1:
    `isAtom_submodule_iff_finrank_eq_one`, `IsAtomicDecomposition`, `IsMinAtomicDecomposition`.
  - Section 3.3 (`\label{lem:N-count}` context): `IsUnorderedBasis`, `atomSetOfFinset`,
    `basisAtomSetoid`, `minAtomicCount`, `atomicDecompCount`.
  - Section 4.1 & 4.3: `IsRedundantAtomicDecomposition`,
    `AtomicOperatorChannel`, `AtomicOperatorChannel.errorSpace`, `AtomicOperatorChannel.received`,
    `AtomicOperatorChannel.numErasures`, `AtomicOperatorChannel.survivingSubspace`.
  - Section 5.2: `atomicDist`.
  - Section 6: `atomicMinDist`, `atomicErasureCost`,
    `atomicInsertionCost`, `atomicTotalError`.
  - Section 7 & 9:
    `IsSubspaceMinDistDecoder`, `IsAtomicMinDistDecoder`.
  - Section 8: `atomicDecompCount` ($f(n)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section AtomicDecompositions

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A submodule of a vector space over a division ring is an atom of the submodule lattice if and
only if its vectorial dimension equals `1`. -/
theorem isAtom_submodule_iff_finrank_eq_one {A : Submodule F V} :
    IsAtom A ↔ Module.finrank F A = 1 :=
  Submodule.isAtom_iff_finrank_eq_one

/-- A finite collection $\mathfrak{a}$ of one-dimensional subspaces (atoms) is an *atomic
decomposition* of a subspace $S \le V$ if every $A \in \mathfrak{a}$ is an atom and
$\bigvee_{A \in \mathfrak{a}} A = S$. -/
def IsAtomicDecomposition (𝔞 : Finset (Submodule F V)) (S : Submodule F V) : Prop :=
  (∀ A ∈ 𝔞, IsAtom A) ∧ 𝔞.sup id = S

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsAtomicDecomposition`. -/
theorem isAtomicDecomposition_def (𝔞 : Finset (Submodule F V)) (S : Submodule F V) :
    IsAtomicDecomposition 𝔞 S = ((∀ A ∈ 𝔞, IsAtom A) ∧ 𝔞.sup id = S) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsAtomicDecomposition`. -/
@[simp, grind =]
theorem isAtomicDecomposition_iff {𝔞 : Finset (Submodule F V)} {S : Submodule F V} :
    IsAtomicDecomposition 𝔞 S ↔ (∀ A ∈ 𝔞, IsAtom A) ∧ 𝔞.sup id = S := Iff.rfl

/-- The empty collection is an atomic decomposition of `S` if and only if `S = ⊥`. -/
theorem isAtomicDecomposition_empty_iff {S : Submodule F V} :
    IsAtomicDecomposition (∅ : Finset (Submodule F V)) S ↔ S = ⊥ := by
  simp [eq_comm]

/-- Every atom appearing in an atomic decomposition of `S` is contained in `S`. -/
theorem IsAtomicDecomposition.le_of_mem {𝔞 : Finset (Submodule F V)} {S A : Submodule F V}
    (h : IsAtomicDecomposition 𝔞 S) (hA : A ∈ 𝔞) : A ≤ S :=
  (Finset.le_sup (f := id) hA).trans_eq h.2

/-- Every atom appearing in an atomic decomposition of `S` has dimension `1`. -/
theorem IsAtomicDecomposition.finrank_eq_one_of_mem {𝔞 : Finset (Submodule F V)}
    {S A : Submodule F V} (h : IsAtomicDecomposition 𝔞 S) (hA : A ∈ 𝔞) :
    Module.finrank F A = 1 :=
  isAtom_submodule_iff_finrank_eq_one.mp (h.1 A hA)

/-- An atomic decomposition $\mathfrak{a}$ of $S$ is *minimal* if no proper subset
$\mathfrak{b} \subset \mathfrak{a}$ is an atomic decomposition of $S$. -/
def IsMinAtomicDecomposition (𝔞 : Finset (Submodule F V)) (S : Submodule F V) : Prop :=
  IsAtomicDecomposition 𝔞 S ∧ ∀ 𝔟 ⊂ 𝔞, ¬ IsAtomicDecomposition 𝔟 S

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsMinAtomicDecomposition`. -/
theorem isMinAtomicDecomposition_def (𝔞 : Finset (Submodule F V)) (S : Submodule F V) :
    IsMinAtomicDecomposition 𝔞 S =
      (IsAtomicDecomposition 𝔞 S ∧ ∀ 𝔟 ⊂ 𝔞, ¬ IsAtomicDecomposition 𝔟 S) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsMinAtomicDecomposition`. -/
theorem isMinAtomicDecomposition_iff {𝔞 : Finset (Submodule F V)} {S : Submodule F V} :
    IsMinAtomicDecomposition 𝔞 S ↔
      IsAtomicDecomposition 𝔞 S ∧ ∀ 𝔟 ⊂ 𝔞, ¬ IsAtomicDecomposition 𝔟 S := Iff.rfl

/-- The empty collection is a minimal atomic decomposition of the trivial subspace `⊥`. -/
theorem isMinAtomicDecomposition_empty_bot :
    IsMinAtomicDecomposition (∅ : Finset (Submodule F V)) (⊥ : Submodule F V) := by
  refine ⟨isAtomicDecomposition_empty_iff.mpr rfl, fun 𝔟 h𝔟 _ ↦ ?_⟩
  exact Finset.not_ssubset_empty 𝔟 h𝔟

/-- Every minimal atomic decomposition is in particular an atomic decomposition. -/
theorem IsMinAtomicDecomposition.isAtomicDecomposition {𝔞 : Finset (Submodule F V)}
    {S : Submodule F V} (h : IsMinAtomicDecomposition 𝔞 S) : IsAtomicDecomposition 𝔞 S :=
  h.1

/-- The only minimal atomic decomposition of `⊥` is the empty collection `∅`. -/
theorem IsMinAtomicDecomposition.eq_empty_of_bot {𝔞 : Finset (Submodule F V)}
    (h : IsMinAtomicDecomposition 𝔞 (⊥ : Submodule F V)) : 𝔞 = ∅ := by
  by_contra hne
  exact h.2 ∅ (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    (isAtomicDecomposition_empty_iff.mpr rfl)

/-- An atomic decomposition $\mathfrak{a}$ of $S$ is *redundant* if it contains strictly more
atoms than the dimension of $S$: $\dim_F S < |\mathfrak{a}|$. -/
def IsRedundantAtomicDecomposition (𝔞 : Finset (Submodule F V)) (S : Submodule F V) : Prop :=
  IsAtomicDecomposition 𝔞 S ∧ Module.finrank F S < 𝔞.card

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsRedundantAtomicDecomposition`. -/
theorem isRedundantAtomicDecomposition_def (𝔞 : Finset (Submodule F V)) (S : Submodule F V) :
    IsRedundantAtomicDecomposition 𝔞 S =
      (IsAtomicDecomposition 𝔞 S ∧ Module.finrank F S < 𝔞.card) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsRedundantAtomicDecomposition`. -/
theorem isRedundantAtomicDecomposition_iff {𝔞 : Finset (Submodule F V)} {S : Submodule F V} :
    IsRedundantAtomicDecomposition 𝔞 S ↔
      IsAtomicDecomposition 𝔞 S ∧ Module.finrank F S < 𝔞.card := Iff.rfl

end AtomicDecompositions

section BasesAndCounting

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A finite set $B$ of vectors in $V$ is an *unordered basis* of a subspace $S \le V$ if $B$ is
$F$-linearly independent and spans $S$. -/
def IsUnorderedBasis (B : Finset V) (S : Submodule F V) : Prop :=
  LinearIndepOn F id (B : Set V) ∧ Submodule.span F (B : Set V) = S

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsUnorderedBasis`. -/
theorem isUnorderedBasis_def (B : Finset V) (S : Submodule F V) :
    IsUnorderedBasis B S =
      (LinearIndepOn F id (B : Set V) ∧ Submodule.span F (B : Set V) = S) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsUnorderedBasis`. -/
@[simp, grind =]
theorem isUnorderedBasis_iff {B : Finset V} {S : Submodule F V} :
    IsUnorderedBasis B S ↔
      LinearIndepOn F id (B : Set V) ∧ Submodule.span F (B : Set V) = S := Iff.rfl

/-- The empty finset is an unordered basis of `S` if and only if `S = ⊥`. -/
theorem isUnorderedBasis_empty_iff {S : Submodule F V} :
    IsUnorderedBasis (∅ : Finset V) S ↔ S = ⊥ := by
  simp [eq_comm]

/-- The cardinality of an unordered basis of `S` equals $\dim_F S$. -/
theorem IsUnorderedBasis.card_eq_finrank {B : Finset V} {S : Submodule F V}
    (h : IsUnorderedBasis B S) : B.card = Module.finrank F S := by
  rw [← h.2, finrank_span_finset_eq_card h.1]

/-- Every vector in an unordered basis is nonzero. -/
theorem IsUnorderedBasis.ne_zero_of_mem {B : Finset V} {S : Submodule F V}
    (h : IsUnorderedBasis B S) {v : V} (hv : v ∈ B) : v ≠ 0 :=
  h.1.ne_zero (Finset.mem_coe.mpr hv)

/-- The finite collection $\{\langle v \rangle : v \in B\}$ of cyclic submodules spanned by
vectors of a finite set $B \subseteq V$. -/
noncomputable def atomSetOfFinset (B : Finset V) : Finset (Submodule F V) :=
  @Finset.image _ _ (Classical.decEq _) (fun v ↦ Submodule.span F {v}) B

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomSetOfFinset`. -/
theorem atomSetOfFinset_def (B : Finset V) :
    atomSetOfFinset (F := F) B =
      @Finset.image _ _ (Classical.decEq _) (fun v ↦ Submodule.span F {v}) B := rfl

/-- Membership characterization for `Papers.arxiv_2603_21390.atomSetOfFinset`. -/
@[simp, grind =]
theorem mem_atomSetOfFinset {B : Finset V} {A : Submodule F V} :
    A ∈ atomSetOfFinset B ↔ ∃ v ∈ B, Submodule.span F {v} = A := by
  rw [atomSetOfFinset_def, Finset.mem_image]

/-- The atom set of the empty finset is empty. -/
@[simp, grind =]
theorem atomSetOfFinset_empty : atomSetOfFinset (F := F) (∅ : Finset V) = ∅ := by
  rw [atomSetOfFinset_def, Finset.image_empty]

/-- Equivalence relation on unordered bases of `S` declaring $B_1 \sim B_2$ when they determine
the same collection of one-dimensional subspaces $\{\langle v \rangle : v \in B\}$. -/
def basisAtomSetoid (S : Submodule F V) : Setoid {B : Finset V // IsUnorderedBasis B S} where
  r B₁ B₂ := atomSetOfFinset (F := F) B₁.1 = atomSetOfFinset (F := F) B₂.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence characterization of `Papers.arxiv_2603_21390.basisAtomSetoid`. -/
theorem basisAtomSetoid_iff {S : Submodule F V}
    {B₁ B₂ : {B : Finset V // IsUnorderedBasis B S}} :
    (basisAtomSetoid S).r B₁ B₂ ↔
      atomSetOfFinset (F := F) B₁.1 = atomSetOfFinset (F := F) B₂.1 := Iff.rfl

/-- The invariant $\mathfrak{N}(S)$ assigning to each subspace $S \le V$ the number of its
minimal atomic decompositions. -/
noncomputable def minAtomicCount (S : Submodule F V) : ℕ :=
  Nat.card {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S}

/-- Definitional expansion of `Papers.arxiv_2603_21390.minAtomicCount`. -/
theorem minAtomicCount_def (S : Submodule F V) :
    minAtomicCount S =
      Nat.card {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S} := rfl

/-- The trivial subspace has exactly one minimal atomic decomposition ($\mathfrak{N}(\bot) = 1$).
-/
@[simp, grind =]
theorem minAtomicCount_bot : minAtomicCount (⊥ : Submodule F V) = 1 := by
  rw [minAtomicCount_def]
  exact @Nat.card_unique _ ⟨⟨∅, isMinAtomicDecomposition_empty_bot⟩⟩
    ⟨fun a b ↦ Subtype.ext (a.2.eq_empty_of_bot.trans b.2.eq_empty_of_bot.symm)⟩

/-- Closed-form count $f(n) = \frac{\prod_{i=0}^{n-1}(q^n - q^i)}{n!(q - 1)^n}$ of minimal
atomic decompositions of an $n$-dimensional subspace over a finite field of order $q$. -/
def atomicDecompCount (q n : ℕ) : ℕ :=
  (∏ i ∈ Finset.range n, (q ^ n - q ^ i)) / (n.factorial * (q - 1) ^ n)

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicDecompCount`. -/
theorem atomicDecompCount_def (q n : ℕ) :
    atomicDecompCount q n =
      (∏ i ∈ Finset.range n, (q ^ n - q ^ i)) / (n.factorial * (q - 1) ^ n) := rfl

/-- For dimension `0`, `atomicDecompCount q 0 = 1` for every `q`. -/
@[simp, grind =]
theorem atomicDecompCount_zero (q : ℕ) : atomicDecompCount q 0 = 1 := by
  rw [atomicDecompCount_def]
  simp

/-- For dimension `1` and `1 < q`, `atomicDecompCount q 1 = 1`. -/
theorem atomicDecompCount_one {q : ℕ} (hq : 1 < q) : atomicDecompCount q 1 = 1 := by
  rw [atomicDecompCount_def]
  simp only [Finset.range_one, Finset.prod_singleton, pow_one, pow_zero, Nat.factorial_one,
    one_mul]
  exact Nat.div_self (Nat.sub_pos_of_lt hq)

end BasesAndCounting

section Channel

/-- An *Atomic Operator Channel* configuration transmitting a subspace $S \le V$ via a redundant
atomic decomposition $\mathfrak{a}_S$, subject to atomic erasures retaining
$\mathfrak{a}_S' \subseteq \mathfrak{a}_S$ and atomic insertions $\{B_1, \dots, B_t\}$ disjoint
from $S$. -/
@[ext] structure AtomicOperatorChannel (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] where
  /-- The transmitted subspace $S \le V$. -/
  transmitted : Submodule F V
  /-- The redundant atomic decomposition $\mathfrak{a}_S$ input to the channel. -/
  inputAtoms : Finset (Submodule F V)
  /-- The collection $\mathfrak{a}_S' \subseteq \mathfrak{a}_S$ of surviving atoms. -/
  survivingAtoms : Finset (Submodule F V)
  /-- The collection $\{B_1, \dots, B_t\}$ of inserted atoms disjoint from $S$. -/
  insertedAtoms : Finset (Submodule F V)
  /-- Redundancy of the transmitted atomic decomposition ($\dim_F S < |\mathfrak{a}_S|$). -/
  isRedundant : IsRedundantAtomicDecomposition inputAtoms transmitted
  /-- Surviving atoms form a subset of the input atoms ($\mathfrak{a}_S' \subseteq \mathfrak{a}_S$).
  -/
  surviving_subset : survivingAtoms ⊆ inputAtoms
  /-- Every inserted subspace is a one-dimensional atom. -/
  inserted_isAtom : ∀ B ∈ insertedAtoms, IsAtom B
  /-- Every inserted atom is disjoint from the transmitted subspace ($B \cap S = \bot$). -/
  inserted_disjoint : ∀ B ∈ insertedAtoms, Disjoint B transmitted

namespace AtomicOperatorChannel

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The error space $E = \bigvee_{B \in \mathrm{insertedAtoms}} B$ produced by atomic insertions.
-/
def errorSpace (ch : AtomicOperatorChannel F V) : Submodule F V :=
  ch.insertedAtoms.sup id

/-- Definitional expansion of `AtomicOperatorChannel.errorSpace`. -/
theorem errorSpace_def (ch : AtomicOperatorChannel F V) :
    ch.errorSpace = ch.insertedAtoms.sup id := rfl

/-- The received subspace $U = \bigvee_{A \in \mathfrak{a}_S'} A \vee E$ observed by the
receiver. -/
def received (ch : AtomicOperatorChannel F V) : Submodule F V :=
  ch.survivingAtoms.sup id ⊔ ch.errorSpace

/-- Definitional expansion of `AtomicOperatorChannel.received`. -/
theorem received_def (ch : AtomicOperatorChannel F V) :
    ch.received = ch.survivingAtoms.sup id ⊔ ch.errorSpace := rfl

/-- The number of atomic erasures $|\mathfrak{a}_S| - |\mathfrak{a}_S'|$. -/
def numErasures (ch : AtomicOperatorChannel F V) : ℕ :=
  ch.inputAtoms.card - ch.survivingAtoms.card

/-- Definitional expansion of `AtomicOperatorChannel.numErasures`. -/
theorem numErasures_def (ch : AtomicOperatorChannel F V) :
    ch.numErasures = ch.inputAtoms.card - ch.survivingAtoms.card := rfl

/-- The surviving portion $S' = S \cap U$ of the transmitted subspace inside the received
subspace. -/
def survivingSubspace (ch : AtomicOperatorChannel F V) : Submodule F V :=
  ch.transmitted ⊓ ch.received

/-- Definitional expansion of `AtomicOperatorChannel.survivingSubspace`. -/
theorem survivingSubspace_def (ch : AtomicOperatorChannel F V) :
    ch.survivingSubspace = ch.transmitted ⊓ ch.received := rfl

/-- The surviving subspace is contained in the transmitted subspace. -/
theorem survivingSubspace_le_transmitted (ch : AtomicOperatorChannel F V) :
    ch.survivingSubspace ≤ ch.transmitted :=
  inf_le_left

/-- The surviving subspace is contained in the received subspace. -/
theorem survivingSubspace_le_received (ch : AtomicOperatorChannel F V) :
    ch.survivingSubspace ≤ ch.received :=
  inf_le_right

/-- The span of the surviving atoms is contained in the transmitted subspace. -/
theorem surviving_atoms_sup_le_transmitted (ch : AtomicOperatorChannel F V) :
    ch.survivingAtoms.sup id ≤ ch.transmitted :=
  (Finset.sup_mono ch.surviving_subset).trans_eq ch.isRedundant.1.2

/-- The span of the surviving atoms is contained in the surviving subspace $S \cap U$. -/
theorem surviving_atoms_sup_le_survivingSubspace (ch : AtomicOperatorChannel F V) :
    ch.survivingAtoms.sup id ≤ ch.survivingSubspace :=
  le_inf ch.surviving_atoms_sup_le_transmitted (le_sup_left.trans_eq ch.received_def.symm)

end AtomicOperatorChannel

end Channel

section DistanceAndDecoders

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The $\mathfrak{N}$-induced distance
$d_{\mathfrak{N}}(S, T) = \mathfrak{N}(S) + \mathfrak{N}(T) - 2\,\mathfrak{N}(S \cap T)$
between two subspaces $S, T \le V$. -/
noncomputable def atomicDist (S T : Submodule F V) : ℝ :=
  (minAtomicCount S : ℝ) + (minAtomicCount T : ℝ) - 2 * (minAtomicCount (S ⊓ T) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicDist`. -/
theorem atomicDist_def (S T : Submodule F V) :
    atomicDist S T =
      (minAtomicCount S : ℝ) + (minAtomicCount T : ℝ) - 2 * (minAtomicCount (S ⊓ T) : ℝ) := rfl

/-- The $\mathfrak{N}$-induced distance from a subspace to itself is zero. -/
@[simp, grind =]
theorem atomicDist_self (S : Submodule F V) : atomicDist S S = 0 := by
  rw [atomicDist_def, inf_idem]
  ring

/-- The $\mathfrak{N}$-induced distance is symmetric. -/
theorem atomicDist_comm (S T : Submodule F V) : atomicDist S T = atomicDist T S := by
  rw [atomicDist_def, atomicDist_def, inf_comm]
  ring

/-- The minimum $\mathfrak{N}$-induced distance
$D(\mathcal{C}) = \inf \{d_{\mathfrak{N}}(X, Y) : X, Y \in \mathcal{C},\, X \neq Y\}$
of a subspace code $\mathcal{C}$. -/
noncomputable def atomicMinDist (C : Set (Submodule F V)) : ℝ :=
  sInf {d : ℝ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ d = atomicDist X Y}

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicMinDist`. -/
theorem atomicMinDist_def (C : Set (Submodule F V)) :
    atomicMinDist C = sInf {d : ℝ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ d = atomicDist X Y} := rfl

/-- The atomic erasure cost $\epsilon(S, S') := d_{\mathfrak{N}}(S, S')$ measuring structural loss
from the transmitted subspace $S$ to its surviving portion $S'$. -/
noncomputable def atomicErasureCost (S S' : Submodule F V) : ℝ :=
  atomicDist S S'

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicErasureCost`. -/
theorem atomicErasureCost_def (S S' : Submodule F V) :
    atomicErasureCost S S' = atomicDist S S' := rfl

/-- The atomic insertion cost $\iota(U, S') := d_{\mathfrak{N}}(U, S')$ measuring distortion from
insertions beyond the surviving subspace $S'$. -/
noncomputable def atomicInsertionCost (U S' : Submodule F V) : ℝ :=
  atomicDist U S'

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicInsertionCost`. -/
theorem atomicInsertionCost_def (U S' : Submodule F V) :
    atomicInsertionCost U S' = atomicDist U S' := rfl

/-- The total atomic error $\delta(U, S) := d_{\mathfrak{N}}(U, S)$ between received subspace $U$
and transmitted subspace $S$. -/
noncomputable def atomicTotalError (U S : Submodule F V) : ℝ :=
  atomicDist U S

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicTotalError`. -/
theorem atomicTotalError_def (U S : Submodule F V) :
    atomicTotalError U S = atomicDist U S := rfl

/-- Predicate expressing that `M₁` is a minimum-distance decoder for code `C` with respect to the
classical subspace distance `SubspaceCode.subspaceDist`. -/
def IsSubspaceMinDistDecoder (C : Set (Submodule F V))
    (M₁ : Submodule F V → Submodule F V) : Prop :=
  ∀ U, M₁ U ∈ C ∧ ∀ T ∈ C, subspaceDist U (M₁ U) ≤ subspaceDist U T

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsSubspaceMinDistDecoder`. -/
theorem isSubspaceMinDistDecoder_def (C : Set (Submodule F V))
    (M₁ : Submodule F V → Submodule F V) :
    IsSubspaceMinDistDecoder C M₁ =
      (∀ U, M₁ U ∈ C ∧ ∀ T ∈ C, subspaceDist U (M₁ U) ≤ subspaceDist U T) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsSubspaceMinDistDecoder`. -/
@[simp, grind =]
theorem isSubspaceMinDistDecoder_iff {C : Set (Submodule F V)}
    {M₁ : Submodule F V → Submodule F V} :
    IsSubspaceMinDistDecoder C M₁ ↔
      ∀ U, M₁ U ∈ C ∧ ∀ T ∈ C, subspaceDist U (M₁ U) ≤ subspaceDist U T := Iff.rfl

/-- Predicate expressing that `M₂` is a minimum-distance decoder for code `C` with respect to the
$\mathfrak{N}$-induced distance `Papers.arxiv_2603_21390.atomicDist`. -/
def IsAtomicMinDistDecoder (C : Set (Submodule F V))
    (M₂ : Submodule F V → Submodule F V) : Prop :=
  ∀ U, M₂ U ∈ C ∧ ∀ T ∈ C, atomicDist U (M₂ U) ≤ atomicDist U T

/-- Definitional expansion of `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder`. -/
theorem isAtomicMinDistDecoder_def (C : Set (Submodule F V))
    (M₂ : Submodule F V → Submodule F V) :
    IsAtomicMinDistDecoder C M₂ =
      (∀ U, M₂ U ∈ C ∧ ∀ T ∈ C, atomicDist U (M₂ U) ≤ atomicDist U T) := rfl

/-- Equivalence characterization of `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder`. -/
@[simp, grind =]
theorem isAtomicMinDistDecoder_iff {C : Set (Submodule F V)}
    {M₂ : Submodule F V → Submodule F V} :
    IsAtomicMinDistDecoder C M₂ ↔
      ∀ U, M₂ U ∈ C ∧ ∀ T ∈ C, atomicDist U (M₂ U) ≤ atomicDist U T := Iff.rfl

end DistanceAndDecoders

section ConcreteWitnesses

private lemma zmod_two_fin_two_basis_props :
    let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
    let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
    let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
    let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
    IsAtom L₀ ∧ IsAtom L₁ ∧ L₀ ≠ L₁ ∧ e₀ ∉ L₁ ∧ e₁ ∉ L₀ ∧ L₀ ⊔ L₁ = ⊤ := by
  intro e₀ e₁ L₀ L₁
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have ha₀ : IsAtom L₀ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₀)
  have ha₁ : IsAtom L₁ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₁)
  have he₀_notMem : e₀ ∉ L₁ := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 := congr_fun ha 0
    simp [e₀, e₁] at h0
  have he₁_notMem : e₁ ∉ L₀ := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h1 := congr_fun ha 1
    simp [e₀, e₁] at h1
  have hne : L₀ ≠ L₁ := fun h ↦ he₀_notMem (h ▸ Submodule.subset_span (Set.mem_singleton _))
  have htop : L₀ ⊔ L₁ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨v 0 • e₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      v 1 • e₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    ext i
    fin_cases i <;> simp [e₀, e₁]
  exact ⟨ha₀, ha₁, hne, he₀_notMem, he₁_notMem, htop⟩

/-- Positive witness on $\mathbb{F}_2^2$: the pair of coordinate lines forms a minimal atomic
decomposition of `⊤` of cardinality `2`. -/
theorem exists_isMinAtomicDecomposition_fin_two_zmod_two :
    ∃ 𝔞 : Finset (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      IsMinAtomicDecomposition 𝔞 ⊤ ∧ 𝔞.card = 2 := by
  classical
  let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
  let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
  obtain ⟨ha₀, ha₁, hne, he₀_notMem, he₁_notMem, htop⟩ := zmod_two_fin_two_basis_props
  refine ⟨{L₀, L₁}, ⟨⟨?_, ?_⟩, ?_⟩, Finset.card_pair hne⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ha₀
    · rw [Finset.mem_singleton.mp hA]
      exact ha₁
  · rw [Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq]
    exact htop
  · intro 𝔟 h𝔟 hdecomp
    have hsub := Finset.ssubset_iff_subset_ne.mp h𝔟
    by_cases h0 : L₀ ∈ 𝔟
    · have h1 : L₁ ∉ 𝔟 := fun h1 ↦ hsub.2 (Finset.Subset.antisymm hsub.1 (by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact h0
        · rwa [Finset.mem_singleton.mp hA]))
      have h𝔟0 : 𝔟 ⊆ {L₀} := fun A hA ↦ by
        rcases Finset.mem_insert.mp (hsub.1 hA) with rfl | hA'
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hA' ▸ hA) h1
      have hle : (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≤ L₀ :=
        hdecomp.2.symm.le.trans ((Finset.sup_mono h𝔟0).trans_eq (Finset.sup_singleton))
      exact he₁_notMem (hle Submodule.mem_top)
    · have h𝔟1 : 𝔟 ⊆ {L₁} := fun A hA ↦ by
        rcases Finset.mem_insert.mp (hsub.1 hA) with rfl | hA'
        · exact absurd hA h0
        · exact hA'
      have hle : (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≤ L₁ :=
        hdecomp.2.symm.le.trans ((Finset.sup_mono h𝔟1).trans_eq (Finset.sup_singleton))
      exact he₀_notMem (hle Submodule.mem_top)

/-- Negative witness on $\mathbb{F}_2^2$: the three lines of $\mathbb{F}_2^2$ form an atomic
decomposition of `⊤` that is not minimal. -/
theorem exists_not_isMinAtomicDecomposition_fin_two_zmod_two :
    ∃ 𝔞 : Finset (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      IsAtomicDecomposition 𝔞 ⊤ ∧ ¬ IsMinAtomicDecomposition 𝔞 ⊤ := by
  classical
  let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
  let e₂ : Fin 2 → ZMod 2 := e₀ + e₁
  let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
  let L₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₂}
  obtain ⟨ha₀, ha₁, _, _, _, htop⟩ := zmod_two_fin_two_basis_props
  have he₂ : e₂ ≠ 0 := fun h ↦ by simpa [e₂, e₀, e₁] using congr_fun h 0
  have ha₂ : IsAtom L₂ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₂)
  have h2_not_01 : L₂ ∉ ({L₀, L₁} : Finset (Submodule (ZMod 2) (Fin 2 → ZMod 2))) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h20 | h21
    · have he₂_in : e₂ ∈ L₀ := h20 ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_span_singleton] at he₂_in
      obtain ⟨a, ha⟩ := he₂_in
      have h1 := congr_fun ha 1
      simp [e₂, e₀, e₁] at h1
    · rw [Finset.mem_singleton] at h21
      have he₂_in : e₂ ∈ L₁ := h21 ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_span_singleton] at he₂_in
      obtain ⟨a, ha⟩ := he₂_in
      have h0 := congr_fun ha 0
      simp [e₂, e₀, e₁] at h0
  have h01_decomp : IsAtomicDecomposition ({L₀, L₁} : Finset (Submodule (ZMod 2) (Fin 2 → ZMod 2)))
      ⊤ := by
    refine ⟨fun A hA ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ha₀
      · rw [Finset.mem_singleton.mp hA]
        exact ha₁
    · rw [Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq]
      exact htop
  refine ⟨insert L₂ {L₀, L₁}, ⟨fun A hA ↦ ?_, ?_⟩, fun hmin ↦ ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ha₂
    · exact h01_decomp.1 A hA
  · rw [Finset.sup_insert, id_eq, h01_decomp.2, sup_top_eq]
  · exact hmin.2 {L₀, L₁} (Finset.ssubset_insert h2_not_01) h01_decomp

/-- Concrete inhabitation witness on $\mathbb{F}_2^3$: there exists an `AtomicOperatorChannel`
transmitting a $2$-dimensional plane using $3$ input atoms, suffering $1$ erasure and $1$ disjoint
insertion. -/
theorem exists_atomicOperatorChannel_fin_three_zmod_two :
    ∃ ch : AtomicOperatorChannel (ZMod 2) (Fin 3 → ZMod 2),
      Module.finrank (ZMod 2) ch.transmitted = 2 ∧
        ch.numErasures = 1 ∧ ch.insertedAtoms.card = 1 := by
  classical
  let e₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 3 → ZMod 2 := Pi.single 1 1
  let e₂ : Fin 3 → ZMod 2 := Pi.single 2 1
  let e₀₁ : Fin 3 → ZMod 2 := e₀ + e₁
  let S : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀, e₁}
  let L₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  let L₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
  let L₀₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀₁}
  let L₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₂}
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have he₂ : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congr_fun h 2
  have he₀₁ : e₀₁ ≠ 0 := fun h ↦ by simpa [e₀₁, e₀, e₁] using congr_fun h 0
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using congr_fun h 0
  have ha₀ : IsAtom L₀ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₀)
  have ha₁ : IsAtom L₁ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₁)
  have ha₀₁ : IsAtom L₀₁ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₀₁)
  have ha₂ : IsAtom L₂ := isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₂)
  have hli : LinearIndepOn (ZMod 2) id ({e₀, e₁} : Set (Fin 3 → ZMod 2)) := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg x
    have he01 : e₀ ∈ ({e₀, e₁} : Set (Fin 3 → ZMod 2)) := Set.mem_insert e₀ {e₁}
    have he11 : e₁ ∈ ({e₀, e₁} : Set (Fin 3 → ZMod 2)) :=
      Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)
    have hsum : ∑ y : ({e₀, e₁} : Set (Fin 3 → ZMod 2)), g y • y.1 =
        g ⟨e₀, he01⟩ • e₀ + g ⟨e₁, he11⟩ • e₁ := by
      let s0 : ({e₀, e₁} : Set (Fin 3 → ZMod 2)) := ⟨e₀, he01⟩
      let s1 : ({e₀, e₁} : Set (Fin 3 → ZMod 2)) := ⟨e₁, he11⟩
      have hne_s : s0 ≠ s1 := fun h ↦ he₀_ne_e₁ (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset ({e₀, e₁} : Set (Fin 3 → ZMod 2))) = {s0, s1} := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases y.2 with hy | hy
        · exact Or.inl (Subtype.ext hy)
        · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
      rw [huniv, Finset.sum_pair hne_s]
    simp only [id_eq] at hg
    rw [hsum] at hg
    have hg0 : g ⟨e₀, he01⟩ = 0 := by
      have h0 := congr_fun hg 0
      simpa [e₀, e₁] using h0
    have hg1 : g ⟨e₁, he11⟩ = 0 := by
      have h1 := congr_fun hg 1
      simpa [e₀, e₁] using h1
    rcases x.2 with hx | hx
    · have hxeq : x = ⟨e₀, he01⟩ := Subtype.ext hx
      rwa [hxeq]
    · have hxeq : x = ⟨e₁, he11⟩ := Subtype.ext (Set.mem_singleton_iff.mp hx)
      rwa [hxeq]
  have hfinrank_S : Module.finrank (ZMod 2) S = 2 := by
    have hcoe : (({e₀, e₁} : Finset (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) = {e₀, e₁} := by
      simp
    have hli_f : LinearIndepOn (ZMod 2) id
        (({e₀, e₁} : Finset (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) :=
      hcoe ▸ hli
    have hdim := finrank_span_finset_eq_card hli_f
    rw [hcoe, Finset.card_pair he₀_ne_e₁] at hdim
    exact hdim
  have hL₀_ne_L₁ : L₀ ≠ L₁ := fun h ↦ by
    have hmem : e₀ ∈ L₁ := h ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 := congr_fun ha 0
    simp [e₀, e₁] at h0
  have hL₀₁_not_mem : L₀₁ ∉ ({L₀, L₁} : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · have hmem' : e₀₁ ∈ L₀ := h0 ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_span_singleton] at hmem'
      obtain ⟨a, ha⟩ := hmem'
      have h1' := congr_fun ha 1
      simp [e₀₁, e₀, e₁] at h1'
    · rw [Finset.mem_singleton] at h1
      have hmem' : e₀₁ ∈ L₁ := h1 ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_span_singleton] at hmem'
      obtain ⟨a, ha⟩ := hmem'
      have h0' := congr_fun ha 0
      simp [e₀₁, e₀, e₁] at h0'
  have hL₀L₁_sup : L₀ ⊔ L₁ = S := by
    simp only [L₀, L₁, S, ← Submodule.span_union, Set.singleton_union]
  have hL₀₁_le_S : L₀₁ ≤ S := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem S (Submodule.subset_span (Set.mem_insert e₀ {e₁}))
      (Submodule.subset_span (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)))
  let inputA : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := insert L₀₁ {L₀, L₁}
  let survA : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := {L₀, L₁}
  have hinput_card : inputA.card = 3 := by
    rw [Finset.card_insert_of_notMem hL₀₁_not_mem, Finset.card_pair hL₀_ne_L₁]
  have hred : IsRedundantAtomicDecomposition inputA S := by
    refine ⟨⟨fun A hA ↦ ?_, ?_⟩, ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ha₀₁
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ha₀
        · rw [Finset.mem_singleton.mp hA]
          exact ha₁
    · rw [Finset.sup_insert, id_eq, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq,
        hL₀L₁_sup, sup_eq_right.mpr hL₀₁_le_S]
    · rw [hfinrank_S, hinput_card]
      decide
  have hdisj : Disjoint L₂ S := by
    rw [Submodule.disjoint_def]
    intro x hx2 hxS
    rw [Submodule.mem_span_singleton] at hx2
    obtain ⟨c, rfl⟩ := hx2
    have hcoord2 : ∀ y ∈ S, y 2 = 0 := by
      intro y hy
      rw [← hL₀L₁_sup, Submodule.mem_sup] at hy
      obtain ⟨y0, hy0, y1, hy1, rfl⟩ := hy
      rw [Submodule.mem_span_singleton] at hy0 hy1
      obtain ⟨a0, rfl⟩ := hy0
      obtain ⟨a1, rfl⟩ := hy1
      simp [e₀, e₁]
    have hc0 : c = 0 := by
      have h2 := hcoord2 (c • e₂) hxS
      simpa [e₂] using h2
    simp [hc0]
  refine ⟨{
    transmitted := S
    inputAtoms := inputA
    survivingAtoms := survA
    insertedAtoms := {L₂}
    isRedundant := hred
    surviving_subset := Finset.subset_insert L₀₁ {L₀, L₁}
    inserted_isAtom := fun B hB ↦ by rwa [Finset.mem_singleton.mp hB]
    inserted_disjoint := fun B hB ↦ by rwa [Finset.mem_singleton.mp hB]
  }, hfinrank_S, ?_, Finset.card_singleton L₂⟩
  rw [AtomicOperatorChannel.numErasures_def]
  dsimp only
  rw [hinput_card, Finset.card_pair hL₀_ne_L₁]

end ConcreteWitnesses

end Papers.arxiv_2603_21390
