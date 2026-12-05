module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima and Jorge Vielma,
   "Goldbach and Alexandroff Shake Hands", arXiv:2610.25573 (v1, 2026-10-18),
   https://arxiv.org/abs/2610.25573v1. Original paper copyright (c) 2026 Lourival Lima and Jorge
   Vielma, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties of any kind (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md. -/

public import PaperLib.Topology.Compactness.Supercompact
public import Papers.arxiv_2610_25573.GoldbachTopology

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Goldbach Exceptions, Admissible Subspace, Compactness, and Supercompactness

This module formalizes the Goldbach exception set $\mathcal{E}_G$, its clopen decomposition with the
admissible subspace $G = E_6 \setminus \mathcal{E}_G$, and the compactness and supercompactness
characterizations of the Goldbach relational Alexandroff space $(E_6, \tau_G)$ from Section 5 of
Lourival Lima and Jorge Vielma, *Goldbach and Alexandroff Shake Hands* (`arXiv:2610.25573v1`), in
standard Lean axioms.

Specifically, we establish:
1. **Goldbach exception set $\mathcal{E}_G$ and admissible complement $G = E_6 \setminus
   \mathcal{E}_G$**: set-builder definitions `GoldbachAlexandroff.goldbachExceptions` and
   `GoldbachAlexandroff.goldbachAdmissibleSet` on `EvenGeSix`, identification and bijection with
   `Goldbach.exceptions` in `ℕ`, equivalence of $\mathcal{E}_G = \emptyset$ (and $G = E_6$) with
   `GoldbachConjecture`, and concrete witnesses at $6$, $8$, and $10$.
2. **Clopen decomposition and discrete exception subspace**: clopenness of every exception singleton
   $\{c\}$ ($c \in \mathcal{E}_G$), discreteness of the subspace `↥goldbachExceptions`, clopenness
   of both `goldbachAdmissibleSet` and `goldbachExceptions` in `EvenGeSix`, and containment of
   `goldbachAdmissibleSet` inside every open neighborhood of $6$.
3. **Unconditional structure of the admissible subspace `↥goldbachAdmissibleSet`**: focal-point
   containment of $6$ in every nonempty closed subset of `↥goldbachAdmissibleSet`, exact singleton
   closure core `{goldbachAdmissibleSix}`, refutation of `TopologicalSpace.WR0Space`,
   connectedness, supercompactness, compactness, and unconditional infinitude and nontriviality
   witnessed by the prime doubles $2p \in E_6$ for odd primes $p \ge 3$.
4. **Compactness and supercompactness of $(E_6, \tau_G)$**: equivalence of compactness and
   supercompactness of `EvenGeSix` with finiteness of `goldbachExceptions` (and of
   `Goldbach.exceptions`), together with conditional compactness and supercompactness of
   `EvenGeSix` under `GoldbachConjecture`.

## Main declarations

- **Goldbach exception set $\mathcal{E}_G$ and admissible set $G = E_6 \setminus \mathcal{E}_G$**:
  - `GoldbachAlexandroff.goldbachExceptions`, `GoldbachAlexandroff.goldbachExceptions_def`,
    `GoldbachAlexandroff.mem_goldbachExceptions_iff`,
    `GoldbachAlexandroff.mem_goldbachExceptions_iff_not_isSumOfTwoPrimes`,
    `GoldbachAlexandroff.val_mem_exceptions_iff`,
    `GoldbachAlexandroff.image_val_goldbachExceptions`,
    `GoldbachAlexandroff.equivGoldbachExceptions`,
    `GoldbachAlexandroff.coe_equivGoldbachExceptions_apply`,
    `GoldbachAlexandroff.val_coe_equivGoldbachExceptions_symm_apply`,
    `GoldbachAlexandroff.goldbachExceptions_finite_iff_nat`,
    `GoldbachAlexandroff.goldbachExceptions_eq_empty_iff`,
    `GoldbachAlexandroff.six_notMem_goldbachExceptions`,
    `GoldbachAlexandroff.eight_notMem_goldbachExceptions`,
    `GoldbachAlexandroff.ten_notMem_goldbachExceptions`.
  - `GoldbachAlexandroff.goldbachAdmissibleSet`, `GoldbachAlexandroff.goldbachAdmissibleSet_def`,
    `GoldbachAlexandroff.mem_goldbachAdmissibleSet_iff`,
    `GoldbachAlexandroff.mem_goldbachAdmissibleSet_iff_isSumOfTwoPrimes`,
    `GoldbachAlexandroff.compl_goldbachExceptions`,
    `GoldbachAlexandroff.compl_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.goldbachAdmissibleSet_union_goldbachExceptions`,
    `GoldbachAlexandroff.disjoint_goldbachAdmissibleSet_goldbachExceptions`,
    `GoldbachAlexandroff.goldbachAdmissibleSet_eq_univ_iff`,
    `GoldbachAlexandroff.six_mem_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.eight_mem_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.ten_mem_goldbachAdmissibleSet`.
- **Topological decomposition**:
  - `GoldbachAlexandroff.isOpen_singleton_of_mem_goldbachExceptions`,
    `GoldbachAlexandroff.isClosed_singleton_of_mem_goldbachExceptions`,
    `GoldbachAlexandroff.isClopen_singleton_of_mem_goldbachExceptions`,
    `GoldbachAlexandroff.instDiscreteTopologyGoldbachExceptions`.
  - `GoldbachAlexandroff.isOpen_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.isClosed_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.isClopen_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.isOpen_goldbachExceptions`,
    `GoldbachAlexandroff.isClosed_goldbachExceptions`,
    `GoldbachAlexandroff.isClopen_goldbachExceptions`,
    `GoldbachAlexandroff.goldbachAdmissibleSet_subset_of_isOpen_of_six_mem`.
- **Unconditional properties of the admissible subspace `↥goldbachAdmissibleSet`**:
  - `GoldbachAlexandroff.goldbachAdmissibleSix`,
    `GoldbachAlexandroff.coe_goldbachAdmissibleSix`,
    `GoldbachAlexandroff.instInhabitedGoldbachAdmissibleSet`,
    `GoldbachAlexandroff.isClosed_singleton_goldbachAdmissibleSix`,
    `GoldbachAlexandroff.goldbachAdmissibleSix_mem_of_isClosed_nonempty`,
    `GoldbachAlexandroff.goldbachAdmissibleSix_mem_closure_singleton`,
    `GoldbachAlexandroff.closure_singleton_goldbachAdmissibleSix`,
    `GoldbachAlexandroff.singletonClosureCore_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.globalCore_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.not_wr0Space_goldbachAdmissibleSet`,
    `GoldbachAlexandroff.instConnectedSpaceGoldbachAdmissibleSet`,
    `GoldbachAlexandroff.instSupercompactSpaceGoldbachAdmissibleSet`,
    `GoldbachAlexandroff.instCompactSpaceGoldbachAdmissibleSet`.
  - `GoldbachAlexandroff.two_mul_mem_e6Set_of_three_le`,
    `GoldbachAlexandroff.EvenGeSix.doubleOfThreeLe`,
    `GoldbachAlexandroff.EvenGeSix.doubleOfThreeLe_val`,
    `GoldbachAlexandroff.mem_primeSet_doubleOfThreeLe_of_prime`,
    `GoldbachAlexandroff.doubleOfThreeLe_mem_goldbachAdmissibleSet_of_prime`,
    `GoldbachAlexandroff.goldbachAdmissibleSet_infinite`,
    `GoldbachAlexandroff.instInfiniteGoldbachAdmissibleSet`,
    `GoldbachAlexandroff.instNontrivialGoldbachAdmissibleSet`.
- **Compactness and supercompactness characterizations of $(E_6, \tau_G)$**:
  - `GoldbachAlexandroff.compactSpace_evenGeSix_iff_goldbachExceptions_finite`,
    `GoldbachAlexandroff.compactSpace_evenGeSix_iff_nat_exceptions_finite`,
    `GoldbachAlexandroff.compactSpace_evenGeSix_of_goldbachConjecture`.
  - `GoldbachAlexandroff.goldbach_compact_supercompact_exceptions_finite_tfae`,
    `GoldbachAlexandroff.supercompactSpace_evenGeSix_iff_compactSpace`,
    `GoldbachAlexandroff.supercompactSpace_evenGeSix_iff_goldbachExceptions_finite`,
    `GoldbachAlexandroff.supercompactSpace_evenGeSix_iff_nat_exceptions_finite`,
    `GoldbachAlexandroff.supercompactSpace_evenGeSix_of_goldbachConjecture`.

## Source correspondence

Source file: `paper.tex` (`arXiv:2610.25573v1`).

- Section 5, Goldbach exception set $\mathcal{E}_G = \{m \in E_6 : S(m) = \emptyset\}$ and
  admissible complement $G = E_6 \setminus \mathcal{E}_G$:
  `GoldbachAlexandroff.goldbachExceptions`, `GoldbachAlexandroff.goldbachExceptions_def`,
  `GoldbachAlexandroff.mem_goldbachExceptions_iff`,
  `GoldbachAlexandroff.image_val_goldbachExceptions`,
  `GoldbachAlexandroff.equivGoldbachExceptions`,
  `GoldbachAlexandroff.goldbachExceptions_finite_iff_nat`,
  `GoldbachAlexandroff.goldbachExceptions_eq_empty_iff`,
  `GoldbachAlexandroff.goldbachAdmissibleSet`, `GoldbachAlexandroff.goldbachAdmissibleSet_def`,
  `GoldbachAlexandroff.mem_goldbachAdmissibleSet_iff`.
- Section 5 (`\label{thm:goldbach-compact}`, compactness characterization and open-cover
  decomposition):
  `GoldbachAlexandroff.isOpen_singleton_of_mem_goldbachExceptions`,
  `GoldbachAlexandroff.isOpen_goldbachAdmissibleSet`,
  `GoldbachAlexandroff.goldbachAdmissibleSet_subset_of_isOpen_of_six_mem`,
  `GoldbachAlexandroff.compactSpace_evenGeSix_iff_goldbachExceptions_finite`,
  `GoldbachAlexandroff.compactSpace_evenGeSix_iff_nat_exceptions_finite`.
- Section 5 (`\label{cor:goldbach-compact}`, conditional compactness under the Strong Goldbach
  Conjecture):
  `GoldbachAlexandroff.compactSpace_evenGeSix_of_goldbachConjecture`.
- Section 5 (`\label{cor:goldbach-supercompact}`, supercompactness equivalence, clopen decomposition
  $E_6 = (E_6 \setminus \mathcal{E}_G) \sqcup \bigcup_{c \in \mathcal{E}_G} \{c\}$, and focal
  supercompactness of $E_6 \setminus \mathcal{E}_G$):
  `GoldbachAlexandroff.instDiscreteTopologyGoldbachExceptions`,
  `GoldbachAlexandroff.isClopen_goldbachAdmissibleSet`,
  `GoldbachAlexandroff.isClopen_goldbachExceptions`,
  `GoldbachAlexandroff.goldbachAdmissibleSix_mem_of_isClosed_nonempty`,
  `GoldbachAlexandroff.instSupercompactSpaceGoldbachAdmissibleSet`,
  `GoldbachAlexandroff.goldbach_compact_supercompact_exceptions_finite_tfae`,
  `GoldbachAlexandroff.supercompactSpace_evenGeSix_iff_compactSpace`,
  `GoldbachAlexandroff.supercompactSpace_evenGeSix_iff_goldbachExceptions_finite`,
  `GoldbachAlexandroff.supercompactSpace_evenGeSix_of_goldbachConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set

namespace GoldbachAlexandroff

/-! ### 1. Goldbach exceptions $\mathcal{E}_G$ and admissible set $G$ -/

/-- The set of Goldbach exceptions $\mathcal{E}_G = \{m \in E_6 : S(m) = \emptyset\}$ in
`EvenGeSix`. -/
def goldbachExceptions : Set EvenGeSix :=
  {m : EvenGeSix | m.primeSet = ∅}

/-- Explicit set-builder unfolding of `GoldbachAlexandroff.goldbachExceptions`. -/
theorem goldbachExceptions_def :
    goldbachExceptions = {m : EvenGeSix | m.primeSet = ∅} :=
  rfl

/-- Membership characterization for `GoldbachAlexandroff.goldbachExceptions`. -/
@[simp, grind =]
theorem mem_goldbachExceptions_iff {m : EvenGeSix} :
    m ∈ goldbachExceptions ↔ m.primeSet = ∅ :=
  Iff.rfl

/-- An element `m : EvenGeSix` belongs to `goldbachExceptions` if and only if `m.val` is not a sum
of two primes. -/
theorem mem_goldbachExceptions_iff_not_isSumOfTwoPrimes {m : EvenGeSix} :
    m ∈ goldbachExceptions ↔ ¬ Goldbach.IsSumOfTwoPrimes m.val := by
  rw [mem_goldbachExceptions_iff, ← not_nonempty_iff_eq_empty,
    EvenGeSix.primeSet_nonempty_iff_isSumOfTwoPrimes]

/-- An element `m : EvenGeSix` belongs to `goldbachExceptions` if and only if `m.val` belongs to
`Goldbach.exceptions`. -/
theorem val_mem_exceptions_iff {m : EvenGeSix} :
    m.val ∈ Goldbach.exceptions ↔ m ∈ goldbachExceptions := by
  rw [Goldbach.mem_exceptions_iff, mem_goldbachExceptions_iff, m.primeSet_def]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨m.even, m.six_le, h⟩⟩

/-- Projecting `goldbachExceptions` to `ℕ` via `EvenGeSix.val` recovers `Goldbach.exceptions`. -/
@[simp]
theorem image_val_goldbachExceptions :
    EvenGeSix.val '' goldbachExceptions = Goldbach.exceptions := by
  ext n
  simp only [mem_image, mem_goldbachExceptions_iff, Goldbach.mem_exceptions_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [m.primeSet_def] at hm
    exact ⟨m.even, m.six_le, hm⟩
  · rintro ⟨heven, h6, hprimes⟩
    refine ⟨⟨n, heven, h6⟩, ?_, rfl⟩
    rwa [EvenGeSix.primeSet_def]

/-- Canonical equivalence between the subtype `↥goldbachExceptions` in `EvenGeSix` and the
natural-number Goldbach exception subtype `↥Goldbach.exceptions`. -/
def equivGoldbachExceptions : goldbachExceptions ≃ Goldbach.exceptions where
  toFun x := ⟨x.1.val, val_mem_exceptions_iff.mpr x.2⟩
  invFun y :=
    ⟨⟨y.1, (Goldbach.mem_exceptions_iff.mp y.2).1, (Goldbach.mem_exceptions_iff.mp y.2).2.1⟩,
      mem_goldbachExceptions_iff.mpr (by
        rw [EvenGeSix.primeSet_def]
        exact (Goldbach.mem_exceptions_iff.mp y.2).2.2)⟩
  left_inv x := Subtype.ext (EvenGeSix.ext rfl)
  right_inv y := Subtype.ext rfl

@[simp]
theorem coe_equivGoldbachExceptions_apply (x : goldbachExceptions) :
    (equivGoldbachExceptions x : ℕ) = x.1.val :=
  rfl

@[simp]
theorem val_coe_equivGoldbachExceptions_symm_apply (y : Goldbach.exceptions) :
    ((equivGoldbachExceptions.symm y : goldbachExceptions) : EvenGeSix).val = y.1 :=
  rfl

/-- `goldbachExceptions` is finite in `EvenGeSix` if and only if `Goldbach.exceptions` is finite in
`ℕ`. -/
theorem goldbachExceptions_finite_iff_nat :
    goldbachExceptions.Finite ↔ Goldbach.exceptions.Finite := by
  rw [← image_val_goldbachExceptions]
  exact ⟨fun h ↦ h.image EvenGeSix.val,
    fun h ↦ h.of_finite_image EvenGeSix.val_injective.injOn⟩

/-- `goldbachExceptions` is empty if and only if `GoldbachConjecture` holds. -/
theorem goldbachExceptions_eq_empty_iff :
    goldbachExceptions = ∅ ↔ GoldbachConjecture := by
  rw [goldbachConjecture_iff_exceptions_eq_empty, ← image_val_goldbachExceptions, image_eq_empty]

/-- Concrete witness: `6 = 3 + 3` is not a Goldbach exception. -/
theorem six_notMem_goldbachExceptions : EvenGeSix.six ∉ goldbachExceptions := by
  rw [← val_mem_exceptions_iff, EvenGeSix.six_val]
  exact Goldbach.six_notMem_exceptions

/-- Concrete witness: `8 = 3 + 5` is not a Goldbach exception. -/
theorem eight_notMem_goldbachExceptions : EvenGeSix.eight ∉ goldbachExceptions := by
  rw [← val_mem_exceptions_iff, EvenGeSix.eight_val]
  exact Goldbach.eight_notMem_exceptions

/-- Concrete witness: `10 = 3 + 7 = 5 + 5` is not a Goldbach exception. -/
theorem ten_notMem_goldbachExceptions : EvenGeSix.ten ∉ goldbachExceptions := by
  rw [← val_mem_exceptions_iff, EvenGeSix.ten_val]
  exact Goldbach.ten_notMem_exceptions

/-- The admissible subset $G = E_6 \setminus \mathcal{E}_G = \{m \in E_6 : S(m) \neq \emptyset\}$
of elements of `EvenGeSix` admitting at least one Goldbach prime decomposition. -/
def goldbachAdmissibleSet : Set EvenGeSix :=
  goldbachExceptionsᶜ

/-- Explicit complement unfolding of `GoldbachAlexandroff.goldbachAdmissibleSet`. -/
theorem goldbachAdmissibleSet_def :
    goldbachAdmissibleSet = goldbachExceptionsᶜ :=
  rfl

/-- Membership characterization for `GoldbachAlexandroff.goldbachAdmissibleSet`: `m` belongs to
`goldbachAdmissibleSet` if and only if `m.primeSet` is nonempty. -/
@[simp, grind =]
theorem mem_goldbachAdmissibleSet_iff {m : EvenGeSix} :
    m ∈ goldbachAdmissibleSet ↔ m.primeSet.Nonempty := by
  rw [goldbachAdmissibleSet_def, mem_compl_iff, mem_goldbachExceptions_iff,
    nonempty_iff_ne_empty]

/-- Characterization of `goldbachAdmissibleSet` via `Goldbach.IsSumOfTwoPrimes`. -/
theorem mem_goldbachAdmissibleSet_iff_isSumOfTwoPrimes {m : EvenGeSix} :
    m ∈ goldbachAdmissibleSet ↔ Goldbach.IsSumOfTwoPrimes m.val :=
  mem_goldbachAdmissibleSet_iff.trans EvenGeSix.primeSet_nonempty_iff_isSumOfTwoPrimes

/-- Complement identity `goldbachExceptionsᶜ = goldbachAdmissibleSet`. -/
theorem compl_goldbachExceptions :
    goldbachExceptionsᶜ = goldbachAdmissibleSet :=
  rfl

/-- Complement identity `goldbachAdmissibleSetᶜ = goldbachExceptions`. -/
@[simp]
theorem compl_goldbachAdmissibleSet :
    goldbachAdmissibleSetᶜ = goldbachExceptions := by
  rw [goldbachAdmissibleSet_def, compl_compl]

/-- Partition identity `goldbachAdmissibleSet ∪ goldbachExceptions = Set.univ`. -/
theorem goldbachAdmissibleSet_union_goldbachExceptions :
    goldbachAdmissibleSet ∪ goldbachExceptions = univ := by
  rw [goldbachAdmissibleSet_def, compl_union_self]

/-- Disjointness of `goldbachAdmissibleSet` and `goldbachExceptions`. -/
theorem disjoint_goldbachAdmissibleSet_goldbachExceptions :
    Disjoint goldbachAdmissibleSet goldbachExceptions := by
  rw [goldbachAdmissibleSet_def]
  exact disjoint_compl_left

/-- `goldbachAdmissibleSet` equals all of `EvenGeSix` if and only if `GoldbachConjecture` holds. -/
theorem goldbachAdmissibleSet_eq_univ_iff :
    goldbachAdmissibleSet = univ ↔ GoldbachConjecture := by
  rw [goldbachAdmissibleSet_def, compl_univ_iff, goldbachExceptions_eq_empty_iff]

/-- Concrete witness: `EvenGeSix.six` belongs to `goldbachAdmissibleSet`. -/
theorem six_mem_goldbachAdmissibleSet : EvenGeSix.six ∈ goldbachAdmissibleSet := by
  rw [goldbachAdmissibleSet_def, mem_compl_iff]
  exact six_notMem_goldbachExceptions

/-- Concrete witness: `EvenGeSix.eight` belongs to `goldbachAdmissibleSet`. -/
theorem eight_mem_goldbachAdmissibleSet : EvenGeSix.eight ∈ goldbachAdmissibleSet := by
  rw [goldbachAdmissibleSet_def, mem_compl_iff]
  exact eight_notMem_goldbachExceptions

/-- Concrete witness: `EvenGeSix.ten` belongs to `goldbachAdmissibleSet`. -/
theorem ten_mem_goldbachAdmissibleSet : EvenGeSix.ten ∈ goldbachAdmissibleSet := by
  rw [goldbachAdmissibleSet_def, mem_compl_iff]
  exact ten_notMem_goldbachExceptions

/-! ### 2. Topological decomposition of $(E_6, \tau_G)$ -/

/-- Every Goldbach exception `c ∈ goldbachExceptions` forms an open singleton `{c}` in
`(EvenGeSix, τ_G)`. -/
theorem isOpen_singleton_of_mem_goldbachExceptions {c : EvenGeSix}
    (hc : c ∈ goldbachExceptions) :
    IsOpen ({c} : Set EvenGeSix) :=
  isOpen_singleton_of_primeSet_eq_empty (mem_goldbachExceptions_iff.mp hc)

/-- Every Goldbach exception `c ∈ goldbachExceptions` forms a closed singleton `{c}` in
`(EvenGeSix, τ_G)`. -/
theorem isClosed_singleton_of_mem_goldbachExceptions {c : EvenGeSix}
    (hc : c ∈ goldbachExceptions) :
    IsClosed ({c} : Set EvenGeSix) :=
  isClosed_singleton_of_primeSet_eq_empty (mem_goldbachExceptions_iff.mp hc)

/-- Every Goldbach exception `c ∈ goldbachExceptions` forms a clopen singleton `{c}` in
`(EvenGeSix, τ_G)`. -/
theorem isClopen_singleton_of_mem_goldbachExceptions {c : EvenGeSix}
    (hc : c ∈ goldbachExceptions) :
    IsClopen ({c} : Set EvenGeSix) :=
  isClopen_singleton_of_primeSet_eq_empty (mem_goldbachExceptions_iff.mp hc)

/-- The Goldbach exception subspace `↥goldbachExceptions` carries the discrete topology, since
every exception singleton is open in `EvenGeSix`. -/
instance instDiscreteTopologyGoldbachExceptions : DiscreteTopology goldbachExceptions := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hpre : ({x} : Set goldbachExceptions) =
      ((↑) : goldbachExceptions → EvenGeSix) ⁻¹' ({x.1} : Set EvenGeSix) := by
    ext y
    simp [Subtype.ext_iff]
  rw [hpre]
  exact (isOpen_singleton_of_mem_goldbachExceptions x.2).preimage continuous_subtype_val

/-- The admissible subset `goldbachAdmissibleSet` is open in `(EvenGeSix, τ_G)`: any element
admitting a `goldbachRel`-transition into `goldbachAdmissibleSet` has a nonempty Goldbach prime set
and therefore lies in `goldbachAdmissibleSet`. -/
theorem isOpen_goldbachAdmissibleSet : IsOpen goldbachAdmissibleSet := by
  rw [isOpen_evenGeSix_iff_forall]
  intro x _ _ hxy
  exact mem_goldbachAdmissibleSet_iff.mpr (primeSet_nonempty_of_goldbachRel_left hxy)

/-- The admissible subset `goldbachAdmissibleSet` is closed in `(EvenGeSix, τ_G)`: any target of a
`goldbachRel`-transition has `3` in its Goldbach prime set and therefore lies in
`goldbachAdmissibleSet`. -/
theorem isClosed_goldbachAdmissibleSet : IsClosed goldbachAdmissibleSet := by
  rw [isClosed_evenGeSix_iff]
  intro _ y _ hxy
  exact mem_goldbachAdmissibleSet_iff.mpr (primeSet_nonempty_of_goldbachRel_right hxy)

/-- The admissible subset `goldbachAdmissibleSet` is clopen in `(EvenGeSix, τ_G)`. -/
theorem isClopen_goldbachAdmissibleSet : IsClopen goldbachAdmissibleSet :=
  ⟨isClosed_goldbachAdmissibleSet, isOpen_goldbachAdmissibleSet⟩

/-- The Goldbach exception set `goldbachExceptions` is open in `(EvenGeSix, τ_G)`. -/
theorem isOpen_goldbachExceptions : IsOpen goldbachExceptions := by
  rw [← compl_goldbachAdmissibleSet]
  exact isClosed_goldbachAdmissibleSet.isOpen_compl

/-- The Goldbach exception set `goldbachExceptions` is closed in `(EvenGeSix, τ_G)`. -/
theorem isClosed_goldbachExceptions : IsClosed goldbachExceptions := by
  rw [← compl_goldbachAdmissibleSet]
  exact isOpen_goldbachAdmissibleSet.isClosed_compl

/-- The Goldbach exception set `goldbachExceptions` is clopen in `(EvenGeSix, τ_G)`. -/
theorem isClopen_goldbachExceptions : IsClopen goldbachExceptions :=
  ⟨isClosed_goldbachExceptions, isOpen_goldbachExceptions⟩

/-- Every open subset `U` of `EvenGeSix` containing `EvenGeSix.six` contains all of
`goldbachAdmissibleSet`, because `EvenGeSix.six` is `goldbachRel`-reachable from every element of
`goldbachAdmissibleSet`. -/
theorem goldbachAdmissibleSet_subset_of_isOpen_of_six_mem {U : Set EvenGeSix} (hU : IsOpen U)
    (h6 : EvenGeSix.six ∈ U) :
    goldbachAdmissibleSet ⊆ U := by
  intro m hm
  exact IsOpen.mem_of_reachable hU h6
    (reachable_six_of_primeSet_nonempty (mem_goldbachAdmissibleSet_iff.mp hm))

/-! ### 3. Unconditional topological and arithmetic structure of `↥goldbachAdmissibleSet` -/

/-- The distinguished base point `EvenGeSix.six` viewed as an element of the admissible subspace
`↥goldbachAdmissibleSet`. -/
def goldbachAdmissibleSix : goldbachAdmissibleSet :=
  ⟨EvenGeSix.six, six_mem_goldbachAdmissibleSet⟩

@[simp]
theorem coe_goldbachAdmissibleSix :
    (goldbachAdmissibleSix : EvenGeSix) = EvenGeSix.six :=
  rfl

/-- `↥goldbachAdmissibleSet` is inhabited with default element `goldbachAdmissibleSix`. -/
instance instInhabitedGoldbachAdmissibleSet : Inhabited goldbachAdmissibleSet :=
  ⟨goldbachAdmissibleSix⟩

/-- The singleton `{goldbachAdmissibleSix}` is closed in the subspace `↥goldbachAdmissibleSet`. -/
theorem isClosed_singleton_goldbachAdmissibleSix :
    IsClosed ({goldbachAdmissibleSix} : Set goldbachAdmissibleSet) := by
  have hpre : ({goldbachAdmissibleSix} : Set goldbachAdmissibleSet) =
      ((↑) : goldbachAdmissibleSet → EvenGeSix) ⁻¹' ({EvenGeSix.six} : Set EvenGeSix) := by
    ext x
    simp [Subtype.ext_iff]
  rw [hpre]
  exact isClosed_singleton_six.preimage continuous_subtype_val

/-- Every nonempty closed subset of the admissible subspace `↥goldbachAdmissibleSet` contains
`goldbachAdmissibleSix`. -/
theorem goldbachAdmissibleSix_mem_of_isClosed_nonempty {C : Set goldbachAdmissibleSet}
    (hC : IsClosed C) (hne : C.Nonempty) :
    goldbachAdmissibleSix ∈ C := by
  by_contra h6
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hC.isOpen_compl
  have h6U : EvenGeSix.six ∈ U := by
    have h6pre : goldbachAdmissibleSix ∈ ((↑) : goldbachAdmissibleSet → EvenGeSix) ⁻¹' U := by
      rw [hUeq]
      exact h6
    exact h6pre
  have hadm : goldbachAdmissibleSet ⊆ U :=
    goldbachAdmissibleSet_subset_of_isOpen_of_six_mem hUo h6U
  obtain ⟨x, hxC⟩ := hne
  have hxpre : x ∈ ((↑) : goldbachAdmissibleSet → EvenGeSix) ⁻¹' U := hadm x.2
  rw [hUeq] at hxpre
  exact hxpre hxC

/-- For every `x : goldbachAdmissibleSet`, `goldbachAdmissibleSix` belongs to the subspace closure
of `{x}`. -/
theorem goldbachAdmissibleSix_mem_closure_singleton (x : goldbachAdmissibleSet) :
    goldbachAdmissibleSix ∈ closure ({x} : Set goldbachAdmissibleSet) :=
  goldbachAdmissibleSix_mem_of_isClosed_nonempty isClosed_closure ⟨x, subset_closure rfl⟩

/-- In the subspace `↥goldbachAdmissibleSet`, the singleton `{goldbachAdmissibleSix}` equals its
own closure. -/
@[simp]
theorem closure_singleton_goldbachAdmissibleSix :
    closure ({goldbachAdmissibleSix} : Set goldbachAdmissibleSet) = {goldbachAdmissibleSix} :=
  closure_eq_iff_isClosed.mpr isClosed_singleton_goldbachAdmissibleSix

/-- Unconditionally (without assuming `GoldbachConjecture`), the singleton-closure core of the
admissible subspace `↥goldbachAdmissibleSet` is `{goldbachAdmissibleSix}`. -/
@[simp]
theorem singletonClosureCore_goldbachAdmissibleSet :
    TopologicalSpace.singletonClosureCore goldbachAdmissibleSet = {goldbachAdmissibleSix} := by
  ext y
  rw [TopologicalSpace.mem_singletonClosureCore_iff_forall_isClosed_nonempty, mem_singleton_iff]
  constructor
  · intro hy
    exact mem_singleton_iff.mp
      (hy {goldbachAdmissibleSix} isClosed_singleton_goldbachAdmissibleSix
        (singleton_nonempty goldbachAdmissibleSix))
  · rintro rfl C hC hne
    exact goldbachAdmissibleSix_mem_of_isClosed_nonempty hC hne

/-- Unconditionally, `globalCore goldbachAdmissibleSet` equals `{goldbachAdmissibleSix}`. -/
@[simp]
theorem globalCore_goldbachAdmissibleSet :
    globalCore goldbachAdmissibleSet = {goldbachAdmissibleSix} := by
  rw [globalCore_eq_singletonClosureCore, singletonClosureCore_goldbachAdmissibleSet]

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` does not satisfy Di Maio's
$wR_0$ separation axiom (`TopologicalSpace.WR0Space`). -/
theorem not_wr0Space_goldbachAdmissibleSet :
    ¬ TopologicalSpace.WR0Space goldbachAdmissibleSet := by
  rw [TopologicalSpace.not_wr0Space_iff, singletonClosureCore_goldbachAdmissibleSet]
  exact singleton_nonempty goldbachAdmissibleSix

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` is connected. -/
instance instConnectedSpaceGoldbachAdmissibleSet : ConnectedSpace goldbachAdmissibleSet :=
  TopologicalSpace.connectedSpace_of_not_wr0Space not_wr0Space_goldbachAdmissibleSet

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` is supercompact, since
`goldbachAdmissibleSix` belongs to every nonempty closed subset. -/
instance instSupercompactSpaceGoldbachAdmissibleSet :
    TopologicalSpace.SupercompactSpace goldbachAdmissibleSet :=
  TopologicalSpace.supercompactSpace_of_exists_mem_all_nonempty_isClosed
    ⟨goldbachAdmissibleSix, fun _ hC hne ↦ goldbachAdmissibleSix_mem_of_isClosed_nonempty hC hne⟩

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` is compact. -/
instance instCompactSpaceGoldbachAdmissibleSet : CompactSpace goldbachAdmissibleSet :=
  inferInstance

/-- For every natural number `p ≥ 3`, `2 * p` belongs to `E6Set`. -/
theorem two_mul_mem_e6Set_of_three_le {p : ℕ} (hp3 : 3 ≤ p) : 2 * p ∈ E6Set :=
  mem_e6Set_iff_exists_three_le.mpr ⟨p, hp3, rfl⟩

namespace EvenGeSix

/-- The element $2p \in E_6$ associated with any natural number `p ≥ 3`. -/
def doubleOfThreeLe (p : ℕ) (hp3 : 3 ≤ p) : EvenGeSix :=
  ⟨2 * p, ⟨p, by omega⟩, by omega⟩

@[simp]
theorem doubleOfThreeLe_val (p : ℕ) (hp3 : 3 ≤ p) :
    (doubleOfThreeLe p hp3).val = 2 * p :=
  rfl

end EvenGeSix

/-- For every odd prime `p ≥ 3`, `p` belongs to the Goldbach prime set of $2p \in E_6$ since
$2p = p + p$. -/
theorem mem_primeSet_doubleOfThreeLe_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∈ (EvenGeSix.doubleOfThreeLe p hp3).primeSet := by
  rw [EvenGeSix.mem_primeSet_iff, EvenGeSix.doubleOfThreeLe_val, show 2 * p - p = p by omega]
  exact ⟨hp, hp⟩

/-- For every prime `p ≥ 3`, the element $2p \in E_6$ belongs unconditionally to
`goldbachAdmissibleSet`. -/
theorem doubleOfThreeLe_mem_goldbachAdmissibleSet_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    EvenGeSix.doubleOfThreeLe p hp3 ∈ goldbachAdmissibleSet :=
  mem_goldbachAdmissibleSet_iff.mpr ⟨p, mem_primeSet_doubleOfThreeLe_of_prime hp hp3⟩

/-- Unconditionally (without assuming `GoldbachConjecture`), `goldbachAdmissibleSet` is infinite,
since it contains `2 * p` for every odd prime `p ≥ 3`. -/
theorem goldbachAdmissibleSet_infinite : goldbachAdmissibleSet.Infinite := by
  by_contra hnotInf
  have hfin : goldbachAdmissibleSet.Finite := not_infinite.mp hnotInf
  obtain ⟨B, hB⟩ := (hfin.image EvenGeSix.val).bddAbove
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max 3 (B + 1))
  have hp3 : 3 ≤ p := le_trans (le_max_left 3 (B + 1)) hpB
  have hmem : 2 * p ∈ EvenGeSix.val '' goldbachAdmissibleSet :=
    ⟨EvenGeSix.doubleOfThreeLe p hp3,
      doubleOfThreeLe_mem_goldbachAdmissibleSet_of_prime hp hp3,
      EvenGeSix.doubleOfThreeLe_val p hp3⟩
  have hle : 2 * p ≤ B := hB hmem
  have hgt : B + 1 ≤ p := le_trans (le_max_right 3 (B + 1)) hpB
  omega

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` is countably infinite
(`Infinite`). -/
instance instInfiniteGoldbachAdmissibleSet : Infinite goldbachAdmissibleSet :=
  goldbachAdmissibleSet_infinite.to_subtype

/-- Unconditionally, the admissible subspace `↥goldbachAdmissibleSet` contains at least two
distinct elements (`6` and `8`). -/
instance instNontrivialGoldbachAdmissibleSet : Nontrivial goldbachAdmissibleSet :=
  ⟨⟨goldbachAdmissibleSix, ⟨EvenGeSix.eight, eight_mem_goldbachAdmissibleSet⟩,
    fun h ↦ EvenGeSix.six_ne_eight (congrArg Subtype.val h)⟩⟩

/-! ### 4. Compactness characterization of $(E_6, \tau_G)$ -/

/-- **Compactness characterization of the Goldbach relational space**: `(EvenGeSix, τ_G)` is
compact if and only if the Goldbach exception set `goldbachExceptions` is finite. -/
theorem compactSpace_evenGeSix_iff_goldbachExceptions_finite :
    CompactSpace EvenGeSix ↔ goldbachExceptions.Finite := by
  constructor
  · intro _
    let V : Option goldbachExceptions → Set EvenGeSix :=
      fun o ↦ Option.casesOn o goldbachAdmissibleSet (fun c ↦ ({c.1} : Set EvenGeSix))
    have hVo : ∀ o, IsOpen (V o) := by
      rintro (_ | c)
      · exact isOpen_goldbachAdmissibleSet
      · exact isOpen_singleton_of_mem_goldbachExceptions c.2
    have hVcov : (univ : Set EvenGeSix) ⊆ ⋃ o, V o := by
      intro m _
      by_cases hm : m ∈ goldbachExceptions
      · exact mem_iUnion.mpr ⟨some ⟨m, hm⟩, mem_singleton m⟩
      · have hm_adm : m ∈ goldbachAdmissibleSet := by
          rw [goldbachAdmissibleSet_def, mem_compl_iff]
          exact hm
        exact mem_iUnion.mpr ⟨none, hm_adm⟩
    obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover V hVo hVcov
    have hmem_some : ∀ c : goldbachExceptions, some c ∈ t := by
      intro c
      obtain ⟨o, hot, hco⟩ := mem_iUnion₂.mp (htcov (mem_univ c.1))
      cases o with
      | none =>
        have hc_not : c.1 ∉ goldbachAdmissibleSet := by
          rw [goldbachAdmissibleSet_def, mem_compl_iff, not_not]
          exact c.2
        exact False.elim (hc_not hco)
      | some d =>
        have hcd : c = d := Subtype.ext (mem_singleton_iff.mp hco)
        rwa [hcd]
    have hfinSub : Finite goldbachExceptions := by
      refine Finite.of_injective (f := fun c : goldbachExceptions ↦ (⟨some c, hmem_some c⟩ : t)) ?_
      intro c₁ c₂ h
      exact Option.some_injective _ (congrArg Subtype.val h)
    exact Set.toFinite goldbachExceptions
  · intro hfin
    refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_⟩
    classical
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ EvenGeSix.six))
    have hadm : goldbachAdmissibleSet ⊆ U i₀ :=
      goldbachAdmissibleSet_subset_of_isOpen_of_six_mem (hUo i₀) hi₀
    have hex : ∀ c : goldbachExceptions, ∃ i : ι, (c : EvenGeSix) ∈ U i :=
      fun c ↦ mem_iUnion.mp (hUcov (mem_univ c.1))
    choose idx hidx using hex
    let _ : Fintype goldbachExceptions := hfin.fintype
    refine ⟨insert i₀ (Finset.univ.image idx), fun m _ ↦ ?_⟩
    by_cases hm : m ∈ goldbachExceptions
    · exact mem_biUnion
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ ⟨m, hm⟩)))
        (hidx ⟨m, hm⟩)
    · have hm_adm : m ∈ goldbachAdmissibleSet := by
        rw [goldbachAdmissibleSet_def, mem_compl_iff]
        exact hm
      exact mem_biUnion (Finset.mem_insert_self i₀ _) (hadm hm_adm)

/-- Natural-number form of the compactness characterization: `EvenGeSix` is compact if and only if
`Goldbach.exceptions` is finite in `ℕ`. -/
theorem compactSpace_evenGeSix_iff_nat_exceptions_finite :
    CompactSpace EvenGeSix ↔ Goldbach.exceptions.Finite :=
  compactSpace_evenGeSix_iff_goldbachExceptions_finite.trans goldbachExceptions_finite_iff_nat

/-- Conditional compactness: if `GoldbachConjecture` holds, then the Goldbach relational space
`(EvenGeSix, τ_G)` is compact. -/
theorem compactSpace_evenGeSix_of_goldbachConjecture (h : GoldbachConjecture) :
    CompactSpace EvenGeSix := by
  rw [compactSpace_evenGeSix_iff_goldbachExceptions_finite, goldbachExceptions_eq_empty_iff.mpr h]
  exact finite_empty

/-! ### 5. Supercompactness equivalence for $(E_6, \tau_G)$ -/

/-- Three-way equivalence for the Goldbach relational space `(EvenGeSix, τ_G)`:
1. `CompactSpace EvenGeSix`;
2. `TopologicalSpace.SupercompactSpace EvenGeSix`;
3. Finiteness of the Goldbach exception set `goldbachExceptions.Finite`. -/
theorem goldbach_compact_supercompact_exceptions_finite_tfae :
    List.TFAE
      [ CompactSpace EvenGeSix,
        TopologicalSpace.SupercompactSpace EvenGeSix,
        goldbachExceptions.Finite ] := by
  tfae_have 2 → 1 := fun _ ↦ TopologicalSpace.SupercompactSpace.toCompactSpace
  tfae_have 1 → 3 := compactSpace_evenGeSix_iff_goldbachExceptions_finite.mp
  tfae_have 3 → 2 := by
    intro hfin
    let _ : Finite goldbachExceptions := hfin.to_subtype
    let _ : TopologicalSpace.SupercompactSpace goldbachExceptions :=
      TopologicalSpace.supercompactSpace_of_finite_discrete
    let _ : TopologicalSpace.SupercompactSpace (goldbachExceptionsᶜ : Set EvenGeSix) :=
      instSupercompactSpaceGoldbachAdmissibleSet
    exact TopologicalSpace.supercompactSpace_of_isClopen isClopen_goldbachExceptions
  tfae_finish

/-- For the Goldbach relational space `EvenGeSix`, supercompactness is equivalent to compactness. -/
theorem supercompactSpace_evenGeSix_iff_compactSpace :
    TopologicalSpace.SupercompactSpace EvenGeSix ↔ CompactSpace EvenGeSix :=
  goldbach_compact_supercompact_exceptions_finite_tfae.out 2 1

/-- For the Goldbach relational space `EvenGeSix`, supercompactness is equivalent to finiteness of
`goldbachExceptions`. -/
theorem supercompactSpace_evenGeSix_iff_goldbachExceptions_finite :
    TopologicalSpace.SupercompactSpace EvenGeSix ↔ goldbachExceptions.Finite :=
  goldbach_compact_supercompact_exceptions_finite_tfae.out 2 3

/-- Natural-number form of the supercompactness characterization: `EvenGeSix` is supercompact if
and only if `Goldbach.exceptions` is finite in `ℕ`. -/
theorem supercompactSpace_evenGeSix_iff_nat_exceptions_finite :
    TopologicalSpace.SupercompactSpace EvenGeSix ↔ Goldbach.exceptions.Finite :=
  supercompactSpace_evenGeSix_iff_goldbachExceptions_finite.trans
    goldbachExceptions_finite_iff_nat

/-- Conditional supercompactness: if `GoldbachConjecture` holds, then the Goldbach relational space
`(EvenGeSix, τ_G)` is supercompact. -/
theorem supercompactSpace_evenGeSix_of_goldbachConjecture (h : GoldbachConjecture) :
    TopologicalSpace.SupercompactSpace EvenGeSix :=
  supercompactSpace_evenGeSix_iff_compactSpace.mpr (compactSpace_evenGeSix_of_goldbachConjecture h)

end GoldbachAlexandroff
