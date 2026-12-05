module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
   "A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition
   Permutations", arXiv:2609.13968, https://arxiv.org/abs/2609.13968v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
"A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition Permutations",
arXiv:2609.13968 (v1), https://arxiv.org/abs/2609.13968v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2609_13968/README.md.
-/

public import Papers.arxiv_2609_13968.Preliminaries
public import Papers.arxiv_2609_13968.SquareZeroAlgebra

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Set-Partition Permutations, Ideal Coordinate Maps, and Algebraic Degree

Formalizes the set-partition polynomial permutation $P_t$, the Maiorana--McFarland bent function
$f_t(x, z) = z \cdot P_t(x)$, the nonlinear ideal coordinate bijection $r : \mathbb{F}_2^N \to I_t$
satisfying $r(x + y) = r(x) + r(y) + r(x) r(y)$, and the exact algebraic degree $\deg(f_t) = t + 1$
from `arXiv:2609.13968v1`:

1. **Set partitions $\Pi(S)$**: predicate `IsSetPartition S P` and finset `setPartitions S` of set
   partitions of $S \subseteq \mathrm{Fin}\,t$ into nonempty blocks `NonemptySubsets t`, block-size
   sum identity $\sum_{T \in \mathcal{P}} |T| = |S|$, cardinality bound $|\mathcal{P}| \le |S|$,
   single-block partition $\{S\}$ with strict block-cardinality decrease for
   $\mathcal{P} \neq \{S\}$, and uniqueness of the all-singletons partition $\mathcal{P}_0(S)$.
2. **Set-partition polynomials $P_S$, permutation $P_t$, and bent function $f_t$**:
   $P_S(x) = \sum_{\mathcal{P} \in \Pi(S)} \prod_{T \in \mathcal{P}} x_T$, vectorial map
   $P_t = (P_S)_{\emptyset \neq S \subseteq [t]}$, and Maiorana--McFarland function
   $f_t(x, z) = z \cdot P_t(x) = \sum_{\emptyset \neq S \subseteq [t]} z_S P_S(x)$.
3. **Unit-diagonal triangularity, bijectivity of $P_t$, and bentness of $f_t$**: triangular
   decomposition
   $P_S(x) = x_S + \sum_{\mathcal{P} \in \Pi(S) \setminus \{\{S\}\}} \prod_{T \in \mathcal{P}} x_T$,
   strong-induction proof that $P_t$ is a permutation of $\mathbb{F}_2^{2^t - 1}$, and Dillon's
   Maiorana--McFarland bentness of $f_t$.
4. **Nonlinear ideal coordinate map $r(x)$**: bijection
   $r(x) = \sum_{\emptyset \neq S \subseteq [t]} P_S(x) e_S \in I_t$, product factorization
   $1 + r(x) = \prod_{\emptyset \neq T \subseteq [t]} (1 + x_T e_T)$ in $R_t$, multiplicative
   identity $(1 + r(x))(1 + r(y)) = 1 + r(x + y)$, and circle identity
   $r(x + y) = r(x) + r(y) + r(x) r(y)$ in $I_t$.
5. **Exact algebraic degree $\deg(f_t) = t + 1$ and $t = 3$ benchmark**: multilinear polynomial
   upper bound $\deg(f_t) \le t + 1$, Möbius ANF coefficient evaluation on the degree-$(t + 1)$
   monomial $M^* = z_{[t]} \prod_{i=1}^t x_{\{i\}}$, exact degree $\deg(f_t) = t + 1$ for $t \ge 1$,
   and explicit formulas for singletons, pairs, and $t = 3$.

## Main declarations

- `Papers.arxiv_2609_13968.IsSetPartition`, `Papers.arxiv_2609_13968.setPartitions`,
  `Papers.arxiv_2609_13968.sum_card_of_mem_setPartitions`,
  `Papers.arxiv_2609_13968.card_le_of_mem_setPartitions`,
  `Papers.arxiv_2609_13968.singleton_mem_setPartitions`,
  `Papers.arxiv_2609_13968.card_lt_of_mem_of_ne_singleton`,
  `Papers.arxiv_2609_13968.singletonBlock`, `Papers.arxiv_2609_13968.singletonPartition`,
  `Papers.arxiv_2609_13968.singletonPartition_mem_setPartitions`,
  `Papers.arxiv_2609_13968.eq_singletonPartition_iff_forall_card_eq_one`:
  set partitions $\Pi(S)$ and structural properties.
- `Papers.arxiv_2609_13968.setPartitionPoly`, `Papers.arxiv_2609_13968.setPartitionPerm`,
  `Papers.arxiv_2609_13968.setPartitionBentFun`,
  `Papers.arxiv_2609_13968.setPartitionBentFun_eq_maioranaMcFarland`,
  `Papers.arxiv_2609_13968.setPartitionBentFun_eq_sum`:
  set-partition polynomials $P_S$, vectorial map $P_t$, and bent function $f_t$.
- `Papers.arxiv_2609_13968.setPartitionPoly_eq_add_erase_singleton`,
  `Papers.arxiv_2609_13968.setPartitionPerm_injective`,
  `Papers.arxiv_2609_13968.setPartitionPerm_bijective`,
  `Papers.arxiv_2609_13968.setPartitionEquiv`,
  `Papers.arxiv_2609_13968.isMaioranaMcFarland_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.isProdBent_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.isBentAt_setPartitionBentFun`:
  triangular invertibility of $P_t$ and Maiorana--McFarland bentness of $f_t$.
- `Papers.arxiv_2609_13968.coordToIdeal`, `Papers.arxiv_2609_13968.coordToIdeal_bijective`,
  `Papers.arxiv_2609_13968.coordToIdealEquiv`,
  `Papers.arxiv_2609_13968.one_add_coe_coordToIdeal`,
  `Papers.arxiv_2609_13968.one_add_coordToIdeal_mul`,
  `Papers.arxiv_2609_13968.coordToIdeal_add`:
  nonlinear coordinate bijection $r : \mathbb{F}_2^N \to I_t$ and
  $r(x + y) = r(x) + r(y) + r(x) r(y)$.
- `Papers.arxiv_2609_13968.algDegree_setPartitionBentFun`,
  `Papers.arxiv_2609_13968.setPartitionPoly_singleton`,
  `Papers.arxiv_2609_13968.setPartitionPoly_pair`,
  `Papers.arxiv_2609_13968.card_setPartitions_univ_three`,
  `Papers.arxiv_2609_13968.algDegree_setPartitionBentFun_three`:
  exact algebraic degree $\deg(f_t) = t + 1$ and explicit $t = 3$ formulas.

## Source correspondence

Sections IV-B, IV-C, and IV-D(1)--(2) of `proof_.tex`
(`arXiv:2609.13968v1`):

- Section IV-B (lines 505--555, equations (8)--(9), Example IV.4):
  `IsSetPartition`, `setPartitions`, `setPartitionPoly`, `setPartitionPerm`,
  `setPartitionBentFun`, `setPartitionPoly_singleton`, `setPartitionPoly_pair`,
  `card_setPartitions_univ_three`, `algDegree_setPartitionBentFun_three`.
- Section IV-C (lines 602, 636--640, 678--683, equation (12)):
  `coordToIdeal`, `coordToIdeal_bijective`, `coordToIdealEquiv`, `one_add_coe_coordToIdeal`,
  `one_add_coordToIdeal_mul`, `coordToIdeal_add`.
- Section IV-D(1)--(2) (lines 740--760, equation (16), Theorem `\label{thm:main-intro}`(1)--(2)):
  `setPartitionPoly_eq_add_erase_singleton`, `setPartitionPerm_bijective`, `setPartitionEquiv`,
  `isMaioranaMcFarland_setPartitionBentFun`, `isProdBent_setPartitionBentFun`,
  `isBentAt_setPartitionBentFun`, `algDegree_setPartitionBentFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13968

open BooleanFunction

/-! ### 1. Set Partitions $\Pi(S)$ -/

section SetPartitions

variable {t : ℕ}

/-- A collection `P : Finset (NonemptySubsets t)` of nonempty subsets of `Fin t` is a set partition
of `S : Finset (Fin t)` if its blocks are pairwise disjoint and their union equals `S`. -/
def IsSetPartition (S : Finset (Fin t)) (P : Finset (NonemptySubsets t)) : Prop :=
  (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val ∧ P.sup Subtype.val = S

/-- Definitional unfolding of `IsSetPartition`. -/
theorem isSetPartition_def (S : Finset (Fin t)) (P : Finset (NonemptySubsets t)) :
    IsSetPartition S P =
      ((P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val ∧ P.sup Subtype.val = S) :=
  rfl

/-- Logical characterization of `IsSetPartition`. -/
@[simp, grind =]
theorem isSetPartition_iff {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)} :
    IsSetPartition S P ↔
      (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val ∧ P.sup Subtype.val = S :=
  Iff.rfl

instance instDecidablePairwiseDisjoint (P : Finset (NonemptySubsets t)) :
    Decidable ((P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val) :=
  decidable_of_iff (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A.1 B.1) Iff.rfl

instance instDecidableIsSetPartition (S : Finset (Fin t)) (P : Finset (NonemptySubsets t)) :
    Decidable (IsSetPartition S P) :=
  decidable_of_iff
    ((P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val ∧ P.sup Subtype.val = S)
    isSetPartition_iff.symm

/-- The finset $\Pi(S)$ of all set partitions of $S \subseteq \mathrm{Fin}\,t$ into nonempty
blocks. -/
def setPartitions (S : Finset (Fin t)) : Finset (Finset (NonemptySubsets t)) :=
  Finset.univ.filter (IsSetPartition S)

/-- Definitional unfolding of `setPartitions`. -/
theorem setPartitions_def (S : Finset (Fin t)) :
    setPartitions S = Finset.univ.filter (IsSetPartition S) :=
  rfl

/-- Membership characterization for `setPartitions S`. -/
@[simp, grind =]
theorem mem_setPartitions_iff {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)} :
    P ∈ setPartitions S ↔ IsSetPartition S P := by
  simp [setPartitions_def]

/-- Pairwise disjointness of the blocks of `P ∈ setPartitions S`. -/
theorem pairwiseDisjoint_of_mem_setPartitions {S : Finset (Fin t)}
    {P : Finset (NonemptySubsets t)} (hP : P ∈ setPartitions S) :
    (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val :=
  (mem_setPartitions_iff.mp hP).1

/-- Supremum (union) of the blocks of `P ∈ setPartitions S` equals `S`. -/
theorem sup_eq_of_mem_setPartitions {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S) : P.sup Subtype.val = S :=
  (mem_setPartitions_iff.mp hP).2

/-- Disjoint union `Finset.biUnion` of the blocks of `P ∈ setPartitions S` equals `S`. -/
theorem biUnion_eq_of_mem_setPartitions {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S) : P.biUnion Subtype.val = S := by
  rw [← Finset.sup_eq_biUnion, sup_eq_of_mem_setPartitions hP]

/-- Every block `T` of a set partition `P ∈ setPartitions S` is a subset of `S`. -/
theorem subset_of_mem_setPartitions {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S) {T : NonemptySubsets t} (hT : T ∈ P) : T.1 ⊆ S := by
  rw [← sup_eq_of_mem_setPartitions hP]
  exact Finset.le_sup (f := Subtype.val) hT

/-- The sum of block cardinalities in any set partition `P ∈ setPartitions S` equals `S.card`. -/
theorem sum_card_of_mem_setPartitions {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S) : (∑ T ∈ P, T.1.card) = S.card := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_of_mem_setPartitions hP),
    biUnion_eq_of_mem_setPartitions hP]

/-- The number of blocks in any set partition `P ∈ setPartitions S` is at most `S.card`. -/
theorem card_le_of_mem_setPartitions {S : Finset (Fin t)} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S) : P.card ≤ S.card := by
  rw [← sum_card_of_mem_setPartitions hP, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun T _ ↦ T.2.card_pos

/-- The only set partition of the empty set is the empty partition. -/
@[simp]
theorem setPartitions_empty :
    setPartitions (∅ : Finset (Fin t)) = {∅} := by
  ext P
  simp only [mem_setPartitions_iff, isSetPartition_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsup⟩
    rw [← Finset.bot_eq_empty, Finset.sup_eq_bot_iff] at hsup
    ext T
    simp only [Finset.notMem_empty, iff_false]
    intro hT
    exact T.2.ne_empty (hsup T hT)
  · rintro rfl
    simp

/-- Any set partition of a nonempty set `S` is nonempty. -/
theorem nonempty_of_mem_setPartitions {S : Finset (Fin t)} (hS : S.Nonempty)
    {P : Finset (NonemptySubsets t)} (hP : P ∈ setPartitions S) : P.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have hsup := sup_eq_of_mem_setPartitions hP
  simp only [Finset.sup_empty, Finset.bot_eq_empty] at hsup
  exact hS.ne_empty hsup.symm

/-- For any nonempty subset `S : NonemptySubsets t`, `{S}` is a set partition of `S.1`. -/
theorem isSetPartition_singleton (S : NonemptySubsets t) : IsSetPartition S.1 {S} := by
  simp [IsSetPartition]

/-- For any nonempty subset `S : NonemptySubsets t`, `{S} ∈ setPartitions S.1`. -/
theorem singleton_mem_setPartitions (S : NonemptySubsets t) :
    ({S} : Finset (NonemptySubsets t)) ∈ setPartitions S.1 :=
  mem_setPartitions_iff.mpr (isSetPartition_singleton S)

/-- In any set partition `P ∈ setPartitions S.1` with `P ≠ {S}`, every block `T ∈ P` is a strict
subset of `S.1`. -/
theorem ssubset_of_mem_of_ne_singleton {S : NonemptySubsets t} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S.1) (hne : P ≠ {S}) {T : NonemptySubsets t} (hT : T ∈ P) :
    T.1 ⊂ S.1 := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_of_mem_setPartitions hP hT, fun hTS ↦ ?_⟩
  have hTeq : T = S := Subtype.ext hTS
  subst hTeq
  have hex : ∃ U ∈ P, U ≠ T := by
    by_contra hall
    push Not at hall
    apply hne
    ext U
    simp only [Finset.mem_singleton]
    exact ⟨fun hU ↦ hall U hU, fun hU ↦ hU ▸ hT⟩
  rcases hex with ⟨U, hU, hUT⟩
  have hdisj : Disjoint T.1 U.1 := (pairwiseDisjoint_of_mem_setPartitions hP) hT hU hUT.symm
  have hUsub : U.1 ⊆ T.1 := subset_of_mem_setPartitions hP hU
  exact U.2.ne_empty (Disjoint.eq_bot_of_le hdisj.symm hUsub)

/-- In any set partition `P ∈ setPartitions S.1` with `P ≠ {S}`, every block `T ∈ P` has strictly
smaller cardinality than `S.1`. -/
theorem card_lt_of_mem_of_ne_singleton {S : NonemptySubsets t} {P : Finset (NonemptySubsets t)}
    (hP : P ∈ setPartitions S.1) (hne : P ≠ {S}) {T : NonemptySubsets t} (hT : T ∈ P) :
    T.1.card < S.1.card :=
  Finset.card_lt_card (ssubset_of_mem_of_ne_singleton hP hne hT)

/-- The singleton block `{i}` viewed as an element of `NonemptySubsets t`. -/
def singletonBlock (i : Fin t) : NonemptySubsets t :=
  ⟨{i}, Finset.singleton_nonempty i⟩

/-- Definitional unfolding of `singletonBlock`. -/
theorem singletonBlock_def (i : Fin t) :
    singletonBlock i = ⟨{i}, Finset.singleton_nonempty i⟩ :=
  rfl

/-- Underlying finset of `singletonBlock i` is `{i}`. -/
@[simp, grind =]
theorem coe_singletonBlock (i : Fin t) : (singletonBlock i).1 = {i} :=
  rfl

/-- `singletonBlock i` has cardinality `1`. -/
@[grind =]
theorem card_singletonBlock (i : Fin t) : (singletonBlock i).1.card = 1 :=
  Finset.card_singleton i

/-- `singletonBlock` is injective. -/
theorem singletonBlock_injective : Function.Injective (singletonBlock (t := t)) := by
  intro i j h
  have h1 : ({i} : Finset (Fin t)) = {j} := congrArg Subtype.val h
  exact Finset.singleton_injective h1

/-- A nonempty subset `T : NonemptySubsets t` has cardinality `1` iff `T = singletonBlock i` for
some `i ∈ T.1`. -/
theorem card_eq_one_iff_exists_singletonBlock {T : NonemptySubsets t} :
    T.1.card = 1 ↔ ∃ i ∈ T.1, T = singletonBlock i := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, by simp [hi], Subtype.ext hi⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- The all-singletons partition $\mathcal{P}_0(S) = \{\{i\} : i \in S\}$ of $S \subseteq [t]$. -/
def singletonPartition (S : Finset (Fin t)) : Finset (NonemptySubsets t) :=
  S.image singletonBlock

/-- Definitional unfolding of `singletonPartition`. -/
theorem singletonPartition_def (S : Finset (Fin t)) :
    singletonPartition S = S.image singletonBlock :=
  rfl

/-- Membership in `singletonPartition S`. -/
@[simp, grind =]
theorem mem_singletonPartition_iff {S : Finset (Fin t)} {T : NonemptySubsets t} :
    T ∈ singletonPartition S ↔ ∃ i ∈ S, singletonBlock i = T := by
  simp [singletonPartition_def]

/-- The number of blocks in `singletonPartition S` is `S.card`. -/
@[simp]
theorem card_singletonPartition (S : Finset (Fin t)) :
    (singletonPartition S).card = S.card :=
  Finset.card_image_of_injective S singletonBlock_injective

/-- For any `S : Finset (Fin t)`, `singletonPartition S` is a set partition of `S`. -/
theorem isSetPartition_singletonPartition (S : Finset (Fin t)) :
    IsSetPartition S (singletonPartition S) := by
  rw [isSetPartition_iff]
  constructor
  · intro A hA B hB hAB
    rcases mem_singletonPartition_iff.mp hA with ⟨i, _, rfl⟩
    rcases mem_singletonPartition_iff.mp hB with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hAB (congrArg singletonBlock h)
    exact Finset.disjoint_singleton.mpr hij
  · induction S using Finset.induction_on with
    | empty => simp [singletonPartition_def]
    | @insert i S _ ih =>
      rw [singletonPartition_def, Finset.image_insert, Finset.sup_insert,
        ← singletonPartition_def, ih, coe_singletonBlock]
      exact Finset.singleton_union i S

/-- For any `S : Finset (Fin t)`, `singletonPartition S ∈ setPartitions S`. -/
theorem singletonPartition_mem_setPartitions (S : Finset (Fin t)) :
    singletonPartition S ∈ setPartitions S :=
  mem_setPartitions_iff.mpr (isSetPartition_singletonPartition S)

/-- A set partition `P ∈ setPartitions S` consists solely of singleton blocks if and only if
`P = singletonPartition S`. -/
theorem eq_singletonPartition_iff_forall_card_eq_one {S : Finset (Fin t)}
    {P : Finset (NonemptySubsets t)} (hP : P ∈ setPartitions S) :
    (∀ T ∈ P, T.1.card = 1) ↔ P = singletonPartition S := by
  constructor
  · intro hcard
    ext T
    rw [mem_singletonPartition_iff]
    constructor
    · intro hT
      rcases card_eq_one_iff_exists_singletonBlock.mp (hcard T hT) with ⟨i, hi, rfl⟩
      exact ⟨i, subset_of_mem_setPartitions hP hT hi, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      rw [← biUnion_eq_of_mem_setPartitions hP, Finset.mem_biUnion] at hiS
      rcases hiS with ⟨U, hU, hiU⟩
      rcases card_eq_one_iff_exists_singletonBlock.mp (hcard U hU) with ⟨j, _, rfl⟩
      have hij : i = j := Finset.mem_singleton.mp hiU
      subst hij
      exact hU
  · rintro rfl T hT
    rcases mem_singletonPartition_iff.mp hT with ⟨i, _, rfl⟩
    exact card_singletonBlock i

end SetPartitions

/-! ### 2. Set-Partition Polynomials $P_S$, Permutation $P_t$, and Bent Function $f_t$ -/

section SetPartitionDefs

variable {t : ℕ}

/-- The set-partition Boolean polynomial
$P_S(x) = \sum_{\mathcal{P} \in \Pi(S)} \prod_{T \in \mathcal{P}} x_T$ indexed by a nonempty subset
$S \subseteq \mathrm{Fin}\,t$. -/
def setPartitionPoly (S : NonemptySubsets t) (x : NonemptySubsets t → ZMod 2) : ZMod 2 :=
  ∑ P ∈ setPartitions S.1, ∏ T ∈ P, x T

/-- Definitional unfolding of `setPartitionPoly`. -/
theorem setPartitionPoly_def (S : NonemptySubsets t) (x : NonemptySubsets t → ZMod 2) :
    setPartitionPoly S x = ∑ P ∈ setPartitions S.1, ∏ T ∈ P, x T :=
  rfl

/-- At `x = 0`, `setPartitionPoly S 0 = 0`. -/
@[simp]
theorem setPartitionPoly_zero (S : NonemptySubsets t) :
    setPartitionPoly S 0 = 0 := by
  rw [setPartitionPoly_def]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  obtain ⟨T, hT⟩ := nonempty_of_mem_setPartitions S.2 hP
  exact Finset.prod_eq_zero hT rfl

/-- The vectorial Boolean function $P_t = (P_S)_{\emptyset \neq S \subseteq [t]} :
\mathbb{F}_2^N \to \mathbb{F}_2^N$. -/
def setPartitionPerm (t : ℕ) (x : NonemptySubsets t → ZMod 2) : NonemptySubsets t → ZMod 2 :=
  fun S ↦ setPartitionPoly S x

/-- Definitional unfolding of `setPartitionPerm`. -/
theorem setPartitionPerm_def (t : ℕ) (x : NonemptySubsets t → ZMod 2) :
    setPartitionPerm t x = fun S ↦ setPartitionPoly S x :=
  rfl

/-- Coordinate evaluation of `setPartitionPerm`. -/
@[simp, grind =]
theorem setPartitionPerm_apply (t : ℕ) (x : NonemptySubsets t → ZMod 2) (S : NonemptySubsets t) :
    setPartitionPerm t x S = setPartitionPoly S x :=
  rfl

/-- `setPartitionPerm t` maps `0` to `0`. -/
@[simp]
theorem setPartitionPerm_zero (t : ℕ) : setPartitionPerm t 0 = 0 := by
  ext S
  simp

/-- The Boolean function $f_t : \mathbb{F}_2^N \times \mathbb{F}_2^N \to \mathbb{F}_2$ defined by
$f_t(x, z) = z \cdot P_t(x) = \sum_{\emptyset \neq S \subseteq [t]} z_S P_S(x)$. -/
def setPartitionBentFun (t : ℕ)
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) : ZMod 2 :=
  dotProduct p.2 (setPartitionPerm t p.1)

/-- Definitional unfolding of `setPartitionBentFun`. -/
theorem setPartitionBentFun_def (t : ℕ)
    (p : (NonemptySubsets t → ZMod 2) × (NonemptySubsets t → ZMod 2)) :
    setPartitionBentFun t p = dotProduct p.2 (setPartitionPerm t p.1) :=
  rfl

/-- Pointwise evaluation of `setPartitionBentFun`. -/
@[simp, grind =]
theorem setPartitionBentFun_apply (t : ℕ) (x z : NonemptySubsets t → ZMod 2) :
    setPartitionBentFun t (x, z) = dotProduct z (setPartitionPerm t x) :=
  rfl

/-- `setPartitionBentFun t` equals `maioranaMcFarland (setPartitionPerm t) 0`. -/
theorem setPartitionBentFun_eq_maioranaMcFarland (t : ℕ) :
    setPartitionBentFun t = maioranaMcFarland (setPartitionPerm t) 0 := by
  ext ⟨x, z⟩
  simp [setPartitionBentFun_def]

/-- Explicit coordinate sum expansion
$f_t(x, z) = \sum_{\emptyset \neq S \subseteq [t]} z_S P_S(x)$. -/
theorem setPartitionBentFun_eq_sum (t : ℕ) (x z : NonemptySubsets t → ZMod 2) :
    setPartitionBentFun t (x, z) = ∑ S : NonemptySubsets t, z S * setPartitionPoly S x :=
  rfl

end SetPartitionDefs

/-! ### 3. Triangular Decomposition, Bijectivity of $P_t$, and Bentness of $f_t$ -/

section TriangularBijectivity

variable {t : ℕ}

/-- Triangular decomposition of $P_S(x)$ separating the single-block partition $\{S\}$ from
partitions into strictly smaller blocks:
$P_S(x) = x_S + \sum_{\mathcal{P} \in \Pi(S) \setminus \{\{S\}\}} \prod_{T \in \mathcal{P}} x_T$. -/
theorem setPartitionPoly_eq_add_erase_singleton (S : NonemptySubsets t)
    (x : NonemptySubsets t → ZMod 2) :
    setPartitionPoly S x =
      x S + ∑ P ∈ (setPartitions S.1).erase {S}, ∏ T ∈ P, x T := by
  rw [setPartitionPoly_def,
    ← Finset.add_sum_erase (setPartitions S.1) (fun P ↦ ∏ T ∈ P, x T)
      (singleton_mem_setPartitions S),
    Finset.prod_singleton]

/-- The non-diagonal remainder of $P_S(x)$ depends only on coordinates $x_T$ with $|T| < |S|$. -/
theorem sum_erase_singleton_congr {S : NonemptySubsets t} {x y : NonemptySubsets t → ZMod 2}
    (hxy : ∀ T : NonemptySubsets t, T.1.card < S.1.card → x T = y T) :
    (∑ P ∈ (setPartitions S.1).erase {S}, ∏ T ∈ P, x T) =
      ∑ P ∈ (setPartitions S.1).erase {S}, ∏ T ∈ P, y T := by
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rcases Finset.mem_erase.mp hP with ⟨hne, hPmem⟩
  exact Finset.prod_congr rfl fun T hT ↦ hxy T (card_lt_of_mem_of_ne_singleton hPmem hne hT)

/-- If $x$ and $y$ agree on all nonempty subsets of size strictly smaller than $|S|$ and
$P_S(x) = P_S(y)$, then $x_S = y_S$. -/
theorem eq_of_setPartitionPoly_eq_of_card_lt {S : NonemptySubsets t}
    {x y : NonemptySubsets t → ZMod 2}
    (hxy : ∀ T : NonemptySubsets t, T.1.card < S.1.card → x T = y T)
    (hS : setPartitionPoly S x = setPartitionPoly S y) :
    x S = y S := by
  rw [setPartitionPoly_eq_add_erase_singleton S x, setPartitionPoly_eq_add_erase_singleton S y,
    sum_erase_singleton_congr hxy] at hS
  exact add_right_cancel hS

/-- The set-partition map $P_t$ is injective. -/
theorem setPartitionPerm_injective (t : ℕ) : Function.Injective (setPartitionPerm t) := by
  intro x y hxy
  have hcard : ∀ (n : ℕ) (S : NonemptySubsets t), S.1.card = n → x S = y S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hSn
      subst hSn
      refine eq_of_setPartitionPoly_eq_of_card_lt
        (fun T hT ↦ ih T.1.card hT T rfl)
        (congrFun hxy S)
  ext S
  exact hcard S.1.card S rfl

/-- The set-partition map $P_t$ is surjective. -/
theorem setPartitionPerm_surjective (t : ℕ) : Function.Surjective (setPartitionPerm t) :=
  (Finite.injective_iff_bijective.mp (setPartitionPerm_injective t)).2

/-- The set-partition map $P_t$ is a bijection (permutation) on $\mathbb{F}_2^{2^t - 1}$. -/
theorem setPartitionPerm_bijective (t : ℕ) : Function.Bijective (setPartitionPerm t) :=
  Finite.injective_iff_bijective.mp (setPartitionPerm_injective t)

/-- The set-partition permutation $P_t$ packaged as an equivalence on
$\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2$. -/
noncomputable def setPartitionEquiv (t : ℕ) :
    (NonemptySubsets t → ZMod 2) ≃ (NonemptySubsets t → ZMod 2) :=
  Equiv.ofBijective (setPartitionPerm t) (setPartitionPerm_bijective t)

/-- Definitional unfolding of `setPartitionEquiv`. -/
theorem setPartitionEquiv_def (t : ℕ) :
    setPartitionEquiv t = Equiv.ofBijective (setPartitionPerm t) (setPartitionPerm_bijective t) :=
  rfl

/-- Applying `setPartitionEquiv t` evaluates `setPartitionPerm t`. -/
@[simp, grind =]
theorem setPartitionEquiv_apply (t : ℕ) (x : NonemptySubsets t → ZMod 2) :
    setPartitionEquiv t x = setPartitionPerm t x :=
  rfl

/-- $f_t$ belongs to the Maiorana--McFarland class `IsMaioranaMcFarland`. -/
theorem isMaioranaMcFarland_setPartitionBentFun (t : ℕ) :
    IsMaioranaMcFarland (setPartitionBentFun t) := by
  rw [setPartitionBentFun_eq_maioranaMcFarland]
  exact isMaioranaMcFarland_maioranaMcFarland (setPartitionPerm_bijective t) 0

/-- $f_t$ is a bent function on $(\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2)^2$ (`IsProdBent`).
-/
theorem isProdBent_setPartitionBentFun (t : ℕ) :
    IsProdBent (setPartitionBentFun t) :=
  isProdBent_of_isMaioranaMcFarland (isMaioranaMcFarland_setPartitionBentFun t)

/-- $f_t$ viewed on
$(\mathrm{NonemptySubsets}\,t \oplus \mathrm{NonemptySubsets}\,t) \to \mathbb{F}_2$
is bent at half-dimension $N = 2^t - 1$. -/
theorem isBentAt_setPartitionBentFun (t : ℕ) :
    IsBentAt (2 ^ t - 1)
      (setPartitionBentFun t ∘
        Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t) (ZMod 2)) := by
  rw [← card_nonemptySubsets t]
  exact (isProdBent_iff_isBentAt (setPartitionBentFun t)).mp (isProdBent_setPartitionBentFun t)

end TriangularBijectivity

/-! ### 4. Ideal Coordinate Map $r(x)$ and the Identity $r(x + y) = r(x) + r(y) + r(x) r(y)$ -/

section IdealCoordinateMap

variable {t : ℕ}

/-- The nonlinear coordinate map $r : \mathbb{F}_2^N \to I_t$ defined by
$r(x) = \sum_{\emptyset \neq S \subseteq [t]} P_S(x) e_S$. -/
noncomputable def coordToIdeal (x : NonemptySubsets t → ZMod 2) : SquareZeroIdeal t :=
  ∑ S : NonemptySubsets t, setPartitionPoly S x • idealBasisElem S

/-- Definitional unfolding of `coordToIdeal`. -/
theorem coordToIdeal_def (x : NonemptySubsets t → ZMod 2) :
    coordToIdeal x = ∑ S : NonemptySubsets t, setPartitionPoly S x • idealBasisElem S :=
  rfl

/-- `coordToIdeal x` equals `(squareZeroIdealEquivFun t).symm (setPartitionPerm t x)`. -/
theorem coordToIdeal_eq_symm_setPartitionPerm (x : NonemptySubsets t → ZMod 2) :
    coordToIdeal x = (squareZeroIdealEquivFun t).symm (setPartitionPerm t x) :=
  rfl

/-- The coordinate vector of `coordToIdeal x` in the basis $\{e_S\}$ is `setPartitionPerm t x`. -/
@[simp, grind =]
theorem squareZeroIdealEquivFun_coordToIdeal (x : NonemptySubsets t → ZMod 2) :
    squareZeroIdealEquivFun t (coordToIdeal x) = setPartitionPerm t x := by
  rw [coordToIdeal_eq_symm_setPartitionPerm, LinearEquiv.apply_symm_apply]

/-- Coercion of `coordToIdeal x` into $R_t$. -/
theorem coe_coordToIdeal (x : NonemptySubsets t → ZMod 2) :
    (coordToIdeal x : TruncatedPolyRing t) =
      ∑ S : NonemptySubsets t, setPartitionPoly S x • monomialBasisElem S.1 := by
  change (maximalSquareZeroIdeal t).subtype (coordToIdeal x) = _
  rw [coordToIdeal_def, map_sum]
  rfl

/-- `coordToIdeal` maps `0` to `0`. -/
@[simp]
theorem coordToIdeal_zero : coordToIdeal (0 : NonemptySubsets t → ZMod 2) = 0 := by
  simp [coordToIdeal_eq_symm_setPartitionPerm]

/-- The map `coordToIdeal : (NonemptySubsets t → ZMod 2) → SquareZeroIdeal t` is bijective. -/
theorem coordToIdeal_bijective (t : ℕ) :
    Function.Bijective (coordToIdeal (t := t)) :=
  (squareZeroIdealEquivFun t).symm.bijective.comp (setPartitionPerm_bijective t)

/-- Equivalence $(\mathrm{NonemptySubsets}\,t \to \mathbb{F}_2) \simeq I_t$ induced by
`coordToIdeal`. -/
noncomputable def coordToIdealEquiv (t : ℕ) :
    (NonemptySubsets t → ZMod 2) ≃ SquareZeroIdeal t :=
  Equiv.ofBijective coordToIdeal (coordToIdeal_bijective t)

/-- Definitional unfolding of `coordToIdealEquiv`. -/
theorem coordToIdealEquiv_def (t : ℕ) :
    coordToIdealEquiv t = Equiv.ofBijective coordToIdeal (coordToIdeal_bijective t) :=
  rfl

/-- Applying `coordToIdealEquiv t` evaluates `coordToIdeal`. -/
@[simp, grind =]
theorem coordToIdealEquiv_apply (x : NonemptySubsets t → ZMod 2) :
    coordToIdealEquiv t x = coordToIdeal x :=
  rfl

/-- Product of monomial basis elements over a finset `P : Finset (NonemptySubsets t)`:
$\prod_{T \in P} e_T = e_{\bigcup_{T \in P} T}$ if $P$ is pairwise disjoint, and $0$ otherwise. -/
theorem prod_monomialBasisElem (P : Finset (NonemptySubsets t)) :
    (∏ T ∈ P, monomialBasisElem T.1) =
      if (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val then
        monomialBasisElem (P.sup Subtype.val)
      else 0 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert A P hA ih =>
    have hiff :
        ((insert A P : Finset (NonemptySubsets t)) : Set (NonemptySubsets t)).PairwiseDisjoint
          Subtype.val ↔
        (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val ∧
          Disjoint A.1 (P.sup Subtype.val) := by
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hA, Finset.disjoint_sup_right]
      simp only [Finset.mem_coe]
    rw [Finset.prod_insert hA, ih]
    simp only [hiff]
    by_cases hP : (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val
    · simp only [hP, ↓reduceIte, true_and, monomialBasisElem_mul, Finset.sup_insert]
    · simp [hP]

private lemma prod_smul_monomialBasisElem (P : Finset (NonemptySubsets t))
    (x : NonemptySubsets t → ZMod 2) :
    (∏ T ∈ P, x T • monomialBasisElem T.1) =
      (∏ T ∈ P, x T) • (∏ T ∈ P, monomialBasisElem T.1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert A P hA ih =>
    rw [Finset.prod_insert hA, Finset.prod_insert hA, Finset.prod_insert hA, ih,
      smul_mul_smul_comm]

/-- Exponential product factorization in $R_t$:
$1 + r(x) = \prod_{\emptyset \neq T \subseteq [t]} (1 + x_T e_T)$. -/
theorem one_add_coe_coordToIdeal (x : NonemptySubsets t → ZMod 2) :
    1 + (coordToIdeal x : TruncatedPolyRing t) =
      ∏ T : NonemptySubsets t, (1 + x T • monomialBasisElem T.1) := by
  rw [Finset.prod_one_add]
  have hpow : (Finset.univ : Finset (NonemptySubsets t)).powerset = Finset.univ := by
    ext P; simp
  rw [hpow,
    ← Finset.add_sum_erase Finset.univ
      (fun P : Finset (NonemptySubsets t) ↦ ∏ T ∈ P, x T • monomialBasisElem T.1)
      (Finset.mem_univ ∅),
    Finset.prod_empty]
  congr 1
  simp_rw [prod_smul_monomialBasisElem, prod_monomialBasisElem]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Finset (NonemptySubsets t))).erase ∅)
    (fun P : Finset (NonemptySubsets t) ↦
      (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val)]
  have hnot :
      (∑ P ∈ ((Finset.univ : Finset (Finset (NonemptySubsets t))).erase ∅).filter
          (fun P : Finset (NonemptySubsets t) ↦
            ¬ (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val),
        (∏ T ∈ P, x T) •
          if (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val then
            monomialBasisElem (P.sup Subtype.val)
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    simp [hP.2]
  rw [hnot, add_zero]
  set F := ((Finset.univ : Finset (Finset (NonemptySubsets t))).erase ∅).filter
    (fun P : Finset (NonemptySubsets t) ↦
      (P : Set (NonemptySubsets t)).PairwiseDisjoint Subtype.val)
  have hF_eq : F = (Finset.univ : Finset (NonemptySubsets t)).biUnion
      (fun S ↦ setPartitions S.1) := by
    ext P
    simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      Finset.mem_biUnion, mem_setPartitions_iff, isSetPartition_iff]
    constructor
    · rintro ⟨hne, hdisj⟩
      obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hsup : (P.sup Subtype.val).Nonempty :=
        T.2.mono (Finset.le_sup (f := Subtype.val) hT)
      exact ⟨⟨P.sup Subtype.val, hsup⟩, hdisj, rfl⟩
    · rintro ⟨S, hdisj, hsup⟩
      refine ⟨?_, hdisj⟩
      rintro rfl
      simp only [Finset.sup_empty, Finset.bot_eq_empty] at hsup
      exact S.2.ne_empty hsup.symm
  have hdisj_biUnion :
      ((Finset.univ : Finset (NonemptySubsets t)) : Set (NonemptySubsets t)).PairwiseDisjoint
        (fun S ↦ setPartitions S.1) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    apply hne
    ext1
    rw [← sup_eq_of_mem_setPartitions hP₁, ← sup_eq_of_mem_setPartitions hP₂]
  rw [coe_coordToIdeal, hF_eq, Finset.sum_biUnion hdisj_biUnion]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [setPartitionPoly_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPdisj := pairwiseDisjoint_of_mem_setPartitions hP
  simp only [hPdisj, ↓reduceIte, sup_eq_of_mem_setPartitions hP]

private lemma one_add_smul_monomialBasisElem_mul (T : NonemptySubsets t) (a b : ZMod 2) :
    (1 + a • monomialBasisElem T.1) * (1 + b • monomialBasisElem T.1) =
      1 + (a + b) • monomialBasisElem T.1 := by
  calc (1 + a • monomialBasisElem T.1) * (1 + b • monomialBasisElem T.1)
      = 1 + a • monomialBasisElem T.1 + b • monomialBasisElem T.1 +
          (a • monomialBasisElem T.1) * (b • monomialBasisElem T.1) := by ring
    _ = 1 + (a + b) • monomialBasisElem T.1 +
          (a * b) • (monomialBasisElem T.1 * monomialBasisElem T.1) := by
        rw [add_smul, ← add_assoc, smul_mul_smul_comm]
    _ = 1 + (a + b) • monomialBasisElem T.1 := by
        rw [monomialBasisElem_mul_self T.2, smul_zero, add_zero]

/-- Multiplicative homomorphism identity in $R_t$:
$(1 + r(x))(1 + r(y)) = 1 + r(x + y)$. -/
theorem one_add_coordToIdeal_mul (x y : NonemptySubsets t → ZMod 2) :
    (1 + (coordToIdeal x : TruncatedPolyRing t)) *
      (1 + (coordToIdeal y : TruncatedPolyRing t)) =
      1 + (coordToIdeal (x + y) : TruncatedPolyRing t) := by
  rw [one_add_coe_coordToIdeal x, one_add_coe_coordToIdeal y, one_add_coe_coordToIdeal (x + y),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun T _ ↦ ?_
  exact one_add_smul_monomialBasisElem_mul T (x T) (y T)

/-- Circle addition identity in $I_t$:
$r(x + y) = r(x) + r(y) + r(x) r(y)$. -/
theorem coordToIdeal_add (x y : NonemptySubsets t → ZMod 2) :
    coordToIdeal (x + y) =
      coordToIdeal x + coordToIdeal y + coordToIdeal x * coordToIdeal y := by
  apply Subtype.ext
  apply add_left_cancel (a := (1 : TruncatedPolyRing t))
  rw [← one_add_coordToIdeal_mul x y]
  simp only [Submodule.coe_add, MulMemClass.coe_mul]
  ring

end IdealCoordinateMap

/-! ### 5. Exact Algebraic Degree $\deg(f_t) = t + 1$ and Example IV.4 ($t = 3$) -/

section AlgebraicDegreeAndExample

variable {t : ℕ}

/-- Explicit multilinear polynomial in
`MvPolynomial (NonemptySubsets t ⊕ NonemptySubsets t) (ZMod 2)` representing $f_t$. -/
noncomputable def setPartitionBentMvPoly (t : ℕ) :
    MvPolynomial (NonemptySubsets t ⊕ NonemptySubsets t) (ZMod 2) :=
  ∑ S : NonemptySubsets t, ∑ P ∈ setPartitions S.1,
    MvPolynomial.X (Sum.inr S) * ∏ T ∈ P, MvPolynomial.X (Sum.inl T)

/-- Definitional unfolding of `setPartitionBentMvPoly`. -/
theorem setPartitionBentMvPoly_def (t : ℕ) :
    setPartitionBentMvPoly t =
      ∑ S : NonemptySubsets t, ∑ P ∈ setPartitions S.1,
        MvPolynomial.X (Sum.inr S) * ∏ T ∈ P, MvPolynomial.X (Sum.inl T) :=
  rfl

/-- Evaluating `setPartitionBentMvPoly t` computes
`setPartitionBentFun t ∘ Equiv.sumArrowEquivProdArrow`. -/
theorem eval_setPartitionBentMvPoly
    (v : NonemptySubsets t ⊕ NonemptySubsets t → ZMod 2) :
    MvPolynomial.eval v (setPartitionBentMvPoly t) =
      (setPartitionBentFun t ∘
        Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t) (ZMod 2)) v := by
  simp only [setPartitionBentMvPoly_def, map_sum, map_mul, map_prod, MvPolynomial.eval_X,
    Function.comp_apply, setPartitionBentFun_def, dotProduct, setPartitionPerm_apply,
    setPartitionPoly_def, Finset.mul_sum]
  rfl

/-- The total degree of `setPartitionBentMvPoly t` is at most $t + 1$. -/
theorem totalDegree_setPartitionBentMvPoly_le (t : ℕ) :
    (setPartitionBentMvPoly t).totalDegree ≤ t + 1 := by
  rw [setPartitionBentMvPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun S _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun P hP ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hX : (MvPolynomial.X (Sum.inr S) :
      MvPolynomial (NonemptySubsets t ⊕ NonemptySubsets t) (ZMod 2)).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have hprod : (∏ T ∈ P, (MvPolynomial.X (Sum.inl T) :
      MvPolynomial (NonemptySubsets t ⊕ NonemptySubsets t) (ZMod 2))).totalDegree ≤ P.card := by
    refine (MvPolynomial.totalDegree_finsetProd P _).trans ?_
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun T _ ↦ by rw [MvPolynomial.totalDegree_X]
  have hcardP : P.card ≤ S.1.card := card_le_of_mem_setPartitions hP
  have hcardS : S.1.card ≤ t := by
    simpa using Finset.card_le_univ S.1
  omega

/-- Upper bound $\deg(f_t) \le t + 1$ for every $t \in \mathbb{N}$. -/
theorem algDegree_setPartitionBentFun_le (t : ℕ) :
    algDegree (setPartitionBentFun t ∘
      Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t) (ZMod 2)) ≤ t + 1 :=
  algDegree_le_iff_exists_mvPolynomial.mpr
    ⟨setPartitionBentMvPoly t, totalDegree_setPartitionBentMvPoly_le t,
      eval_setPartitionBentMvPoly⟩

/-- The full subset $[t] = \mathrm{Finset.univ}$ as an element of `NonemptySubsets t` when
$t \ge 1$. -/
def topNonemptySubset (ht : 1 ≤ t) : NonemptySubsets t :=
  ⟨Finset.univ, ⟨⟨0, ht⟩, Finset.mem_univ _⟩⟩

/-- Definitional unfolding of `topNonemptySubset`. -/
theorem topNonemptySubset_def (ht : 1 ≤ t) :
    topNonemptySubset ht = ⟨Finset.univ, ⟨⟨0, ht⟩, Finset.mem_univ _⟩⟩ :=
  rfl

/-- Underlying finset of `topNonemptySubset ht` is `Finset.univ`. -/
@[simp, grind =]
theorem coe_topNonemptySubset (ht : 1 ≤ t) :
    (topNonemptySubset ht).1 = Finset.univ :=
  rfl

/-- The unique degree-$(t + 1)$ monomial variable set
$M^* = \{z_{[t]}\} \cup \{x_{\{i\}} : i \in [t]\}$ in the ANF of $f_t$. -/
def topMonomial (ht : 1 ≤ t) : Finset (NonemptySubsets t ⊕ NonemptySubsets t) :=
  insert (Sum.inr (topNonemptySubset ht))
    (Finset.univ.image fun i : Fin t ↦ Sum.inl (singletonBlock i))

/-- Definitional unfolding of `topMonomial`. -/
theorem topMonomial_def (ht : 1 ≤ t) :
    topMonomial ht =
      insert (Sum.inr (topNonemptySubset ht))
        (Finset.univ.image fun i : Fin t ↦ Sum.inl (singletonBlock i)) :=
  rfl

/-- The monomial $M^* = \mathrm{topMonomial}\,ht$ has cardinality $t + 1$. -/
@[simp]
theorem card_topMonomial (ht : 1 ≤ t) : (topMonomial ht).card = t + 1 := by
  rw [topMonomial_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective Finset.univ
      (fun _ _ h ↦ singletonBlock_injective (Sum.inl.inj h)),
    Finset.card_univ, Fintype.card_fin, add_comm]
  simp

/-- The ANF coefficient of $f_t$ at $M^* = \mathrm{topMonomial}\,ht$ equals $1$. -/
theorem anfCoeff_setPartitionBentFun_topMonomial (ht : 1 ≤ t) :
    anfCoeff
      (setPartitionBentFun t ∘
        Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t) (ZMod 2))
      (topMonomial ht) = 1 := by
  rw [anfCoeff_def]
  refine (Finset.sum_eq_single (topMonomial ht) (fun I hI hne ↦ ?_)
    (fun h ↦ absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h)).trans ?_
  · have hIsub : I ⊆ topMonomial ht := Finset.mem_powerset.mp hI
    obtain ⟨v, hvTop, hvI⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hne⟩)
    simp only [Function.comp_apply, setPartitionBentFun_def, dotProduct, setPartitionPerm_apply]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S = topNonemptySubset ht
    · subst hS
      rw [setPartitionPoly_def]
      rcases Finset.mem_insert.mp (topMonomial_def ht ▸ hvTop) with hv_inr | hv_inl
      · subst hv_inr
        have hz0 : ((Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t)
            (ZMod 2)) (fun u ↦ if u ∈ I then (1 : ZMod 2) else 0)).2
            (topNonemptySubset ht) = 0 := by
          change (if Sum.inr (topNonemptySubset ht) ∈ I then (1 : ZMod 2) else 0) = 0
          simp [hvI]
        rw [hz0, zero_mul]
      · rcases Finset.mem_image.mp hv_inl with ⟨i₀, -, rfl⟩
        suffices hpoly0 :
            (∑ P ∈ setPartitions (topNonemptySubset ht).1,
              ∏ T ∈ P,
                ((Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t)
                  (ZMod 2)) (fun u ↦ if u ∈ I then (1 : ZMod 2) else 0)).1 T) = 0 by
          rw [hpoly0, mul_zero]
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        by_cases hP_sing : P = singletonPartition Finset.univ
        · subst hP_sing
          refine Finset.prod_eq_zero
            (mem_singletonPartition_iff.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩) ?_
          change (if Sum.inl (singletonBlock i₀) ∈ I then (1 : ZMod 2) else 0) = 0
          simp [hvI]
        · have hnot_all : ¬ ∀ T ∈ P, T.1.card = 1 :=
            fun hall ↦ hP_sing ((eq_singletonPartition_iff_forall_card_eq_one hP).mp hall)
          push Not at hnot_all
          rcases hnot_all with ⟨T, hTP, hTcard⟩
          refine Finset.prod_eq_zero hTP ?_
          change (if Sum.inl T ∈ I then (1 : ZMod 2) else 0) = 0
          have hnotI : Sum.inl T ∉ I := by
            intro hmemI
            have hmemTop := hIsub hmemI
            rw [topMonomial_def, Finset.mem_insert] at hmemTop
            rcases hmemTop with h1 | h2
            · nomatch h1
            · rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
              have hTj : T = singletonBlock j := Sum.inl.inj hj.symm
              subst hTj
              exact hTcard (card_singletonBlock j)
          simp [hnotI]
    · have hz0 : ((Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t)
          (ZMod 2)) (fun u ↦ if u ∈ I then (1 : ZMod 2) else 0)).2 S = 0 := by
        change (if Sum.inr S ∈ I then (1 : ZMod 2) else 0) = 0
        have hnotI : Sum.inr S ∉ I := by
          intro hmemI
          have hmemTop := hIsub hmemI
          rw [topMonomial_def, Finset.mem_insert] at hmemTop
          rcases hmemTop with h1 | h2
          · exact hS (Sum.inr.inj h1)
          · rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
            nomatch hj
        simp [hnotI]
      rw [hz0, zero_mul]
  · simp only [Function.comp_apply, setPartitionBentFun_def, dotProduct, setPartitionPerm_apply]
    refine (Finset.sum_eq_single (topNonemptySubset ht) (fun S _ hS ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · have hnotTop : Sum.inr S ∉ topMonomial ht := by
        rw [topMonomial_def, Finset.mem_insert]
        rintro (h1 | h2)
        · exact hS (Sum.inr.inj h1)
        · rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
          nomatch hj
      change (if Sum.inr S ∈ topMonomial ht then (1 : ZMod 2) else 0) * _ = 0
      simp [hnotTop]
    · have hinTop : Sum.inr (topNonemptySubset ht) ∈ topMonomial ht :=
        Finset.mem_insert_self _ _
      change (if Sum.inr (topNonemptySubset ht) ∈ topMonomial ht then (1 : ZMod 2) else 0) *
        setPartitionPoly (topNonemptySubset ht) _ = 1
      simp only [hinTop, ↓reduceIte, one_mul, setPartitionPoly_def, coe_topNonemptySubset]
      refine (Finset.sum_eq_single (singletonPartition Finset.univ) (fun P hP hne ↦ ?_)
        (fun h ↦ absurd (singletonPartition_mem_setPartitions Finset.univ) h)).trans ?_
      · have hnot_all : ¬ ∀ T ∈ P, T.1.card = 1 :=
          fun hall ↦ hne ((eq_singletonPartition_iff_forall_card_eq_one hP).mp hall)
        push Not at hnot_all
        rcases hnot_all with ⟨T, hTP, hTcard⟩
        refine Finset.prod_eq_zero hTP ?_
        change (if Sum.inl T ∈ topMonomial ht then (1 : ZMod 2) else 0) = 0
        have hnotTop : Sum.inl T ∉ topMonomial ht := by
          rw [topMonomial_def, Finset.mem_insert]
          rintro (h1 | h2)
          · nomatch h1
          · rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
            have hTj : T = singletonBlock j := Sum.inl.inj hj.symm
            subst hTj
            exact hTcard (card_singletonBlock j)
        simp [hnotTop]
      · refine Finset.prod_eq_one fun T hT ↦ ?_
        rcases mem_singletonPartition_iff.mp hT with ⟨i, -, rfl⟩
        have hin : Sum.inl (singletonBlock i) ∈ topMonomial ht := by
          rw [topMonomial_def]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        change (if Sum.inl (singletonBlock i) ∈ topMonomial ht then (1 : ZMod 2) else 0) = 1
        simp [hin]

/-- For every integer $t \ge 1$, the algebraic degree of $f_t$ is exactly $t + 1$. -/
theorem algDegree_setPartitionBentFun (ht : 1 ≤ t) :
    algDegree (setPartitionBentFun t ∘
      Equiv.sumArrowEquivProdArrow (NonemptySubsets t) (NonemptySubsets t) (ZMod 2)) = t + 1 := by
  refine le_antisymm (algDegree_setPartitionBentFun_le t) ?_
  rw [← card_topMonomial ht]
  refine le_algDegree_of_anfCoeff_ne_zero ?_
  rw [anfCoeff_setPartitionBentFun_topMonomial ht]
  exact one_ne_zero

/-- On any singleton $\{i\}$, the only set partition is $\{\{i\}\}$. -/
@[simp]
theorem setPartitions_singleton (i : Fin t) :
    setPartitions ({i} : Finset (Fin t)) = {{singletonBlock i}} := by
  ext P
  simp only [ Finset.mem_singleton]
  constructor
  · intro hP
    have hsum := sum_card_of_mem_setPartitions hP
    rw [Finset.card_singleton] at hsum
    have h1 : ∀ T ∈ P, T.1.card = 1 := by
      intro T hT
      have hle : T.1.card ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun U : NonemptySubsets t ↦ U.1.card)
          (fun _ _ ↦ Nat.zero_le _) hT
      have hpos : 1 ≤ T.1.card := T.2.card_pos
      omega
    rw [(eq_singletonPartition_iff_forall_card_eq_one hP).mp h1, singletonPartition_def,
      Finset.image_singleton]
  · rintro rfl
    exact singleton_mem_setPartitions (singletonBlock i)

/-- For any singleton $\{i\}$, $P_{\{i\}}(x) = x_{\{i\}}$. -/
@[simp, grind =]
theorem setPartitionPoly_singleton (i : Fin t) (x : NonemptySubsets t → ZMod 2) :
    setPartitionPoly (singletonBlock i) x = x (singletonBlock i) := by
  simp [setPartitionPoly_def]

/-- The two-element subset $\{i, j\}$ viewed as an element of `NonemptySubsets t`. -/
def pairBlock (i j : Fin t) : NonemptySubsets t :=
  ⟨{i, j}, Finset.insert_nonempty i {j}⟩

/-- Definitional unfolding of `pairBlock`. -/
theorem pairBlock_def (i j : Fin t) :
    pairBlock i j = ⟨{i, j}, Finset.insert_nonempty i {j}⟩ :=
  rfl

/-- Underlying finset of `pairBlock i j` is `{i, j}`. -/
@[simp, grind =]
theorem coe_pairBlock (i j : Fin t) : (pairBlock i j).1 = {i, j} :=
  rfl

/-- For distinct $i \neq j$, $P_{\{i, j\}}(x) = x_{\{i, j\}} + x_{\{i\}} x_{\{j\}}$. -/
theorem setPartitionPoly_pair {i j : Fin t} (hij : i ≠ j) (x : NonemptySubsets t → ZMod 2) :
    setPartitionPoly (pairBlock i j) x =
      x (pairBlock i j) + x (singletonBlock i) * x (singletonBlock j) := by
  rw [setPartitionPoly_eq_add_erase_singleton (pairBlock i j) x]
  congr 1
  have herase : (setPartitions (pairBlock i j).1).erase {pairBlock i j} =
      {singletonPartition {i, j}} := by
    ext P
    simp only [Finset.mem_erase, mem_setPartitions_iff, Finset.mem_singleton, coe_pairBlock]
    constructor
    · rintro ⟨hne, hP⟩
      have hP' : P ∈ setPartitions (pairBlock i j).1 := mem_setPartitions_iff.mpr hP
      have hcard2 : (pairBlock i j).1.card = 2 := Finset.card_pair hij
      refine (eq_singletonPartition_iff_forall_card_eq_one hP').mp fun T hT ↦ ?_
      have hlt : T.1.card < 2 := hcard2 ▸ card_lt_of_mem_of_ne_singleton hP' hne hT
      have hpos : 1 ≤ T.1.card := T.2.card_pos
      omega
    · rintro rfl
      refine ⟨?_, isSetPartition_singletonPartition {i, j}⟩
      intro heq
      have hcard := congrArg Finset.card heq
      rw [card_singletonPartition, Finset.card_pair hij, Finset.card_singleton] at hcard
      omega
  have hne_block : singletonBlock i ≠ singletonBlock j :=
    fun h ↦ hij (singletonBlock_injective h)
  rw [herase, Finset.sum_singleton, singletonPartition_def, Finset.image_insert,
    Finset.image_singleton, Finset.prod_pair hne_block]

/-- There are $B_3 = 5$ set partitions of $\{1, 2, 3\}$. -/
theorem card_setPartitions_univ_three :
    (setPartitions (Finset.univ : Finset (Fin 3))).card = 5 := by
  decide

/-- For $t = 3$, the bent function $f_3$ on $\mathbb{F}_2^7 \times \mathbb{F}_2^7$ has algebraic
degree $4$. -/
theorem algDegree_setPartitionBentFun_three :
    algDegree (setPartitionBentFun 3 ∘
      Equiv.sumArrowEquivProdArrow (NonemptySubsets 3) (NonemptySubsets 3) (ZMod 2)) = 4 :=
  algDegree_setPartitionBentFun (by decide)

/-- For $t = 3$, $f_3$ is bent at half-dimension $N = 2^3 - 1 = 7$. -/
theorem isBentAt_setPartitionBentFun_three :
    IsBentAt 7 (setPartitionBentFun 3 ∘
      Equiv.sumArrowEquivProdArrow (NonemptySubsets 3) (NonemptySubsets 3) (ZMod 2)) :=
  isBentAt_setPartitionBentFun 3

end AlgebraicDegreeAndExample

end Papers.arxiv_2609_13968
