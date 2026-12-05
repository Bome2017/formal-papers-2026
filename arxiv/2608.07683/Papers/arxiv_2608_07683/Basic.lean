module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Projectivization.FlagKneser
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-!
# Projective Incidence Complex, Homology, and Expansion Basics

This module develops the algebraic, combinatorial, and homological foundations of the projective
incidence complex of a finite-dimensional $\mathbb{F}_q$-vector space $X$ with coefficients in a
commutative ring or field $K$, following the preliminaries and expansion setup of
*The Structure of Cycles in Projective Geometry over $\mathbb{F}_q$* (arXiv:2608.07683).

## Main declarations

- **Quantum integers and factorials**: `qInt`, `qInt_def`, `qInt_zero`, `qInt_succ`, `qInt_succ'`,
  `qInt_one`, `qInt_two`, `qInt_eq_qBinom`, `qInt_pos`, `qInt_mono`, `qInt_mul_sub_one`,
  `qInt_sub_one_eq_mul`, `qInt_cast_eq_ite`, `qFact`, `qFact_zero`, `qFact_succ`, `qFact_pos`.
- **Grassmannian finiteness and counting**: `instFiniteGrassmannian`, `univGrFinset`,
  `mem_univGrFinset`, `subFinset`, `mem_subFinset`, `supFinset`, `mem_supFinset`,
  `intervalFinset`, `mem_intervalFinset`, `grassmannian_lt_iff_le`, `natCard_grassmannian_eq`,
  `natCard_grassmannian_le_submodule`, `natCard_grassmannian_interval`,
  `natCard_grassmannian_ge_submodule`, `natCard_grassmannian_succ_interval`,
  `natCard_grassmannian_succ_le_eq_qInt`, `natCard_grassmannian_pred_le_eq_qInt`,
  `card_subFinset`, `card_supFinset`, `card_intervalFinset`.
- **Chains and cochains**: `Chain`, `basisChain`, `basisChain_def`, `basisChain_apply_self`,
  `basisChain_apply_of_ne`, `basisChain_apply`, `support_basisChain`, `chain_eq_sum_basisChain`,
  `chain_linearMap_ext`, `chain_eq_sum_univ_basisChain`, `Cochain`, `coordCochain`,
  `coordCochain_def`, `coordCochain_apply`, `cochain_ext_basisChain`, `cochainEquivChain`,
  `cochainEquivChain_apply_eval`, `cochainEquivChain_apply`, `cochainEquivChain_symm_apply`,
  `cochainEquivChain_coordCochain`, `cochainEquivChain_symm_basisChain`, `cochainSupport`,
  `cochainSupportSize`, `mem_cochainSupport`, `cochainSupport_eq_empty_iff`,
  `cochainSupportSize_eq_support_card`, `cochainSupportSize_eq_zero_iff`, `cochainSupport_smul`,
  `cochainSupportSize_smul`, `cochainSupportSize_add_le`, `cochainSupport_neg`,
  `cochainSupportSize_neg`, `cochainSupportSize_sub_comm`.
- **Boundary, coboundary, homology, and cohomology**: `boundaryMap`, `boundaryMap_zero`,
  `boundaryMap_basisChain`, `boundaryMap_apply_coeff`, `boundaryMap_comp_boundaryMap`, `cycles`,
  `mem_cycles_iff`, `boundaries`, `mem_boundaries_iff`, `boundaries_le_cycles`, `Homology`,
  `subsingleton_homology_iff`, `coboundary`, `coboundary_apply`, `coboundary_basisChain`,
  `coboundary_comp_coboundary`, `cocycles`, `mem_cocycles_iff`, `coboundaries`, `coboundaries_zero`,
  `coboundaries_succ`, `coboundaries_le_cocycles`, `Cohomology`.
- **Chain coboundary operators and functoriality**: `coboundaryChain`,
  `coboundaryChain_basisChain`, `coboundaryChain_apply_coeff`, `restrictedCoboundary`,
  `restrictedCoboundary_basisChain`, `restrictedCoboundary_basisChain_of_not_le`,
  `restrictedCoboundary_support_le`, `restrictedCoboundary_top`, `cochainEquivChain_coboundary`,
  `coboundaryChain_comp_coboundaryChain`, `subspaceChainIncl`, `subspaceChainIncl_apply`,
  `subspaceChainIncl_basisChain`, `subspaceChainIncl_injective`, `subspaceChainIncl_support`,
  `subspaceChainIncl_support_card`, `mem_range_subspaceChainIncl_iff`,
  `boundaryMap_subspaceChainIncl`, `subspaceChainIncl_mem_cycles_iff`,
  `subspaceChainIncl_mem_boundaries`, `restrictedCoboundary_subspaceChainIncl`, `chainMapEquiv`,
  `chainMapEquiv_apply`, `chainMapEquiv_basisChain`, `chainMapEquiv_support`,
  `chainMapEquiv_support_card`, `chainMapEquiv_boundaryMap`, `chainMapEquiv_coboundaryChain`,
  `chainMapEquiv_mem_cycles_iff`.
- **Cycle girth, coboundary distance, and coboundary expansion**: `cycleGirth`, `le_cycleGirth`,
  `cycleGirth_le`, `exists_cycle_support_card_eq_cycleGirth`, `cycleGirth_pos`, `cycleGirth_congr`,
  `coboundaryDist`, `coboundaryDist_le`, `coboundaryDist_le_cochainSupportSize`,
  `le_coboundaryDist`, `exists_coboundaryDist_eq`, `coboundaryDist_eq_zero_iff`,
  `coboundaryDist_pos_of_notMem`, `coboundaryDist_sub_coboundary`,
  `coboundaryDist_add_coboundary`, `coboundaryExpansion`, `coboundaryExpansion_nonneg`,
  `coboundaryExpansion_le`, `exists_notMem_coboundaries`, `finite_coboundaryRatio_image`,
  `le_coboundaryExpansion`, `exists_coboundaryExpansion_eq`,
  `coboundaryExpansion_mul_coboundaryDist_le`.

## Source correspondence

- `intro.tex`: $q$-integers `qInt`, cycle girth `cycleGirth`.
- `preliminaries.tex`: chains `Chain`, cochains `Cochain`, boundary `boundaryMap`, observation
  $\partial^2 = 0$ (`boundaryMap_comp_boundaryMap`), homology `Homology`, coboundary `coboundary`,
  cohomology `Cohomology`, cochain support `cochainSupport`, subspace chain inclusion
  `subspaceChainIncl`.
- `stability.tex`: chain coboundaries `coboundaryChain` and
  `restrictedCoboundary`, $q$-factorials `qFact`, coboundary distance `coboundaryDist`, and
  coboundary expansion `coboundaryExpansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Quantum Integers and Factorials -/

section QIntegers

/-- The $q$-integer $[a]_q = \sum_{i=0}^{a-1} q^i$ as a natural number (with $[0]_q = 0$). -/
def qInt (q a : ℕ) : ℕ := ∑ i ∈ Finset.range a, q ^ i

/-- Definitional unfolding of `qInt`. -/
theorem qInt_def (q a : ℕ) : qInt q a = ∑ i ∈ Finset.range a, q ^ i := rfl

/-- At $a = 0$, $[0]_q = 0$. -/
@[simp, grind =]
theorem qInt_zero (q : ℕ) : qInt q 0 = 0 := by simp [qInt_def]

/-- Additive step identity: $[a + 1]_q = [a]_q + q^a$. -/
theorem qInt_succ (q a : ℕ) : qInt q (a + 1) = qInt q a + q ^ a := by
  rw [qInt_def, Finset.sum_range_succ, qInt_def]

/-- Horner step identity: $[a + 1]_q = 1 + q [a]_q$. -/
theorem qInt_succ' (q a : ℕ) : qInt q (a + 1) = 1 + q * qInt q a := by
  rw [qInt_def, Finset.sum_range_succ', pow_zero, qInt_def, Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' q i).symm ▸ rfl

/-- At $a = 1$, $[1]_q = 1$. -/
@[simp, grind =]
theorem qInt_one (q : ℕ) : qInt q 1 = 1 := by simp [qInt_def]

/-- At $a = 2$, $[2]_q = q + 1$. -/
@[simp, grind =]
theorem qInt_two (q : ℕ) : qInt q 2 = q + 1 := by rw [qInt_succ, qInt_one, pow_one, add_comm]

/-- Identification of the $q$-integer $[a]_q$ with $\binom{a}{1}_q$. -/
theorem qInt_eq_qBinom (q a : ℕ) : qInt q a = qBinom q a 1 := (qBinom_one_right q a).symm

/-- For $0 < a$, the $q$-integer $[a]_q$ is strictly positive. -/
theorem qInt_pos (q : ℕ) {a : ℕ} (ha : 0 < a) : 0 < qInt q a :=
  qInt_eq_qBinom q a ▸ qBinom_one_right_pos ha

/-- Monotonicity of $[a]_q$ in $a$. -/
theorem qInt_mono (q : ℕ) {a b : ℕ} (hab : a ≤ b) : qInt q a ≤ qInt q b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Telescoping identity $[a]_q (q - 1) = q^a - 1$. -/
theorem qInt_mul_sub_one (q a : ℕ) : qInt q a * (q - 1) = q ^ a - 1 :=
  qInt_eq_qBinom q a ▸ qBinom_one_right_mul_sub_one q a

/-- For $1 \le a$, $[a]_q - 1 = q [a - 1]_q$. -/
theorem qInt_sub_one_eq_mul (q : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    qInt q a - 1 = q * qInt q (a - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, qInt_succ', Nat.add_sub_cancel_left]

/-- Over a ring $K$ satisfying $(q : K) + 1 = 0$, the cast of $[a]_q$ to $K$ is $0$ for even $a$
and $1$ for odd $a$. -/
theorem qInt_cast_eq_ite {K : Type*} [Ring K] {q : ℕ} (hq : (q : K) + 1 = 0) (a : ℕ) :
    ((qInt q a : ℕ) : K) = if Even a then 0 else 1 := by
  have hqneg : (q : K) = -1 := eq_neg_of_add_eq_zero_left hq
  induction a with
  | zero => simp
  | succ a ih =>
    rw [qInt_succ', Nat.cast_add, Nat.cast_one, Nat.cast_mul, ih, hqneg]
    by_cases ha : Even a
    · have ha1 : ¬ Even (a + 1) := by simpa [Nat.even_add_one] using ha
      simp [ha, ha1]
    · have ha1 : Even (a + 1) := by simpa [Nat.even_add_one] using ha
      simp [ha, ha1]

/-- The $q$-factorial $[j]_q! = \prod_{r=1}^j [r]_q$ as a natural number (with $[0]_q! = 1$). -/
def qFact (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => qFact q j * qInt q (j + 1)

/-- At $j = 0$, $[0]_q! = 1$. -/
@[simp, grind =]
theorem qFact_zero (q : ℕ) : qFact q 0 = 1 := rfl

/-- Inductive step of the $q$-factorial: $[j + 1]_q! = [j]_q! \cdot [j + 1]_q$. -/
theorem qFact_succ (q j : ℕ) : qFact q (j + 1) = qFact q j * qInt q (j + 1) := rfl

/-- Every $q$-factorial $[j]_q!$ is strictly positive. -/
theorem qFact_pos (q j : ℕ) : 0 < qFact q j := by
  induction j with
  | zero => simp
  | succ j ih => exact Nat.mul_pos ih (qInt_pos q (Nat.succ_pos j))

end QIntegers

/-! ### 2. Grassmannian Finiteness, Incidence Finsets, and Cardinality -/

section GrassmannianOrder

variable {Fq X : Type*} [Field Fq] [AddCommGroup X] [Module Fq X]

/-- Strict and non-strict inclusion agree between Grassmannian subspaces of strictly increasing
dimensions. -/
theorem grassmannian_lt_iff_le {j k : ℕ} (hjk : j < k) {U : Grassmannian Fq j X}
    {Y : Grassmannian Fq k X} : U.submodule < Y.submodule ↔ U.submodule ≤ Y.submodule := by
  refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have hdim : j = k := by rw [← U.finrank_submodule, heq, Y.finrank_submodule]
  omega

end GrassmannianOrder

section GrassmannianCounting

variable {Fq X : Type*} [Field Fq] [Finite Fq] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

/-- Over a finite field $\mathbb{F}_q$ and finite-dimensional $\mathbb{F}_q$-vector space $X$,
the Grassmannian $\mathrm{Gr}_d(X)$ is finite. -/
scoped instance instFiniteGrassmannian (d : ℕ) : Finite (Grassmannian Fq d X) := by
  have : Finite X := Module.finite_of_finite Fq
  have : Finite (Submodule Fq X) :=
    Finite.of_injective (SetLike.coe : Submodule Fq X → Set X) SetLike.coe_injective
  exact Finite.of_injective Grassmannian.submodule Grassmannian.submodule_injective

variable (Fq X) in
/-- Finset containing every point of $\mathrm{Gr}_d(X)$. -/
noncomputable def univGrFinset (d : ℕ) : Finset (Grassmannian Fq d X) :=
  (Set.finite_univ (α := Grassmannian Fq d X)).toFinset

/-- Every point of $\mathrm{Gr}_d(X)$ belongs to `univGrFinset Fq X d`. -/
@[simp]
theorem mem_univGrFinset {d : ℕ} (U : Grassmannian Fq d X) : U ∈ univGrFinset Fq X d :=
  (Set.finite_univ (α := Grassmannian Fq d X)).mem_toFinset.mpr (Set.mem_univ U)

/-- Finset of $k$-dimensional subspaces of $X$ contained in a submodule $U \le X$. -/
noncomputable def subFinset (U : Submodule Fq X) (k : ℕ) : Finset (Grassmannian Fq k X) :=
  (Set.toFinite {W : Grassmannian Fq k X | W.submodule ≤ U}).toFinset

/-- Membership in `subFinset U k` characterizes $W.\mathrm{submodule} \le U$. -/
@[simp, grind =]
theorem mem_subFinset {U : Submodule Fq X} {k : ℕ} {W : Grassmannian Fq k X} :
    W ∈ subFinset U k ↔ W.submodule ≤ U := Set.Finite.mem_toFinset _

/-- Finset of $k$-dimensional subspaces of $X$ containing a submodule $T \le X$. -/
noncomputable def supFinset (T : Submodule Fq X) (k : ℕ) : Finset (Grassmannian Fq k X) :=
  (Set.toFinite {Y : Grassmannian Fq k X | T ≤ Y.submodule}).toFinset

/-- Membership in `supFinset T k` characterizes $T \le Y.\mathrm{submodule}$. -/
@[simp, grind =]
theorem mem_supFinset {T : Submodule Fq X} {k : ℕ} {Y : Grassmannian Fq k X} :
    Y ∈ supFinset T k ↔ T ≤ Y.submodule := Set.Finite.mem_toFinset _

/-- Finset of $k$-dimensional subspaces $Y$ of $X$ lying in the interval $T \le Y \le U$. -/
noncomputable def intervalFinset (k : ℕ) (T U : Submodule Fq X) :
    Finset (Grassmannian Fq k X) :=
  (Set.toFinite {Y : Grassmannian Fq k X | T ≤ Y.submodule ∧ Y.submodule ≤ U}).toFinset

/-- Membership in `intervalFinset k T U` characterizes $T \le Y.\mathrm{submodule} \le U$. -/
@[simp, grind =]
theorem mem_intervalFinset {k : ℕ} {T U : Submodule Fq X} {Y : Grassmannian Fq k X} :
    Y ∈ intervalFinset k T U ↔ T ≤ Y.submodule ∧ Y.submodule ≤ U := Set.Finite.mem_toFinset _

/-- Cardinality of the Grassmannian $\mathrm{Gr}_d(X)$:
$|\mathrm{Gr}_d(X)| = \binom{\dim X}{d}_q$. -/
theorem natCard_grassmannian_eq (d : ℕ) :
    Nat.card (Grassmannian Fq d X) = qBinom (Nat.card Fq) (Module.finrank Fq X) d := by
  rw [← Submodule.natCard_finrank_eq (F := Fq) (V := X) d]
  exact Nat.card_congr
    { toFun := fun U ↦ ⟨U.submodule, U.finrank_submodule⟩
      invFun := fun U ↦ ⟨U.1, inferInstance, U.2⟩
      left_inv := fun U ↦ Grassmannian.ext (Grassmannian.submodule_def U)
      right_inv := fun _ ↦ rfl }

/-- Number of $d$-dimensional subspaces contained in a submodule $U \le X$:
$\binom{\dim U}{d}_q$. -/
theorem natCard_grassmannian_le_submodule (U : Submodule Fq X) (d : ℕ) :
    Nat.card {W : Grassmannian Fq d X // W.submodule ≤ U} =
      qBinom (Nat.card Fq) (Module.finrank Fq U) d := by
  rw [← Submodule.natCard_le_and_finrank_eq U d]
  exact Nat.card_congr
    { toFun := fun W ↦ ⟨W.1.submodule, W.2, W.1.finrank_submodule⟩
      invFun := fun W ↦ ⟨⟨W.1, inferInstance, W.2.2⟩, W.2.1⟩
      left_inv := fun W ↦ Subtype.ext (Grassmannian.ext (Grassmannian.submodule_def W.1))
      right_inv := fun _ ↦ rfl }

/-- Interval counting in the Grassmannian: for nested subspaces $T \le U \le X$ with $\dim T \le d$,
the number of $d$-dimensional subspaces $Y$ satisfying $T \le Y \le U$ is
$\binom{\dim U - \dim T}{d - \dim T}_q$. -/
theorem natCard_grassmannian_interval {T U : Submodule Fq X} (hTU : T ≤ U) {d : ℕ}
    (hd : Module.finrank Fq T ≤ d) :
    Nat.card {Y : Grassmannian Fq d X // T ≤ Y.submodule ∧ Y.submodule ≤ U} =
      qBinom (Nat.card Fq) (Module.finrank Fq U - Module.finrank Fq T)
        (d - Module.finrank Fq T) := by
  rw [← Submodule.natCard_le_and_le_and_finrank_eq hTU (d - Module.finrank Fq T)]
  exact Nat.card_congr
    { toFun := fun Y ↦ ⟨Y.1.submodule, Y.2.1, Y.2.2,
        by rw [Y.1.finrank_submodule, Nat.add_sub_of_le hd]⟩
      invFun := fun Y ↦ ⟨⟨Y.1, inferInstance, by rw [Y.2.2.2, Nat.add_sub_of_le hd]⟩,
        Y.2.1, Y.2.2.1⟩
      left_inv := fun Y ↦ Subtype.ext (Grassmannian.ext (Grassmannian.submodule_def Y.1))
      right_inv := fun _ ↦ rfl }

/-- Number of $d$-dimensional subspaces of $X$ containing $T \le X$ when $\dim T \le d$:
$\binom{\dim X - \dim T}{d - \dim T}_q$. -/
theorem natCard_grassmannian_ge_submodule {T : Submodule Fq X} {d : ℕ}
    (hd : Module.finrank Fq T ≤ d) :
    Nat.card {Y : Grassmannian Fq d X // T ≤ Y.submodule} =
      qBinom (Nat.card Fq) (Module.finrank Fq X - Module.finrank Fq T)
        (d - Module.finrank Fq T) := by
  have htop := natCard_grassmannian_interval (le_top : T ≤ ⊤) hd
  rw [finrank_top] at htop; rw [← htop]
  exact Nat.card_congr
    { toFun := fun Y ↦ ⟨Y.1, Y.2, le_top⟩, invFun := fun Y ↦ ⟨Y.1, Y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Interval cardinality for intermediate $(k + 1)$-subspaces between $T \in \mathrm{Gr}_k(X)$ and
$U \in \mathrm{Gr}_{k+2}(X)$: there are exactly $q + 1$ such subspaces. -/
theorem natCard_grassmannian_succ_interval {k : ℕ} {T : Grassmannian Fq k X}
    {U : Grassmannian Fq (k + 2) X} (hTU : T.submodule ≤ U.submodule) :
    Nat.card {Y : Grassmannian Fq (k + 1) X //
      T.submodule ≤ Y.submodule ∧ Y.submodule ≤ U.submodule} = Nat.card Fq + 1 := by
  have h := natCard_grassmannian_interval hTU (d := k + 1) (by simp)
  rwa [T.finrank_submodule, U.finrank_submodule,
    show k + 2 - k = 2 by omega, show k + 1 - k = 1 by omega, ← qInt_eq_qBinom, qInt_two] at h

/-- Number of $(d + 1)$-subspaces of $U \le X$ containing a $d$-subspace $T \le U$ is
$[\dim U - d]_q$. -/
theorem natCard_grassmannian_succ_le_eq_qInt {d : ℕ} {T : Grassmannian Fq d X}
    {U : Submodule Fq X} (hTU : T.submodule ≤ U) :
    Nat.card {Y : Grassmannian Fq (d + 1) X // T.submodule ≤ Y.submodule ∧ Y.submodule ≤ U} =
      qInt (Nat.card Fq) (Module.finrank Fq U - d) := by
  have h := natCard_grassmannian_interval hTU (d := d + 1) (by simp)
  rwa [T.finrank_submodule, Nat.add_sub_cancel_left, ← qInt_eq_qBinom] at h

/-- Number of $k$-subspaces contained in a $(k + 1)$-subspace $U$ is $[k + 1]_q$. -/
theorem natCard_grassmannian_pred_le_eq_qInt {k : ℕ} (U : Grassmannian Fq (k + 1) X) :
    Nat.card {W : Grassmannian Fq k X // W.submodule ≤ U.submodule} =
      qInt (Nat.card Fq) (k + 1) := by
  rw [natCard_grassmannian_le_submodule, U.finrank_submodule,
    ← qBinom_symm (Nat.card Fq) (Nat.le_succ k), show k + 1 - k = 1 by omega, ← qInt_eq_qBinom]

private lemma card_toFinset_eq_natCard {α : Type*} [Finite α] (s : Set α) :
    (Set.toFinite s).toFinset.card = Nat.card s := by
  have hcoe : ((Set.toFinite s).toFinset : Set α) = s := Set.Finite.coe_toFinset _
  calc (Set.toFinite s).toFinset.card
      = Fintype.card ((Set.toFinite s).toFinset) := (Fintype.card_coe _).symm
    _ = Nat.card ↥((Set.toFinite s).toFinset : Set α) := (Nat.card_eq_fintype_card).symm
    _ = Nat.card s := by rw [hcoe]

/-- Cardinality of `subFinset U k` equals $\binom{\dim U}{k}_q$. -/
theorem card_subFinset (U : Submodule Fq X) (k : ℕ) :
    (subFinset U k).card = qBinom (Nat.card Fq) (Module.finrank Fq U) k :=
  (card_toFinset_eq_natCard _).trans (natCard_grassmannian_le_submodule U k)

/-- Cardinality of `supFinset T k` equals $\binom{\dim X - \dim T}{k - \dim T}_q$ when
$\dim T \le k$. -/
theorem card_supFinset {T : Submodule Fq X} {k : ℕ} (hk : Module.finrank Fq T ≤ k) :
    (supFinset T k).card =
      qBinom (Nat.card Fq) (Module.finrank Fq X - Module.finrank Fq T)
        (k - Module.finrank Fq T) :=
  (card_toFinset_eq_natCard _).trans (natCard_grassmannian_ge_submodule hk)

/-- Cardinality of `intervalFinset k T U` equals $\binom{\dim U - \dim T}{k - \dim T}_q$ when
$T \le U$ and $\dim T \le k$. -/
theorem card_intervalFinset {k : ℕ} {T U : Submodule Fq X} (hTU : T ≤ U)
    (hk : Module.finrank Fq T ≤ k) :
    (intervalFinset k T U).card =
      qBinom (Nat.card Fq) (Module.finrank Fq U - Module.finrank Fq T)
        (k - Module.finrank Fq T) :=
  (card_toFinset_eq_natCard _).trans (natCard_grassmannian_interval hTU hk)

end GrassmannianCounting

/-! ### 3. Chains and Cochains -/

section ChainsAndCochains

/-- A $d$-chain on an $\mathbb{F}_q$-vector space $X$ with coefficients in $K$ is a finitely
supported $K$-valued function on $\mathrm{Gr}_d(X)$. -/
abbrev Chain (Fq K X : Type*) [Field Fq] [AddCommGroup X] [Module Fq X]
    [AddCommMonoid K] (d : ℕ) :=
  Grassmannian Fq d X →₀ K

/-- A $d$-cochain on $X$ with coefficients in $K$ is a $K$-linear functional on $C_d(X; K)$. -/
abbrev Cochain (Fq K X : Type*) [Field Fq] [AddCommGroup X] [Module Fq X]
    [Semiring K] (d : ℕ) :=
  Module.Dual K (Chain Fq K X d)

section ChainBasics

variable {Fq K X : Type*} [Field Fq] [AddCommGroup X] [Module Fq X]

/-- The basis $d$-chain $[U]$ corresponding to $U \in \mathrm{Gr}_d(X)$. -/
noncomputable def basisChain [Semiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    Chain Fq K X d :=
  Finsupp.single U 1

/-- Definitional unfolding of `basisChain`. -/
theorem basisChain_def [Semiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    (basisChain U : Chain Fq K X d) = Finsupp.single U 1 := rfl

/-- Evaluating a basis chain `[U]` at `U` yields `1`. -/
@[simp]
theorem basisChain_apply_self [Semiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    (basisChain U : Chain Fq K X d) U = 1 := Finsupp.single_eq_same

/-- Evaluating a basis chain `[U]` at a distinct point `V ≠ U` yields `0`. -/
theorem basisChain_apply_of_ne [Semiring K] {d : ℕ} {U V : Grassmannian Fq d X} (h : U ≠ V) :
    (basisChain U : Chain Fq K X d) V = 0 := Finsupp.single_eq_of_ne h.symm

/-- Evaluation formula for `basisChain`. -/
@[simp]
theorem basisChain_apply [Semiring K] {d : ℕ} (U V : Grassmannian Fq d X) [Decidable (U = V)] :
    (basisChain U : Chain Fq K X d) V = if U = V then 1 else 0 := Finsupp.single_apply

/-- Over a nontrivial semiring $K$, the support of `basisChain U` is `{U}`. -/
@[simp]
theorem support_basisChain [Semiring K] [Nontrivial K] {d : ℕ} (U : Grassmannian Fq d X) :
    (basisChain U : Chain Fq K X d).support = {U} := by
  simp [basisChain_def, Finsupp.support_single]

/-- Expansion of any $d$-chain in the basis `{basisChain U}` over its support. -/
theorem chain_eq_sum_basisChain [Semiring K] {d : ℕ} (x : Chain Fq K X d) :
    x = ∑ U ∈ x.support, x U • (basisChain U : Chain Fq K X d) := by
  have hsum : ∀ U : Grassmannian Fq d X,
      x U • (basisChain U : Chain Fq K X d) = Finsupp.single U (x U) := fun U ↦ by
    rw [basisChain_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp_rw [hsum]; exact (Finsupp.sum_single x).symm

/-- Two $K$-linear maps out of `Chain Fq K X d` are equal if they agree on every basis chain. -/
theorem chain_linearMap_ext [Semiring K] {M : Type*} [AddCommMonoid M] [Module K M] {d : ℕ}
    {f g : Chain Fq K X d →ₗ[K] M}
    (h : ∀ U : Grassmannian Fq d X, f (basisChain U) = g (basisChain U)) : f = g :=
  LinearMap.ext fun x ↦ by
    conv_lhs => rw [chain_eq_sum_basisChain x]
    conv_rhs => rw [chain_eq_sum_basisChain x]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun U _ ↦ by rw [h U]

/-- The coordinate cochain $\delta_U$ dual to $[U]$. -/
def coordCochain [CommSemiring K] {d : ℕ} (U : Grassmannian Fq d X) : Cochain Fq K X d :=
  Finsupp.lapply U

/-- Definitional unfolding of `coordCochain`. -/
theorem coordCochain_def [CommSemiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    (coordCochain U : Cochain Fq K X d) = Finsupp.lapply U := rfl

/-- Evaluation of `coordCochain U` on a chain $x$ is the coefficient $x(U)$. -/
@[simp]
theorem coordCochain_apply [CommSemiring K] {d : ℕ} (U : Grassmannian Fq d X)
    (x : Chain Fq K X d) : coordCochain U x = x U := rfl

/-- Two cochains agreeing on all basis chains are equal. -/
theorem cochain_ext_basisChain [Semiring K] {d : ℕ} {φ ψ : Cochain Fq K X d}
    (h : ∀ U : Grassmannian Fq d X, φ (basisChain U) = ψ (basisChain U)) : φ = ψ :=
  LinearMap.ext fun x ↦ by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by simp only [map_smul, h U]

end ChainBasics

section CochainChainEquiv

variable {Fq K X : Type*} [Field Fq] [Finite Fq] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

/-- Expansion of any $d$-chain over the full Grassmannian finset. -/
theorem chain_eq_sum_univ_basisChain [Semiring K] {d : ℕ} (x : Chain Fq K X d) :
    x = ∑ U ∈ univGrFinset Fq X d, x U • (basisChain U : Chain Fq K X d) := by
  conv_lhs => rw [chain_eq_sum_basisChain x]
  apply Finset.sum_subset (fun U _ ↦ mem_univGrFinset (Fq := Fq) (X := X) U)
  intro U _ hU
  rw [Finsupp.notMem_support_iff.mp hU, zero_smul]

variable (Fq K X) in
/-- Canonical $K$-linear isomorphism $C^d(X; K) \simeq C_d(X; K)$ sending $\varphi$ to
$\sum_U \varphi([U]) [U]$ and $x$ to $\sum_U x_U \delta_U$. -/
noncomputable def cochainEquivChain [CommSemiring K] (d : ℕ) :
    Cochain Fq K X d ≃ₗ[K] Chain Fq K X d where
  toFun φ := ∑ U ∈ univGrFinset Fq X d, φ (basisChain U) • basisChain U
  map_add' φ ψ := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
  invFun x := ∑ U ∈ univGrFinset Fq X d, x U • coordCochain U
  left_inv φ := by
    refine cochain_ext_basisChain fun V ↦ ?_
    classical
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, coordCochain_apply,
      smul_eq_mul, Finset.sum_apply', Finsupp.smul_apply, basisChain_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univGrFinset, ↓reduceIte]
  right_inv x := by
    ext V
    classical
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, coordCochain_apply, basisChain_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univGrFinset, ↓reduceIte]

/-- Coefficient formula for `cochainEquivChain`. -/
@[simp]
theorem cochainEquivChain_apply_eval [CommSemiring K] {d : ℕ} (φ : Cochain Fq K X d)
    (U : Grassmannian Fq d X) :
    cochainEquivChain Fq K X d φ U = φ (basisChain U) := by
  change (∑ W ∈ univGrFinset Fq X d, φ (basisChain W) • (basisChain W : Chain Fq K X d)) U = _
  classical
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, basisChain_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_univGrFinset, ↓reduceIte]

/-- Expansion formula for `cochainEquivChain`. -/
theorem cochainEquivChain_apply [CommSemiring K] {d : ℕ} (φ : Cochain Fq K X d) :
    cochainEquivChain Fq K X d φ =
      ∑ U ∈ univGrFinset Fq X d, φ (basisChain U) • basisChain U := rfl

/-- Inverse evaluation formula for `cochainEquivChain`. -/
@[simp]
theorem cochainEquivChain_symm_apply [CommSemiring K] {d : ℕ} (x : Chain Fq K X d)
    (U : Grassmannian Fq d X) :
    (cochainEquivChain Fq K X d).symm x (basisChain U) = x U := by
  change (∑ W ∈ univGrFinset Fq X d, x W • (coordCochain W : Cochain Fq K X d)) (basisChain U) =
    x U
  classical
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, coordCochain_apply,
    smul_eq_mul, basisChain_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    mem_univGrFinset, ↓reduceIte]

/-- `cochainEquivChain` maps `coordCochain U` to `basisChain U`. -/
@[simp]
theorem cochainEquivChain_coordCochain [CommSemiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    cochainEquivChain Fq K X d (coordCochain U) = basisChain U := by
  ext V
  classical
  simp [basisChain_apply, eq_comm]

/-- `(cochainEquivChain).symm` maps `basisChain U` to `coordCochain U`. -/
@[simp]
theorem cochainEquivChain_symm_basisChain [CommSemiring K] {d : ℕ} (U : Grassmannian Fq d X) :
    (cochainEquivChain Fq K X d).symm (basisChain U) = coordCochain U :=
  (cochainEquivChain Fq K X d).symm_apply_eq.mpr (cochainEquivChain_coordCochain U).symm

/-- Support of a $d$-cochain $\varphi$: $\{U \in \mathrm{Gr}_d(X) \mid \varphi([U]) \ne 0\}$. -/
noncomputable def cochainSupport [CommSemiring K] {d : ℕ} (φ : Cochain Fq K X d) :
    Finset (Grassmannian Fq d X) :=
  (cochainEquivChain Fq K X d φ).support

/-- Support size $|\varphi| = |\mathrm{supp}(\varphi)|$ of a $d$-cochain. -/
noncomputable def cochainSupportSize [CommSemiring K] {d : ℕ} (φ : Cochain Fq K X d) : ℕ :=
  (cochainSupport φ).card

/-- Membership characterization for `cochainSupport`. -/
@[simp, grind =]
theorem mem_cochainSupport [CommSemiring K] {d : ℕ} {φ : Cochain Fq K X d}
    {U : Grassmannian Fq d X} :
    U ∈ cochainSupport φ ↔ φ (basisChain U) ≠ 0 := by
  rw [cochainSupport, Finsupp.mem_support_iff, cochainEquivChain_apply_eval]

/-- A cochain has empty support if and only if it is zero. -/
@[simp]
theorem cochainSupport_eq_empty_iff [CommSemiring K] {d : ℕ} {φ : Cochain Fq K X d} :
    cochainSupport φ = ∅ ↔ φ = 0 := by
  rw [cochainSupport, Finsupp.support_eq_empty,
    map_eq_zero_iff _ (cochainEquivChain _ _ _ _).injective]

/-- `cochainSupportSize φ` equals the support cardinality of `cochainEquivChain Fq K X d φ`. -/
theorem cochainSupportSize_eq_support_card [CommSemiring K] {d : ℕ} (φ : Cochain Fq K X d) :
    cochainSupportSize φ = (cochainEquivChain Fq K X d φ).support.card := rfl

/-- A cochain has zero support size if and only if it is zero. -/
@[simp]
theorem cochainSupportSize_eq_zero_iff [CommSemiring K] {d : ℕ} {φ : Cochain Fq K X d} :
    cochainSupportSize φ = 0 ↔ φ = 0 := by
  rw [cochainSupportSize, Finset.card_eq_zero, cochainSupport_eq_empty_iff]

/-- Scaling a cochain by a nonzero scalar over a domain preserves its support. -/
theorem cochainSupport_smul [CommSemiring K] [NoZeroDivisors K] {d : ℕ} {c : K} (hc : c ≠ 0)
    (φ : Cochain Fq K X d) : cochainSupport (c • φ) = cochainSupport φ := by
  ext U; simp [mem_cochainSupport, hc]

/-- Scaling a cochain by a nonzero scalar over a domain preserves its support size. -/
theorem cochainSupportSize_smul [CommSemiring K] [NoZeroDivisors K] {d : ℕ} {c : K} (hc : c ≠ 0)
    (φ : Cochain Fq K X d) : cochainSupportSize (c • φ) = cochainSupportSize φ := by
  rw [cochainSupportSize, cochainSupport_smul hc, cochainSupportSize]

/-- Subadditivity of cochain support size: $|\varphi + \psi| \le |\varphi| + |\psi|$. -/
theorem cochainSupportSize_add_le [CommSemiring K] {d : ℕ} (φ ψ : Cochain Fq K X d) :
    cochainSupportSize (φ + ψ) ≤ cochainSupportSize φ + cochainSupportSize ψ := by
  classical
  rw [cochainSupportSize_eq_support_card, cochainSupportSize_eq_support_card,
    cochainSupportSize_eq_support_card, map_add]
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

/-- Negation preserves cochain support. -/
@[simp]
theorem cochainSupport_neg [CommRing K] {d : ℕ} (φ : Cochain Fq K X d) :
    cochainSupport (-φ) = cochainSupport φ := by ext U; simp [mem_cochainSupport]

/-- Negation preserves cochain support size. -/
@[simp]
theorem cochainSupportSize_neg [CommRing K] {d : ℕ} (φ : Cochain Fq K X d) :
    cochainSupportSize (-φ) = cochainSupportSize φ := by
  rw [cochainSupportSize, cochainSupport_neg, cochainSupportSize]

/-- Symmetry of cochain difference support size: $|\varphi - \psi| = |\psi - \varphi|$. -/
theorem cochainSupportSize_sub_comm [CommRing K] {d : ℕ} (φ ψ : Cochain Fq K X d) :
    cochainSupportSize (φ - ψ) = cochainSupportSize (ψ - φ) := by
  rw [← cochainSupportSize_neg (φ - ψ), neg_sub]

end CochainChainEquiv

end ChainsAndCochains

/-! ### 4. Boundary, $\partial^2 = 0$, Homology, Coboundary, and Cohomology -/

section BoundaryAndHomology

variable {Fq K X : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

/-- The projective incidence boundary map $\partial_d : C_d(X; K) \to C_{d-1}(X; K)$, defined by
$\partial_0 = 0$ and $\partial_{k+1}[U] = \sum_{W \in \mathrm{Gr}_k(U)} [W]$. -/
noncomputable def boundaryMap : (d : ℕ) → Chain Fq K X d →ₗ[K] Chain Fq K X (d - 1)
  | 0 => 0
  | k + 1 =>
    Finsupp.linearCombination K fun U : Grassmannian Fq (k + 1) X ↦
      ∑ W ∈ subFinset U.submodule k, basisChain W

/-- The degree-zero boundary map vanishes. -/
@[simp]
theorem boundaryMap_zero : (boundaryMap 0 : Chain Fq K X 0 →ₗ[K] Chain Fq K X 0) = 0 := rfl

/-- Evaluation of $\partial_{k+1}$ on a basis chain $[U]$. -/
theorem boundaryMap_basisChain {k : ℕ} (U : Grassmannian Fq (k + 1) X) :
    (boundaryMap (k + 1) (basisChain U) : Chain Fq K X k) =
      ∑ W ∈ subFinset U.submodule k, basisChain W := by
  change Finsupp.linearCombination K
    (fun U' : Grassmannian Fq (k + 1) X ↦
      ∑ W ∈ subFinset U'.submodule k, (basisChain W : Chain Fq K X k))
    (Finsupp.single U 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Coefficient formula for $(\partial_{k+1} x)_W = \sum_{U \ge W} x_U$. -/
theorem boundaryMap_apply_coeff {k : ℕ} (x : Chain Fq K X (k + 1)) (W : Grassmannian Fq k X) :
    boundaryMap (k + 1) x W = ∑ U ∈ supFinset W.submodule (k + 1), x U := by
  conv_lhs => rw [chain_eq_sum_univ_basisChain x, map_sum]
  simp only [Finset.sum_apply', map_smul, boundaryMap_basisChain, Finsupp.smul_apply, smul_eq_mul]
  classical
  have hterm : ∀ U : Grassmannian Fq (k + 1) X,
      x U * ∑ W' ∈ subFinset U.submodule k, (basisChain W' : Chain Fq K X k) W =
        if W.submodule ≤ U.submodule then x U else 0 := fun U ↦ by
    simp only [basisChain_apply, Finset.sum_ite_eq', mem_subFinset]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext U; simp) fun _ _ ↦ rfl

/-- Observation ($\partial^2 = 0$): whenever $(q + 1) 1_K = 0$, the composition
$\partial_d \circ \partial_{d+1}$ vanishes on $C_{d+1}(X; K)$ for all $d \in \mathbb{N}$. -/
theorem boundaryMap_comp_boundaryMap (hq : (Nat.card Fq : K) + 1 = 0) (d : ℕ)
    (x : Chain Fq K X (d + 1)) :
    boundaryMap d (boundaryMap (d + 1) x) = 0 := by
  cases d with
  | zero => simp
  | succ k =>
    suffices hbasis : ∀ U : Grassmannian Fq (k + 2) X,
        (boundaryMap (k + 1) (boundaryMap (k + 2) (basisChain U : Chain Fq K X (k + 2))) :
          Chain Fq K X k) = 0 by
      rw [chain_eq_sum_basisChain x]
      simp only [map_sum, map_smul]
      exact Finset.sum_eq_zero fun U _ ↦ by rw [hbasis U, smul_zero]
    intro U
    rw [boundaryMap_basisChain, map_sum]
    ext T
    simp only [Finset.sum_apply', boundaryMap_basisChain, Finsupp.coe_zero, Pi.zero_apply]
    classical
    have hsum : ∑ W ∈ subFinset U.submodule (k + 1),
        ∑ T' ∈ subFinset W.submodule k, (basisChain T' : Chain Fq K X k) T =
        ((intervalFinset (k + 1) T.submodule U.submodule).card : K) := by
      simp only [basisChain_apply, Finset.sum_ite_eq', mem_subFinset, Finset.sum_boole]
      congr 2; ext W; simp [and_comm]
    rw [hsum]
    by_cases hTU : T.submodule ≤ U.submodule
    · have hcard : (intervalFinset (k + 1) T.submodule U.submodule).card = Nat.card Fq + 1 := by
        rw [intervalFinset, card_toFinset_eq_natCard]; exact natCard_grassmannian_succ_interval hTU
      rw [hcard, Nat.cast_add, Nat.cast_one, hq]
    · have hempty : intervalFinset (k + 1) T.submodule U.submodule = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro W hW; exact hTU ((mem_intervalFinset.mp hW).1.trans (mem_intervalFinset.mp hW).2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]

variable (Fq K X) in
/-- The submodule $Z_d(X; K) = \ker \partial_d$ of $d$-cycles. -/
noncomputable def cycles (d : ℕ) : Submodule K (Chain Fq K X d) := LinearMap.ker (boundaryMap d)

/-- Membership in `cycles` means $\partial_d x = 0$. -/
@[simp]
theorem mem_cycles_iff {d : ℕ} {x : Chain Fq K X d} :
    x ∈ cycles Fq K X d ↔ boundaryMap d x = 0 := LinearMap.mem_ker

variable (Fq K X) in
/-- The submodule $B_d(X; K) = \mathrm{im}\, \partial_{d+1}$ of $d$-boundaries. -/
noncomputable def boundaries (d : ℕ) : Submodule K (Chain Fq K X d) :=
  LinearMap.range (boundaryMap (d + 1))

/-- Membership in `boundaries` means $x = \partial_{d+1} y$ for some $(d+1)$-chain $y$. -/
@[simp]
theorem mem_boundaries_iff {d : ℕ} {x : Chain Fq K X d} :
    x ∈ boundaries Fq K X d ↔ ∃ y : Chain Fq K X (d + 1), boundaryMap (d + 1) y = x :=
  LinearMap.mem_range

/-- When $(q + 1) 1_K = 0$, every $d$-boundary is a $d$-cycle: $B_d(X; K) \le Z_d(X; K)$. -/
theorem boundaries_le_cycles (hq : (Nat.card Fq : K) + 1 = 0) (d : ℕ) :
    boundaries Fq K X d ≤ cycles Fq K X d := by
  rintro x ⟨y, rfl⟩; exact boundaryMap_comp_boundaryMap hq d y

variable (Fq K X) in
/-- The $d$-th homology module $H_d(X; K) = Z_d(X; K) / B_d(X; K)$ of the projective incidence
complex. -/
abbrev Homology (d : ℕ) :=
  cycles Fq K X d ⧸ (boundaries Fq K X d).comap (cycles Fq K X d).subtype

/-- Characterization of vanishing homology $H_d(X; K) = 0$ when $(q + 1) 1_K = 0$. -/
theorem subsingleton_homology_iff (hq : (Nat.card Fq : K) + 1 = 0) (d : ℕ) :
    Subsingleton (Homology Fq K X d) ↔ cycles Fq K X d = boundaries Fq K X d := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h ↦ le_antisymm h (boundaries_le_cycles hq d), fun h ↦ h.le⟩

/-- The coboundary map $d_k : C^k(X; K) \to C^{k+1}(X; K)$, defined as the dual of
$\partial_{k+1}$. -/
noncomputable def coboundary (k : ℕ) : Cochain Fq K X k →ₗ[K] Cochain Fq K X (k + 1) :=
  (boundaryMap (k + 1)).dualMap

/-- Evaluation of $d_k \varphi$ on any $(k + 1)$-chain $x$:
$(d_k \varphi)(x) = \varphi(\partial_{k+1} x)$. -/
@[simp]
theorem coboundary_apply {k : ℕ} (φ : Cochain Fq K X k) (x : Chain Fq K X (k + 1)) :
    coboundary k φ x = φ (boundaryMap (k + 1) x) := rfl

/-- Evaluation of $d_k \varphi$ on a basis chain $[Y]$:
$(d_k \varphi)([Y]) = \varphi(\partial_{k+1}[Y])$. -/
theorem coboundary_basisChain {k : ℕ} (φ : Cochain Fq K X k) (Y : Grassmannian Fq (k + 1) X) :
    coboundary k φ (basisChain Y) = φ (boundaryMap (k + 1) (basisChain Y)) := rfl

/-- When $(q + 1) 1_K = 0$, $d_{k+1} \circ d_k = 0$ for all $k \in \mathbb{N}$. -/
theorem coboundary_comp_coboundary (hq : (Nat.card Fq : K) + 1 = 0) (k : ℕ)
    (φ : Cochain Fq K X k) : coboundary (k + 1) (coboundary k φ) = 0 :=
  LinearMap.ext fun x ↦ by
    rw [coboundary_apply, coboundary_apply, boundaryMap_comp_boundaryMap hq (k + 1) x, map_zero,
      LinearMap.zero_apply]

variable (Fq K X) in
/-- The submodule $Z^k(X; K) = \ker d_k$ of $k$-cocycles. -/
noncomputable def cocycles (k : ℕ) : Submodule K (Cochain Fq K X k) :=
  LinearMap.ker (coboundary k)

/-- Membership in `cocycles` means $d_k \varphi = 0$. -/
@[simp]
theorem mem_cocycles_iff {k : ℕ} {φ : Cochain Fq K X k} :
    φ ∈ cocycles Fq K X k ↔ coboundary k φ = 0 := LinearMap.mem_ker

variable (Fq K X) in
/-- The submodule $B^j(X; K) = \mathrm{im}\, d_{j-1}$ of $j$-coboundaries (with $B^0 = 0$). -/
noncomputable def coboundaries : (j : ℕ) → Submodule K (Cochain Fq K X j)
  | 0 => ⊥
  | j + 1 => LinearMap.range (coboundary j)

/-- In degree $0$, the coboundary submodule vanishes: $B^0(X; K) = 0$. -/
@[simp]
theorem coboundaries_zero : coboundaries Fq K X 0 = ⊥ := rfl

/-- In degree $j + 1$, $B^{j+1}(X; K) = \mathrm{im}\, d_j$. -/
theorem coboundaries_succ (j : ℕ) :
    coboundaries Fq K X (j + 1) = LinearMap.range (coboundary j) := rfl

/-- When $(q + 1) 1_K = 0$, every $j$-coboundary is a $j$-cocycle: $B^j(X; K) \le Z^j(X; K)$. -/
theorem coboundaries_le_cocycles (hq : (Nat.card Fq : K) + 1 = 0) (j : ℕ) :
    coboundaries Fq K X j ≤ cocycles Fq K X j := by
  cases j with
  | zero => exact bot_le
  | succ k => rintro φ ⟨ψ, rfl⟩; exact coboundary_comp_coboundary hq k ψ

variable (Fq K X) in
/-- The $j$-th cohomology module $H^j(X; K) = Z^j(X; K) / B^j(X; K)$ of the projective incidence
complex. -/
abbrev Cohomology (j : ℕ) :=
  cocycles Fq K X j ⧸ (coboundaries Fq K X j).comap (cocycles Fq K X j).subtype

end BoundaryAndHomology

/-! ### 5. Chain Coboundary Operators and Functoriality -/

section ChainCoboundary

variable {Fq K X : Type*} [Field Fq] [Finite Fq] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

/-- The ambient chain coboundary operator $d_j^X : C_j(X; K) \to C_{j+1}(X; K)$, sending $[U]$
to $\sum_{Y \in \mathrm{Gr}_{j+1}(X),\, U < Y} [Y]$. -/
noncomputable def coboundaryChain [CommRing K] (j : ℕ) :
    Chain Fq K X j →ₗ[K] Chain Fq K X (j + 1) :=
  Finsupp.linearCombination K fun U : Grassmannian Fq j X ↦
    ∑ Y ∈ supFinset U.submodule (j + 1), basisChain Y

/-- Evaluation of $d_j^X$ on a basis chain $[U]$. -/
theorem coboundaryChain_basisChain [CommRing K] {j : ℕ} (U : Grassmannian Fq j X) :
    (coboundaryChain j (basisChain U) : Chain Fq K X (j + 1)) =
      ∑ Y ∈ supFinset U.submodule (j + 1), basisChain Y := by
  change Finsupp.linearCombination K
    (fun U' : Grassmannian Fq j X ↦
      ∑ Y ∈ supFinset U'.submodule (j + 1), (basisChain Y : Chain Fq K X (j + 1)))
    (Finsupp.single U 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Coefficient formula for $(d_j^X x)_Y = \sum_{U \le Y} x_U$. -/
theorem coboundaryChain_apply_coeff [CommRing K] {j : ℕ} (x : Chain Fq K X j)
    (Y : Grassmannian Fq (j + 1) X) :
    coboundaryChain j x Y = ∑ U ∈ subFinset Y.submodule j, x U := by
  conv_lhs => rw [chain_eq_sum_univ_basisChain x, map_sum]
  simp only [Finset.sum_apply', map_smul, coboundaryChain_basisChain, Finsupp.smul_apply,
    smul_eq_mul]
  classical
  have hterm : ∀ U : Grassmannian Fq j X,
      x U * ∑ Y' ∈ supFinset U.submodule (j + 1), (basisChain Y' : Chain Fq K X (j + 1)) Y =
        if U.submodule ≤ Y.submodule then x U else 0 := fun U ↦ by
    simp only [basisChain_apply, Finset.sum_ite_eq', mem_supFinset]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext U; simp) fun _ _ ↦ rfl

/-- The restricted chain coboundary operator $d_j^M : C_j(X; K) \to C_{j+1}(X; K)$ relative to a
subspace $M \le X$, sending $[U]$ to $\sum_{U \le Y \le M} [Y]$ when $U \le M$ and to $0$
otherwise. -/
noncomputable def restrictedCoboundary [CommRing K] (M : Submodule Fq X) (j : ℕ) :
    Chain Fq K X j →ₗ[K] Chain Fq K X (j + 1) :=
  Finsupp.linearCombination K fun U : Grassmannian Fq j X ↦
    ∑ Y ∈ intervalFinset (j + 1) U.submodule M, basisChain Y

/-- Evaluation of $d_j^M$ on a basis chain $[U]$. -/
theorem restrictedCoboundary_basisChain [CommRing K] (M : Submodule Fq X) {j : ℕ}
    (U : Grassmannian Fq j X) :
    (restrictedCoboundary M j (basisChain U) : Chain Fq K X (j + 1)) =
      ∑ Y ∈ intervalFinset (j + 1) U.submodule M, basisChain Y := by
  change Finsupp.linearCombination K
    (fun U' : Grassmannian Fq j X ↦
      ∑ Y ∈ intervalFinset (j + 1) U'.submodule M, (basisChain Y : Chain Fq K X (j + 1)))
    (Finsupp.single U 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Evaluation of $d_j^M$ on a basis chain $[U]$ with $U \not\le M$ vanishes. -/
theorem restrictedCoboundary_basisChain_of_not_le [CommRing K] {M : Submodule Fq X} {j : ℕ}
    {U : Grassmannian Fq j X} (hU : ¬ U.submodule ≤ M) :
    (restrictedCoboundary M j (basisChain U) : Chain Fq K X (j + 1)) = 0 := by
  rw [restrictedCoboundary_basisChain]
  have hempty : intervalFinset (j + 1) U.submodule M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Y hY; exact hU ((mem_intervalFinset.mp hY).1.trans (mem_intervalFinset.mp hY).2)
  rw [hempty, Finset.sum_empty]

/-- Every subspace in the support of $d_j^M x$ is contained in $M$. -/
theorem restrictedCoboundary_support_le [CommRing K] {M : Submodule Fq X} {j : ℕ}
    (x : Chain Fq K X j) {Y : Grassmannian Fq (j + 1) X}
    (hY : Y ∈ (restrictedCoboundary M j x).support) : Y.submodule ≤ M := by
  by_contra hYM
  have hne : restrictedCoboundary M j x Y ≠ 0 := Finsupp.mem_support_iff.mp hY
  have hzero : restrictedCoboundary M j x Y = 0 := by
    rw [chain_eq_sum_basisChain x, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hUM : U.submodule ≤ M
    · rw [restrictedCoboundary_basisChain, Finset.sum_apply']
      have hterm : ∑ Y' ∈ intervalFinset (j + 1) U.submodule M,
          (basisChain Y' : Chain Fq K X (j + 1)) Y = 0 :=
        Finset.sum_eq_zero fun Y' hY' ↦
          basisChain_apply_of_ne fun heq ↦ hYM (heq ▸ (mem_intervalFinset.mp hY').2)
      rw [hterm, mul_zero]
    · rw [restrictedCoboundary_basisChain_of_not_le hUM, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  exact hne hzero

/-- Restricting the coboundary to $\top \le X$ recovers `coboundaryChain`. -/
theorem restrictedCoboundary_top [CommRing K] (j : ℕ) :
    (restrictedCoboundary (⊤ : Submodule Fq X) j :
      Chain Fq K X j →ₗ[K] Chain Fq K X (j + 1)) = coboundaryChain j := by
  refine chain_linearMap_ext fun U ↦ ?_
  rw [restrictedCoboundary_basisChain, coboundaryChain_basisChain]
  exact Finset.sum_congr (by ext Y; simp) fun _ _ ↦ rfl

/-- The linear equivalence `cochainEquivChain` intertwines the cochain coboundary $d_j$ with the
chain coboundary $d_j^X$. -/
theorem cochainEquivChain_coboundary [CommRing K] (j : ℕ) (φ : Cochain Fq K X j) :
    cochainEquivChain Fq K X (j + 1) (coboundary j φ) =
      coboundaryChain j (cochainEquivChain Fq K X j φ) := by
  ext Y
  rw [cochainEquivChain_apply_eval, coboundary_basisChain, boundaryMap_basisChain, map_sum,
    coboundaryChain_apply_coeff]
  exact Finset.sum_congr rfl fun W _ ↦ (cochainEquivChain_apply_eval φ W).symm

/-- When $(q + 1) 1_K = 0$, $d_{j+1}^X \circ d_j^X = 0$. -/
theorem coboundaryChain_comp_coboundaryChain [CommRing K] (hq : (Nat.card Fq : K) + 1 = 0)
    (j : ℕ) (x : Chain Fq K X j) :
    coboundaryChain (j + 1) (coboundaryChain j x) = 0 := by
  obtain ⟨φ, rfl⟩ := (cochainEquivChain Fq K X j).surjective x
  rw [← cochainEquivChain_coboundary, ← cochainEquivChain_coboundary,
    coboundary_comp_coboundary hq, map_zero]

end ChainCoboundary

section FunctorialityNoFinite

variable {Fq K X : Type*} [Field Fq] [AddCommGroup X] [Module Fq X]

private def pullbackOfLe {M : Submodule Fq X} {d : ℕ} (W : Grassmannian Fq d X)
    (hWM : W.submodule ≤ M) : Grassmannian Fq d M :=
  ⟨W.submodule.comap M.subtype,
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hWM).symm,
    (Submodule.comapSubtypeEquivOfLe hWM).finrank_eq.trans W.finrank_submodule⟩

private lemma pullbackOfLe_map {M : Submodule Fq X} {d : ℕ} (W : Grassmannian Fq d X)
    (hWM : W.submodule ≤ M) :
    (pullbackOfLe W hWM).map M.subtype M.injective_subtype = W := by
  ext1; rw [Grassmannian.map_submodule]
  exact (Submodule.map_comap_subtype M W.submodule).trans (inf_of_le_right hWM)

/-- Coordinate inclusion $C_d(M; K) \hookrightarrow C_d(X; K)$ induced by a submodule
$M \le X$. -/
noncomputable def subspaceChainIncl [CommRing K] (M : Submodule Fq X) (d : ℕ) :
    Chain Fq K M d →ₗ[K] Chain Fq K X d :=
  Finsupp.lmapDomain K K (Grassmannian.map M.subtype M.injective_subtype)

/-- Application of `subspaceChainIncl` unfolds to `Finsupp.mapDomain`. -/
theorem subspaceChainIncl_apply [CommRing K] (M : Submodule Fq X) {d : ℕ}
    (x : Chain Fq K M d) :
    (subspaceChainIncl M d x : Chain Fq K X d) =
      x.mapDomain (Grassmannian.map M.subtype M.injective_subtype) := rfl

/-- Evaluation of `subspaceChainIncl` on a basis chain $[U]$. -/
@[simp]
theorem subspaceChainIncl_basisChain [CommRing K] (M : Submodule Fq X) {d : ℕ}
    (U : Grassmannian Fq d M) :
    (subspaceChainIncl M d (basisChain U) : Chain Fq K X d) =
      basisChain (U.map M.subtype M.injective_subtype) := by
  rw [subspaceChainIncl_apply, basisChain_def, Finsupp.mapDomain_single, basisChain_def]

/-- `subspaceChainIncl M d` is injective. -/
theorem subspaceChainIncl_injective [CommRing K] (M : Submodule Fq X) (d : ℕ) :
    Function.Injective (subspaceChainIncl (K := K) M d) :=
  Finsupp.mapDomain_injective (Grassmannian.map_injective M.subtype M.injective_subtype)

/-- Support of `subspaceChainIncl M d x` is the image of `x.support` under `Grassmannian.map`. -/
theorem subspaceChainIncl_support [CommRing K] (M : Submodule Fq X) {d : ℕ}
    (x : Chain Fq K M d) :
    (subspaceChainIncl M d x).support =
      x.support.map ⟨Grassmannian.map M.subtype M.injective_subtype,
        Grassmannian.map_injective M.subtype M.injective_subtype⟩ :=
  Finsupp.support_mapDomain_embedding
    ⟨Grassmannian.map M.subtype M.injective_subtype,
      Grassmannian.map_injective M.subtype M.injective_subtype⟩ x

/-- `subspaceChainIncl` preserves support cardinality. -/
@[simp]
theorem subspaceChainIncl_support_card [CommRing K] (M : Submodule Fq X) {d : ℕ}
    (x : Chain Fq K M d) :
    (subspaceChainIncl M d x).support.card = x.support.card := by
  rw [subspaceChainIncl_support, Finset.card_map]

/-- Characterization of the image of `subspaceChainIncl M d` as chains supported inside $M$. -/
theorem mem_range_subspaceChainIncl_iff [CommRing K] {M : Submodule Fq X} {d : ℕ}
    {x : Chain Fq K X d} :
    x ∈ LinearMap.range (subspaceChainIncl M d) ↔ ∀ Y ∈ x.support, Y.submodule ≤ M := by
  constructor
  · rintro ⟨y, rfl⟩ Y hY
    rw [subspaceChainIncl_support, Finset.mem_map] at hY
    obtain ⟨U, _, rfl⟩ := hY
    change (U.map M.subtype M.injective_subtype).submodule ≤ M
    rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le M U.submodule
  · intro hsupp
    classical
    refine ⟨∑ Y ∈ x.support.attach,
        x Y.1 • basisChain (pullbackOfLe Y.1 (hsupp Y.1 Y.2)), ?_⟩
    rw [map_sum]; simp only [map_smul, subspaceChainIncl_basisChain]
    conv_rhs => rw [chain_eq_sum_basisChain x]
    rw [← Finset.sum_attach (s := x.support)
      (f := fun Y ↦ x Y • (basisChain Y : Chain Fq K X d))]
    exact Finset.sum_congr rfl fun Y _ ↦ by rw [pullbackOfLe_map Y.1 (hsupp Y.1 Y.2)]

/-- Linear equivalence $C_d(X; K) \simeq C_d(Y; K)$ induced by a linear equivalence
$e : X \simeq_{\mathbb{F}_q} Y$. -/
noncomputable def chainMapEquiv [CommRing K] {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) (d : ℕ) : Chain Fq K X d ≃ₗ[K] Chain Fq K Y d :=
  Finsupp.mapDomain.linearEquiv K K (Grassmannian.mapEquiv e)

/-- Application of `chainMapEquiv` unfolds to `Finsupp.mapDomain`. -/
theorem chainMapEquiv_apply [CommRing K] {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) {d : ℕ} (x : Chain Fq K X d) :
    (chainMapEquiv e d x : Chain Fq K Y d) = x.mapDomain (Grassmannian.mapEquiv e) := rfl

/-- Evaluation of `chainMapEquiv` on a basis chain `[U]`. -/
@[simp]
theorem chainMapEquiv_basisChain [CommRing K] {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) {d : ℕ} (U : Grassmannian Fq d X) :
    (chainMapEquiv e d (basisChain U) : Chain Fq K Y d) =
      basisChain (Grassmannian.mapEquiv e U) := by
  rw [chainMapEquiv_apply, basisChain_def, Finsupp.mapDomain_single, basisChain_def]

/-- Support of `chainMapEquiv e d x` is the image of `x.support` under `Grassmannian.mapEquiv e`. -/
theorem chainMapEquiv_support [CommRing K] {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) {d : ℕ} (x : Chain Fq K X d) :
    (chainMapEquiv e d x).support =
      x.support.map (Grassmannian.mapEquiv e).toEmbedding :=
  Finsupp.support_mapDomain_embedding (Grassmannian.mapEquiv e).toEmbedding x

/-- `chainMapEquiv` preserves support cardinality. -/
@[simp]
theorem chainMapEquiv_support_card [CommRing K] {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) {d : ℕ} (x : Chain Fq K X d) :
    (chainMapEquiv e d x).support.card = x.support.card := by
  rw [chainMapEquiv_support, Finset.card_map]

private lemma mapEquiv_submodule_le_iff {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    (e : X ≃ₗ[Fq] Y) {j k : ℕ} (U : Grassmannian Fq j X) (V : Grassmannian Fq k X) :
    (Grassmannian.mapEquiv e U).submodule ≤ (Grassmannian.mapEquiv e V).submodule ↔
      U.submodule ≤ V.submodule := by
  rw [Grassmannian.mapEquiv_submodule, Grassmannian.mapEquiv_submodule]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_mono h⟩
  have hcom := Submodule.comap_mono (f := e.toLinearMap) h
  rwa [Submodule.comap_map_eq_of_injective e.injective,
    Submodule.comap_map_eq_of_injective e.injective] at hcom

end FunctorialityNoFinite

section FunctorialityFinite

variable {Fq K X : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

/-- `subspaceChainIncl` commutes with the boundary operator $\partial_d$. -/
theorem boundaryMap_subspaceChainIncl (M : Submodule Fq X) (d : ℕ) (x : Chain Fq K M d) :
    boundaryMap d (subspaceChainIncl M d x) = subspaceChainIncl M (d - 1) (boundaryMap d x) := by
  cases d with
  | zero => simp
  | succ k =>
    suffices hbasis : ∀ U : Grassmannian Fq (k + 1) M,
        boundaryMap (k + 1) (subspaceChainIncl M (k + 1) (basisChain U)) =
          subspaceChainIncl M k (boundaryMap (k + 1) (basisChain U)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul]; exact congrArg (x U • ·) (hbasis U)
    intro U
    rw [subspaceChainIncl_basisChain, boundaryMap_basisChain, boundaryMap_basisChain, map_sum]
    simp only [subspaceChainIncl_basisChain]
    symm
    refine Finset.sum_bij (fun W' _ ↦ W'.map M.subtype M.injective_subtype)
      (fun W' hW' ↦ ?_) (fun _ _ _ _ h ↦ Grassmannian.map_injective _ _ h)
      (fun W hW ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_subFinset, Grassmannian.map_submodule, Grassmannian.map_submodule]
      exact Submodule.map_mono (mem_subFinset.mp hW')
    · rw [mem_subFinset, Grassmannian.map_submodule] at hW
      have hWM : W.submodule ≤ M := hW.trans (Submodule.map_subtype_le M U.submodule)
      refine ⟨pullbackOfLe W hWM, ?_, pullbackOfLe_map W hWM⟩
      rw [mem_subFinset]
      have hcom := Submodule.comap_mono (f := M.subtype) hW
      rwa [Submodule.comap_map_eq_of_injective M.injective_subtype] at hcom

/-- `subspaceChainIncl` sends cycles of $M$ to cycles of $X$ (and reflects cyclehood). -/
theorem subspaceChainIncl_mem_cycles_iff {M : Submodule Fq X} {d : ℕ} (x : Chain Fq K M d) :
    subspaceChainIncl M d x ∈ cycles Fq K X d ↔ x ∈ cycles Fq K M d := by
  rw [mem_cycles_iff, mem_cycles_iff, boundaryMap_subspaceChainIncl,
    map_eq_zero_iff _ (subspaceChainIncl_injective M (d - 1))]

/-- `subspaceChainIncl` sends boundaries of $M$ to boundaries of $X$. -/
theorem subspaceChainIncl_mem_boundaries {M : Submodule Fq X} {d : ℕ} {x : Chain Fq K M d}
    (hx : x ∈ boundaries Fq K M d) : subspaceChainIncl M d x ∈ boundaries Fq K X d := by
  obtain ⟨y, rfl⟩ := mem_boundaries_iff.mp hx
  exact mem_boundaries_iff.mpr
    ⟨subspaceChainIncl M (d + 1) y, boundaryMap_subspaceChainIncl M (d + 1) y⟩

/-- `subspaceChainIncl` intertwines `coboundaryChain` on $M$ with `restrictedCoboundary M` on
$X$. -/
theorem restrictedCoboundary_subspaceChainIncl (M : Submodule Fq X) (j : ℕ) (x : Chain Fq K M j) :
    restrictedCoboundary M j (subspaceChainIncl M j x) =
      subspaceChainIncl M (j + 1) (coboundaryChain j x) := by
  suffices hbasis : ∀ U : Grassmannian Fq j M,
      restrictedCoboundary M j (subspaceChainIncl M j (basisChain U)) =
        subspaceChainIncl M (j + 1) (coboundaryChain j (basisChain U)) by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by rw [map_smul, map_smul, map_smul, map_smul, hbasis U]
  intro U
  rw [subspaceChainIncl_basisChain, restrictedCoboundary_basisChain,
    coboundaryChain_basisChain, map_sum]
  simp only [subspaceChainIncl_basisChain]
  symm
  refine Finset.sum_bij (fun Y' _ ↦ Y'.map M.subtype M.injective_subtype)
    (fun Y' hY' ↦ ?_) (fun _ _ _ _ h ↦ Grassmannian.map_injective _ _ h)
    (fun Y hY ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_intervalFinset, Grassmannian.map_submodule, Grassmannian.map_submodule]
    exact ⟨Submodule.map_mono (mem_supFinset.mp hY'), Submodule.map_subtype_le M Y'.submodule⟩
  · rw [mem_intervalFinset, Grassmannian.map_submodule] at hY
    refine ⟨pullbackOfLe Y hY.2, ?_, pullbackOfLe_map Y hY.2⟩
    rw [mem_supFinset]
    have hcom := Submodule.comap_mono (f := M.subtype) hY.1
    rwa [Submodule.comap_map_eq_of_injective M.injective_subtype] at hcom

/-- `chainMapEquiv` commutes with the boundary operator $\partial_d$. -/
theorem chainMapEquiv_boundaryMap {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    [FiniteDimensional Fq Y] (e : X ≃ₗ[Fq] Y) (d : ℕ) (x : Chain Fq K X d) :
    boundaryMap d (chainMapEquiv e d x) = chainMapEquiv e (d - 1) (boundaryMap d x) := by
  cases d with
  | zero => simp
  | succ k =>
    suffices hbasis : ∀ U : Grassmannian Fq (k + 1) X,
        boundaryMap (k + 1) (chainMapEquiv e (k + 1) (basisChain U)) =
          chainMapEquiv e k (boundaryMap (k + 1) (basisChain U)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul]; exact congrArg (x U • ·) (hbasis U)
    intro U
    rw [chainMapEquiv_basisChain, boundaryMap_basisChain, boundaryMap_basisChain, map_sum]
    simp only [chainMapEquiv_basisChain]
    symm
    refine Finset.sum_bij (fun W _ ↦ Grassmannian.mapEquiv e W) (fun W hW ↦ ?_)
      (fun _ _ _ _ h ↦ (Grassmannian.mapEquiv e).injective h) (fun W' hW' ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [mem_subFinset, mapEquiv_submodule_le_iff]; exact mem_subFinset.mp hW
    · refine ⟨(Grassmannian.mapEquiv e).symm W', ?_, Equiv.apply_symm_apply _ _⟩
      rw [mem_subFinset, ← mapEquiv_submodule_le_iff e, Equiv.apply_symm_apply]
      exact mem_subFinset.mp hW'

/-- `chainMapEquiv` commutes with the chain coboundary operator $d_j^X$. -/
theorem chainMapEquiv_coboundaryChain {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    [FiniteDimensional Fq Y] (e : X ≃ₗ[Fq] Y) (j : ℕ) (x : Chain Fq K X j) :
    coboundaryChain j (chainMapEquiv e j x) = chainMapEquiv e (j + 1) (coboundaryChain j x) := by
  suffices hbasis : ∀ U : Grassmannian Fq j X,
      coboundaryChain j (chainMapEquiv e j (basisChain U)) =
        chainMapEquiv e (j + 1) (coboundaryChain j (basisChain U)) by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by rw [map_smul, map_smul, map_smul, map_smul, hbasis U]
  intro U
  rw [chainMapEquiv_basisChain, coboundaryChain_basisChain, coboundaryChain_basisChain, map_sum]
  simp only [chainMapEquiv_basisChain]
  symm
  refine Finset.sum_bij (fun W _ ↦ Grassmannian.mapEquiv e W) (fun W hW ↦ ?_)
    (fun _ _ _ _ h ↦ (Grassmannian.mapEquiv e).injective h) (fun W' hW' ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_supFinset, mapEquiv_submodule_le_iff]; exact mem_supFinset.mp hW
  · refine ⟨(Grassmannian.mapEquiv e).symm W', ?_, Equiv.apply_symm_apply _ _⟩
    rw [mem_supFinset, ← mapEquiv_submodule_le_iff e, Equiv.apply_symm_apply]
    exact mem_supFinset.mp hW'

/-- `chainMapEquiv` preserves and reflects membership in `cycles`. -/
theorem chainMapEquiv_mem_cycles_iff {Y : Type*} [AddCommGroup Y] [Module Fq Y]
    [FiniteDimensional Fq Y] (e : X ≃ₗ[Fq] Y) {d : ℕ} (x : Chain Fq K X d) :
    chainMapEquiv e d x ∈ cycles Fq K Y d ↔ x ∈ cycles Fq K X d := by
  rw [mem_cycles_iff, mem_cycles_iff, chainMapEquiv_boundaryMap,
    map_eq_zero_iff _ (chainMapEquiv e (d - 1)).injective]

end FunctorialityFinite

/-! ### 6. Cycle Girth, Coboundary Distance, and Coboundary Expansion -/

section GirthDistanceAndExpansion

variable {Fq K X : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup X] [Module Fq X]
  [FiniteDimensional Fq X]

variable (Fq K X) in
/-- The cycle girth $\gamma_d(X; K) = \min \{|\mathrm{supp}(\alpha)| : 0 \ne \alpha \in Z_d(X; K)\}$
(taking the natural-number infimum, which is $0$ when there are no nonzero $d$-cycles). -/
noncomputable def cycleGirth (d : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d ∧ α.support.card = m}

/-- Lower bound criterion for `cycleGirth`: if a nonzero $d$-cycle exists and every nonzero
$d$-cycle has support size at least $m$, then $m \le \gamma_d(X; K)$. -/
theorem le_cycleGirth {d m : ℕ}
    (hne : ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d)
    (hm : ∀ α : Chain Fq K X d, α ≠ 0 → α ∈ cycles Fq K X d → m ≤ α.support.card) :
    m ≤ cycleGirth Fq K X d := by
  obtain ⟨α₀, h0, hcyc⟩ := hne
  have hne' : {m : ℕ | ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d ∧
      α.support.card = m}.Nonempty := ⟨α₀.support.card, α₀, h0, hcyc, rfl⟩
  refine le_csInf hne' ?_
  rintro b ⟨α, hα0, hαcyc, rfl⟩
  exact hm α hα0 hαcyc

/-- Upper bound for `cycleGirth`: every nonzero $d$-cycle $\alpha$ satisfies
$\gamma_d(X; K) \le |\mathrm{supp}(\alpha)|$. -/
theorem cycleGirth_le {d : ℕ} {α : Chain Fq K X d} (h0 : α ≠ 0) (hcyc : α ∈ cycles Fq K X d) :
    cycleGirth Fq K X d ≤ α.support.card := Nat.sInf_le ⟨α, h0, hcyc, rfl⟩

/-- Attainment of `cycleGirth`: whenever a nonzero $d$-cycle exists, there exists a nonzero
$d$-cycle achieving support size $\gamma_d(X; K)$. -/
theorem exists_cycle_support_card_eq_cycleGirth {d : ℕ}
    (hne : ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d) :
    ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d ∧
      α.support.card = cycleGirth Fq K X d := by
  obtain ⟨α₀, h0, hcyc⟩ := hne
  have hne' : {m : ℕ | ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d ∧
      α.support.card = m}.Nonempty := ⟨α₀.support.card, α₀, h0, hcyc, rfl⟩
  exact Nat.sInf_mem hne'

/-- Whenever a nonzero $d$-cycle exists, $\gamma_d(X; K) > 0$. -/
theorem cycleGirth_pos {d : ℕ} (hne : ∃ α : Chain Fq K X d, α ≠ 0 ∧ α ∈ cycles Fq K X d) :
    0 < cycleGirth Fq K X d := by
  obtain ⟨α, h0, _, hcard⟩ := exists_cycle_support_card_eq_cycleGirth hne
  rw [← hcard, Finset.card_pos]
  exact Finsupp.support_nonempty_iff.mpr h0

/-- Invariance of `cycleGirth` under $\mathbb{F}_q$-linear equivalences $e : X \simeq Y$. -/
theorem cycleGirth_congr {Y : Type*} [AddCommGroup Y] [Module Fq Y] [FiniteDimensional Fq Y]
    (e : X ≃ₗ[Fq] Y) (d : ℕ) : cycleGirth Fq K X d = cycleGirth Fq K Y d := by
  rw [cycleGirth, cycleGirth]
  congr 1; ext m; constructor
  · rintro ⟨α, h0, hcyc, rfl⟩
    refine ⟨chainMapEquiv e d α, ?_, (chainMapEquiv_mem_cycles_iff e α).mpr hcyc,
      chainMapEquiv_support_card e α⟩
    intro heq; exact h0 ((chainMapEquiv e d).injective (heq.trans (map_zero _).symm))
  · rintro ⟨β, h0, hcyc, rfl⟩
    refine ⟨(chainMapEquiv e d).symm β, ?_, ?_, ?_⟩
    · intro heq; exact h0 ((chainMapEquiv e d).symm.injective (heq.trans (map_zero _).symm))
    · rw [← chainMapEquiv_mem_cycles_iff e, LinearEquiv.apply_symm_apply]; exact hcyc
    · conv_rhs => rw [← (chainMapEquiv e d).apply_symm_apply β]
      exact (chainMapEquiv_support_card e ((chainMapEquiv e d).symm β)).symm

variable (Fq K X) in
/-- Distance from a $j$-cochain $\alpha$ to the coboundary subspace $B^j(X; K)$:
$\mathrm{dist}(\alpha, B^j(X; K)) = \min_{\gamma \in B^j(X; K)} |\alpha - \gamma|$. -/
noncomputable def coboundaryDist (j : ℕ) (α : Cochain Fq K X j) : ℕ :=
  sInf {m : ℕ | ∃ γ ∈ coboundaries Fq K X j, cochainSupportSize (α - γ) = m}

/-- Upper bound on `coboundaryDist`: $\mathrm{dist}(\alpha, B^j) \le |\alpha - \gamma|$ for every
$\gamma \in B^j(X; K)$. -/
theorem coboundaryDist_le {j : ℕ} (α : Cochain Fq K X j) {γ : Cochain Fq K X j}
    (hγ : γ ∈ coboundaries Fq K X j) :
    coboundaryDist Fq K X j α ≤ cochainSupportSize (α - γ) := Nat.sInf_le ⟨γ, hγ, rfl⟩

/-- Every cochain satisfies $\mathrm{dist}(\alpha, B^j) \le |\alpha|$. -/
theorem coboundaryDist_le_cochainSupportSize {j : ℕ} (α : Cochain Fq K X j) :
    coboundaryDist Fq K X j α ≤ cochainSupportSize α := by
  simpa using coboundaryDist_le α (Submodule.zero_mem (coboundaries Fq K X j))

/-- Lower bound criterion for `coboundaryDist`. -/
theorem le_coboundaryDist {j m : ℕ} {α : Cochain Fq K X j}
    (hm : ∀ γ ∈ coboundaries Fq K X j, m ≤ cochainSupportSize (α - γ)) :
    m ≤ coboundaryDist Fq K X j α := by
  have hne : {m : ℕ | ∃ γ ∈ coboundaries Fq K X j, cochainSupportSize (α - γ) = m}.Nonempty :=
    ⟨cochainSupportSize (α - 0), 0, Submodule.zero_mem _, rfl⟩
  refine le_csInf hne ?_
  rintro n ⟨γ, hγ, rfl⟩; exact hm γ hγ

/-- Attainment of `coboundaryDist`: there exists $\gamma \in B^j(X; K)$ realizing
$|\alpha - \gamma| = \mathrm{dist}(\alpha, B^j(X; K))$. -/
theorem exists_coboundaryDist_eq {j : ℕ} (α : Cochain Fq K X j) :
    ∃ γ ∈ coboundaries Fq K X j, cochainSupportSize (α - γ) = coboundaryDist Fq K X j α := by
  have hne : {m : ℕ | ∃ γ ∈ coboundaries Fq K X j, cochainSupportSize (α - γ) = m}.Nonempty :=
    ⟨cochainSupportSize (α - 0), 0, Submodule.zero_mem _, rfl⟩
  exact Nat.sInf_mem hne

/-- `coboundaryDist Fq K X j α = 0` if and only if $\alpha \in B^j(X; K)$. -/
@[simp]
theorem coboundaryDist_eq_zero_iff {j : ℕ} {α : Cochain Fq K X j} :
    coboundaryDist Fq K X j α = 0 ↔ α ∈ coboundaries Fq K X j := by
  constructor
  · intro h; obtain ⟨γ, hγ, hcard⟩ := exists_coboundaryDist_eq α
    rw [h, cochainSupportSize_eq_zero_iff, sub_eq_zero] at hcard; rwa [hcard]
  · intro hα
    have hle := coboundaryDist_le α hα
    rw [sub_self, cochainSupportSize_eq_zero_iff.mpr rfl] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- If $\alpha \notin B^j(X; K)$, then $\mathrm{dist}(\alpha, B^j(X; K)) > 0$. -/
theorem coboundaryDist_pos_of_notMem {j : ℕ} {α : Cochain Fq K X j}
    (hα : α ∉ coboundaries Fq K X j) : 0 < coboundaryDist Fq K X j α :=
  Nat.pos_of_ne_zero fun h ↦ hα (coboundaryDist_eq_zero_iff.mp h)

/-- Subtracting a coboundary leaves `coboundaryDist` unchanged. -/
theorem coboundaryDist_sub_coboundary {j : ℕ} (α : Cochain Fq K X j) {γ : Cochain Fq K X j}
    (hγ : γ ∈ coboundaries Fq K X j) :
    coboundaryDist Fq K X j (α - γ) = coboundaryDist Fq K X j α := by
  rw [coboundaryDist, coboundaryDist]; congr 1; ext m; constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨γ + δ, (coboundaries Fq K X j).add_mem hγ hδ, by rw [sub_add_eq_sub_sub]⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ - γ, (coboundaries Fq K X j).sub_mem hδ hγ, by rw [sub_sub_sub_cancel_right]⟩

/-- Adding a coboundary leaves `coboundaryDist` unchanged. -/
theorem coboundaryDist_add_coboundary {j : ℕ} (α : Cochain Fq K X j) {γ : Cochain Fq K X j}
    (hγ : γ ∈ coboundaries Fq K X j) :
    coboundaryDist Fq K X j (α + γ) = coboundaryDist Fq K X j α := by
  simpa using coboundaryDist_sub_coboundary α ((coboundaries Fq K X j).neg_mem hγ)

variable (Fq K X) in
/-- The $j$-dimensional coboundary expansion constant
$h_{j,n} = \inf_{\alpha \in C^j(X; K) \setminus B^j(X; K)}
|d_j \alpha| / \mathrm{dist}(\alpha, B^j(X; K))$. -/
noncomputable def coboundaryExpansion (j : ℕ) : ℝ :=
  sInf ((fun α : Cochain Fq K X j ↦
      (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ)) ''
    {α : Cochain Fq K X j | α ∉ coboundaries Fq K X j})

/-- Coboundary expansion is always nonnegative: $0 \le h_{j, n}$. -/
theorem coboundaryExpansion_nonneg (j : ℕ) : 0 ≤ coboundaryExpansion Fq K X j := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨α, _, rfl⟩; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound for `coboundaryExpansion`: for any $\alpha \notin B^j(X; K)$,
$h_{j, n} \le |d_j \alpha| / \mathrm{dist}(\alpha, B^j(X; K))$. -/
theorem coboundaryExpansion_le {j : ℕ} {α : Cochain Fq K X j}
    (hα : α ∉ coboundaries Fq K X j) :
    coboundaryExpansion Fq K X j ≤
      (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ) := by
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, rfl⟩
  rintro _ ⟨β, _, rfl⟩; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Non-emptiness of $C^j(X; K) \setminus B^j(X; K)$ whenever $K$ is nontrivial,
$(q + 1) 1_K = 0$, and $j < \dim X$. -/
theorem exists_notMem_coboundaries [Nontrivial K] {j : ℕ}
    (hj : j < Module.finrank Fq X) (hq : (Nat.card Fq : K) + 1 = 0) :
    ∃ α : Cochain Fq K X j, α ∉ coboundaries Fq K X j := by
  cases j with
  | zero =>
    refine ⟨coordCochain (Grassmannian.defaultZero Fq X), ?_⟩
    rw [coboundaries_zero, Submodule.mem_bot]
    intro h0
    have h1 : coordCochain (K := K) (Grassmannian.defaultZero Fq X)
        (basisChain (Grassmannian.defaultZero Fq X)) = 0 := by rw [h0]; rfl
    simp at h1
  | succ k =>
    have hk2 : k + 2 ≤ Module.finrank Fq X := hj
    obtain ⟨Ysub, -, hYdim⟩ :=
      Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq X) (h := k + 2)
        (by rw [finrank_top]; exact hk2)
    let Y : Grassmannian Fq (k + 2) X := ⟨Ysub, inferInstance, hYdim⟩
    obtain ⟨Usub, hUY, hUdim⟩ :=
      Submodule.exists_le_and_finrank_eq Y.submodule (h := k + 1)
        (by rw [Y.finrank_submodule]; exact Nat.le_succ _)
    let U : Grassmannian Fq (k + 1) X := ⟨Usub, inferInstance, hUdim⟩
    refine ⟨coordCochain U, fun hmem ↦ ?_⟩
    have hcocyc : coboundary (k + 1) (coordCochain (K := K) U) = 0 :=
      (mem_cocycles_iff).mp (coboundaries_le_cocycles hq (k + 1) hmem)
    have heval : coboundary (k + 1) (coordCochain (K := K) U) (basisChain Y) = 1 := by
      rw [coboundary_basisChain, boundaryMap_basisChain, map_sum]
      classical
      have hUin : U ∈ subFinset Y.submodule (k + 1) := mem_subFinset.mpr hUY
      simp [coordCochain_apply, basisChain_apply, hUin]
    rw [hcocyc, LinearMap.zero_apply] at heval
    exact zero_ne_one heval

/-- Finiteness of the set of expansion ratios appearing in `coboundaryExpansion`. -/
theorem finite_coboundaryRatio_image (j : ℕ) :
    ((fun α : Cochain Fq K X j ↦
        (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ)) ''
      {α : Cochain Fq K X j | α ∉ coboundaries Fq K X j}).Finite := by
  let N₁ := (univGrFinset Fq X (j + 1)).card
  let N₂ := (univGrFinset Fq X j).card
  let f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ := fun p ↦ (p.1.1 : ℝ) / (p.2.1 : ℝ)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨α, _, rfl⟩
  have h1 : cochainSupportSize (coboundary j α) ≤ N₁ :=
    Finset.card_le_card fun W _ ↦ mem_univGrFinset W
  have h2 : coboundaryDist Fq K X j α ≤ N₂ :=
    (coboundaryDist_le_cochainSupportSize α).trans
      (Finset.card_le_card fun U _ ↦ mem_univGrFinset U)
  exact ⟨(⟨cochainSupportSize (coboundary j α), Nat.lt_succ_of_le h1⟩,
    ⟨coboundaryDist Fq K X j α, Nat.lt_succ_of_le h2⟩), rfl⟩

/-- Lower bound criterion for `coboundaryExpansion`: if $K$ is nontrivial, $(q + 1) 1_K = 0$,
$j < \dim X$, and every $\alpha \notin B^j(X; K)$ has ratio at least $r$, then $r \le h_{j, n}$. -/
theorem le_coboundaryExpansion [Nontrivial K] {j : ℕ} {r : ℝ}
    (hj : j < Module.finrank Fq X) (hq : (Nat.card Fq : K) + 1 = 0)
    (hr : ∀ α : Cochain Fq K X j, α ∉ coboundaries Fq K X j →
      r ≤ (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ)) :
    r ≤ coboundaryExpansion Fq K X j := by
  obtain ⟨α₀, hα₀⟩ := exists_notMem_coboundaries (Fq := Fq) (K := K) (X := X) hj hq
  refine le_csInf ⟨_, α₀, hα₀, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩; exact hr α hα

/-- Attainment of `coboundaryExpansion`: when $K$ is nontrivial, $(q + 1) 1_K = 0$, and
$j < \dim X$, some $\alpha \notin B^j(X; K)$ attains the infimum $h_{j, n}$. -/
theorem exists_coboundaryExpansion_eq [Nontrivial K] {j : ℕ}
    (hj : j < Module.finrank Fq X) (hq : (Nat.card Fq : K) + 1 = 0) :
    ∃ α : Cochain Fq K X j, α ∉ coboundaries Fq K X j ∧
      (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ) =
        coboundaryExpansion Fq K X j := by
  obtain ⟨α₀, hα₀⟩ := exists_notMem_coboundaries (Fq := Fq) (K := K) (X := X) hj hq
  have hne : ((fun α : Cochain Fq K X j ↦
      (cochainSupportSize (coboundary j α) : ℝ) / (coboundaryDist Fq K X j α : ℝ)) ''
      {α : Cochain Fq K X j | α ∉ coboundaries Fq K X j}).Nonempty := ⟨_, α₀, hα₀, rfl⟩
  have hmem := hne.csInf_mem (finite_coboundaryRatio_image (Fq := Fq) (K := K) (X := X) j)
  obtain ⟨α, hα, hratio⟩ := hmem
  exact ⟨α, hα, hratio⟩

/-- Linearized expansion inequality valid for every $j$-cochain $\alpha$:
$h_{j, n} \cdot \mathrm{dist}(\alpha, B^j(X; K)) \le |d_j \alpha|$. -/
theorem coboundaryExpansion_mul_coboundaryDist_le {j : ℕ} (α : Cochain Fq K X j) :
    coboundaryExpansion Fq K X j * (coboundaryDist Fq K X j α : ℝ) ≤
      (cochainSupportSize (coboundary j α) : ℝ) := by
  by_cases hα : α ∈ coboundaries Fq K X j
  · rw [coboundaryDist_eq_zero_iff.mpr hα, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hpos : (0 : ℝ) < (coboundaryDist Fq K X j α : ℝ) :=
      Nat.cast_pos.mpr (coboundaryDist_pos_of_notMem hα)
    exact (le_div_iff₀ hpos).mp (coboundaryExpansion_le hα)

end GirthDistanceAndExpansion

end Papers.arxiv_2608_07683

end
