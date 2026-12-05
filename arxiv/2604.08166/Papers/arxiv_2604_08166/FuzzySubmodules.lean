module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2604_08166.FuzzyFoundations
public import Papers.arxiv_2604_08166.PIDStructure

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases

/-!
# Modules and $L$-Fuzzy Submodules

This module formalizes $L$-fuzzy submodules, generated $L$-fuzzy submodules, homomorphisms,
quotients, and Betti-rank / invariant-factor cut distinguishability from Javier Perera-Lago,
Alvaro Torras-Casas, and Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology*
(`arXiv:2604.08166v1`), Section 4, under standard Lean axioms (building on the PID structure
theorem and `pidBettiNumber` in `Papers.arxiv_2604_08166.PIDStructure`).

## Main declarations

- `IsLFuzzySubmodule`, `LFuzzySubmodule`, `LFuzzySubmodule.ofSubmodule`,
  `LFuzzySubmodule.cutSubmodule`, `LFuzzySubmodule.cutSubmoduleFunctor`,
  `LFuzzySubmodule.coreSubmodule`, `axesFuzzySubspace`, `LFuzzySubmodule.supportSubmodule`.
- `crispSpan_eq_sInf`, `LFuzzySubmodule.span`, `LFuzzySubmodule.span_apply`,
  `LFuzzySubmodule.span_iSup_fuzzySingleton_sum`, `LFuzzySubmodule.span_iSup_fuzzySingleton_apply`,
  `LFuzzySubmodule.span_iSup_fuzzySingleton_basis_apply`.
- `LFuzzyLinearMap`, `LFuzzyLinearEquiv`, `LFuzzySubmodule.map`, `LFuzzySubmodule.comap`,
  `LFuzzyLinearEquiv.cutSubmoduleEquiv`, `LFuzzySubmodule.supportSpan`, `LFuzzyQuotientCarrier`,
  `LFuzzySubmodule.quotient`, `LFuzzySubmodule.quotient_mk_apply`,
  `LFuzzySubmodule.quotientEquivOfSupportSpanEq`, `LFuzzySubmodule.quotientOfSupportSpanEq`,
  `LFuzzySubmodule.quotientEquivOfEq`.
- `pidBettiNumber_le_of_injective`, `pidBettiNumber_mono`, `submoduleBettiRankFunctor`,
  `LFuzzySubmodule.rankCutFunctor`, `LFuzzySubmodule.rankCutFunctor_eq_of_equiv`,
  `isEmpty_lFuzzyLinearEquiv_of_ne_pidBettiNumber`,
  `isEmpty_lFuzzyLinearEquiv_of_ne_invariantFactors`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):
- `\label{sec:lfuzzysubmodules}`,
  `\label{def:fuzzy_submodule}` (lines 327–366): `IsLFuzzySubmodule`, `isLFuzzySubmodule_iff`,
  `smul_ge_iff_eq_of_divisionRing`, `isLFuzzySubmodule_iff_of_field`, `LFuzzySubmodule`,
  `LFuzzySubmodule.map_smul_of_ne_zero`, `LFuzzySubmodule.ofSubmodule`.
- `\label{prop:submodules_properties}` (lines 368–390): `isLFuzzySubmodule_sInf`,
  `isLFuzzySubmodule_iInf`, `LFuzzySubmodule.instCompleteLattice`, `LFuzzySubmodule.cutSubmodule`,
  `LFuzzySubmodule.cutSubmodule_sSup`, `LFuzzySubmodule.cutSubmoduleFunctor`,
  `LFuzzySubmodule.cutFunctor_eq_comp_submoduleToSetFunctor`.
- `\label{rem:supportcorelevelset}`, `\label{prop:meet-prime}` (lines 391–416):
  `LFuzzySubmodule.coreSubmodule`, `not_infPrime_bot_bool_prod_bool`, `axesFuzzySubspace`,
  `fuzzySupport_axesFuzzySubspace`, `not_exists_submodule_eq_fuzzySupport_axesFuzzySubspace`,
  `LFuzzySubmodule.supportSubmodule`.
- `\label{def:generated}`,
  `\label{cor:singletons_generating}` (lines 419–487): `crispSpan_eq_sInf`,
  `LFuzzySubmodule.span`, `LFuzzySubmodule.span_apply`,
  `LFuzzySubmodule.span_iSup_fuzzySingleton_linearCombination`,
  `LFuzzySubmodule.span_iSup_fuzzySingleton_sum`, `LFuzzySubmodule.span_iSup_fuzzySingleton_apply`,
  `LFuzzySubmodule.span_iSup_fuzzySingleton_basis_apply`.
- `\label{def:homomorphism}`, `\label{def:lfuzzyquotient}` (lines 491–573):
  `LFuzzyLinearMap`, `LFuzzyLinearEquiv`, `LFuzzySubmodule.map`, `LFuzzySubmodule.comap`,
  `LFuzzyLinearEquiv.cutSubmoduleEquiv`, `LFuzzySubmodule.supportSpan`, `LFuzzyQuotientCarrier`,
  `LFuzzySubmodule.quotient`, `LFuzzySubmodule.quotient_mk_apply`,
  `LFuzzySubmodule.quotientEquivOfSupportSpanEq`, `LFuzzySubmodule.quotientOfSupportSpanEq`,
  `LFuzzySubmodule.quotientEquivOfEq`, `pidBettiNumber_le_of_injective`, `pidBettiNumber_mono`,
  `LFuzzySubmodule.rankCutFunctor`, `LFuzzySubmodule.rankCutFunctor_eq_of_equiv`,
  `isEmpty_lFuzzyLinearEquiv_of_cutSubmodule_noniso`,
  `isEmpty_lFuzzyLinearEquiv_of_ne_pidBettiNumber`,
  `isEmpty_lFuzzyLinearEquiv_of_ne_invariantFactors`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_08166

/-! ### $L$-Fuzzy Submodules and Vector-Space Specialization -/

section BasicDefinitions

/-- Predicate characterizing when `μ : FuzzySet.LFuzzySet L M` is an $L$-fuzzy submodule of an
`A`-module `M`: `μ 0 = ⊤`, `μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)`, and `μ m ≤ μ (a • m)`. -/
def IsLFuzzySubmodule (A : Type*) [Semiring A] {M L : Type*} [AddCommMonoid M] [Module A M]
    [CompleteLattice L] (μ : FuzzySet.LFuzzySet L M) : Prop :=
  μ 0 = ⊤ ∧ (∀ m₁ m₂ : M, μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)) ∧ ∀ (a : A) (m : M), μ m ≤ μ (a • m)

lemma isLFuzzySubmodule_def (A : Type*) [Semiring A] {M L : Type*} [AddCommMonoid M] [Module A M]
    [CompleteLattice L] (μ : FuzzySet.LFuzzySet L M) :
    IsLFuzzySubmodule A μ =
      (μ 0 = ⊤ ∧ (∀ m₁ m₂ : M, μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)) ∧
        ∀ (a : A) (m : M), μ m ≤ μ (a • m)) := rfl

@[simp, grind =]
lemma isLFuzzySubmodule_iff {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    [CompleteLattice L] {μ : FuzzySet.LFuzzySet L M} :
    IsLFuzzySubmodule A μ ↔
      μ 0 = ⊤ ∧ (∀ m₁ m₂ : M, μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)) ∧
        ∀ (a : A) (m : M), μ m ≤ μ (a • m) := Iff.rfl

/-- Over a division ring `F`, given `μ 0 = ⊤`, scalar monotonicity `∀ a m, μ m ≤ μ (a • m)` is
equivalent to scalar invariance `∀ a m, a ≠ 0 → μ (a • m) = μ m`. -/
theorem smul_ge_iff_eq_of_divisionRing {F M L : Type*} [DivisionRing F] [AddCommGroup M]
    [Module F M] [CompleteLattice L] {μ : FuzzySet.LFuzzySet L M} (h0 : μ 0 = ⊤) :
    (∀ (a : F) (m : M), μ m ≤ μ (a • m)) ↔ ∀ (a : F) (m : M), a ≠ 0 → μ (a • m) = μ m := by
  refine ⟨fun hsmul a m ha ↦ le_antisymm ?_ (hsmul a m), fun heq a m ↦ ?_⟩
  · simpa [inv_smul_smul₀ ha] using hsmul a⁻¹ (a • m)
  · by_cases ha : a = 0
    · rw [ha, zero_smul, h0]; exact le_top
    · exact (heq a m ha).ge

/-- Over a field `F`, `IsLFuzzySubmodule F μ` is equivalent to `μ 0 = ⊤`, superadditivity, and
scalar invariance `μ (a • m) = μ m` for all `a ≠ 0`. -/
theorem isLFuzzySubmodule_iff_of_field {F M L : Type*} [Field F] [AddCommGroup M] [Module F M]
    [CompleteLattice L] {μ : FuzzySet.LFuzzySet L M} :
    IsLFuzzySubmodule F μ ↔
      μ 0 = ⊤ ∧ (∀ m₁ m₂ : M, μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)) ∧
        ∀ (a : F) (m : M), a ≠ 0 → μ (a • m) = μ m := by
  rw [isLFuzzySubmodule_iff]
  exact ⟨fun ⟨h0, hadd, hsmul⟩ ↦ ⟨h0, hadd, (smul_ge_iff_eq_of_divisionRing h0).mp hsmul⟩,
    fun ⟨h0, hadd, heq⟩ ↦ ⟨h0, hadd, (smul_ge_iff_eq_of_divisionRing h0).mpr heq⟩⟩

/-- Bundled $L$-fuzzy submodule of an `A`-module `M` with truth values in a complete lattice `L`. -/
@[ext]
structure LFuzzySubmodule (A M L : Type*) [Semiring A] [AddCommMonoid M] [Module A M]
    [CompleteLattice L] where
  /-- The underlying $L$-fuzzy subset of `M`. -/
  toLFuzzySet : FuzzySet.LFuzzySet L M
  /-- Membership grade at `0 : M` equals `⊤`. -/
  map_zero' : toLFuzzySet 0 = ⊤
  /-- Superadditivity `μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂)`. -/
  map_add_ge' : ∀ m₁ m₂ : M, toLFuzzySet m₁ ⊓ toLFuzzySet m₂ ≤ toLFuzzySet (m₁ + m₂)
  /-- Scalar monotonicity `μ m ≤ μ (a • m)`. -/
  map_smul_ge' : ∀ (a : A) (m : M), toLFuzzySet m ≤ toLFuzzySet (a • m)

namespace LFuzzySubmodule

section Semiring

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]

instance instCoeFun : CoeFun (LFuzzySubmodule A M L) (fun _ ↦ M → L) where coe μ := μ.toLFuzzySet

@[simp] lemma mk_apply (μ : FuzzySet.LFuzzySet L M) (h0 : μ 0 = ⊤)
    (hadd : ∀ m₁ m₂ : M, μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂))
    (hsmul : ∀ (a : A) (m : M), μ m ≤ μ (a • m)) (m : M) :
    (LFuzzySubmodule.mk μ h0 hadd hsmul : LFuzzySubmodule A M L) m = μ m := rfl

theorem toLFuzzySet_injective :
    Function.Injective (toLFuzzySet : LFuzzySubmodule A M L → FuzzySet.LFuzzySet L M) :=
  fun _ _ h ↦ LFuzzySubmodule.ext h

theorem ext_apply {μ ν : LFuzzySubmodule A M L} (h : ∀ m : M, μ m = ν m) : μ = ν :=
  LFuzzySubmodule.ext (FuzzySet.LFuzzySet.ext (funext h))

theorem isLFuzzySubmodule_toLFuzzySet (μ : LFuzzySubmodule A M L) :
    IsLFuzzySubmodule A μ.toLFuzzySet :=
  ⟨μ.map_zero', μ.map_add_ge', μ.map_smul_ge'⟩

/-- Construct a bundled `LFuzzySubmodule` from a proof of `IsLFuzzySubmodule`. -/
def ofIsLFuzzySubmodule (μ : FuzzySet.LFuzzySet L M) (h : IsLFuzzySubmodule A μ) :
    LFuzzySubmodule A M L where
  toLFuzzySet := μ
  map_zero' := by exact h.1
  map_add_ge' := by exact h.2.1
  map_smul_ge' := by exact h.2.2

@[simp, grind =] lemma ofIsLFuzzySubmodule_apply (μ : FuzzySet.LFuzzySet L M)
    (h : IsLFuzzySubmodule A μ) (m : M) : ofIsLFuzzySubmodule μ h m = μ m := rfl

@[simp, grind =] theorem map_zero (μ : LFuzzySubmodule A M L) : μ 0 = ⊤ := μ.map_zero'

theorem map_add_ge (μ : LFuzzySubmodule A M L) (m₁ m₂ : M) :
    μ m₁ ⊓ μ m₂ ≤ μ (m₁ + m₂) := μ.map_add_ge' m₁ m₂

theorem map_smul_ge (μ : LFuzzySubmodule A M L) (a : A) (m : M) :
    μ m ≤ μ (a • m) := μ.map_smul_ge' a m

/-- Scalar multiplication by any unit `a : A` preserves membership grades. -/
theorem map_smul_of_isUnit (μ : LFuzzySubmodule A M L) {a : A} (ha : IsUnit a) (m : M) :
    μ (a • m) = μ m := by
  obtain ⟨u, rfl⟩ := ha
  exact le_antisymm (by simpa [← mul_smul] using μ.map_smul_ge (↑u⁻¹ : A) ((u : A) • m))
    (μ.map_smul_ge (u : A) m)

/-- Finite-sum meet bound `(⨅ i ∈ s, μ (f i)) ≤ μ (∑ i ∈ s, f i)`. -/
theorem biInf_le_map_sum {ι : Type*} (μ : LFuzzySubmodule A M L) (s : Finset ι) (f : ι → M) :
    (⨅ i ∈ s, μ (f i)) ≤ μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iInf_insert, Finset.sum_insert hi]
    exact (inf_le_inf_left (μ (f i)) ih).trans (μ.map_add_ge (f i) _)

/-- Finite linear-combination meet bound `(⨅ i ∈ s, μ (v i)) ≤ μ (∑ i ∈ s, a i • v i)`. -/
theorem biInf_le_map_sum_smul {ι : Type*} (μ : LFuzzySubmodule A M L) (s : Finset ι)
    (a : ι → A) (v : ι → M) : (⨅ i ∈ s, μ (v i)) ≤ μ (∑ i ∈ s, a i • v i) :=
  (iInf₂_mono fun i _ ↦ μ.map_smul_ge (a i) (v i)).trans (μ.biInf_le_map_sum s (fun i ↦ a i • v i))

/-- `Fin n`-indexed linear-combination meet bound `(⨅ i : Fin n, μ (v i)) ≤ μ (∑ i, a i • v i)`. -/
theorem iInf_le_map_sum_smul (μ : LFuzzySubmodule A M L) {n : ℕ} (a : Fin n → A) (v : Fin n → M) :
    (⨅ i : Fin n, μ (v i)) ≤ μ (∑ i : Fin n, a i • v i) := by
  simpa using μ.biInf_le_map_sum_smul Finset.univ a v

/-- Crisp-indicator $L$-fuzzy submodule `N_⊤` taking value `⊤` on `N` and `⊥` outside `N`. -/
noncomputable def ofSubmodule (N : Submodule A M) : LFuzzySubmodule A M L where
  toLFuzzySet := crispIndicator (N : Set M) ⊤
  map_zero' := by exact crispIndicator_of_mem ⊤ N.zero_mem
  map_add_ge' := by
    intro m₁ m₂
    by_cases h₁ : m₁ ∈ N <;> by_cases h₂ : m₂ ∈ N
    · rw [crispIndicator_of_mem ⊤ (N.add_mem h₁ h₂)]; exact le_top
    · rw [crispIndicator_of_notMem ⊤ h₂, inf_bot_eq]; exact bot_le
    · rw [crispIndicator_of_notMem ⊤ h₁, bot_inf_eq]; exact bot_le
    · rw [crispIndicator_of_notMem ⊤ h₁, bot_inf_eq]; exact bot_le
  map_smul_ge' := by
    intro a m
    by_cases hm : m ∈ N
    · rw [crispIndicator_of_mem ⊤ (N.smul_mem a hm)]; exact le_top
    · rw [crispIndicator_of_notMem ⊤ hm]; exact bot_le

lemma toLFuzzySet_ofSubmodule (N : Submodule A M) :
    (ofSubmodule N : LFuzzySubmodule A M L).toLFuzzySet = crispIndicator (N : Set M) ⊤ := rfl

@[simp, grind =] lemma ofSubmodule_apply_of_mem {N : Submodule A M} {m : M} (hm : m ∈ N) :
    (ofSubmodule N : LFuzzySubmodule A M L) m = ⊤ := crispIndicator_of_mem ⊤ hm

@[simp, grind =] lemma ofSubmodule_apply_of_notMem {N : Submodule A M} {m : M} (hm : m ∉ N) :
    (ofSubmodule N : LFuzzySubmodule A M L) m = ⊥ := crispIndicator_of_notMem ⊤ hm

end Semiring

section Ring

variable {A M L : Type*} [Ring A] [AddCommGroup M] [Module A M] [CompleteLattice L]

@[simp, grind =] theorem map_neg (μ : LFuzzySubmodule A M L) (m : M) : μ (-m) = μ m :=
  le_antisymm (by simpa using μ.map_smul_ge (-1 : A) (-m)) (by simpa using μ.map_smul_ge (-1 : A) m)

theorem map_sub_ge (μ : LFuzzySubmodule A M L) (m₁ m₂ : M) :
    μ m₁ ⊓ μ m₂ ≤ μ (m₁ - m₂) := by
  rw [sub_eq_add_neg, ← μ.map_neg m₂]; exact μ.map_add_ge m₁ (-m₂)

end Ring

section DivisionRing

variable {F M L : Type*} [DivisionRing F] [AddCommGroup M] [Module F M] [CompleteLattice L]

/-- Over a division ring `F`, every nonzero scalar `a ≠ 0` preserves membership grades. -/
theorem map_smul_of_ne_zero (μ : LFuzzySubmodule F M L) {a : F} (ha : a ≠ 0) (m : M) :
    μ (a • m) = μ m :=
  μ.map_smul_of_isUnit (IsUnit.mk0 a ha) m

end DivisionRing

end LFuzzySubmodule

end BasicDefinitions

/-! ### Complete Lattice Structure, Intersections, and Upper Level-Cut Submodules -/

section LatticeAndCuts

section Intersections

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]

/-- An arbitrary indexed infimum `⨅ i, μ i` of $L$-fuzzy submodules is an $L$-fuzzy submodule. -/
theorem isLFuzzySubmodule_iInf {ι : Sort*} {μ : ι → FuzzySet.LFuzzySet L M}
    (hμ : ∀ i : ι, IsLFuzzySubmodule A (μ i)) : IsLFuzzySubmodule A (⨅ i, μ i) := by
  refine ⟨?_, fun m₁ m₂ ↦ ?_, fun a m ↦ ?_⟩
  · rw [FuzzySet.LFuzzySet.iInf_apply, eq_top_iff]; exact le_iInf fun i ↦ (hμ i).1.ge
  · simp only [FuzzySet.LFuzzySet.iInf_apply, le_iInf_iff]
    exact fun i ↦ (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans ((hμ i).2.1 m₁ m₂)
  · simp only [FuzzySet.LFuzzySet.iInf_apply, le_iInf_iff]
    exact fun i ↦ (iInf_le _ i).trans ((hμ i).2.2 a m)

/-- An arbitrary set-indexed infimum `sInf S` of $L$-fuzzy submodules is an $L$-fuzzy submodule. -/
theorem isLFuzzySubmodule_sInf {S : Set (FuzzySet.LFuzzySet L M)}
    (hS : ∀ μ ∈ S, IsLFuzzySubmodule A μ) : IsLFuzzySubmodule A (sInf S) := by
  rw [sInf_eq_iInf]
  exact isLFuzzySubmodule_iInf fun μ ↦ isLFuzzySubmodule_iInf fun hμ ↦ hS μ hμ

end Intersections

namespace LFuzzySubmodule

section CompleteLattice

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]

instance instPartialOrder : PartialOrder (LFuzzySubmodule A M L) :=
  PartialOrder.lift toLFuzzySet toLFuzzySet_injective

@[grind =] lemma le_iff {μ ν : LFuzzySubmodule A M L} : μ ≤ ν ↔ ∀ m : M, μ m ≤ ν m := Iff.rfl

lemma toLFuzzySet_le_toLFuzzySet_iff {μ ν : LFuzzySubmodule A M L} :
    μ.toLFuzzySet ≤ ν.toLFuzzySet ↔ μ ≤ ν := Iff.rfl

instance instTop : Top (LFuzzySubmodule A M L) where
  top := ⟨⊤, rfl, by intro _ _; exact le_top, by intro _ _; exact le_top⟩

noncomputable instance instBot : Bot (LFuzzySubmodule A M L) where
  bot := ofSubmodule (⊥ : Submodule A M)

instance instMin : Min (LFuzzySubmodule A M L) where
  min μ ν :=
    { toLFuzzySet := μ.toLFuzzySet ⊓ ν.toLFuzzySet
      map_zero' := by simp [μ.map_zero, ν.map_zero]
      map_add_ge' := by
        intro m₁ m₂
        exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans (μ.map_add_ge m₁ m₂))
          ((inf_le_inf inf_le_right inf_le_right).trans (ν.map_add_ge m₁ m₂))
      map_smul_ge' := by intro a m; exact inf_le_inf (μ.map_smul_ge a m) (ν.map_smul_ge a m) }

instance instInfSet : InfSet (LFuzzySubmodule A M L) where
  sInf S :=
    { toLFuzzySet := ⟨fun m ↦ ⨅ μ ∈ S, μ m⟩
      map_zero' := by simp
      map_add_ge' := by
        intro m₁ m₂
        exact le_iInf₂ fun μ hμ ↦
          (inf_le_inf (iInf₂_le μ hμ) (iInf₂_le μ hμ)).trans (μ.map_add_ge m₁ m₂)
      map_smul_ge' := by
        intro a m; exact le_iInf₂ fun μ hμ ↦ (iInf₂_le μ hμ).trans (μ.map_smul_ge a m) }

noncomputable instance instSupSet : SupSet (LFuzzySubmodule A M L) where
  sSup S := sInf {ν : LFuzzySubmodule A M L | ∀ μ ∈ S, μ ≤ ν}

noncomputable instance instMax : Max (LFuzzySubmodule A M L) where
  max μ ν := sInf {ξ : LFuzzySubmodule A M L | μ ≤ ξ ∧ ν ≤ ξ}

/-- Complete lattice structure on `LFuzzySubmodule A M L`. -/
noncomputable instance instCompleteLattice : CompleteLattice (LFuzzySubmodule A M L) where
  sup := (· ⊔ ·)
  le_sup_left μ ν m := le_iInf₂ fun ξ hξ ↦ hξ.1 m
  le_sup_right μ ν m := le_iInf₂ fun ξ hξ ↦ hξ.2 m
  sup_le μ ν ξ hμ hν m := iInf₂_le ξ ⟨hμ, hν⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ m := le_inf (h₁ m) (h₂ m)
  isLUB_sSup S := ⟨fun μ hμ m ↦ le_iInf₂ fun ν hν ↦ hν μ hμ m, fun ν hν m ↦ iInf₂_le ν hν⟩
  isGLB_sInf S := ⟨fun μ hμ m ↦ iInf₂_le μ hμ, fun ν hν m ↦ le_iInf₂ fun μ hμ ↦ hν hμ m⟩
  le_top _ _ := le_top
  bot_le μ m := by
    change crispIndicator ((⊥ : Submodule A M) : Set M) ⊤ m ≤ μ m
    by_cases hm : m = 0
    · subst hm; rw [crispIndicator_of_mem ⊤ (Submodule.zero_mem _), μ.map_zero]
    · rw [crispIndicator_of_notMem ⊤ (by simpa using hm)]; exact bot_le

noncomputable instance instInhabited : Inhabited (LFuzzySubmodule A M L) := ⟨⊥⟩

@[simp, grind =] lemma top_apply (m : M) : (⊤ : LFuzzySubmodule A M L) m = ⊤ := rfl
@[simp] lemma toLFuzzySet_top : (⊤ : LFuzzySubmodule A M L).toLFuzzySet = ⊤ := rfl

@[simp] theorem toLFuzzySet_bot : (⊥ : LFuzzySubmodule A M L).toLFuzzySet = fuzzySingleton 0 ⊤ := by
  ext m
  change crispIndicator ((⊥ : Submodule A M) : Set M) ⊤ m = fuzzySingleton 0 ⊤ m
  by_cases hm : m = 0 <;> simp [hm]

@[grind =] lemma bot_apply_of_ne_zero {m : M} (hm : m ≠ 0) :
    (⊥ : LFuzzySubmodule A M L) m = ⊥ := by
  rw [show ((⊥ : LFuzzySubmodule A M L) : M → L) = (⊥ : LFuzzySubmodule A M L).toLFuzzySet from rfl,
    toLFuzzySet_bot, fuzzySingleton_of_ne ⊤ hm]

@[simp] lemma ofSubmodule_bot : (ofSubmodule (⊥ : Submodule A M) : LFuzzySubmodule A M L) = ⊥ := rfl
@[simp] lemma ofSubmodule_top :
    (ofSubmodule (⊤ : Submodule A M) : LFuzzySubmodule A M L) = ⊤ := by ext m; simp

@[simp, grind =] lemma inf_apply (μ ν : LFuzzySubmodule A M L) (m : M) :
    (μ ⊓ ν) m = μ m ⊓ ν m := rfl
@[simp] lemma toLFuzzySet_inf (μ ν : LFuzzySubmodule A M L) :
    (μ ⊓ ν).toLFuzzySet = μ.toLFuzzySet ⊓ ν.toLFuzzySet := rfl
@[simp, grind =] lemma sInf_apply (S : Set (LFuzzySubmodule A M L)) (m : M) :
    (sInf S) m = ⨅ μ ∈ S, μ m := rfl
@[simp] theorem toLFuzzySet_sInf (S : Set (LFuzzySubmodule A M L)) :
    (sInf S).toLFuzzySet = sInf (toLFuzzySet '' S) := by ext m; simp [sInf_image]

@[grind =] theorem iInf_apply {ι : Sort*} (μ : ι → LFuzzySubmodule A M L) (m : M) :
    (⨅ i, μ i) m = ⨅ i, μ i m := by
  change (sInf (Set.range μ)) m = ⨅ i, μ i m; rw [sInf_apply, iInf_range]

@[simp] theorem toLFuzzySet_iInf {ι : Sort*} (μ : ι → LFuzzySubmodule A M L) :
    (⨅ i, μ i).toLFuzzySet = ⨅ i, (μ i).toLFuzzySet := by ext m; simp [iInf_apply]

end CompleteLattice

section CutSubmodule

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]

/-- The crisp upper level-cut submodule `μ^{\geq ℓ}` of `μ` at threshold `ℓ : L`. -/
def cutSubmodule (μ : LFuzzySubmodule A M L) (ℓ : L) : Submodule A M where
  carrier := μ.toLFuzzySet.weakCut ℓ
  zero_mem' := by simp [μ.map_zero]
  add_mem' := fun {m₁ m₂} hm₁ hm₂ ↦ (le_inf hm₁ hm₂).trans (μ.map_add_ge m₁ m₂)
  smul_mem' := fun a {m} hm ↦ hm.trans (μ.map_smul_ge a m)

@[simp] theorem coe_cutSubmodule (μ : LFuzzySubmodule A M L) (ℓ : L) :
    (μ.cutSubmodule ℓ : Set M) = μ.toLFuzzySet.weakCut ℓ := rfl

@[simp, grind =] theorem mem_cutSubmodule_iff {μ : LFuzzySubmodule A M L} {ℓ : L} {m : M} :
    m ∈ μ.cutSubmodule ℓ ↔ ℓ ≤ μ m := Iff.rfl

theorem cutSubmodule_antitone (μ : LFuzzySubmodule A M L) : Antitone μ.cutSubmodule :=
  fun _ _ h _ hm ↦ h.trans hm

@[simp, grind =] theorem cutSubmodule_bot (μ : LFuzzySubmodule A M L) :
    μ.cutSubmodule ⊥ = ⊤ := by ext m; simp

/-- Level-cut submodules convert arbitrary joins `sSup S` in `L` into submodule intersections. -/
theorem cutSubmodule_sSup (μ : LFuzzySubmodule A M L) (S : Set L) :
    μ.cutSubmodule (sSup S) = ⨅ ℓ ∈ S, μ.cutSubmodule ℓ := by
  apply SetLike.coe_injective; simp [weakCut_sSup]

theorem cutSubmodule_iSup {ι : Sort*} (μ : LFuzzySubmodule A M L) (f : ι → L) :
    μ.cutSubmodule (⨆ i, f i) = ⨅ i, μ.cutSubmodule (f i) := by
  rw [iSup, cutSubmodule_sSup, iInf_range]

theorem ext_cutSubmodule_iff {μ ν : LFuzzySubmodule A M L} :
    μ = ν ↔ ∀ ℓ : L, μ.cutSubmodule ℓ = ν.cutSubmodule ℓ := by
  rw [← toLFuzzySet_injective.eq_iff, FuzzySet.LFuzzySet.ext_weakCut_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ SetLike.coe_injective h, fun h ↦ congr_arg SetLike.coe h⟩

/-- The contravariant cut functor `Lᵒᵖ ⥤ Submodule A M` sending `ℓ` to `μ.cutSubmodule ℓ`. -/
def cutSubmoduleFunctor (μ : LFuzzySubmodule A M L) :
    CategoryTheory.Functor Lᵒᵖ (Submodule A M) where
  obj ℓ := μ.cutSubmodule (Opposite.unop ℓ)
  map f := CategoryTheory.homOfLE (μ.cutSubmodule_antitone (CategoryTheory.leOfHom f.unop))

@[simp, grind =] lemma cutSubmoduleFunctor_obj (μ : LFuzzySubmodule A M L) (ℓ : Lᵒᵖ) :
    μ.cutSubmoduleFunctor.obj ℓ = μ.cutSubmodule (Opposite.unop ℓ) := rfl

end CutSubmodule

end LFuzzySubmodule

/-- Inclusion functor `(Submodule A M, ≤) ⥤ (Set M, ⊆)` sending each submodule to its carrier. -/
def submoduleToSetFunctor (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    CategoryTheory.Functor (Submodule A M) (Set M) where
  obj N := (N : Set M)
  map f := CategoryTheory.homOfLE (CategoryTheory.leOfHom f)

@[simp, grind =] lemma submoduleToSetFunctor_obj {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] (N : Submodule A M) : (submoduleToSetFunctor A M).obj N = (N : Set M) := rfl

/-- Factorization of `cutFunctor μ.toLFuzzySet : Lᵒᵖ ⥤ Set M` through `Submodule A M`. -/
theorem LFuzzySubmodule.cutFunctor_eq_comp_submoduleToSetFunctor
    {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]
    (μ : LFuzzySubmodule A M L) :
    cutFunctor μ.toLFuzzySet = μ.cutSubmoduleFunctor.comp (submoduleToSetFunctor A M) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

end LatticeAndCuts

/-! ### Core Submodule, Planar Axes Counterexample, and Meet-Prime Support Submodule -/

section CoreAndSupport

namespace LFuzzySubmodule

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompleteLattice L]

/-- The crisp core submodule `μ_* = μ^{\geq ⊤}` of an $L$-fuzzy submodule `μ`. -/
def coreSubmodule (μ : LFuzzySubmodule A M L) : Submodule A M := μ.cutSubmodule ⊤

lemma coreSubmodule_def (μ : LFuzzySubmodule A M L) : μ.coreSubmodule = μ.cutSubmodule ⊤ := rfl

@[simp] theorem coe_coreSubmodule (μ : LFuzzySubmodule A M L) :
    (μ.coreSubmodule : Set M) = fuzzyCore μ.toLFuzzySet :=
  (fuzzyCore_eq_weakCut_top μ.toLFuzzySet).symm

@[simp, grind =] theorem mem_coreSubmodule_iff {μ : LFuzzySubmodule A M L} {m : M} :
    m ∈ μ.coreSubmodule ↔ μ m = ⊤ := by
  rw [← SetLike.mem_coe, coe_coreSubmodule, mem_fuzzyCore_iff]

/-- When `⊥ : L` is meet-prime (`InfPrime`), the support `μ^* = fuzzySupport μ.toLFuzzySet` is a
crisp submodule of `M`. -/
def supportSubmodule (μ : LFuzzySubmodule A M L) (h0 : InfPrime (⊥ : L)) : Submodule A M where
  carrier := fuzzySupport μ.toLFuzzySet
  zero_mem' := by
    have _ : Nontrivial L := (infPrime_bot_iff.mp h0).1
    rw [mem_fuzzySupport_iff, μ.map_zero]
    exact bot_lt_top
  add_mem' := by
    intro m₁ m₂ hm₁ hm₂
    rw [mem_fuzzySupport_iff, bot_lt_iff_ne_bot] at hm₁ hm₂ ⊢
    intro heq
    have hinf : μ m₁ ⊓ μ m₂ = ⊥ := le_bot_iff.mp ((μ.map_add_ge m₁ m₂).trans heq.le)
    rcases (infPrime_bot_iff.mp h0).2 (μ m₁) (μ m₂) hinf with h₁ | h₂
    · exact hm₁ h₁
    · exact hm₂ h₂
  smul_mem' := fun a {m} hm ↦ hm.trans_le (μ.map_smul_ge a m)

@[simp] theorem coe_supportSubmodule (μ : LFuzzySubmodule A M L) (h0 : InfPrime (⊥ : L)) :
    (μ.supportSubmodule h0 : Set M) = fuzzySupport μ.toLFuzzySet := rfl

@[simp, grind =] theorem mem_supportSubmodule_iff (μ : LFuzzySubmodule A M L)
    (h0 : InfPrime (⊥ : L)) {m : M} : m ∈ μ.supportSubmodule h0 ↔ ⊥ < μ m := Iff.rfl

end LFuzzySubmodule

/-- In `Bool × Bool`, the bottom element `(false, false)` is not meet-prime. -/
theorem not_infPrime_bot_bool_prod_bool : ¬ InfPrime (⊥ : Bool × Bool) := by
  rw [infPrime_bot_iff]; rintro ⟨_, hprime⟩
  rcases hprime (true, false) (false, true) rfl with h | h <;> cases h

private lemma axesIf_eq_decide (w : EuclideanSpace ℝ (Fin 2)) :
    (by
      classical
      exact
        if w 0 = 0 ∧ w 1 = 0 then (true, true)
        else if w 1 = 0 ∧ w 0 ≠ 0 then (true, false)
        else if w 0 = 0 ∧ w 1 ≠ 0 then (false, true)
        else (false, false)) =
    (by classical exact (decide (w 1 = 0), decide (w 0 = 0))) := by
  classical
  by_cases hw0 : w 0 = 0 <;> by_cases hw1 : w 1 = 0 <;> simp [hw0, hw1]

/-- Concrete $L$-fuzzy subspace of `EuclideanSpace ℝ (Fin 2)` valued in `Bool × Bool`, assigning
`(true, true)` to `(0, 0)`, `(true, false)` to `(r₁, 0)` (`r₁ ≠ 0`), `(false, true)` to `(0, r₂)`
(`r₂ ≠ 0`), and `(false, false)` elsewhere. -/
noncomputable def axesFuzzySubspace :
    LFuzzySubmodule ℝ (EuclideanSpace ℝ (Fin 2)) (Bool × Bool) where
  toLFuzzySet :=
    ⟨fun v ↦ by
      classical
      exact
        if v 0 = 0 ∧ v 1 = 0 then (true, true)
        else if v 1 = 0 ∧ v 0 ≠ 0 then (true, false)
        else if v 0 = 0 ∧ v 1 ≠ 0 then (false, true)
        else (false, false)⟩
  map_zero' := by simp; rfl
  map_add_ge' := by
    intro u v
    classical
    simp only [axesIf_eq_decide]; refine ⟨?_, ?_⟩
    · by_cases h : u 1 = 0 ∧ v 1 = 0
      · have hsum : (u + v) 1 = 0 := by simp [h.1, h.2]
        simp [h.1, h.2, hsum]
      · rcases not_and_or.mp h with hu | hv <;> [simp [hu]; simp [hv]]
    · by_cases h : u 0 = 0 ∧ v 0 = 0
      · have hsum : (u + v) 0 = 0 := by simp [h.1, h.2]
        simp [h.1, h.2, hsum]
      · rcases not_and_or.mp h with hu | hv <;> [simp [hu]; simp [hv]]
  map_smul_ge' := by
    intro a v
    classical
    simp only [axesIf_eq_decide]; refine ⟨?_, ?_⟩
    · by_cases hv1 : v 1 = 0
      · have hsmul : (a • v) 1 = 0 := by simp [hv1]
        simp [hv1, hsmul]
      · simp [hv1]
    · by_cases hv0 : v 0 = 0
      · have hsmul : (a • v) 0 = 0 := by simp [hv0]
        simp [hv0, hsmul]
      · simp [hv0]

theorem axesFuzzySubspace_apply_eq_decide (v : EuclideanSpace ℝ (Fin 2)) :
    axesFuzzySubspace v = (by classical exact (decide (v 1 = 0), decide (v 0 = 0))) :=
  axesIf_eq_decide v

theorem axesFuzzySubspace_of_snd_zero {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v 1 = 0)
    (hv0 : v 0 ≠ 0) : axesFuzzySubspace v = (true, false) := by
  rw [axesFuzzySubspace_apply_eq_decide]; classical simp [hv0, hv1]

theorem axesFuzzySubspace_of_fst_zero {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v 0 = 0)
    (hv1 : v 1 ≠ 0) : axesFuzzySubspace v = (false, true) := by
  rw [axesFuzzySubspace_apply_eq_decide]; classical simp [hv0, hv1]

theorem axesFuzzySubspace_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v 0 ≠ 0)
    (hv1 : v 1 ≠ 0) : axesFuzzySubspace v = (false, false) := by
  rw [axesFuzzySubspace_apply_eq_decide]; classical simp [hv0, hv1]

/-- The support of `axesFuzzySubspace` is `{v ∈ ℝ² | v 0 * v 1 = 0}`. -/
theorem fuzzySupport_axesFuzzySubspace :
    fuzzySupport axesFuzzySubspace.toLFuzzySet =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 * v 1 = 0} := by
  ext v
  rw [fuzzySupport_eq_fuzzyCutNe_bot, mem_fuzzyCutNe_iff, axesFuzzySubspace_apply_eq_decide,
    Set.mem_ofPred_eq, mul_eq_zero]; classical
  change ¬ (decide (v 1 = 0), decide (v 0 = 0)) = (false, false) ↔ v 0 = 0 ∨ v 1 = 0
  by_cases hv0 : v 0 = 0 <;> by_cases hv1 : v 1 = 0 <;> simp [hv0, hv1]

/-- The support of `axesFuzzySubspace` is not closed under addition (`(1, 0) + (0, 1) = (1, 1)`). -/
theorem not_add_closed_fuzzySupport_axesFuzzySubspace :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₀ ∈ fuzzySupport axesFuzzySubspace.toLFuzzySet ∧
      e₁ ∈ fuzzySupport axesFuzzySubspace.toLFuzzySet ∧
      e₀ + e₁ ∉ fuzzySupport axesFuzzySubspace.toLFuzzySet := by
  simp [fuzzySupport_axesFuzzySubspace]

/-- The support of `axesFuzzySubspace` is not the carrier of any crisp $\mathbb{R}$-subspace. -/
theorem not_exists_submodule_eq_fuzzySupport_axesFuzzySubspace :
    ¬ ∃ N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      (N : Set (EuclideanSpace ℝ (Fin 2))) = fuzzySupport axesFuzzySubspace.toLFuzzySet := by
  rintro ⟨N, hN⟩
  obtain ⟨he₀, he₁, hsum⟩ := not_add_closed_fuzzySupport_axesFuzzySubspace
  rw [← hN] at he₀ he₁ hsum; exact hsum (N.add_mem he₀ he₁)

end CoreAndSupport

/-! ### Generated Crisp and $L$-Fuzzy Submodules, Constructive Join-of-Meets, and Singletons -/

section GeneratedSubmodules

/-- Crisp submodule generation as the intersection of all crisp submodules containing `S`. -/
theorem crispSpan_eq_sInf (A : Type*) [Semiring A] {M : Type*} [AddCommMonoid M] [Module A M]
    (S : Set M) : Submodule.span A S = sInf {N : Submodule A M | S ⊆ (N : Set M)} := rfl

namespace LFuzzySubmodule

section SpanBasic

variable (A : Type*) [Semiring A] {M L : Type*} [AddCommMonoid M] [Module A M] [CompleteLattice L]

/-- The $L$-fuzzy submodule `⟨μ⟩` generated by `μ : FuzzySet.LFuzzySet L M`, defined as the
intersection of all $L$-fuzzy submodules containing `μ`. -/
def span (μ : FuzzySet.LFuzzySet L M) : LFuzzySubmodule A M L :=
  sInf {ν : LFuzzySubmodule A M L | μ ≤ ν.toLFuzzySet}

lemma span_def (μ : FuzzySet.LFuzzySet L M) :
    span A μ = sInf {ν : LFuzzySubmodule A M L | μ ≤ ν.toLFuzzySet} := rfl

variable {A}

theorem le_span (μ : FuzzySet.LFuzzySet L M) : μ ≤ (span A μ).toLFuzzySet :=
  fun m ↦ le_iInf₂ fun _ hν ↦ hν m

theorem le_span_apply (μ : FuzzySet.LFuzzySet L M) (m : M) : μ m ≤ span A μ m := le_span μ m

theorem span_le {μ : FuzzySet.LFuzzySet L M} {ν : LFuzzySubmodule A M L}
    (h : μ ≤ ν.toLFuzzySet) : span A μ ≤ ν := by rw [span_def]; exact sInf_le h

@[simp, grind =] theorem span_le_iff {μ : FuzzySet.LFuzzySet L M} {ν : LFuzzySubmodule A M L} :
    span A μ ≤ ν ↔ μ ≤ ν.toLFuzzySet := ⟨fun h m ↦ (le_span_apply μ m).trans (h m), span_le⟩

theorem span_mono {μ₁ μ₂ : FuzzySet.LFuzzySet L M} (h : μ₁ ≤ μ₂) : span A μ₁ ≤ span A μ₂ :=
  span_le (h.trans (le_span μ₂))

@[simp, grind =] theorem span_toLFuzzySet (ν : LFuzzySubmodule A M L) : span A ν.toLFuzzySet = ν :=
  le_antisymm (span_le le_rfl) (le_span ν.toLFuzzySet)

variable (A M L) in
/-- `LFuzzySubmodule.span A` and `LFuzzySubmodule.toLFuzzySet` form a Galois insertion. -/
def galoisInsertion_span : GaloisInsertion (span A (M := M) (L := L)) toLFuzzySet :=
  GaloisConnection.toGaloisInsertion (fun _ _ ↦ span_le_iff) (fun ν ↦ (span_toLFuzzySet ν).ge)

end SpanBasic

section ConstructiveSpan

variable {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [CompletelyDistribLattice L]

variable (A) in
private noncomputable def constructiveSpanAux (μ : FuzzySet.LFuzzySet L M) :
    LFuzzySubmodule A M L where
  toLFuzzySet :=
    ⟨fun m ↦ ⨆ (n : ℕ) (a : Fin n → A) (v : Fin n → M) (_ : m = ∑ i : Fin n, a i • v i),
      ⨅ i : Fin n, μ (v i)⟩
  map_zero' := by
    rw [eq_top_iff]
    refine le_iSup_of_le 0 (le_iSup_of_le Fin.elim0 (le_iSup_of_le Fin.elim0 ?_))
    exact le_iSup_of_le (by simp) (by simp)
  map_add_ge' := by
    intro m₁ m₂
    rw [iSup_inf_eq]; refine iSup_le fun n₁ ↦ ?_
    rw [iSup_inf_eq]; refine iSup_le fun a₁ ↦ ?_
    rw [iSup_inf_eq]; refine iSup_le fun v₁ ↦ ?_
    rw [iSup_inf_eq]; refine iSup_le fun hm₁ ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun n₂ ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun a₂ ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun v₂ ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun hm₂ ↦ ?_
    let a : Fin (n₁ + n₂) → A := Fin.append a₁ a₂
    let v : Fin (n₁ + n₂) → M := Fin.append v₁ v₂
    have hsum : m₁ + m₂ = ∑ k : Fin (n₁ + n₂), a k • v k := by
      rw [hm₁, hm₂, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · simp [a, v, Fin.append_left]
      · simp [a, v, Fin.append_right]
    have hinf : (⨅ i : Fin n₁, μ (v₁ i)) ⊓ (⨅ j : Fin n₂, μ (v₂ j)) =
        ⨅ k : Fin (n₁ + n₂), μ (v k) := by
      refine le_antisymm (le_iInf fun k ↦ ?_) ?_
      · refine Fin.addCases (m := n₁) (n := n₂)
          (motive := fun k ↦ (⨅ i : Fin n₁, μ (v₁ i)) ⊓ (⨅ j : Fin n₂, μ (v₂ j)) ≤ μ (v k))
          (fun i ↦ by simpa [v, Fin.append_left] using inf_le_of_left_le (iInf_le _ i))
          (fun j ↦ by simpa [v, Fin.append_right] using inf_le_of_right_le (iInf_le _ j)) k
      · refine le_inf (le_iInf fun i ↦ ?_) (le_iInf fun j ↦ ?_)
        · simpa [v, Fin.append_left] using
            iInf_le (fun k : Fin (n₁ + n₂) ↦ μ (v k)) (Fin.castAdd n₂ i)
        · simpa [v, Fin.append_right] using
            iInf_le (fun k : Fin (n₁ + n₂) ↦ μ (v k)) (Fin.natAdd n₁ j)
    rw [hinf]
    exact le_iSup_of_le (n₁ + n₂) (le_iSup_of_le a (le_iSup_of_le v (le_iSup_of_le hsum le_rfl)))
  map_smul_ge' := by
    intro c m
    refine iSup_le fun n ↦ iSup_le fun a ↦ iSup_le fun v ↦ iSup_le fun hm ↦ ?_
    let a' : Fin n → A := fun i ↦ c * a i
    have hcm : c • m = ∑ i : Fin n, a' i • v i := by
      rw [hm, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (a i) (v i)).symm
    exact le_iSup_of_le n (le_iSup_of_le a' (le_iSup_of_le v (le_iSup_of_le hcm le_rfl)))

/-- Constructive linear-combination formula for `span A μ m` over a completely distributive lattice:
join over all finite representations `m = ∑ i : Fin n, a i • v i` of `⨅ i : Fin n, μ (v i)`. -/
theorem span_apply (μ : FuzzySet.LFuzzySet L M) (m : M) :
    span A μ m =
      ⨆ (n : ℕ) (a : Fin n → A) (v : Fin n → M) (_ : m = ∑ i : Fin n, a i • v i),
        ⨅ i : Fin n, μ (v i) := by
  have hle₁ : span A μ ≤ constructiveSpanAux A μ := by
    refine span_le fun x ↦ ?_
    change μ x ≤ ⨆ (n : ℕ) (a : Fin n → A) (v : Fin n → M) (_ : x = ∑ i : Fin n, a i • v i),
      ⨅ i : Fin n, μ (v i)
    refine le_iSup_of_le 1 (le_iSup_of_le (fun _ ↦ 1) (le_iSup_of_le (fun _ ↦ x) ?_))
    exact le_iSup_of_le (by simp) (by simp)
  have hle₂ : constructiveSpanAux A μ ≤ span A μ := by
    intro x
    change (⨆ (n : ℕ) (a : Fin n → A) (v : Fin n → M) (_ : x = ∑ i : Fin n, a i • v i),
      ⨅ i : Fin n, μ (v i)) ≤ span A μ x
    refine iSup_le fun n ↦ iSup_le fun a ↦ iSup_le fun v ↦ iSup_le fun hx ↦ ?_
    rw [hx]
    exact (iInf_mono fun i ↦ le_span_apply μ (v i)).trans
      ((span A μ).iInf_le_map_sum_smul a v)
  exact congr_arg (fun ν : LFuzzySubmodule A M L ↦ ν m) (le_antisymm hle₁ hle₂)

/-- Set-builder `sSup` form of `span_apply`. -/
theorem span_apply_eq_sSup (μ : FuzzySet.LFuzzySet L M) (m : M) :
    span A μ m =
      sSup {ℓ : L | ∃ (n : ℕ) (a : Fin n → A) (v : Fin n → M),
        m = ∑ i : Fin n, a i • v i ∧ ℓ = ⨅ i : Fin n, μ (v i)} := by
  rw [span_apply]; refine le_antisymm ?_ (sSup_le ?_)
  · refine iSup_le fun n ↦ iSup_le fun a ↦ iSup_le fun v ↦ iSup_le fun hm ↦ ?_
    exact le_sSup ⟨n, a, v, hm, rfl⟩
  · rintro _ ⟨n, a, v, hm, hℓ⟩
    rw [hℓ]; exact le_iSup_of_le n (le_iSup_of_le a (le_iSup_of_le v (le_iSup_of_le hm le_rfl)))

end ConstructiveSpan

section SingletonGeneration

private lemma iSup_fuzzySingleton_of_notMem_range {M L ι : Type*} [CompleteLattice L]
    {e : ι → M} (ℓ : ι → L) {v : M} (hv : v ∉ Set.range e) :
    (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) v = ⊥ := by
  rw [FuzzySet.LFuzzySet.iSup_apply]
  exact iSup_eq_bot.mpr fun i ↦ fuzzySingleton_of_ne (ℓ i) fun hve ↦ hv ⟨i, hve.symm⟩

private lemma iSup_fuzzySingleton_apply_eq_of_injective {M L ι : Type*} [CompleteLattice L]
    {e : ι → M} (he : Function.Injective e) (ℓ : ι → L) (i : ι) :
    (⨆ j : ι, fuzzySingleton (e j) (ℓ j)) (e i) = ℓ i := by
  rw [FuzzySet.LFuzzySet.iSup_apply]
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le i (fuzzySingleton_self (e i) (ℓ i)).ge)
  by_cases hji : j = i
  · subst hji; exact (fuzzySingleton_self (e j) (ℓ j)).le
  · rw [fuzzySingleton_of_ne (ℓ j) (fun h ↦ hji (he h.symm))]; exact bot_le

private lemma finsupp_finset_sum_apply {ι A β : Type*} [AddCommMonoid A] (s : Finset β)
    (g : β → ι →₀ A) (i : ι) : (∑ b ∈ s, g b) i = ∑ b ∈ s, g b i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finsupp.add_apply, ih, Finset.sum_insert hb]

variable {A M L ι : Type*} [Ring A] [AddCommGroup M] [Module A M] [CompletelyDistribLattice L]

/-- Outside `Submodule.span A (Set.range e)`, `span A (⨆ i, fuzzySingleton (e i) (ℓ i))` is `⊥`. -/
theorem span_iSup_fuzzySingleton_eq_bot_of_notMem (e : ι → M) (ℓ : ι → L) {m : M}
    (hm : m ∉ Submodule.span A (Set.range e)) :
    span A (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) m = ⊥ := by
  rw [span_apply, eq_bot_iff]
  refine iSup_le fun n ↦ iSup_le fun c ↦ iSup_le fun v ↦ iSup_le fun hsum ↦ ?_
  by_cases hall : ∀ k : Fin n, v k ∈ Set.range e
  · exact False.elim (hm (hsum ▸ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (c k) (Submodule.subset_span (hall k))))
  · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
    exact (iInf_le _ k₀).trans (iSup_fuzzySingleton_of_notMem_range ℓ hk₀).le

/-- Coordinate-meet formula for `Finsupp.linearCombination` on a linearly independent family `e`:
`span A (⨆ i, fuzzySingleton (e i) (ℓ i)) (Finsupp.linearCombination A e a) = ⨅ i (_ : a i ≠ 0),
ℓ i`. -/
theorem span_iSup_fuzzySingleton_linearCombination {e : ι → M} (he : LinearIndependent A e)
    (ℓ : ι → L) (a : ι →₀ A) :
    span A (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) (Finsupp.linearCombination A e a) =
      ⨅ (i : ι) (_ : a i ≠ 0), ℓ i := by
  let μ : FuzzySet.LFuzzySet L M := ⨆ i : ι, fuzzySingleton (e i) (ℓ i)
  rcases subsingleton_or_nontrivial A with _ | _
  · have ha : ∀ i : ι, ¬ a i ≠ 0 := fun i hne ↦ hne (Subsingleton.elim (a i) 0)
    have hzero : Finsupp.linearCombination A e a = 0 := by
      rw [← one_smul A (Finsupp.linearCombination A e a), Subsingleton.elim (1 : A) 0, zero_smul]
    simp [hzero, ha]
  · have hinj : Function.Injective e := he.injective
    refine le_antisymm ?_ ?_
    · rw [span_apply]
      refine iSup_le fun n ↦ iSup_le fun c ↦ iSup_le fun v ↦ iSup_le fun hsum ↦ ?_
      by_cases hall : ∀ k : Fin n, v k ∈ Set.range e
      · choose idx hidx using hall
        have hsum_eq : Finsupp.linearCombination A e a =
            Finsupp.linearCombination A e (∑ k : Fin n, Finsupp.single (idx k) (c k)) := by
          rw [hsum, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Finsupp.linearCombination_single, hidx k]
        have ha_eq : a = ∑ k : Fin n, Finsupp.single (idx k) (c k) := he hsum_eq
        refine le_iInf₂ fun i hai ↦ ?_
        have hex : ∃ k : Fin n, idx k = i := by
          by_contra hnone; push Not at hnone; apply hai
          rw [ha_eq, finsupp_finset_sum_apply]
          exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne (Ne.symm (hnone k))
        obtain ⟨k, rfl⟩ := hex
        calc
          (⨅ j : Fin n, μ (v j)) ≤ μ (v k) := iInf_le _ k
          _ = μ (e (idx k)) := by rw [← hidx k]
          _ = ℓ (idx k) := iSup_fuzzySingleton_apply_eq_of_injective hinj ℓ (idx k)
      · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
        exact ((iInf_le _ k₀).trans (iSup_fuzzySingleton_of_notMem_range ℓ hk₀).le).trans bot_le
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      calc
        (⨅ (i : ι) (_ : a i ≠ 0), ℓ i)
            = ⨅ i ∈ a.support, ℓ i := by simp only [Finsupp.mem_support_iff]
        _ ≤ ⨅ i ∈ a.support, span A μ (e i) := iInf₂_mono fun i _ ↦ by
            rw [← iSup_fuzzySingleton_apply_eq_of_injective hinj ℓ i]; exact le_span_apply μ (e i)
        _ ≤ span A μ (∑ i ∈ a.support, a i • e i) :=
            (span A μ).biInf_le_map_sum_smul a.support a e

/-- Finite linearly independent specialization: for `e : ι → M` linearly independent over `[Fintype
ι]`, `span A (⨆ i, fuzzySingleton (e i) (ℓ i)) (∑ i, a i • e i) = ⨅ (i : ι) (_ : a i ≠ 0), ℓ i`. -/
theorem span_iSup_fuzzySingleton_sum [Fintype ι] {e : ι → M} (he : LinearIndependent A e)
    (ℓ : ι → L) (a : ι → A) :
    span A (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) (∑ i : ι, a i • e i) =
      ⨅ (i : ι) (_ : a i ≠ 0), ℓ i := by
  let a₀ : ι →₀ A := Finsupp.equivFunOnFinite.symm a
  have ha₀ : ∀ i : ι, a₀ i = a i := fun _ ↦ rfl
  have hcomb : ∑ i : ι, a i • e i = Finsupp.linearCombination A e a₀ := by
    rw [Finsupp.linearCombination_apply]; symm
    exact Finsupp.sum_fintype a₀ (fun i c ↦ c • e i) (fun i ↦ zero_smul A (e i))
  rw [hcomb, span_iSup_fuzzySingleton_linearCombination he ℓ a₀]; simp only [ha₀]

/-- Full piecewise characterization for a finite linearly independent family `e : ι → M`. -/
theorem span_iSup_fuzzySingleton_apply [Fintype ι] {e : ι → M} (he : LinearIndependent A e)
    (ℓ : ι → L) (m : M) :
    (∀ a : ι → A, m = ∑ i : ι, a i • e i →
      span A (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) m = ⨅ (i : ι) (_ : a i ≠ 0), ℓ i) ∧
    (m ∉ Submodule.span A (Set.range e) →
      span A (⨆ i : ι, fuzzySingleton (e i) (ℓ i)) m = ⊥) :=
  ⟨fun a hm ↦ hm ▸ span_iSup_fuzzySingleton_sum he ℓ a,
   span_iSup_fuzzySingleton_eq_bot_of_notMem e ℓ⟩

/-- Module-basis specialization (for an arbitrary index type `ι`): for `b : Module.Basis ι A M`,
`span A (⨆ i, fuzzySingleton (b i) (ℓ i)) m = ⨅ i ∈ (b.repr m).support, ℓ i`. -/
theorem span_iSup_fuzzySingleton_basis_apply (b : Module.Basis ι A M) (ℓ : ι → L) (m : M) :
    span A (⨆ i : ι, fuzzySingleton (b i) (ℓ i)) m = ⨅ i ∈ (b.repr m).support, ℓ i := by
  conv_lhs => rw [← b.linearCombination_repr m]
  rw [span_iSup_fuzzySingleton_linearCombination b.linearIndependent ℓ (b.repr m)]
  simp only [Finsupp.mem_support_iff]

/-- Nonzero-coordinate form of `span_iSup_fuzzySingleton_basis_apply`. -/
theorem span_iSup_fuzzySingleton_basis_apply' (b : Module.Basis ι A M) (ℓ : ι → L) (m : M) :
    span A (⨆ i : ι, fuzzySingleton (b i) (ℓ i)) m = ⨅ (i : ι) (_ : b.repr m i ≠ 0), ℓ i := by
  rw [span_iSup_fuzzySingleton_basis_apply]; simp only [Finsupp.mem_support_iff]

/-- In any complete lattice where `⊥` is meet-prime, a finite meet of positive elements is
positive. -/
theorem bot_lt_biInf_of_infPrime_bot {α L' : Type*} [CompleteLattice L']
    (h0 : InfPrime (⊥ : L')) (s : Finset α) {f : α → L'} (hf : ∀ x ∈ s, ⊥ < f x) :
    ⊥ < ⨅ x ∈ s, f x := by
  obtain ⟨hnt, hprime⟩ := infPrime_bot_iff.mp h0
  have _ : Nontrivial L' := hnt
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.iInf_insert, bot_lt_iff_ne_bot]
    have ha_ne : f a ≠ ⊥ := bot_lt_iff_ne_bot.mp (hf a (Finset.mem_insert_self a s))
    have hs_ne : (⨅ x ∈ s, f x) ≠ ⊥ :=
      bot_lt_iff_ne_bot.mp (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    intro heq
    rcases hprime (f a) (⨅ x ∈ s, f x) heq with h₁ | h₂
    · exact ha_ne h₁
    · exact hs_ne h₂

/-- When `⊥ : L` is meet-prime and `⊥ < ℓ i` for all `i`, the support of
`span A (⨆ i, fuzzySingleton (b i) (ℓ i))` on a basis `b` is `Set.univ`. -/
theorem fuzzySupport_span_iSup_fuzzySingleton_basis_eq_univ (b : Module.Basis ι A M)
    {ℓ : ι → L} (h0 : InfPrime (⊥ : L)) (hℓ : ∀ i : ι, ⊥ < ℓ i) :
    fuzzySupport (span A (⨆ i : ι, fuzzySingleton (b i) (ℓ i))).toLFuzzySet = Set.univ := by
  ext m; rw [mem_fuzzySupport_iff, span_iSup_fuzzySingleton_basis_apply]
  simp only [Set.mem_univ, iff_true]
  exact bot_lt_biInf_of_infPrime_bot h0 (b.repr m).support (fun i _ ↦ hℓ i)

end SingletonGeneration
end LFuzzySubmodule
end GeneratedSubmodules

/-! ### $L$-Fuzzy Homomorphisms, Images, Preimages, Level Isomorphisms, and Quotients -/

section HomomorphismsAndQuotients
section Morphisms

variable {A M N P L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module A M] [Module A N] [Module A P] [CompleteLattice L]

/-- Homomorphism of $L$-fuzzy submodules `μ → ν`: a linear map `f : M →ₗ[A] N` with
`∀ m, μ m ≤ ν (f m)`. -/
@[ext] structure LFuzzyLinearMap (μ : LFuzzySubmodule A M L) (ν : LFuzzySubmodule A N L) where
  /-- The underlying `A`-linear map `M →ₗ[A] N`. -/
  toLinearMap : M →ₗ[A] N
  /-- Grade compatibility `μ m ≤ ν (toLinearMap m)`. -/
  le_map_apply' : ∀ m : M, μ m ≤ ν (toLinearMap m)

namespace LFuzzyLinearMap

instance instCoeFun {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L} :
    CoeFun (LFuzzyLinearMap μ ν) (fun _ ↦ M → N) where coe f := f.toLinearMap

theorem le_map_apply {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (f : LFuzzyLinearMap μ ν) (m : M) : μ m ≤ ν (f m) := f.le_map_apply' m

/-- Identity homomorphism of an $L$-fuzzy submodule. -/
def id (μ : LFuzzySubmodule A M L) : LFuzzyLinearMap μ μ := ⟨LinearMap.id, fun _ ↦ le_rfl⟩
@[simp, grind =] lemma id_apply (μ : LFuzzySubmodule A M L) (m : M) : id μ m = m := rfl

/-- Composition of homomorphisms of $L$-fuzzy submodules. -/
def comp {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L} {ξ : LFuzzySubmodule A P L}
    (g : LFuzzyLinearMap ν ξ) (f : LFuzzyLinearMap μ ν) : LFuzzyLinearMap μ ξ :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun m ↦ (f.le_map_apply m).trans (g.le_map_apply (f m))⟩

@[simp, grind =] lemma comp_apply {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    {ξ : LFuzzySubmodule A P L} (g : LFuzzyLinearMap ν ξ) (f : LFuzzyLinearMap μ ν) (m : M) :
    g.comp f m = g (f m) := rfl

end LFuzzyLinearMap

/-- Isomorphism of $L$-fuzzy submodules `μ ≃ ν`: a linear equivalence `e : M ≃ₗ[A] N` satisfying
`∀ m, μ m = ν (e m)`. -/
@[ext] structure LFuzzyLinearEquiv (μ : LFuzzySubmodule A M L) (ν : LFuzzySubmodule A N L) where
  /-- The underlying `A`-linear isomorphism `M ≃ₗ[A] N`. -/
  toLinearEquiv : M ≃ₗ[A] N
  /-- Exact grade preservation `μ m = ν (toLinearEquiv m)`. -/
  map_eq' : ∀ m : M, μ m = ν (toLinearEquiv m)

namespace LFuzzyLinearEquiv

instance instCoeFun {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L} :
    CoeFun (LFuzzyLinearEquiv μ ν) (fun _ ↦ M → N) where coe e := e.toLinearEquiv

theorem map_eq {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) (m : M) : μ m = ν (e m) := e.map_eq' m

/-- Underlying `LFuzzyLinearMap` of an `LFuzzyLinearEquiv`. -/
def toLFuzzyLinearMap {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) : LFuzzyLinearMap μ ν :=
  ⟨e.toLinearEquiv.toLinearMap, fun m ↦ (e.map_eq m).le⟩

/-- Reflexive isomorphism of an $L$-fuzzy submodule. -/
def refl (μ : LFuzzySubmodule A M L) : LFuzzyLinearEquiv μ μ := ⟨LinearEquiv.refl A M, fun _ ↦ rfl⟩
@[simp, grind =] lemma refl_apply (μ : LFuzzySubmodule A M L) (m : M) : refl μ m = m := rfl

/-- Inverse isomorphism of $L$-fuzzy submodules. -/
def symm {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) : LFuzzyLinearEquiv ν μ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_eq' := fun n ↦ by
    have h := e.map_eq (e.toLinearEquiv.symm n)
    change _ = ν (e.toLinearEquiv (e.toLinearEquiv.symm n)) at h
    rw [e.toLinearEquiv.apply_symm_apply] at h; exact h.symm

@[simp, grind =] lemma symm_apply_apply {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) (m : M) : e.symm (e m) = m := e.toLinearEquiv.symm_apply_apply m
@[simp, grind =] lemma apply_symm_apply {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) (n : N) : e (e.symm n) = n := e.toLinearEquiv.apply_symm_apply n

/-- Transitive composition of isomorphisms of $L$-fuzzy submodules. -/
def trans {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L} {ξ : LFuzzySubmodule A P L}
    (e₁ : LFuzzyLinearEquiv μ ν) (e₂ : LFuzzyLinearEquiv ν ξ) : LFuzzyLinearEquiv μ ξ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun m ↦ (e₁.map_eq m).trans (e₂.map_eq (e₁ m))⟩

@[simp, grind =] lemma trans_apply {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    {ξ : LFuzzySubmodule A P L} (e₁ : LFuzzyLinearEquiv μ ν) (e₂ : LFuzzyLinearEquiv ν ξ)
    (m : M) : e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- An isomorphism `e : LFuzzyLinearEquiv μ ν` restricts at every threshold `ℓ : L` to a linear
isomorphism `μ.cutSubmodule ℓ ≃ₗ[A] ν.cutSubmodule ℓ` of upper level-cut submodules. -/
def cutSubmoduleEquiv {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (e : LFuzzyLinearEquiv μ ν) (ℓ : L) : μ.cutSubmodule ℓ ≃ₗ[A] ν.cutSubmodule ℓ where
  toFun x := ⟨e x.1, by rw [LFuzzySubmodule.mem_cutSubmodule_iff, ← e.map_eq]; exact x.2⟩
  invFun y := ⟨e.symm y.1, by rw [LFuzzySubmodule.mem_cutSubmodule_iff, ← e.symm.map_eq]; exact y.2⟩
  map_add' x₁ x₂ := Subtype.ext (map_add e.toLinearEquiv x₁.1 x₂.1)
  map_smul' a x := Subtype.ext (map_smul e.toLinearEquiv a x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp, grind =] lemma coe_cutSubmoduleEquiv_apply {μ : LFuzzySubmodule A M L}
    {ν : LFuzzySubmodule A N L} (e : LFuzzyLinearEquiv μ ν) (ℓ : L) (x : μ.cutSubmodule ℓ) :
    (e.cutSubmoduleEquiv ℓ x : N) = e x.1 := rfl
@[simp, grind =] lemma coe_cutSubmoduleEquiv_symm_apply {μ : LFuzzySubmodule A M L}
    {ν : LFuzzySubmodule A N L} (e : LFuzzyLinearEquiv μ ν) (ℓ : L) (y : ν.cutSubmodule ℓ) :
    ((e.cutSubmoduleEquiv ℓ).symm y : M) = e.symm y.1 := rfl

end LFuzzyLinearEquiv
end Morphisms

namespace LFuzzySubmodule
section MapAndComap

/-- Preimage `f⁻¹(ν)` of an $L$-fuzzy submodule `ν` along `f : M →ₗ[A] N`. -/
def comap {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompleteLattice L]
    (f : M →ₗ[A] N) (ν : LFuzzySubmodule A N L) : LFuzzySubmodule A M L where
  toLFuzzySet := fuzzyComap f ν.toLFuzzySet
  map_zero' := by simp
  map_add_ge' := fun m₁ m₂ ↦ by simpa using ν.map_add_ge (f m₁) (f m₂)
  map_smul_ge' := fun a m ↦ by simpa using ν.map_smul_ge a (f m)

@[simp] theorem toLFuzzySet_comap {A M N L : Type*} [Semiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [CompleteLattice L] (f : M →ₗ[A] N)
    (ν : LFuzzySubmodule A N L) : (ν.comap f).toLFuzzySet = fuzzyComap f ν.toLFuzzySet := rfl
@[simp, grind =] theorem comap_apply {A M N L : Type*} [Semiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [CompleteLattice L] (f : M →ₗ[A] N)
    (ν : LFuzzySubmodule A N L) (m : M) : ν.comap f m = ν (f m) := rfl
@[simp, grind =] theorem comap_id {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    [CompleteLattice L] (μ : LFuzzySubmodule A M L) : μ.comap LinearMap.id = μ := rfl
theorem comap_comp {A M N P L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module A M] [Module A N] [Module A P] [CompleteLattice L]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (ξ : LFuzzySubmodule A P L) :
    ξ.comap (g.comp f) = (ξ.comap g).comap f := rfl
@[simp] theorem cutSubmodule_comap {A M N L : Type*} [Semiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [CompleteLattice L] (f : M →ₗ[A] N)
    (ν : LFuzzySubmodule A N L) (ℓ : L) :
    (ν.comap f).cutSubmodule ℓ = (ν.cutSubmodule ℓ).comap f := rfl

/-- Pushforward `f(μ)` of an $L$-fuzzy submodule `μ` along `f : M →ₗ[A] N` over a completely
distributive lattice `L`. -/
def map {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompletelyDistribLattice L]
    (f : M →ₗ[A] N) (μ : LFuzzySubmodule A M L) : LFuzzySubmodule A N L where
  toLFuzzySet := μ.toLFuzzySet.map f
  map_zero' := by
    rw [eq_top_iff, fuzzyMap_apply_eq_biSup]
    exact le_iSup_of_le 0 (le_iSup_of_le f.map_zero μ.map_zero.ge)
  map_add_ge' := by
    intro n₁ n₂
    rw [fuzzyMap_apply_eq_biSup, fuzzyMap_apply_eq_biSup, fuzzyMap_apply_eq_biSup, iSup_inf_eq]
    refine iSup_le fun m₁ ↦ ?_; rw [iSup_inf_eq]; refine iSup_le fun hm₁ ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun m₂ ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun hm₂ ↦ ?_
    have hsum : f (m₁ + m₂) = n₁ + n₂ := by rw [map_add, hm₁, hm₂]
    exact (μ.map_add_ge m₁ m₂).trans (le_iSup_of_le (m₁ + m₂) (le_iSup_of_le hsum le_rfl))
  map_smul_ge' := by
    intro a n; rw [fuzzyMap_apply_eq_biSup, fuzzyMap_apply_eq_biSup]
    refine iSup_le fun m ↦ iSup_le fun hm ↦ ?_
    have hsmul : f (a • m) = a • n := by rw [map_smul, hm]
    exact (μ.map_smul_ge a m).trans (le_iSup_of_le (a • m) (le_iSup_of_le hsmul le_rfl))

@[simp] theorem toLFuzzySet_map {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompletelyDistribLattice L] (f : M →ₗ[A] N)
    (μ : LFuzzySubmodule A M L) : (μ.map f).toLFuzzySet = μ.toLFuzzySet.map f := rfl
@[simp, grind =] theorem map_apply {A M N L : Type*} [Semiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [CompletelyDistribLattice L] (f : M →ₗ[A] N)
    (μ : LFuzzySubmodule A M L) (n : N) : μ.map f n = sSup (μ '' (f ⁻¹' {n})) := rfl
theorem map_apply_eq_biSup {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompletelyDistribLattice L] (f : M →ₗ[A] N)
    (μ : LFuzzySubmodule A M L) (n : N) : μ.map f n = ⨆ (m : M) (_ : f m = n), μ m :=
  fuzzyMap_apply_eq_biSup f μ.toLFuzzySet n
@[simp, grind =] theorem map_id {A M L : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    [CompletelyDistribLattice L] (μ : LFuzzySubmodule A M L) : μ.map LinearMap.id = μ :=
  toLFuzzySet_injective (FuzzySet.LFuzzySet.map_id μ.toLFuzzySet)
theorem map_comp {A M N P L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module A M] [Module A N] [Module A P] [CompletelyDistribLattice L]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (μ : LFuzzySubmodule A M L) :
    (μ.map f).map g = μ.map (g.comp f) :=
  toLFuzzySet_injective (FuzzySet.LFuzzySet.map_comp f g μ.toLFuzzySet)
theorem map_le_iff_le_comap {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompletelyDistribLattice L] (f : M →ₗ[A] N)
    (μ : LFuzzySubmodule A M L) (ν : LFuzzySubmodule A N L) : μ.map f ≤ ν ↔ μ ≤ ν.comap f :=
  map_le_iff_le_fuzzyComap f μ.toLFuzzySet ν.toLFuzzySet
theorem galoisConnection_map_comap {A M N L : Type*} [Semiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [CompletelyDistribLattice L] (f : M →ₗ[A] N) :
    GaloisConnection (LFuzzySubmodule.map (L := L) f) (LFuzzySubmodule.comap f) :=
  fun μ ν ↦ map_le_iff_le_comap f μ ν

/-- Pushing `μ` forward along a linear equivalence `e : M ≃ₗ[A] N` yields an isomorphic $L$-fuzzy
submodule. -/
def equivMapOfLinearEquiv {A M N L : Type*} [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module A M] [Module A N] [CompletelyDistribLattice L] (e : M ≃ₗ[A] N)
    (μ : LFuzzySubmodule A M L) : LFuzzyLinearEquiv μ (μ.map e.toLinearMap) where
  toLinearEquiv := e
  map_eq' := fun m ↦ by
    symm; rw [map_apply_eq_biSup]
    refine le_antisymm (iSup_le fun m' ↦ iSup_le fun hm' ↦ ?_)
      (le_iSup_of_le m (le_iSup_of_le rfl le_rfl))
    have heq : m' = m := e.injective hm'; exact heq ▸ le_rfl

end MapAndComap
end LFuzzySubmodule

section Quotients
variable {A M L : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Crisp submodule `⟨μ^*⟩ = Submodule.span A (fuzzySupport μ.toLFuzzySet)` generated by `μ^*`. -/
def LFuzzySubmodule.supportSpan [CompleteLattice L] (μ : LFuzzySubmodule A M L) : Submodule A M :=
  Submodule.span A (fuzzySupport μ.toLFuzzySet)
lemma LFuzzySubmodule.supportSpan_def [CompleteLattice L] (μ : LFuzzySubmodule A M L) :
    μ.supportSpan = Submodule.span A (fuzzySupport μ.toLFuzzySet) := rfl
theorem LFuzzySubmodule.subset_supportSpan [CompleteLattice L] (μ : LFuzzySubmodule A M L) :
    fuzzySupport μ.toLFuzzySet ⊆ (μ.supportSpan : Set M) := Submodule.subset_span
theorem LFuzzySubmodule.supportSpan_mono [CompleteLattice L] {μ ν : LFuzzySubmodule A M L}
    (h : μ ≤ ν) : μ.supportSpan ≤ ν.supportSpan :=
  Submodule.span_mono fun _ hm ↦ hm.trans_le (h _)
@[simp] theorem LFuzzySubmodule.supportSpan_eq_supportSubmodule [CompleteLattice L]
    (μ : LFuzzySubmodule A M L) (h0 : InfPrime (⊥ : L)) :
    μ.supportSpan = μ.supportSubmodule h0 := by
  rw [supportSpan_def, ← coe_supportSubmodule μ h0, Submodule.span_eq]

/-- Carrier quotient module `⟨ν^*⟩ / ⟨μ^*⟩` of numerator `ν` with respect to denominator `μ`. -/
abbrev LFuzzyQuotientCarrier [CompleteLattice L] (ν μ : LFuzzySubmodule A M L) : Type _ :=
  ν.supportSpan ⧸ μ.supportSpan.comap ν.supportSpan.subtype

namespace LFuzzySubmodule
variable [CompletelyDistribLattice L]

/-- Quotient $L$-fuzzy submodule `ν / μ` (`ν.quotient μ`) on `LFuzzyQuotientCarrier ν μ`
(`⟨ν^*⟩ / ⟨μ^*⟩`), with first argument `ν` as numerator and second argument `μ` as denominator. -/
def quotient (ν μ : LFuzzySubmodule A M L) : LFuzzySubmodule A (LFuzzyQuotientCarrier ν μ) L :=
  (ν.comap ν.supportSpan.subtype).map (Submodule.mkQ (μ.supportSpan.comap ν.supportSpan.subtype))
lemma quotient_def (ν μ : LFuzzySubmodule A M L) :
    ν.quotient μ = (ν.comap ν.supportSpan.subtype).map
      (Submodule.mkQ (μ.supportSpan.comap ν.supportSpan.subtype)) := rfl

theorem quotient_mk_apply_subtype (ν μ : LFuzzySubmodule A M L) (m : ν.supportSpan) :
    ν.quotient μ (Submodule.Quotient.mk m) =
      ⨆ (n : ν.supportSpan) (_ : (n : M) - (m : M) ∈ μ.supportSpan), ν n := by
  rw [quotient_def, map_apply_eq_biSup]; refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
    have heq : Submodule.Quotient.mk (p := μ.supportSpan.comap ν.supportSpan.subtype) n =
        Submodule.Quotient.mk m := hn
    exact le_iSup_of_le n (le_iSup_of_le (by simpa [Submodule.Quotient.eq] using heq) le_rfl)
  · refine iSup_le fun n ↦ iSup_le fun hmem ↦ ?_
    have hn : Submodule.mkQ (μ.supportSpan.comap ν.supportSpan.subtype) n =
        Submodule.Quotient.mk m := by
      change Submodule.Quotient.mk n = Submodule.Quotient.mk m
      simpa [Submodule.Quotient.eq] using hmem
    exact le_iSup_of_le n (le_iSup_of_le hn le_rfl)

/-- Ambient coset evaluation formula for `ν.quotient μ` when `h : μ ≤ ν`:
`ν.quotient μ [m] = ⨆ (n : M) (_ : n - m ∈ μ.supportSpan), ν n`. -/
theorem quotient_mk_apply {ν μ : LFuzzySubmodule A M L} (h : μ ≤ ν) (m : ν.supportSpan) :
    ν.quotient μ (Submodule.Quotient.mk m) =
      ⨆ (n : M) (_ : n - (m : M) ∈ μ.supportSpan), ν n := by
  rw [quotient_mk_apply_subtype]
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun hmem ↦
    le_iSup_of_le (n : M) (le_iSup_of_le hmem le_rfl)) ?_
  refine iSup_le fun n ↦ iSup_le fun hmem ↦ ?_
  have hn_supp : n ∈ ν.supportSpan := by
    simpa using ν.supportSpan.add_mem (supportSpan_mono h hmem) m.2
  exact le_iSup_of_le ⟨n, hn_supp⟩ (le_iSup_of_le hmem le_rfl)

theorem quotient_mk_apply_eq_sSup {ν μ : LFuzzySubmodule A M L} (h : μ ≤ ν) (m : ν.supportSpan) :
    ν.quotient μ (Submodule.Quotient.mk m) =
      sSup (ν '' {n : M | n - (m : M) ∈ μ.supportSpan}) := by
  rw [quotient_mk_apply h, sSup_image]; rfl

/-- Denominator-value independence: if `μ₁.supportSpan = μ₂.supportSpan`, the canonical quotient
equivalence gives `LFuzzyLinearEquiv (ν.quotient μ₁) (ν.quotient μ₂)` preserving every coset grade.
-/
def quotientEquivOfSupportSpanEq (ν : LFuzzySubmodule A M L) {μ₁ μ₂ : LFuzzySubmodule A M L}
    (hsupp : μ₁.supportSpan = μ₂.supportSpan) :
    LFuzzyLinearEquiv (ν.quotient μ₁) (ν.quotient μ₂) where
  toLinearEquiv := Submodule.quotEquivOfEq _ _
    (congr_arg (fun B : Submodule A M ↦ B.comap ν.supportSpan.subtype) hsupp)
  map_eq' := fun q ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ν.quotient μ₁ (Submodule.Quotient.mk m) = ν.quotient μ₂ (Submodule.Quotient.mk m)
    simp only [quotient_mk_apply_subtype, hsupp]

@[simp, grind =] theorem quotient_mk_eq_of_supportSpan_eq (ν : LFuzzySubmodule A M L)
    {μ₁ μ₂ : LFuzzySubmodule A M L} (hsupp : μ₁.supportSpan = μ₂.supportSpan)
    (m : ν.supportSpan) :
    (quotientEquivOfSupportSpanEq ν hsupp) (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk m := rfl

/-- Canonical linear equivalence `LFuzzyQuotientCarrier ν μ ≃ₗ[A] (Z ⧸ B.comap Z.subtype)`
induced by `ν.supportSpan = Z` and `μ.supportSpan = B`. -/
def quotientCarrierEquivOfEq {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) :
    LFuzzyQuotientCarrier ν μ ≃ₗ[A] (Z ⧸ B.comap Z.subtype) :=
  Submodule.Quotient.equiv (μ.supportSpan.comap ν.supportSpan.subtype) (B.comap Z.subtype)
    (LinearEquiv.ofEq ν.supportSpan Z hZ) (by
      ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hB ▸ ((congr_arg Subtype.val hxy) ▸ hy),
        fun hx ↦ ⟨⟨x.1, hZ.symm ▸ x.2⟩, hB.symm ▸ hx, rfl⟩⟩)

@[simp] lemma quotientCarrierEquivOfEq_mk {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) (m : ν.supportSpan) :
    quotientCarrierEquivOfEq ν μ hZ hB (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨m.1, hZ ▸ m.2⟩ := rfl

/-- Transport of `ν.quotient μ` along `ν.supportSpan = Z` and `μ.supportSpan = B` to an $L$-fuzzy
submodule on `Z ⧸ B.comap Z.subtype`. -/
def quotientOfSupportSpanEq {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) :
    LFuzzySubmodule A (Z ⧸ B.comap Z.subtype) L :=
  (ν.quotient μ).map (quotientCarrierEquivOfEq ν μ hZ hB).toLinearMap

/-- Canonical `LFuzzyLinearEquiv` between `ν.quotient μ` and `ν.quotientOfSupportSpanEq μ hZ hB`.
-/
def quotientEquivOfEq {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) :
    LFuzzyLinearEquiv (ν.quotient μ) (ν.quotientOfSupportSpanEq μ hZ hB) :=
  equivMapOfLinearEquiv (quotientCarrierEquivOfEq ν μ hZ hB) (ν.quotient μ)

/-- Evaluation formula for `ν.quotientOfSupportSpanEq μ hZ hB` at any `q : Z ⧸ B.comap Z.subtype`.
-/
theorem quotientOfSupportSpanEq_apply {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) (q : Z ⧸ B.comap Z.subtype) :
    ν.quotientOfSupportSpanEq μ hZ hB q = ⨆ (z : Z) (_ : Submodule.Quotient.mk z = q), ν z := by
  obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let m₀ : ν.supportSpan := ⟨z₀.1, hZ.symm ▸ z₀.2⟩
  have hmk : Submodule.Quotient.mk (p := B.comap Z.subtype) z₀ =
      quotientCarrierEquivOfEq ν μ hZ hB (Submodule.Quotient.mk m₀) := rfl
  have hval : ν.quotientOfSupportSpanEq μ hZ hB (Submodule.Quotient.mk z₀) =
      ν.quotient μ (Submodule.Quotient.mk m₀) := by
    rw [hmk]; exact ((quotientEquivOfEq ν μ hZ hB).map_eq (Submodule.Quotient.mk m₀)).symm
  rw [hval, quotient_mk_apply_subtype]; refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ iSup_le fun hmem ↦ ?_
    let z : Z := ⟨n.1, hZ ▸ n.2⟩
    have hz : Submodule.Quotient.mk (p := B.comap Z.subtype) z = Submodule.Quotient.mk z₀ := by
      rw [Submodule.Quotient.eq]; exact hB ▸ hmem
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
    let n : ν.supportSpan := ⟨z.1, hZ.symm ▸ z.2⟩
    have hz' : (z : M) - (z₀ : M) ∈ B := by simpa [Submodule.Quotient.eq] using hz
    exact le_iSup_of_le n (le_iSup_of_le (hB.symm ▸ hz') le_rfl)

/-- Ambient coset formula for `ν.quotientOfSupportSpanEq μ hZ hB` when `B ≤ Z`. -/
theorem quotientOfSupportSpanEq_mk_apply {Z B : Submodule A M} (ν μ : LFuzzySubmodule A M L)
    (hZ : ν.supportSpan = Z) (hB : μ.supportSpan = B) (hBZ : B ≤ Z) (z : Z) :
    ν.quotientOfSupportSpanEq μ hZ hB (Submodule.Quotient.mk z) =
      ⨆ (n : M) (_ : n - (z : M) ∈ B), ν n := by
  rw [quotientOfSupportSpanEq_apply]; refine le_antisymm ?_ ?_
  · refine iSup_le fun z' ↦ iSup_le fun hz' ↦ ?_
    exact le_iSup_of_le (z' : M) (le_iSup_of_le (by simpa [Submodule.Quotient.eq] using hz') le_rfl)
  · refine iSup_le fun n ↦ iSup_le fun hmem ↦ ?_
    have hnZ : n ∈ Z := by simpa using Z.add_mem (hBZ hmem) z.2
    have hz' : Submodule.Quotient.mk (p := B.comap Z.subtype) ⟨n, hnZ⟩ =
        Submodule.Quotient.mk z := by simpa [Submodule.Quotient.eq] using hmem
    exact le_iSup_of_le ⟨n, hnZ⟩ (le_iSup_of_le hz' le_rfl)

end LFuzzySubmodule
end Quotients
end HomomorphismsAndQuotients

/-! ### Betti Rank Cut Functor and Invariant-Factor Distinguishability over a PID -/

section BettiRankCutFunctor

/-- Over a principal ideal domain `D`, any injective linear map `f : M₁ →ₗ[D] M₂` into a finitely
generated `D`-module `M₂` satisfies `pidBettiNumber D M₁ ≤ pidBettiNumber D M₂`. -/
theorem pidBettiNumber_le_of_injective {D M₁ M₂ : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M₁] [AddCommGroup M₂] [Module D M₁] [Module D M₂]
    [Module.Finite D M₂] (f : M₁ →ₗ[D] M₂) (hf : Function.Injective f) :
    pidBettiNumber D M₁ ≤ pidBettiNumber D M₂ := by
  have hnoeth : IsNoetherian D M₂ := isNoetherian_of_isNoetherianRing_of_finite D M₂
  have _ : Module.Finite D (LinearMap.range f) :=
    Module.Finite.iff_fg.mpr (hnoeth.noetherian (LinearMap.range f))
  have _ : Module.Finite D M₁ := Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm
  let Q₁ := M₁ ⧸ Submodule.torsion D M₁
  let Q₂ := M₂ ⧸ Submodule.torsion D M₂
  have hle_torsion : Submodule.torsion D M₁ ≤ (Submodule.torsion D M₂).comap f := by
    rintro x ⟨c, hc⟩
    have hc' : (c : D) • x = 0 := hc
    exact ⟨c, by change (c : D) • f x = 0; rw [← f.map_smul, hc', f.map_zero]⟩
  let φ : Q₁ →ₗ[D] Q₂ := Submodule.mapQ (Submodule.torsion D M₁) (Submodule.torsion D M₂) f
    hle_torsion
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq0 : Submodule.Quotient.mk (p := Submodule.torsion D M₂) (f x) = 0 := hq
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
    have hc' : (c : D) • f x = 0 := hc
    have hcx : c • x = 0 := hf (by change f ((c : D) • x) = f 0; rw [f.map_smul, hc', f.map_zero])
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, hcx⟩
  obtain ⟨m, bQ₂⟩ := Module.basisOfFiniteTypeTorsionFree' (R := D) (M := Q₂)
  obtain ⟨n, _, bRange, emb, _, _⟩ := (LinearMap.range φ).smithNormalForm bQ₂
  let bQ₁ : Module.Basis (Fin n) D Q₁ := bRange.map (LinearEquiv.ofInjective φ hφ_inj).symm
  rw [pidBettiNumber_def, pidBettiNumber_def, Module.finrank_eq_card_basis bQ₁,
    Module.finrank_eq_card_basis bQ₂, Fintype.card_fin, Fintype.card_fin]
  simpa using Fintype.card_le_of_embedding emb

/-- Monotonicity of Betti rank across submodules of a finitely generated module over a PID. -/
theorem pidBettiNumber_mono {D M : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [AddCommGroup M] [Module D M] [Module.Finite D M] {N₁ N₂ : Submodule D M} (h : N₁ ≤ N₂) :
    pidBettiNumber D N₁ ≤ pidBettiNumber D N₂ := by
  have hnoeth : IsNoetherian D M := isNoetherian_of_isNoetherianRing_of_finite D M
  have _ : Module.Finite D N₂ := Module.Finite.iff_fg.mpr (hnoeth.noetherian N₂)
  exact pidBettiNumber_le_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Covariant Betti-rank functor `(Submodule D M, ≤) ⥤ (ℕ, ≤)` over a PID `D`. -/
noncomputable def submoduleBettiRankFunctor (D M : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M] :
    CategoryTheory.Functor (Submodule D M) ℕ where
  obj N := pidBettiNumber D N
  map f := CategoryTheory.homOfLE (pidBettiNumber_mono (CategoryTheory.leOfHom f))

@[simp, grind =] lemma submoduleBettiRankFunctor_obj {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M]
    (N : Submodule D M) : (submoduleBettiRankFunctor D M).obj N = pidBettiNumber D N := rfl

namespace LFuzzySubmodule

theorem rankCut_antitone {D M L : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [AddCommGroup M] [Module D M] [Module.Finite D M] [CompleteLattice L]
    (μ : LFuzzySubmodule D M L) :
    Antitone (fun ℓ : L ↦ pidBettiNumber D (μ.cutSubmodule ℓ)) :=
  fun _ _ h ↦ pidBettiNumber_mono (μ.cutSubmodule_antitone h)

/-- Contravariant Betti-rank cut functor `rank cut(μ) : Lᵒᵖ ⥤ ℕ` sending `ℓ` to
`pidBettiNumber D (μ.cutSubmodule ℓ)`. -/
noncomputable def rankCutFunctor {D M L : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M] [CompleteLattice L]
    (μ : LFuzzySubmodule D M L) : CategoryTheory.Functor Lᵒᵖ ℕ where
  obj ℓ := pidBettiNumber D (μ.cutSubmodule (Opposite.unop ℓ))
  map f := CategoryTheory.homOfLE (μ.rankCut_antitone (CategoryTheory.leOfHom f.unop))

@[simp, grind =] lemma rankCutFunctor_obj {D M L : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M] [CompleteLattice L]
    (μ : LFuzzySubmodule D M L) (ℓ : Lᵒᵖ) :
    μ.rankCutFunctor.obj ℓ = pidBettiNumber D (μ.cutSubmodule (Opposite.unop ℓ)) := rfl

theorem rankCutFunctor_eq_comp {D M L : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [AddCommGroup M] [Module D M] [Module.Finite D M] [CompleteLattice L]
    (μ : LFuzzySubmodule D M L) :
    μ.rankCutFunctor = μ.cutSubmoduleFunctor.comp (submoduleBettiRankFunctor D M) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem rankCut_eq_of_equiv {D M N L : Type*} [CommRing D] [AddCommGroup M] [AddCommGroup N]
    [Module D M] [Module D N] [CompleteLattice L]
    {μ : LFuzzySubmodule D M L} {ν : LFuzzySubmodule D N L}
    (e : LFuzzyLinearEquiv μ ν) (ℓ : L) :
    pidBettiNumber D (μ.cutSubmodule ℓ) = pidBettiNumber D (ν.cutSubmodule ℓ) :=
  pidBettiNumber_congr (e.cutSubmoduleEquiv ℓ)

/-- Isomorphism invariance of `rankCutFunctor` and pointwise Betti-rank cuts. -/
theorem rankCutFunctor_eq_of_equiv {D M N L : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [AddCommGroup N] [Module D M] [Module D N]
    [Module.Finite D M] [Module.Finite D N] [CompleteLattice L]
    {μ : LFuzzySubmodule D M L} {ν : LFuzzySubmodule D N L}
    (h : Nonempty (LFuzzyLinearEquiv μ ν)) :
    μ.rankCutFunctor = ν.rankCutFunctor ∧
      ∀ ℓ : L, pidBettiNumber D (μ.cutSubmodule ℓ) = pidBettiNumber D (ν.cutSubmodule ℓ) := by
  obtain ⟨e⟩ := h
  exact ⟨CategoryTheory.Functor.ext (fun ℓ ↦ rankCut_eq_of_equiv e (Opposite.unop ℓ))
    (fun _ _ _ ↦ Subsingleton.elim _ _), rankCut_eq_of_equiv e⟩

end LFuzzySubmodule

/-- Contrapositive level-cut distinguishability for non-isomorphic upper level cuts. -/
theorem isEmpty_lFuzzyLinearEquiv_of_cutSubmodule_noniso {A M N L : Type*} [Semiring A]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module A N] [CompleteLattice L]
    {μ : LFuzzySubmodule A M L} {ν : LFuzzySubmodule A N L}
    (h : ∃ ℓ : L, IsEmpty (μ.cutSubmodule ℓ ≃ₗ[A] ν.cutSubmodule ℓ)) :
    IsEmpty (LFuzzyLinearEquiv μ ν) :=
  let ⟨ℓ, hℓ⟩ := h; ⟨fun e ↦ hℓ.false (e.cutSubmoduleEquiv ℓ)⟩

/-- Contrapositive Betti-rank distinguishability: distinct level-cut Betti ranks imply
non-isomorphic $L$-fuzzy submodules. -/
theorem isEmpty_lFuzzyLinearEquiv_of_ne_pidBettiNumber {D M N L : Type*} [CommRing D]
    [AddCommGroup M] [AddCommGroup N] [Module D M] [Module D N] [CompleteLattice L]
    {μ : LFuzzySubmodule D M L} {ν : LFuzzySubmodule D N L}
    (h : ∃ ℓ : L, pidBettiNumber D (μ.cutSubmodule ℓ) ≠ pidBettiNumber D (ν.cutSubmodule ℓ)) :
    IsEmpty (LFuzzyLinearEquiv μ ν) :=
  let ⟨ℓ, hne⟩ := h; ⟨fun e ↦ hne (LFuzzySubmodule.rankCut_eq_of_equiv e ℓ)⟩

/-- Contrapositive invariant-factor distinguishability over a PID: if at some threshold `ℓ : L`
the cut submodules `μ.cutSubmodule ℓ` and `ν.cutSubmodule ℓ` admit invariant-factor decompositions
with different Betti numbers or non-associate invariant-factor sequences, then `μ` and `ν` are not
isomorphic as $L$-fuzzy submodules. -/
theorem isEmpty_lFuzzyLinearEquiv_of_ne_invariantFactors {D M N L : Type*} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] [AddCommGroup M] [AddCommGroup N] [Module D M]
    [Module D N] [CompleteLattice L] {μ : LFuzzySubmodule D M L} {ν : LFuzzySubmodule D N L}
    (ℓ : L) {β₁ β₂ m₁ m₂ : ℕ} {a₁ : Fin m₁ → D} {a₂ : Fin m₂ → D}
    (ha₁_ne : ∀ j : Fin m₁, a₁ j ≠ 0) (ha₁_nu : ∀ j : Fin m₁, ¬ IsUnit (a₁ j))
    (ha₁_dvd : ∀ i j : Fin m₁, i ≤ j → a₁ i ∣ a₁ j)
    (ha₂_ne : ∀ k : Fin m₂, a₂ k ≠ 0) (ha₂_nu : ∀ k : Fin m₂, ¬ IsUnit (a₂ k))
    (ha₂_dvd : ∀ i k : Fin m₂, i ≤ k → a₂ i ∣ a₂ k)
    (e₁ : μ.cutSubmodule ℓ ≃ₗ[D]
      (Fin β₁ → D) × DirectSum (Fin m₁) fun j ↦ D ⧸ Ideal.span {a₁ j})
    (e₂ : ν.cutSubmodule ℓ ≃ₗ[D]
      (Fin β₂ → D) × DirectSum (Fin m₂) fun k ↦ D ⧸ Ideal.span {a₂ k})
    (hne : β₁ ≠ β₂ ∨ ¬ ∃ hm : m₁ = m₂, ∀ j : Fin m₁, Associated (a₁ j) (a₂ (finCongr hm j))) :
    IsEmpty (LFuzzyLinearEquiv μ ν) := by
  refine isEmpty_lFuzzyLinearEquiv_of_cutSubmodule_noniso ⟨ℓ, ⟨fun ecut ↦ ?_⟩⟩
  have ecomp := e₁.symm.trans (ecut.trans e₂)
  obtain ⟨hβ, hm, hassoc⟩ := invariantFactor_decomposition_unique
    ha₁_ne ha₁_nu ha₁_dvd ha₂_ne ha₂_nu ha₂_dvd ecomp
  rcases hne with hneβ | hneTors
  · exact hneβ hβ
  · exact hneTors ⟨hm, fun j ↦ (hassoc j).1⟩

/-! #### Benchmark Sanity Check on `axesFuzzySubspace` -/

/-- Exact Betti-rank cuts of `axesFuzzySubspace`: `2` at `(false, false)`, `1` at `(true, false)`,
and `0` at `(true, true)`. -/
theorem rankCut_axesFuzzySubspace :
    pidBettiNumber ℝ (axesFuzzySubspace.cutSubmodule (false, false)) = 2 ∧
      pidBettiNumber ℝ (axesFuzzySubspace.cutSubmodule (true, false)) = 1 ∧
      pidBettiNumber ℝ (axesFuzzySubspace.cutSubmodule (true, true)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hbot : (false, false) = (⊥ : Bool × Bool) := rfl
    rw [hbot, LFuzzySubmodule.cutSubmodule_bot, pidBettiNumber_eq_finrank_of_field,
      (LinearEquiv.ofTop (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) rfl).finrank_eq,
      finrank_euclideanSpace_fin]
  · rw [pidBettiNumber_eq_finrank_of_field]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hspan : axesFuzzySubspace.cutSubmodule (true, false) = Submodule.span ℝ {e₀} := by
      ext v; rw [LFuzzySubmodule.mem_cutSubmodule_iff, axesFuzzySubspace_apply_eq_decide,
        Submodule.mem_span_singleton]; classical
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
      · have hv1 : v 1 = 0 := of_decide_eq_true (top_unique hv.1)
        ext i; fin_cases i <;> simp [e₀, hv1]
      · rw [← hc]; have hc1 : (c • e₀) 1 = 0 := by simp [e₀]
        exact ⟨by simp [hc1], Bool.false_le _⟩
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h; simp [e₀] at h0
    rw [hspan, finrank_span_singleton he₀_ne]
  · have htop : axesFuzzySubspace.cutSubmodule (true, true) = ⊥ := by
      ext v; rw [LFuzzySubmodule.mem_cutSubmodule_iff, axesFuzzySubspace_apply_eq_decide,
        Submodule.mem_bot]; classical
      refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv]; exact ⟨by simp, by simp⟩⟩
      have hv1 : v 1 = 0 := of_decide_eq_true (top_unique hv.1)
      have hv0 : v 0 = 0 := of_decide_eq_true (top_unique hv.2)
      ext i; fin_cases i <;> [exact hv0; exact hv1]
    rw [htop, pidBettiNumber_eq_finrank_of_field, finrank_bot]

/-- `axesFuzzySubspace` is non-isomorphic to both `⊤` and `⊥` via `rankCutFunctor`. -/
theorem noniso_axesFuzzySubspace_top_and_bot :
    IsEmpty (LFuzzyLinearEquiv axesFuzzySubspace
      (⊤ : LFuzzySubmodule ℝ (EuclideanSpace ℝ (Fin 2)) (Bool × Bool))) ∧
    IsEmpty (LFuzzyLinearEquiv axesFuzzySubspace
      (⊥ : LFuzzySubmodule ℝ (EuclideanSpace ℝ (Fin 2)) (Bool × Bool))) := by
  obtain ⟨_, hmid, htop⟩ := rankCut_axesFuzzySubspace
  refine ⟨isEmpty_lFuzzyLinearEquiv_of_ne_pidBettiNumber ⟨(true, true), ?_⟩,
    isEmpty_lFuzzyLinearEquiv_of_ne_pidBettiNumber ⟨(true, false), ?_⟩⟩
  · rw [htop]
    have htop_cut : (⊤ : LFuzzySubmodule ℝ (EuclideanSpace ℝ (Fin 2)) (Bool × Bool)).cutSubmodule
        (true, true) = ⊤ := by ext v; simp
    rw [htop_cut, pidBettiNumber_eq_finrank_of_field,
      (LinearEquiv.ofTop (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) rfl).finrank_eq,
      finrank_euclideanSpace_fin]; decide
  · rw [hmid]
    have hbot_cut : (⊥ : LFuzzySubmodule ℝ (EuclideanSpace ℝ (Fin 2)) (Bool × Bool)).cutSubmodule
        (true, false) = ⊥ := by
      ext v; rw [LFuzzySubmodule.mem_cutSubmodule_iff, Submodule.mem_bot]
      refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv]; simp⟩
      by_contra hne; rw [LFuzzySubmodule.bot_apply_of_ne_zero hne] at hv
      exact absurd hv.1 (by decide)
    rw [hbot_cut, pidBettiNumber_eq_finrank_of_field, finrank_bot]; decide

end BettiRankCutFunctor
end Papers.arxiv_2604_08166
