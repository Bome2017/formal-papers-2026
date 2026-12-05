module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ambar Dubey, Tushar Singh, Shiv Datt Kumar,
"On Z-Noetherian Rings", arXiv:2610.16178v1, https://arxiv.org/abs/2610.16178. Original paper
copyright (c) 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.16178/README.md. -/

public import Mathlib.Order.Irreducible
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Localization.Defs
public import Papers.arxiv_2610_16178.Defs

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.Localization.Ideal

/-!
# Primary Decomposition and Localization of $Z$-Noetherian Rings

This module formalizes primary decomposition of ideals contained in the set of zero divisors $Z(R)$
and stability under localization at multiplicative subsets disjoint from $Z(R)$ from Ambar Dubey,
Tushar Singh, and Shiv Datt Kumar, *On $Z$-Noetherian Rings* (`arXiv:2610.16178v1`).

Over a $Z$-Noetherian commutative ring $R$, we show that every inf-irreducible (equivalently,
intersection-irreducible) ideal contained in $Z(R)$ (`Ring.zeroDivisors R`) is primary via ascending
chains of colon ideals, deduce that whenever $Z(R)$ is an ideal (in which case it is automatically
prime) every ideal contained in $Z(R)$ decomposes as a finite intersection of primary ideals, verify
the hypotheses and primary decomposition on the non-domain $\mathbb{Z}/4\mathbb{Z}$, and establish
$Z(S^{-1}R) = S^{-1}Z(R)$ together with preservation of `Ring.IsZNoetherian` under localization at
any multiplicative submonoid $S \subseteq R$ satisfying $S \cap Z(R) = \emptyset$.

## Main declarations

* `Ideal.infIrred_iff_of_subset_zeroDivisors`: equivalence of `InfIrred I` with binary intersection
  irreducibility for ideals $I \subseteq Z(R)$.
* `Ideal.isPrimary_of_infIrred_of_subset_zeroDivisors`,
  `Ideal.isPrimary_of_inter_irred_of_subset_zeroDivisors`: every irreducible ideal contained in
  $Z(R)$ over a $Z$-Noetherian commutative ring is primary.
* `Ideal.isPrime_of_coe_eq_zeroDivisors`,
  `Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors`,
  `Ideal.exists_primary_decomposition_of_subset_zeroDivisors`: primality of $Z(R)$ when it forms an
  ideal and existence of finite primary decompositions for ideals $I \subseteq Z(R)$ in
  $Z$-Noetherian commutative rings.
* `Ring.isZNoetherian_zmod_four`, `Ideal.coe_span_two_eq_zeroDivisors_zmod_four`,
  `Ideal.exists_coe_eq_zeroDivisors_zmod_four`, `Ideal.isPrimary_bot_zmod_four`,
  `Ideal.not_isPrime_bot_zmod_four`, `Ideal.primary_decomposition_bot_zmod_four`,
  `Ideal.exists_finset_inf_isPrimary_bot_zmod_four`: non-degenerate intended-domain verification on
  `ZMod 4`.
* `IsLocalization.mk'_mem_zeroDivisors_iff`, `IsLocalization.algebraMap_mem_zeroDivisors_iff`,
  `IsLocalization.zeroDivisors_eq`, `Localization.zeroDivisors_eq`: characterization of zero
  divisors in localizations $S^{-1}R$ when $S \cap Z(R) = \emptyset$.
* `IsLocalization.isZNoetherian`, `IsLocalization.isZNoetherian_of_inter_eq_empty`,
  `Localization.isZNoetherian`, `Localization.isZNoetherian_of_inter_eq_empty`: localization of a
  $Z$-Noetherian commutative ring at a multiplicative submonoid disjoint from $Z(R)$ is
  $Z$-Noetherian.

## Source correspondence

* `\label{j2}` (`Z-Noetherian_Ring.tex`, lines 144–159):
  `Ideal.infIrred_iff_of_subset_zeroDivisors`,
  `Ideal.isPrimary_of_infIrred_of_subset_zeroDivisors`,
  `Ideal.isPrimary_of_inter_irred_of_subset_zeroDivisors`.
* `\label{sp}` (`Z-Noetherian_Ring.tex`, lines 163–172):
  `Ideal.isPrime_of_coe_eq_zeroDivisors`,
  `Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors`,
  `Ideal.exists_primary_decomposition_of_subset_zeroDivisors`,
  `Ring.isZNoetherian_zmod_four`,
  `Ideal.coe_span_two_eq_zeroDivisors_zmod_four`,
  `Ideal.exists_coe_eq_zeroDivisors_zmod_four`,
  `Ideal.isPrimary_bot_zmod_four`,
  `Ideal.not_isPrime_bot_zmod_four`,
  `Ideal.primary_decomposition_bot_zmod_four`,
  `Ideal.exists_finset_inf_isPrimary_bot_zmod_four`.
* Section 2 Localization Theorem (`Z-Noetherian_Ring.tex`, lines 180–189):
  `IsLocalization.mk'_mem_zeroDivisors_iff`,
  `IsLocalization.algebraMap_mem_zeroDivisors_iff`,
  `IsLocalization.zeroDivisors_eq`,
  `Localization.zeroDivisors_eq`,
  `IsLocalization.isZNoetherian`,
  `IsLocalization.isZNoetherian_of_inter_eq_empty`,
  `Localization.isZNoetherian`,
  `Localization.isZNoetherian_of_inter_eq_empty`.

## Formalization notes

* Proof-step note on `\label{sp}` (`arXiv:2610.16178v1`, line 171): the theorem statement holds
  unconditionally (`Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors`), whereas the
  intermediate assertion that $I \subsetneq K$ forces $I \subsetneq K \cap Z(R)$ need not hold
  (counterexample on $\mathbb{Q}[x, y]/(x^2, x y)$ in
  `Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness`; see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.«arxiv_2610_16178»

section IrreducibleIsPrimary

namespace Ideal

/-- An ideal $I$ of a commutative semiring $R$ whose carrier is contained in `Ring.zeroDivisors R`
is inf-irreducible if and only if every binary intersection decomposition $K \sqcap L = I$ is
trivial ($K = I$ or $L = I$). -/
theorem infIrred_iff_of_subset_zeroDivisors {R : Type*} [CommSemiring R] {I : Ideal R}
    (hIZ : (I : Set R) ⊆ Ring.zeroDivisors R) :
    InfIrred I ↔ ∀ ⦃K L : Ideal R⦄, K ⊓ L = I → K = I ∨ L = I := by
  have hnotmax : ¬ IsMax I := by
    rw [isMax_iff_eq_top]
    exact ne_top_of_subset_zeroDivisors hIZ
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnotmax, h⟩⟩

section CommRing

variable {R : Type*} [CommRing R]

private def colonPowSuccOrderHom (I : Ideal R) (u : R) : ℕ →o Ideal R where
  toFun n := I.colon {u ^ (n + 1)}
  monotone' n m hnm r hr := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
    have hexp : m + 1 = (m - n) + (n + 1) := by omega
    rw [hexp, pow_add, ← mul_assoc, mul_comm r (u ^ (m - n)), mul_assoc]
    exact I.mul_mem_left (u ^ (m - n)) hr

private lemma colonPowSuccOrderHom_apply (I : Ideal R) (u : R) (n : ℕ) :
    colonPowSuccOrderHom I u n = I.colon {u ^ (n + 1)} :=
  rfl

private theorem inf_sup_span_eq_of_mul_mem_of_colon_eq {I : Ideal R} {u v : R} {N : ℕ}
    (huv : u * v ∈ I) (hcol : I.colon {u ^ N} = I.colon {u ^ (N + 1)}) :
    (I ⊔ Ideal.span {u ^ N}) ⊓ (I ⊔ Ideal.span {v}) = I := by
  refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (le_inf le_sup_left le_sup_left)
  obtain ⟨i₁, hi₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hx1
  obtain ⟨i₂, hi₂, y₂, hy₂, heq⟩ := Submodule.mem_sup.mp hx2
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy₁
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy₂
  have hmul : u * (i₁ + r * u ^ N) ∈ I := by
    rw [← heq, mul_add, ← mul_assoc, mul_comm u s, mul_assoc]
    exact I.add_mem (I.mul_mem_left u hi₂) (I.mul_mem_left s huv)
  rw [mul_add, ← mul_assoc, mul_comm u r, mul_assoc, ← pow_succ'] at hmul
  have hr_succ : r ∈ I.colon {u ^ (N + 1)} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (I.add_mem_iff_right (I.mul_mem_left u hi₁)).mp hmul
  rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul] at hr_succ
  exact I.add_mem hi₁ hr_succ

/-- In a $Z$-Noetherian commutative ring $R$, every inf-irreducible ideal $I$ whose carrier is
contained in `Ring.zeroDivisors R` is primary. -/
theorem isPrimary_of_infIrred_of_subset_zeroDivisors [Ring.IsZNoetherian R] {I : Ideal R}
    (hIZ : (I : Set R) ⊆ Ring.zeroDivisors R) (hI : InfIrred I) : I.IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨hI.ne_top, fun {b a} hba ↦ ?_⟩
  have hab : a * b ∈ I := mul_comm b a ▸ hba
  by_cases hcase : ∀ n : ℕ, ((colonPowSuccOrderHom I a n : Ideal R) : Set R) ⊆ Ring.zeroDivisors R
  · obtain ⟨N, hN⟩ :=
      (Ring.isZNoetherian_iff_monotone_stabilizes.mp ‹_›) (colonPowSuccOrderHom I a) hcase
    have hcol : I.colon {a ^ (N + 1)} = I.colon {a ^ (N + 2)} :=
      (hN (N + 1) (Nat.le_succ N)).symm
    have hinf := inf_sup_span_eq_of_mul_mem_of_colon_eq hab hcol
    rcases hI.2 hinf with haN | hb
    · rw [sup_eq_left, Ideal.span_singleton_le_iff_mem] at haN
      exact Or.inr ⟨N + 1, haN⟩
    · rw [sup_eq_left, Ideal.span_singleton_le_iff_mem] at hb
      exact Or.inl hb
  · push Not at hcase
    obtain ⟨n, hnotZ⟩ := hcase
    obtain ⟨y, hy_col, hy_notZ⟩ := Set.not_subset.mp hnotZ
    have hy_reg : y ∈ nonZeroDivisors R :=
      not_not.mp (Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.not.mp hy_notZ)
    have hya : y * a ^ (n + 1) ∈ I := by
      rwa [SetLike.mem_coe, colonPowSuccOrderHom_apply, Submodule.mem_colon_singleton,
        smul_eq_mul] at hy_col
    have hy_chain :
        ∀ k : ℕ, ((colonPowSuccOrderHom I y k : Ideal R) : Set R) ⊆ Ring.zeroDivisors R := by
      intro k z hz
      rw [SetLike.mem_coe, colonPowSuccOrderHom_apply, Submodule.mem_colon_singleton,
        smul_eq_mul] at hz
      have hzy : z * y ^ (k + 1) ∈ Ring.zeroDivisors R := hIZ hz
      rw [Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors] at hzy ⊢
      exact fun hz_reg ↦ hzy (mul_mem hz_reg (pow_mem hy_reg (k + 1)))
    obtain ⟨K, hK⟩ :=
      (Ring.isZNoetherian_iff_monotone_stabilizes.mp ‹_›) (colonPowSuccOrderHom I y) hy_chain
    have hcol : I.colon {y ^ (K + 1)} = I.colon {y ^ (K + 2)} :=
      (hK (K + 1) (Nat.le_succ K)).symm
    have hinf := inf_sup_span_eq_of_mul_mem_of_colon_eq hya hcol
    rcases hI.2 hinf with hyK | han
    · rw [sup_eq_left, Ideal.span_singleton_le_iff_mem] at hyK
      exact absurd (pow_mem hy_reg (K + 1))
        (Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.mp (hIZ hyK))
    · rw [sup_eq_left, Ideal.span_singleton_le_iff_mem] at han
      exact Or.inr ⟨n + 1, han⟩

/-- In a $Z$-Noetherian commutative ring $R$, every ideal $I$ whose carrier is contained in
`Ring.zeroDivisors R` and which satisfies $I = K \sqcap L \implies I = K \vee I = L$ for all ideals
$K, L$ of $R$ is primary. -/
theorem isPrimary_of_inter_irred_of_subset_zeroDivisors [Ring.IsZNoetherian R] {I : Ideal R}
    (hIZ : (I : Set R) ⊆ Ring.zeroDivisors R)
    (hI : ∀ ⦃K L : Ideal R⦄, I = K ⊓ L → I = K ∨ I = L) : I.IsPrimary :=
  isPrimary_of_infIrred_of_subset_zeroDivisors hIZ
    ((infIrred_iff_of_subset_zeroDivisors hIZ).mpr fun {_ _} hKL ↦
      (hI hKL.symm).imp Eq.symm Eq.symm)

end CommRing

end Ideal

end IrreducibleIsPrimary

section PrimaryDecomposition

namespace Ideal

/-- Whenever the set of zero divisors `Ring.zeroDivisors R` of a commutative semiring $R$ is the
carrier of an ideal $Z$, the ideal $Z$ is prime. -/
theorem isPrime_of_coe_eq_zeroDivisors {R : Type*} [CommSemiring R] {Z : Ideal R}
    (hZ : (Z : Set R) = Ring.zeroDivisors R) : Z.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨ne_top_of_subset_zeroDivisors hZ.subset, fun {x y} hxy ↦ ?_⟩
  by_contra! hnot
  have hx : x ∈ nonZeroDivisors R :=
    not_not.mp (Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.not.mp
      (by rw [← hZ, SetLike.mem_coe]; exact hnot.1))
  have hy : y ∈ nonZeroDivisors R :=
    not_not.mp (Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.not.mp
      (by rw [← hZ, SetLike.mem_coe]; exact hnot.2))
  have hxyZ : x * y ∈ Ring.zeroDivisors R := hZ ▸ hxy
  exact Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.mp hxyZ (mul_mem hx hy)

/-- In a $Z$-Noetherian commutative ring $R$ whose set of zero divisors `Ring.zeroDivisors R` forms
an ideal, every ideal $I$ contained in `Ring.zeroDivisors R` decomposes as the infimum of a nonempty
finite family of primary ideals of $R$. -/
theorem exists_finset_inf_isPrimary_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [Ring.IsZNoetherian R] (hZ : ∃ Z : Ideal R, (Z : Set R) = Ring.zeroDivisors R)
    {I : Ideal R} (hIZ : (I : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ s : Finset (Ideal R), s.Nonempty ∧ s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → Q.IsPrimary := by
  obtain ⟨Z, hZeq⟩ := hZ
  by_cases hbot : Z = ⊥
  · have hIZ_le : I ≤ Z := fun x hx ↦ by
      have hxZ : x ∈ (Z : Set R) := hZeq.symm ▸ hIZ hx
      exact hxZ
    have hIbot : I = ⊥ := le_bot_iff.mp (hbot ▸ hIZ_le)
    have hbot_prim : (⊥ : Ideal R).IsPrimary :=
      hbot ▸ (isPrime_of_coe_eq_zeroDivisors hZeq).isPrimary
    exact ⟨{⊥}, Finset.singleton_nonempty ⊥, by simp [hIbot], by simp [hbot_prim]⟩
  · obtain ⟨b, hbZ_mem, hb0⟩ := (Submodule.ne_bot_iff Z).mp hbot
    have hbZ : b ∈ Ring.zeroDivisors R := hZeq ▸ hbZ_mem
    have : IsNoetherianRing R :=
      Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors hb0 hbZ
    obtain ⟨s, hs_inf, hs_prim⟩ := Submodule.isLasker R R I
    have hs_ne : s.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr ?_
      rintro rfl
      exact ne_top_of_subset_zeroDivisors hIZ (by simpa using hs_inf.symm)
    exact ⟨s, hs_ne, hs_inf, hs_prim⟩

/-- In a $Z$-Noetherian commutative ring $R$ whose set of zero divisors `Ring.zeroDivisors R` forms
an ideal, every ideal $I$ contained in `Ring.zeroDivisors R` admits a finite primary
decomposition. -/
theorem exists_primary_decomposition_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [Ring.IsZNoetherian R] (hZ : ∃ Z : Ideal R, (Z : Set R) = Ring.zeroDivisors R)
    {I : Ideal R} (hIZ : (I : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ s : Finset (Ideal R), s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → Q.IsPrimary := by
  obtain ⟨s, -, hinf, hprim⟩ := exists_finset_inf_isPrimary_of_subset_zeroDivisors hZ hIZ
  exact ⟨s, hinf, hprim⟩

end Ideal

section ZModFourWitness

/-- The non-domain residue ring $\mathbb{Z}/4\mathbb{Z}$ is $Z$-Noetherian. -/
theorem Ring.isZNoetherian_zmod_four : Ring.IsZNoetherian (ZMod 4) :=
  inferInstance

namespace Ideal

/-- In $\mathbb{Z}/4\mathbb{Z}$, the carrier of the principal ideal $\langle \overline{2} \rangle$
equals `Ring.zeroDivisors (ZMod 4)`. -/
theorem coe_span_two_eq_zeroDivisors_zmod_four :
    ((Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4)) : Set (ZMod 4)) =
      Ring.zeroDivisors (ZMod 4) := by
  let _ : IsLocalRing (ZMod 4) := ZMod.isLocalRing_four
  rw [← ZMod.maximalIdeal_four_eq_span_two]
  refine Set.Subset.antisymm ?_ Ring.zeroDivisors_subset_maximalIdeal
  rw [IsLocalRing.maximalIdeal_eq_nilradical]
  exact Ring.nilradical_subset_zeroDivisors (ZMod 4)

/-- Non-vacuity witness: the set of zero divisors of $\mathbb{Z}/4\mathbb{Z}$ is the carrier of an
ideal of $\mathbb{Z}/4\mathbb{Z}$. -/
theorem exists_coe_eq_zeroDivisors_zmod_four :
    ∃ Z : Ideal (ZMod 4), (Z : Set (ZMod 4)) = Ring.zeroDivisors (ZMod 4) :=
  ⟨Ideal.span {(2 : ZMod 4)}, coe_span_two_eq_zeroDivisors_zmod_four⟩

/-- In $\mathbb{Z}/4\mathbb{Z}$, the zero ideal $\bot$ is primary. -/
theorem isPrimary_bot_zmod_four : (⊥ : Ideal (ZMod 4)).IsPrimary := by
  let _ : IsLocalRing (ZMod 4) := ZMod.isLocalRing_four
  apply Ideal.isPrimary_of_isMaximal_radical
  change (nilradical (ZMod 4)).IsMaximal
  rw [← IsLocalRing.maximalIdeal_eq_nilradical]
  exact IsLocalRing.maximalIdeal.isMaximal (ZMod 4)

/-- In $\mathbb{Z}/4\mathbb{Z}$, the zero ideal $\bot$ is not prime, witnessing that its primary
decomposition is genuinely primary rather than prime. -/
theorem not_isPrime_bot_zmod_four : ¬ (⊥ : Ideal (ZMod 4)).IsPrime := by
  intro hprime
  have hmul : (2 : ZMod 4) * 2 ∈ (⊥ : Ideal (ZMod 4)) := by
    rw [Ideal.mem_bot]
    decide
  rcases hprime.mem_or_mem hmul with h2 | h2 <;>
    exact (by decide : (2 : ZMod 4) ≠ 0) (Ideal.mem_bot.mp h2)

/-- Explicit primary decomposition of the zero ideal $\bot$ in $\mathbb{Z}/4\mathbb{Z}$ as the
singleton family $\{\bot\}$. -/
theorem primary_decomposition_bot_zmod_four :
    ({(⊥ : Ideal (ZMod 4))} : Finset (Ideal (ZMod 4))).Nonempty ∧
      ({(⊥ : Ideal (ZMod 4))} : Finset (Ideal (ZMod 4))).inf id = ⊥ ∧
      ∀ ⦃Q⦄, Q ∈ ({(⊥ : Ideal (ZMod 4))} : Finset (Ideal (ZMod 4))) → Q.IsPrimary :=
  ⟨Finset.singleton_nonempty ⊥, Finset.inf_singleton, fun _ hQ ↦
    Finset.mem_singleton.mp hQ ▸ isPrimary_bot_zmod_four⟩

/-- Intended-domain sanity witness instantiating
`Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors` on the zero ideal of
$\mathbb{Z}/4\mathbb{Z}$. -/
theorem exists_finset_inf_isPrimary_bot_zmod_four :
    ∃ s : Finset (Ideal (ZMod 4)),
      s.Nonempty ∧ s.inf id = (⊥ : Ideal (ZMod 4)) ∧ ∀ ⦃Q⦄, Q ∈ s → Q.IsPrimary :=
  exists_finset_inf_isPrimary_of_subset_zeroDivisors exists_coe_eq_zeroDivisors_zmod_four
    fun _ hx ↦ coe_span_two_eq_zeroDivisors_zmod_four ▸
      ((Ideal.mem_bot.mp hx).symm ▸ (Ideal.span {(2 : ZMod 4)}).zero_mem)

end Ideal

end ZModFourWitness

end PrimaryDecomposition

section Localization

namespace IsLocalization

section ZeroDivisors

variable {R : Type*} [CommRing R] (S : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ]
  [IsLocalization S Rₛ]

/-- For any multiplicative submonoid $S \subseteq R$ disjoint from `Ring.zeroDivisors R` and any
localization $R_S$ of $R$ at $S$, a fraction `IsLocalization.mk' Rₛ a s` is a zero divisor in
$R_S$ if and only if its numerator $a$ is a zero divisor in $R$. -/
theorem mk'_mem_zeroDivisors_iff (hS : Disjoint (S : Set R) (Ring.zeroDivisors R)) {a : R}
    {s : S} :
    IsLocalization.mk' Rₛ a s ∈ Ring.zeroDivisors Rₛ ↔ a ∈ Ring.zeroDivisors R := by
  have hreg : ∀ m ∈ S, IsRegular m := fun m hm ↦
    isRegular_iff_mem_nonZeroDivisors.mpr
      (not_not.mp (Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.not.mp
        (Set.disjoint_left.mp hS hm)))
  rw [Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors,
    Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors, ← isRegular_iff_mem_nonZeroDivisors,
    ← isRegular_iff_mem_nonZeroDivisors, IsLocalization.isRegular_mk' hreg]

/-- For any multiplicative submonoid $S \subseteq R$ disjoint from `Ring.zeroDivisors R` and any
localization $R_S$ of $R$ at $S$, `algebraMap R Rₛ a` is a zero divisor in $R_S$ if and only if
$a$ is a zero divisor in $R$. -/
theorem algebraMap_mem_zeroDivisors_iff (hS : Disjoint (S : Set R) (Ring.zeroDivisors R))
    {a : R} :
    algebraMap R Rₛ a ∈ Ring.zeroDivisors Rₛ ↔ a ∈ Ring.zeroDivisors R := by
  rw [← IsLocalization.mk'_one (M := S) Rₛ a, mk'_mem_zeroDivisors_iff S Rₛ hS]

/-- For any multiplicative submonoid $S \subseteq R$ disjoint from `Ring.zeroDivisors R` and any
localization $R_S$ of $R$ at $S$, the set of zero divisors of $R_S$ consists precisely of fractions
`IsLocalization.mk' Rₛ a s` with $a \in Z(R)$ and $s \in S$: $Z(S^{-1}R) = S^{-1}Z(R)$. -/
theorem zeroDivisors_eq (hS : Disjoint (S : Set R) (Ring.zeroDivisors R)) :
    Ring.zeroDivisors Rₛ =
      {z : Rₛ | ∃ (a : R) (s : S), a ∈ Ring.zeroDivisors R ∧ IsLocalization.mk' Rₛ a s = z} := by
  ext z
  refine ⟨fun hz ↦ ?_, fun ⟨a, s, ha, hmk⟩ ↦ hmk ▸ (mk'_mem_zeroDivisors_iff S Rₛ hS).mpr ha⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S z
  exact ⟨a, s, (mk'_mem_zeroDivisors_iff S Rₛ hS).mp hz, rfl⟩

end ZeroDivisors

section IsZNoetherian

variable {R : Type*} [CommRing R] [Ring.IsZNoetherian R] (S : Submonoid R) (Rₛ : Type*)
  [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]

/-- Let $R$ be a $Z$-Noetherian commutative ring and $S \subseteq R$ a multiplicative submonoid
disjoint from `Ring.zeroDivisors R`. Then any localization $R_S$ of $R$ at $S$ is
$Z$-Noetherian. -/
theorem isZNoetherian (hS : Disjoint (S : Set R) (Ring.zeroDivisors R)) :
    Ring.IsZNoetherian Rₛ where
  fg_of_subset_zeroDivisors {J} hJ := by
    have hcomap : ((J.under R : Ideal R) : Set R) ⊆ Ring.zeroDivisors R := fun a ha ↦
      (algebraMap_mem_zeroDivisors_iff S Rₛ hS).mp (hJ ha)
    have hfg : (J.under R).FG := Ring.IsZNoetherian.fg_of_subset_zeroDivisors hcomap
    exact IsLocalization.map_under S Rₛ J ▸ hfg.map (algebraMap R Rₛ)

/-- Let $R$ be a $Z$-Noetherian commutative ring and $S \subseteq R$ a multiplicative submonoid
satisfying $S \cap Z(R) = \emptyset$. Then any localization $R_S$ of $R$ at $S$ is
$Z$-Noetherian. -/
theorem isZNoetherian_of_inter_eq_empty (hS : (S : Set R) ∩ Ring.zeroDivisors R = ∅) :
    Ring.IsZNoetherian Rₛ :=
  IsLocalization.isZNoetherian S Rₛ (Set.disjoint_iff_inter_eq_empty.mpr hS)

end IsZNoetherian

end IsLocalization

namespace Localization

/-- For any multiplicative submonoid $S \subseteq R$ disjoint from `Ring.zeroDivisors R`, the set
of zero divisors of `Localization S` consists precisely of fractions `Localization.mk a s` with
$a \in Z(R)$ and $s \in S$: $Z(S^{-1}R) = S^{-1}Z(R)$. -/
theorem zeroDivisors_eq {R : Type*} [CommRing R] (S : Submonoid R)
    (hS : Disjoint (S : Set R) (Ring.zeroDivisors R)) :
    Ring.zeroDivisors (Localization S) =
      {z : Localization S |
        ∃ (a : R) (s : S), a ∈ Ring.zeroDivisors R ∧ Localization.mk a s = z} := by
  simp_rw [Localization.mk_eq_mk'_apply]
  exact IsLocalization.zeroDivisors_eq S (Localization S) hS

/-- If $R$ is a $Z$-Noetherian commutative ring and $S \subseteq R$ is a multiplicative submonoid
disjoint from `Ring.zeroDivisors R`, then `Localization S` is $Z$-Noetherian. -/
theorem isZNoetherian {R : Type*} [CommRing R] [Ring.IsZNoetherian R] (S : Submonoid R)
    (hS : Disjoint (S : Set R) (Ring.zeroDivisors R)) :
    Ring.IsZNoetherian (Localization S) :=
  IsLocalization.isZNoetherian S (Localization S) hS

/-- If $R$ is a $Z$-Noetherian commutative ring and $S \subseteq R$ is a multiplicative submonoid
satisfying $S \cap Z(R) = \emptyset$, then `Localization S` is $Z$-Noetherian. -/
theorem isZNoetherian_of_inter_eq_empty {R : Type*} [CommRing R] [Ring.IsZNoetherian R]
    (S : Submonoid R) (hS : (S : Set R) ∩ Ring.zeroDivisors R = ∅) :
    Ring.IsZNoetherian (Localization S) :=
  Localization.isZNoetherian S (Set.disjoint_iff_inter_eq_empty.mpr hS)

end Localization

end Localization

end Papers.«arxiv_2610_16178»
