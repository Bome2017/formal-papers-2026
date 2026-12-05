module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "Weakly Q-ideals of
   commutative rings", arXiv:2606.08055, https://arxiv.org/abs/2606.08055v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2606_08055.Defs

import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.TFAE

/-!
# Characterizations of Weakly $Q$-Ideals, Local Domains, and Nakayama-Type Vanishing

This module formalizes the characterizations, closure properties, and nilpotence/Nakayama results
for weakly $Q$-ideals from Section 2 of Mahdi Anbarloei, *Weakly $Q$-ideals of commutative rings*
(`arXiv:2606.08055`):

- Maximal-ideal characterization of weakly $J$-ideals over nontrivial commutative rings
  (`isWeaklyJIdeal_iff_forall_isMaximal`).
- Three-fold TFAE characterization of local integral domains via weakly $M$-ideals for maximal
  ideals $M$ (`tfae_isLocalRing_isWeaklyQIdeal`).
- Five-fold TFAE characterization of weakly $Q$-ideals via colon ideals and ideal products
  (`tfae_isWeaklyQIdeal`), repaired by requiring $I \neq \top$, together with the counterexample
  showing failure at $I = \top$ (`erratum_tfae_isWeaklyQIdeal_top_int`).
- Criteria relating weakly $Q$-ideals to weakly primary ideals and weakly prime radicals
  (`isWeaklyPrimary_of_not_isRadical`, `isWeaklyPrime_radical_of_forall_gt`,
  `tfae_isWeaklyPrimary`), including the quantifier-placement witness
  (`not_isWeaklyPrimary_span_six_int`) and the counterexample for $I = \top$
  (`erratum_isWeaklyPrime_radical_top_int`).
- Closure under nonempty intersections (`isWeaklyQIdeal_iInf`, `isWeaklyQIdeal_sInf`) and colon
  ideals (`isWeaklyQIdeal_colon`).
- Square-zero collapse for weakly $Q$-ideals that are not $Q$-ideals
  (`sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal`) and the resulting Nakayama-type module vanishing
  theorem (`subsingleton_of_isWeaklyQIdeal_not_isQIdeal_of_smul_top`).

## Main declarations

- `Papers.arxiv_2606_08055.isWeaklyJIdeal_iff_forall_isMaximal`: weakly $J$-ideal equivalence
  with being a weakly $M$-ideal for all maximal ideals $M$.
- `Papers.arxiv_2606_08055.tfae_isLocalRing_isWeaklyQIdeal`: TFAE characterization of local
  integral domains.
- `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal`: five-fold TFAE characterization of weakly
  $Q$-ideals for proper ideals $I \neq \top$.
- `Papers.arxiv_2606_08055.erratum_tfae_isWeaklyQIdeal_top_int`: counterexample showing why
  $I \neq \top$ is required in `tfae_isWeaklyQIdeal`.
- `Papers.arxiv_2606_08055.isWeaklyPrimary_of_not_isRadical`,
  `Papers.arxiv_2606_08055.not_isWeaklyPrimary_span_six_int`,
  `Papers.arxiv_2606_08055.isWeaklyPrime_radical_of_forall_gt`,
  `Papers.arxiv_2606_08055.erratum_isWeaklyPrime_radical_top_int`,
  `Papers.arxiv_2606_08055.tfae_isWeaklyPrimary`: weakly primary and weakly prime radical
  characterizations and errata/sharpness witnesses.
- `Papers.arxiv_2606_08055.isWeaklyQIdeal_iInf`, `Papers.arxiv_2606_08055.isWeaklyQIdeal_sInf`,
  `Papers.arxiv_2606_08055.isWeaklyQIdeal_colon`: intersection and colon closure properties.
- `Papers.arxiv_2606_08055.sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal`,
  `Papers.arxiv_2606_08055.subsingleton_of_isWeaklyQIdeal_not_isQIdeal_of_smul_top`:
  $I^2 = \bot$ and Nakayama-type vanishing $M = 0$.

## Source correspondence

From `wQideals.tex`, Section 2:

- Theorem `\label{2}` (lines 126–132): `isWeaklyJIdeal_iff_forall_isMaximal` (making the
  standard nontrivial-ring assumption `[Nontrivial A]` explicit so `Max(A)` is nonempty).
- Theorem `\label{3}` (lines 133–147): `tfae_isLocalRing_isWeaklyQIdeal` (handling the field
  case $M = \bot$ directly in `(3) → (1)`).
- Theorem `\label{4}` (lines 148–171): `tfae_isWeaklyQIdeal` (repaired with `I ≠ ⊤`) and
  `erratum_tfae_isWeaklyQIdeal_top_int`.
- Unlabelled Proposition (lines 172–193):
  - Part (1): `isWeaklyPrimary_of_not_isRadical` (with quantifier-placement witness
    `not_isWeaklyPrimary_span_six_int`).
  - Part (2): `isWeaklyPrime_radical_of_forall_gt` (repaired with `I ≠ ⊤`) and
    `erratum_isWeaklyPrime_radical_top_int`.
  - Part (3): `tfae_isWeaklyPrimary`.
- Unlabelled Proposition (lines 194–199): `isWeaklyQIdeal_iInf`, `isWeaklyQIdeal_sInf`.
- Unlabelled Proposition (lines 200–205): `isWeaklyQIdeal_colon` (omitting the redundant
  hypothesis `B.Nonempty`, which already follows from `¬ B ⊆ (I : Set A)`).
- Theorem `\label{5}` (lines 206–211): `sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal`.
- Corollary `\label{6}` (lines 214–219):
  `subsingleton_of_isWeaklyQIdeal_not_isQIdeal_of_smul_top`.

## Formalization Notes

In `wQideals.tex` (`arXiv:2606.08055`):

1. **Theorem `\label{4}` (lines 148–157)**: omits the properness hypothesis $I \neq A$ (`I ≠ ⊤`).
   For $A = \mathbb{Z}$ and $I = \top$, conditions (2)–(5) hold for $Q = \bot$ (indeed for every
   ideal $Q$), whereas condition (1) requires $I$ to be proper
   (`erratum_tfae_isWeaklyQIdeal_top_int`).
2. **Proposition, part (2) (line 176)**: omits the properness hypothesis $I \neq A$ (`I ≠ ⊤`). For
   $A = \mathbb{Z}$ and $I = \top$, $\bot$ is quasi-prime and $\sqrt{\top} = \top$ has no strictly
   larger ideals $Q$, so the universal hypothesis holds vacuously while $\sqrt{\top} = \top$ is
   not weakly prime (`erratum_isWeaklyPrime_radical_top_int`).
-/

@[expose] public section

namespace Papers.arxiv_2606_08055

section Characterizations

variable {A : Type*} [CommRing A]

/-! ### Weakly $J$-ideals and maximal ideals -/

/-- Over a nontrivial commutative ring $A$, an ideal $I$ is a weakly $J$-ideal if and only if
$I$ is a weakly $M$-ideal for every maximal ideal $M$ of $A$. -/
theorem isWeaklyJIdeal_iff_forall_isMaximal [Nontrivial A] (I : Ideal A) :
    IsWeaklyJIdeal I ↔ ∀ M : Ideal A, M.IsMaximal → IsWeaklyQIdeal M I := by
  constructor
  · intro hI M hM
    rw [isWeaklyJIdeal_iff_isWeaklyQIdeal_jacobson] at hI
    exact hI.mono_left (Ring.jacobson_le_of_isMaximal M)
  · intro h
    obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
    refine isWeaklyJIdeal_iff.mpr ⟨(h M hM).ne_top, fun {x y} hne hxy hxJ ↦ ?_⟩
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hxJ
    push Not at hxJ
    obtain ⟨M', hM', hxM'⟩ := hxJ
    exact (h M' hM').mem_of_mul_mem hne hxy hxM'

/-! ### Local integral domains -/

/-- An integral domain $A$ is local if and only if every proper ideal (equivalently, every proper
principal ideal) $I$ of $A$ is a weakly $M$-ideal for every maximal ideal $M$ containing $I$. -/
theorem tfae_isLocalRing_isWeaklyQIdeal [IsDomain A] :
    List.TFAE
      [IsLocalRing A,
       ∀ I M : Ideal A, I ≠ ⊤ → M.IsMaximal → I ≤ M → IsWeaklyQIdeal M I,
       ∀ I M : Ideal A, (∃ a : A, I = Ideal.span {a}) →
         I ≠ ⊤ → M.IsMaximal → I ≤ M → IsWeaklyQIdeal M I] := by
  tfae_have 1 → 2 := by
    intro hloc I M hI hM _
    refine isWeaklyQIdeal_iff.mpr ⟨hI, fun {x y} _ hxy hxM ↦ ?_⟩
    have hx : x ∉ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.eq_maximalIdeal hM) ▸ hxM
    obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hx
    have hy : y = ((u⁻¹ : Aˣ) : A) * ((u : A) * y) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hy]
    exact I.mul_mem_left _ hxy
  tfae_have 2 → 3 := fun h I M _ hI hM hIM ↦ h I M hI hM hIM
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
    have hunit : ∀ x : A, x ∉ M → IsUnit x := by
      intro x hxM
      by_cases hMbot : M = ⊥
      · have hfld : IsField A := Ring.isField_iff_maximal_bot.mpr (hMbot ▸ hM)
        have hx0 : x ≠ 0 := fun h0 ↦ hxM (h0 ▸ M.zero_mem)
        obtain ⟨r, hr⟩ := hfld.mul_inv_cancel hx0
        exact IsUnit.of_mul_eq_one r hr
      · obtain ⟨y, hyM, hy0⟩ := (Submodule.ne_bot_iff M).mp hMbot
        let I : Ideal A := Ideal.span {x * y}
        have hIM : I ≤ M := (Ideal.span_singleton_le_iff_mem _).mpr (M.mul_mem_left x hyM)
        have hI : I ≠ ⊤ := ne_top_of_le_ne_top hM.ne_top hIM
        have hw : IsWeaklyQIdeal M I := h I M ⟨x * y, rfl⟩ hI hM hIM
        have hx0 : x ≠ 0 := fun h0 ↦ hxM (h0 ▸ M.zero_mem)
        have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
        have hyI : y ∈ I := hw.mem_of_mul_mem hxy0 (Ideal.subset_span rfl) hxM
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hyI
        have hmul : y * 1 = y * (x * r) := by
          calc
            y * 1 = y := mul_one y
            _ = (x * y) * r := hr
            _ = y * (x * r) := by ring
        have hxr : x * r = 1 := (mul_left_cancel₀ hy0 hmul).symm
        exact IsUnit.of_mul_eq_one r hxr
    refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN ↦ ?_⟩
    have hNM : N ≤ M := by
      intro x hxN
      by_contra hxM
      exact hN.ne_top (N.eq_top_of_isUnit_mem hxN (hunit x hxM))
    exact hN.eq_of_le hM.ne_top hNM
  tfae_finish

/-! ### Colon and product characterizations of weakly $Q$-ideals -/

/-- Five-fold characterization of weakly $Q$-ideals for a proper ideal $I \neq \top$ via colon
ideals $(I : x)$ and ideal products. -/
theorem tfae_isWeaklyQIdeal {Q I : Ideal A} (hI : I ≠ ⊤) :
    List.TFAE
      [IsWeaklyQIdeal Q I,
       ∀ x : A, x ∉ Q →
         (I.colon {x} : Set A) = (I : Set A) ∪ ((⊥ : Ideal A).colon {x} : Set A),
       ∀ x : A, x ∉ I →
         (I.colon {x} : Set A) ⊆ (Q : Set A) ∪ ((⊥ : Ideal A).colon {x} : Set A),
       ∀ (x : A) (I₁ : Ideal A), I₁ * Ideal.span {x} ≠ ⊥ → I₁ * Ideal.span {x} ≤ I →
         I₁ ≤ Q ∨ x ∈ I,
       ∀ I₁ I₂ : Ideal A, I₁ * I₂ ≠ ⊥ → I₁ * I₂ ≤ I → I₁ ≤ Q ∨ I₂ ≤ I] := by
  tfae_have 1 → 2 := by
    intro hw x hxQ
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hy
      by_cases hxy0 : x * y = 0
      · right
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hxy0]
        exact Submodule.zero_mem ⊥
      · left
        exact hw.mem_of_mul_mem hxy0 hy hxQ
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      rcases hy with hyI | hy0
      · exact I.mul_mem_right x hyI
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hy0
        rw [hy0]
        exact I.zero_mem
  tfae_have 2 → 1 := by
    intro h
    refine isWeaklyQIdeal_iff.mpr ⟨hI, fun {x y} hne hxy hxQ ↦ ?_⟩
    have hyc : y ∈ (I.colon {x} : Set A) := by
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact hxy
    rw [h x hxQ] at hyc
    rcases hyc with hyI | hy0
    · exact hyI
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot,
        mul_comm] at hy0
      exact (hne hy0).elim
  tfae_have 1 → 3 := by
    intro hw x hxI y hy
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul] at hy
    by_cases hyx0 : y * x = 0
    · right
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
      exact hyx0
    · left
      by_contra hyQ
      exact hxI (hw.mem_of_mul_mem hyx0 hy hyQ)
  tfae_have 3 → 4 := by
    intro h x I₁ hne hle
    by_cases hxI : x ∈ I
    · exact Or.inr hxI
    · left
      have hI₁c : I₁ ≤ I.colon {x} := by
        intro a ha
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact hle (Ideal.mul_mem_mul ha (Ideal.subset_span rfl))
      have hsub :
          ((I.colon {x}).toAddSubgroup : Set A) ⊆
            (Q.toAddSubgroup : Set A) ∪ (((⊥ : Ideal A).colon {x}).toAddSubgroup : Set A) :=
        h x hxI
      have hle_union :
          (I.colon {x}).toAddSubgroup ≤ Q.toAddSubgroup ∨
            (I.colon {x}).toAddSubgroup ≤ ((⊥ : Ideal A).colon {x}).toAddSubgroup :=
        AddSubgroupClass.subset_union.mp hsub
      rcases hle_union with hQ | hbot
      · exact hI₁c.trans hQ
      · exfalso
        apply hne
        rw [← le_bot_iff, ← Ideal.le_colon_set_iff]
        intro a ha
        rw [Ideal.mem_colon_set_iff]
        intro s hs
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
        have ha0 : a * x = 0 := by
          have hmem : a ∈ (⊥ : Ideal A).colon {x} := hbot (hI₁c ha)
          rwa [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hmem
        have hzero : a * (x * r) = 0 := by
          rw [← mul_assoc, ha0, zero_mul]
        rw [hzero]
        exact Submodule.zero_mem ⊥
  tfae_have 4 → 5 := by
    intro h I₁ I₂ hne hle
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hnQ, hnI⟩ := hnot
    have hex : ∃ a ∈ I₁, ∃ x ∈ I₂, a * x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [← le_bot_iff, Ideal.mul_le]
      intro a ha b hb
      exact (Submodule.mem_bot A).mpr (hall a ha b hb)
    obtain ⟨a, ha₁, x, hx₂, hax0⟩ := hex
    have hIx_ne : I₁ * Ideal.span {x} ≠ ⊥ := by
      intro hbot
      have hmem : a * x ∈ (⊥ : Ideal A) :=
        hbot ▸ Ideal.mul_mem_mul ha₁ (Ideal.subset_span rfl)
      exact hax0 ((Submodule.mem_bot A).mp hmem)
    have hIx_le : I₁ * Ideal.span {x} ≤ I :=
      (Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hx₂)).trans hle
    have hxI : x ∈ I := (h x I₁ hIx_ne hIx_le).resolve_left hnQ
    obtain ⟨y, hy₂, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp hnI
    have hay0 : a * y = 0 := by
      by_contra hay
      have hIy_ne : I₁ * Ideal.span {y} ≠ ⊥ := by
        intro hbot
        have hmem : a * y ∈ (⊥ : Ideal A) :=
          hbot ▸ Ideal.mul_mem_mul ha₁ (Ideal.subset_span rfl)
        exact hay ((Submodule.mem_bot A).mp hmem)
      have hIy_le : I₁ * Ideal.span {y} ≤ I :=
        (Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hy₂)).trans hle
      exact hyI ((h y I₁ hIy_ne hIy_le).resolve_left hnQ)
    have hIxy_ne : I₁ * Ideal.span {x + y} ≠ ⊥ := by
      intro hbot
      have hmem : a * (x + y) ∈ (⊥ : Ideal A) :=
        hbot ▸ Ideal.mul_mem_mul ha₁ (Ideal.subset_span rfl)
      have hsum : a * (x + y) = 0 := (Submodule.mem_bot A).mp hmem
      rw [mul_add, hay0, add_zero] at hsum
      exact hax0 hsum
    have hIxy_le : I₁ * Ideal.span {x + y} ≤ I :=
      (Ideal.mul_mono_right
        ((Ideal.span_singleton_le_iff_mem _).mpr (I₂.add_mem hx₂ hy₂))).trans hle
    have hxyI : x + y ∈ I := (h (x + y) I₁ hIxy_ne hIxy_le).resolve_left hnQ
    exact hyI (add_sub_cancel_left x y ▸ I.sub_mem hxyI hxI)
  tfae_have 5 → 1 := by
    intro h
    refine isWeaklyQIdeal_iff.mpr ⟨hI, fun {x y} hne hxy hxQ ↦ ?_⟩
    have hsp_ne : Ideal.span {x} * Ideal.span {y} ≠ ⊥ := by
      intro hbot
      have hmem : x * y ∈ (⊥ : Ideal A) :=
        hbot ▸ Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl)
      exact hne ((Submodule.mem_bot A).mp hmem)
    have hsp_le : Ideal.span {x} * Ideal.span {y} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hxy
    rcases h (Ideal.span {x}) (Ideal.span {y}) hsp_ne hsp_le with hxQ' | hyI
    · exact (hxQ (hxQ' (Ideal.subset_span rfl))).elim
    · exact hyI (Ideal.subset_span rfl)
  tfae_finish

/-- Erratum counterexample for the improper-ideal omission in the colon/product characterization:
in $\mathbb{Z}$, $I = \top$ and $Q = \bot$ satisfy all four colon and product conditions while
failing to be a weakly $\bot$-ideal. -/
theorem erratum_tfae_isWeaklyQIdeal_top_int :
    ¬ IsWeaklyQIdeal (⊥ : Ideal ℤ) ⊤ ∧
      (∀ x : ℤ, x ∉ (⊥ : Ideal ℤ) →
        ((⊤ : Ideal ℤ).colon {x} : Set ℤ) =
          ((⊤ : Ideal ℤ) : Set ℤ) ∪ ((⊥ : Ideal ℤ).colon {x} : Set ℤ)) ∧
      (∀ x : ℤ, x ∉ (⊤ : Ideal ℤ) →
        ((⊤ : Ideal ℤ).colon {x} : Set ℤ) ⊆
          ((⊥ : Ideal ℤ) : Set ℤ) ∪ ((⊥ : Ideal ℤ).colon {x} : Set ℤ)) ∧
      (∀ (x : ℤ) (I₁ : Ideal ℤ), I₁ * Ideal.span {x} ≠ ⊥ → I₁ * Ideal.span {x} ≤ ⊤ →
        I₁ ≤ (⊥ : Ideal ℤ) ∨ x ∈ (⊤ : Ideal ℤ)) ∧
      (∀ I₁ I₂ : Ideal ℤ, I₁ * I₂ ≠ ⊥ → I₁ * I₂ ≤ ⊤ →
        I₁ ≤ (⊥ : Ideal ℤ) ∨ I₂ ≤ (⊤ : Ideal ℤ)) := by
  refine ⟨not_isWeaklyQIdeal_top, fun x _ ↦ ?_, fun x hx ↦ (hx Submodule.mem_top).elim,
    fun x _ _ _ ↦ Or.inr Submodule.mem_top, fun _ _ _ _ ↦ Or.inr le_top⟩
  rw [Submodule.top_colon, Submodule.top_coe, Set.univ_union]

/-! ### Criteria for weakly primary ideals and weakly prime radicals -/

/-- If $I$ is not radical and $I$ is a weakly $Q$-ideal for every ideal $Q$ strictly containing
$I$, then $I$ is a weakly primary ideal. -/
theorem isWeaklyPrimary_of_not_isRadical {I : Ideal A} (hnrad : ¬ I.IsRadical)
    (h : ∀ Q : Ideal A, I < Q → IsWeaklyQIdeal Q I) : IsWeaklyPrimary I := by
  have hlt : I < I.radical :=
    lt_of_le_not_ge Ideal.le_radical fun hle ↦ hnrad hle
  exact isWeaklyPrimary_iff_isWeaklyQIdeal_radical.mpr (h I.radical hlt)

/-- The ideal $\langle 6 \rangle \le \mathbb{Z}$ is radical. -/
theorem isRadical_span_six_int : (Ideal.span {(6 : ℤ)}).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  rw [Ideal.mem_span_singleton] at hn ⊢
  have hdvd : (2 : ℤ) ∣ x ^ n ∧ (3 : ℤ) ∣ x ^ n :=
    ⟨dvd_trans ⟨3, by norm_num⟩ hn, dvd_trans ⟨2, by norm_num⟩ hn⟩
  have hdvd_nat {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ x ^ n) : (p : ℤ) ∣ x := by
    have h1 : p ∣ (x ^ n).natAbs := Int.natCast_dvd.mp h
    rw [Int.natAbs_pow] at h1
    exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h1)
  have h2 : (2 : ℤ) ∣ x := hdvd_nat Nat.prime_two hdvd.1
  have h3 : (3 : ℤ) ∣ x := hdvd_nat Nat.prime_three hdvd.2
  omega

/-- The radical ideal $\langle 6 \rangle \le \mathbb{Z}$ is not weakly primary, witnessing
that `¬ I.IsRadical` in `isWeaklyPrimary_of_not_isRadical` cannot be moved inside the universal
quantifier over $Q$ (as an outer hypothesis, dropping `¬ I.IsRadical` fails only at $I = \top$
and holds for every proper ideal $I \neq \top$). -/
theorem not_isWeaklyPrimary_span_six_int : ¬ IsWeaklyPrimary (Ideal.span {(6 : ℤ)}) := by
  intro h
  have h6 : (2 : ℤ) * 3 ∈ Ideal.span {(6 : ℤ)} := Ideal.subset_span rfl
  rcases h.mem_or_mem (by decide) h6 with h2 | h3
  · rw [Ideal.mem_span_singleton] at h2
    omega
  · rw [isRadical_span_six_int.radical, Ideal.mem_span_singleton] at h3
    omega

/-- If $I \neq \top$ is a weakly $Q$-ideal for every ideal $Q$ strictly containing $\sqrt{I}$ and
$\bot$ is quasi-prime, then $\sqrt{I}$ is weakly prime. -/
theorem isWeaklyPrime_radical_of_forall_gt {I : Ideal A} (hI : I ≠ ⊤)
    (hQ : ∀ Q : Ideal A, I.radical < Q → IsWeaklyQIdeal Q I)
    (hqp : IsQuasiPrime (⊥ : Ideal A)) : IsWeaklyPrime I.radical := by
  refine isWeaklyPrime_iff.mpr ⟨Ideal.radical_eq_top.not.mpr hI, fun {x y} _ hxy ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hx, hy⟩ := hnot
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hxy
  rw [mul_pow] at hn
  by_cases hpow0 : x ^ n * y ^ n = 0
  · have hbot : x ^ n * y ^ n ∈ (⊥ : Ideal A) := (Submodule.mem_bot A).mpr hpow0
    have hradle : (⊥ : Ideal A).radical ≤ I.radical := Ideal.radical_mono bot_le
    rcases hqp.mem_or_mem hbot with hxn | hyn
    · exact hx (Ideal.mem_radical_of_pow_mem (hradle hxn))
    · exact hy (Ideal.mem_radical_of_pow_mem (hradle hyn))
  · let Q : Ideal A := I.radical ⊔ Ideal.span {y ^ n}
    have hy_nrad : y ^ n ∉ I.radical := fun hyn ↦ hy (Ideal.mem_radical_of_pow_mem hyn)
    have hlt : I.radical < Q := by
      refine lt_of_le_not_ge le_sup_left fun hle ↦ ?_
      exact hy_nrad (hle (Submodule.mem_sup_right (Ideal.subset_span rfl)))
    have hw : IsWeaklyQIdeal Q I := hQ Q hlt
    by_cases hxQ : x ^ n ∈ Q
    · rw [Submodule.mem_sup] at hxQ
      obtain ⟨z, hz, w, hw_span, hzw⟩ := hxQ
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hw_span
      have hpow : x ^ (n + n) = x ^ n * z + r * (x ^ n * y ^ n) := by
        calc
          x ^ (n + n) = x ^ n * x ^ n := pow_add x n n
          _ = x ^ n * (z + w) := by rw [hzw]
          _ = x ^ n * z + x ^ n * (y ^ n * r) := by rw [mul_add, hr]
          _ = x ^ n * z + r * (x ^ n * y ^ n) := by ring
      have hxz : x ^ n * z ∈ I.radical := I.radical.mul_mem_left (x ^ n) hz
      have hrxy : r * (x ^ n * y ^ n) ∈ I.radical :=
        Ideal.le_radical (I.mul_mem_left r hn)
      exact hx (Ideal.mem_radical_of_pow_mem (hpow ▸ I.radical.add_mem hxz hrxy))
    · exact hy (Ideal.mem_radical_of_pow_mem (Ideal.le_radical (hw.mem_of_mul_mem hpow0 hn hxQ)))

/-- Erratum counterexample for the improper-ideal omission in the radical-weakly-prime
criterion: in $\mathbb{Z}$, $\bot$ is quasi-prime and $I = \top$ satisfies the universal
condition over $Q > \sqrt{\top}$ vacuously, yet $\sqrt{\top} = \top$ is not weakly prime. -/
theorem erratum_isWeaklyPrime_radical_top_int :
    IsQuasiPrime (⊥ : Ideal ℤ) ∧
      (∀ Q : Ideal ℤ, (⊤ : Ideal ℤ).radical < Q → IsWeaklyQIdeal Q ⊤) ∧
      ¬ IsWeaklyPrime (⊤ : Ideal ℤ).radical := by
  refine ⟨isQuasiPrime_iff_isPrime_radical.mpr ?_, fun Q hQ ↦ (not_lt_of_ge ?_ hQ).elim, ?_⟩
  · have hbot : (⊥ : Ideal ℤ).IsPrime := inferInstance
    rwa [hbot.radical]
  · rw [Ideal.radical_top]
    exact le_top
  · rw [Ideal.radical_top]
    exact not_isWeaklyPrime_top

/-- Equivalence of being a weakly primary ideal, a weakly $\sqrt{I}$-ideal, and a weakly $Q$-ideal
for every ideal $Q$ containing $\sqrt{I}$. -/
theorem tfae_isWeaklyPrimary (I : Ideal A) :
    List.TFAE
      [IsWeaklyPrimary I,
       IsWeaklyQIdeal I.radical I,
       ∀ Q : Ideal A, I.radical ≤ Q → IsWeaklyQIdeal Q I] := by
  tfae_have 1 ↔ 2 := isWeaklyPrimary_iff_isWeaklyQIdeal_radical
  tfae_have 2 → 3 := fun h Q hQ ↦ h.mono_left hQ
  tfae_have 3 → 2 := fun h ↦ h I.radical le_rfl
  tfae_finish

/-! ### Intersections and colon ideals -/

/-- Any nonempty indexed intersection of weakly $Q$-ideals is a weakly $Q$-ideal. -/
theorem isWeaklyQIdeal_iInf {ι : Type*} [Nonempty ι] {Q : Ideal A} {I : ι → Ideal A}
    (h : ∀ i, IsWeaklyQIdeal Q (I i)) : IsWeaklyQIdeal Q (⨅ i, I i) := by
  have hne_top : (⨅ i, I i) ≠ ⊤ :=
    let i₀ := Classical.arbitrary ι
    ne_top_of_le_ne_top (h i₀).ne_top (iInf_le I i₀)
  refine isWeaklyQIdeal_iff.mpr ⟨hne_top, fun {x y} hne hxy hxQ ↦ ?_⟩
  rw [Ideal.mem_iInf] at hxy ⊢
  exact fun i ↦ (h i).mem_of_mul_mem hne (hxy i) hxQ

/-- Any nonempty set intersection of weakly $Q$-ideals is a weakly $Q$-ideal. -/
theorem isWeaklyQIdeal_sInf {Q : Ideal A} {S : Set (Ideal A)} (hS : S.Nonempty)
    (h : ∀ I ∈ S, IsWeaklyQIdeal Q I) : IsWeaklyQIdeal Q (sInf S) := by
  obtain ⟨I₀, hI₀⟩ := hS
  have hne_top : sInf S ≠ ⊤ :=
    ne_top_of_le_ne_top (h I₀ hI₀).ne_top (sInf_le hI₀)
  refine isWeaklyQIdeal_iff.mpr ⟨hne_top, fun {x y} hne hxy hxQ ↦ ?_⟩
  rw [Ideal.mem_sInf] at hxy ⊢
  exact fun I hIS ↦ (h I hIS).mem_of_mul_mem hne (hxy hIS) hxQ

/-- If $B \nsubseteq I$ (which forces $B$ to be nonempty) and both $(0 : B)$ and $I$ are weakly
$Q$-ideals, then $(I : B)$ is a weakly $Q$-ideal. -/
theorem isWeaklyQIdeal_colon {I Q : Ideal A} {B : Set A} (hBI : ¬ B ⊆ (I : Set A))
    (hbot : IsWeaklyQIdeal Q ((⊥ : Ideal A).colon B)) (hI : IsWeaklyQIdeal Q I) :
    IsWeaklyQIdeal Q (I.colon B) := by
  have hne_top : I.colon B ≠ ⊤ := Submodule.colon_eq_top_iff_subset.not.mpr hBI
  refine isWeaklyQIdeal_iff.mpr ⟨hne_top, fun {x y} hne hxy hxQ ↦ ?_⟩
  by_cases hzero : ∀ b ∈ B, (x * y) * b = 0
  · have hxy_bot : x * y ∈ (⊥ : Ideal A).colon B := by
      rw [Submodule.mem_colon]
      intro b hb
      rw [smul_eq_mul, Submodule.mem_bot]
      exact hzero b hb
    have hy_bot : y ∈ (⊥ : Ideal A).colon B := hbot.mem_of_mul_mem hne hxy_bot hxQ
    exact Submodule.colon_mono bot_le Set.Subset.rfl hy_bot
  · push Not at hzero
    obtain ⟨b₀, hb₀, hxyb₀⟩ := hzero
    let I₁ : Ideal A := Ideal.span {x}
    let I₂ : Ideal A := Ideal.span {y} * Ideal.span B
    have hmul_ne : I₁ * I₂ ≠ ⊥ := by
      intro hbot_eq
      have hmem : (x * y) * b₀ ∈ (⊥ : Ideal A) := by
        rw [← hbot_eq, mul_assoc x y b₀]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl)
          (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span hb₀))
      exact hxyb₀ ((Submodule.mem_bot A).mp hmem)
    have hmul_le : I₁ * I₂ ≤ I := by
      have hsp_le : Ideal.span B ≤ I.colon {x * y} := by
        rw [Ideal.span_le]
        intro b hb
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact Submodule.mem_colon.mp hxy b hb
      have hprod_le : Ideal.span {x * y} * Ideal.span B ≤ I := by
        rw [Ideal.mul_comm, ← Ideal.le_colon_set_iff]
        intro b hb
        rw [Ideal.mem_colon_set_iff]
        intro s hs
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
        have hbx : b * (x * y) ∈ I := by
          have := hsp_le hb
          rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
        have hassoc : b * (x * y * r) = (b * (x * y)) * r := (mul_assoc b (x * y) r).symm
        rw [hassoc]
        exact I.mul_mem_right r hbx
      have heq : I₁ * I₂ = Ideal.span {x * y} * Ideal.span B := by
        dsimp only [I₁, I₂]
        rw [← Ideal.mul_assoc, Ideal.span_singleton_mul_span_singleton]
      exact heq ▸ hprod_le
    have h15 :
        IsWeaklyQIdeal Q I ↔
          ∀ I₁ I₂ : Ideal A, I₁ * I₂ ≠ ⊥ → I₁ * I₂ ≤ I → I₁ ≤ Q ∨ I₂ ≤ I :=
      (tfae_isWeaklyQIdeal (Q := Q) hI.ne_top).out 1 5
    have h5 : I₁ ≤ Q ∨ I₂ ≤ I := h15.mp hI I₁ I₂ hmul_ne hmul_le
    have hyB : I₂ ≤ I := h5.resolve_left fun hQ ↦ hxQ (hQ (Ideal.subset_span rfl))
    rw [Submodule.mem_colon]
    intro b hb
    rw [smul_eq_mul]
    exact hyB (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span hb))

/-! ### Nilpotence and Nakayama-type vanishing -/

/-- If a weakly $Q$-ideal $I$ is not a $Q$-ideal, then $I^2 = \bot$. -/
theorem sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal {Q I : Ideal A} (hw : IsWeaklyQIdeal Q I)
    (hnq : ¬ IsQIdeal Q I) : I ^ 2 = ⊥ := by
  by_contra hne
  apply hnq
  refine isQIdeal_iff.mpr ⟨hw.ne_top, fun {x y} hxy hxQ ↦ ?_⟩
  by_cases hxy0 : x * y = 0
  · by_cases hxI : ∃ a ∈ I, x * a ≠ 0
    · obtain ⟨a, haI, hxa0⟩ := hxI
      have hxa : x * (y + a) ≠ 0 := by
        rw [mul_add, hxy0, zero_add]
        exact hxa0
      have hxaI : x * (y + a) ∈ I := by
        rw [mul_add, hxy0, zero_add]
        exact I.mul_mem_left x haI
      have hya : y + a ∈ I := hw.mem_of_mul_mem hxa hxaI hxQ
      exact add_sub_cancel_right y a ▸ I.sub_mem hya haI
    · push Not at hxI
      by_cases hyI : ∃ b ∈ I, y * b ≠ 0
      · obtain ⟨b, hbI, hyb0⟩ := hyI
        have hxbQ : x + b ∉ Q := fun hmem ↦
          hxQ (add_sub_cancel_right x b ▸ Q.sub_mem hmem (hw.le hbI))
        have hxb_ne : (x + b) * y ≠ 0 := by
          rw [add_mul, hxy0, zero_add, mul_comm]
          exact hyb0
        have hxbI : (x + b) * y ∈ I := by
          rw [add_mul, hxy0, zero_add]
          exact I.mul_mem_right y hbI
        exact hw.mem_of_mul_mem hxb_ne hxbI hxbQ
      · push Not at hyI
        have hex : ∃ a ∈ I, ∃ b ∈ I, a * b ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          rw [pow_two, ← le_bot_iff, Ideal.mul_le]
          intro a ha b hb
          exact (Submodule.mem_bot A).mpr (hall a ha b hb)
        obtain ⟨a, haI, b, hbI, hab0⟩ := hex
        have hxbQ : x + b ∉ Q := fun hmem ↦
          hxQ (add_sub_cancel_right x b ▸ Q.sub_mem hmem (hw.le hbI))
        have hprod_eq : (x + b) * (y + a) = a * b := by
          calc
            (x + b) * (y + a) = x * y + x * a + y * b + a * b := by ring
            _ = 0 + 0 + 0 + a * b := by rw [hxy0, hxI a haI, hyI b hbI]
            _ = a * b := by ring
        have hprod_ne : (x + b) * (y + a) ≠ 0 := hprod_eq ▸ hab0
        have hprod_I : (x + b) * (y + a) ∈ I := hprod_eq ▸ I.mul_mem_right b haI
        have hya : y + a ∈ I := hw.mem_of_mul_mem hprod_ne hprod_I hxbQ
        exact add_sub_cancel_right y a ▸ I.sub_mem hya haI
  · exact hw.mem_of_mul_mem hxy0 hxy hxQ

/-- Nakayama-type vanishing theorem: if $I$ is a weakly $Q$-ideal that is not a $Q$-ideal, and $M$
is an $A$-module satisfying $I M = M$, then $M = 0$ (`Subsingleton M`). -/
theorem subsingleton_of_isWeaklyQIdeal_not_isQIdeal_of_smul_top {Q I : Ideal A}
    (hw : IsWeaklyQIdeal Q I) (hnq : ¬ IsQIdeal Q I) {M : Type*} [AddCommGroup M] [Module A M]
    (hIM : I • (⊤ : Submodule A M) = ⊤) : Subsingleton M := by
  have hsq : I ^ 2 = ⊥ := sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal hw hnq
  have htop : (⊤ : Submodule A M) = ⊥ := by
    calc
      (⊤ : Submodule A M) = I • (⊤ : Submodule A M) := hIM.symm
      _ = I • (I • (⊤ : Submodule A M)) := congrArg (I • ·) hIM.symm
      _ = (I * I) • (⊤ : Submodule A M) := (Submodule.mul_smul I I (⊤ : Submodule A M)).symm
      _ = (I ^ 2) • (⊤ : Submodule A M) := by rw [pow_two]
      _ = (⊥ : Ideal A) • (⊤ : Submodule A M) := by rw [hsq]
      _ = ⊥ := Submodule.bot_smul (⊤ : Submodule A M)
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := (Submodule.mem_bot A).mp (htop ▸ Submodule.mem_top)
  have hy : y = 0 := (Submodule.mem_bot A).mp (htop ▸ Submodule.mem_top)
  rw [hx, hy]

end Characterizations

end Papers.arxiv_2606_08055
