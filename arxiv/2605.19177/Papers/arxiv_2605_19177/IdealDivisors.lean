module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ángel Martínez-Avelar and Mario Pineda-Ruelas, "A formula
of counting divisors in integers rings: a generalization of the divisor function
$d_0(n)$", arXiv:2605.19177v1 (2026-05-18), https://arxiv.org/abs/2605.19177v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_19177/README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.RingTheory.DedekindDomain.DavenportConstant
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import PaperLib.RingTheory.DedekindDomain.CarlitzElasticity

/-!
# Ideal Divisors, Character Orthogonality, and Cyclic Class Group Structure

This module formalizes Sections 1 and 2 of Martínez-Avelar and Pineda-Ruelas
(`arXiv:2605.19177`), developing the ideal-divisor and principal-divisor vocabulary over
commutative semirings and Dedekind domains, character-orthogonality indicator identities over
finite abelian groups, the extremal characterization of the Davenport constant, a norm criterion
for non-principal prime ideals in number rings, and the decomposition of ideals into a maximal
principal factor times a short product of non-principal prime ideals when the class group is
finite cyclic.

## Main declarations

* **Ideal divisors, principal divisors, and common principal divisors**:
  `Ideal.IsIdealDivisor`, `Ideal.isIdealDivisor_def`, `Ideal.isIdealDivisor_iff`,
  `Ideal.IsIdealDivisor.ne_bot_right`, `Ideal.IsIdealDivisor.dvd`, `Ideal.IsIdealDivisor.le`,
  `Ideal.IsIdealDivisor.ne_bot_left`, `Ideal.isIdealDivisor_top_left`,
  `Ideal.isIdealDivisor_refl`, `Ideal.prod_pow_asIdeal_injOn`,
  `Ideal.isIdealDivisor_prod_pow_iff`, `Ideal.IsPrincipalIdealDivisor`,
  `Ideal.isPrincipalIdealDivisor_def`, `Ideal.isPrincipalIdealDivisor_iff`,
  `Ideal.isPrincipalIdealDivisor_top_left`, `Ideal.IsMaximalPrincipalDivisor`,
  `Ideal.isMaximalPrincipalDivisor_def`, `Ideal.isMaximalPrincipalDivisor_iff`,
  `Ideal.isMaximalPrincipalDivisor_iff_not_exists_lt`, `Ideal.exists_isMaximalPrincipalDivisor`,
  `Ideal.IsCommonPrincipalDivisor`, `Ideal.isCommonPrincipalDivisor_def`,
  `Ideal.isCommonPrincipalDivisor_iff`,
  `Ideal.isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair`,
  `Ideal.IsMaximalCommonPrincipalDivisor`, `Ideal.isMaximalCommonPrincipalDivisor_def`,
  `Ideal.isMaximalCommonPrincipalDivisor_iff`,
  `Ideal.isMaximalCommonPrincipalDivisor_iff_span_pair`,
  `Ideal.exists_isMaximalCommonPrincipalDivisor`, `Ideal.principalDivisorSet`,
  `Ideal.principalDivisorSet_def`, `Ideal.mem_principalDivisorSet`,
  `Ideal.principalDivisorSet_eq_setOf_isPrincipalIdealDivisor`,
  `Ideal.principalDivisorENatCount`, `Ideal.principalDivisorENatCount_def`,
  `Ideal.principalDivisorCount`, `Ideal.principalDivisorCount_def`,
  `Ideal.principalDivisorCount_top`, `Ideal.principalDivisorENatCount_top`,
  `Ideal.finite_principalDivisorSet`,
  `Ideal.coe_principalDivisorCount_eq_principalDivisorENatCount`.
* **Character orthogonality, Davenport constant, and norm non-principality**:
  `AddChar.inv_card_mul_sum_apply_eq_ite`, `AddChar.inv_natCard_mul_sum_apply_eq_ite`,
  `CommGroup.inv_natCard_mul_sum_monoidHom_complex_eq_ite`,
  `AddCommGroup.isLeast_davenportConstant`, `AddCommGroup.davenportConstant_eq_davenportConst`,
  `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_abs_norm_eq`,
  `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_natAbs_norm_eq`.
* **Cyclic class group ideal decomposition and generator divisibility**:
  `IsDedekindDomain.exists_prod_nonPrincipal_prime_of_isMaximalPrincipalDivisor`,
  `IsDedekindDomain.exists_span_mul_prod_nonPrincipal_prime_le_card_sub_one`,
  `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_nonPrincipal_prime`,
  `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_prime_or_top`,
  `Ideal.dvd_and_eq_span_of_span_pair_eq_span_mul`.

## Source correspondence

Cites `angel-mario.tex` (Sections 1–2, lines 46–172):
* Section 1.1 (lines 68–75) — `Ideal.IsIdealDivisor`, `Ideal.prod_pow_asIdeal_injOn`,
  `Ideal.isIdealDivisor_prod_pow_iff`, `Ideal.IsPrincipalIdealDivisor`,
  `Ideal.IsMaximalPrincipalDivisor`, `Ideal.isMaximalPrincipalDivisor_iff_not_exists_lt`,
  `Ideal.exists_isMaximalPrincipalDivisor`, `Ideal.IsCommonPrincipalDivisor`,
  `Ideal.isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair`,
  `Ideal.IsMaximalCommonPrincipalDivisor`, `Ideal.isMaximalCommonPrincipalDivisor_iff_span_pair`,
  `Ideal.exists_isMaximalCommonPrincipalDivisor`, `Ideal.principalDivisorSet`,
  `Ideal.principalDivisorENatCount`, `Ideal.principalDivisorCount`.
* Section 1.2, character orthogonality (lines 85–95) —
  `AddChar.inv_card_mul_sum_apply_eq_ite`, `AddChar.inv_natCard_mul_sum_apply_eq_ite`,
  `CommGroup.inv_natCard_mul_sum_monoidHom_complex_eq_ite`.
* Section 1.2, Davenport constant (line 105) —
  `AddCommGroup.isLeast_davenportConstant`, `AddCommGroup.davenportConstant_eq_davenportConst`,
  together with `IsAddCyclic.davenportConstant_eq_card` and `IsCyclic.davenportConstant_eq_card`
  from `PaperLib.GroupTheory.FiniteAbelian.Davenport`.
* Section 1.2, `\label{princi}` (lines 111–121) —
  `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_abs_norm_eq`,
  `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_natAbs_norm_eq`.
* Section 2, `\label{teoprinc}` and Remarks 1–3 (lines 129–171) —
  `IsDedekindDomain.exists_prod_nonPrincipal_prime_of_isMaximalPrincipalDivisor`,
  `IsDedekindDomain.exists_span_mul_prod_nonPrincipal_prime_le_card_sub_one`,
  `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_nonPrincipal_prime`,
  `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_prime_or_top`,
  `Ideal.dvd_and_eq_span_of_span_pair_eq_span_mul`.

## Formalization notes

* **Section 1.1, item 2 (line 71)**: the printed set-inclusion condition $(b) \subsetneq J
  \subseteq I$ reverses Dedekind-domain ideal containment relative to divisibility
  ($J \mid I \iff I \subseteq J$). A principal ideal divisor $J$ of $I$ strictly dividing $(b)$
  satisfies $I \subseteq J \subsetneq (b)$, formalized via divisibility maximality in
  `Ideal.IsMaximalPrincipalDivisor` and via repaired set containment in
  `Ideal.isMaximalPrincipalDivisor_iff_not_exists_lt`.
* **Section 1.1, item 4 (line 73)**: the printed condition $(\gamma) \mid (\ell)$ for every common
  principal ideal divisor $(\gamma)$ specifies a greatest common principal divisor under
  divisibility, which need not exist in non-UFD Dedekind domains (as illustrated in Section 2 on
  $\mathbb{Q}(\sqrt{10})$ and $\mathbb{Q}(\sqrt{195})$), whereas the decomposition proof in
  Section 2 (line 150) uses a maximal common principal divisor under divisibility on $(\alpha,
  \beta) \neq (0)$. `Ideal.IsMaximalCommonPrincipalDivisor` records maximality under divisibility
  together with $\alpha \neq 0 \lor \beta \neq 0$.
-/

public section

namespace Papers.arxiv_2605_19177

/-! ### 1. Ideal divisors, principal divisors, and common principal divisors -/

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- An ideal $J$ of a commutative semiring $R$ is an *ideal divisor* of $I$ if $I \neq \bot$ and
$J \mid I$. -/
def IsIdealDivisor (J I : Ideal R) : Prop :=
  I ≠ ⊥ ∧ J ∣ I

/-- Definitional unfolding of `Ideal.IsIdealDivisor`. -/
theorem isIdealDivisor_def (J I : Ideal R) :
    IsIdealDivisor J I = (I ≠ ⊥ ∧ J ∣ I) := by rfl

/-- Equivalence characterization of `Ideal.IsIdealDivisor`. -/
@[simp, grind =]
theorem isIdealDivisor_iff {J I : Ideal R} :
    IsIdealDivisor J I ↔ I ≠ ⊥ ∧ J ∣ I := Iff.rfl

/-- Right nonvanishing projection: if $J$ is an ideal divisor of $I$, then $I \neq \bot$. -/
theorem IsIdealDivisor.ne_bot_right {J I : Ideal R} (h : IsIdealDivisor J I) : I ≠ ⊥ := h.1

/-- Divisibility projection: if $J$ is an ideal divisor of $I$, then $J \mid I$. -/
theorem IsIdealDivisor.dvd {J I : Ideal R} (h : IsIdealDivisor J I) : J ∣ I := h.2

/-- Ideal containment from divisibility: if $J$ is an ideal divisor of $I$, then $I \le J$. -/
theorem IsIdealDivisor.le {J I : Ideal R} (h : IsIdealDivisor J I) : I ≤ J :=
  Ideal.le_of_dvd h.2

/-- Left nonvanishing: any ideal divisor $J$ of a nonzero ideal $I$ satisfies $J \neq \bot$. -/
theorem IsIdealDivisor.ne_bot_left {J I : Ideal R} (h : IsIdealDivisor J I) : J ≠ ⊥ := by
  rintro rfl
  exact h.ne_bot_right (le_bot_iff.mp h.le)

/-- The unit ideal $\top$ is an ideal divisor of $I$ if and only if $I \neq \bot$. -/
theorem isIdealDivisor_top_left {I : Ideal R} :
    IsIdealDivisor (⊤ : Ideal R) I ↔ I ≠ ⊥ := by
  rw [isIdealDivisor_iff, ← Ideal.one_eq_top]
  exact and_iff_left (one_dvd I)

/-- An ideal $I$ is an ideal divisor of itself if and only if $I \neq \bot$. -/
theorem isIdealDivisor_refl {I : Ideal R} :
    IsIdealDivisor I I ↔ I ≠ ⊥ := by
  simp

/-- An ideal $J$ of $R$ is a *principal ideal divisor* of $I$ if $J$ is an ideal divisor of $I$
and $J$ is principal. -/
def IsPrincipalIdealDivisor (J I : Ideal R) : Prop :=
  IsIdealDivisor J I ∧ J.IsPrincipal

/-- Definitional unfolding of `Ideal.IsPrincipalIdealDivisor`. -/
theorem isPrincipalIdealDivisor_def (J I : Ideal R) :
    IsPrincipalIdealDivisor J I = (IsIdealDivisor J I ∧ J.IsPrincipal) := by rfl

/-- Equivalence characterization of `Ideal.IsPrincipalIdealDivisor`. -/
@[simp, grind =]
theorem isPrincipalIdealDivisor_iff {J I : Ideal R} :
    IsPrincipalIdealDivisor J I ↔ IsIdealDivisor J I ∧ J.IsPrincipal := Iff.rfl

/-- The unit ideal $\top$ is a principal ideal divisor of $I$ if and only if $I \neq \bot$. -/
theorem isPrincipalIdealDivisor_top_left {I : Ideal R} :
    IsPrincipalIdealDivisor (⊤ : Ideal R) I ↔ I ≠ ⊥ := by
  rw [isPrincipalIdealDivisor_iff, isIdealDivisor_top_left]
  exact and_iff_left ⟨⟨1, by simp⟩⟩

/-- An ideal $J$ of $R$ is a *maximal principal ideal divisor* of $I$ if $J$ is a principal ideal
divisor of $I$ and every principal ideal divisor $K$ of $I$ divisible by $J$ equals $J$. -/
def IsMaximalPrincipalDivisor (J I : Ideal R) : Prop :=
  IsPrincipalIdealDivisor J I ∧ ∀ K : Ideal R, IsPrincipalIdealDivisor K I → J ∣ K → K = J

/-- Definitional unfolding of `Ideal.IsMaximalPrincipalDivisor`. -/
theorem isMaximalPrincipalDivisor_def (J I : Ideal R) :
    IsMaximalPrincipalDivisor J I =
      (IsPrincipalIdealDivisor J I ∧
        ∀ K : Ideal R, IsPrincipalIdealDivisor K I → J ∣ K → K = J) := by rfl

/-- Equivalence characterization of `Ideal.IsMaximalPrincipalDivisor`. -/
@[grind =]
theorem isMaximalPrincipalDivisor_iff {J I : Ideal R} :
    IsMaximalPrincipalDivisor J I ↔
      IsPrincipalIdealDivisor J I ∧
        ∀ K : Ideal R, IsPrincipalIdealDivisor K I → J ∣ K → K = J := Iff.rfl

/-- An ideal $J$ of $R$ is a *common principal ideal divisor* of $\alpha$ and $\beta$ if $J$ is
principal and contains both $\mathrm{span}\{\alpha\}$ and $\mathrm{span}\{\beta\}$. -/
def IsCommonPrincipalDivisor (J : Ideal R) (α β : R) : Prop :=
  J.IsPrincipal ∧ Ideal.span ({α} : Set R) ≤ J ∧ Ideal.span ({β} : Set R) ≤ J

/-- Definitional unfolding of `Ideal.IsCommonPrincipalDivisor`. -/
theorem isCommonPrincipalDivisor_def (J : Ideal R) (α β : R) :
    IsCommonPrincipalDivisor J α β =
      (J.IsPrincipal ∧ Ideal.span ({α} : Set R) ≤ J ∧ Ideal.span ({β} : Set R) ≤ J) := by rfl

/-- Equivalence characterization of `Ideal.IsCommonPrincipalDivisor`. -/
@[simp, grind =]
theorem isCommonPrincipalDivisor_iff {J : Ideal R} {α β : R} :
    IsCommonPrincipalDivisor J α β ↔
      J.IsPrincipal ∧ Ideal.span ({α} : Set R) ≤ J ∧ Ideal.span ({β} : Set R) ≤ J := Iff.rfl

/-- An ideal $J$ of $R$ is a *maximal common principal ideal divisor* of $\alpha$ and $\beta$
(not both zero) if $J$ is a common principal ideal divisor of $\alpha$ and $\beta$ that is maximal
under ideal divisibility among common principal ideal divisors of $\alpha$ and $\beta$. -/
def IsMaximalCommonPrincipalDivisor (J : Ideal R) (α β : R) : Prop :=
  IsCommonPrincipalDivisor J α β ∧ (α ≠ 0 ∨ β ≠ 0) ∧
    ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → J ∣ K → K = J

/-- Definitional unfolding of `Ideal.IsMaximalCommonPrincipalDivisor`. -/
theorem isMaximalCommonPrincipalDivisor_def (J : Ideal R) (α β : R) :
    IsMaximalCommonPrincipalDivisor J α β =
      (IsCommonPrincipalDivisor J α β ∧ (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → J ∣ K → K = J) := by rfl

/-- Equivalence characterization of `Ideal.IsMaximalCommonPrincipalDivisor`. -/
@[grind =]
theorem isMaximalCommonPrincipalDivisor_iff {J : Ideal R} {α β : R} :
    IsMaximalCommonPrincipalDivisor J α β ↔
      IsCommonPrincipalDivisor J α β ∧ (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → J ∣ K → K = J := Iff.rfl

/-- An ideal $J$ of $R$ is a *greatest common principal ideal divisor* of $\alpha$ and $\beta$ if
$J$ is a common principal ideal divisor of $\alpha$ and $\beta$ divisible by every common principal
ideal divisor $K$ of $\alpha$ and $\beta$. -/
def IsGreatestCommonPrincipalDivisor (J : Ideal R) (α β : R) : Prop :=
  IsCommonPrincipalDivisor J α β ∧ ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → K ∣ J

/-- Definitional unfolding of `Ideal.IsGreatestCommonPrincipalDivisor`. -/
theorem isGreatestCommonPrincipalDivisor_def (J : Ideal R) (α β : R) :
    IsGreatestCommonPrincipalDivisor J α β =
      (IsCommonPrincipalDivisor J α β ∧ ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → K ∣ J) := by
  rfl

/-- Equivalence characterization of `Ideal.IsGreatestCommonPrincipalDivisor`. -/
@[grind =]
theorem isGreatestCommonPrincipalDivisor_iff {J : Ideal R} {α β : R} :
    IsGreatestCommonPrincipalDivisor J α β ↔
      IsCommonPrincipalDivisor J α β ∧ ∀ K : Ideal R, IsCommonPrincipalDivisor K α β → K ∣ J :=
  Iff.rfl

/-- The set of principal ideals dividing a given ideal $I \subseteq R$. -/
def principalDivisorSet (I : Ideal R) : Set (Ideal R) :=
  {J : Ideal R | J ∣ I ∧ J.IsPrincipal}

/-- Definitional unfolding of `Ideal.principalDivisorSet`. -/
theorem principalDivisorSet_def (I : Ideal R) :
    principalDivisorSet I = {J : Ideal R | J ∣ I ∧ J.IsPrincipal} := by rfl

/-- Membership characterization for `Ideal.principalDivisorSet`. -/
@[simp, grind =]
theorem mem_principalDivisorSet {I J : Ideal R} :
    J ∈ principalDivisorSet I ↔ J ∣ I ∧ J.IsPrincipal := Iff.rfl

/-- For a nonzero ideal $I \neq \bot$, `principalDivisorSet I` coincides with the set of principal
ideal divisors of $I$. -/
theorem principalDivisorSet_eq_setOf_isPrincipalIdealDivisor {I : Ideal R} (hI : I ≠ ⊥) :
    principalDivisorSet I = {J : Ideal R | IsPrincipalIdealDivisor J I} := by
  ext J
  simp [hI]

/-- The extended natural cardinality (`ℕ∞`) of the set of principal ideals dividing $I$. -/
noncomputable def principalDivisorENatCount (I : Ideal R) : ℕ∞ :=
  (principalDivisorSet I).encard

/-- Definitional unfolding of `Ideal.principalDivisorENatCount`. -/
theorem principalDivisorENatCount_def (I : Ideal R) :
    principalDivisorENatCount I = (principalDivisorSet I).encard := by rfl

/-- The `ℕ`-valued `Nat.card` count of principal ideals dividing $I$. -/
noncomputable def principalDivisorCount (I : Ideal R) : ℕ :=
  Nat.card {J : Ideal R // J ∣ I ∧ J.IsPrincipal}

/-- Definitional unfolding of `Ideal.principalDivisorCount`. -/
theorem principalDivisorCount_def (I : Ideal R) :
    principalDivisorCount I = Nat.card {J : Ideal R // J ∣ I ∧ J.IsPrincipal} := by rfl

private lemma principalDivisorSet_top_eq :
    principalDivisorSet (⊤ : Ideal R) = {⊤} := by
  ext J
  simp only [mem_principalDivisorSet, Ideal.dvd_top_iff, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  rintro rfl
  exact ⟨⟨1, by simp⟩⟩

/-- The unit ideal $\top$ has exactly $1$ principal divisor (`Nat.card`). -/
@[simp]
theorem principalDivisorCount_top : principalDivisorCount (⊤ : Ideal R) = 1 := by
  have huniq : Unique {J : Ideal R // J ∣ ⊤ ∧ J.IsPrincipal} :=
    { default := ⟨⊤, dvd_rfl, ⟨⟨1, by simp⟩⟩⟩
      uniq := fun ⟨J, hdvd, _⟩ ↦ Subtype.ext (Ideal.dvd_top_iff.mp hdvd) }
  exact Nat.card_unique

/-- The unit ideal $\top$ has extended principal-divisor count $1 \in \mathbb{N}_\infty$. -/
@[simp]
theorem principalDivisorENatCount_top : principalDivisorENatCount (⊤ : Ideal R) = 1 := by
  rw [principalDivisorENatCount_def, principalDivisorSet_top_eq, Set.encard_singleton]

/-- If $I = \mathrm{span}\{\alpha, \beta\}$ factors as $\mathrm{span}\{\gamma\} \cdot \prod_i
T_i^{c_i}$ over a commutative semiring $R$, then $\gamma \mid \alpha$, $\gamma \mid \beta$, and
$\gamma \in I$ implies $I = \mathrm{span}\{\gamma\}$. -/
theorem dvd_and_eq_span_of_span_pair_eq_span_mul {I : Ideal R} {α β γ : R} {m : ℕ}
    {T : Fin m → Ideal R} {c : Fin m → ℕ} (hI : I = Ideal.span ({α, β} : Set R))
    (hdecomp : I = Ideal.span ({γ} : Set R) * ∏ i, T i ^ c i) :
    γ ∣ α ∧ γ ∣ β ∧ (γ ∈ I → I = Ideal.span ({γ} : Set R)) := by
  have hle : I ≤ Ideal.span ({γ} : Set R) := Ideal.le_of_dvd ⟨∏ i, T i ^ c i, hdecomp⟩
  have hα : α ∈ Ideal.span ({γ} : Set R) := hle (hI ▸ Ideal.subset_span (by simp))
  have hβ : β ∈ Ideal.span ({γ} : Set R) := hle (hI ▸ Ideal.subset_span (by simp))
  refine ⟨Ideal.mem_span_singleton.mp hα, Ideal.mem_span_singleton.mp hβ, fun hγ ↦ ?_⟩
  exact le_antisymm hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hγ))

private lemma span_pair_ne_bot_iff {α β : R} :
    Ideal.span ({α, β} : Set R) ≠ ⊥ ↔ α ≠ 0 ∨ β ≠ 0 := by
  rw [ne_eq, Ideal.span_eq_bot]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! h0
    rcases h0 with ⟨rfl, rfl⟩
    exact h fun x hx ↦ by simpa using hx
  · rintro (hα | hβ) h
    · exact hα (h α (by simp))
    · exact hβ (h β (by simp))

end CommSemiring

section DedekindDomain

open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma prod_pow_asIdeal_ne_bot {ι : Type*} (s : Finset ι)
    (𝔭 : ι → IsDedekindDomain.HeightOneSpectrum R) (f : ι → ℕ) :
    (∏ i ∈ s, (𝔭 i).asIdeal ^ f i) ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (f i) (𝔭 i).ne_bot

private lemma normalizedFactors_prod_pow_asIdeal {ι : Type*} (s : Finset ι)
    (𝔭 : ι → IsDedekindDomain.HeightOneSpectrum R) (f : ι → ℕ) :
    normalizedFactors (∏ i ∈ s, (𝔭 i).asIdeal ^ f i) =
      ∑ i ∈ s, Multiset.replicate (f i) (𝔭 i).asIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      normalizedFactors_mul (pow_ne_zero (f a) (𝔭 a).ne_bot) (prod_pow_asIdeal_ne_bot s 𝔭 f),
      normalizedFactors_of_irreducible_pow (𝔭 a).prime.irreducible (f a), normalize_eq, ih]

private lemma count_normalizedFactors_prod_pow_asIdeal {g : ℕ}
    {𝔭 : Fin g → IsDedekindDomain.HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭)
    (f : Fin g → ℕ) (j : Fin g) :
    Multiset.count (𝔭 j).asIdeal (normalizedFactors (∏ i, (𝔭 i).asIdeal ^ f i)) = f j := by
  classical
  rw [normalizedFactors_prod_pow_asIdeal Finset.univ 𝔭 f, Multiset.count_sum']
  have hterm : ∀ i : Fin g,
      Multiset.count (𝔭 j).asIdeal (Multiset.replicate (f i) (𝔭 i).asIdeal) =
        if i = j then f i else 0 := fun i ↦ by
    rw [Multiset.count_replicate]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right hij, ite_eq_right]
      exact fun h ↦ hij (h𝔭 (IsDedekindDomain.HeightOneSpectrum.ext h))
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of prime-ideal exponents: in a Dedekind domain $R$, if $\mathfrak{p}_1, \dots,
\mathfrak{p}_g$ are pairwise distinct height-one prime ideals, equality of products
$\prod_i \mathfrak{p}_i^{f_1(i)} = \prod_i \mathfrak{p}_i^{f_2(i)}$ implies $f_1 = f_2$. -/
theorem prod_pow_asIdeal_injOn {g : ℕ} {𝔭 : Fin g → IsDedekindDomain.HeightOneSpectrum R}
    (h𝔭 : Function.Injective 𝔭) {f₁ f₂ : Fin g → ℕ}
    (h : ∏ i, (𝔭 i).asIdeal ^ f₁ i = ∏ i, (𝔭 i).asIdeal ^ f₂ i) : f₁ = f₂ := by
  funext j
  rw [← count_normalizedFactors_prod_pow_asIdeal h𝔭 f₁ j, h,
    count_normalizedFactors_prod_pow_asIdeal h𝔭 f₂ j]

/-- Prime-exponent characterization of ideal divisors in a Dedekind domain: for pairwise distinct
height-one prime ideals $\mathfrak{p}_1, \dots, \mathfrak{p}_g$ and exponents $e_1, \dots, e_g \in
\mathbb{N}$, an ideal $J$ is an ideal divisor of $\prod_i \mathfrak{p}_i^{e_i}$ if and only if
$J = \prod_i \mathfrak{p}_i^{f_i}$ for some tuple $f$ satisfying $f_i \le e_i$ for all $i$. -/
theorem isIdealDivisor_prod_pow_iff {g : ℕ} {𝔭 : Fin g → IsDedekindDomain.HeightOneSpectrum R}
    (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ} {J : Ideal R} :
    IsIdealDivisor J (∏ i, (𝔭 i).asIdeal ^ e i) ↔
      ∃ f : Fin g → ℕ, (∀ i, f i ≤ e i) ∧ J = ∏ i, (𝔭 i).asIdeal ^ f i := by
  classical
  have hP0 : (∏ i, (𝔭 i).asIdeal ^ e i) ≠ ⊥ := prod_pow_asIdeal_ne_bot Finset.univ 𝔭 e
  refine ⟨fun hJ ↦ ?_, fun ⟨f, hf, hJ⟩ ↦ ?_⟩
  · have hJ0 : J ≠ ⊥ := hJ.ne_bot_left
    have hle : normalizedFactors J ≤ normalizedFactors (∏ i, (𝔭 i).asIdeal ^ e i) :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hP0).mp hJ.dvd
    let f : Fin g → ℕ := fun i ↦ Multiset.count (𝔭 i).asIdeal (normalizedFactors J)
    have hf : ∀ i, f i ≤ e i := fun i ↦ by
      simpa [f, count_normalizedFactors_prod_pow_asIdeal h𝔭 e i] using
        Multiset.le_iff_count.mp hle (𝔭 i).asIdeal
    refine ⟨f, hf, ?_⟩
    have hnf : normalizedFactors J = normalizedFactors (∏ i, (𝔭 i).asIdeal ^ f i) := by
      ext Q
      by_cases hQ : ∃ j : Fin g, Q = (𝔭 j).asIdeal
      · obtain ⟨j, rfl⟩ := hQ
        rw [count_normalizedFactors_prod_pow_asIdeal h𝔭 f j]
      · push Not at hQ
        have hQP : Multiset.count Q (normalizedFactors (∏ i, (𝔭 i).asIdeal ^ e i)) = 0 := by
          rw [normalizedFactors_prod_pow_asIdeal Finset.univ 𝔭 e, Multiset.count_sum']
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Multiset.count_replicate, ite_eq_right fun h ↦ hQ i h.symm]
        have hQJ : Multiset.count Q (normalizedFactors J) = 0 :=
          Nat.eq_zero_of_le_zero ((Multiset.le_iff_count.mp hle Q).trans hQP.le)
        have hQf : Multiset.count Q (normalizedFactors (∏ i, (𝔭 i).asIdeal ^ f i)) = 0 := by
          rw [normalizedFactors_prod_pow_asIdeal Finset.univ 𝔭 f, Multiset.count_sum']
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Multiset.count_replicate, ite_eq_right fun h ↦ hQ i h.symm]
        rw [hQJ, hQf]
    rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hnf,
      Ideal.prod_normalizedFactors_eq_self (prod_pow_asIdeal_ne_bot Finset.univ 𝔭 f)]
  · refine ⟨hP0, hJ ▸ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow _ (hf i)⟩

/-- Set-inclusion characterization of maximal principal ideal divisors in a Dedekind domain $R$:
$J$ is a maximal principal ideal divisor of $I$ if and only if $J$ is a principal ideal divisor of
$I$ and there is no principal ideal divisor $K$ of $I$ satisfying $I \le K < J$. -/
theorem isMaximalPrincipalDivisor_iff_not_exists_lt {J I : Ideal R} :
    IsMaximalPrincipalDivisor J I ↔
      IsPrincipalIdealDivisor J I ∧
        ¬ ∃ K : Ideal R, IsPrincipalIdealDivisor K I ∧ I ≤ K ∧ K < J := by
  rw [isMaximalPrincipalDivisor_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hmax ⟨K, hKI, -, hKJ⟩
    exact hKJ.ne (hmax K hKI (Ideal.dvd_iff_le.mpr hKJ.le))
  · intro hnot K hKI hJK
    have hKJ : K ≤ J := Ideal.le_of_dvd hJK
    by_contra hne
    exact hnot ⟨K, hKI, hKI.1.le, lt_of_le_of_ne hKJ hne⟩

/-- Every nonzero ideal $I \neq \bot$ of a Dedekind domain $R$ admits a maximal principal ideal
divisor generated by some element $b \in R$. -/
theorem exists_isMaximalPrincipalDivisor {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ b : R, IsMaximalPrincipalDivisor (Ideal.span ({b} : Set R)) I := by
  let A : Set ℕ :=
    {k : ℕ | ∃ K : Ideal R, IsPrincipalIdealDivisor K I ∧ (normalizedFactors K).card = k}
  have hne : A.Nonempty := ⟨0, ⊤, isPrincipalIdealDivisor_top_left.mpr hI, by
    rw [← Ideal.one_eq_top, normalizedFactors_one, Multiset.card_zero]⟩
  have hbdd : BddAbove A := ⟨(normalizedFactors I).card, by
    rintro k ⟨K, hK, rfl⟩
    exact Multiset.card_le_card
      ((dvd_iff_normalizedFactors_le_normalizedFactors hK.1.ne_bot_left hI).mp hK.1.dvd)⟩
  obtain ⟨J, hJI, hJcard⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨⟨b, rfl⟩⟩ := hJI.2
  rw [Ideal.submodule_span_eq] at hJI hJcard
  refine ⟨b, hJI, fun K hKI hJK ↦ ?_⟩
  have hle : normalizedFactors (Ideal.span ({b} : Set R)) ≤ normalizedFactors K :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hJI.1.ne_bot_left hKI.1.ne_bot_left).mp hJK
  have hcard_le :
      (normalizedFactors K).card ≤ (normalizedFactors (Ideal.span ({b} : Set R))).card :=
    hJcard ▸ le_csSup hbdd ⟨K, hKI, rfl⟩
  have hnf_eq : normalizedFactors (Ideal.span ({b} : Set R)) = normalizedFactors K :=
    Multiset.eq_of_le_of_card_le hle hcard_le
  rw [← Ideal.prod_normalizedFactors_eq_self hKI.1.ne_bot_left, ← hnf_eq,
    Ideal.prod_normalizedFactors_eq_self hJI.1.ne_bot_left]

/-- In a Dedekind domain $R$, if $\alpha$ and $\beta$ are not both zero, an ideal $J$ is a common
principal ideal divisor of $\alpha$ and $\beta$ if and only if $J$ is a principal ideal divisor of
$\mathrm{span}\{\alpha, \beta\}$. -/
theorem isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair {α β : R}
    (hαβ : α ≠ 0 ∨ β ≠ 0) {J : Ideal R} :
    IsCommonPrincipalDivisor J α β ↔
      IsPrincipalIdealDivisor J (Ideal.span ({α, β} : Set R)) := by
  have hne : Ideal.span ({α, β} : Set R) ≠ ⊥ := span_pair_ne_bot_iff.mpr hαβ
  rw [isCommonPrincipalDivisor_iff, isPrincipalIdealDivisor_iff, isIdealDivisor_iff,
    Ideal.dvd_iff_le]
  have hspan : Ideal.span ({α, β} : Set R) ≤ J ↔
      Ideal.span ({α} : Set R) ≤ J ∧ Ideal.span ({β} : Set R) ≤ J := by
    simp [Ideal.span_le, Set.insert_subset_iff]
  rw [hspan]
  tauto

/-- In a Dedekind domain $R$, an ideal $J$ is a maximal common principal ideal divisor of $\alpha$
and $\beta$ if and only if $J$ is a maximal principal ideal divisor of
$\mathrm{span}\{\alpha, \beta\}$. -/
theorem isMaximalCommonPrincipalDivisor_iff_span_pair {α β : R} {J : Ideal R} :
    IsMaximalCommonPrincipalDivisor J α β ↔
      IsMaximalPrincipalDivisor J (Ideal.span ({α, β} : Set R)) := by
  rw [isMaximalCommonPrincipalDivisor_iff, isMaximalPrincipalDivisor_iff]
  refine ⟨fun ⟨hJ, hαβ, hmax⟩ ↦ ?_, fun ⟨hJ, hmax⟩ ↦ ?_⟩
  · refine ⟨(isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mp hJ,
      fun K hK hJK ↦ hmax K
        ((isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mpr hK) hJK⟩
  · have hαβ : α ≠ 0 ∨ β ≠ 0 := span_pair_ne_bot_iff.mp hJ.1.ne_bot_right
    refine ⟨(isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mpr hJ, hαβ,
      fun K hK hJK ↦ hmax K
        ((isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mp hK) hJK⟩

/-- For any $\alpha, \beta \in R$ in a Dedekind domain $R$ with $\alpha \neq 0 \lor \beta \neq 0$,
there exists a maximal common principal ideal divisor $\mathrm{span}\{\ell\}$ of $\alpha$ and
$\beta$. -/
theorem exists_isMaximalCommonPrincipalDivisor {α β : R} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ∃ ℓ : R, IsMaximalCommonPrincipalDivisor (Ideal.span ({ℓ} : Set R)) α β := by
  obtain ⟨ℓ, hℓ⟩ := exists_isMaximalPrincipalDivisor (span_pair_ne_bot_iff.mpr hαβ)
  exact ⟨ℓ, isMaximalCommonPrincipalDivisor_iff_span_pair.mpr hℓ⟩

/-- Every nonzero ideal $I \neq \bot$ of a Dedekind domain $R$ has finitely many principal ideal
divisors. -/
theorem finite_principalDivisorSet {I : Ideal R} (hI : I ≠ ⊥) :
    (principalDivisorSet I).Finite := by
  classical
  let s : Finset (Ideal R) := ((normalizedFactors I).powerset.map Multiset.prod).toFinset
  refine s.finite_toSet.subset fun J hJ ↦ ?_
  have hJ0 : J ≠ ⊥ := (isIdealDivisor_iff.mpr ⟨hI, hJ.1⟩).ne_bot_left
  have hle : normalizedFactors J ≤ normalizedFactors I :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hI).mp hJ.1
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨normalizedFactors J, Multiset.mem_powerset.mpr hle,
    Ideal.prod_normalizedFactors_eq_self hJ0⟩

/-- For any nonzero ideal $I \neq \bot$ of a Dedekind domain $R$, the `ℕ`-valued count
`principalDivisorCount I` casts to `principalDivisorENatCount I` in `ℕ∞`. -/
theorem coe_principalDivisorCount_eq_principalDivisorENatCount {I : Ideal R} (hI : I ≠ ⊥) :
    (principalDivisorCount I : ℕ∞) = principalDivisorENatCount I := by
  rw [principalDivisorCount_def, principalDivisorENatCount_def]
  exact (finite_principalDivisorSet hI).cast_ncard_eq

end DedekindDomain

end Ideal

/-! ### 2. Character orthogonality, Davenport constant, and norm non-principality -/

namespace AddChar

/-- Normalized character-column orthogonality on a `Fintype` additive abelian group $G$:
$|G|^{-1} \sum_{\chi \in \widehat{G}} \chi(x)$ equals $1$ if $x = 0$ and $0$ otherwise. -/
theorem inv_card_mul_sum_apply_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ x = if x = 0 then 1 else 0 := by
  rw [AddChar.sum_apply_eq_ite]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · exact inv_mul_cancel₀ hcard
  · exact mul_zero _

/-- Normalized character-column orthogonality on a finite additive abelian group $G$:
$|G|^{-1} \sum_{\chi \in \widehat{G}} \chi(x)$ equals $1$ if $x = 0$ and $0$ otherwise. -/
theorem inv_natCard_mul_sum_apply_eq_ite {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (x : G) :
    (Nat.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ x = if x = 0 then 1 else 0 := by
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card]
  exact inv_card_mul_sum_apply_eq_ite x

end AddChar

namespace CommGroup

private def monoidHomComplexUnitsEquivAddChar (G : Type*) [CommGroup G] :
    (G →* ℂˣ) ≃ AddChar (Additive G) ℂ where
  toFun χ :=
    { toFun := fun a ↦ ((χ (Additive.toMul a) : ℂˣ) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by simp }
  invFun ψ := MonoidHom.toHomUnits
    { toFun := fun g ↦ ψ (Additive.ofMul g)
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [ψ.map_add_eq_mul] }
  left_inv χ := by
    ext g
    rfl
  right_inv ψ := by
    ext a
    rfl

/-- Normalized multiplicative character-column orthogonality on a finite commutative group $G$:
$|G|^{-1} \sum_{\chi : G \to \mathbb{C}^\times} \chi(x)$ equals $1$ if $x = 1$ and $0$
otherwise. -/
theorem inv_natCard_mul_sum_monoidHom_complex_eq_ite {G : Type*} [CommGroup G] [Finite G]
    [DecidableEq G] (x : G) :
    (Nat.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) = if x = 1 then 1 else 0 := by
  have hsum : ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) =
      ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul x) :=
    Fintype.sum_equiv (monoidHomComplexUnitsEquivAddChar G) _ _ fun _ ↦ rfl
  have hcard : Nat.card G = Nat.card (Additive G) := Nat.card_congr Additive.ofMul
  rw [hsum, hcard, AddChar.inv_natCard_mul_sum_apply_eq_ite]
  simp

end CommGroup

namespace AddCommGroup

/-- Extremal characterization of Davenport's constant $D(G)$ of a finite additive abelian group $G$
as the least natural number $k$ such that every sequence in $G$ of length $n \ge k$ possesses a
nonempty zero-sum subsequence. -/
theorem isLeast_davenportConstant (G : Type*) [_root_.AddCommGroup G] [Finite G] :
    IsLeast {k : ℕ | ∀ ⦃n : ℕ⦄, k ≤ n → ∀ S : Fin n → G,
      ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, S i = 0}
      (_root_.AddCommGroup.davenportConstant G) := by
  refine ⟨fun n hn S ↦ AddCommMonoid.not_isZeroSumFree_iff.mp
    (_root_.AddCommGroup.not_isZeroSumFree_of_davenportConstant_le hn S), fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨I, ⟨i, -⟩, -⟩ := hk le_rfl (0 : Fin 0 → G)
    exact i.elim0
  · exact (_root_.AddCommGroup.davenportConstant_le_iff hk0).mpr fun S ↦
      AddCommMonoid.not_isZeroSumFree_iff.mpr (hk le_rfl S)

/-- Agreement between the zero-sum-free infimum definition `AddCommGroup.davenportConstant G` and
the minimal-zero-sum supremum definition `davenportConst G` on every finite additive abelian
group $G$. -/
theorem davenportConstant_eq_davenportConst (G : Type*) [_root_.AddCommGroup G] [Finite G] :
    _root_.AddCommGroup.davenportConstant G = davenportConst G := by
  have hpos : 1 ≤ davenportConst G := davenportConst_pos G
  refine le_antisymm ?_ ?_
  · exact (_root_.AddCommGroup.davenportConstant_le_iff (Nat.pos_of_ne_zero (by omega))).mpr
      fun S ↦ AddCommMonoid.not_isZeroSumFree_iff.mpr
        (hasZeroSumSubseq_of_davenportConst_le le_rfl S)
  · obtain ⟨a, ha⟩ := exists_isMinimalZeroSumSeq_davenportConst G
    let g : Fin (davenportConst G - 1) → G := fun i ↦ a (Fin.castLE (by omega) i)
    have hg : AddCommMonoid.IsZeroSumFree g := by
      rw [AddCommMonoid.isZeroSumFree_iff]
      intro S hSne hsum
      let emb : Fin (davenportConst G - 1) ↪ Fin (davenportConst G) :=
        ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
      have hmap_sum : ∑ j ∈ S.map emb, a j = 0 := by simpa [emb, g] using hsum
      have huniv : S.map emb = Finset.univ :=
        (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha).2
          (S.map emb) (hSne.map) hmap_sum
      have hcard := congrArg Finset.card huniv
      have hSle : S.card ≤ davenportConst G - 1 :=
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hlt : davenportConst G - 1 < _root_.AddCommGroup.davenportConstant G :=
      _root_.AddCommGroup.lt_davenportConstant_iff.mpr ⟨g, hg⟩
    omega

end AddCommGroup

namespace NumberField.RingOfIntegers

/-- Norm criterion for non-principality of a prime ideal $\mathfrak{p} \subseteq \mathcal{O}_K$ of
the ring of integers of a number field $K$: if no element $\alpha \in \mathcal{O}_K$ satisfies
$|N_{K/\mathbb{Q}}(\alpha)| = N(\mathfrak{p})$ in $\mathbb{Q}$, then $\mathfrak{p}$ is not
principal. -/
theorem not_isPrincipal_of_not_exists_abs_norm_eq {K : Type*} [Field K] [NumberField K]
    {𝔭 : Ideal (_root_.NumberField.RingOfIntegers K)} [𝔭.IsPrime]
    (h : ¬ ∃ α : _root_.NumberField.RingOfIntegers K,
      |Algebra.norm ℚ (α : K)| = (Ideal.absNorm 𝔭 : ℚ)) :
    ¬ 𝔭.IsPrincipal := by
  rintro ⟨⟨α, rfl⟩⟩
  refine h ⟨α, ?_⟩
  rw [Ideal.submodule_span_eq, Ideal.absNorm_span_singleton,
    ← Algebra.coe_norm_int α, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Integer-norm variant of the non-principality criterion for a prime ideal $\mathfrak{p}
\subseteq \mathcal{O}_K$: if no element $\alpha \in \mathcal{O}_K$ satisfies
$|N_{\mathcal{O}_K/\mathbb{Z}}(\alpha)| = N(\mathfrak{p})$ in $\mathbb{N}$, then $\mathfrak{p}$ is
not principal. -/
theorem not_isPrincipal_of_not_exists_natAbs_norm_eq {K : Type*} [Field K] [NumberField K]
    {𝔭 : Ideal (_root_.NumberField.RingOfIntegers K)} [𝔭.IsPrime]
    (h : ¬ ∃ α : _root_.NumberField.RingOfIntegers K,
      (Algebra.norm ℤ α).natAbs = Ideal.absNorm 𝔭) :
    ¬ 𝔭.IsPrincipal := by
  rintro ⟨⟨α, rfl⟩⟩
  rw [Ideal.submodule_span_eq] at h
  exact h ⟨α, (Ideal.absNorm_span_singleton α).symm⟩

end NumberField.RingOfIntegers

/-! ### 3. Cyclic class group ideal decomposition -/

namespace IsDedekindDomain

open _root_.IsDedekindDomain UniqueFactorizationMonoid

/-- In a Dedekind domain $R$ with finite cyclic ideal class group $\mathrm{Cl}(R)$, if
$\mathrm{span}\{\gamma\}$ is a maximal principal ideal divisor of $I$, then $I$ decomposes as
$\mathrm{span}\{\gamma\} \cdot \prod_{i=1}^m T_i^{c_i}$ where $T_1, \dots, T_m$ are pairwise
distinct non-principal prime ideals with $c_i \ge 1$, $\sum_i c_i \le |\mathrm{Cl}(R)| - 1$, and
$\prod_i T_i^{c_i}$ has no nontrivial principal ideal divisors. -/
theorem exists_prod_nonPrincipal_prime_of_isMaximalPrincipalDivisor {R : Type*} [CommRing R]
    [_root_.IsDedekindDomain R] [Finite (ClassGroup R)] [IsCyclic (ClassGroup R)] {I : Ideal R}
    {γ : R} (hmax : Ideal.IsMaximalPrincipalDivisor (Ideal.span ({γ} : Set R)) I) :
    ∃ (m : ℕ) (T : Fin m → Ideal R) (c : Fin m → ℕ),
      Function.Injective T ∧
      (∑ i, c i ≤ Nat.card (ClassGroup R) - 1) ∧
      (∀ i, (T i).IsPrime ∧ ¬ (T i).IsPrincipal ∧ 1 ≤ c i) ∧
      I = Ideal.span ({γ} : Set R) * ∏ i, T i ^ c i ∧
      (∀ K : Ideal R, Ideal.IsPrincipalIdealDivisor K (∏ i, T i ^ c i) → K = ⊤) := by
  classical
  have hI0 : I ≠ ⊥ := hmax.1.1.ne_bot_right
  have hγ0 : Ideal.span ({γ} : Set R) ≠ ⊥ := hmax.1.1.ne_bot_left
  obtain ⟨J, hIJ⟩ := hmax.1.1.dvd
  have hJ0 : J ≠ ⊥ := right_ne_zero_of_mul (hIJ ▸ hI0)
  have hJtriv : ∀ K : Ideal R, Ideal.IsPrincipalIdealDivisor K J → K = ⊤ := by
    intro K hKJ
    obtain ⟨L, rfl⟩ := hKJ.1.dvd
    obtain ⟨⟨k, rfl⟩⟩ := hKJ.2
    rw [Ideal.submodule_span_eq]
    let K' : Ideal R := Ideal.span ({γ} : Set R) * Ideal.span ({k} : Set R)
    have hK'prin : K'.IsPrincipal :=
      ⟨⟨γ * k, by rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_mul_span_singleton]⟩⟩
    have hK'dvd : K' ∣ I := ⟨L, by rw [hIJ, Ideal.submodule_span_eq, mul_assoc]⟩
    have hK'eq : K' = Ideal.span ({γ} : Set R) :=
      hmax.2 K' ⟨⟨hI0, hK'dvd⟩, hK'prin⟩ ⟨Ideal.span ({k} : Set R), rfl⟩
    have h1 : Ideal.span ({γ} : Set R) * Ideal.span ({k} : Set R) =
        Ideal.span ({γ} : Set R) * 1 := by
      simpa [K'] using hK'eq
    exact (mul_left_cancel₀ hγ0 h1).trans Ideal.one_eq_top
  set S : Multiset (Ideal R) := normalizedFactors J
  have hSprod : S.prod = J := Ideal.prod_normalizedFactors_eq_self hJ0
  have hSprime : ∀ P ∈ S, P.IsPrime := fun P hP ↦ ((Ideal.mem_normalizedFactors_iff hJ0).mp hP).1
  have hS0 : ∀ P ∈ S, P ≠ ⊥ := fun P hP ↦ ne_zero_of_mem_normalizedFactors hP
  have hSnprin : ∀ P ∈ S, ¬ P.IsPrincipal := fun P hP hprin ↦
    (hSprime P hP).ne_top (hJtriv P ⟨⟨hJ0, hSprod ▸ Multiset.dvd_prod hP⟩, hprin⟩)
  let L : List (Ideal R) := S.toList
  let g : Fin L.length → ClassGroup R := fun idx ↦ idealClass (L.get idx)
  have hg : CommMonoid.IsOneProdFree g := by
    rw [CommMonoid.isOneProdFree_iff]
    intro U ⟨idx₀, hidx₀⟩ hUprod
    let M : Multiset (Ideal R) := U.val.map L.get
    have hMS : M ≤ S := by
      have h1 : U.val ≤ (Finset.univ : Finset (Fin L.length)).val :=
        (Multiset.le_iff_subset U.nodup).mpr (Finset.subset_univ U)
      have h2 : (Finset.univ : Finset (Fin L.length)).val.map L.get = S := by
        change (↑(List.finRange L.length) : Multiset _).map L.get = S
        rw [Multiset.map_coe, List.map_get_finRange, Multiset.coe_toList]
      exact h2 ▸ Multiset.map_le_map h1
    have hM0 : ∀ Q ∈ M, Q ≠ ⊥ := fun Q hQ ↦ hS0 Q (Multiset.mem_of_le hMS hQ)
    have hMprin : M.prod.IsPrincipal := by
      rw [← prod_map_idealClass_eq_one_iff_isPrincipal hM0]
      simpa [M, g, Multiset.map_map] using hUprod
    have hMtop : M.prod = ⊤ :=
      hJtriv M.prod ⟨⟨hJ0, hSprod ▸ Multiset.prod_dvd_prod_of_le hMS⟩, hMprin⟩
    have hmemM : L.get idx₀ ∈ M := Multiset.mem_map_of_mem L.get hidx₀
    have hmemS : L.get idx₀ ∈ S := Multiset.mem_toList.mp (List.get_mem L idx₀)
    exact (hSprime _ hmemS).ne_top (Ideal.dvd_top_iff.mp (hMtop ▸ Multiset.dvd_prod hmemM))
  have hScard_lt : S.card < Nat.card (ClassGroup R) := by
    have hlt := CommGroup.lt_davenportConstant_iff.mpr ⟨g, hg⟩
    rw [IsCyclic.davenportConstant_eq_card (ClassGroup R)] at hlt
    simpa [L] using hlt
  let F : Finset (Ideal R) := S.toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  let T : Fin F.card → Ideal R := fun i ↦ (e i).1
  let c : Fin F.card → ℕ := fun i ↦ S.count (T i)
  have hinj : Function.Injective T := Subtype.val_injective.comp e.injective
  have hTmem : ∀ i, T i ∈ S := fun i ↦ Multiset.mem_toFinset.mp (e i).2
  have hsum : ∑ i, c i = S.card := by
    have h1 : ∑ i : Fin F.card, S.count (T i) = ∑ x : F, S.count x.1 :=
      Fintype.sum_equiv e _ (fun x ↦ S.count x.1) fun _ ↦ rfl
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach F (fun x ↦ S.count x)]
    exact Multiset.toFinset_sum_count_eq S
  have hprod : ∏ i, T i ^ c i = J := by
    have h1 : ∏ i : Fin F.card, T i ^ c i = ∏ x : F, x.1 ^ S.count x.1 :=
      Fintype.prod_equiv e _ (fun x ↦ x.1 ^ S.count x.1) fun _ ↦ rfl
    rw [h1, Finset.univ_eq_attach, Finset.prod_attach F (fun x ↦ x ^ S.count x),
      ← Finset.prod_multiset_count S, hSprod]
  refine ⟨F.card, T, c, hinj, ?_, fun i ↦ ⟨hSprime _ (hTmem i), hSnprin _ (hTmem i),
    Multiset.count_pos.mpr (hTmem i)⟩, ?_, ?_⟩
  · omega
  · rw [hprod, ← hIJ]
  · rw [hprod]
    exact hJtriv

/-- Any nonzero ideal $J \neq \bot$ whose only principal ideal divisor is $\top$ has
`Ideal.principalDivisorCount J = 1`. -/
theorem principalDivisorCount_eq_one_of_forall_isPrincipalIdealDivisor_eq_top {R : Type*}
    [CommSemiring R] {J : Ideal R} (hJ : J ≠ ⊥)
    (htriv : ∀ K : Ideal R, Ideal.IsPrincipalIdealDivisor K J → K = ⊤) :
    Ideal.principalDivisorCount J = 1 := by
  have huniq : Unique {K : Ideal R // K ∣ J ∧ K.IsPrincipal} :=
    { default := ⟨⊤, Ideal.one_eq_top (R := R) ▸ one_dvd J, ⟨⟨1, by simp⟩⟩⟩
      uniq := fun ⟨K, hdvd, hprin⟩ ↦ Subtype.ext (htriv K ⟨⟨hJ, hdvd⟩, hprin⟩) }
  exact Nat.card_unique

/-- Every ideal $I$ of a Dedekind domain $R$ with finite cyclic ideal class group $\mathrm{Cl}(R)$
decomposes as $I = \mathrm{span}\{\gamma\} \cdot \prod_{i=1}^m T_i^{c_i}$ for some $\gamma \in R$,
pairwise distinct non-principal prime ideals $T_1, \dots, T_m$, and exponents $c_i \ge 1$
satisfying $\sum_{i=1}^m c_i \le |\mathrm{Cl}(R)| - 1$. -/
theorem exists_span_mul_prod_nonPrincipal_prime_le_card_sub_one {R : Type*} [CommRing R]
    [_root_.IsDedekindDomain R] [Finite (ClassGroup R)] [IsCyclic (ClassGroup R)] (I : Ideal R) :
    ∃ (γ : R) (m : ℕ) (T : Fin m → Ideal R) (c : Fin m → ℕ),
      Function.Injective T ∧
      (∑ i, c i ≤ Nat.card (ClassGroup R) - 1) ∧
      (∀ i, (T i).IsPrime ∧ ¬ (T i).IsPrincipal ∧ 1 ≤ c i) ∧
      I = Ideal.span ({γ} : Set R) * ∏ i, T i ^ c i := by
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
      Nat.zero_le (Nat.card (ClassGroup R) - 1), fun i ↦ i.elim0, by simp⟩
  · obtain ⟨γ, hmax⟩ := Ideal.exists_isMaximalPrincipalDivisor hI
    obtain ⟨m, T, c, hinj, hsum, hT, hdecomp, -⟩ :=
      exists_prod_nonPrincipal_prime_of_isMaximalPrincipalDivisor hmax
    exact ⟨γ, m, T, c, hinj, hsum, hT, hdecomp⟩

end IsDedekindDomain

namespace NumberField.RingOfIntegers

/-- Sharp cyclic class group ideal decomposition over the ring of integers $\mathcal{O}_K$ of a
number field $K$ with cyclic class group of order $h$: every ideal $I \subseteq \mathcal{O}_K$
writes as $I = \mathrm{span}\{\gamma\} \cdot \prod_{i=1}^m T_i^{c_i}$ for pairwise distinct
non-principal prime ideals $T_i$ with $c_i \ge 1$ and $\sum_{i=1}^m c_i \le h - 1$. -/
theorem exists_ideal_eq_span_mul_prod_nonPrincipal_prime {K : Type*} [Field K] [NumberField K]
    (hcyc : IsCyclic (ClassGroup (_root_.NumberField.RingOfIntegers K)))
    (I : Ideal (_root_.NumberField.RingOfIntegers K)) :
    ∃ (γ : _root_.NumberField.RingOfIntegers K) (m : ℕ)
      (T : Fin m → Ideal (_root_.NumberField.RingOfIntegers K)) (c : Fin m → ℕ),
      Function.Injective T ∧
      (∑ i, c i ≤ _root_.NumberField.classNumber K - 1) ∧
      (∀ i, (T i).IsPrime ∧ ¬ (T i).IsPrincipal ∧ 1 ≤ c i) ∧
      I = Ideal.span ({γ} : Set (_root_.NumberField.RingOfIntegers K)) * ∏ i, T i ^ c i := by
  have : IsCyclic (ClassGroup (_root_.NumberField.RingOfIntegers K)) := hcyc
  have hcard :
      Nat.card (ClassGroup (_root_.NumberField.RingOfIntegers K)) =
        _root_.NumberField.classNumber K :=
    Nat.card_eq_fintype_card
  rw [← hcard]
  exact IsDedekindDomain.exists_span_mul_prod_nonPrincipal_prime_le_card_sub_one I

/-- Nonempty-product cyclic class group ideal decomposition over $\mathcal{O}_K$: if
$\mathrm{Cl}(K)$ is cyclic of order $h$, then for every ideal $I \subseteq \mathcal{O}_K$ there
exist $\gamma \in \mathcal{O}_K$, $m \ge 1$, pairwise distinct ideals $T_1, \dots, T_m$ each of
which is either a non-principal prime ideal or $\top = \mathcal{O}_K$, and $c_1, \dots, c_m \in
\mathbb{N}$ with $\sum_{i=1}^m c_i \le h - 1$ such that
$I = \mathrm{span}\{\gamma\} \cdot \prod_{i=1}^m T_i^{c_i}$. -/
theorem exists_ideal_eq_span_mul_prod_prime_or_top {K : Type*} [Field K] [NumberField K]
    (hcyc : IsCyclic (ClassGroup (_root_.NumberField.RingOfIntegers K)))
    (I : Ideal (_root_.NumberField.RingOfIntegers K)) :
    ∃ (γ : _root_.NumberField.RingOfIntegers K) (m : ℕ)
      (T : Fin m → Ideal (_root_.NumberField.RingOfIntegers K)) (c : Fin m → ℕ),
      1 ≤ m ∧
      Function.Injective T ∧
      (∑ i, c i ≤ _root_.NumberField.classNumber K - 1) ∧
      (∀ i, ((T i).IsPrime ∧ ¬ (T i).IsPrincipal) ∨ T i = ⊤) ∧
      I = Ideal.span ({γ} : Set (_root_.NumberField.RingOfIntegers K)) * ∏ i, T i ^ c i := by
  obtain ⟨γ, m, T, c, hinj, hsum, hT, hI⟩ :=
    exists_ideal_eq_span_mul_prod_nonPrincipal_prime hcyc I
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨γ, 1, fun _ ↦ ⊤, fun _ ↦ 0, le_rfl, Function.injective_of_subsingleton _, ?_,
      fun _ ↦ Or.inr rfl, ?_⟩
    · simp
    · simpa using hI
  · exact ⟨γ, m, T, c, hm, hinj, hsum, fun i ↦ Or.inl ⟨(hT i).1, (hT i).2.1⟩, hI⟩

end NumberField.RingOfIntegers

end Papers.arxiv_2605_19177

end
