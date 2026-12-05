module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Ruy J. G. B. de Queiroz,
and Anjolina G. de Oliveira, "A Prime-Generated Formalization of Nagata's Factoriality Theorem
in Lean 4", arXiv:2604.05238 (v1), https://arxiv.org/abs/2604.05238. Original paper copyright
(c) 2026 Arthur F. Ramos, Ruy J. G. B. de Queiroz, and Anjolina G. de Oliveira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.RingTheory.UniqueFactorizationDomain.Nagata

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Int.Basic

/-!
# Prime-Generated Submonoids, Localization API, and Factoriality Transfer Lemmas

This module formalizes the foundational unique factorization domain characterization, the
submonoid predicates (`Submonoid.PrimeGenerated`, `Submonoid.PrimeOrUnit`, and `Submonoid.Avoids`),
the degeneracy analysis of `Submonoid.PrimeOrUnit`, the concrete and abstract localization helper
interfaces, the combinatorial multiset induction engine, and both independent chains of
divisibility, irreducibility, and primality transfer lemmas from Sections 2–6 and Section 8 of
Arthur F. Ramos, Ruy J. G. B. de Queiroz, and Anjolina G. de Oliveira, *A Prime-Generated
Formalization of Nagata's Factoriality Theorem in Lean 4* (`arXiv:2604.05238v1`).

## Main declarations

- **UFD characterization & factorization uniqueness**:
  `UniqueFactorizationMonoid.ufd_iff_factorization_and_irreducibles_prime`,
  `UniqueFactorizationMonoid.ufd_of_factorization_and_primes`,
  `UniqueFactorizationMonoid.prime_iff_irreducible_of_ufd`,
  `UniqueFactorizationMonoid.factorization_unique`,
  `UniqueFactorizationMonoid.factorization_unique_bijection`.
- **Submonoid predicates & saturation bridge**:
  `Submonoid.PrimeGenerated`, `Submonoid.primeGenerated_def`, `Submonoid.primeGenerated_iff`,
  `Submonoid.PrimeGenerated.le_primeUnitSubmonoid`, `Submonoid.PrimeOrUnit`,
  `Submonoid.primeOrUnit_def`, `Submonoid.primeOrUnit_iff`, `Submonoid.Avoids`,
  `Submonoid.avoids_def`, `Submonoid.avoids_iff`.
- **Degeneracy of `PrimeOrUnit` & concrete witnesses**:
  `Submonoid.not_prime_mem_of_primeOrUnit`, `Submonoid.isUnit_of_mem_primeOrUnit`,
  `Submonoid.not_primeOrUnit_powers_of_prime`, `Polynomial.not_primeOrUnit_powers_X`,
  `Int.primeGenerated_closure_two_three`, `Int.not_primeOrUnit_closure_two_three`.
- **Zero exclusion & prime-generator closures**:
  `Submonoid.multiset_prod_mem_of_factors`, `Submonoid.zero_notMem_of_primeGenerated`,
  `Submonoid.zero_notMem_of_primeOrUnit`, `Submonoid.le_nonZeroDivisors_of_zero_notMem`,
  `Submonoid.le_nonZeroDivisors_of_primeGenerated`, `Submonoid.le_nonZeroDivisors_of_primeOrUnit`,
  `Submonoid.primeGenerated_powers`, `Submonoid.primeGenerated_closure_of_primes`.
- **Concrete and abstract localization helper API**:
  `Localization.of`, `Localization.of_def`, `Localization.of_apply`,
  `IsLocalization.isDomain_of_zero_notMem`, `IsLocalization.algebraMap_injective_of_zero_notMem`,
  `IsLocalization.mk'_eq_iff_of_zero_notMem`, `IsLocalization.dvd_map_iff`,
  `Localization.isDomain_of_zero_notMem`, `Localization.mk_eq_iff_of_zero_notMem`,
  `Localization.of_injective_of_zero_notMem`, `Localization.dvd_of_iff`.
- **Combinatorial multiset induction helpers**:
  `Irreducible.prime_of_dvd_prime_factors`,
  `Submonoid.prime_of_irreducible_of_dvd_prime_factors`,
  `Submonoid.prime_of_irreducible_of_dvd_mem_primeGenerated`,
  `Submonoid.dvd_of_mul_eq_prime_factors`, `Submonoid.split_prime_factors_of_mul_eq`.
- **Prime-generated localization transfer chain (`IsLocalization` & `Localization`)**:
  `IsLocalization.dvd_of_localization_dvd_primeGenerated_isLocalization`,
  `IsLocalization.localization_irreducible_of_irreducible_primeGenerated_isLocalization`,
  `IsLocalization.prime_of_localization_prime_primeGenerated_isLocalization`,
  `Localization.dvd_of_localization_dvd_primeGenerated`,
  `Localization.localization_irreducible_of_irreducible_primeGenerated`,
  `Localization.prime_of_localization_prime_primeGenerated`.
- **Independent prime-or-unit localization transfer chain (`IsLocalization` & `Localization`)**:
  `Submonoid.prime_of_irreducible_of_dvd_mem_primeOrUnit`,
  `IsLocalization.dvd_of_localization_dvd_isLocalization`,
  `IsLocalization.localization_irreducible_of_irreducible_isLocalization`,
  `IsLocalization.prime_of_localization_prime_isLocalization`,
  `Localization.dvd_of_localization_dvd`,
  `Localization.localization_irreducible_of_irreducible`,
  `Localization.prime_of_localization_prime`.

## Source correspondence

`arXiv:2604.05238v1` (`main.tex`):

- Proposition 2.1 (`prop:ufd-char`) and Section 4.4 (`sec:layer4`):
  `UniqueFactorizationMonoid.ufd_iff_factorization_and_irreducibles_prime`,
  `UniqueFactorizationMonoid.ufd_of_factorization_and_primes`,
  `UniqueFactorizationMonoid.prime_iff_irreducible_of_ufd`,
  `UniqueFactorizationMonoid.factorization_unique`,
  `UniqueFactorizationMonoid.factorization_unique_bijection`.
- Section 2.4 (`sec:degeneracy`), Remark 2.2 (`rem:formal-pg`), Definition 3.1
  (`def:primegen`), Definition 3.2 (`def:avoids`), and Section 8.1 (`sec:hyp-right`):
  `Submonoid.PrimeGenerated`, `Submonoid.PrimeGenerated.le_primeUnitSubmonoid`,
  `Submonoid.PrimeOrUnit`, `Submonoid.Avoids`, `Submonoid.not_prime_mem_of_primeOrUnit`,
  `Submonoid.isUnit_of_mem_primeOrUnit`, `Submonoid.not_primeOrUnit_powers_of_prime`,
  `Polynomial.not_primeOrUnit_powers_X`, `Int.primeGenerated_closure_two_three`,
  `Int.not_primeOrUnit_closure_two_three`.
- Section 4.1 (`sec:layer1`) and Section 6.2 (`sec:loc-api`):
  `Submonoid.multiset_prod_mem_of_factors`, `Submonoid.zero_notMem_of_primeGenerated`,
  `Submonoid.zero_notMem_of_primeOrUnit`, `Submonoid.le_nonZeroDivisors_of_zero_notMem`,
  `Submonoid.le_nonZeroDivisors_of_primeGenerated`, `Submonoid.le_nonZeroDivisors_of_primeOrUnit`,
  `Submonoid.primeGenerated_powers`, `Submonoid.primeGenerated_closure_of_primes`,
  `Localization.of`, `IsLocalization.isDomain_of_zero_notMem`,
  `IsLocalization.algebraMap_injective_of_zero_notMem`,
  `IsLocalization.mk'_eq_iff_of_zero_notMem`, `IsLocalization.dvd_map_iff`,
  `Localization.isDomain_of_zero_notMem`, `Localization.mk_eq_iff_of_zero_notMem`,
  `Localization.of_injective_of_zero_notMem`, `Localization.dvd_of_iff`.
- Section 4.2 (`sec:layer2`), Lemma 4.1 (`lem:irred-dvd-primes`), Lemma 4.2
  (`lem:irred-dvd-mem`), Lemma 4.3 (`lem:lift-dvd`), Lemma 4.4 (`lem:transfer-irred`),
  Lemma 4.5 (`lem:transfer-prime`), Lemma 4.6 (`lem:clear-denom`), Table 1 (`tab:chains`),
  Remark 3.4 (`rem:prime-or-unit`), and Section 5.3 (`sec:lean-statements`):
  all multiset helpers and both prime-generated and prime-or-unit localization transfer chains.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2604_05238

/-! ### 1. UFD characterization and factorization uniqueness -/

namespace UniqueFactorizationMonoid

section UFDCharacterization
variable {R : Type*} [CommRing R] [IsDomain R]

/-- An integral domain $R$ is a unique factorization monoid if and only if $R$ is a well-founded
divisibility monoid (`WfDvdMonoid R`) and every irreducible element of $R$ is prime. -/
theorem ufd_iff_factorization_and_irreducibles_prime :
    UniqueFactorizationMonoid R ↔ WfDvdMonoid R ∧ ∀ p : R, Irreducible p → Prime p := by
  refine ⟨fun h ↦ ⟨h.toWellFounded, fun _ hp ↦ h.irreducible_iff_prime.mp hp⟩,
    fun ⟨hwf, h⟩ ↦ @UniqueFactorizationMonoid.mk R _ _ hwf fun {p} ↦ ⟨h p, Prime.irreducible⟩⟩

/-- In an integral domain $R$ with well-founded strict divisibility (`WfDvdMonoid R`), if every
irreducible element is prime, then $R$ is a unique factorization monoid. -/
theorem ufd_of_factorization_and_primes [WfDvdMonoid R] (h : ∀ p : R, Irreducible p → Prime p) :
    UniqueFactorizationMonoid R :=
  ufd_iff_factorization_and_irreducibles_prime.mpr ⟨‹WfDvdMonoid R›, h⟩

end UFDCharacterization

/-- Over a commutative ring $R$ whose multiplicative monoid is a `UniqueFactorizationMonoid`, an
element is prime if and only if it is irreducible. -/
theorem prime_iff_irreducible_of_ufd {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {p : R} :
    Prime p ↔ Irreducible p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.symm

/-- Uniqueness of irreducible factorizations up to associates over a commutative ring $R$ with
`UniqueFactorizationMonoid R`: if two multisets of irreducibles have associated products, they are
related by `Multiset.Rel` under `Associated`. -/
theorem factorization_unique {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]
    {f g : Multiset R} (hf : ∀ x ∈ f, Irreducible x) (hg : ∀ x ∈ g, Irreducible x)
    (h : Associated f.prod g.prod) :
    Multiset.Rel Associated f g :=
  UniqueFactorizationMonoid.factors_unique hf hg h

private lemma exists_forall₂_perm_of_multiset_rel {α β : Type*} {r : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (hrel : Multiset.Rel r (l₁ : Multiset α) (l₂ : Multiset β)) :
    ∃ l' : List β, List.Forall₂ r l₁ l' ∧ l'.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    have h0 : (l₂ : Multiset β) = 0 := Multiset.rel_zero_left.mp hrel
    have hnil : l₂ = [] := (Multiset.coe_eq_zero l₂).mp h0
    exact ⟨[], List.Forall₂.nil, hnil ▸ List.Perm.nil⟩
  | cons a as ih =>
    rw [← Multiset.cons_coe] at hrel
    obtain ⟨b, bs', hab, has, hcons⟩ := Multiset.rel_cons_left.mp hrel
    obtain ⟨l₃, rfl⟩ := Quot.exists_rep bs'
    obtain ⟨l', hforall, hperm⟩ := ih has
    refine ⟨b :: l', List.Forall₂.cons hab hforall, Multiset.coe_eq_coe.mp ?_⟩
    calc ((b :: l' : List β) : Multiset β)
      _ = b ::ₘ (l' : Multiset β) := rfl
      _ = b ::ₘ (l₃ : Multiset β) := by rw [Multiset.coe_eq_coe.mpr hperm]
      _ = (l₂ : Multiset β) := hcons.symm

private lemma exists_fin_equiv_of_perm {β : Type*} {l₁ l₂ : List β} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (σ i) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x s₁ s₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let e : Fin (s₁.length + 1) ≃ Fin (s₂.length + 1) :=
      (finSuccEquiv s₁.length).trans ((Equiv.optionCongr σ).trans (finSuccEquiv s₂.length).symm)
    refine ⟨e, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e]
    · simpa [e] using hσ j
  | swap x y s =>
    refine ⟨Equiv.swap (0 : Fin (s.length + 2)) (1 : Fin (s.length + 2)), ?_⟩
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · have hne0 : (⟨k + 2, hk⟩ : Fin (s.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have hne1 : (⟨k + 2, hk⟩ : Fin (s.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

private lemma forall₂_get {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ r l₁ l₂) (i : Fin l₁.length) :
    r (l₁.get i) (l₂.get (i.cast h.length_eq)) := by
  induction h with
  | nil => exact Fin.elim0 i
  | cons hr _ ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hr
    · simpa using ih j

/-- Explicit bijection form of unique factorization over a commutative ring $R$ with
`UniqueFactorizationMonoid R`: if two lists of irreducibles have associated products, there is a
bijection between their index types pairing associated irreducible factors. -/
theorem factorization_unique_bijection {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {l₁ l₂ : List R}
    (hl₁ : ∀ x ∈ l₁, Irreducible x) (hl₂ : ∀ x ∈ l₂, Irreducible x)
    (h : Associated l₁.prod l₂.prod) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i, Associated (l₁.get i) (l₂.get (σ i)) := by
  have hrel : Multiset.Rel Associated (l₁ : Multiset R) (l₂ : Multiset R) :=
    factorization_unique (fun x hx ↦ hl₁ x (Multiset.mem_coe.mp hx))
      (fun x hx ↦ hl₂ x (Multiset.mem_coe.mp hx)) (by simpa using h)
  obtain ⟨l', hforall, hperm⟩ := exists_forall₂_perm_of_multiset_rel hrel
  obtain ⟨τ, hτ⟩ := exists_fin_equiv_of_perm hperm
  refine ⟨(finCongr hforall.length_eq).trans τ, fun i ↦ ?_⟩
  let j : Fin l'.length := i.cast hforall.length_eq
  have hi : Associated (l₁.get i) (l'.get j) := forall₂_get hforall i
  have hget : l'.get j = l₂.get (τ j) := hτ j
  exact hget ▸ hi

end UniqueFactorizationMonoid

/-! ### 2. Submonoid predicates, degeneracy of `PrimeOrUnit`, and closure lemmas -/

namespace Submonoid

section Predicates
variable {α : Type*} [CommRing α]

/-- A multiplicative submonoid $S \subseteq \alpha$ of a commutative ring is prime-generated if
every $s \in S$ factors as the product of a finite multiset of elements that individually belong
to $S$ and are prime in $\alpha$. -/
@[expose] def PrimeGenerated (S : Submonoid α) : Prop :=
  ∀ s : α, s ∈ S → ∃ f : Multiset α, (∀ q ∈ f, q ∈ S ∧ Prime q) ∧ f.prod = s

/-- Definitional unfolding of `Submonoid.PrimeGenerated`. -/
theorem primeGenerated_def (S : Submonoid α) :
    PrimeGenerated S =
      ∀ s : α, s ∈ S → ∃ f : Multiset α, (∀ q ∈ f, q ∈ S ∧ Prime q) ∧ f.prod = s :=
  rfl

/-- Characterization of `Submonoid.PrimeGenerated`. -/
@[simp, grind =]
theorem primeGenerated_iff {S : Submonoid α} :
    PrimeGenerated S ↔
      ∀ s : α, s ∈ S → ∃ f : Multiset α, (∀ q ∈ f, q ∈ S ∧ Prime q) ∧ f.prod = s :=
  Iff.rfl

/-- Every prime-generated submonoid of a commutative ring $\alpha$ is contained in the saturated
unit-and-prime submonoid `PaperLib.Submonoid.primeUnitSubmonoid α`. -/
theorem PrimeGenerated.le_primeUnitSubmonoid {S : Submonoid α} (hS : PrimeGenerated S) :
    S ≤ PaperLib.Submonoid.primeUnitSubmonoid α := by
  intro s hs
  obtain ⟨f, hf, rfl⟩ := hS s hs
  exact Submonoid.multiset_prod_mem _ f fun q hq ↦
    PaperLib.Prime.mem_primeUnitSubmonoid (hf q hq).2

/-- A multiplicative submonoid $S \subseteq \alpha$ satisfies `Submonoid.PrimeOrUnit` if every
element of $S$ is individually prime or a unit in $\alpha$. -/
@[expose] def PrimeOrUnit (S : Submonoid α) : Prop :=
  ∀ s : α, s ∈ S → Prime s ∨ IsUnit s

/-- Definitional unfolding of `Submonoid.PrimeOrUnit`. -/
theorem primeOrUnit_def (S : Submonoid α) :
    PrimeOrUnit S = ∀ s : α, s ∈ S → Prime s ∨ IsUnit s :=
  rfl

/-- Characterization of `Submonoid.PrimeOrUnit`. -/
@[simp, grind =]
theorem primeOrUnit_iff {S : Submonoid α} :
    PrimeOrUnit S ↔ ∀ s : α, s ∈ S → Prime s ∨ IsUnit s :=
  Iff.rfl

end Predicates

section ClosureLemmas
variable {R : Type*} [CommRing R]

/-- If every element of a multiset $f$ belongs to a submonoid $S \subseteq R$, then `f.prod ∈ S`. -/
theorem multiset_prod_mem_of_factors (S : Submonoid R) {f : Multiset R}
    (hf : ∀ q ∈ f, q ∈ S) : f.prod ∈ S :=
  Submonoid.multiset_prod_mem S f hf

/-- For any prime element $p$ of a commutative ring $R$, the submonoid `Submonoid.powers p` of
powers $\{1, p, p^2, \ldots\}$ is prime-generated. -/
theorem primeGenerated_powers {p : R} (hp : Prime p) : PrimeGenerated (Submonoid.powers p) := by
  rintro _ ⟨n, rfl⟩
  refine ⟨Multiset.replicate n p, fun q hq ↦ ?_, Multiset.prod_replicate n p⟩
  obtain rfl := (Multiset.eq_of_mem_replicate hq).symm
  exact ⟨⟨1, pow_one p⟩, hp⟩

/-- For any set $P$ of prime elements of a commutative ring $R$, the multiplicative closure
`Submonoid.closure P` is prime-generated. -/
theorem primeGenerated_closure_of_primes {P : Set R} (hP : ∀ q ∈ P, Prime q) :
    PrimeGenerated (Submonoid.closure P) := by
  intro s hs
  refine Submonoid.closure_induction
    (fun q hq ↦ ⟨{q}, (fun r hr ↦ by
      obtain rfl := (Multiset.mem_singleton.mp hr).symm
      exact ⟨Submonoid.subset_closure hq, hP q hq⟩), Multiset.prod_singleton q⟩)
    ⟨0, by simp, Multiset.prod_zero⟩
    (fun a b _ _ ⟨f₁, hf₁, hprod₁⟩ ⟨f₂, hf₂, hprod₂⟩ ↦
      ⟨f₁ + f₂, fun q hq ↦ (Multiset.mem_add.mp hq).elim (hf₁ q) (hf₂ q),
        by rw [Multiset.prod_add, hprod₁, hprod₂]⟩)
    hs

end ClosureLemmas

/-- An element $p \in \alpha$ avoids a submonoid $S \subseteq \alpha$ if $p$ does not divide any
element of $S$. -/
@[expose] def Avoids {α : Type*} [CommRing α] (S : Submonoid α) (p : α) : Prop :=
  ∀ s : α, s ∈ S → ¬ p ∣ s

/-- Definitional unfolding of `Submonoid.Avoids`. -/
theorem avoids_def {α : Type*} [CommRing α] (S : Submonoid α) (p : α) :
    Avoids S p = ∀ s : α, s ∈ S → ¬ p ∣ s :=
  rfl

/-- Characterization of `Submonoid.Avoids`. -/
@[simp, grind =]
theorem avoids_iff {α : Type*} [CommRing α] {S : Submonoid α} {p : α} :
    Avoids S p ↔ ∀ s : α, s ∈ S → ¬ p ∣ s :=
  Iff.rfl

section DegeneracyAndZeroExclusion
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, no prime element can belong to a submonoid satisfying
`Submonoid.PrimeOrUnit`: if $p \in S$ were prime, then $p \cdot p \in S$ would be neither prime
(since it factors into two non-units) nor a unit. -/
theorem not_prime_mem_of_primeOrUnit {S : Submonoid R} (hS : PrimeOrUnit S) {p : R}
    (hp : Prime p) : p ∉ S := by
  intro hpS
  rcases hS (p * p) (S.mul_mem hpS hpS) with hpp | hunit
  · exact hp.not_isUnit ((hpp.irreducible.isUnit_or_isUnit rfl).elim id id)
  · exact hp.not_isUnit (isUnit_of_mul_isUnit_left hunit)

/-- Over an integral domain $R$, every element of a submonoid satisfying `Submonoid.PrimeOrUnit`
is in fact a unit. -/
theorem isUnit_of_mem_primeOrUnit {S : Submonoid R} (hS : PrimeOrUnit S) {s : R}
    (hs : s ∈ S) : IsUnit s :=
  (hS s hs).resolve_left fun hs_prime ↦ not_prime_mem_of_primeOrUnit hS hs_prime hs

/-- Over an integral domain $R$, the powers submonoid `Submonoid.powers p` of a prime element $p$
never satisfies `Submonoid.PrimeOrUnit` (since $p^2 \in \mathrm{powers}(p)$ is neither prime nor a
unit). -/
theorem not_primeOrUnit_powers_of_prime {p : R} (hp : Prime p) :
    ¬ PrimeOrUnit (Submonoid.powers p) :=
  fun h ↦ not_prime_mem_of_primeOrUnit h hp ⟨1, pow_one p⟩

/-- Over an integral domain $R$, a prime-generated submonoid does not contain $0$. -/
theorem zero_notMem_of_primeGenerated {S : Submonoid R} (hS : PrimeGenerated S) : (0 : R) ∉ S := by
  intro h0
  obtain ⟨f, hf, hprod⟩ := hS 0 h0
  exact Multiset.prod_ne_zero_of_prime f (fun q hq ↦ (hf q hq).2) hprod

/-- Over an integral domain $R$, a submonoid satisfying `Submonoid.PrimeOrUnit` does not contain
$0$, proved directly from the fact that $0$ is neither prime nor a unit. -/
theorem zero_notMem_of_primeOrUnit {S : Submonoid R} (hS : PrimeOrUnit S) : (0 : R) ∉ S :=
  fun h0 ↦ (hS 0 h0).elim not_prime_zero not_isUnit_zero

/-- Over an integral domain $R$, any submonoid not containing $0$ is contained in
`nonZeroDivisors R`. -/
theorem le_nonZeroDivisors_of_zero_notMem {S : Submonoid R} (h0 : (0 : R) ∉ S) :
    S ≤ nonZeroDivisors R :=
  fun _ hs ↦ mem_nonZeroDivisors_of_ne_zero fun hs0 ↦ h0 (hs0 ▸ hs)

/-- Over an integral domain $R$, any prime-generated submonoid is contained in
`nonZeroDivisors R`. -/
theorem le_nonZeroDivisors_of_primeGenerated {S : Submonoid R} (hS : PrimeGenerated S) :
    S ≤ nonZeroDivisors R :=
  le_nonZeroDivisors_of_zero_notMem (zero_notMem_of_primeGenerated hS)

/-- Over an integral domain $R$, any submonoid satisfying `Submonoid.PrimeOrUnit` is contained in
`nonZeroDivisors R`. -/
theorem le_nonZeroDivisors_of_primeOrUnit {S : Submonoid R} (hS : PrimeOrUnit S) :
    S ≤ nonZeroDivisors R :=
  le_nonZeroDivisors_of_zero_notMem (zero_notMem_of_primeOrUnit hS)

end DegeneracyAndZeroExclusion

end Submonoid

namespace Polynomial

/-- Over an integral domain $R$, the powers submonoid $\{1, X, X^2, \ldots\} \subseteq R[X]$ of
the indeterminate $X$ does not satisfy `Submonoid.PrimeOrUnit` because $X^2$ is neither prime nor
a unit in $R[X]$. -/
theorem not_primeOrUnit_powers_X {R : Type*} [CommRing R] [IsDomain R] :
    ¬ Submonoid.PrimeOrUnit (Submonoid.powers (Polynomial.X : R[X])) :=
  Submonoid.not_primeOrUnit_powers_of_prime Polynomial.prime_X

end Polynomial

namespace Int

/-- The multiplicative submonoid of $\mathbb{Z}$ generated by $\{2, 3\}$ is prime-generated. -/
theorem primeGenerated_closure_two_three :
    Submonoid.PrimeGenerated (Submonoid.closure ({(2 : ℤ), 3} : Set ℤ)) := by
  refine Submonoid.primeGenerated_closure_of_primes fun q hq ↦ ?_
  rcases hq with rfl | rfl
  · exact Int.prime_two
  · exact Int.prime_three

/-- The multiplicative submonoid of $\mathbb{Z}$ generated by $\{2, 3\}$ does not satisfy
`Submonoid.PrimeOrUnit`. -/
theorem not_primeOrUnit_closure_two_three :
    ¬ Submonoid.PrimeOrUnit (Submonoid.closure ({(2 : ℤ), 3} : Set ℤ)) :=
  fun h ↦ Submonoid.not_prime_mem_of_primeOrUnit h Int.prime_two
    (Submonoid.subset_closure (by simp))

end Int

/-! ### 3. Localization and `IsLocalization` helper API -/

namespace Localization

section CanonicalMap
variable {R : Type*} [CommRing R] {S : Submonoid R}

/-- The canonical ring homomorphism $R \to S^{-1}R$ sending $a \mapsto a / 1$. -/
@[expose] noncomputable def of : R →+* Localization S :=
  algebraMap R (Localization S)

/-- Definitional unfolding of `Localization.of`. -/
theorem of_def : Localization.of (S := S) = algebraMap R (Localization S) :=
  rfl

/-- Pointwise evaluation of `Localization.of` as `algebraMap R (Localization S)`. -/
@[simp, grind =]
theorem of_apply (a : R) : Localization.of (S := S) a = algebraMap R (Localization S) a :=
  rfl

end CanonicalMap

end Localization

namespace IsLocalization

section DomainHelpers
variable {R : Type*} [CommRing R] [IsDomain R] (S : Submonoid R) (T : Type*)
  [CommRing T] [Algebra R T] [IsLocalization S T]

/-- Localizing an integral domain $R$ at a submonoid $S$ with $0 \notin S$ yields an integral
domain $T$. -/
theorem isDomain_of_zero_notMem (h0 : (0 : R) ∉ S) : IsDomain T :=
  IsLocalization.isDomain_of_le_nonZeroDivisors T (Submonoid.le_nonZeroDivisors_of_zero_notMem h0)

/-- Localizing an integral domain $R$ at a submonoid $S$ with $0 \notin S$ makes `algebraMap R T`
injective. -/
theorem algebraMap_injective_of_zero_notMem (h0 : (0 : R) ∉ S) :
    Function.Injective (algebraMap R T) :=
  IsLocalization.injective T (Submonoid.le_nonZeroDivisors_of_zero_notMem h0)

/-- Over an integral domain $R$ with $0 \notin S$, two localization fractions `mk' T a s` and
`mk' T b t` are equal if and only if $a t = b s$ in $R$. -/
theorem mk'_eq_iff_of_zero_notMem (h0 : (0 : R) ∉ S) (a b : R) (s t : S) :
    IsLocalization.mk' T a s = IsLocalization.mk' T b t ↔ a * (t : R) = b * (s : R) := by
  rw [IsLocalization.mk'_eq_iff_eq, (algebraMap_injective_of_zero_notMem S T h0).eq_iff,
    mul_comm (t : R) a, mul_comm (s : R) b]

end DomainHelpers

/-- Divisibility of canonical images in any localization $T$ of $R$ at $S$: `algebraMap R T a`
divides `algebraMap R T b` in $T$ if and only if $a$ divides $s b$ in $R$ for some $s \in S$. -/
theorem dvd_map_iff {R : Type*} [CommRing R] (S : Submonoid R) (T : Type*)
    [CommRing T] [Algebra R T] [IsLocalization S T] {a b : R} :
    algebraMap R T a ∣ algebraMap R T b ↔ ∃ s ∈ S, a ∣ s * b := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨s, hs, c, hsc⟩ ↦ ?_⟩
  · obtain ⟨⟨c, s₁⟩, hcs₁⟩ := IsLocalization.surj S z
    have hmap : algebraMap R T (b * (s₁ : R)) = algebraMap R T (a * c) := by
      rw [map_mul, map_mul, hz, mul_assoc, hcs₁]
    obtain ⟨s₂, hs₂⟩ := (IsLocalization.eq_iff_exists S T).mp hmap
    refine ⟨(s₂ : R) * (s₁ : R), S.mul_mem s₂.property s₁.property, (s₂ : R) * c, ?_⟩
    calc ((s₂ : R) * (s₁ : R)) * b
      _ = (s₂ : R) * (b * (s₁ : R)) := by ring
      _ = (s₂ : R) * (a * c) := hs₂
      _ = a * ((s₂ : R) * c) := by ring
  · obtain ⟨u, hu⟩ := IsLocalization.map_units T ⟨s, hs⟩
    refine ⟨algebraMap R T c * ↑u⁻¹, ?_⟩
    have hmap : (u : T) * algebraMap R T b = algebraMap R T a * algebraMap R T c := by
      simpa [hu, map_mul] using congrArg (algebraMap R T) hsc
    calc algebraMap R T b
      _ = ↑u⁻¹ * ((u : T) * algebraMap R T b) := by simp [← mul_assoc]
      _ = ↑u⁻¹ * (algebraMap R T a * algebraMap R T c) := by rw [hmap]
      _ = algebraMap R T a * (algebraMap R T c * ↑u⁻¹) := by ring

end IsLocalization

namespace Localization

section DomainHelpers
variable {R : Type*} [CommRing R] [IsDomain R] {S : Submonoid R}

/-- Over an integral domain $R$, `Localization S` is an integral domain whenever $0 \notin S$. -/
theorem isDomain_of_zero_notMem (h0 : (0 : R) ∉ S) : IsDomain (Localization S) :=
  IsLocalization.isDomain_of_zero_notMem S (Localization S) h0

/-- Over an integral domain $R$ with $0 \notin S$, two fractions `Localization.mk a s` and
`Localization.mk b t` are equal if and only if $a t = b s$ in $R$. -/
theorem mk_eq_iff_of_zero_notMem (h0 : (0 : R) ∉ S) (a b : R) (s t : S) :
    Localization.mk a s = Localization.mk b t ↔ a * (t : R) = b * (s : R) := by
  simpa only [Localization.mk_eq_mk'] using
    IsLocalization.mk'_eq_iff_of_zero_notMem S (Localization S) h0 a b s t

/-- Over an integral domain $R$ with $0 \notin S$, `Localization.of` is injective. -/
theorem of_injective_of_zero_notMem (h0 : (0 : R) ∉ S) :
    Function.Injective (Localization.of (S := S)) :=
  IsLocalization.algebraMap_injective_of_zero_notMem S (Localization S) h0

end DomainHelpers

/-- Divisibility of canonical images in `Localization S`: `Localization.of a ∣ Localization.of b`
holds if and only if $a \mid s b$ in $R$ for some $s \in S$. -/
theorem dvd_of_iff {R : Type*} [CommRing R] {S : Submonoid R} {a b : R} :
    Localization.of (S := S) a ∣ Localization.of (S := S) b ↔ ∃ s ∈ S, a ∣ s * b :=
  IsLocalization.dvd_map_iff S (Localization S)

end Localization

/-! ### 4. Combinatorial multiset engine and conditional transfer chains -/

private lemma not_dvd_irreducible_of_prime_of_not_dvd {α : Type*} [CommRing α] {q p : α}
    (hq : Prime q) (hp : Irreducible p) (hndvd : ¬ p ∣ q) : ¬ q ∣ p := by
  rintro ⟨u, rfl⟩
  have hu : IsUnit u := (hp.isUnit_or_isUnit rfl).resolve_left hq.not_isUnit
  obtain ⟨v, rfl⟩ := hu
  exact hndvd ⟨↑v⁻¹, by simp [mul_assoc]⟩

section MultisetPrimeEngine
variable {α : Type*} [CommRing α] [IsDomain α]

/-- If an irreducible element $p$ of an integral domain divides the product of a multiset $f$ of
prime elements, then $p$ is itself prime. -/
theorem Irreducible.prime_of_dvd_prime_factors {f : Multiset α} (hf : ∀ q ∈ f, Prime q) {p : α}
    (hp : Irreducible p) (hdvd : p ∣ f.prod) : Prime p := by
  induction f using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at hdvd
    exact (hp.not_isUnit (isUnit_of_dvd_one hdvd)).elim
  | cons q f' ih =>
    have hq : Prime q := hf q (Multiset.mem_cons_self q f')
    rw [Multiset.prod_cons] at hdvd
    obtain ⟨d, hd⟩ := hdvd
    have hqdvd : q ∣ p * d := ⟨f'.prod, hd.symm⟩
    rcases hq.dvd_or_dvd hqdvd with ⟨u, rfl⟩ | ⟨d', rfl⟩
    · have hu : IsUnit u := (hp.isUnit_or_isUnit rfl).resolve_left hq.not_isUnit
      exact Associated.prime ⟨hu.unit, rfl⟩ hq
    · have hf' : f'.prod = p * d' := mul_left_cancel₀ hq.ne_zero <| by
        calc q * f'.prod = p * (q * d') := hd
          _ = q * (p * d') := by ring
      exact ih (fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr)) ⟨d', hf'⟩

namespace Submonoid

/-- If an irreducible element $p$ of an integral domain divides the product of a multiset $f$ of
prime elements, then $p$ is prime. -/
theorem prime_of_irreducible_of_dvd_prime_factors {f : Multiset α} (hf : ∀ q ∈ f, Prime q)
    {p : α} (hp : Irreducible p) (hdvd : p ∣ f.prod) : Prime p :=
  Irreducible.prime_of_dvd_prime_factors hf hp hdvd

/-- If $S$ is a prime-generated submonoid of an integral domain and an irreducible element $p$
divides some $s \in S$, then $p$ is prime. -/
theorem prime_of_irreducible_of_dvd_mem_primeGenerated {S : Submonoid α} (hS : PrimeGenerated S)
    {p s : α} (hp : Irreducible p) (hs : s ∈ S) (hdvd : p ∣ s) : Prime p := by
  obtain ⟨f, hf, rfl⟩ := hS s hs
  exact Irreducible.prime_of_dvd_prime_factors (fun q hq ↦ (hf q hq).2) hp hdvd

/-- Denominator-clearing helper over an integral domain: if $f$ is a multiset of prime elements,
$p$ is irreducible and divides no member of $f$, and $(\prod f) \cdot a = p \cdot c$, then
$p \mid a$. -/
theorem dvd_of_mul_eq_prime_factors {f : Multiset α} (hf : ∀ q ∈ f, Prime q) {p a c : α}
    (hp : Irreducible p) (hndvd : ∀ q ∈ f, ¬ p ∣ q) (heq : f.prod * a = p * c) : p ∣ a := by
  induction f using Multiset.induction_on generalizing c with
  | empty =>
    rw [Multiset.prod_zero, one_mul] at heq
    exact ⟨c, heq⟩
  | cons q f' ih =>
    have hq : Prime q := hf q (Multiset.mem_cons_self q f')
    rw [Multiset.prod_cons, mul_assoc] at heq
    have hqdvd : q ∣ p * c := ⟨f'.prod * a, heq.symm⟩
    have hqnp : ¬ q ∣ p :=
      not_dvd_irreducible_of_prime_of_not_dvd hq hp (hndvd q (Multiset.mem_cons_self q f'))
    obtain ⟨c', rfl⟩ := (hq.dvd_or_dvd hqdvd).resolve_left hqnp
    have heq' : f'.prod * a = p * c' := mul_left_cancel₀ hq.ne_zero <| by
      calc q * (f'.prod * a) = p * (q * c') := heq
        _ = q * (p * c') := by ring
    exact ih (fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr))
      (fun r hr ↦ hndvd r (Multiset.mem_cons_of_mem hr)) heq'

/-- Partitioning a multiset of prime factors across a product equation: if every $q \in f$ is
prime in an integral domain $\alpha$ and $p \cdot \prod f = a \cdot b$, then $f$ splits as
$f_1 + f_2$ with $a = (\prod f_1) a'$, $b = (\prod f_2) b'$, and $p = a' b'$. -/
theorem split_prime_factors_of_mul_eq {f : Multiset α} (hf : ∀ q ∈ f, Prime q) {p a b : α}
    (heq : p * f.prod = a * b) :
    ∃ (f₁ f₂ : Multiset α) (a' b' : α),
      f = f₁ + f₂ ∧ a = f₁.prod * a' ∧ b = f₂.prod * b' ∧ p = a' * b' := by
  induction f using Multiset.induction_on generalizing a b with
  | empty =>
    rw [Multiset.prod_zero, mul_one] at heq
    exact ⟨0, 0, a, b, rfl, (one_mul a).symm, (one_mul b).symm, heq⟩
  | cons q f' ih =>
    have hq : Prime q := hf q (Multiset.mem_cons_self q f')
    have hf' : ∀ r ∈ f', Prime r := fun r hr ↦ hf r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons] at heq
    have hqdvd : q ∣ a * b := ⟨p * f'.prod, by rw [← heq]; ring⟩
    rcases hq.dvd_or_dvd hqdvd with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
    · have heq' : p * f'.prod = a₁ * b := mul_left_cancel₀ hq.ne_zero <| by
        calc q * (p * f'.prod) = p * (q * f'.prod) := by ring
          _ = (q * a₁) * b := heq
          _ = q * (a₁ * b) := by ring
      obtain ⟨f₁, f₂, a', b', hsum, ha₁, hb, hp_eq⟩ := ih hf' heq'
      refine ⟨q ::ₘ f₁, f₂, a', b', ?_, ?_, hb, hp_eq⟩
      · rw [hsum, Multiset.cons_add]
      · rw [ha₁, Multiset.prod_cons, mul_assoc]
    · have heq' : p * f'.prod = a * b₁ := mul_left_cancel₀ hq.ne_zero <| by
        calc q * (p * f'.prod) = p * (q * f'.prod) := by ring
          _ = a * (q * b₁) := heq
          _ = q * (a * b₁) := by ring
      obtain ⟨f₁, f₂, a', b', hsum, ha, hb₁, hp_eq⟩ := ih hf' heq'
      refine ⟨f₁, q ::ₘ f₂, a', b', ?_, ha, ?_, hp_eq⟩
      · rw [hsum, Multiset.add_cons]
      · rw [hb₁, Multiset.prod_cons, mul_assoc]

/-- Direct prime-or-unit analogue of `prime_of_irreducible_of_dvd_mem_primeGenerated`, proved by
case analysis on `Prime s ∨ IsUnit s` without multiset induction: if $S$ satisfies
`Submonoid.PrimeOrUnit`, $p$ is irreducible, $s \in S$, and $p \mid s$, then $p$ is prime. -/
theorem prime_of_irreducible_of_dvd_mem_primeOrUnit {S : Submonoid α} (hS : PrimeOrUnit S)
    {p s : α} (hp : Irreducible p) (hs : s ∈ S) (hdvd : p ∣ s) : Prime p := by
  rcases hS s hs with hs_prime | hs_unit
  · obtain ⟨c, rfl⟩ := hdvd
    have hc : IsUnit c := (hs_prime.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
    have hassoc : Associated p (p * c) := ⟨hc.unit, rfl⟩
    exact hassoc.symm.prime hs_prime
  · exact (hp.not_isUnit (isUnit_of_dvd_unit hdvd hs_unit)).elim

end Submonoid

end MultisetPrimeEngine

namespace IsLocalization

section TransferChains
variable {α T : Type*} [CommRing α] [IsDomain α] {S : Submonoid α}
  [CommRing T] [Algebra α T] [IsLocalization S T]

private lemma clear_denom_mul_eq (h0 : (0 : α) ∉ S) {p : α} {x y : T}
    (hxy : algebraMap α T p = x * y) :
    ∃ (a b : α) (s₁ s₂ : S),
      x * algebraMap α T s₁ = algebraMap α T a ∧
      y * algebraMap α T s₂ = algebraMap α T b ∧
      p * ((s₁ : α) * (s₂ : α)) = a * b := by
  obtain ⟨⟨a, s₁⟩, hx⟩ := IsLocalization.surj S x
  obtain ⟨⟨b, s₂⟩, hy⟩ := IsLocalization.surj S y
  refine ⟨a, b, s₁, s₂, hx, hy,
    algebraMap_injective_of_zero_notMem S T h0 ?_⟩
  calc algebraMap α T (p * ((s₁ : α) * (s₂ : α)))
    _ = algebraMap α T p * (algebraMap α T s₁ * algebraMap α T s₂) := by simp [map_mul]
    _ = (x * algebraMap α T s₁) * (y * algebraMap α T s₂) := by rw [hxy]; ring
    _ = algebraMap α T (a * b) := by rw [hx, hy, map_mul]

/-- Abstract divisibility lift along a prime-generated localization: if $S$ is prime-generated,
$p \in \alpha$ is irreducible and avoids $S$, and `algebraMap α T p ∣ algebraMap α T a` in $T$,
then $p \mid a$ in $\alpha$. -/
theorem dvd_of_localization_dvd_primeGenerated_isLocalization (hS : Submonoid.PrimeGenerated S)
    {p a : α} (hp : Irreducible p) (havoid : Submonoid.Avoids S p)
    (hdiv : algebraMap α T p ∣ algebraMap α T a) : p ∣ a := by
  obtain ⟨s, hs, c, hsc⟩ := (IsLocalization.dvd_map_iff S T).mp hdiv
  obtain ⟨f, hf, rfl⟩ := hS s hs
  exact Submonoid.dvd_of_mul_eq_prime_factors (fun q hq ↦ (hf q hq).2) hp
    (fun q hq ↦ havoid q (hf q hq).1) hsc

/-- Abstract irreducibility transfer along a prime-generated localization: if $S$ is
prime-generated and $p \in \alpha$ is irreducible and avoids $S$, then `algebraMap α T p` is
irreducible in $T$. -/
theorem localization_irreducible_of_irreducible_primeGenerated_isLocalization
    (hS : Submonoid.PrimeGenerated S) {p : α} (hp : Irreducible p)
    (havoid : Submonoid.Avoids S p) : Irreducible (algebraMap α T p) := by
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hdiv1 : algebraMap α T p ∣ algebraMap α T 1 := map_one (algebraMap α T) ▸ hu.dvd
    exact havoid 1 S.one_mem
      (dvd_of_localization_dvd_primeGenerated_isLocalization hS hp havoid hdiv1)
  · obtain ⟨a, b, s₁, s₂, hx, hy, heq⟩ :=
      clear_denom_mul_eq (Submonoid.zero_notMem_of_primeGenerated hS) hxy
    obtain ⟨f, hf, hprod⟩ := hS ((s₁ : α) * (s₂ : α)) (S.mul_mem s₁.property s₂.property)
    rw [← hprod] at heq
    obtain ⟨f₁, f₂, a', b', hsum, ha, hb, hp_eq⟩ :=
      Submonoid.split_prime_factors_of_mul_eq (fun q hq ↦ (hf q hq).2) heq
    have hf₁S : f₁.prod ∈ S := Submonoid.multiset_prod_mem_of_factors S fun q hq ↦
      (hf q (hsum ▸ Multiset.mem_add.mpr (Or.inl hq))).1
    have hf₂S : f₂.prod ∈ S := Submonoid.multiset_prod_mem_of_factors S fun q hq ↦
      (hf q (hsum ▸ Multiset.mem_add.mpr (Or.inr hq))).1
    rcases hp.isUnit_or_isUnit hp_eq with hua' | hub'
    · left
      have ha_unit : IsUnit (algebraMap α T a) := by
        rw [ha, map_mul]
        exact (IsLocalization.map_units T ⟨f₁.prod, hf₁S⟩).mul (hua'.map (algebraMap α T))
      exact isUnit_of_mul_isUnit_left (hx.symm ▸ ha_unit)
    · right
      have hb_unit : IsUnit (algebraMap α T b) := by
        rw [hb, map_mul]
        exact (IsLocalization.map_units T ⟨f₂.prod, hf₂S⟩).mul (hub'.map (algebraMap α T))
      exact isUnit_of_mul_isUnit_left (hy.symm ▸ hb_unit)

/-- Abstract primality descent along a prime-generated localization: if $S$ is prime-generated,
$p \in \alpha$ is irreducible and avoids $S$, and `algebraMap α T p` is prime in $T$, then $p$ is
prime in $\alpha$. -/
theorem prime_of_localization_prime_primeGenerated_isLocalization (hS : Submonoid.PrimeGenerated S)
    {p : α} (hp : Irreducible p) (havoid : Submonoid.Avoids S p)
    (hploc : Prime (algebraMap α T p)) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab ↦ ?_⟩
  have hmap : algebraMap α T p ∣ algebraMap α T a * algebraMap α T b := by
    rw [← map_mul]
    exact map_dvd (algebraMap α T) hab
  exact (hploc.dvd_or_dvd hmap).imp
    (dvd_of_localization_dvd_primeGenerated_isLocalization hS hp havoid)
    (dvd_of_localization_dvd_primeGenerated_isLocalization hS hp havoid)

/-- Direct prime-or-unit divisibility lift along an abstract localization, proved by case analysis
on the denominator $s \in S$ (`Prime s ∨ IsUnit s`) without multiset induction. -/
theorem dvd_of_localization_dvd_isLocalization (hS : Submonoid.PrimeOrUnit S) {p a : α}
    (hp : Irreducible p) (havoid : Submonoid.Avoids S p)
    (hdiv : algebraMap α T p ∣ algebraMap α T a) : p ∣ a := by
  obtain ⟨s, hs, c, hsc⟩ := (IsLocalization.dvd_map_iff S T).mp hdiv
  rcases hS s hs with hs_prime | hs_unit
  · have hsdvd : s ∣ p * c := ⟨a, hsc.symm⟩
    have hsnp : ¬ s ∣ p := not_dvd_irreducible_of_prime_of_not_dvd hs_prime hp (havoid s hs)
    obtain ⟨c', rfl⟩ := (hs_prime.dvd_or_dvd hsdvd).resolve_left hsnp
    refine ⟨c', mul_left_cancel₀ hs_prime.ne_zero ?_⟩
    calc s * a = p * (s * c') := hsc
      _ = s * (p * c') := by ring
  · obtain ⟨u, rfl⟩ := hs_unit
    refine ⟨↑u⁻¹ * c, ?_⟩
    calc a = ↑u⁻¹ * ((u : α) * a) := by simp [← mul_assoc]
      _ = ↑u⁻¹ * (p * c) := by rw [hsc]
      _ = p * (↑u⁻¹ * c) := by ring

/-- Direct prime-or-unit irreducibility transfer along an abstract localization, proved by case
analysis on the combined denominator $s = s_1 s_2 \in S$ (`Prime s ∨ IsUnit s`) without multiset
induction. -/
theorem localization_irreducible_of_irreducible_isLocalization (hS : Submonoid.PrimeOrUnit S)
    {p : α} (hp : Irreducible p) (havoid : Submonoid.Avoids S p) :
    Irreducible (algebraMap α T p) := by
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hdiv1 : algebraMap α T p ∣ algebraMap α T 1 := map_one (algebraMap α T) ▸ hu.dvd
    exact havoid 1 S.one_mem (dvd_of_localization_dvd_isLocalization hS hp havoid hdiv1)
  · obtain ⟨a, b, s₁, s₂, hx, hy, heq⟩ :=
      clear_denom_mul_eq (Submonoid.zero_notMem_of_primeOrUnit hS) hxy
    let s : α := (s₁ : α) * (s₂ : α)
    have hs : s ∈ S := S.mul_mem s₁.property s₂.property
    change p * s = a * b at heq
    rcases hS s hs with hs_prime | hs_unit
    · have hsdvd : s ∣ a * b := ⟨p, by rw [← heq, mul_comm]⟩
      rcases hs_prime.dvd_or_dvd hsdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · have hp_eq : p = a' * b := mul_left_cancel₀ hs_prime.ne_zero <| by
          calc s * p = p * s := mul_comm s p
            _ = (s * a') * b := heq
            _ = s * (a' * b) := mul_assoc s a' b
        rcases hp.isUnit_or_isUnit hp_eq with hua' | hub
        · left
          have ha_unit : IsUnit (algebraMap α T (s * a')) := by
            rw [map_mul]
            exact (IsLocalization.map_units T ⟨s, hs⟩).mul (hua'.map (algebraMap α T))
          exact isUnit_of_mul_isUnit_left (hx.symm ▸ ha_unit)
        · exact Or.inr (isUnit_of_mul_isUnit_left (hy.symm ▸ hub.map (algebraMap α T)))
      · have hp_eq : p = a * b' := mul_left_cancel₀ hs_prime.ne_zero <| by
          calc s * p = p * s := mul_comm s p
            _ = a * (s * b') := heq
            _ = s * (a * b') := by ring
        rcases hp.isUnit_or_isUnit hp_eq with hua | hub'
        · exact Or.inl (isUnit_of_mul_isUnit_left (hx.symm ▸ hua.map (algebraMap α T)))
        · right
          have hb_unit : IsUnit (algebraMap α T (s * b')) := by
            rw [map_mul]
            exact (IsLocalization.map_units T ⟨s, hs⟩).mul (hub'.map (algebraMap α T))
          exact isUnit_of_mul_isUnit_left (hy.symm ▸ hb_unit)
    · obtain ⟨u, hu⟩ := hs_unit
      have hp_eq : p = (a * ↑u⁻¹) * b := by
        calc p = (p * (u : α)) * ↑u⁻¹ := by simp [mul_assoc]
          _ = (a * b) * ↑u⁻¹ := by rw [hu, heq]
          _ = (a * ↑u⁻¹) * b := by ring
      rcases hp.isUnit_or_isUnit hp_eq with hau | hub
      · left
        have ha_eq : a = (a * ↑u⁻¹) * (u : α) := by simp [mul_assoc]
        have ha_unit : IsUnit a := ha_eq ▸ hau.mul u.isUnit
        exact isUnit_of_mul_isUnit_left (hx.symm ▸ ha_unit.map (algebraMap α T))
      · exact Or.inr (isUnit_of_mul_isUnit_left (hy.symm ▸ hub.map (algebraMap α T)))

/-- Direct prime-or-unit primality descent along an abstract localization, proved without multiset
induction. -/
theorem prime_of_localization_prime_isLocalization (hS : Submonoid.PrimeOrUnit S) {p : α}
    (hp : Irreducible p) (havoid : Submonoid.Avoids S p) (hploc : Prime (algebraMap α T p)) :
    Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab ↦ ?_⟩
  have hmap : algebraMap α T p ∣ algebraMap α T a * algebraMap α T b := by
    rw [← map_mul]
    exact map_dvd (algebraMap α T) hab
  exact (hploc.dvd_or_dvd hmap).imp
    (dvd_of_localization_dvd_isLocalization hS hp havoid)
    (dvd_of_localization_dvd_isLocalization hS hp havoid)

end TransferChains

end IsLocalization

namespace Localization

section ConcreteTransferChains
variable {α : Type*} [CommRing α] [IsDomain α] {S : Submonoid α}

/-- Lifting divisibility from `Localization S` under `Submonoid.PrimeGenerated`: if $S$ is
prime-generated, $p$ is irreducible and avoids $S$, and `Localization.of p ∣ Localization.of a`,
then $p \mid a$ in $\alpha$. -/
theorem dvd_of_localization_dvd_primeGenerated (hS : Submonoid.PrimeGenerated S) {p a : α}
    (hp : Irreducible p) (havoid : Submonoid.Avoids S p)
    (hdiv : Localization.of (S := S) p ∣ Localization.of (S := S) a) : p ∣ a :=
  IsLocalization.dvd_of_localization_dvd_primeGenerated_isLocalization hS hp havoid hdiv

/-- Transfer of irreducibility to `Localization S` under `Submonoid.PrimeGenerated`: if $S$ is
prime-generated and $p$ is irreducible and avoids $S$, then `Localization.of p` is irreducible in
`Localization S`. -/
theorem localization_irreducible_of_irreducible_primeGenerated (hS : Submonoid.PrimeGenerated S)
    {p : α} (hp : Irreducible p) (havoid : Submonoid.Avoids S p) :
    Irreducible (Localization.of (S := S) p) :=
  IsLocalization.localization_irreducible_of_irreducible_primeGenerated_isLocalization hS hp havoid

/-- Transfer of primality from `Localization S` under `Submonoid.PrimeGenerated`: if $S$ is
prime-generated, $p$ is irreducible and avoids $S$, and `Localization.of p` is prime in
`Localization S`, then $p$ is prime in $\alpha$. -/
theorem prime_of_localization_prime_primeGenerated (hS : Submonoid.PrimeGenerated S) {p : α}
    (hp : Irreducible p) (havoid : Submonoid.Avoids S p)
    (hploc : Prime (Localization.of (S := S) p)) : Prime p :=
  IsLocalization.prime_of_localization_prime_primeGenerated_isLocalization hS hp havoid hploc

/-- Direct prime-or-unit divisibility lift from `Localization S`: if $S$ satisfies
`Submonoid.PrimeOrUnit`, $p$ is irreducible and avoids $S$, and
`Localization.of p ∣ Localization.of a`, then $p \mid a$ in $\alpha$. -/
theorem dvd_of_localization_dvd (hS : Submonoid.PrimeOrUnit S) {p a : α} (hp : Irreducible p)
    (havoid : Submonoid.Avoids S p)
    (hdiv : Localization.of (S := S) p ∣ Localization.of (S := S) a) : p ∣ a :=
  IsLocalization.dvd_of_localization_dvd_isLocalization hS hp havoid hdiv

/-- Direct prime-or-unit irreducibility transfer to `Localization S`: if $S$ satisfies
`Submonoid.PrimeOrUnit` and $p$ is irreducible and avoids $S$, then `Localization.of p` is
irreducible in `Localization S`. -/
theorem localization_irreducible_of_irreducible (hS : Submonoid.PrimeOrUnit S) {p : α}
    (hp : Irreducible p) (havoid : Submonoid.Avoids S p) :
    Irreducible (Localization.of (S := S) p) :=
  IsLocalization.localization_irreducible_of_irreducible_isLocalization hS hp havoid

/-- Direct prime-or-unit primality descent from `Localization S`: if $S$ satisfies
`Submonoid.PrimeOrUnit`, $p$ is irreducible and avoids $S$, and `Localization.of p` is prime in
`Localization S`, then $p$ is prime in $\alpha$. -/
theorem prime_of_localization_prime (hS : Submonoid.PrimeOrUnit S) {p : α} (hp : Irreducible p)
    (havoid : Submonoid.Avoids S p) (hploc : Prime (Localization.of (S := S) p)) : Prime p :=
  IsLocalization.prime_of_localization_prime_isLocalization hS hp havoid hploc

end ConcreteTransferChains

end Localization

end Papers.arxiv_2604_05238
