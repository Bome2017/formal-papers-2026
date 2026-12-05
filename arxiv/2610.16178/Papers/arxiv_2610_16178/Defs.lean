module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ambar Dubey, Tushar Singh, Shiv Datt Kumar,
"On Z-Noetherian Rings", arXiv:2610.16178v1, https://arxiv.org/abs/2610.16178. Original paper
copyright (c) 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.16178/README.md. -/

public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Definitions, Structural Classification, and Equivalent Characterizations of $Z$-Noetherian Rings

This module formalizes the foundational definitions, hierarchy inclusions, quotient stability by nil
ideals, annihilator non-vanishing, structural dichotomy, and chain/maximality characterizations of
$Z$-Noetherian rings from Ambar Dubey, Tushar Singh, and Shiv Datt Kumar, *On $Z$-Noetherian Rings*
(`arXiv:2610.16178v1`).

A commutative (semi)ring $R$ is *$Z$-Noetherian* (`Ring.IsZNoetherian R`) if every ideal $I$ of $R$
whose carrier is contained in the set of zero divisors $Z(R)$ (`Ring.zeroDivisors R`) is finitely
generated, and *$\mathrm{Nil}_*$-Noetherian* (`Ring.IsNilStarNoetherian R`) if every nil ideal of
$R$ is finitely generated. Over any commutative ring $R$, we establish the hierarchy
$\text{Noetherian} \implies \text{$Z$-Noetherian} \implies \text{$\mathrm{Nil}_*$-Noetherian}$, the
structural dichotomy `Ring.IsZNoetherian R ↔ IsNoetherianRing R ∨ IsDomain R`, stability of
`Ring.IsZNoetherian` under quotients by nil ideals, non-vanishing of $\mathrm{Ann}_R(I)$ for ideals
$I \subseteq Z(R)$ in Noetherian rings, and the equivalence of `Ring.IsZNoetherian` with the
ascending chain condition and maximal-element property on ideals contained in $Z(R)$.

## Main declarations

* `Ring.IsZNoetherian`, `Ring.isZNoetherian_def`, `Ring.isZNoetherian_iff`,
  `RingEquiv.isZNoetherian`, `RingEquiv.isZNoetherian_iff`: $Z$-Noetherian commutative (semi)rings
  and invariance under ring equivalences.
* `Ring.IsNilStarNoetherian`, `Ring.isNilStarNoetherian_def`, `Ring.isNilStarNoetherian_iff`,
  `Ring.isNilStarNoetherian_iff_le_nilradical`, `RingEquiv.isNilStarNoetherian`,
  `RingEquiv.isNilStarNoetherian_iff`: $\mathrm{Nil}_*$-Noetherian commutative (semi)rings and
  invariance under ring equivalences.
* `Ideal.ne_top_of_subset_zeroDivisors`, `Ring.nontrivial_of_ideal_subset_zeroDivisors`,
  `Ring.pow_mem_zeroDivisors_iff`, `Ring.nilradical_subset_zeroDivisors`: basic properties of ideals
  and elements in `Ring.zeroDivisors R`.
* `Ring.IsZNoetherian.of_isNoetherianRing`, `Ring.IsZNoetherian.isNilStarNoetherian`,
  `Ring.IsZNoetherian.of_isDomain`,
  `Ring.isZNoetherian_iff_isNilStarNoetherian_of_zeroDivisors_eq_nilradical`: hierarchy instances
  and coincidence of $Z$-Noetherian with $\mathrm{Nil}_*$-Noetherian when $Z(R) = \mathrm{Nil}(R)$.
* `Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors`,
  `Ring.isZNoetherian_iff_isNoetherianRing_or_isDomain`: structural classification of
  $Z$-Noetherian commutative rings as either Noetherian rings or integral domains.
* `Ring.IsZNoetherian.quotient_of_isNil`, `Ring.IsZNoetherian.quotient_of_le_nilradical`: quotient
  of a $Z$-Noetherian commutative ring by a nil ideal is $Z$-Noetherian.
* `Ideal.annihilator_ne_bot_of_subset_zeroDivisors`,
  `Ideal.bot_colon_ne_bot_of_subset_zeroDivisors`: non-vanishing annihilator of an ideal contained
  in $Z(R)$ over a Noetherian commutative ring.
* `Ring.isZNoetherian_iff_wellFoundedGT`, `Ring.isZNoetherian_iff_monotone_stabilizes`,
  `Ring.isZNoetherian_iff_set_has_maximal`, `Ring.isZNoetherian_tfae`: equivalent chain,
  well-foundedness, and maximal-element characterizations of $Z$-Noetherian commutative rings.

## Source correspondence

* Section 1 (`Z-Noetherian_Ring.tex`, lines 60–64): `Ring.IsNilStarNoetherian`,
  `Ring.isNilStarNoetherian_def`, `Ring.isNilStarNoetherian_iff`,
  `Ring.isNilStarNoetherian_iff_le_nilradical`, `RingEquiv.isNilStarNoetherian`,
  `RingEquiv.isNilStarNoetherian_iff`, `Ring.nilradical_subset_zeroDivisors`,
  `Ring.IsZNoetherian.of_isNoetherianRing`, `Ring.IsZNoetherian.isNilStarNoetherian`,
  `Ring.IsZNoetherian.of_isDomain`.
* `\label{z1}` (`Z-Noetherian_Ring.tex`, lines 68–70): `Ring.IsZNoetherian`,
  `Ring.isZNoetherian_def`, `Ring.isZNoetherian_iff`, `RingEquiv.isZNoetherian`,
  `RingEquiv.isZNoetherian_iff`, `Ideal.ne_top_of_subset_zeroDivisors`,
  `Ring.nontrivial_of_ideal_subset_zeroDivisors`, `Ring.pow_mem_zeroDivisors_iff`,
  `Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors`,
  `Ring.isZNoetherian_iff_isNoetherianRing_or_isDomain`.
* Section 2 Remark (`Z-Noetherian_Ring.tex`, lines 78–80):
  `Ring.isZNoetherian_iff_isNilStarNoetherian_of_zeroDivisors_eq_nilradical`.
* Section 2 Proposition (`Z-Noetherian_Ring.tex`, lines 85–96):
  `Ring.IsZNoetherian.quotient_of_isNil`, `Ring.IsZNoetherian.quotient_of_le_nilradical`.
* `\label{n}` (`Z-Noetherian_Ring.tex`, lines 99–108):
  `Ideal.annihilator_ne_bot_of_subset_zeroDivisors`,
  `Ideal.bot_colon_ne_bot_of_subset_zeroDivisors`.
* `\label{j1}` (`Z-Noetherian_Ring.tex`, lines 117–142):
  `Ring.isZNoetherian_iff_wellFoundedGT`, `Ring.isZNoetherian_iff_monotone_stabilizes`,
  `Ring.isZNoetherian_iff_set_has_maximal`, `Ring.isZNoetherian_tfae`.

## Formalization notes

* Proof-step note on the nil-quotient proposition (`arXiv:2610.16178v1`, lines 90–93): the
  statement holds unconditionally (`Ring.IsZNoetherian.quotient_of_isNil`), whereas the intermediate
  claim that $b \notin I \implies b^n \neq 0$ and $\varphi^{-1}(J) \subseteq Z(R)$ need not hold
  when $I \subsetneq \mathrm{Nil}(R)$ (counterexample on $(\mathbb{Z}/4\mathbb{Z})[X]$ in
  `Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness`; see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.«arxiv_2610_16178»

section Definitions

namespace Ring

/-- A commutative semiring $R$ is *$Z$-Noetherian* if every ideal $I$ of $R$ whose carrier is
contained in the set of zero divisors $Z(R)$ (`Ring.zeroDivisors R`) is finitely generated. -/
class IsZNoetherian (R : Type*) [CommSemiring R] : Prop where
  /-- Every ideal of $R$ contained in `Ring.zeroDivisors R` is finitely generated. -/
  fg_of_subset_zeroDivisors : ∀ ⦃I : Ideal R⦄, (I : Set R) ⊆ Ring.zeroDivisors R → I.FG

/-- Unfolding equivalence characterizing `Ring.IsZNoetherian R`. -/
@[simp, grind =]
theorem isZNoetherian_iff {R : Type*} [CommSemiring R] :
    Ring.IsZNoetherian R ↔ ∀ I : Ideal R, (I : Set R) ⊆ Ring.zeroDivisors R → I.FG :=
  ⟨fun h _ hI ↦ h.fg_of_subset_zeroDivisors hI, fun h ↦ ⟨fun _ hI ↦ h _ hI⟩⟩

/-- Definitional characterization of `Ring.IsZNoetherian R`. -/
theorem isZNoetherian_def {R : Type*} [CommSemiring R] :
    Ring.IsZNoetherian R ↔ ∀ I : Ideal R, (I : Set R) ⊆ Ring.zeroDivisors R → I.FG :=
  isZNoetherian_iff

/-- A commutative semiring $R$ is *$\mathrm{Nil}_*$-Noetherian* if every nil ideal of $R$ is
finitely generated. -/
class IsNilStarNoetherian (R : Type*) [CommSemiring R] : Prop where
  /-- Every ideal of $R$ consisting of nilpotent elements is finitely generated. -/
  fg_of_isNil : ∀ ⦃I : Ideal R⦄, (∀ x ∈ I, IsNilpotent x) → I.FG

/-- Unfolding equivalence characterizing `Ring.IsNilStarNoetherian R`. -/
@[simp, grind =]
theorem isNilStarNoetherian_iff {R : Type*} [CommSemiring R] :
    Ring.IsNilStarNoetherian R ↔ ∀ I : Ideal R, (∀ x ∈ I, IsNilpotent x) → I.FG :=
  ⟨fun h _ hI ↦ h.fg_of_isNil hI, fun h ↦ ⟨fun _ hI ↦ h _ hI⟩⟩

/-- Definitional characterization of `Ring.IsNilStarNoetherian R`. -/
theorem isNilStarNoetherian_def {R : Type*} [CommSemiring R] :
    Ring.IsNilStarNoetherian R ↔ ∀ I : Ideal R, (∀ x ∈ I, IsNilpotent x) → I.FG :=
  isNilStarNoetherian_iff

/-- A commutative semiring $R$ is $\mathrm{Nil}_*$-Noetherian if and only if every ideal contained
in `nilradical R` is finitely generated. -/
theorem isNilStarNoetherian_iff_le_nilradical {R : Type*} [CommSemiring R] :
    Ring.IsNilStarNoetherian R ↔ ∀ I : Ideal R, I ≤ nilradical R → I.FG := by
  rw [isNilStarNoetherian_iff]
  refine forall_congr' fun I ↦ imp_congr_left ?_
  simp [IsConcreteLE.le_iff, mem_nilradical]

end Ring

namespace RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Transfer `Ring.IsZNoetherian` along a ring equivalence $R \simeq_{+\ast} S$. -/
theorem isZNoetherian [Ring.IsZNoetherian R] (e : R ≃+* S) : Ring.IsZNoetherian S where
  fg_of_subset_zeroDivisors {J} hJ := by
    have hcomap : ((J.comap (e : R →+* S) : Ideal R) : Set R) ⊆ Ring.zeroDivisors R := fun x hx ↦
      e.toMulEquiv.mem_zeroDivisors_iff.mp (hJ hx)
    obtain ⟨s, hs⟩ := Ring.IsZNoetherian.fg_of_subset_zeroDivisors hcomap
    classical
    refine ⟨s.image (e : R →+* S), ?_⟩
    rw [Finset.coe_image, ← Ideal.map_span, hs,
      Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J]

/-- Ring equivalences preserve and reflect `Ring.IsZNoetherian`. -/
theorem isZNoetherian_iff (e : R ≃+* S) : Ring.IsZNoetherian R ↔ Ring.IsZNoetherian S :=
  ⟨fun _ ↦ RingEquiv.isZNoetherian e, fun _ ↦ RingEquiv.isZNoetherian e.symm⟩

/-- Transfer `Ring.IsNilStarNoetherian` along a ring equivalence $R \simeq_{+\ast} S$. -/
theorem isNilStarNoetherian [Ring.IsNilStarNoetherian R] (e : R ≃+* S) :
    Ring.IsNilStarNoetherian S where
  fg_of_isNil {J} hJ := by
    have hcomap : ∀ x ∈ J.comap (e : R →+* S), IsNilpotent x := fun x hx ↦
      (IsNilpotent.map_iff e.injective).mp (hJ (e x) hx)
    obtain ⟨s, hs⟩ := Ring.IsNilStarNoetherian.fg_of_isNil hcomap
    classical
    refine ⟨s.image (e : R →+* S), ?_⟩
    rw [Finset.coe_image, ← Ideal.map_span, hs,
      Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J]

/-- Ring equivalences preserve and reflect `Ring.IsNilStarNoetherian`. -/
theorem isNilStarNoetherian_iff (e : R ≃+* S) :
    Ring.IsNilStarNoetherian R ↔ Ring.IsNilStarNoetherian S :=
  ⟨fun _ ↦ RingEquiv.isNilStarNoetherian e, fun _ ↦ RingEquiv.isNilStarNoetherian e.symm⟩

end RingEquiv

end Definitions

section BasicAndHierarchy

/-- Every ideal of a commutative semiring $R$ contained in `Ring.zeroDivisors R` is proper. -/
theorem Ideal.ne_top_of_subset_zeroDivisors {R : Type*} [CommSemiring R] {I : Ideal R}
    (hI : (I : Set R) ⊆ Ring.zeroDivisors R) : I ≠ ⊤ := fun htop ↦
  Ring.notMem_zeroDivisors_of_isUnit isUnit_one (hI (htop ▸ Submodule.mem_top))

namespace Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- If a commutative semiring $R$ possesses an ideal whose carrier is contained in
`Ring.zeroDivisors R`, then $R$ is nontrivial. -/
theorem nontrivial_of_ideal_subset_zeroDivisors {I : Ideal R}
    (hI : (I : Set R) ⊆ Ring.zeroDivisors R) : Nontrivial R :=
  Ring.zero_mem_zeroDivisors_iff.mp (hI I.zero_mem)

/-- For any nonzero exponent $n \neq 0$ in a commutative semiring $R$, $a^n \in Z(R)$ if and only
if $a \in Z(R)$. -/
theorem pow_mem_zeroDivisors_iff {a : R} {n : ℕ} (hn : n ≠ 0) :
    a ^ n ∈ Ring.zeroDivisors R ↔ a ∈ Ring.zeroDivisors R := by
  refine ⟨fun han ↦ ?_, fun ha ↦ ?_⟩
  · rw [Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors] at han ⊢
    exact fun ha ↦ han ((nonZeroDivisors R).pow_mem ha n)
  · rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), pow_succ]
    exact Ring.mul_mem_zeroDivisors_left (a ^ (n - 1)) ha

variable (R) in
/-- In a nontrivial commutative semiring $R$, every element of `nilradical R` is a zero divisor:
$\mathrm{Nil}(R) \subseteq Z(R)$. -/
theorem nilradical_subset_zeroDivisors [Nontrivial R] :
    (nilradical R : Set R) ⊆ Ring.zeroDivisors R := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_nilradical.mp hx
  have hn0 : n ≠ 0 := fun h0 ↦ one_ne_zero (by rwa [h0, pow_zero] at hn)
  exact (pow_mem_zeroDivisors_iff hn0).mp (hn.symm ▸ Ring.zero_mem_zeroDivisors)

/-- Every Noetherian commutative semiring is $Z$-Noetherian. -/
theorem IsZNoetherian.of_isNoetherianRing [IsNoetherianRing R] : Ring.IsZNoetherian R where
  fg_of_subset_zeroDivisors {I} _ := Ideal.fg_of_isNoetherianRing I

/-- When $Z(R) = \mathrm{Nil}(R)$, the $Z$-Noetherian and $\mathrm{Nil}_*$-Noetherian conditions
coincide. -/
theorem isZNoetherian_iff_isNilStarNoetherian_of_zeroDivisors_eq_nilradical
    (h : Ring.zeroDivisors R = (nilradical R : Set R)) :
    Ring.IsZNoetherian R ↔ Ring.IsNilStarNoetherian R := by
  rw [isZNoetherian_iff, isNilStarNoetherian_iff_le_nilradical]
  refine forall_congr' fun I ↦ imp_congr_left ?_
  rw [h, SetLike.coe_subset_coe]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Instance witnessing that every Noetherian commutative ring is $Z$-Noetherian. -/
instance instIsZNoetherianOfIsNoetherianRing [IsNoetherianRing R] : Ring.IsZNoetherian R :=
  IsZNoetherian.of_isNoetherianRing

/-- Every $Z$-Noetherian commutative ring is $\mathrm{Nil}_*$-Noetherian. -/
theorem IsZNoetherian.isNilStarNoetherian [Ring.IsZNoetherian R] :
    Ring.IsNilStarNoetherian R where
  fg_of_isNil {I} hI := by
    by_cases hsub : Subsingleton R
    · have hbot : I = ⊥ := (Submodule.eq_bot_iff I).mpr fun x _ ↦ Subsingleton.elim x 0
      exact hbot ▸ Submodule.fg_bot
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      have hsubZ : (I : Set R) ⊆ Ring.zeroDivisors R :=
        fun x hx ↦ nilradical_subset_zeroDivisors R (mem_nilradical.mpr (hI x hx))
      exact IsZNoetherian.fg_of_subset_zeroDivisors hsubZ

/-- Instance witnessing that every $Z$-Noetherian commutative ring is
$\mathrm{Nil}_*$-Noetherian. -/
instance instIsNilStarNoetherianOfIsZNoetherian [Ring.IsZNoetherian R] :
    Ring.IsNilStarNoetherian R :=
  IsZNoetherian.isNilStarNoetherian

/-- Every commutative integral domain is $Z$-Noetherian, since the zero ideal is the unique ideal
contained in $Z(R) = \{0\}$. -/
theorem IsZNoetherian.of_isDomain [IsDomain R] : Ring.IsZNoetherian R where
  fg_of_subset_zeroDivisors {I} hI := by
    have hbot : I = ⊥ := by
      refine (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_
      have hxZ : x ∈ Ring.zeroDivisors R := hI hx
      rwa [Ring.zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hxZ
    exact hbot ▸ Submodule.fg_bot

/-- Instance witnessing that every commutative integral domain is $Z$-Noetherian. -/
instance instIsZNoetherianOfIsDomain [IsDomain R] : Ring.IsZNoetherian R :=
  IsZNoetherian.of_isDomain

/-- A $Z$-Noetherian commutative ring possessing a nonzero zero divisor $b \in Z(R) \setminus \{0\}$
is a Noetherian ring. -/
theorem isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors
    [Ring.IsZNoetherian R] {b : R} (hb0 : b ≠ 0) (hbZ : b ∈ Ring.zeroDivisors R) :
    IsNoetherianRing R := by
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R b
  have : IsNoetherian R (LinearMap.ker f) := by
    refine isNoetherian_submodule.mpr fun I hI ↦ IsZNoetherian.fg_of_subset_zeroDivisors ?_
    intro x hx
    have hfx : x * b = 0 := by simpa [f, smul_eq_mul] using hI hx
    exact Ring.mem_zeroDivisors_iff.mpr ⟨b, hb0, hfx⟩
  have : IsNoetherian R (LinearMap.range f) := by
    refine isNoetherian_submodule.mpr fun I hI ↦ IsZNoetherian.fg_of_subset_zeroDivisors ?_
    intro x hx
    obtain ⟨y, hy⟩ := hI hx
    have hyb : y * b = x := by simpa [f, smul_eq_mul] using hy
    exact hyb ▸ Ring.mul_mem_zeroDivisors_left y hbZ
  exact isNoetherian_of_range_eq_ker (LinearMap.ker f).subtype f.rangeRestrict (by simp)

/-- Structural dichotomy: a commutative ring $R$ is $Z$-Noetherian if and only if $R$ is either a
Noetherian ring or an integral domain. -/
theorem isZNoetherian_iff_isNoetherianRing_or_isDomain :
    Ring.IsZNoetherian R ↔ IsNoetherianRing R ∨ IsDomain R := by
  refine ⟨fun hZ ↦ ?_, ?_⟩
  · by_cases hsub : Subsingleton R
    · exact Or.inl (isNoetherian_of_finite R R)
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hne : (Ring.nonZeroZeroDivisors R).Nonempty
      · obtain ⟨b, hb⟩ := hne
        rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors] at hb
        exact Or.inl
          (isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors hb.1 hb.2)
      · rw [Set.not_nonempty_iff_eq_empty,
          Ring.nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors] at hne
        exact Or.inr (@NoZeroDivisors.to_isDomain R _ _ hne)
  · rintro (hN | hD)
    · exact IsZNoetherian.of_isNoetherianRing
    · exact IsZNoetherian.of_isDomain

end CommRing

end Ring

end BasicAndHierarchy

section QuotientsAndAnnihilators

/-- The quotient of a $Z$-Noetherian commutative ring $R$ by any nil ideal $I$ is
$Z$-Noetherian. -/
theorem Ring.IsZNoetherian.quotient_of_isNil {R : Type*} [CommRing R] [Ring.IsZNoetherian R]
    {I : Ideal R} (hI : ∀ x ∈ I, IsNilpotent x) : Ring.IsZNoetherian (R ⧸ I) := by
  by_cases hbot : I = ⊥
  · subst hbot
    exact RingEquiv.isZNoetherian (RingEquiv.quotientBot R).symm
  · obtain ⟨b, hbI, hb0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have : Nontrivial R := ⟨⟨b, 0, hb0⟩⟩
    have hbZ : b ∈ Ring.zeroDivisors R :=
      Ring.nilradical_subset_zeroDivisors R (mem_nilradical.mpr (hI b hbI))
    have : IsNoetherianRing R :=
      Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors hb0 hbZ
    have : IsNoetherianRing (R ⧸ I) :=
      isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    exact Ring.IsZNoetherian.of_isNoetherianRing

/-- The quotient of a $Z$-Noetherian commutative ring $R$ by any ideal $I \le \mathrm{Nil}(R)$ is
$Z$-Noetherian. -/
theorem Ring.IsZNoetherian.quotient_of_le_nilradical {R : Type*} [CommRing R]
    [Ring.IsZNoetherian R] {I : Ideal R} (hI : I ≤ nilradical R) : Ring.IsZNoetherian (R ⧸ I) :=
  Ring.IsZNoetherian.quotient_of_isNil fun _ hx ↦ mem_nilradical.mp (hI hx)

/-- Over a Noetherian commutative ring $R$, every ideal $I$ contained in `Ring.zeroDivisors R` has
nonzero annihilator: $\mathrm{Ann}_R(I) \neq 0$. -/
theorem Ideal.annihilator_ne_bot_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : (I : Set R) ⊆ Ring.zeroDivisors R) :
    Module.annihilator R I ≠ ⊥ := by
  have hdisj : Disjoint (I : Set R) (nonZeroDivisors R) :=
    Set.disjoint_left.mpr fun _ hx ↦ Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.mp (hI hx)
  exact (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors hdisj).ne'

/-- Over a Noetherian commutative ring $R$, the colon ideal $(0 :_R I)$ of any ideal $I$ contained
in `Ring.zeroDivisors R` is nonzero. -/
theorem Ideal.bot_colon_ne_bot_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : (I : Set R) ⊆ Ring.zeroDivisors R) :
    (⊥ : Ideal R).colon (I : Set R) ≠ ⊥ := by
  rw [Submodule.bot_colon]
  exact Ideal.annihilator_ne_bot_of_subset_zeroDivisors hI

end QuotientsAndAnnihilators

section Characterizations

namespace Ring

variable {R : Type*} [CommRing R]

private theorem monotone_stabilizes_of_isZNoetherian (hZ : Ring.IsZNoetherian R)
    (f : ℕ →o Ideal R) (hf : ∀ n, (f n : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  classical
  have hsup_sub : (((⨆ n, f n : Ideal R) : Set R)) ⊆ Ring.zeroDivisors R := by
    rw [Submodule.coe_iSup_of_directed _ f.monotone.directed_le]
    exact Set.iUnion_subset hf
  obtain ⟨s, hs⟩ := hZ.fg_of_subset_zeroDivisors hsup_sub
  have hmem : ∀ x ∈ s, ∃ n, x ∈ f n := fun x hx ↦ by
    have hx_sup : x ∈ (⨆ n, f n : Ideal R) := hs ▸ Submodule.subset_span hx
    rwa [← SetLike.mem_coe, Submodule.coe_iSup_of_directed _ f.monotone.directed_le,
      Set.mem_iUnion] at hx_sup
  choose g hg using hmem
  let N : ℕ := s.attach.sup fun x ↦ g x.1 x.2
  have hle : (⨆ n, f n : Ideal R) ≤ f N := by
    rw [← hs, Ideal.span_le]
    intro x hx
    exact f.monotone (Finset.le_sup (f := fun y : {y // y ∈ s} ↦ g y.1 y.2)
      (Finset.mem_attach s ⟨x, hx⟩)) (hg x hx)
  exact ⟨N, fun n hn ↦ le_antisymm ((le_iSup f n).trans hle) (f.monotone hn)⟩

private theorem wellFoundedGT_iff_monotone_stabilizes_zeroDivisors :
    WellFoundedGT {I : Ideal R // (I : Set R) ⊆ Ring.zeroDivisors R} ↔
      ∀ f : ℕ →o Ideal R, (∀ n, (f n : Set R) ⊆ Ring.zeroDivisors R) →
        ∃ N, ∀ n ≥ N, f n = f N := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  refine ⟨fun hwf f hf ↦ ?_, fun hchain f' ↦ ?_⟩
  · let f' : ℕ →o {I : Ideal R // (I : Set R) ⊆ Ring.zeroDivisors R} :=
      { toFun := fun n ↦ ⟨f n, hf n⟩
        monotone' := fun _ _ hab ↦ f.monotone hab }
    obtain ⟨N, hN⟩ := hwf f'
    exact ⟨N, fun n hn ↦ (congrArg Subtype.val (hN n hn)).symm⟩
  · let f : ℕ →o Ideal R :=
      { toFun := fun n ↦ (f' n).1
        monotone' := fun _ _ hab ↦ f'.monotone hab }
    obtain ⟨N, hN⟩ := hchain f fun n ↦ (f' n).2
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn).symm⟩

private theorem isZNoetherian_of_wellFoundedGT
    (hwf : WellFoundedGT {I : Ideal R // (I : Set R) ⊆ Ring.zeroDivisors R}) :
    Ring.IsZNoetherian R where
  fg_of_subset_zeroDivisors {I} hI := by
    let α := {J : Ideal R // (J : Set R) ⊆ Ring.zeroDivisors R}
    have hbotZ : ((⊥ : Ideal R) : Set R) ⊆ Ring.zeroDivisors R :=
      Set.Subset.trans (by simp) hI
    obtain ⟨⟨J, hJZ⟩, ⟨hJI, hJfg⟩, hmax⟩ :=
      WellFounded.has_min hwf {K : α | K.1 ≤ I ∧ K.1.FG} ⟨⟨⊥, hbotZ⟩, bot_le, Submodule.fg_bot⟩
    suffices hEq : J = I from hEq ▸ hJfg
    refine hJI.antisymm ?_
    by_contra hnotle
    obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hsup_le : J ⊔ Ideal.span {x} ≤ I :=
      sup_le hJI ((Submodule.span_singleton_le_iff_mem x I).mpr hxI)
    have hsupZ : ((J ⊔ Ideal.span {x} : Ideal R) : Set R) ⊆ Ring.zeroDivisors R :=
      Set.Subset.trans hsup_le hI
    have hsup_fg : (J ⊔ Ideal.span {x}).FG := Submodule.FG.sup hJfg (Submodule.fg_span_singleton x)
    have hlt : J < J ⊔ Ideal.span {x} := lt_of_le_not_ge le_sup_left fun hge ↦
      hxJ (hge ((le_sup_right : Ideal.span {x} ≤ J ⊔ Ideal.span {x})
        (Ideal.mem_span_singleton_self x)))
    exact hmax ⟨J ⊔ Ideal.span {x}, hsupZ⟩ ⟨hsup_le, hsup_fg⟩ hlt

/-- A commutative ring $R$ is $Z$-Noetherian if and only if strict inclusion is well-founded on the
poset of ideals contained in `Ring.zeroDivisors R`. -/
theorem isZNoetherian_iff_wellFoundedGT :
    Ring.IsZNoetherian R ↔ WellFoundedGT {I : Ideal R // (I : Set R) ⊆ Ring.zeroDivisors R} :=
  ⟨fun hZ ↦ wellFoundedGT_iff_monotone_stabilizes_zeroDivisors.mpr
    (monotone_stabilizes_of_isZNoetherian hZ), isZNoetherian_of_wellFoundedGT⟩

/-- A commutative ring $R$ is $Z$-Noetherian if and only if every ascending chain of ideals
contained in `Ring.zeroDivisors R` stabilizes. -/
theorem isZNoetherian_iff_monotone_stabilizes :
    Ring.IsZNoetherian R ↔
      ∀ f : ℕ →o Ideal R, (∀ n, (f n : Set R) ⊆ Ring.zeroDivisors R) →
        ∃ N, ∀ n ≥ N, f n = f N :=
  isZNoetherian_iff_wellFoundedGT.trans wellFoundedGT_iff_monotone_stabilizes_zeroDivisors

/-- A commutative ring $R$ is $Z$-Noetherian if and only if every nonempty family of ideals
contained in `Ring.zeroDivisors R` possesses a maximal element under inclusion. -/
theorem isZNoetherian_iff_set_has_maximal :
    Ring.IsZNoetherian R ↔
      ∀ ℱ : Set (Ideal R), ℱ.Nonempty → (∀ I ∈ ℱ, (I : Set R) ⊆ Ring.zeroDivisors R) →
        ∃ M, Maximal (· ∈ ℱ) M := by
  rw [isZNoetherian_iff_wellFoundedGT]
  refine ⟨fun hwf ℱ hne hsub ↦ ?_, fun hmax ↦ ?_⟩
  · obtain ⟨I₀, hI₀⟩ := hne
    obtain ⟨M', hM'⟩ := @exists_maximal_of_wellFoundedGT
      {I : Ideal R // (I : Set R) ⊆ Ring.zeroDivisors R} _ hwf (fun J ↦ J.1 ∈ ℱ)
      ⟨⟨I₀, hsub I₀ hI₀⟩, hI₀⟩
    exact ⟨M'.1, hM'.1, fun K hK hMK ↦ hM'.2 (y := ⟨K, hsub K hK⟩) hK hMK⟩
  · rw [WellFoundedGT, WellFounded.wellFounded_iff_has_min]
    intro S hS
    obtain ⟨M, hM⟩ := hmax (Subtype.val '' S) (hS.image Subtype.val)
      (by rintro _ ⟨J, -, rfl⟩; exact J.2)
    obtain ⟨M', hM'S, rfl⟩ := hM.prop
    exact ⟨M', hM'S, fun J hJS hlt ↦ hM.not_gt ⟨J, hJS, rfl⟩ hlt⟩

variable (R) in
/-- Four-way equivalence for a commutative ring $R$: (1) $R$ is $Z$-Noetherian; (2) every ideal
contained in $Z(R)$ is finitely generated; (3) every ascending chain of ideals contained in $Z(R)$
stabilizes; (4) every nonempty set of ideals contained in $Z(R)$ has a maximal element. -/
theorem isZNoetherian_tfae :
    List.TFAE
      [Ring.IsZNoetherian R,
       ∀ I : Ideal R, (I : Set R) ⊆ Ring.zeroDivisors R → I.FG,
       ∀ f : ℕ →o Ideal R, (∀ n, (f n : Set R) ⊆ Ring.zeroDivisors R) → ∃ N, ∀ n ≥ N, f n = f N,
       ∀ ℱ : Set (Ideal R), ℱ.Nonempty → (∀ I ∈ ℱ, (I : Set R) ⊆ Ring.zeroDivisors R) →
         ∃ M, Maximal (· ∈ ℱ) M] := by
  tfae_have 1 ↔ 2 := isZNoetherian_def
  tfae_have 1 ↔ 3 := isZNoetherian_iff_monotone_stabilizes
  tfae_have 1 ↔ 4 := isZNoetherian_iff_set_has_maximal
  tfae_finish

end Ring

end Characterizations

end Papers.«arxiv_2610_16178»
