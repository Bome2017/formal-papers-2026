module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ambar Dubey, Tushar Singh, Shiv Datt Kumar,
"On Z-Noetherian Rings", arXiv:2610.16178v1, https://arxiv.org/abs/2610.16178. Original paper
copyright (c) 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.RingTheory.Valuation.LexFunctionField
public import Papers.arxiv_2610_16178.Defs

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Noetherian.OfPrime

/-!
# ZD-Rings and the Cohen-Type Characterization of $Z$-Noetherian Rings

This module formalizes quotient zero-divisor loci $Z_R(R/I)$, ZD-rings (following E. G. Evans),
and the Cohen-type prime-ideal characterization of $Z$-Noetherian rings from Ambar Dubey, Tushar
Singh, and Shiv Datt Kumar, *On $Z$-Noetherian Rings* (`arXiv:2610.16178v1`).

For an ideal $I$ of a commutative semiring $R$, `Ideal.zeroDivisorsMod I` models the set
$Z_R(R/I) = \{r \in R \mid \exists a \in R \setminus I,\; r a \in I\}$ of zero divisors on $R/I$,
and `Ring.IsZDRing R` expresses that every `I.zeroDivisorsMod` is a finite union of prime ideals of
$R$. We establish canonical `Ring.IsZDRing` instances for Noetherian commutative rings,
(pre-)valuation rings, and binary products of ZD-rings.

We then formalize the unconditional forward implication of Theorem 2.12 (Cohen-type criterion),
construct the product ring $V \times \mathbb{Q}$ (`Ring.CohenZDCounterexample`, where $V$ is the
valuation subring `Ring.LexValSubringRat` of the lexicographic monomial valuation on
$\mathbb{Q}(X, Y)$) showing that the converse requires a zero-divisor closure hypothesis on
$Z_R(R/I)$, prove the sharp repaired equivalence
`Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing` via Zorn's lemma, prime avoidance, and Oka's
lemma, and verify its hypotheses on the non-Noetherian valuation ring `Ring.LexValSubringRat`, the
local ring `ZMod 4` (where the maximal ideal coincides with $Z(R)$), and the product ring
`ZMod 2 × ZMod 3` (where $Z(R)$ is not an ideal).

## Main declarations

* `Ideal.zeroDivisorsMod`, `Ideal.zeroDivisorsMod_def`, `Ideal.mem_zeroDivisorsMod_iff`,
  `Ideal.zeroDivisorsMod_top`, `Ideal.zeroDivisorsMod_bot`,
  `Ideal.subset_zeroDivisorsMod_of_ne_top`, `Ideal.mem_zeroDivisorsMod_iff_quotient`,
  `Ideal.zeroDivisorsMod_prod`: the set $Z_R(R/I)$ of zero divisors modulo $I$ and its basic and
  product identities.
* `Ring.IsZDRing`, `Ring.isZDRing_def`, `Ring.isZDRing_iff`, `RingEquiv.isZDRing`,
  `RingEquiv.isZDRing_iff`: ZD-rings and invariance under ring equivalences.
* `Ring.IsZDRing.of_isNoetherianRing`, `Ring.IsZDRing.of_preValuationRing`,
  `Ring.IsZDRing.of_valuationRing`, `Ring.IsZDRing.prod`: canonical `Ring.IsZDRing` constructors and
  instances for Noetherian rings, valuation rings, and direct products.
* `Ring.IsZNoetherian.fg_of_isPrime_of_subset_zeroDivisors`: unconditional forward implication for
  prime ideals contained in $Z(R)$.
* `Ring.LexValSubringRat`, `Ring.CohenZDCounterexample`,
  `Ring.not_isNoetherianRing_lexValSubringRat`, `Ring.isZDRing_cohenZDCounterexample`,
  `Ring.forall_isPrime_fg_cohenZDCounterexample`, `Ring.not_isZNoetherian_cohenZDCounterexample`,
  `Ring.exists_isZDRing_forall_isPrime_fg_and_not_isZNoetherian`: counterexample demonstrating that
  a ZD-ring whose prime ideals contained in $Z(R)$ are all finitely generated need not be
  $Z$-Noetherian without closure of $Z(R)$ under $I \mapsto Z_R(R/I)$.
* `Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`: Cohen-type equivalence for ZD-rings under
  the condition $I \subseteq Z(R) \implies Z_R(R/I) \subseteq Z(R)$.
* `Ring.lexValSubringRat_zdring_cohen_witness`, `Ring.zmod_four_zdring_cohen_witness`,
  `Ring.zmod2_prod_zmod3_zdring_cohen_witness`: intended-domain witnesses verifying the hypotheses
  of `Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing` on a non-Noetherian valuation ring, on
  a local ring whose maximal ideal equals $Z(R)$, and on a ring whose zero divisors do not form an
  ideal.
* `Ring.zdring_proof_step_annihilator_mem_ideal_witness`: witness on `ZMod 4` showing that for a
  prime ideal $P \subseteq Z(R)$ and $p \in P$, every nonzero annihilator $r$ of $p$ in $R$ may lie
  inside $P$ (so $P \subseteq Z_R(R/P)$ is witnessed instead by $1 \notin P$).

## Source correspondence

* Definition 2.11 (`Z-Noetherian_Ring.tex`, lines 191–193): `Ideal.zeroDivisorsMod`,
  `Ideal.zeroDivisorsMod_def`, `Ideal.mem_zeroDivisorsMod_iff`, `Ideal.zeroDivisorsMod_top`,
  `Ideal.zeroDivisorsMod_bot`, `Ideal.subset_zeroDivisorsMod_of_ne_top`,
  `Ideal.mem_zeroDivisorsMod_iff_quotient`, `Ideal.zeroDivisorsMod_prod`, `Ring.IsZDRing`,
  `Ring.isZDRing_def`, `Ring.isZDRing_iff`, `RingEquiv.isZDRing`, `RingEquiv.isZDRing_iff`,
  `Ring.IsZDRing.of_isNoetherianRing`, `Ring.IsZDRing.of_preValuationRing`,
  `Ring.IsZDRing.of_valuationRing`, `Ring.IsZDRing.prod`.
* Theorem 2.12 (`Z-Noetherian_Ring.tex`, lines 197–206):
  `Ring.IsZNoetherian.fg_of_isPrime_of_subset_zeroDivisors`, `Ring.LexValSubringRat`,
  `Ring.CohenZDCounterexample`, `Ring.not_isNoetherianRing_lexValSubringRat`,
  `Ring.isZDRing_cohenZDCounterexample`, `Ring.forall_isPrime_fg_cohenZDCounterexample`,
  `Ring.not_isZNoetherian_cohenZDCounterexample`,
  `Ring.exists_isZDRing_forall_isPrime_fg_and_not_isZNoetherian`,
  `Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`,
  `Ring.lexValSubringRat_zdring_cohen_witness`, `Ring.zmod_four_zdring_cohen_witness`,
  `Ring.zmod2_prod_zmod3_zdring_cohen_witness`,
  `Ring.zdring_proof_step_annihilator_mem_ideal_witness`.

## Formalization notes

* Statement discrepancy in Theorem 2.12 (`Z-Noetherian_Ring.tex`, lines 197–206,
  `arXiv:2610.16178v1`): the converse direction of Theorem 2.12 asserts that any ZD-ring $R$ in
  which every prime ideal $P \subseteq Z(R)$ is finitely generated must be $Z$-Noetherian. In line
  205 of the proof, a maximal non-finitely-generated ideal $I \subseteq Z(R)$ is embedded by prime
  avoidance into one of the prime ideals $P_i$ covering $Z_R(R/I)$; however, $Z_R(R/I)$ need not be
  contained in $Z(R)$ even when $I \subseteq Z(R)$. For $R = V \times \mathbb{Q}$
  (`Ring.CohenZDCounterexample`), where $V$ is the non-Noetherian rank-$2$ valuation subring
  `Ring.LexValSubringRat` of $\mathbb{Q}(X, Y)$, $R$ is a ZD-ring whose only prime ideals contained
  in $Z(R)$ are the principal ideals $V \times \{0\} = \langle (1, 0) \rangle$ and
  $\{0\} \times \mathbb{Q} = \langle (0, 1) \rangle$, yet $J \times \{0\} \subseteq Z(R)$ is not
  finitely generated for any non-finitely-generated ideal $J$ of $V$. Imposing the sufficient
  closure condition $I \subseteq Z(R) \implies Z_R(R/I) \subseteq Z(R)$
  (`Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`) ensures $P_i \subseteq Z(R)$ and
  $(I :_R a) \subseteq Z_R(R/I) \subseteq Z(R)$ for $a \in P_i \setminus I$, yielding the full
  equivalence via Oka's lemma.
* Proof-step note in Theorem 2.12 (`Z-Noetherian_Ring.tex`, line 204, `arXiv:2610.16178v1`): to
  verify the intermediate inclusion $P \subseteq Z_R(R/P)$ for a proper ideal $P \subseteq Z(R)$
  and $p \in P$, line 204 selects $r \in R \setminus \{0\}$ with $p r = 0$ and treats both
  $r \in P$ ($r + P = 0$) and $r \notin P$ as witnessing $p \in Z_R(R/P)$. Because the definition
  of $Z_R(R/P)$ requires a witness $a \in R \setminus P$, the case $r \in P$ does not directly
  witness membership, and on $R = \mathbb{Z}/4\mathbb{Z}$ with $P = \langle \overline{2} \rangle$
  and $p = \overline{2}$ (`Ring.zdring_proof_step_annihilator_mem_ideal_witness`), every nonzero $r$
  satisfying $p r = 0$ belongs to $P$. The inclusion $P \subseteq Z_R(R/P)$ holds unconditionally
  for every proper ideal $P \neq R$ via the unit coset witness $a = 1 \notin P$
  (`Ideal.subset_zeroDivisorsMod_of_ne_top`).
-/

public section

namespace Papers.«arxiv_2610_16178»

section ZeroDivisorsMod

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- For an ideal $I$ of a commutative semiring $R$, the set of zero divisors modulo $I$,
$Z_R(R/I) = \{r \in R \mid \exists a \in R \setminus I,\; r a \in I\}$. -/
@[expose] def zeroDivisorsMod (I : Ideal R) : Set R :=
  {r : R | ∃ a : R, a ∉ I ∧ r * a ∈ I}

/-- Definitional unfolding of `Ideal.zeroDivisorsMod`. -/
theorem zeroDivisorsMod_def (I : Ideal R) :
    zeroDivisorsMod I = {r : R | ∃ a : R, a ∉ I ∧ r * a ∈ I} :=
  rfl

/-- Membership characterization for `Ideal.zeroDivisorsMod`. -/
@[simp, grind =]
theorem mem_zeroDivisorsMod_iff {I : Ideal R} {r : R} :
    r ∈ zeroDivisorsMod I ↔ ∃ a : R, a ∉ I ∧ r * a ∈ I :=
  Iff.rfl

/-- Modulo the unit ideal $\top$, there are no zero divisors: $Z_R(R/\top) = \emptyset$. -/
@[simp]
theorem zeroDivisorsMod_top : zeroDivisorsMod (⊤ : Ideal R) = ∅ := by
  ext r
  simp

/-- Modulo the zero ideal $\bot$, `Ideal.zeroDivisorsMod` recovers `Ring.zeroDivisors R`. -/
@[simp]
theorem zeroDivisorsMod_bot : zeroDivisorsMod (⊥ : Ideal R) = Ring.zeroDivisors R := by
  ext r
  simp

/-- Every proper ideal $I \neq \top$ of a commutative semiring $R$ is contained in
`I.zeroDivisorsMod`, witnessed by $1 \notin I$. -/
theorem subset_zeroDivisorsMod_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    (I : Set R) ⊆ zeroDivisorsMod I := fun r hr ↦
  mem_zeroDivisorsMod_iff.mpr ⟨1, fun h1 ↦ hI ((Ideal.eq_top_iff_one I).mpr h1), by simpa using hr⟩

/-- In a product of commutative semirings $A \times B$, the zero divisors modulo a product ideal
$I_1 \times I_2$ satisfy
$Z_{A \times B}((A \times B)/(I_1 \times I_2)) = (Z_A(A/I_1) \times B) \cup (A \times Z_B(B/I_2))$.
-/
theorem zeroDivisorsMod_prod {A B : Type*} [CommSemiring A] [CommSemiring B]
    (I₁ : Ideal A) (I₂ : Ideal B) :
    zeroDivisorsMod (Ideal.prod I₁ I₂) =
      zeroDivisorsMod I₁ ×ˢ (Set.univ : Set B) ∪ (Set.univ : Set A) ×ˢ zeroDivisorsMod I₂ := by
  ext ⟨x, y⟩
  simp only [mem_zeroDivisorsMod_iff, Prod.exists, _root_.Ideal.mem_prod, not_and_or,
    Prod.mk_mul_mk, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha | hb, hxa, hyb⟩
    · exact Or.inl ⟨a, ha, hxa⟩
    · exact Or.inr ⟨b, hb, hyb⟩
  · rintro (⟨a, ha, hxa⟩ | ⟨b, hb, hyb⟩)
    · exact ⟨a, 0, Or.inl ha, hxa, by simp⟩
    · exact ⟨0, b, Or.inr hb, by simp, hyb⟩

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, an element $r \in R$ lies in `I.zeroDivisorsMod` if and only if it
annihilates a nonzero coset in the quotient $R \mathbin{/\!\!/} I$. -/
theorem mem_zeroDivisorsMod_iff_quotient {I : Ideal R} {r : R} :
    r ∈ zeroDivisorsMod I ↔ ∃ x : R ⧸ I, x ≠ 0 ∧ r • x = 0 := by
  rw [mem_zeroDivisorsMod_iff]
  refine ⟨fun ⟨a, ha, hra⟩ ↦ ⟨Ideal.Quotient.mk I a, ?_, ?_⟩, fun ⟨x, hx0, hrx⟩ ↦ ?_⟩
  · rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · change Ideal.Quotient.mk I (r * a) = 0
    rwa [Ideal.Quotient.eq_zero_iff_mem]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨a, ?_, ?_⟩
    · rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hx0
    · change Ideal.Quotient.mk I (r * a) = 0 at hrx
      rwa [Ideal.Quotient.eq_zero_iff_mem] at hrx

end CommRing

end Ideal

end ZeroDivisorsMod

section ZDRing

namespace Ring

/-- A commutative semiring $R$ is a *ZD-ring* if for every ideal $I$ of $R$, the set
`I.zeroDivisorsMod` ($Z_R(R/I)$) is a finite union of prime ideals of $R$. -/
class IsZDRing (R : Type*) [CommSemiring R] : Prop where
  /-- Every `I.zeroDivisorsMod` is a finite union of prime ideals of $R$. -/
  exists_finset_isPrime_zeroDivisorsMod :
    ∀ I : Ideal R, ∃ s : Finset (Ideal R),
      (∀ P ∈ s, P.IsPrime) ∧ Ideal.zeroDivisorsMod I = ⋃ P ∈ s, (P : Set R)

/-- Unfolding equivalence characterizing `Ring.IsZDRing R`. -/
@[grind =]
theorem isZDRing_iff {R : Type*} [CommSemiring R] :
    Ring.IsZDRing R ↔
      ∀ I : Ideal R, ∃ s : Finset (Ideal R),
        (∀ P ∈ s, P.IsPrime) ∧ Ideal.zeroDivisorsMod I = ⋃ P ∈ s, (P : Set R) :=
  ⟨fun h ↦ h.exists_finset_isPrime_zeroDivisorsMod, fun h ↦ ⟨h⟩⟩

/-- Definitional characterization of `Ring.IsZDRing R`. -/
theorem isZDRing_def {R : Type*} [CommSemiring R] :
    Ring.IsZDRing R ↔
      ∀ I : Ideal R, ∃ s : Finset (Ideal R),
        (∀ P ∈ s, P.IsPrime) ∧ Ideal.zeroDivisorsMod I = ⋃ P ∈ s, (P : Set R) :=
  isZDRing_iff

end Ring

namespace RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private theorem mem_zeroDivisorsMod_comap_iff (e : R ≃+* S) (J : Ideal S) (y : S) :
    e.symm y ∈ Ideal.zeroDivisorsMod (J.comap (e : R →+* S)) ↔ y ∈ Ideal.zeroDivisorsMod J := by
  simp only [Ideal.mem_zeroDivisorsMod_iff, Ideal.mem_comap, RingHom.coe_coe]
  refine ⟨fun ⟨a, ha, hya⟩ ↦ ⟨e a, ha, ?_⟩, fun ⟨b, hb, hyb⟩ ↦ ⟨e.symm b, ?_, ?_⟩⟩
  · simpa [map_mul] using hya
  · simpa using hb
  · simpa [map_mul] using hyb

/-- Transfer `Ring.IsZDRing` along a ring equivalence $R \simeq_{+\ast} S$. -/
theorem isZDRing [Ring.IsZDRing R] (e : R ≃+* S) : Ring.IsZDRing S where
  exists_finset_isPrime_zeroDivisorsMod J := by
    classical
    obtain ⟨s, hsP, hsU⟩ :=
      Ring.IsZDRing.exists_finset_isPrime_zeroDivisorsMod (J.comap (e : R →+* S))
    refine ⟨s.image (Ideal.map (e : R →+* S)), ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨P, hPs, rfl⟩
      have : P.IsPrime := hsP P hPs
      exact Ideal.map_isPrime_of_equiv e
    · ext y
      rw [← mem_zeroDivisorsMod_comap_iff e J y, hsU]
      simp only [Set.mem_iUnion, Finset.mem_image, SetLike.mem_coe]
      refine ⟨fun ⟨P, hPs, hyP⟩ ↦ ⟨P.map (e : R →+* S), ⟨P, hPs, rfl⟩, ?_⟩, ?_⟩
      · have hy := Ideal.mem_map_of_mem (e : R →+* S) hyP
        simpa using hy
      · rintro ⟨_, ⟨P, hPs, rfl⟩, hy⟩
        rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective] at hy
        rcases hy with ⟨x, hxP, rfl⟩
        exact ⟨P, hPs, by simpa using hxP⟩

/-- Ring equivalences preserve and reflect `Ring.IsZDRing`. -/
theorem isZDRing_iff (e : R ≃+* S) : Ring.IsZDRing R ↔ Ring.IsZDRing S :=
  ⟨fun _ ↦ RingEquiv.isZDRing e, fun _ ↦ RingEquiv.isZDRing e.symm⟩

end RingEquiv

namespace Ring

/-- Every Noetherian commutative ring is a ZD-ring, since the set of zero divisors on
$R \mathbin{/\!\!/} I$ is the union of the finitely many associated primes of
$R \mathbin{/\!\!/} I$. -/
theorem IsZDRing.of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] :
    Ring.IsZDRing R where
  exists_finset_isPrime_zeroDivisorsMod I := by
    have hfin : (associatedPrimes R (R ⧸ I)).Finite := associatedPrimes.finite R (R ⧸ I)
    refine ⟨hfin.toFinset, fun P hP ↦ (hfin.mem_toFinset.mp hP).isPrime, ?_⟩
    have hquot : Ideal.zeroDivisorsMod I = {r : R | ∃ x : R ⧸ I, x ≠ 0 ∧ r • x = 0} :=
      Set.ext fun _ ↦ Ideal.mem_zeroDivisorsMod_iff_quotient
    rw [hquot, ← biUnion_associatedPrimes_eq_zero_divisors R (R ⧸ I)]
    ext r
    simp

/-- Instance witnessing that every Noetherian commutative ring is a ZD-ring. -/
instance instIsZDRingOfIsNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] :
    Ring.IsZDRing R :=
  IsZDRing.of_isNoetherianRing

private def primeZeroDivisorsModOfPreValuationRing {R : Type*} [CommSemiring R]
    [PreValuationRing R] {I : Ideal R} (hI : I ≠ ⊤) : Ideal R where
  carrier := Ideal.zeroDivisorsMod I
  zero_mem' := ⟨1, fun h1 ↦ hI ((Ideal.eq_top_iff_one I).mpr h1), by simp⟩
  add_mem' {r₁ r₂} hr₁ hr₂ := by
    obtain ⟨a₁, ha₁, hra₁⟩ := hr₁
    obtain ⟨a₂, ha₂, hra₂⟩ := hr₂
    rcases ValuationRing.dvd_total a₁ a₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨a₁ * c, ha₂, ?_⟩
      have hmul : (r₁ + r₂) * (a₁ * c) = c * (r₁ * a₁) + r₂ * (a₁ * c) := by ring
      rw [hmul]
      exact I.add_mem (I.mul_mem_left c hra₁) hra₂
    · refine ⟨a₂ * c, ha₁, ?_⟩
      have hmul : (r₁ + r₂) * (a₂ * c) = r₁ * (a₂ * c) + c * (r₂ * a₂) := by ring
      rw [hmul]
      exact I.add_mem hra₁ (I.mul_mem_left c hra₂)
  smul_mem' c {r} hr := by
    obtain ⟨a, ha, hra⟩ := hr
    refine ⟨a, ha, ?_⟩
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hra

private theorem isPrime_primeZeroDivisorsModOfPreValuationRing {R : Type*} [CommSemiring R]
    [PreValuationRing R] {I : Ideal R} (hI : I ≠ ⊤) :
    (primeZeroDivisorsModOfPreValuationRing hI).IsPrime where
  ne_top' htop := by
    have h1 : (1 : R) ∈ primeZeroDivisorsModOfPreValuationRing hI := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, h1a⟩ := h1
    exact ha (by simpa using h1a)
  mem_or_mem' {u v} huv := by
    by_cases hu : u ∈ primeZeroDivisorsModOfPreValuationRing hI
    · exact Or.inl hu
    · refine Or.inr ?_
      obtain ⟨a, ha, huva⟩ := huv
      refine ⟨a, ha, ?_⟩
      by_contra hva
      exact hu ⟨v * a, hva, by rwa [← mul_assoc]⟩

/-- Every commutative pre-valuation semiring is a ZD-ring: for any proper ideal $I$, the set
`I.zeroDivisorsMod` is itself a prime ideal. -/
theorem IsZDRing.of_preValuationRing {R : Type*} [CommSemiring R] [PreValuationRing R] :
    Ring.IsZDRing R where
  exists_finset_isPrime_zeroDivisorsMod I := by
    by_cases hI : I = ⊤
    · subst hI
      exact ⟨∅, by simp, by simp⟩
    · let P := primeZeroDivisorsModOfPreValuationRing hI
      refine ⟨{P}, ?_, ?_⟩
      · simp [P, isPrime_primeZeroDivisorsModOfPreValuationRing hI]
      · ext r
        simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, SetLike.mem_coe]
        rfl

/-- Instance witnessing that every commutative pre-valuation semiring (in particular, every
valuation ring) is a ZD-ring. -/
instance instIsZDRingOfPreValuationRing {R : Type*} [CommSemiring R] [PreValuationRing R] :
    Ring.IsZDRing R :=
  IsZDRing.of_preValuationRing

/-- Every valuation ring is a ZD-ring. -/
theorem IsZDRing.of_valuationRing {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] :
    Ring.IsZDRing R :=
  IsZDRing.of_preValuationRing

/-- The product of two ZD-rings is a ZD-ring. -/
theorem IsZDRing.prod {A B : Type*} [CommSemiring A] [CommSemiring B] [Ring.IsZDRing A]
    [Ring.IsZDRing B] : Ring.IsZDRing (A × B) where
  exists_finset_isPrime_zeroDivisorsMod I := by
    classical
    let I₁ : Ideal A := I.map (RingHom.fst A B)
    let I₂ : Ideal B := I.map (RingHom.snd A B)
    obtain ⟨s₁, hs₁P, hs₁U⟩ := Ring.IsZDRing.exists_finset_isPrime_zeroDivisorsMod I₁
    obtain ⟨s₂, hs₂P, hs₂U⟩ := Ring.IsZDRing.exists_finset_isPrime_zeroDivisorsMod I₂
    refine ⟨s₁.image (fun P ↦ Ideal.prod P (⊤ : Ideal B)) ∪
        s₂.image (fun Q ↦ Ideal.prod (⊤ : Ideal A) Q), ?_, ?_⟩
    · intro K hK
      rcases Finset.mem_union.mp hK with hK₁ | hK₂
      · rcases Finset.mem_image.mp hK₁ with ⟨P, hPs₁, rfl⟩
        have : P.IsPrime := hs₁P P hPs₁
        exact Ideal.isPrime_ideal_prod_top
      · rcases Finset.mem_image.mp hK₂ with ⟨Q, hQs₂, rfl⟩
        have : Q.IsPrime := hs₂P Q hQs₂
        exact Ideal.isPrime_ideal_prod_top'
    · rw [Ideal.ideal_prod_eq I, Ideal.zeroDivisorsMod_prod, hs₁U, hs₂U]
      ext ⟨x, y⟩
      simp only [Set.mem_union, Set.mem_prod, Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ,
        and_true, true_and, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (⟨P, hPs₁, hxP⟩ | ⟨Q, hQs₂, hyQ⟩)
        · exact ⟨P.prod ⊤, Or.inl ⟨P, hPs₁, rfl⟩, hxP, trivial⟩
        · exact ⟨(⊤ : Ideal A).prod Q, Or.inr ⟨Q, hQs₂, rfl⟩, trivial, hyQ⟩
      · rintro ⟨_, (⟨P, hPs₁, rfl⟩ | ⟨Q, hQs₂, rfl⟩), hxy⟩
        · exact Or.inl ⟨P, hPs₁, hxy.1⟩
        · exact Or.inr ⟨Q, hQs₂, hxy.2⟩

/-- Instance witnessing that the direct product of two ZD-rings is a ZD-ring. -/
instance instIsZDRingProd {A B : Type*} [CommSemiring A] [CommSemiring B] [Ring.IsZDRing A]
    [Ring.IsZDRing B] : Ring.IsZDRing (A × B) :=
  IsZDRing.prod

end Ring

end ZDRing

section CohenTypeTheorem

namespace Ring

/-- Over a $Z$-Noetherian commutative semiring $R$, every prime ideal $P \in \mathrm{Spec}(R)$ whose
carrier is contained in `Ring.zeroDivisors R` is finitely generated. -/
theorem IsZNoetherian.fg_of_isPrime_of_subset_zeroDivisors {R : Type*} [CommSemiring R]
    [Ring.IsZNoetherian R] (P : PrimeSpectrum R)
    (hPZ : (P.asIdeal : Set R) ⊆ Ring.zeroDivisors R) : P.asIdeal.FG :=
  Ring.IsZNoetherian.fg_of_subset_zeroDivisors hPZ

/-- The valuation subring of $\mathbb{Q}(X, Y)$ with respect to the rank-$2$ lexicographic monomial
valuation `mvLexValuation ℚ`. -/
abbrev LexValSubringRat : Type :=
  (mvLexValuation ℚ).valuationSubring

/-- The product ring $V \times \mathbb{Q}$, where $V$ is `Ring.LexValSubringRat`. This is a ZD-ring
in which every prime ideal contained in $Z(R)$ is finitely generated, yet $R$ is not
$Z$-Noetherian. -/
abbrev CohenZDCounterexample : Type :=
  LexValSubringRat × ℚ

private noncomputable def lexChainElem (n : ℕ) : LexValSubringRat :=
  ⟨algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (0 : Fin 2)) *
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2)) ^ (-(n : ℤ)), by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_zpow₀, mvLexValuation_X_zero,
      mvLexValuation_X_one, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    have heq : toLex (-1, (0 : ℤ)) + (-(n : ℤ)) • (toLex (0, (-1 : ℤ)) : Lex (ℤ × ℤ)) =
        toLex (-1, (n : ℤ)) := by
      apply ofLex.injective
      change (-1, (0 : ℤ)) + (-(n : ℤ)) • (0, (-1 : ℤ)) = (-1, (n : ℤ))
      ext <;> simp
    change _ ≤ toLex (0, 0)
    rw [heq, Prod.Lex.toLex_le_toLex]
    exact Or.inl (by omega)⟩

private theorem mvLexValuation_lexChainElem (n : ℕ) :
    mvLexValuation ℚ (lexChainElem n : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      WithZero.exp (toLex (-1, (n : ℤ))) := by
  change mvLexValuation ℚ
      (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (0 : Fin 2)) *
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2)) ^ (-(n : ℤ))) =
    WithZero.exp (toLex (-1, (n : ℤ)))
  rw [map_mul, map_zpow₀, mvLexValuation_X_zero, mvLexValuation_X_one, ← WithZero.exp_zsmul,
    ← WithZero.exp_add]
  congr 1
  apply ofLex.injective
  change (-1, (0 : ℤ)) + (-(n : ℤ)) • (0, (-1 : ℤ)) = (-1, (n : ℤ))
  ext <;> simp

private noncomputable def lexYOne : LexValSubringRat :=
  ⟨algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2)), by
    rw [Valuation.mem_valuationSubring_iff, mvLexValuation_X_one, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    change toLex (0, -1) ≤ toLex (0, 0)
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨rfl, by omega⟩⟩

private theorem lexChainElem_succ_mul_lexYOne (n : ℕ) :
    lexChainElem (n + 1) * lexYOne = lexChainElem n := by
  ext
  let x₀ : FractionRing (MvPolynomial (Fin 2) ℚ) :=
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (0 : Fin 2))
  let x₁ : FractionRing (MvPolynomial (Fin 2) ℚ) :=
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X (1 : Fin 2))
  have hx₁ : x₁ ≠ 0 := by
    intro h0
    have hv : mvLexValuation ℚ x₁ = WithZero.exp (toLex (0, -1)) := mvLexValuation_X_one ℚ
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  change x₀ * x₁ ^ (-((n + 1 : ℕ) : ℤ)) * x₁ = x₀ * x₁ ^ (-(n : ℤ))
  rw [mul_assoc, ← zpow_add_one₀ hx₁]
  congr 2
  push_cast
  ring

/-- The rank-$2$ lexicographic valuation subring `Ring.LexValSubringRat` of $\mathbb{Q}(X, Y)$ is
not Noetherian, witnessed by the strictly ascending chain of principal ideals
$\langle X_0 X_1^{-n} \rangle$. -/
theorem not_isNoetherianRing_lexValSubringRat : ¬ IsNoetherianRing LexValSubringRat := by
  intro hN
  have hstep : ∀ n : ℕ, Ideal.span {lexChainElem n} ≤ Ideal.span {lexChainElem (n + 1)} := by
    intro n
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨lexYOne, (lexChainElem_succ_mul_lexYOne n).symm⟩
  let f : ℕ →o Ideal LexValSubringRat :=
    { toFun := fun n ↦ Ideal.span {lexChainElem n}
      monotone' := monotone_nat_of_le_succ hstep }
  obtain ⟨N, hN_stab⟩ := monotone_stabilizes_iff_noetherian.mpr hN f
  have hmem : lexChainElem (N + 1) ∈ Ideal.span {lexChainElem N} := by
    have heq : f N = f (N + 1) := hN_stab (N + 1) (Nat.le_succ N)
    change Ideal.span {lexChainElem N} = Ideal.span {lexChainElem (N + 1)} at heq
    rw [heq]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  have hval := congrArg
    (fun z : LexValSubringRat ↦ mvLexValuation ℚ (z : FractionRing (MvPolynomial (Fin 2) ℚ))) hr
  rw [MulMemClass.coe_mul, map_mul, mvLexValuation_lexChainElem,
    mvLexValuation_lexChainElem] at hval
  have hr_le : mvLexValuation ℚ (r : FractionRing (MvPolynomial (Fin 2) ℚ)) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).mp r.2
  have hle : WithZero.exp (toLex (-1, (N + 1 : ℤ))) ≤ WithZero.exp (toLex (-1, (N : ℤ))) := by
    calc WithZero.exp (toLex (-1, (N + 1 : ℤ)))
        = WithZero.exp (toLex (-1, (N : ℤ))) *
            mvLexValuation ℚ (r : FractionRing (MvPolynomial (Fin 2) ℚ)) := hval
      _ ≤ WithZero.exp (toLex (-1, (N : ℤ))) * 1 := mul_le_mul_right hr_le _
      _ = WithZero.exp (toLex (-1, (N : ℤ))) := mul_one _
  rw [WithZero.exp_le_exp, Prod.Lex.toLex_le_toLex] at hle
  omega

/-- `Ring.CohenZDCounterexample` ($V \times \mathbb{Q}$) is a ZD-ring. -/
theorem isZDRing_cohenZDCounterexample : Ring.IsZDRing CohenZDCounterexample :=
  inferInstance

/-- Every prime ideal $P$ of `Ring.CohenZDCounterexample` whose carrier is contained in
`Ring.zeroDivisors Ring.CohenZDCounterexample` is finitely generated (in fact principal, equal to
either $\langle (0, 1) \rangle$ or $\langle (1, 0) \rangle$). -/
theorem forall_isPrime_fg_cohenZDCounterexample :
    ∀ P : Ideal CohenZDCounterexample,
      P.IsPrime → (P : Set CohenZDCounterexample) ⊆ Ring.zeroDivisors CohenZDCounterexample →
        P.FG := by
  intro P hP hPZ
  rcases (Ideal.ideal_prod_prime P).mp hP with ⟨p, _, rfl⟩ | ⟨q, hq, rfl⟩
  · have hp_bot : p = ⊥ := by
      refine (Submodule.eq_bot_iff p).mpr fun v hv ↦ ?_
      have hv1 : ((v, (1 : ℚ)) : CohenZDCounterexample) ∈ Ideal.prod p (⊤ : Ideal ℚ) :=
        ⟨hv, trivial⟩
      obtain ⟨⟨w, s⟩, hws0, hmul⟩ := Ring.mem_zeroDivisors_iff.mp (hPZ hv1)
      have hs0 : s = 0 := by simpa using congrArg Prod.snd hmul
      have hw0 : w ≠ 0 := fun hw ↦ hws0 (Prod.ext hw hs0)
      have hvw : v * w = 0 := congrArg Prod.fst hmul
      exact (mul_eq_zero.mp hvw).resolve_right hw0
    rw [hp_bot]
    have hspan : Ideal.prod (⊥ : Ideal LexValSubringRat) (⊤ : Ideal ℚ) =
        Ideal.span {((0 : LexValSubringRat), (1 : ℚ))} := by
      ext ⟨v, s⟩
      simp only [Ideal.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true,
        Ideal.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨(0, s), ?_⟩, fun ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
      · subst hv
        ext <;> simp
      · simpa using congrArg Prod.fst hab
    rw [hspan]
    exact Submodule.fg_span_singleton _
  · have hq_bot : q = ⊥ := (Ideal.eq_bot_or_top q).resolve_right hq.ne_top
    rw [hq_bot]
    have hspan : Ideal.prod (⊤ : Ideal LexValSubringRat) (⊥ : Ideal ℚ) =
        Ideal.span {((1 : LexValSubringRat), (0 : ℚ))} := by
      ext ⟨v, s⟩
      simp only [Ideal.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and,
        Ideal.mem_span_singleton]
      refine ⟨fun hs ↦ ⟨(v, 0), ?_⟩, fun ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
      · subst hs
        ext <;> simp
      · simpa using congrArg Prod.snd hab
    rw [hspan]
    exact Submodule.fg_span_singleton _

/-- `Ring.CohenZDCounterexample` ($V \times \mathbb{Q}$) is not $Z$-Noetherian, since
$J \times \{0\}$ lies in $Z(V \times \mathbb{Q})$ and fails to be finitely generated whenever $J$
is a non-finitely-generated ideal of $V$. -/
theorem not_isZNoetherian_cohenZDCounterexample : ¬ Ring.IsZNoetherian CohenZDCounterexample := by
  intro hZ
  have hex : ∃ J : Ideal LexValSubringRat, ¬ J.FG := by
    by_contra! hall
    exact not_isNoetherianRing_lexValSubringRat
      ((isNoetherianRing_iff_ideal_fg LexValSubringRat).mpr hall)
  obtain ⟨J, hJ⟩ := hex
  let K : Ideal CohenZDCounterexample := Ideal.prod J (⊥ : Ideal ℚ)
  have hKZ : (K : Set CohenZDCounterexample) ⊆ Ring.zeroDivisors CohenZDCounterexample := by
    rintro ⟨v, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := (Submodule.mem_bot ℚ).mp hs
    subst hs0
    exact Ring.mem_zeroDivisors_iff.mpr
      ⟨(0, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h), by ext <;> simp⟩
  have hKfg : K.FG := hZ.fg_of_subset_zeroDivisors hKZ
  have hJfg : J.FG := by
    simpa [K] using hKfg.map (RingHom.fst LexValSubringRat ℚ)
  exact hJ hJfg

/-- Existence of a nontrivial commutative ZD-ring in which every prime ideal contained in $Z(R)$ is
finitely generated, yet $R$ is not $Z$-Noetherian. -/
theorem exists_isZDRing_forall_isPrime_fg_and_not_isZNoetherian :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ Ring.IsZDRing R ∧
        (∀ P : Ideal R, P.IsPrime → (P : Set R) ⊆ Ring.zeroDivisors R → P.FG) ∧
        ¬ Ring.IsZNoetherian R :=
  ⟨CohenZDCounterexample, inferInstance, inferInstance, isZDRing_cohenZDCounterexample,
    forall_isPrime_fg_cohenZDCounterexample, not_isZNoetherian_cohenZDCounterexample⟩

/-- Cohen-type characterization for ZD-rings: over a commutative ZD-ring $R$ satisfying the closure
condition $I \subseteq Z(R) \implies Z_R(R/I) \subseteq Z(R)$, $R$ is $Z$-Noetherian if and only if
every prime ideal $P$ of $R$ contained in $Z(R)$ (`Ring.zeroDivisors R`) is finitely generated. -/
theorem isZNoetherian_iff_forall_isPrime_fg_of_isZDRing {R : Type*} [CommRing R] [Ring.IsZDRing R]
    (hZ : ∀ I : Ideal R, (I : Set R) ⊆ Ring.zeroDivisors R →
      Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors R) :
    Ring.IsZNoetherian R ↔
      ∀ P : Ideal R, P.IsPrime → (P : Set R) ⊆ Ring.zeroDivisors R → P.FG := by
  refine ⟨fun hR P _ hPZ ↦ hR.fg_of_subset_zeroDivisors hPZ, fun hPfg ↦ ⟨fun {I₀} hI₀Z ↦ ?_⟩⟩
  by_contra hI₀nfg
  let ℱ : Set (Ideal R) := {I : Ideal R | (I : Set R) ⊆ Ring.zeroDivisors R ∧ ¬ I.FG}
  obtain ⟨I, -, hI⟩ : ∃ I, I₀ ≤ I ∧ Maximal (· ∈ ℱ) I := by
    refine zorn_le_nonempty₀ ℱ (fun C hCsub hCchain J₀ hJ₀ ↦ ⟨sSup C, ⟨?_, ?_⟩, fun _ ↦ le_sSup⟩)
      I₀ ⟨hI₀Z, hI₀nfg⟩
    · intro x hx
      have hx' : x ∈ sSup C := hx
      rw [Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hCchain.directedOn] at hx'
      obtain ⟨J, hJC, hxJ⟩ := hx'
      exact (hCsub hJC).1 hxJ
    · intro hSupFG
      obtain ⟨G, hG⟩ := hSupFG
      obtain ⟨J, hJC, hGJ⟩ : ∃ J ∈ C, (G : Set R) ⊆ J := by
        refine hCchain.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨J₀, hJ₀⟩
          fun x hx ↦ ?_
        simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
        exact (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hCchain.directedOn).mp
          (hG ▸ Ideal.subset_span hx)
      have hJeq : J = sSup C := le_antisymm (le_sSup hJC) (hG ▸ Ideal.span_le.mpr hGJ)
      exact (hCsub hJC).2 (hJeq ▸ ⟨G, hG⟩)
  have hIZ : (I : Set R) ⊆ Ring.zeroDivisors R := hI.prop.1
  have hInfg : ¬ I.FG := hI.prop.2
  obtain ⟨s, hsP, hsU⟩ := Ring.IsZDRing.exists_finset_isPrime_zeroDivisorsMod I
  have hI_sub : (I : Set R) ⊆ ⋃ P ∈ (s : Set (Ideal R)), (P : Set R) := by
    have hsub := Ideal.subset_zeroDivisorsMod_of_ne_top (Ideal.ne_top_of_subset_zeroDivisors hIZ)
    simpa [hsU] using hsub
  obtain ⟨P, hPs, hIP⟩ :=
    (Ideal.subset_union_prime (⊥ : Ideal R) ⊥ (fun Q hQs _ _ ↦ hsP Q hQs)).mp hI_sub
  have hPprime : P.IsPrime := hsP P hPs
  have hP_sub_mod : (P : Set R) ⊆ Ideal.zeroDivisorsMod I := by
    rw [hsU]
    exact Set.subset_biUnion_of_mem hPs
  have hPZ : (P : Set R) ⊆ Ring.zeroDivisors R := hP_sub_mod.trans (hZ I hIZ)
  have hPFG : P.FG := hPfg P hPprime hPZ
  have hI_lt_P : I < P := lt_of_le_of_ne hIP fun hEq ↦ hInfg (hEq ▸ hPFG)
  obtain ⟨a, haP, haI⟩ := IsConcreteLE.exists_of_lt hI_lt_P
  obtain ⟨b, hbI, habI⟩ := Ideal.mem_zeroDivisorsMod_iff.mp (hP_sub_mod haP)
  have hsup_Z : ((I ⊔ Ideal.span {a} : Ideal R) : Set R) ⊆ Ring.zeroDivisors R := by
    have hsup_le_P : I ⊔ Ideal.span {a} ≤ P :=
      sup_le hIP ((Ideal.span_singleton_le_iff_mem P).mpr haP)
    exact Set.Subset.trans hsup_le_P hPZ
  have hsup_lt : I < I ⊔ Ideal.span {a} := Submodule.lt_sup_iff_notMem.mpr haI
  have hsup_FG : (I ⊔ Ideal.span {a}).FG :=
    of_not_not fun hnfg ↦ hI.not_prop_of_gt hsup_lt ⟨hsup_Z, hnfg⟩
  have hcolon_Z : ((I.colon (Ideal.span {a}) : Ideal R) : Set R) ⊆ Ring.zeroDivisors R := by
    refine Set.Subset.trans (fun x hx ↦ ?_) (hZ I hIZ)
    rw [Ideal.mem_zeroDivisorsMod_iff]
    exact ⟨a, haI, Ideal.mem_colon_span_singleton.mp hx⟩
  have hcolon_lt : I < I.colon (Ideal.span {a}) := by
    refine lt_of_le_of_ne Ideal.le_colon fun hEq ↦ hbI ?_
    rw [hEq, Ideal.mem_colon_span_singleton, mul_comm]
    exact habI
  have hcolon_FG : (I.colon (Ideal.span {a})).FG :=
    of_not_not fun hnfg ↦ hI.not_prop_of_gt hcolon_lt ⟨hcolon_Z, hnfg⟩
  exact hInfg (Ideal.isOka_fg.oka hsup_FG hcolon_FG)

/-- Intended-domain witness on `Ring.LexValSubringRat`: the rank-$2$ valuation subring of
$\mathbb{Q}(X, Y)$ is a non-Noetherian ZD-ring satisfying the zero-divisor closure hypothesis of
`Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`, and is $Z$-Noetherian. -/
theorem lexValSubringRat_zdring_cohen_witness :
    Ring.IsZDRing LexValSubringRat ∧
      ¬ IsNoetherianRing LexValSubringRat ∧
      (∀ I : Ideal LexValSubringRat,
        (I : Set LexValSubringRat) ⊆ Ring.zeroDivisors LexValSubringRat →
          Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors LexValSubringRat) ∧
      Ring.IsZNoetherian LexValSubringRat := by
  have hZ : ∀ I : Ideal LexValSubringRat,
      (I : Set LexValSubringRat) ⊆ Ring.zeroDivisors LexValSubringRat →
        Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors LexValSubringRat := by
    intro I hIZ
    have hbot : I = ⊥ := by
      refine (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_
      have hxZ : x ∈ Ring.zeroDivisors LexValSubringRat := hIZ hx
      rwa [Ring.zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hxZ
    subst hbot
    simp
  refine ⟨inferInstance, not_isNoetherianRing_lexValSubringRat, hZ, ?_⟩
  refine (isZNoetherian_iff_forall_isPrime_fg_of_isZDRing hZ).mpr fun P _ hPZ ↦ ?_
  have hbot : P = ⊥ := by
    refine (Submodule.eq_bot_iff P).mpr fun x hx ↦ ?_
    have hxZ : x ∈ Ring.zeroDivisors LexValSubringRat := hPZ hx
    rwa [Ring.zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hxZ
  exact hbot ▸ Submodule.fg_bot

/-- Intended-domain witness on `ZMod 2 × ZMod 3`: a commutative ZD-ring in which $Z(R)$ does not
form an ideal, yet the zero-divisor closure hypothesis of
`Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing` holds and $R$ is $Z$-Noetherian. -/
theorem zmod2_prod_zmod3_zdring_cohen_witness :
    Ring.IsZDRing (ZMod 2 × ZMod 3) ∧
      (¬ ∃ Z : Ideal (ZMod 2 × ZMod 3),
        (Z : Set (ZMod 2 × ZMod 3)) = Ring.zeroDivisors (ZMod 2 × ZMod 3)) ∧
      (∀ I : Ideal (ZMod 2 × ZMod 3),
        (I : Set (ZMod 2 × ZMod 3)) ⊆ Ring.zeroDivisors (ZMod 2 × ZMod 3) →
          Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors (ZMod 2 × ZMod 3)) ∧
      Ring.IsZNoetherian (ZMod 2 × ZMod 3) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h01_ne : ((0, 1) : ZMod 2 × ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  have h10_ne : ((1, 0) : ZMod 2 × ZMod 3) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hnot_ideal : ¬ ∃ Z : Ideal (ZMod 2 × ZMod 3),
      (Z : Set (ZMod 2 × ZMod 3)) = Ring.zeroDivisors (ZMod 2 × ZMod 3) := by
    rintro ⟨Z, hZeq⟩
    have h10 : ((1, 0) : ZMod 2 × ZMod 3) ∈ Z := by
      rw [← SetLike.mem_coe, hZeq, Ring.mem_zeroDivisors_iff]
      exact ⟨(0, 1), h01_ne, by ext <;> simp⟩
    have h01 : ((0, 1) : ZMod 2 × ZMod 3) ∈ Z := by
      rw [← SetLike.mem_coe, hZeq, Ring.mem_zeroDivisors_iff]
      exact ⟨(1, 0), h10_ne, by ext <;> simp⟩
    have h11 : ((1, 1) : ZMod 2 × ZMod 3) ∈ Ring.zeroDivisors (ZMod 2 × ZMod 3) := by
      rw [← hZeq]
      simpa using Z.add_mem h10 h01
    exact Ring.notMem_zeroDivisors_of_isUnit isUnit_one h11
  have hZ : ∀ I : Ideal (ZMod 2 × ZMod 3),
      (I : Set (ZMod 2 × ZMod 3)) ⊆ Ring.zeroDivisors (ZMod 2 × ZMod 3) →
        Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors (ZMod 2 × ZMod 3) := by
    intro I _
    rw [Ideal.ideal_prod_eq I, Ideal.zeroDivisorsMod_prod]
    rcases Ideal.eq_bot_or_top (I.map (RingHom.fst (ZMod 2) (ZMod 3))) with hI₁ | hI₁ <;>
      rcases Ideal.eq_bot_or_top (I.map (RingHom.snd (ZMod 2) (ZMod 3))) with hI₂ | hI₂
    · rw [hI₁, hI₂, ← Ideal.zeroDivisorsMod_prod, Ideal.prod_bot_bot, Ideal.zeroDivisorsMod_bot]
    · rw [hI₁, hI₂]
      rintro ⟨x, y⟩ hxy
      simp only [Ideal.zeroDivisorsMod_bot, Ideal.zeroDivisorsMod_top, Set.prod_empty,
        Set.union_empty, Set.mem_prod, Set.mem_univ, and_true,
        Ring.zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hxy
      subst hxy
      exact Ring.mem_zeroDivisors_iff.mpr ⟨(1, 0), h10_ne, by ext <;> simp⟩
    · rw [hI₁, hI₂]
      rintro ⟨x, y⟩ hxy
      simp only [Ideal.zeroDivisorsMod_top, Ideal.zeroDivisorsMod_bot, Set.empty_prod,
        Set.empty_union, Set.mem_prod, Set.mem_univ, true_and,
        Ring.zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hxy
      subst hxy
      exact Ring.mem_zeroDivisors_iff.mpr ⟨(0, 1), h01_ne, by ext <;> simp⟩
    · rw [hI₁, hI₂]
      simp
  refine ⟨inferInstance, hnot_ideal, hZ, ?_⟩
  exact (isZNoetherian_iff_forall_isPrime_fg_of_isZDRing hZ).mpr fun P _ _ ↦
    Ideal.fg_of_isNoetherianRing P

attribute [local instance] ZMod.isLocalRing_four

/-- Intended-domain witness on `ZMod 4`: $\mathbb{Z}/4\mathbb{Z}$ is a local commutative ZD-ring
whose maximal ideal coincides with $Z(\mathbb{Z}/4\mathbb{Z})$, satisfies the zero-divisor closure
hypothesis of `Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`, and is $Z$-Noetherian. -/
theorem zmod_four_zdring_cohen_witness :
    IsLocalRing (ZMod 4) ∧
      (IsLocalRing.maximalIdeal (ZMod 4) : Set (ZMod 4)) = Ring.zeroDivisors (ZMod 4) ∧
      Ring.IsZDRing (ZMod 4) ∧
      (∀ I : Ideal (ZMod 4),
        (I : Set (ZMod 4)) ⊆ Ring.zeroDivisors (ZMod 4) →
          Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors (ZMod 4)) ∧
      Ring.IsZNoetherian (ZMod 4) := by
  have hmax : (IsLocalRing.maximalIdeal (ZMod 4) : Set (ZMod 4)) = Ring.zeroDivisors (ZMod 4) := by
    refine Set.Subset.antisymm ?_ Ring.zeroDivisors_subset_maximalIdeal
    rw [ZMod.maximalIdeal_four_eq_span_two]
    exact Ring.coe_span_singleton_subset_zeroDivisors Ring.two_mem_nonZeroZeroDivisors_zmod_four.2
  have hZ : ∀ I : Ideal (ZMod 4),
      (I : Set (ZMod 4)) ⊆ Ring.zeroDivisors (ZMod 4) →
        Ideal.zeroDivisorsMod I ⊆ Ring.zeroDivisors (ZMod 4) := by
    intro I _ r hr
    obtain ⟨a, haI, hra⟩ := Ideal.mem_zeroDivisorsMod_iff.mp hr
    rw [← hmax, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, rfl⟩
    exact haI (by simpa using I.mul_mem_left (↑u⁻¹ : ZMod 4) hra)
  refine ⟨ZMod.isLocalRing_four, hmax, inferInstance, hZ, ?_⟩
  exact (isZNoetherian_iff_forall_isPrime_fg_of_isZDRing hZ).mpr fun P _ _ ↦
    Ideal.fg_of_isNoetherianRing P

/-- Witness on `ZMod 4` with $P = \langle \overline{2} \rangle$ and $p = \overline{2}$: $P$ is a
prime ideal contained in $Z(\mathbb{Z}/4\mathbb{Z})$ and $p \in P$ admits a nonzero annihilator in
$\mathbb{Z}/4\mathbb{Z}$, yet every nonzero $r \in \mathbb{Z}/4\mathbb{Z}$ with $p r = 0$ lies in
$P$ (so no nonzero annihilator of $p$ in $\mathbb{Z}/4\mathbb{Z}$ lies outside $P$). -/
theorem zdring_proof_step_annihilator_mem_ideal_witness :
    ∃ (P : Ideal (ZMod 4)) (p : ZMod 4),
      P.IsPrime ∧
        (P : Set (ZMod 4)) ⊆ Ring.zeroDivisors (ZMod 4) ∧
        p ∈ P ∧
        (∃ r : ZMod 4, r ≠ 0 ∧ p * r = 0) ∧
        (∀ r : ZMod 4, r ≠ 0 → p * r = 0 → r ∈ P) := by
  have hP_prime : (Ideal.span {(2 : ZMod 4)}).IsPrime := by
    rw [← ZMod.maximalIdeal_four_eq_span_two]
    exact (IsLocalRing.maximalIdeal.isMaximal (ZMod 4)).isPrime
  refine ⟨Ideal.span {(2 : ZMod 4)}, 2, hP_prime,
    Ring.coe_span_singleton_subset_zeroDivisors Ring.two_mem_nonZeroZeroDivisors_zmod_four.2,
    Ideal.mem_span_singleton_self 2, ⟨2, by decide, by decide⟩, ?_⟩
  intro r hr0 hmul
  have hr2 : r = 2 := by revert r hr0 hmul; decide
  rw [hr2]
  exact Ideal.mem_span_singleton_self 2

end Ring

end CohenTypeTheorem

end Papers.«arxiv_2610_16178»
