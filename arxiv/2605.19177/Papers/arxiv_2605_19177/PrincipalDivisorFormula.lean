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

public import PaperLib.RingTheory.DedekindDomain.BoundaryValuation
public import Papers.arxiv_2605_19177.IdealDivisors
public import Papers.arxiv_2605_19177.ZeroSumCount

import PaperLib.RingTheory.DedekindDomain.CarlitzElasticity

/-!
# Principal Ideal Divisor Counting Formula and Irreducibility Criterion

This module completes the formalization of Section 3 of Ángel Martínez-Avelar and Mario
Pineda-Ruelas, *A formula of counting divisors in integers rings: a generalization of the divisor
function $d_0(n)$* (`arXiv:2605.19177`), together with the concrete examples in Sections 2–3:

1. **Principal ideal divisors vs. zero-sum / unit-product subsequences**:
   In a Dedekind domain $R$, for a nonzero ideal $I = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ with
   pairwise distinct height-one prime ideals $\mathfrak{p}_i$, principal ideal divisors of $I$
   correspond bijectively to bounded exponent tuples $f \le e$ whose ideal-class product
   $\prod_{i=1}^g [\mathfrak{p}_i]^{f_i}$ is trivial in $\mathrm{Cl}(R)$. Over an integral
   domain, principal ideal divisors of $\mathrm{span}\{\alpha\}$ also correspond bijectively to
   associate classes of element divisors of $\alpha$.
2. **Character-sum formula for $n(\alpha)$ and PID reduction to $d_0$**:
   Combining the bijection with the character-sum subsequence formula gives
   $$n(\alpha) = \frac{1}{|\mathrm{Cl}(R)|} \sum_{\chi \in \widehat{\mathrm{Cl}(R)}}
     \prod_{i=1}^g \sum_{k=0}^{e_i} \chi([\mathfrak{p}_i])^k,$$
   which collapses to $\prod_{i=1}^g (e_i + 1)$ when $R$ is a principal ideal domain.
3. **Irreducibility criterion and 2-, 3-, and 4-factor prime-ideal examples**:
   Any nonzero element $\alpha$ (and any element $\alpha \in \mathcal{O}_K$ of a number ring) with
   $n(\alpha) = 2$ is irreducible. In particular, products of two or three nonzero non-principal
   prime ideals generate principal ideals of irreducible elements, whereas a product of four
   nonzero non-principal prime ideals with a principal two-factor subproduct is reducible.

## Main declarations

* **Bijections and counts**:
  `Associates.divisorEquivPrincipalIdealDivisor`, `Associates.card_dvd_eq_principalDivisorCount`,
  `Ideal.principalDivisorEquivOneProdSubseqTuples`,
  `Ideal.principalDivisorCount_prod_pow_eq_oneProdMultCount`,
  `Ideal.principalDivisorCount_prod_pow_eq_zeroSumMultCount`,
  `Ideal.principalDivisorCount_span_eq_oneProdMultCount`,
  `Ideal.commonPrincipalDivisorCount_span_pair_eq_oneProdMultCount`.
* **Character-sum counting formulas and PID divisor function**:
  `Ideal.principalDivisorCount_prod_pow_eq_character_sum`,
  `Ideal.principalDivisorCount_prod_pow_eq_addChar_sum`,
  `Ideal.commonPrincipalDivisorCount_span_pair_eq_character_sum`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_eq_character_sum`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_eq_addChar_sum`,
  `Ideal.principalDivisorCount_prod_pow_of_isPrincipalIdealRing`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_of_isPrincipalIdealRing`,
  `Ideal.principalDivisorCount_span_int_eq_card_divisors`.
* **Irreducibility criterion and multi-factor examples**:
  `IsDedekindDomain.principalDivisorCount_eq_two_of_forall_proper_not_isPrincipal`,
  `IsDedekindDomain.irreducible_of_principalDivisorCount_span_eq_two`,
  `IsDedekindDomain.irreducible_iff_ne_zero_and_principalDivisorCount_span_eq_two`,
  `NumberField.RingOfIntegers.irreducible_of_principalDivisorCount_span_eq_two`,
  `NumberField.RingOfIntegers.irreducible_iff_principalDivisorENatCount_span_eq_two`,
  `IsDedekindDomain.irreducible_of_span_eq_mul_two_nonPrincipal_prime`,
  `IsDedekindDomain.irreducible_of_span_eq_mul_three_nonPrincipal_prime`,
  `IsDedekindDomain.not_irreducible_of_span_eq_mul_four_with_principal_pair`,
  `AddCommMonoid.zeroSumMultCount_klein_four_example`.

## Source correspondence

Corresponds to `angel-mario.tex` Section 3 (lines 295–354),
Abstract (line 42), and Section 2 Example 2 (lines 188–204):
* First Corollary of Section 3 (lines 295–301):
  `Ideal.principalDivisorCount_prod_pow_eq_character_sum`,
  `Ideal.principalDivisorCount_prod_pow_eq_addChar_sum`,
  `Ideal.commonPrincipalDivisorCount_span_pair_eq_character_sum`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_eq_character_sum`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_eq_addChar_sum`,
  `Ideal.commonPrincipalDivisorCount_span_pair_eq_oneProdMultCount`.
* Second Corollary of Section 3 (Generalization of the Classical Divisor Function, lines 307–321):
  `Associates.divisorEquivPrincipalIdealDivisor`, `Associates.card_dvd_eq_principalDivisorCount`,
  `Ideal.principalDivisorCount_prod_pow_of_isPrincipalIdealRing`,
  `NumberField.RingOfIntegers.principalDivisorCount_span_of_isPrincipalIdealRing`,
  `Ideal.principalDivisorCount_span_int_eq_card_divisors`.
* Lemma of Section 3 ($n(\alpha) = 2 \implies \alpha$ irreducible, lines 328–330):
  `IsDedekindDomain.irreducible_of_principalDivisorCount_span_eq_two`,
  `IsDedekindDomain.irreducible_iff_ne_zero_and_principalDivisorCount_span_eq_two`,
  `NumberField.RingOfIntegers.irreducible_of_principalDivisorCount_span_eq_two`,
  `NumberField.RingOfIntegers.irreducible_iff_principalDivisorENatCount_span_eq_two`.
* Example and 4-factor non-irreducibility remark of Section 3 (lines 335–354):
  `IsDedekindDomain.irreducible_of_span_eq_mul_two_nonPrincipal_prime`,
  `IsDedekindDomain.irreducible_of_span_eq_mul_three_nonPrincipal_prime`,
  `IsDedekindDomain.not_irreducible_of_span_eq_mul_four_with_principal_pair`.
* Klein-four ($C_2 \times C_2$) length-discrepancy witness of Section 2 (lines 188–204):
  `AddCommMonoid.zeroSumMultCount_klein_four_example`.
-/

public section

namespace Papers.arxiv_2605_19177

open scoped Finset

/-! ### 1. Associate divisors vs. principal ideal divisors (`Associates`) -/

namespace Associates

section CommRing

variable {R : Type*} [CommRing R] [IsDomain R]

private noncomputable def spanQuot (u : Associates R) : Ideal R :=
  Quotient.liftOn u (fun a ↦ Ideal.span ({a} : Set R)) fun _ _ hab ↦
    Ideal.span_singleton_eq_span_singleton.mpr hab

private lemma spanQuot_mk (a : R) : spanQuot (Associates.mk a) = Ideal.span ({a} : Set R) := rfl

private lemma spanQuot_dvd_iff {u v : Associates R} :
    spanQuot u ∣ spanQuot v ↔ u ∣ v := by
  refine Quotient.inductionOn₂ u v fun a b ↦ ?_
  change spanQuot (Associates.mk a) ∣ spanQuot (Associates.mk b) ↔
    Associates.mk a ∣ Associates.mk b
  rw [spanQuot_mk, spanQuot_mk, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    Associates.mk_dvd_mk]

private lemma spanQuot_injective : Function.Injective (spanQuot (R := R)) := by
  intro u v h
  refine Quotient.inductionOn₂ u v (fun a b hab ↦ ?_) h
  change spanQuot (Associates.mk a) = spanQuot (Associates.mk b) at hab
  rw [spanQuot_mk, spanQuot_mk, Ideal.span_singleton_eq_span_singleton] at hab
  exact Associates.mk_eq_mk_iff_associated.mpr hab

/-- In any integral domain $R$, associate classes $u \in \mathrm{Associates}\,R$ dividing
$\mathrm{Associates.mk}\,\alpha$ correspond bijectively to principal ideals dividing
$\mathrm{span}\{\alpha\}$ via $\mathrm{Associates.mk}\,d \mapsto \mathrm{span}\{d\}$. -/
noncomputable def divisorEquivPrincipalIdealDivisor (α : R) :
    {u : Associates R // u ∣ Associates.mk α} ≃
      {J : Ideal R // J ∣ Ideal.span ({α} : Set R) ∧ J.IsPrincipal} where
  toFun u :=
    ⟨spanQuot u.1,
      (spanQuot_dvd_iff (u := u.1) (v := Associates.mk α)).mpr u.2,
      by
        refine Quotient.inductionOn u.1 fun d ↦ ?_
        exact ⟨⟨d, rfl⟩⟩⟩
  invFun J :=
    let d : R := Classical.choose J.2.2.principal
    ⟨Associates.mk d,
      (spanQuot_dvd_iff (u := Associates.mk d) (v := Associates.mk α)).mp <| by
        have hd : J.1 = Ideal.span ({d} : Set R) :=
          (Classical.choose_spec J.2.2.principal).trans Ideal.submodule_span_eq
        rw [spanQuot_mk]
        exact hd ▸ J.2.1⟩
  left_inv u := by
    apply Subtype.ext
    apply spanQuot_injective
    dsimp only
    rw [spanQuot_mk, ← Ideal.submodule_span_eq]
    exact (Classical.choose_spec
      (by
        refine Quotient.inductionOn u.1 fun d ↦ ?_
        exact ⟨⟨d, rfl⟩⟩ : (spanQuot u.1).IsPrincipal).principal).symm
  right_inv J := by
    apply Subtype.ext
    dsimp only
    rw [spanQuot_mk, ← Ideal.submodule_span_eq, ← Classical.choose_spec J.2.2.principal]

/-- For every element $\alpha \in R$ of an integral domain $R$, the number of associate classes of
divisors of $\alpha$ equals `Ideal.principalDivisorCount (Ideal.span {α})`. -/
theorem card_dvd_eq_principalDivisorCount (α : R) :
    Nat.card {u : Associates R // u ∣ Associates.mk α} =
      Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) := by
  rw [Ideal.principalDivisorCount_def]
  exact Nat.card_congr (divisorEquivPrincipalIdealDivisor α)

end CommRing

end Associates

/-! ### 2. Principal ideal divisors vs. zero-sum and unit-product subsequences -/

namespace Ideal

section DedekindDomain

open _root_.IsDedekindDomain UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [_root_.IsDedekindDomain R]

private lemma prod_pow_asIdeal_ne_bot' {g : ℕ}
    (𝔭 : Fin g → HeightOneSpectrum R) (f : Fin g → ℕ) :
    (∏ i, (𝔭 i).asIdeal ^ f i) ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (f i) (𝔭 i).ne_bot

private lemma idealClass_prod_pow_eq_one_iff_isPrincipal {g : ℕ}
    (𝔭 : Fin g → HeightOneSpectrum R) (f : Fin g → ℕ) :
    (∏ i, idealClass (𝔭 i).asIdeal ^ f i) = 1 ↔
      (∏ i, (𝔭 i).asIdeal ^ f i).IsPrincipal := by
  let M : Multiset (Ideal R) := ∑ i, Multiset.replicate (f i) (𝔭 i).asIdeal
  have hM0 : ∀ Q ∈ M, Q ≠ ⊥ := by
    intro Q hQ
    rw [Multiset.mem_sum] at hQ
    rcases hQ with ⟨i, -, hQi⟩
    rw [Multiset.eq_of_mem_replicate hQi]
    exact (𝔭 i).ne_bot
  have hMprod : M.prod = ∏ i, (𝔭 i).asIdeal ^ f i := by
    simp [M, Multiset.prod_sum]
  have hMclass : (M.map idealClass).prod = ∏ i, idealClass (𝔭 i).asIdeal ^ f i := by
    have hmap : ∀ s : Finset (Fin g),
        ((∑ i ∈ s, Multiset.replicate (f i) (𝔭 i).asIdeal).map idealClass).prod =
          ∏ i ∈ s, idealClass (𝔭 i).asIdeal ^ f i := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
          Finset.prod_insert ha, ih]
        simp
    exact hmap Finset.univ
  rw [← hMclass, ← hMprod]
  exact prod_map_idealClass_eq_one_iff_isPrincipal hM0

/-- **Principal-divisor / unit-product bijection**: in a Dedekind domain $R$, for pairwise distinct
height-one prime ideals $\mathfrak{p}_1, \dots, \mathfrak{p}_g$ and exponents $e_1, \dots, e_g \in
\mathbb{N}$, principal ideal divisors of $I = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ correspond
bijectively to bounded exponent tuples $f \in \mathrm{oneProdSubseqTuples}([\mathfrak{p}], e)$ via
$f \mapsto \prod_{i=1}^g \mathfrak{p}_i^{f_i}$. -/
noncomputable def principalDivisorEquivOneProdSubseqTuples {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    {J : Ideal R // J ∣ ∏ i, (𝔭 i).asIdeal ^ e i ∧ J.IsPrincipal} ≃
      {f : Fin g → ℕ //
        f ∈ CommMonoid.oneProdSubseqTuples (fun i ↦ idealClass (𝔭 i).asIdeal) e} where
  toFun J :=
    let hdiv : IsIdealDivisor J.1 (∏ i, (𝔭 i).asIdeal ^ e i) :=
      isIdealDivisor_iff.mpr ⟨prod_pow_asIdeal_ne_bot' 𝔭 e, J.2.1⟩
    let hex := (isIdealDivisor_prod_pow_iff h𝔭).mp hdiv
    ⟨hex.choose,
      CommMonoid.mem_oneProdSubseqTuples.mpr
        ⟨hex.choose_spec.1,
          (idealClass_prod_pow_eq_one_iff_isPrincipal 𝔭 hex.choose).mpr
            (hex.choose_spec.2 ▸ J.2.2)⟩⟩
  invFun f :=
    ⟨∏ i, (𝔭 i).asIdeal ^ f.1 i,
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
        pow_dvd_pow _ ((CommMonoid.mem_oneProdSubseqTuples.mp f.2).1 i),
      (idealClass_prod_pow_eq_one_iff_isPrincipal 𝔭 f.1).mp
        (CommMonoid.mem_oneProdSubseqTuples.mp f.2).2⟩
  left_inv J := by
    apply Subtype.ext
    dsimp only
    let hdiv : IsIdealDivisor J.1 (∏ i, (𝔭 i).asIdeal ^ e i) :=
      isIdealDivisor_iff.mpr ⟨prod_pow_asIdeal_ne_bot' 𝔭 e, J.2.1⟩
    exact ((isIdealDivisor_prod_pow_iff h𝔭).mp hdiv).choose_spec.2.symm
  right_inv f := by
    apply Subtype.ext
    dsimp only
    let hdiv : IsIdealDivisor (∏ i, (𝔭 i).asIdeal ^ f.1 i) (∏ i, (𝔭 i).asIdeal ^ e i) :=
      isIdealDivisor_iff.mpr
        ⟨prod_pow_asIdeal_ne_bot' 𝔭 e,
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
            pow_dvd_pow _ ((CommMonoid.mem_oneProdSubseqTuples.mp f.2).1 i)⟩
    exact prod_pow_asIdeal_injOn h𝔭
      ((isIdealDivisor_prod_pow_iff h𝔭).mp hdiv).choose_spec.2.symm

/-- For pairwise distinct height-one prime ideals $\mathfrak{p}_1, \dots, \mathfrak{p}_g$ in a
Dedekind domain $R$ and multiplicities $e_1, \dots, e_g \in \mathbb{N}$, the number of principal
ideal divisors of $\prod_{i=1}^g \mathfrak{p}_i^{e_i}$ equals the unit-product subsequence count
of $([\mathfrak{p}_1]^{e_1}, \dots, [\mathfrak{p}_g]^{e_g})$ in $\mathrm{Cl}(R)$. -/
theorem principalDivisorCount_prod_pow_eq_oneProdMultCount {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    principalDivisorCount (∏ i, (𝔭 i).asIdeal ^ e i) =
      CommMonoid.oneProdMultCount (fun i ↦ idealClass (𝔭 i).asIdeal) e := by
  rw [principalDivisorCount_def,
    Nat.card_congr (principalDivisorEquivOneProdSubseqTuples h𝔭 e),
    Nat.card_eq_fintype_card, Fintype.card_coe, CommMonoid.oneProdMultCount_def]

/-- Additive class-group variant of `Ideal.principalDivisorCount_prod_pow_eq_oneProdMultCount`. -/
theorem principalDivisorCount_prod_pow_eq_zeroSumMultCount {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    principalDivisorCount (∏ i, (𝔭 i).asIdeal ^ e i) =
      AddCommMonoid.zeroSumMultCount (fun i ↦ Additive.ofMul (idealClass (𝔭 i).asIdeal)) e := by
  rw [principalDivisorCount_prod_pow_eq_oneProdMultCount h𝔭 e,
    ← CommMonoid.zeroSumMultCount_ofMul_eq]

/-- If $\mathrm{span}\{\alpha\} = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ in a Dedekind domain $R$
with pairwise distinct height-one prime ideals $\mathfrak{p}_i$, then `principalDivisorCount
(Ideal.span {α})` equals the unit-product subsequence count of $([\mathfrak{p}_i]^{e_i})$ in
$\mathrm{Cl}(R)$. -/
theorem principalDivisorCount_span_eq_oneProdMultCount {α : R} {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ}
    (hfac : Ideal.span ({α} : Set R) = ∏ i, (𝔭 i).asIdeal ^ e i) :
    principalDivisorCount (Ideal.span ({α} : Set R)) =
      CommMonoid.oneProdMultCount (fun i ↦ idealClass (𝔭 i).asIdeal) e := by
  rw [hfac]
  exact principalDivisorCount_prod_pow_eq_oneProdMultCount h𝔭 e

/-- If $I = \mathrm{span}\{\alpha, \beta\} = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ in a Dedekind
domain $R$ with pairwise distinct height-one prime ideals $\mathfrak{p}_i$, then the number of
common principal ideal divisors of $\alpha$ and $\beta$ equals the unit-product subsequence count
of $([\mathfrak{p}_i]^{e_i})$ in $\mathrm{Cl}(R)$. -/
theorem commonPrincipalDivisorCount_span_pair_eq_oneProdMultCount {α β : R} {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ}
    (hfac : Ideal.span ({α, β} : Set R) = ∏ i, (𝔭 i).asIdeal ^ e i) :
    Nat.card {J : Ideal R // IsCommonPrincipalDivisor J α β} =
      CommMonoid.oneProdMultCount (fun i ↦ idealClass (𝔭 i).asIdeal) e := by
  have hne : Ideal.span ({α, β} : Set R) ≠ ⊥ := hfac ▸ prod_pow_asIdeal_ne_bot' 𝔭 e
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨rfl, rfl⟩
    exact hne (by simp)
  have hequiv : {J : Ideal R // IsCommonPrincipalDivisor J α β} ≃
      {J : Ideal R // J ∣ Ideal.span ({α, β} : Set R) ∧ J.IsPrincipal} :=
    Equiv.subtypeEquivRight fun J ↦ by
      rw [isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ,
        isPrincipalIdealDivisor_iff, isIdealDivisor_iff, and_iff_right hne]
  rw [Nat.card_congr hequiv, ← principalDivisorCount_def, hfac]
  exact principalDivisorCount_prod_pow_eq_oneProdMultCount h𝔭 e

/-! ### 3. Character-sum formula for $n(I)$ and $n(\alpha)$ and PID reduction -/

/-- **Character-sum formula for principal ideal divisors**: in a Dedekind domain $R$ with finite
class group $\mathrm{Cl}(R)$, for pairwise distinct height-one prime ideals
$\mathfrak{p}_1, \dots, \mathfrak{p}_g$ and multiplicities $e_1, \dots, e_g \in \mathbb{N}$,
$$n\!\left(\prod_{i=1}^g \mathfrak{p}_i^{e_i}\right) =
  \frac{1}{|\mathrm{Cl}(R)|} \sum_{\chi : \mathrm{Cl}(R) \to^* \mathbb{C}^\times}
  \prod_{i=1}^g \sum_{k=0}^{e_i} \chi([\mathfrak{p}_i])^k.$$ -/
theorem principalDivisorCount_prod_pow_eq_character_sum [Finite (ClassGroup R)] {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    (principalDivisorCount (∏ i, (𝔭 i).asIdeal ^ e i) : ℂ) =
      (Nat.card (ClassGroup R) : ℂ)⁻¹ *
        ∑ χ : ClassGroup R →* ℂˣ,
          ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1),
            ((χ (idealClass (𝔭 i).asIdeal) : ℂˣ) : ℂ) ^ k := by
  rw [principalDivisorCount_prod_pow_eq_oneProdMultCount h𝔭 e,
    CommGroup.oneProdMultCount_eq_character_sum_fin]

/-- Additive-character form of `Ideal.principalDivisorCount_prod_pow_eq_character_sum` over
`Additive (ClassGroup R)`. -/
theorem principalDivisorCount_prod_pow_eq_addChar_sum [Finite (ClassGroup R)] {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    (principalDivisorCount (∏ i, (𝔭 i).asIdeal ^ e i) : ℂ) =
      (Nat.card (Additive (ClassGroup R)) : ℂ)⁻¹ *
        ∑ χ : AddChar (Additive (ClassGroup R)) ℂ,
          ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1),
            (χ (Additive.ofMul (idealClass (𝔭 i).asIdeal))) ^ k := by
  rw [principalDivisorCount_prod_pow_eq_zeroSumMultCount h𝔭 e,
    AddCommGroup.zeroSumMultCount_eq_character_sum]

/-- **Character-sum formula for common principal ideal divisors**: if
$I = \mathrm{span}\{\alpha, \beta\} = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ in a Dedekind domain
$R$ with finite class group $\mathrm{Cl}(R)$ and pairwise distinct height-one prime ideals
$\mathfrak{p}_i$, then the number of common principal ideal divisors of $\alpha$ and $\beta$
equals $|\mathrm{Cl}(R)|^{-1} \sum_{\chi : \mathrm{Cl}(R) \to^* \mathbb{C}^\times}
\prod_{i=1}^g \sum_{k=0}^{e_i} \chi([\mathfrak{p}_i])^k$. -/
theorem commonPrincipalDivisorCount_span_pair_eq_character_sum [Finite (ClassGroup R)]
    {α β : R} {g : ℕ} {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭)
    {e : Fin g → ℕ} (hfac : Ideal.span ({α, β} : Set R) = ∏ i, (𝔭 i).asIdeal ^ e i) :
    (Nat.card {J : Ideal R // IsCommonPrincipalDivisor J α β} : ℂ) =
      (Nat.card (ClassGroup R) : ℂ)⁻¹ *
        ∑ χ : ClassGroup R →* ℂˣ,
          ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1),
            ((χ (idealClass (𝔭 i).asIdeal) : ℂˣ) : ℂ) ^ k := by
  rw [commonPrincipalDivisorCount_span_pair_eq_oneProdMultCount h𝔭 hfac,
    CommGroup.oneProdMultCount_eq_character_sum_fin]

/-- **Generalization of the classical divisor function $d_0(n)$ to PIDs**: when $R$ is a Dedekind
domain and a principal ideal ring, the number of principal ideal divisors of
$\prod_{i=1}^g \mathfrak{p}_i^{e_i}$ reduces to $\prod_{i=1}^g (e_i + 1)$. -/
theorem principalDivisorCount_prod_pow_of_isPrincipalIdealRing [IsPrincipalIdealRing R] {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum R} (h𝔭 : Function.Injective 𝔭) (e : Fin g → ℕ) :
    principalDivisorCount (∏ i, (𝔭 i).asIdeal ^ e i) = ∏ i : Fin g, (e i + 1) := by
  have hsub : Subsingleton (ClassGroup R) :=
    uniqueFactorizationMonoid_iff_subsingleton_classGroup.mp inferInstance
  rw [principalDivisorCount_prod_pow_eq_oneProdMultCount h𝔭 e,
    CommMonoid.oneProdMultCount_of_subsingleton]

end DedekindDomain

/-- **Agreement with the classical divisor function $d_0(n)$ over $\mathbb{Z}$**: for every
positive natural number $n \neq 0$, the principal ideal divisor count
`Ideal.principalDivisorCount (Ideal.span {(n : ℤ)})` equals `n.divisors.card`. -/
theorem principalDivisorCount_span_int_eq_card_divisors {n : ℕ} (hn : n ≠ 0) :
    principalDivisorCount (Ideal.span ({(n : ℤ)} : Set ℤ)) = n.divisors.card := by
  let e : {d : ℕ // d ∈ n.divisors} ≃
      {J : Ideal ℤ // J ∣ Ideal.span ({(n : ℤ)} : Set ℤ) ∧ J.IsPrincipal} :=
    { toFun := fun d ↦
        ⟨Ideal.span ({(d.1 : ℤ)} : Set ℤ),
          Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
            (Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp d.2).1),
          ⟨⟨(d.1 : ℤ), rfl⟩⟩⟩
      invFun := fun J ↦
        let g : ℤ := Submodule.IsPrincipal.generator J.1
        ⟨g.natAbs, by
          rw [Nat.mem_divisors]
          refine ⟨?_, hn⟩
          have hg : J.1 = Ideal.span ({g} : Set ℤ) :=
            (Submodule.IsPrincipal.span_singleton_generator J.1).symm.trans
              Ideal.submodule_span_eq
          have hdvd : g ∣ (n : ℤ) :=
            Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp (hg ▸ J.2.1)
          exact Int.natAbs_dvd_natAbs.mpr hdvd⟩
      left_inv := fun d ↦ by
        apply Subtype.ext
        have hgen :
            Ideal.span ({Submodule.IsPrincipal.generator (Ideal.span ({(d.1 : ℤ)} : Set ℤ))} :
              Set ℤ) = Ideal.span ({(d.1 : ℤ)} : Set ℤ) :=
          Ideal.submodule_span_eq.symm.trans
            (Submodule.IsPrincipal.span_singleton_generator (Ideal.span ({(d.1 : ℤ)} : Set ℤ)))
        exact Int.natAbs_eq_natAbs_iff.mpr
          (Int.associated_iff.mp (Ideal.span_singleton_eq_span_singleton.mp hgen))
      right_inv := fun J ↦ by
        apply Subtype.ext
        have hg : J.1 = Ideal.span ({Submodule.IsPrincipal.generator J.1} : Set ℤ) :=
          (Submodule.IsPrincipal.span_singleton_generator J.1).symm.trans
            Ideal.submodule_span_eq
        rw [hg, Ideal.span_singleton_eq_span_singleton]
        exact (Int.associated_natAbs _).symm }
  rw [principalDivisorCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Ideal

section NumberFieldDivisorCount

open _root_.IsDedekindDomain

namespace NumberField.RingOfIntegers

/-- **Principal ideal divisor counting formula in number rings**: for a number field $K$ with
class number $h = |\mathrm{Cl}(K)|$ and $\alpha \in \mathcal{O}_K$ factoring as
$\mathrm{span}\{\alpha\} = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$ into pairwise distinct height-one
prime ideals $\mathfrak{p}_i$,
$$n(\alpha) = \frac{1}{h} \sum_{\chi : \mathrm{Cl}(K) \to^* \mathbb{C}^\times}
  \prod_{i=1}^g \sum_{k=0}^{e_i} \chi([\mathfrak{p}_i])^k.$$ -/
theorem principalDivisorCount_span_eq_character_sum {K : Type*} [Field K] [NumberField K]
    {α : _root_.NumberField.RingOfIntegers K} {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)}
    (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ}
    (hfac : Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K)) =
      ∏ i, (𝔭 i).asIdeal ^ e i) :
    (Ideal.principalDivisorCount (Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K))) :
        ℂ) =
      (_root_.NumberField.classNumber K : ℂ)⁻¹ *
        ∑ χ : ClassGroup (_root_.NumberField.RingOfIntegers K) →* ℂˣ,
          ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1),
            ((χ (idealClass (𝔭 i).asIdeal) : ℂˣ) : ℂ) ^ k := by
  have hcard :
      Nat.card (ClassGroup (_root_.NumberField.RingOfIntegers K)) =
        _root_.NumberField.classNumber K :=
    Nat.card_eq_fintype_card
  rw [hfac, Ideal.principalDivisorCount_prod_pow_eq_character_sum h𝔭 e, hcard]

/-- Additive-character form of
`NumberField.RingOfIntegers.principalDivisorCount_span_eq_character_sum`. -/
theorem principalDivisorCount_span_eq_addChar_sum {K : Type*} [Field K] [NumberField K]
    {α : _root_.NumberField.RingOfIntegers K} {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)}
    (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ}
    (hfac : Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K)) =
      ∏ i, (𝔭 i).asIdeal ^ e i) :
    (Ideal.principalDivisorCount (Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K))) :
        ℂ) =
      (_root_.NumberField.classNumber K : ℂ)⁻¹ *
        ∑ χ : AddChar (Additive (ClassGroup (_root_.NumberField.RingOfIntegers K))) ℂ,
          ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1),
            (χ (Additive.ofMul (idealClass (𝔭 i).asIdeal))) ^ k := by
  have hcard :
      Nat.card (Additive (ClassGroup (_root_.NumberField.RingOfIntegers K))) =
        _root_.NumberField.classNumber K :=
    (Nat.card_congr Additive.toMul).trans Nat.card_eq_fintype_card
  rw [hfac, Ideal.principalDivisorCount_prod_pow_eq_addChar_sum h𝔭 e, hcard]

/-- **Classical UFD / PID divisor-function specialization in number rings**: when $\mathcal{O}_K$
is a principal ideal domain and $\mathrm{span}\{\alpha\} = \prod_{i=1}^g \mathfrak{p}_i^{e_i}$
for pairwise distinct height-one prime ideals $\mathfrak{p}_i$, the number of principal ideal
divisors of $(\alpha)$ equals $\prod_{i=1}^g (e_i + 1)$. -/
theorem principalDivisorCount_span_of_isPrincipalIdealRing {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (_root_.NumberField.RingOfIntegers K)]
    {α : _root_.NumberField.RingOfIntegers K} {g : ℕ}
    {𝔭 : Fin g → HeightOneSpectrum (_root_.NumberField.RingOfIntegers K)}
    (h𝔭 : Function.Injective 𝔭) {e : Fin g → ℕ}
    (hfac : Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K)) =
      ∏ i, (𝔭 i).asIdeal ^ e i) :
    Ideal.principalDivisorCount (Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K))) =
      ∏ i : Fin g, (e i + 1) := by
  rw [hfac]
  exact Ideal.principalDivisorCount_prod_pow_of_isPrincipalIdealRing h𝔭 e

end NumberField.RingOfIntegers

end NumberFieldDivisorCount

/-! ### 4. Irreducibility criterion ($n(\alpha) = 2$) and multi-factor examples -/

namespace IsDedekindDomain

open _root_.IsDedekindDomain UniqueFactorizationMonoid

section Irreducibility

variable {R : Type*} [CommRing R] [_root_.IsDedekindDomain R]

omit [_root_.IsDedekindDomain R] in
private lemma mul_ne_top_of_ne_top {A B : Ideal R} (hA : A ≠ ⊤) : A * B ≠ ⊤ := fun htop ↦
  hA (top_le_iff.mp (htop ▸ Ideal.mul_le_left))

omit [_root_.IsDedekindDomain R] in
private lemma principalDivisorCount_eq_card_toFinset {I : Ideal R}
    (hfin : (Ideal.principalDivisorSet I).Finite) :
    Ideal.principalDivisorCount I = hfin.toFinset.card := by
  have heq : {J : Ideal R // J ∣ I ∧ J.IsPrincipal} ≃ {J : Ideal R // J ∈ hfin.toFinset} :=
    Equiv.subtypeEquivRight fun J ↦ by rw [Set.Finite.mem_toFinset, Ideal.mem_principalDivisorSet]
  rw [Ideal.principalDivisorCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- A nonzero nonunit ideal $I$ of a Dedekind domain $R$ whose proper nontrivial ideal divisors are
all non-principal has `Ideal.principalDivisorCount I = 2` (counting only $\top$ and $I$). -/
theorem principalDivisorCount_eq_two_of_forall_proper_not_isPrincipal {I : Ideal R}
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hIprin : I.IsPrincipal)
    (hproper : ∀ J : Ideal R, J ∣ I → J ≠ ⊤ → J ≠ I → ¬ J.IsPrincipal) :
    Ideal.principalDivisorCount I = 2 := by
  classical
  have hfin : (Ideal.principalDivisorSet I).Finite := Ideal.finite_principalDivisorSet hI0
  have heq : hfin.toFinset = {⊤, I} := by
    ext J
    rw [Set.Finite.mem_toFinset, Ideal.mem_principalDivisorSet, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hdvd, hJprin⟩ ↦ ?_, ?_⟩
    · by_cases hJtop : J = ⊤
      · exact Or.inl hJtop
      · by_cases hJI : J = I
        · exact Or.inr hJI
        · exact absurd hJprin (hproper J hdvd hJtop hJI)
    · rintro (rfl | rfl)
      · exact ⟨Ideal.one_eq_top (R := R) ▸ one_dvd I, ⟨⟨1, by simp⟩⟩⟩
      · exact ⟨dvd_rfl, hIprin⟩
  rw [principalDivisorCount_eq_card_toFinset hfin, heq, Finset.card_pair (Ne.symm hItop)]

/-- **Irreducibility criterion ($n(\alpha) = 2$)**: in a Dedekind domain $R$, any nonzero element
$\alpha \neq 0$ with `Ideal.principalDivisorCount (Ideal.span {α}) = 2` is irreducible. -/
theorem irreducible_of_principalDivisorCount_span_eq_two {α : R} (hα0 : α ≠ 0)
    (hcount : Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2) :
    Irreducible α := by
  classical
  have hnot_unit : ¬ IsUnit α := by
    intro hu
    rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.principalDivisorCount_top] at hcount
    omega
  have hI0 : Ideal.span ({α} : Set R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hα0
  have hItop : Ideal.span ({α} : Set R) ≠ ⊤ := by
    simpa [Ideal.span_singleton_eq_top] using hnot_unit
  have hfin : (Ideal.principalDivisorSet (Ideal.span ({α} : Set R))).Finite :=
    Ideal.finite_principalDivisorSet hI0
  have hsub : ({⊤, Ideal.span ({α} : Set R)} : Finset (Ideal R)) ⊆ hfin.toFinset := by
    intro J hJ
    rw [Finset.mem_insert, Finset.mem_singleton] at hJ
    rw [Set.Finite.mem_toFinset, Ideal.mem_principalDivisorSet]
    rcases hJ with rfl | rfl
    · exact ⟨Ideal.one_eq_top (R := R) ▸ one_dvd _, ⟨⟨1, by simp⟩⟩⟩
    · exact ⟨dvd_rfl, ⟨⟨α, rfl⟩⟩⟩
  have hcard_eq :
      ({⊤, Ideal.span ({α} : Set R)} : Finset (Ideal R)).card = hfin.toFinset.card := by
    rw [Finset.card_pair (Ne.symm hItop), ← principalDivisorCount_eq_card_toFinset hfin, hcount]
  have heq : hfin.toFinset = {⊤, Ideal.span ({α} : Set R)} :=
    (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  have ha_mem : Ideal.span ({a} : Set R) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Ideal.mem_principalDivisorSet]
    exact ⟨Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨b, hab⟩, ⟨⟨a, rfl⟩⟩⟩
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha_mem
  rcases ha_mem with ha_top | ha_eq
  · exact Or.inl (Ideal.span_singleton_eq_top.mp ha_top)
  · refine Or.inr ?_
    obtain ⟨u, hu⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp (dvd_of_eq ha_eq.symm)
    have hmul : α * (u * b) = α * 1 := by
      calc α * (u * b) = (α * u) * b := (mul_assoc α u b).symm
        _ = a * b := by rw [hu]
        _ = α := hab.symm
        _ = α * 1 := (mul_one α).symm
    have hub : u * b = 1 := mul_left_cancel₀ hα0 hmul
    exact isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm, hub]⟩

/-- **Characterization of irreducible elements in a Dedekind domain**: an element $\alpha \in R$ is
irreducible if and only if $\alpha \neq 0$ and `Ideal.principalDivisorCount (Ideal.span {α}) = 2`.
-/
theorem irreducible_iff_ne_zero_and_principalDivisorCount_span_eq_two {α : R} :
    Irreducible α ↔
      α ≠ 0 ∧ Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2 := by
  refine ⟨fun hirr ↦ ⟨hirr.ne_zero, ?_⟩,
    fun ⟨hα0, hcount⟩ ↦ irreducible_of_principalDivisorCount_span_eq_two hα0 hcount⟩
  have hI0 : Ideal.span ({α} : Set R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hirr.ne_zero
  have hItop : Ideal.span ({α} : Set R) ≠ ⊤ := by
    simpa [Ideal.span_singleton_eq_top] using hirr.not_isUnit
  refine principalDivisorCount_eq_two_of_forall_proper_not_isPrincipal hI0 hItop ⟨⟨α, rfl⟩⟩ ?_
  intro J hdvd hJtop hJI hJprin
  obtain ⟨⟨d, hd⟩⟩ := hJprin
  have hd_eq : J = Ideal.span ({d} : Set R) := hd.trans Ideal.submodule_span_eq
  rw [hd_eq] at hdvd hJtop hJI
  obtain ⟨b, hb⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rcases hirr.isUnit_or_isUnit hb with hdu | hbu
  · exact hJtop (Ideal.span_singleton_eq_top.mpr hdu)
  · exact hJI (Ideal.span_singleton_eq_span_singleton.mpr ⟨hbu.unit, hb.symm⟩)

/-- **Two-factor non-principal prime product example**: if $\mathrm{span}\{\alpha\} =
\mathfrak{p}_1 \mathfrak{p}_2$ for two nonzero non-principal prime ideals
$\mathfrak{p}_1, \mathfrak{p}_2$ of a Dedekind domain $R$, then $n(\alpha) = 2$ and $\alpha$ is
irreducible. -/
theorem irreducible_of_span_eq_mul_two_nonPrincipal_prime {α : R} {𝔭₁ 𝔭₂ : Ideal R}
    (h1 : 𝔭₁ ≠ ⊥) (hp₁ : 𝔭₁.IsPrime) (hnp₁ : ¬ 𝔭₁.IsPrincipal)
    (h2 : 𝔭₂ ≠ ⊥) (hp₂ : 𝔭₂.IsPrime) (hnp₂ : ¬ 𝔭₂.IsPrincipal)
    (hfac : Ideal.span ({α} : Set R) = 𝔭₁ * 𝔭₂) :
    Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2 ∧ Irreducible α := by
  have hI0 : Ideal.span ({α} : Set R) ≠ ⊥ := hfac ▸ mul_ne_zero h1 h2
  have hα0 : α ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hI0
  have hItop : Ideal.span ({α} : Set R) ≠ ⊤ := hfac ▸ mul_ne_top_of_ne_top hp₁.ne_top
  have hcount : Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2 := by
    refine principalDivisorCount_eq_two_of_forall_proper_not_isPrincipal hI0 hItop ⟨⟨α, rfl⟩⟩ ?_
    intro J hdvd hJtop hJI
    have hJ0 : J ≠ ⊥ := (Ideal.isIdealDivisor_iff.mpr ⟨hI0, hdvd⟩).ne_bot_left
    have hle : normalizedFactors J ≤ normalizedFactors (Ideal.span ({α} : Set R)) :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hI0).mp hdvd
    have hnf_I : normalizedFactors (Ideal.span ({α} : Set R)) = {𝔭₁, 𝔭₂} := by
      rw [hfac, normalizedFactors_mul h1 h2,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h1 hp₁).irreducible,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h2 hp₂).irreducible,
        normalize_eq, normalize_eq]
      rfl
    rw [hnf_I] at hle
    have hcard_le : (normalizedFactors J).card ≤ 2 := by
      simpa using Multiset.card_le_card hle
    have hcard_ne0 : (normalizedFactors J).card ≠ 0 := by
      intro h0
      have hnf0 : normalizedFactors J = 0 := Multiset.card_eq_zero.mp h0
      have hJeq : J = ⊤ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hnf0, Multiset.prod_zero, Ideal.one_eq_top]
      exact hJtop hJeq
    have hcard_ne2 : (normalizedFactors J).card ≠ 2 := by
      intro h2c
      have hnf_eq : normalizedFactors J = {𝔭₁, 𝔭₂} :=
        Multiset.eq_of_le_of_card_le hle (by simp [h2c])
      have hJeq : J = Ideal.span ({α} : Set R) := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hnf_eq, ← hnf_I,
          Ideal.prod_normalizedFactors_eq_self hI0]
      exact hJI hJeq
    have hcard1 : (normalizedFactors J).card = 1 := by omega
    obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp hcard1
    have hQmem : Q ∈ ({𝔭₁, 𝔭₂} : Multiset (Ideal R)) := by
      have hQle : ({Q} : Multiset (Ideal R)) ≤ {𝔭₁, 𝔭₂} := hQ ▸ hle
      exact Multiset.mem_of_le hQle (by simp)
    have hJeq : J = Q := by
      rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hQ, Multiset.prod_singleton]
    rw [hJeq]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hQmem
    rcases hQmem with rfl | rfl
    · exact hnp₁
    · exact hnp₂
  exact ⟨hcount, irreducible_of_principalDivisorCount_span_eq_two hα0 hcount⟩

/-- **Three-factor non-principal prime product example**: if $\mathrm{span}\{\alpha\} =
\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3$ for three nonzero non-principal prime ideals
$\mathfrak{p}_1, \mathfrak{p}_2, \mathfrak{p}_3$ of a Dedekind domain $R$, then $n(\alpha) = 2$
and $\alpha$ is irreducible. -/
theorem irreducible_of_span_eq_mul_three_nonPrincipal_prime {α : R} {𝔭₁ 𝔭₂ 𝔭₃ : Ideal R}
    (h1 : 𝔭₁ ≠ ⊥) (hp₁ : 𝔭₁.IsPrime) (hnp₁ : ¬ 𝔭₁.IsPrincipal)
    (h2 : 𝔭₂ ≠ ⊥) (hp₂ : 𝔭₂.IsPrime) (hnp₂ : ¬ 𝔭₂.IsPrincipal)
    (h3 : 𝔭₃ ≠ ⊥) (hp₃ : 𝔭₃.IsPrime) (hnp₃ : ¬ 𝔭₃.IsPrincipal)
    (hfac : Ideal.span ({α} : Set R) = 𝔭₁ * 𝔭₂ * 𝔭₃) :
    Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2 ∧ Irreducible α := by
  have h12 : 𝔭₁ * 𝔭₂ ≠ ⊥ := mul_ne_zero h1 h2
  have hI0 : Ideal.span ({α} : Set R) ≠ ⊥ := hfac ▸ mul_ne_zero h12 h3
  have hα0 : α ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hI0
  have hItop : Ideal.span ({α} : Set R) ≠ ⊤ :=
    hfac ▸ mul_ne_top_of_ne_top (mul_ne_top_of_ne_top hp₁.ne_top)
  have hnot_prod_prin : ∀ {A B : Ideal R}, B ≠ ⊥ → ¬ B.IsPrincipal →
      Ideal.span ({α} : Set R) = A * B → ¬ A.IsPrincipal := by
    intro A B hB0 hBnp hAB hAprin
    have hA0 : A ≠ ⊥ := left_ne_zero_of_mul (hAB ▸ hI0)
    have hclass : idealClass A * idealClass B = 1 := by
      rw [← idealClass_mul hA0 hB0, ← hAB, idealClass_eq_one_iff hI0]
      exact ⟨⟨α, rfl⟩⟩
    have hA1 : idealClass A = 1 := (idealClass_eq_one_iff hA0).mpr hAprin
    rw [hA1, one_mul, idealClass_eq_one_iff hB0] at hclass
    exact hBnp hclass
  have hcount : Ideal.principalDivisorCount (Ideal.span ({α} : Set R)) = 2 := by
    refine principalDivisorCount_eq_two_of_forall_proper_not_isPrincipal hI0 hItop ⟨⟨α, rfl⟩⟩ ?_
    intro J hdvd hJtop hJI
    have hJ0 : J ≠ ⊥ := (Ideal.isIdealDivisor_iff.mpr ⟨hI0, hdvd⟩).ne_bot_left
    have hle : normalizedFactors J ≤ normalizedFactors (Ideal.span ({α} : Set R)) :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hI0).mp hdvd
    have hnf_I : normalizedFactors (Ideal.span ({α} : Set R)) = {𝔭₁, 𝔭₂, 𝔭₃} := by
      rw [hfac, normalizedFactors_mul h12 h3, normalizedFactors_mul h1 h2,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h1 hp₁).irreducible,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h2 hp₂).irreducible,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h3 hp₃).irreducible,
        normalize_eq, normalize_eq, normalize_eq]
      rfl
    rw [hnf_I] at hle
    have hcard_le : (normalizedFactors J).card ≤ 3 := by
      simpa using Multiset.card_le_card hle
    have hcard_ne0 : (normalizedFactors J).card ≠ 0 := by
      intro h0
      have hnf0 : normalizedFactors J = 0 := Multiset.card_eq_zero.mp h0
      have hJeq : J = ⊤ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hnf0, Multiset.prod_zero, Ideal.one_eq_top]
      exact hJtop hJeq
    have hcard_ne3 : (normalizedFactors J).card ≠ 3 := by
      intro h3c
      have hnf_eq : normalizedFactors J = {𝔭₁, 𝔭₂, 𝔭₃} :=
        Multiset.eq_of_le_of_card_le hle (by simp [h3c])
      have hJeq : J = Ideal.span ({α} : Set R) := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hnf_eq, ← hnf_I,
          Ideal.prod_normalizedFactors_eq_self hI0]
      exact hJI hJeq
    rcases (by omega : (normalizedFactors J).card = 1 ∨ (normalizedFactors J).card = 2) with
      hc1 | hc2
    · obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp hc1
      have hQmem : Q ∈ ({𝔭₁, 𝔭₂, 𝔭₃} : Multiset (Ideal R)) := by
        have hQle : ({Q} : Multiset (Ideal R)) ≤ {𝔭₁, 𝔭₂, 𝔭₃} := hQ ▸ hle
        exact Multiset.mem_of_le hQle (by simp)
      have hJeq : J = Q := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hQ, Multiset.prod_singleton]
      rw [hJeq]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hQmem
      rcases hQmem with rfl | rfl | rfl
      · exact hnp₁
      · exact hnp₂
      · exact hnp₃
    · obtain ⟨Q₁, Q₂, hQ⟩ := Multiset.card_eq_two.mp hc2
      have hJeq : J = Q₁ * Q₂ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ0, hQ, Multiset.prod_pair]
      have hsub_le : ({Q₁, Q₂} : Multiset (Ideal R)) ≤ {𝔭₁, 𝔭₂, 𝔭₃} := hQ ▸ hle
      obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.mp hsub_le
      have hCcard : C.card = 1 := by
        have h3c := congrArg Multiset.card hC
        simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
          Multiset.card_singleton] at h3c
        omega
      obtain ⟨R₃, hR₃⟩ := Multiset.card_eq_one.mp hCcard
      have hR₃mem : R₃ ∈ ({𝔭₁, 𝔭₂, 𝔭₃} : Multiset (Ideal R)) := by
        rw [hC, hR₃]
        simp
      have hR₃np : ¬ R₃.IsPrincipal := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hR₃mem
        rcases hR₃mem with rfl | rfl | rfl
        · exact hnp₁
        · exact hnp₂
        · exact hnp₃
      have hR₃0 : R₃ ≠ ⊥ := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hR₃mem
        rcases hR₃mem with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
      have hprod_eq : Ideal.span ({α} : Set R) = J * R₃ := by
        have hp := congrArg Multiset.prod hC
        rw [← hnf_I, Ideal.prod_normalizedFactors_eq_self hI0, Multiset.prod_add, hR₃,
          Multiset.prod_singleton, Multiset.prod_pair, ← hJeq] at hp
        exact hp
      exact hnot_prod_prin hR₃0 hR₃np hprod_eq
  exact ⟨hcount, irreducible_of_principalDivisorCount_span_eq_two hα0 hcount⟩

/-- **Four-factor non-irreducibility counterexample**: if $\mathrm{span}\{\alpha\} =
\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$ for four nonzero prime ideals
$\mathfrak{p}_i$ such that $\mathfrak{p}_1 \mathfrak{p}_2 = \mathrm{span}\{\beta\}$ is
principal, then $\alpha$ is not irreducible (and has at least $4$ principal ideal divisors when
$\mathfrak{p}_1 \mathfrak{p}_2 \neq \mathfrak{p}_3 \mathfrak{p}_4$). -/
theorem not_irreducible_of_span_eq_mul_four_with_principal_pair {α β : R}
    {𝔭₁ 𝔭₂ 𝔭₃ 𝔭₄ : Ideal R}
    (h1 : 𝔭₁ ≠ ⊥) (hp₁ : 𝔭₁.IsPrime)
    (h2 : 𝔭₂ ≠ ⊥) (hp₂ : 𝔭₂.IsPrime)
    (h3 : 𝔭₃ ≠ ⊥) (hp₃ : 𝔭₃.IsPrime)
    (h4 : 𝔭₄ ≠ ⊥) (hp₄ : 𝔭₄.IsPrime)
    (hfac : Ideal.span ({α} : Set R) = 𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄)
    (hpair : 𝔭₁ * 𝔭₂ = Ideal.span ({β} : Set R)) :
    ¬ Irreducible α ∧
      (𝔭₁ * 𝔭₂ ≠ 𝔭₃ * 𝔭₄ →
        4 ≤ Ideal.principalDivisorCount (Ideal.span ({α} : Set R))) := by
  classical
  have h12 : 𝔭₁ * 𝔭₂ ≠ ⊥ := mul_ne_zero h1 h2
  have h34 : 𝔭₃ * 𝔭₄ ≠ ⊥ := mul_ne_zero h3 h4
  have hI0 : Ideal.span ({α} : Set R) ≠ ⊥ := hfac ▸ mul_ne_zero (mul_ne_zero h12 h3) h4
  have hItop : Ideal.span ({α} : Set R) ≠ ⊤ :=
    hfac ▸ mul_ne_top_of_ne_top (mul_ne_top_of_ne_top (mul_ne_top_of_ne_top hp₁.ne_top))
  have h12_prin : (𝔭₁ * 𝔭₂).IsPrincipal := ⟨⟨β, by rw [Ideal.submodule_span_eq, hpair]⟩⟩
  have h34_prin : (𝔭₃ * 𝔭₄).IsPrincipal := by
    have hprod : (𝔭₁ * 𝔭₂) * (𝔭₃ * 𝔭₄) = Ideal.span ({α} : Set R) := by
      rw [hfac]
      ring
    have hclass : idealClass (𝔭₁ * 𝔭₂) * idealClass (𝔭₃ * 𝔭₄) = 1 := by
      rw [← idealClass_mul h12 h34, hprod, idealClass_eq_one_iff hI0]
      exact ⟨⟨α, rfl⟩⟩
    have h12_1 : idealClass (𝔭₁ * 𝔭₂) = 1 := (idealClass_eq_one_iff h12).mpr h12_prin
    rw [h12_1, one_mul, idealClass_eq_one_iff h34] at hclass
    exact hclass
  obtain ⟨γ, hγ⟩ := h34_prin.principal
  rw [Ideal.submodule_span_eq] at hγ
  have hβγ_span : Ideal.span ({β * γ} : Set R) = Ideal.span ({α} : Set R) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hpair, ← hγ, hfac]
    ring
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hβγ_span
  have hnot_irred : ¬ Irreducible α := by
    intro hirr
    have hab : α = β * (γ * (u : R)) := by
      calc α = (β * γ) * (u : R) := hu.symm
        _ = β * (γ * (u : R)) := mul_assoc β γ (u : R)
    rcases hirr.isUnit_or_isUnit hab with hβu | hγu
    · have h12top : 𝔭₁ * 𝔭₂ = ⊤ := hpair.trans (Ideal.span_singleton_eq_top.mpr hβu)
      exact mul_ne_top_of_ne_top hp₁.ne_top h12top
    · have hγ_unit : IsUnit γ := isUnit_of_mul_isUnit_left hγu
      have h34top : 𝔭₃ * 𝔭₄ = ⊤ := hγ.trans (Ideal.span_singleton_eq_top.mpr hγ_unit)
      exact mul_ne_top_of_ne_top hp₃.ne_top h34top
  refine ⟨hnot_irred, fun hne_pairs ↦ ?_⟩
  have hfin : (Ideal.principalDivisorSet (Ideal.span ({α} : Set R))).Finite :=
    Ideal.finite_principalDivisorSet hI0
  have h12_top : 𝔭₁ * 𝔭₂ ≠ ⊤ := mul_ne_top_of_ne_top hp₁.ne_top
  have h34_top : 𝔭₃ * 𝔭₄ ≠ ⊤ := mul_ne_top_of_ne_top hp₃.ne_top
  have h12_I : 𝔭₁ * 𝔭₂ ≠ Ideal.span ({α} : Set R) := by
    intro heq
    have hnf := congrArg normalizedFactors heq
    rw [hfac, normalizedFactors_mul (mul_ne_zero h12 h3) h4, normalizedFactors_mul h12 h3,
      normalizedFactors_irreducible (Ideal.prime_of_isPrime h3 hp₃).irreducible,
      normalizedFactors_irreducible (Ideal.prime_of_isPrime h4 hp₄).irreducible] at hnf
    have hcard := congrArg Multiset.card hnf
    simp only [Multiset.card_add, Multiset.card_singleton] at hcard
    omega
  have h34_I : 𝔭₃ * 𝔭₄ ≠ Ideal.span ({α} : Set R) := by
    intro heq
    have hnf := congrArg normalizedFactors heq
    rw [hfac, normalizedFactors_mul (mul_ne_zero h12 h3) h4, normalizedFactors_mul h12 h3,
      normalizedFactors_mul h1 h2, normalizedFactors_mul h3 h4,
      normalizedFactors_irreducible (Ideal.prime_of_isPrime h1 hp₁).irreducible,
      normalizedFactors_irreducible (Ideal.prime_of_isPrime h2 hp₂).irreducible] at hnf
    have hcard := congrArg Multiset.card hnf
    simp only [Multiset.card_add, Multiset.card_singleton] at hcard
    omega
  let S : Finset (Ideal R) := {⊤, 𝔭₁ * 𝔭₂, 𝔭₃ * 𝔭₄, Ideal.span ({α} : Set R)}
  have hSsub : S ⊆ hfin.toFinset := by
    intro J hJ
    rw [Set.Finite.mem_toFinset, Ideal.mem_principalDivisorSet]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    · exact ⟨Ideal.one_eq_top (R := R) ▸ one_dvd _, ⟨⟨1, by simp⟩⟩⟩
    · exact ⟨⟨𝔭₃ * 𝔭₄, by rw [hfac]; ring⟩, h12_prin⟩
    · exact ⟨⟨𝔭₁ * 𝔭₂, by rw [hfac]; ring⟩, h34_prin⟩
    · exact ⟨dvd_rfl, ⟨⟨α, rfl⟩⟩⟩
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34_I]
    · simp [hne_pairs, h12_I]
    · simp [Ne.symm h12_top, Ne.symm h34_top, Ne.symm hItop]
  rw [principalDivisorCount_eq_card_toFinset hfin, ← hScard]
  exact Finset.card_le_card hSsub

end Irreducibility

end IsDedekindDomain

namespace NumberField.RingOfIntegers

private lemma infinite_principalDivisors_zero {K : Type*} [Field K] [NumberField K] :
    Infinite
      {J : Ideal (_root_.NumberField.RingOfIntegers K) //
        J ∣ Ideal.span ({(0 : _root_.NumberField.RingOfIntegers K)} :
          Set (_root_.NumberField.RingOfIntegers K)) ∧ J.IsPrincipal} := by
  let two : _root_.NumberField.RingOfIntegers K := 2
  have htwo0 : two ≠ 0 := by
    dsimp [two]
    norm_num
  have htwo_not_unit : ¬ IsUnit two := by
    intro hu
    have hspan_top : Ideal.span ({two} : Set (_root_.NumberField.RingOfIntegers K)) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hu
    have hnorm := congrArg Ideal.absNorm hspan_top
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_top] at hnorm
    have htwo_norm : Algebra.norm ℤ two =
        2 ^ Module.finrank ℤ (_root_.NumberField.RingOfIntegers K) := by
      dsimp [two]
      simpa using (Algebra.norm_algebraMap (R := ℤ) (S := _root_.NumberField.RingOfIntegers K) 2)
    rw [htwo_norm, Int.natAbs_pow] at hnorm
    have hrank : 0 < Module.finrank ℤ (_root_.NumberField.RingOfIntegers K) :=
      Module.finrank_pos
    have hgt : 1 < 2 ^ Module.finrank ℤ (_root_.NumberField.RingOfIntegers K) :=
      Nat.one_lt_two_pow (by omega)
    change (2 : ℤ).natAbs ^ Module.finrank ℤ (_root_.NumberField.RingOfIntegers K) = 1 at hnorm
    norm_num at hnorm
    omega
  let f : ℕ →
      {J : Ideal (_root_.NumberField.RingOfIntegers K) //
        J ∣ Ideal.span ({(0 : _root_.NumberField.RingOfIntegers K)} :
          Set (_root_.NumberField.RingOfIntegers K)) ∧ J.IsPrincipal} :=
    fun n ↦ ⟨Ideal.span ({two ^ n} : Set _), by simp, ⟨⟨two ^ n, rfl⟩⟩⟩
  have hfinj : Function.Injective f := by
    intro m n hmn
    have hspan : Ideal.span ({two ^ m} : Set _) = Ideal.span ({two ^ n} : Set _) :=
      congrArg Subtype.val hmn
    rw [Ideal.span_singleton_eq_span_singleton] at hspan
    suffices hle : ∀ {a b : ℕ}, Associated (two ^ a) (two ^ b) → a ≤ b from
      le_antisymm (hle hspan) (hle hspan.symm)
    intro a b hab
    by_contra hlt
    have hba : b ≤ a := by omega
    obtain ⟨u, hu⟩ := hab
    have hmul : two ^ b * (two ^ (a - b) * (u : _)) = two ^ b * 1 := by
      calc two ^ b * (two ^ (a - b) * (u : _)) = (two ^ b * two ^ (a - b)) * (u : _) :=
            (mul_assoc _ _ _).symm
        _ = two ^ (b + (a - b)) * (u : _) := by rw [← pow_add]
        _ = two ^ a * (u : _) := by rw [Nat.add_sub_of_le hba]
        _ = two ^ b := hu
        _ = two ^ b * 1 := (mul_one _).symm
    have h1 : two ^ (a - b) * (u : _) = 1 := mul_left_cancel₀ (pow_ne_zero b htwo0) hmul
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a - b ≠ 0)
    have hpow_unit : IsUnit (two ^ (a - b)) := isUnit_iff_exists_inv.mpr ⟨(u : _), h1⟩
    rw [hk, pow_succ'] at hpow_unit
    exact htwo_not_unit (isUnit_of_mul_isUnit_left hpow_unit)
  exact Infinite.of_injective f hfinj

/-- **Irreducibility criterion in number rings ($n(\alpha) = 2$)**: if $\alpha \in \mathcal{O}_K$
has `Ideal.principalDivisorCount (Ideal.span {α}) = 2`, then $\alpha$ is irreducible in
$\mathcal{O}_K$. -/
theorem irreducible_of_principalDivisorCount_span_eq_two {K : Type*} [Field K] [NumberField K]
    {α : _root_.NumberField.RingOfIntegers K}
    (hcount :
      Ideal.principalDivisorCount (Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K))) =
        2) :
    Irreducible α := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    have hinf := infinite_principalDivisors_zero (K := K)
    rw [Ideal.principalDivisorCount_def] at hcount
    exact absurd hcount (by rw [Nat.card_eq_zero_of_infinite]; decide)
  exact IsDedekindDomain.irreducible_of_principalDivisorCount_span_eq_two hα0 hcount

/-- **Extended-count characterization of irreducibility in number rings**: an element
$\alpha \in \mathcal{O}_K$ is irreducible if and only if
`Ideal.principalDivisorENatCount (Ideal.span {α}) = 2` in $\mathbb{N}_\infty$ (where the zero
ideal has infinite count $\top \neq 2$). -/
theorem irreducible_iff_principalDivisorENatCount_span_eq_two {K : Type*} [Field K]
    [NumberField K] {α : _root_.NumberField.RingOfIntegers K} :
    Irreducible α ↔
      Ideal.principalDivisorENatCount
          (Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K))) = 2 := by
  refine ⟨fun hirr ↦ ?_, fun hcount ↦ ?_⟩
  · rcases IsDedekindDomain.irreducible_iff_ne_zero_and_principalDivisorCount_span_eq_two.mp hirr
      with ⟨hα0, hcard⟩
    have hI0 : Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K)) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hα0
    rw [← Ideal.coe_principalDivisorCount_eq_principalDivisorENatCount hI0, hcard]
    rfl
  · have hα0 : α ≠ 0 := by
      rintro rfl
      have hinf_coe : Infinite (Ideal.principalDivisorSet
          (Ideal.span ({(0 : _root_.NumberField.RingOfIntegers K)} :
            Set (_root_.NumberField.RingOfIntegers K)))) :=
        (Equiv.infinite_iff (Equiv.subtypeEquivRight fun _ ↦
          Ideal.mem_principalDivisorSet.symm)).mp (infinite_principalDivisors_zero (K := K))
      have hinf : (Ideal.principalDivisorSet
          (Ideal.span ({(0 : _root_.NumberField.RingOfIntegers K)} :
            Set (_root_.NumberField.RingOfIntegers K)))).Infinite :=
        Set.infinite_coe_iff.mp hinf_coe
      rw [Ideal.principalDivisorENatCount_def, hinf.encard_eq] at hcount
      exact absurd hcount (by decide)
    have hI0 : Ideal.span ({α} : Set (_root_.NumberField.RingOfIntegers K)) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hα0
    rw [← Ideal.coe_principalDivisorCount_eq_principalDivisorENatCount hI0] at hcount
    exact IsDedekindDomain.irreducible_of_principalDivisorCount_span_eq_two hα0
      (by exact_mod_cast hcount)

end NumberField.RingOfIntegers

/-! ### 5. Concrete Klein-four ($C_2 \times C_2$) length-discrepancy witness -/

namespace AddCommMonoid

/-- In the Klein four-group $C_2 \times C_2 \cong \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$, the prime-class multiplicity sequence $((1,0)^2, (0,1)^2, (1,1)^1)$ admits
$5$ zero-sum subsequence tuples, with two incomparable maximal zero-sum tuples $(2, 2, 0)$ of
length $4$ and $(1, 1, 1)$ of length $3$. -/
theorem zeroSumMultCount_klein_four_example :
    let r : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]
    let e : Fin 3 → ℕ := ![2, 2, 1]
    zeroSumMultCount r e = 5 ∧
      (![2, 2, 0] ∈ zeroSumSubseqTuples r e ∧ ∑ i, ![2, 2, 0] i = 4) ∧
      (![1, 1, 1] ∈ zeroSumSubseqTuples r e ∧ ∑ i, ![1, 1, 1] i = 3) := by
  dsimp only
  rw [zeroSumMultCount_def, zeroSumSubseqTuples_eq_filter]
  decide

end AddCommMonoid

end Papers.arxiv_2605_19177

end
