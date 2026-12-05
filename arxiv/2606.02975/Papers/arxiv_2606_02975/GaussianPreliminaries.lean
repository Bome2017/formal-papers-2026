module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Chadaphorn Kodsueb, "Diagonal Condition in Multiplication
Table of Z[i] / (α)", arXiv:2606.02975 (2026-06-02),
https://arxiv.org/abs/2606.02975. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2606_02975/README.md. -/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.Zsqrtd.GaussDivision
import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Gaussian Integer Preliminaries for $\mathbb{Z}[i] / (\alpha)$

This module formalizes Section 2 ("Gaussian integers") of Chadaphorn Kodsueb,
*Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$*
(`Chadaphorn_S_Kodsueb.tex`, `arXiv:2606.02975`),
building directly on `Mathlib.NumberTheory.Zsqrtd.GaussianInt`,
`PaperLib.NumberTheory.Zsqrtd.GaussianValuation`, and
`PaperLib.NumberTheory.Zsqrtd.GaussDivision`.

## Main declarations

- **Divisibility, division algorithm, trivial factors, primes, GCD, and UFD factorization**:
  `norm_dvd_norm_of_dvd`, `exists_mul_add_and_two_mul_norm_le`,
  `forall_exists_mul_add_two_mul_norm_lt_iff`, `IsTrivialFactor`,
  `isTrivialFactor_def`, `isTrivialFactor_iff_eq`,
  `prime_of_prime_norm`, `prime_of_nat_prime_natAbs_norm`,
  `IsGaussianGcd`, `isGaussianGcd_def`,
  `exists_isGaussianGcd`, `isCoprime_iff_exists_isGaussianGcd_isUnit`,
  `dvd_or_dvd_of_irreducible_of_dvd_mul`,
  `exists_unit_mul_prod_prime_pow`.
- **Congruence modulo $\alpha$, quotient cardinality, and the $\mathbb{Z}[i] / (2 + 2i)$ cosets**:
  `ModEq`, `modEq_def`, `equivalence_modEq`,
  `modEq_iff_quotient_mk_eq`, `int_dvd_sub_iff_modEq`,
  `modEq_intCast_iff`, `quotientCard`, `quotientCard_def`,
  `quotientCard_zero`, `quotientCard_of_isUnit`,
  `finite_quotient_of_ne_zero`, `quotientCard_intCast`,
  `quotientCard_intCast_natAbs`, `quotientStarRingEquiv`,
  `quotientStarRingEquiv_mk`, `quotientStarRingEquiv_symm_mk`,
  `quotientCard_star`, `quotientCard_mul`,
  `quotientCard_eq_natAbs_norm`, `quotientCard_intCast_eq_norm`,
  `cosetRepsTwoAddTwoI`, `card_cosetRepsTwoAddTwoI`,
  `bijOn_quotient_mk_cosetRepsTwoAddTwoI`.
- **Classification of Gaussian primes**:
  `exists_nat_prime_dvd_of_prime`, `not_irreducible_natCast_iff_sq_add_sq`,
  `prime_natCast_of_not_exists_sq_add_sq`,
  `prime_natCast_of_mod_four_eq_three`,
  `eq_two_or_mod_four_eq_one_iff_exists_sq_add_sq`,
  `prime_and_not_associated_star_of_mul_star_eq_nat_prime`,
  `exists_prime_mul_star_and_not_associated_of_mod_four_eq_one`,
  `prime_iff_associated_classification`.

## Source correspondence

- **Section 2.1 (`Chadaphorn_S_Kodsueb.tex` lines 108–156)**:
  - Norm formula, Remark 2.1.1, and Theorem 2.1.2
    ($\mathcal{N}(\alpha\beta) = \mathcal{N}(\alpha)\mathcal{N}(\beta)$):
    reused from `GaussianInt.norm_eq_sq_add_sq` (`GaussianValuation`), `GaussianInt.norm_nonneg`
    (`Mathlib`), and `Zsqrtd.norm_mul` (`Mathlib`).
  - Theorem 2.1.3 (units $\{\pm 1, \pm i\}$): reused from `GaussianInt.isUnit_iff_eq`
    (`GaussianValuation`).
  - Theorem 2.1.4 (`line 125`): `norm_dvd_norm_of_dvd`.
  - Theorem 2.1.5 (`lines 127–136`): `exists_mul_add_and_two_mul_norm_le` (via
    `GaussianInt.gaussQuot`, `GaussianInt.gaussRem`, `GaussianInt.gaussQuot_mul_add_gaussRem`,
    `GaussianInt.two_mul_norm_gaussRem_le`, `GaussianInt.norm_gaussRem_lt` from `GaussDivision`),
    together with the sharp strict-half characterization
    `forall_exists_mul_add_two_mul_norm_lt_iff`.
  - Trivial factors (`line 140`): `IsTrivialFactor`,
    `isTrivialFactor_def`, `isTrivialFactor_iff_eq`.
  - Theorem 2.1.6 (`line 144`): `prime_of_prime_norm`,
    `prime_of_nat_prime_natAbs_norm`.
  - GCD and relative primality (`lines 146–152`): `IsGaussianGcd`,
    `isGaussianGcd_def`, `exists_isGaussianGcd`,
    `isCoprime_iff_exists_isGaussianGcd_isUnit`.
  - Theorem 2.1.7 (`line 154`): `dvd_or_dvd_of_irreducible_of_dvd_mul`.
  - Remark 2.1.8 (`line 156`): `exists_unit_mul_prod_prime_pow`.
- **Section 2.2 (`Chadaphorn_S_Kodsueb.tex` lines 158–203)**:
  - Congruence modulo $\alpha$ and Remark 2.2.1 (`lines 163–165`): `ModEq`,
    `modEq_def`, `equivalence_modEq`,
    `modEq_iff_quotient_mk_eq`.
  - Example 2.2.2 (`lines 177–183`): `cosetRepsTwoAddTwoI`,
    `card_cosetRepsTwoAddTwoI`, `bijOn_quotient_mk_cosetRepsTwoAddTwoI`.
  - Lemma 2.2.3 (`lines 185–189`): `int_dvd_sub_iff_modEq`,
    `modEq_intCast_iff`.
  - Quotient cardinality `quotientCard` (`lines 191–203`): `quotientCard`,
    `quotientCard_def`, `quotientCard_zero`,
    `quotientCard_of_isUnit`, `finite_quotient_of_ne_zero`.
  - Lemma 2.2.4 (`line 193`): `quotientCard_intCast`,
    `quotientCard_intCast_natAbs`.
  - Lemma 2.2.5 (`line 195`): `quotientStarRingEquiv`,
    `quotientStarRingEquiv_mk`, `quotientStarRingEquiv_symm_mk`,
    `quotientCard_star`.
  - Lemma 2.2.6 (`line 197`): `quotientCard_mul`.
  - Theorem 2.2.7 (`lines 199–203`): `quotientCard_eq_natAbs_norm`,
    `quotientCard_intCast_eq_norm`.
- **Section 2.3 (`Chadaphorn_S_Kodsueb.tex` lines 205–251)**:
  - Lemma 2.3.1 (`line 212`): `exists_nat_prime_dvd_of_prime`.
  - Theorem 2.3.2 (`line 216`): `not_irreducible_natCast_iff_sq_add_sq`.
  - Remark 2.3.3 (`line 218`): `prime_natCast_of_not_exists_sq_add_sq`.
  - Corollary 2.3.4 (`line 220`): `prime_natCast_of_mod_four_eq_three`.
  - Lemma 2.3.5 (`line 222`): `eq_two_or_mod_four_eq_one_iff_exists_sq_add_sq`.
  - Theorem 2.3.6 (`lines 224–235`):
    `prime_and_not_associated_star_of_mul_star_eq_nat_prime`,
    `exists_prime_mul_star_and_not_associated_of_mod_four_eq_one`.
  - Theorem 2.3.7 (`lines 237–251`): `prime_iff_associated_classification`.

## Formalization Notes

- **Theorem 2.1.5 (`lines 127–136`)**: The source statement writes the strict inequality
  $\mathcal{N}(\rho) < \frac{1}{2}\mathcal{N}(\beta)$, whereas the proof on line 135 yields the
  non-strict bound $\mathcal{N}(\rho) \le \frac{1}{2}\mathcal{N}(\beta)$ (equality occurs when
  $(1 + i) \mid \beta$, e.g., for $\beta = 1 + i$ and $\alpha = 1$). We formalize the repaired
  bound `2 * ρ.norm ≤ β.norm` (`exists_mul_add_and_two_mul_norm_le`) and prove
  `forall_exists_mul_add_two_mul_norm_lt_iff` characterizing the exact condition
  $(1 + i) \nmid \beta$ under which the strict inequality holds for all $\alpha$.
- **Theorem 2.3.7 (`lines 237–251`)**: The source lists $1 + i$, rational primes
  $p \equiv 3 \pmod 4$, and conjugate pairs $\pi, \bar{\pi}$ with
  $\mathcal{N}(\pi) = p \equiv 1 \pmod 4$, omitting that Gaussian primes are only classified
  *up to associates* (multiplication by units $\{\pm 1, \pm i\}$). We formalize the
  associate-invariant classification in `prime_iff_associated_classification`.
-/

@[expose] public section

namespace Papers.arxiv_2606_02975

open Zsqrtd GaussianInt

/-! ### Section 2.1: Divisibility, Division Algorithm, Trivial Factors, Primes, GCD, and UFD -/

/-- If $\beta \mid \alpha$ in $\mathbb{Z}[i]$, then $\mathrm{Nm}(\beta) \mid \mathrm{Nm}(\alpha)$ in
$\mathbb{Z}$. -/
theorem norm_dvd_norm_of_dvd {α β : GaussianInt} (h : β ∣ α) : β.norm ∣ α.norm := by
  obtain ⟨γ, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

/-- Repaired division algorithm in $\mathbb{Z}[i]$: for any $\alpha, \beta \in \mathbb{Z}[i]$ with
$\beta \ne 0$, there exist $\kappa, \rho \in \mathbb{Z}[i]$ such that
$\alpha = \beta \kappa + \rho$, $2 \mathrm{Nm}(\rho) \le \mathrm{Nm}(\beta)$, and
$\mathrm{Nm}(\rho) < \mathrm{Nm}(\beta)$. -/
theorem exists_mul_add_and_two_mul_norm_le (α : GaussianInt) {β : GaussianInt}
    (hβ : β ≠ 0) :
    ∃ κ ρ : GaussianInt, α = β * κ + ρ ∧ 2 * ρ.norm ≤ β.norm ∧ ρ.norm < β.norm :=
  ⟨gaussQuot α β, gaussRem α β, (by rw [mul_comm, gaussQuot_mul_add_gaussRem]),
    two_mul_norm_gaussRem_le α hβ, norm_gaussRem_lt α hβ⟩

/-- Sharpness of the half-norm division bound: a nonzero $\beta \in \mathbb{Z}[i]$ admits
remainders with $2 \mathrm{Nm}(\rho) < \mathrm{Nm}(\beta)$ for all $\alpha \in \mathbb{Z}[i]$ if
and only if $(1 + i) \nmid \beta$. -/
theorem forall_exists_mul_add_two_mul_norm_lt_iff {β : GaussianInt} (hβ : β ≠ 0) :
    (∀ α : GaussianInt, ∃ κ ρ : GaussianInt, α = β * κ + ρ ∧ 2 * ρ.norm < β.norm) ↔
      ¬ (⟨1, 1⟩ : GaussianInt) ∣ β := by
  refine ⟨fun h hdvd ↦ ?_, fun hndvd α ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hdvd
    have hγ0 : γ ≠ 0 := right_ne_zero_of_mul (hγ ▸ hβ)
    obtain ⟨κ, ρ, hdiv, hlt⟩ := h γ
    have hρ : ρ = γ * (1 - ⟨1, 1⟩ * κ) := by
      rw [show ρ = γ - β * κ by linear_combination -hdiv, hγ]
      ring
    have hfac_ne : (1 - (⟨1, 1⟩ : GaussianInt) * κ) ≠ 0 := by
      intro h0
      have hu : IsUnit (⟨1, 1⟩ : GaussianInt) :=
        isUnit_iff_dvd_one.mpr ⟨κ, eq_of_sub_eq_zero (neg_inj.mp (by simpa using h0)) |>.symm⟩
      have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) ⟨1, 1⟩).mpr hu
      revert h1; decide
    have hnorm_ge : γ.norm ≤ ρ.norm := by
      rw [hρ, Zsqrtd.norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg γ) (norm_pos.mpr hfac_ne)
    have hβ_norm : β.norm = 2 * γ.norm := by
      rw [hγ, Zsqrtd.norm_mul, show (⟨1, 1⟩ : GaussianInt).norm = 2 by decide]
    omega
  · obtain ⟨κ, ρ, hdiv, hle, _⟩ := exists_mul_add_and_two_mul_norm_le α hβ
    obtain ⟨k, hk⟩ := (not_one_add_i_dvd_iff_odd_norm β).mp hndvd
    exact ⟨κ, ρ, hdiv, by omega⟩

/-- A Gaussian integer $\delta$ is a trivial factor of $\gamma$ when $\delta$ is a unit or is
associated to $\gamma$. -/
def IsTrivialFactor (δ γ : GaussianInt) : Prop :=
  IsUnit δ ∨ Associated δ γ

/-- Definitional characterization of `GaussianInt.IsTrivialFactor`. -/
theorem isTrivialFactor_def (δ γ : GaussianInt) :
    IsTrivialFactor δ γ ↔ IsUnit δ ∨ Associated δ γ :=
  Iff.rfl

/-- Explicit eight-element characterization of trivial factors in $\mathbb{Z}[i]$:
$1, -1, i, -i, \gamma, -\gamma, \gamma i, -\gamma i$. -/
@[simp, grind =]
theorem isTrivialFactor_iff_eq {δ γ : GaussianInt} :
    IsTrivialFactor δ γ ↔
      δ = 1 ∨ δ = -1 ∨ δ = ⟨0, 1⟩ ∨ δ = ⟨0, -1⟩ ∨
        δ = γ ∨ δ = -γ ∨ δ = γ * ⟨0, 1⟩ ∨ δ = -γ * ⟨0, 1⟩ := by
  rw [isTrivialFactor_def, isUnit_iff_eq]
  constructor
  · rintro (hu | ⟨u, hu⟩)
    · rcases hu with rfl | rfl | rfl | rfl <;> tauto
    · have hδ : δ = γ * ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      have hinv : IsUnit ((u⁻¹ : GaussianIntˣ) : GaussianInt) := u⁻¹.isUnit
      rcases isUnit_iff_eq.mp hinv with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hδ, h])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hδ, h]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hδ, h])))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
        rw [hδ, h]
        ext <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (by tauto)
    · exact Or.inl (by tauto)
    · exact Or.inl (by tauto)
    · exact Or.inl (by tauto)
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨-1, by simp⟩
    · refine Or.inr ⟨(isUnit_iff_eq.mpr (Or.inr (Or.inr (Or.inr rfl)))).unit, ?_⟩
      ext <;> simp
    · refine Or.inr ⟨(isUnit_iff_eq.mpr (Or.inr (Or.inr (Or.inl rfl)))).unit, ?_⟩
      ext <;> simp

/-- If $|\mathrm{Nm}(\alpha)|$ is a natural prime, then $\alpha$ is prime in $\mathbb{Z}[i]$. -/
theorem prime_of_nat_prime_natAbs_norm {α : GaussianInt} (h : α.norm.natAbs.Prime) : Prime α := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu ↦ h.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), fun a b hab ↦ ?_⟩
  have hmul : a.norm.natAbs * b.norm.natAbs = α.norm.natAbs := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
  rcases (Nat.dvd_prime h).mp ⟨b.norm.natAbs, hmul.symm⟩ with ha1 | haeq
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
  · have hb1 : b.norm.natAbs = 1 :=
      mul_left_cancel₀ h.ne_zero (by simpa [haeq, mul_one] using hmul)
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

/-- If $\mathrm{Nm}(\alpha)$ is prime in $\mathbb{Z}$, then $\alpha$ is prime in
$\mathbb{Z}[i]$. -/
theorem prime_of_prime_norm {α : GaussianInt} (h : Prime α.norm) : Prime α :=
  prime_of_nat_prime_natAbs_norm (Int.prime_iff_natAbs_prime.mp h)

/-- Predicate asserting that $\delta$ is a greatest common divisor of $\alpha$ and $\beta$ in
$\mathbb{Z}[i]$. -/
def IsGaussianGcd (δ α β : GaussianInt) : Prop :=
  δ ∣ α ∧ δ ∣ β ∧ ∀ γ : GaussianInt, γ ∣ α → γ ∣ β → γ ∣ δ

/-- Definitional characterization of `GaussianInt.IsGaussianGcd`. -/
theorem isGaussianGcd_def (δ α β : GaussianInt) :
    IsGaussianGcd δ α β ↔ δ ∣ α ∧ δ ∣ β ∧ ∀ γ : GaussianInt, γ ∣ α → γ ∣ β → γ ∣ δ :=
  Iff.rfl

/-- Every pair of Gaussian integers admits a greatest common divisor in $\mathbb{Z}[i]$. -/
theorem exists_isGaussianGcd (α β : GaussianInt) : ∃ δ : GaussianInt, IsGaussianGcd δ α β :=
  ⟨EuclideanDomain.gcd α β, EuclideanDomain.gcd_dvd_left α β, EuclideanDomain.gcd_dvd_right α β,
    fun _ ↦ EuclideanDomain.dvd_gcd⟩

/-- Two Gaussian integers are coprime if and only if they admit a unit greatest common divisor. -/
theorem isCoprime_iff_exists_isGaussianGcd_isUnit {α β : GaussianInt} :
    IsCoprime α β ↔ ∃ δ : GaussianInt, IsGaussianGcd δ α β ∧ IsUnit δ := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨δ, hδ⟩ := exists_isGaussianGcd α β
    exact ⟨δ, hδ, isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right hδ.1 a)
      (dvd_mul_of_dvd_right hδ.2.1 b))⟩
  · rintro ⟨δ, hδ, hu⟩
    have hgcd_dvd : EuclideanDomain.gcd α β ∣ δ :=
      hδ.2.2 _ (EuclideanDomain.gcd_dvd_left α β) (EuclideanDomain.gcd_dvd_right α β)
    have hgcd_u : IsUnit (EuclideanDomain.gcd α β) := isUnit_of_dvd_unit hgcd_dvd hu
    obtain ⟨v, hv⟩ := hgcd_u
    refine ⟨EuclideanDomain.gcdA α β * (v⁻¹ : GaussianIntˣ),
      EuclideanDomain.gcdB α β * (v⁻¹ : GaussianIntˣ), ?_⟩
    calc
      EuclideanDomain.gcdA α β * (v⁻¹ : GaussianIntˣ) * α +
          EuclideanDomain.gcdB α β * (v⁻¹ : GaussianIntˣ) * β
        = (α * EuclideanDomain.gcdA α β + β * EuclideanDomain.gcdB α β) *
            (v⁻¹ : GaussianIntˣ) := by ring
      _ = (EuclideanDomain.gcd α β : GaussianInt) * (v⁻¹ : GaussianIntˣ) := by
            rw [EuclideanDomain.gcd_eq_gcd_ab]
      _ = (v : GaussianInt) * (v⁻¹ : GaussianIntˣ) := by rw [hv]
      _ = 1 := v.mul_inv

/-- Euclid's lemma in $\mathbb{Z}[i]$: if an irreducible $\pi$ divides $\alpha \beta$, then
$\pi \mid \alpha$ or $\pi \mid \beta$. -/
theorem dvd_or_dvd_of_irreducible_of_dvd_mul {π α β : GaussianInt} (hπ : Irreducible π)
    (h : π ∣ α * β) : π ∣ α ∨ π ∣ β :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_or_dvd h

/-- Unique prime-power factorization in $\mathbb{Z}[i]$: every nonzero $\alpha \in \mathbb{Z}[i]$
can be written as $u \prod_{i=0}^{r-1} \pi_i^{c_i}$ with $u$ a unit, $\pi_i$ pairwise
non-associated Gaussian primes, and $c_i > 0$. -/
theorem exists_unit_mul_prod_prime_pow {α : GaussianInt} (hα0 : α ≠ 0) :
    ∃ (u : GaussianInt) (r : ℕ) (π : Fin r → GaussianInt) (c : Fin r → ℕ),
      IsUnit u ∧ (∀ i, Prime (π i)) ∧ (∀ i, 0 < c i) ∧
        Pairwise (fun i j ↦ ¬ Associated (π i) (π j)) ∧ α = u * ∏ i, π i ^ c i := by
  classical
  let a : Associates GaussianInt := Associates.mk α
  have ha0 : a ≠ 0 := Associates.mk_ne_zero.mpr hα0
  let S : Finset (Associates GaussianInt) := (UniqueFactorizationMonoid.factors a).toFinset
  let e : Fin S.card ≃ S := S.equivFin.symm
  let π : Fin S.card → GaussianInt := fun i ↦ Quotient.out (e i).1
  let c : Fin S.card → ℕ := fun i ↦ (UniqueFactorizationMonoid.factors a).count (e i).1
  have hπ_mk (i : Fin S.card) : Associates.mk (π i) = (e i).1 := Quotient.out_eq (e i).1
  have hπ_prime (i : Fin S.card) : Prime (π i) := by
    have hirr : Irreducible (e i).1 :=
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toFinset.mp (e i).2)
    rw [← hπ_mk i] at hirr
    exact Associates.prime_mk.mp (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have hc_pos (i : Fin S.card) : 0 < c i :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (e i).2)
  have hpair : Pairwise (fun i j ↦ ¬ Associated (π i) (π j)) := by
    intro i j hij hassoc
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [← hπ_mk i, ← hπ_mk j]
    exact Associates.mk_eq_mk_iff_associated.mpr hassoc
  have hmk_prod : Associates.mk (∏ i, π i ^ c i) = a := by
    have h1 : Associates.mk (∏ i, π i ^ c i) = ∏ i, Associates.mk (π i) ^ c i := by
      rw [← Associates.finsetProd_mk]
      exact Finset.prod_congr rfl fun i _ ↦ Associates.mk_pow _ _
    rw [h1]
    have h2 : (∏ i, Associates.mk (π i) ^ c i) =
        ∏ p ∈ S, p ^ (UniqueFactorizationMonoid.factors a).count p := by
      calc
        (∏ i, Associates.mk (π i) ^ c i)
          = ∏ i : Fin S.card, (e i).1 ^ (UniqueFactorizationMonoid.factors a).count (e i).1 := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [hπ_mk i]
        _ = ∏ p : S, p.1 ^ (UniqueFactorizationMonoid.factors a).count p.1 :=
              Equiv.prod_comp e
                (fun p : S ↦ p.1 ^ (UniqueFactorizationMonoid.factors a).count p.1)
        _ = ∏ p ∈ S, p ^ (UniqueFactorizationMonoid.factors a).count p :=
              Finset.prod_coe_sort S
                (fun p ↦ p ^ (UniqueFactorizationMonoid.factors a).count p)
    rw [h2]
    exact associated_iff_eq.mp (UniqueFactorizationMonoid.factors_pow_count_prod ha0)
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp hmk_prod
  exact ⟨(u : GaussianInt), S.card, π, c, u.isUnit, hπ_prime, hc_pos, hpair,
    by rw [← hu, mul_comm]⟩

/-! ### Section 2.2: Congruence Modulo $\alpha$ and Quotient Ring Cardinality -/

/-- Congruence modulo $\alpha$ on $\mathbb{Z}[i]$: $\beta \equiv \gamma \pmod{\alpha}$ means
$\alpha \mid \beta - \gamma$. -/
def ModEq (α β γ : GaussianInt) : Prop :=
  α ∣ β - γ

/-- Definitional characterization of `GaussianInt.ModEq`. -/
theorem modEq_def (α β γ : GaussianInt) : ModEq α β γ ↔ α ∣ β - γ :=
  Iff.rfl

/-- Congruence modulo any $\alpha \in \mathbb{Z}[i]$ is an equivalence relation on
$\mathbb{Z}[i]$. -/
theorem equivalence_modEq (α : GaussianInt) : Equivalence (ModEq α) where
  refl x := by rw [modEq_def, sub_self]; exact dvd_zero α
  symm {x y} h := by rw [modEq_def] at h ⊢; rw [← neg_sub]; exact dvd_neg.mpr h
  trans {x y z} h1 h2 := by
    rw [modEq_def] at h1 h2 ⊢
    rw [show x - z = (x - y) + (y - z) by ring]
    exact dvd_add h1 h2

/-- Congruence modulo $\alpha$ is equivalent to equality in the quotient ring
$\mathbb{Z}[i] / (\alpha)$. -/
@[simp, grind =]
theorem modEq_iff_quotient_mk_eq {α β γ : GaussianInt} :
    ModEq α β γ ↔
      Ideal.Quotient.mk (Ideal.span {α}) β = Ideal.Quotient.mk (Ideal.span {α}) γ := by
  rw [modEq_def, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- Divisibility of a difference in $\mathbb{Z}$ agrees with congruence of integer casts in
$\mathbb{Z}[i]$. -/
theorem int_dvd_sub_iff_modEq (a b c : ℤ) :
    c ∣ a - b ↔ ModEq (c : GaussianInt) (a : GaussianInt) (b : GaussianInt) := by
  rw [modEq_def, ← Int.cast_sub, Zsqrtd.intCast_dvd_intCast]

/-- Componentwise characterization of congruence modulo an integer cast $m \in \mathbb{Z}$ in
$\mathbb{Z}[i]$. -/
theorem modEq_intCast_iff (a b c d m : ℤ) :
    ModEq (m : GaussianInt) ⟨a, b⟩ ⟨c, d⟩ ↔ m ∣ a - c ∧ m ∣ b - d := by
  rw [modEq_def, Zsqrtd.intCast_dvd]
  simp

/-- The number of cosets $|\mathbb{Z}[i] / (\alpha)|$ of the ideal $(\alpha)$. -/
noncomputable def quotientCard (α : GaussianInt) : ℕ :=
  Nat.card (GaussianInt ⧸ Ideal.span {α})

/-- Definitional formula for `GaussianInt.quotientCard`. -/
theorem quotientCard_def (α : GaussianInt) :
    quotientCard α = Nat.card (GaussianInt ⧸ Ideal.span {α}) :=
  rfl

/-- By `Nat.card` convention for infinite types, `quotientCard 0 = 0`. -/
@[simp]
theorem quotientCard_zero : quotientCard 0 = 0 := by
  rw [quotientCard_def]
  have hbot : Ideal.span {(0 : GaussianInt)} = ⊥ := by simp
  have hinf : Infinite GaussianInt := Infinite.of_injective (Int.cast : ℤ → GaussianInt)
    Int.cast_injective
  have hqinf : Infinite (GaussianInt ⧸ Ideal.span {(0 : GaussianInt)}) := by
    rw [hbot]
    exact Equiv.infinite_iff (RingEquiv.quotientBot GaussianInt).toEquiv |>.mpr hinf
  exact Nat.card_eq_zero_of_infinite

/-- For any unit $u \in \mathbb{Z}[i]^\times$, `quotientCard u = 1`. -/
theorem quotientCard_of_isUnit {u : GaussianInt} (hu : IsUnit u) : quotientCard u = 1 := by
  rw [quotientCard_def, Ideal.span_singleton_eq_top.mpr hu]
  exact Nat.card_unique

/-- For any nonzero $\alpha \in \mathbb{Z}[i]$, the quotient ring $\mathbb{Z}[i] / (\alpha)$ is
finite. -/
theorem finite_quotient_of_ne_zero {α : GaussianInt} (hα : α ≠ 0) :
    Finite (GaussianInt ⧸ Ideal.span {α}) := by
  let B : Finset (ℤ × ℤ) := Finset.Icc (-α.norm) α.norm ×ˢ Finset.Icc (-α.norm) α.norm
  let f : B → GaussianInt ⧸ Ideal.span {α} := fun p ↦ Ideal.Quotient.mk _ ⟨p.1.1, p.1.2⟩
  refine Finite.of_surjective f fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let ρ := gaussRem a α
  have hnorm_lt : ρ.norm < α.norm := norm_gaussRem_lt a hα
  have hpos : 0 ≤ α.norm := norm_nonneg α
  have hcoord_le : ∀ t : ℤ, t ^ 2 ≤ ρ.norm → |t| ≤ α.norm := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | hne
    · simpa using hpos
    · have h1 : 1 ≤ |t| := Int.add_one_le_of_lt (abs_pos.mpr hne)
      have h2 : |t| ≤ |t| * |t| := le_mul_of_one_le_right (abs_nonneg t) h1
      have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      omega
  have hre_le : |ρ.re| ≤ α.norm :=
    hcoord_le ρ.re (by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg ρ.im])
  have him_le : |ρ.im| ≤ α.norm :=
    hcoord_le ρ.im (by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg ρ.re])
  have hp : (ρ.re, ρ.im) ∈ B := by
    simp only [B, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hre_le, abs_le.mp him_le⟩
  refine ⟨⟨(ρ.re, ρ.im), hp⟩, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {α}) ρ = Ideal.Quotient.mk (Ideal.span {α}) a
  rw [← modEq_iff_quotient_mk_eq, modEq_def]
  exact ⟨-gaussQuot a α, by
    rw [show ρ - a = α * (-gaussQuot a α) by
      linear_combination gaussQuot_mul_add_gaussRem a α]⟩

/-- For any integer $m \in \mathbb{Z}$, `quotientCard (m : GaussianInt) = m.natAbs ^ 2`. -/
theorem quotientCard_intCast_natAbs (m : ℤ) : quotientCard (m : GaussianInt) = m.natAbs ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have : NeZero m.natAbs := ⟨hn⟩
    let φ : GaussianInt → ZMod m.natAbs × ZMod m.natAbs :=
      fun z ↦ ((z.re : ZMod m.natAbs), (z.im : ZMod m.natAbs))
    have hφ_well : ∀ z w : GaussianInt,
        (Submodule.quotientRel (Ideal.span {(m : GaussianInt)})).r z w → φ z = φ w := by
      intro z w h
      have hmk : Ideal.Quotient.mk (Ideal.span {(m : GaussianInt)}) z =
          Ideal.Quotient.mk (Ideal.span {(m : GaussianInt)}) w := Quotient.sound h
      rw [← modEq_iff_quotient_mk_eq, modEq_intCast_iff] at hmk
      refine Prod.ext ?_ ?_
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
          (Int.natAbs_dvd.mpr (by rw [← neg_sub]; exact dvd_neg.mpr hmk.1))
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
          (Int.natAbs_dvd.mpr (by rw [← neg_sub]; exact dvd_neg.mpr hmk.2))
    let g : (GaussianInt ⧸ Ideal.span {(m : GaussianInt)}) → ZMod m.natAbs × ZMod m.natAbs :=
      Quotient.lift φ hφ_well
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hre : (z.re : ZMod m.natAbs) = (w.re : ZMod m.natAbs) := congrArg Prod.fst hxy
        have him : (z.im : ZMod m.natAbs) = (w.im : ZMod m.natAbs) := congrArg Prod.snd hxy
        rw [← modEq_iff_quotient_mk_eq, modEq_intCast_iff]
        refine ⟨?_, ?_⟩
        · have hd := Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hre)
          rw [← neg_sub] at hd
          exact dvd_neg.mp hd
        · have hd := Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp him)
          rw [← neg_sub] at hd
          exact dvd_neg.mp hd
      · rintro ⟨a, b⟩
        refine ⟨Ideal.Quotient.mk _ ⟨(a.val : ℤ), (b.val : ℤ)⟩, ?_⟩
        change (((a.val : ℤ) : ZMod m.natAbs), ((b.val : ℤ) : ZMod m.natAbs)) = (a, b)
        exact Prod.ext (by simp) (by simp)
    rw [quotientCard_def, Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_prod,
      Nat.card_zmod, sq]

/-- For any integer $m \in \mathbb{Z}$, `(quotientCard (m : GaussianInt) : ℤ) = m ^ 2`. -/
theorem quotientCard_intCast (m : ℤ) : (quotientCard (m : GaussianInt) : ℤ) = m ^ 2 := by
  rw [quotientCard_intCast_natAbs, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

/-- Conjugation induces an explicit ring isomorphism
$\mathbb{Z}[i] / (\overline{\alpha}) \simeq+* \mathbb{Z}[i] / (\alpha)$. -/
def quotientStarRingEquiv (α : GaussianInt) :
    (GaussianInt ⧸ Ideal.span {star α}) ≃+* (GaussianInt ⧸ Ideal.span {α}) :=
  Ideal.quotientEquiv (Ideal.span {star α}) (Ideal.span {α})
    (starRingAut : RingAut GaussianInt)
    (by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, starRingAut_apply,
        star_star])

/-- Evaluation of `GaussianInt.quotientStarRingEquiv` on quotient representatives. -/
@[simp]
theorem quotientStarRingEquiv_mk (α x : GaussianInt) :
    quotientStarRingEquiv α (Ideal.Quotient.mk (Ideal.span {star α}) x) =
      Ideal.Quotient.mk (Ideal.span {α}) (star x) :=
  rfl

/-- Evaluation of `(GaussianInt.quotientStarRingEquiv α).symm` on quotient representatives. -/
@[simp]
theorem quotientStarRingEquiv_symm_mk (α x : GaussianInt) :
    (quotientStarRingEquiv α).symm (Ideal.Quotient.mk (Ideal.span {α}) x) =
      Ideal.Quotient.mk (Ideal.span {star α}) (star x) :=
  rfl

/-- Conjugation preserves the quotient cardinality:
$|\mathbb{Z}[i] / (\overline{\alpha})| = |\mathbb{Z}[i] / (\alpha)|$. -/
theorem quotientCard_star (α : GaussianInt) : quotientCard (star α) = quotientCard α :=
  Nat.card_congr (quotientStarRingEquiv α).toEquiv

/-- Multiplicativity of quotient cardinality on $\mathbb{Z}[i]$:
$|\mathbb{Z}[i] / (\alpha \beta)| = |\mathbb{Z}[i] / (\alpha)| \cdot |\mathbb{Z}[i] / (\beta)|$.
-/
theorem quotientCard_mul (α β : GaussianInt) :
    quotientCard (α * β) = quotientCard α * quotientCard β := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  let I : Ideal GaussianInt := Ideal.span {α}
  let J : Ideal GaussianInt := Ideal.span {β}
  let K : Ideal GaussianInt := Ideal.span {α * β}
  have hKI : K ≤ I := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right α β)
  let π : (GaussianInt ⧸ K) →+ (GaussianInt ⧸ I) :=
    (Ideal.Quotient.factor hKI).toAddMonoidHom
  have hπ_surj : Function.Surjective π := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk K z, rfl⟩
  have hcard_mul :
      Nat.card (GaussianInt ⧸ K) =
        Nat.card (GaussianInt ⧸ I) * Nat.card π.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv]
  let ψ : (GaussianInt ⧸ J) → π.ker := fun y ↦
    Quotient.liftOn' y
      (fun b ↦ ⟨Ideal.Quotient.mk K (α * b), by
        change π (Ideal.Quotient.mk K (α * b)) = 0
        change Ideal.Quotient.mk I (α * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_dvd]
        exact dvd_mul_right α b⟩)
      (fun b₁ b₂ h ↦ by
        apply Subtype.ext
        have hmk : Ideal.Quotient.mk J b₁ = Ideal.Quotient.mk J b₂ := Quotient.sound h
        rw [← modEq_iff_quotient_mk_eq, modEq_def] at hmk
        change Ideal.Quotient.mk K (α * b₁) = Ideal.Quotient.mk K (α * b₂)
        rw [← modEq_iff_quotient_mk_eq, modEq_def, ← mul_sub]
        exact mul_dvd_mul_left α hmk)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ hy
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have hmk : Ideal.Quotient.mk K (α * b₁) = Ideal.Quotient.mk K (α * b₂) :=
        congrArg Subtype.val hy
      rw [← modEq_iff_quotient_mk_eq, modEq_def, ← mul_sub, mul_dvd_mul_iff_left hα] at hmk
      exact modEq_iff_quotient_mk_eq.mp hmk
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hz : α ∣ z := by
        have h0 : Ideal.Quotient.mk I z = 0 := hx
        exact (Ideal.Quotient.eq_zero_iff_dvd α z).mp h0
      obtain ⟨b, rfl⟩ := hz
      exact ⟨Ideal.Quotient.mk J b, rfl⟩
  rw [quotientCard_def, quotientCard_def, quotientCard_def, hcard_mul,
    Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]

/-- For every $\alpha \in \mathbb{Z}[i]$, the quotient cardinality $|\mathbb{Z}[i] / (\alpha)|$
equals $|\mathrm{Nm}(\alpha)|$. -/
theorem quotientCard_eq_natAbs_norm (α : GaussianInt) : quotientCard α = α.norm.natAbs := by
  have hsq : quotientCard α ^ 2 = α.norm.natAbs ^ 2 := by
    calc
      quotientCard α ^ 2 = quotientCard α * quotientCard α := sq _
      _ = quotientCard α * quotientCard (star α) := by rw [quotientCard_star]
      _ = quotientCard (α * star α) := (quotientCard_mul α (star α)).symm
      _ = quotientCard (α.norm : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj]
      _ = α.norm.natAbs ^ 2 := quotientCard_intCast_natAbs α.norm
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq

/-- For every $\alpha \in \mathbb{Z}[i]$, `(quotientCard α : ℤ) = α.norm`. -/
theorem quotientCard_intCast_eq_norm (α : GaussianInt) : (quotientCard α : ℤ) = α.norm := by
  rw [quotientCard_eq_natAbs_norm, Int.natAbs_of_nonneg (norm_nonneg α)]

/-- The canonical $8$-element set of coset representatives of $\mathbb{Z}[i] / (2 + 2i)$:
$0, i, 2i, 3i, 1 + i, 1 + 2i, -1 + i, -1 + 2i$. -/
def cosetRepsTwoAddTwoI : Finset GaussianInt :=
  {0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨-1, 1⟩, ⟨-1, 2⟩}

/-- The coset-representative set `GaussianInt.cosetRepsTwoAddTwoI` has cardinality $8$. -/
theorem card_cosetRepsTwoAddTwoI : cosetRepsTwoAddTwoI.card = 8 := by decide

private lemma two_add_two_i_dvd_iff (z : GaussianInt) :
    (⟨2, 2⟩ : GaussianInt) ∣ z ↔ (4 : ℤ) ∣ z.re + z.im ∧ (4 : ℤ) ∣ z.im - z.re := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    refine ⟨⟨u, by simp; ring⟩, ⟨v, by simp; ring⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp <;> omega

/-- The quotient map $\mathbb{Z}[i] \to \mathbb{Z}[i] / (2 + 2i)$ maps `cosetRepsTwoAddTwoI`
bijectively onto $\mathbb{Z}[i] / (2 + 2i)$. -/
theorem bijOn_quotient_mk_cosetRepsTwoAddTwoI :
    Set.BijOn (Ideal.Quotient.mk (Ideal.span {(⟨2, 2⟩ : GaussianInt)}))
      (cosetRepsTwoAddTwoI : Set GaussianInt) Set.univ := by
  classical
  have hne : (⟨2, 2⟩ : GaussianInt) ≠ 0 := by decide
  have : Finite (GaussianInt ⧸ Ideal.span {(⟨2, 2⟩ : GaussianInt)}) :=
    finite_quotient_of_ne_zero hne
  let _ : Fintype (GaussianInt ⧸ Ideal.span {(⟨2, 2⟩ : GaussianInt)}) := Fintype.ofFinite _
  have hcard_q : Fintype.card (GaussianInt ⧸ Ideal.span {(⟨2, 2⟩ : GaussianInt)}) = 8 := by
    rw [← Nat.card_eq_fintype_card, ← quotientCard_def, quotientCard_eq_natAbs_norm]
    decide
  have hinj : Set.InjOn (Ideal.Quotient.mk (Ideal.span {(⟨2, 2⟩ : GaussianInt)}))
      (cosetRepsTwoAddTwoI : Set GaussianInt) := by
    intro x hx y hy hxy
    rw [← modEq_iff_quotient_mk_eq, modEq_def, two_add_two_i_dvd_iff] at hxy
    simp only [Finset.mem_coe, cosetRepsTwoAddTwoI, Finset.mem_insert,
      Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy (by decide)
  refine ⟨Set.mapsTo_univ _ _, hinj, ?_⟩
  have himg : (cosetRepsTwoAddTwoI.image
      (Ideal.Quotient.mk (Ideal.span {(⟨2, 2⟩ : GaussianInt)}))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, card_cosetRepsTwoAddTwoI, hcard_q]
  intro q _
  have hq : q ∈ cosetRepsTwoAddTwoI.image
      (Ideal.Quotient.mk (Ideal.span {(⟨2, 2⟩ : GaussianInt)})) := himg ▸ Finset.mem_univ q
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨a, ha, rfl⟩

/-! ### Section 2.3: Gaussian Primes -/

/-- Every Gaussian prime $\pi \in \mathbb{Z}[i]$ divides some rational prime $p \in \mathbb{N}$. -/
theorem exists_nat_prime_dvd_of_prime {π : GaussianInt} (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ (p : GaussianInt) := by
  let N : ℕ := π.norm.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr (mt norm_eq_zero.mp hπ.ne_zero)
  have hdvdN : π ∣ (N : GaussianInt) := ⟨star π, by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast (R := GaussianInt),
      Int.natAbs_of_nonneg (norm_nonneg π)]⟩
  have hprod : (N : GaussianInt) =
      ∏ p ∈ N.primeFactors, (p : GaussianInt) ^ N.factorization p := by
    have hN : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      Nat.prod_primeFactors_pow_factorization hN0
    conv_lhs => rw [hN]
    push_cast
    rfl
  rw [hprod] at hdvdN
  obtain ⟨p, hp, hpdvd⟩ := Prime.exists_mem_finset_dvd hπ hdvdN
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, hπ.dvd_of_dvd_pow hpdvd⟩

/-- A rational prime $p$ is reducible in $\mathbb{Z}[i]$ if and only if $p = a^2 + b^2$ for some
$a, b \in \mathbb{Z}$. -/
theorem not_irreducible_natCast_iff_sq_add_sq {p : ℕ} (hp : p.Prime) :
    ¬ Irreducible (p : GaussianInt) ↔ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 := by
  constructor
  · intro hnirr
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := sq_add_sq_of_nat_prime_of_not_irreducible p hnirr
    exact ⟨a, b, by exact_mod_cast hab.symm⟩
  · rintro ⟨a, b, hab⟩ hirr
    have hmul : (p : GaussianInt) = ⟨a, b⟩ * ⟨a, -b⟩ := by
      ext <;> simp [hab, sq]; ring
    rcases hirr.isUnit_or_isUnit hmul with hu | hu
    · have hn := (Zsqrtd.norm_eq_one_iff' (by decide) ⟨a, b⟩).mpr hu
      have hn' : a ^ 2 + b ^ 2 = 1 := by simpa [norm_eq_sq_add_sq] using hn
      have hp1 : p = 1 := by exact_mod_cast hab.trans hn'
      exact hp.ne_one hp1
    · have hn := (Zsqrtd.norm_eq_one_iff' (by decide) ⟨a, -b⟩).mpr hu
      have hn' : a ^ 2 + b ^ 2 = 1 := by simpa [norm_eq_sq_add_sq] using hn
      have hp1 : p = 1 := by exact_mod_cast hab.trans hn'
      exact hp.ne_one hp1

/-- A rational prime $p$ that cannot be written as a sum of two integer squares is a Gaussian
prime. -/
theorem prime_natCast_of_not_exists_sq_add_sq {p : ℕ} (hp : p.Prime)
    (h : ¬ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2) : Prime (p : GaussianInt) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (not_not.mp ((not_irreducible_natCast_iff_sq_add_sq hp).not.mpr h))

/-- Every rational prime $p \equiv 3 \pmod 4$ is a Gaussian prime. -/
theorem prime_natCast_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Prime (p : GaussianInt) :=
  have : Fact p.Prime := ⟨hp⟩
  prime_of_nat_prime_of_mod_four_eq_three p hp4

/-- A rational prime $p$ satisfies $p = 2$ or $p \equiv 1 \pmod 4$ if and only if
$p = a^2 + b^2$ for some $a, b \in \mathbb{Z}$. -/
theorem eq_two_or_mod_four_eq_one_iff_exists_sq_add_sq {p : ℕ} (hp : p.Prime) :
    (p = 2 ∨ p % 4 = 1) ↔ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro (rfl | hp1)
    · exact ⟨1, 1, by norm_num⟩
    · obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      exact ⟨a, b, by exact_mod_cast hab.symm⟩
  · intro h
    have hnp : ¬ Prime (p : GaussianInt) := by
      rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
      exact (not_irreducible_natCast_iff_sq_add_sq hp).mpr h
    have hp3 : p % 4 ≠ 3 := mt (prime_iff_mod_four_eq_three_of_nat_prime p).mpr hnp
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · exact Or.inr (by omega)

/-- If $p \equiv 1 \pmod 4$ is a rational prime and $(p : \mathbb{Z}[i]) = \pi \overline{\pi}$,
then $\pi$ and $\overline{\pi}$ are non-associated Gaussian primes. -/
theorem prime_and_not_associated_star_of_mul_star_eq_nat_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hπp : (p : GaussianInt) = π * star π) :
    Prime π ∧ Prime (star π) ∧ ¬ Associated π (star π) := by
  have hnorm_eq : π.norm = (p : ℤ) := by
    have hnorm_cast : (π.norm : GaussianInt) = (p : GaussianInt) := by
      rw [Zsqrtd.norm_eq_mul_conj, ← hπp]
    exact Int.cast_injective hnorm_cast
  have hπ : Prime π :=
    prime_of_nat_prime_natAbs_norm (by rw [hnorm_eq, Int.natAbs_natCast]; exact hp)
  have hπ_star : Prime (star π) :=
    prime_of_nat_prime_natAbs_norm
      (by rw [Zsqrtd.norm_conj, hnorm_eq, Int.natAbs_natCast]; exact hp)
  refine ⟨hπ, hπ_star, ?_⟩
  intro hassoc
  obtain ⟨u, hu⟩ := hassoc
  rcases isUnit_iff_eq.mp u.isUnit with hu1 | hu1 | hu1 | hu1
  · have him : π.im = 0 := by
      have := congrArg Zsqrtd.im hu
      simp [hu1] at this
      omega
    have hsq : π.re.natAbs ^ 2 = p := by
      have := hnorm_eq
      rw [norm_eq_sq_add_sq, him] at this
      zify
      simpa [sq_abs] using this
    exact hp.not_isSquare ⟨π.re.natAbs, by rw [← sq, hsq]⟩
  · have hre : π.re = 0 := by
      have := congrArg Zsqrtd.re hu
      simp [hu1] at this
      omega
    have hsq : π.im.natAbs ^ 2 = p := by
      have := hnorm_eq
      rw [norm_eq_sq_add_sq, hre] at this
      zify
      simpa [sq_abs] using this
    exact hp.not_isSquare ⟨π.im.natAbs, by rw [← sq, hsq]⟩
  · have hre_im : π.re = -π.im := by
      have := congrArg Zsqrtd.re hu
      simp [hu1] at this
      omega
    have h2 : (2 : ℤ) ∣ (p : ℤ) := by
      rw [← hnorm_eq, norm_eq_sq_add_sq, hre_im]
      exact ⟨π.im ^ 2, by ring⟩
    have h2n : 2 ∣ p := Int.natCast_dvd_natCast.mp h2
    omega
  · have hre_im : π.re = π.im := by
      have := congrArg Zsqrtd.re hu
      simp [hu1] at this
      omega
    have h2 : (2 : ℤ) ∣ (p : ℤ) := by
      rw [← hnorm_eq, norm_eq_sq_add_sq, hre_im]
      exact ⟨π.im ^ 2, by ring⟩
    have h2n : 2 ∣ p := Int.natCast_dvd_natCast.mp h2
    omega

/-- Every rational prime $p \equiv 1 \pmod 4$ factors in $\mathbb{Z}[i]$ as $p = \pi \overline{\pi}$
for a Gaussian prime $\pi$ not associated to $\overline{\pi}$. -/
theorem exists_prime_mul_star_and_not_associated_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt, Prime π ∧ (p : GaussianInt) = π * star π ∧ ¬ Associated π (star π) := by
  obtain ⟨a, b, hab⟩ := (eq_two_or_mod_four_eq_one_iff_exists_sq_add_sq hp).mp (Or.inr hp4)
  let π : GaussianInt := ⟨a, b⟩
  have hπp : (p : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_sq_add_sq]
    exact_mod_cast hab
  obtain ⟨hπ, _, hnot⟩ := prime_and_not_associated_star_of_mul_star_eq_nat_prime hp hp4 hπp
  exact ⟨π, hπ, hπp, hnot⟩

/-- Complete classification of Gaussian primes up to associates: $\pi \in \mathbb{Z}[i]$ is prime
if and only if either $\pi \sim 1 + i$, $\pi \sim p$ for a rational prime $p \equiv 3 \pmod 4$, or
$\mathrm{Nm}(\pi) = p$ for a rational prime $p \equiv 1 \pmod 4$. -/
theorem prime_iff_associated_classification {π : GaussianInt} :
    Prime π ↔
      Associated π ⟨1, 1⟩ ∨
        (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Associated π (p : GaussianInt)) ∨
        (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ π.norm = (p : ℤ)) := by
  have h11 : Prime (⟨1, 1⟩ : GaussianInt) :=
    prime_of_nat_prime_natAbs_norm (by decide)
  constructor
  · intro hπ
    obtain ⟨p, hp, hdvd⟩ := exists_nat_prime_dvd_of_prime hπ
    have hnorm_dvd : π.norm.natAbs ∣ p ^ 2 := by
      have h := norm_dvd_norm_of_dvd hdvd
      rw [Zsqrtd.norm_natCast] at h
      simpa [← sq] using Int.natAbs_dvd_natAbs.mpr h
    obtain ⟨k, hk2, hpk⟩ := (Nat.dvd_prime_pow hp).mp hnorm_dvd
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hpk
      exact hπ.not_isUnit (Zsqrtd.norm_eq_one_iff.mp hpk)
    have hnorm_cases : π.norm = (p : ℤ) ∨ π.norm = (p : ℤ) ^ 2 := by
      have hnat : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (norm_nonneg π)
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact Or.inl (by rw [← hnat, hpk, pow_one])
      · exact Or.inr (by rw [← hnat, hpk]; push_cast; rfl)
    rcases hp.eq_two_or_odd with rfl | hodd
    · refine Or.inl ?_
      have h2_eq : ((2 : ℕ) : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by decide
      have hu : IsUnit (⟨0, -1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
      have hdvd_sq : π ∣ (⟨1, 1⟩ : GaussianInt) ^ 2 := by
        rw [h2_eq] at hdvd
        exact hu.dvd_mul_left.mp hdvd
      exact (Prime.dvd_prime_iff_associated hπ h11).mp (hπ.dvd_of_dvd_pow hdvd_sq)
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · refine Or.inr (Or.inr ⟨p, hp, hp1, ?_⟩)
        rcases hnorm_cases with h | h
        · exact h
        · exfalso
          obtain ⟨γ, hγ⟩ := hdvd
          have hγ_norm : γ.norm = 1 := by
            have hmul := congrArg Zsqrtd.norm hγ
            rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, h] at hmul
            have hγ0 : 0 ≤ γ.norm := norm_nonneg γ
            have hpos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
            nlinarith
          have hassoc : Associated π (p : GaussianInt) :=
            ⟨((Zsqrtd.norm_eq_one_iff' (by decide) γ).mp hγ_norm).unit,
              by simpa using hγ.symm⟩
          have hp_prime : Prime (p : GaussianInt) := hassoc.prime hπ
          have : Fact p.Prime := ⟨hp⟩
          have := (prime_iff_mod_four_eq_three_of_nat_prime p).mp hp_prime
          omega
      · refine Or.inr (Or.inl ⟨p, hp, hp3, ?_⟩)
        exact (Prime.dvd_prime_iff_associated hπ (prime_natCast_of_mod_four_eq_three hp hp3)).mp
          hdvd
  · rintro (h | ⟨p, hp, hp3, h⟩ | ⟨p, hp, _, h⟩)
    · exact h.symm.prime h11
    · exact h.symm.prime (prime_natCast_of_mod_four_eq_three hp hp3)
    · exact prime_of_nat_prime_natAbs_norm (by rw [h, Int.natAbs_natCast]; exact hp)

end Papers.arxiv_2606_02975
