module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01019.Defs

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rational Formal Power Series and Partial Fraction Decompositions

This module formalizes the rationality characterizations, denominator factorization, and canonical
partial fraction existence and uniqueness theorems over $\mathbb{C}$ from Martin Klazar's
*"The transcendence of $\mathrm{e}$ via formal power series"* (`arXiv:2601.01019v8`,
`SFtwoP.tex`, Section 2, lines 232–255) under standard Lean axioms.

Over any field $K$, a formal power series $f \in K\llbracket X \rrbracket$ is rational
(`PowerSeries.IsRational`) if and only if there exist polynomials $p, q \in K[X]$ with $q(0) = 1$
and $q(X) f(X) = p(X)$ (`isRational_iff_exists_eval_zero_eq_one`), and we may additionally assume
that $p$ and $q$ are coprime (`isRational_iff_exists_isCoprime_eval_zero_eq_one`). Over an integral
domain, the formal derivative of a rational power series is again rational
(`isRational_derivative`).

Over $\mathbb{C}$, every normalized denominator $q \in \mathbb{C}[X]$ with $q(0) = 1$ factors as
$q(X) = \prod_{j=1}^t (1 - \alpha_j X)^{m_j}$ with nonzero $\alpha_j$ and $m_j \ge 1$
(`exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one`). Every rational formal power series
$f \in \mathbb{C}\llbracket X \rrbracket$ admits a canonical partial fraction representation
`PartialFractionRep` (`exists_partialFraction_of_isRational`), and this representation is unique
(`partialFraction_unique`). In particular, if a rational series has a pole of order $1$, no
partial fraction representation of it can have either no poles or all poles of order at least $2$
(`not_all_poles_ge_two_of_pole_order_one`).

## Main declarations

* `Papers.arxiv_2601_01019.isRational_iff_exists_eval_zero_eq_one`: equivalence between
  `PowerSeries.IsRational` and normalized denominator representation $q(0) = 1$.
* `Papers.arxiv_2601_01019.isRational_iff_exists_isCoprime_eval_zero_eq_one`: equivalence
  between `PowerSeries.IsRational` and coprime normalized representation with $q(0) = 1$.
* `Papers.arxiv_2601_01019.isRational_derivative`: closure of rational power series under
  formal differentiation.
* `Papers.arxiv_2601_01019.exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one`: factorization of
  complex polynomials $q$ with $q(0) = 1$ into $\prod_{\alpha \in A} (1 - \alpha X)^{m_\alpha}$.
* `Papers.arxiv_2601_01019.exists_partialFraction_of_isRational`: existence of canonical partial
  fraction decompositions for rational series over $\mathbb{C}$.
* `Papers.arxiv_2601_01019.partialFraction_unique`,
  `Papers.arxiv_2601_01019.not_all_poles_ge_two_of_pole_order_one`: uniqueness of partial
  fraction decompositions and pole-order obstruction.

## Source correspondence

* `SFtwoP.tex` (`arXiv:2601.01019v8`, Section 2, lines 232–255):
  * Rationality via $q(0) = 1$, coprime normalization, and closure under derivatives
    (lines 232–235): `isRational_iff_exists_eval_zero_eq_one`,
    `isRational_iff_exists_isCoprime_eval_zero_eq_one`, `isRational_derivative`.
  * Factorization $q(x) = \prod_{j=1}^t (1 - \alpha_j x)^{m_j}$ (lines 243–248):
    `exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one`.
  * Existence and uniqueness of partial fraction decompositions and pole orders (lines 235–248,
    255): `exists_partialFraction_of_isRational`, `partialFraction_unique`,
    `not_all_poles_ge_two_of_pole_order_one`.

## Formalization notes

None in this module's scope.
-/

public section

namespace Papers.arxiv_2601_01019

open PowerSeries
open scoped Polynomial

/-! ### Normalized rationality and closure under derivatives -/

/-- Over a field `K`, a formal power series `f` is rational if and only if there exist polynomials
`p, q : K[X]` with `q.eval 0 = 1` and `(q : K⟦X⟧) * f = (p : K⟦X⟧)`. -/
theorem isRational_iff_exists_eval_zero_eq_one {K : Type*} [Field K] (f : K⟦X⟧) :
    f.IsRational ↔ ∃ p q : K[X], q.eval 0 = 1 ∧ (q : K⟦X⟧) * f = (p : K⟦X⟧) := by
  rw [PowerSeries.isRational_def]
  constructor
  · rintro ⟨p₀, q₀, hq₀, hmul⟩
    let k := q₀.rootMultiplicity 0
    have hqdvd : (Polynomial.X : K[X]) ^ k ∣ q₀ := by
      simpa [k] using Polynomial.pow_rootMultiplicity_dvd q₀ 0
    obtain ⟨q₁, hq₁_eq⟩ := hqdvd
    have hq₁ : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁_eq ▸ hq₀)
    have hq₁0 : q₁.eval 0 ≠ 0 := by
      intro h0
      have hXdvd : (Polynomial.X : K[X]) ∣ q₁ := by
        simpa using Polynomial.dvd_iff_isRoot.mpr h0
      have hpow : (Polynomial.X - Polynomial.C (0 : K)) ^ (k + 1) ∣ q₀ := by
        rw [Polynomial.C_0, sub_zero, pow_succ, hq₁_eq]
        exact mul_dvd_mul_left _ hXdvd
      exact Polynomial.pow_rootMultiplicity_not_dvd hq₀ 0 hpow
    have hpdvd : (Polynomial.X : K[X]) ^ k ∣ p₀ := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [← Polynomial.coeff_coe, ← hmul, hq₁_eq]
      push_cast
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hd)]
    obtain ⟨p₁, hp₁_eq⟩ := hpdvd
    have hmul₁ : (q₁ : K⟦X⟧) * f = (p₁ : K⟦X⟧) := by
      apply PowerSeries.X_pow_mul_cancel (k := k)
      have hmul' := hmul
      rw [hq₁_eq, hp₁_eq] at hmul'
      push_cast at hmul' ⊢
      rwa [← mul_assoc]
    refine ⟨Polynomial.C (q₁.eval 0)⁻¹ * p₁, Polynomial.C (q₁.eval 0)⁻¹ * q₁, ?_, ?_⟩
    · simp [inv_mul_cancel₀ hq₁0]
    · push_cast
      rw [mul_assoc, hmul₁]
  · rintro ⟨p, q, hq0, hmul⟩
    refine ⟨p, q, ?_, hmul⟩
    intro h0
    rw [h0, Polynomial.eval_zero] at hq0
    exact zero_ne_one hq0

/-- Over a field `K`, a formal power series `f` is rational if and only if there exist coprime
polynomials `p, q : K[X]` with `q.eval 0 = 1` and `(q : K⟦X⟧) * f = (p : K⟦X⟧)`. -/
theorem isRational_iff_exists_isCoprime_eval_zero_eq_one {K : Type*} [Field K] (f : K⟦X⟧) :
    f.IsRational ↔
      ∃ p q : K[X], IsCoprime p q ∧ q.eval 0 = 1 ∧ (q : K⟦X⟧) * f = (p : K⟦X⟧) := by
  classical
  constructor
  · intro hf
    obtain ⟨p₀, q₀, hq₀0, hmul₀⟩ := (isRational_iff_exists_eval_zero_eq_one f).mp hf
    let g : K[X] := EuclideanDomain.gcd p₀ q₀
    obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
    obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
    change p₀ = g * p₁ at hp₁
    change q₀ = g * q₁ at hq₁
    have hq₁_eval : g.eval 0 * q₁.eval 0 = 1 := by
      have hev := congrArg (Polynomial.eval 0) hq₁
      rw [hq₀0, Polynomial.eval_mul] at hev
      exact hev.symm
    have hg0 : g ≠ 0 := by
      intro hg
      rw [hg, Polynomial.eval_zero, zero_mul] at hq₁_eval
      exact zero_ne_one hq₁_eval
    have hq₁0 : q₁.eval 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq₁_eval
      exact zero_ne_one hq₁_eval
    have hcop₁ : IsCoprime p₁ q₁ := by
      refine ⟨EuclideanDomain.gcdA p₀ q₀, EuclideanDomain.gcdB p₀ q₀, mul_left_cancel₀ hg0 ?_⟩
      calc
        g * (EuclideanDomain.gcdA p₀ q₀ * p₁ + EuclideanDomain.gcdB p₀ q₀ * q₁)
          = g * p₁ * EuclideanDomain.gcdA p₀ q₀ + g * q₁ * EuclideanDomain.gcdB p₀ q₀ := by ring
        _ = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ := by
          rw [← hp₁, ← hq₁]
        _ = g * 1 := (EuclideanDomain.gcd_eq_gcd_ab p₀ q₀).symm.trans (mul_one g).symm
    have hmul₁ : (q₁ : K⟦X⟧) * f = (p₁ : K⟦X⟧) := by
      have hg_ps : (g : K⟦X⟧) ≠ 0 := fun h0 => hg0 (Polynomial.coe_injective K (by simpa using h0))
      apply mul_left_cancel₀ hg_ps
      have hq₀' : (q₀ : K⟦X⟧) = (g : K⟦X⟧) * (q₁ : K⟦X⟧) := by
        simpa [g] using congrArg (fun P : K[X] => (P : K⟦X⟧)) hq₁
      have hp₀' : (p₀ : K⟦X⟧) = (g : K⟦X⟧) * (p₁ : K⟦X⟧) := by
        simpa [g] using congrArg (fun P : K[X] => (P : K⟦X⟧)) hp₁
      calc
        (g : K⟦X⟧) * ((q₁ : K⟦X⟧) * f) = (q₀ : K⟦X⟧) * f := by rw [← mul_assoc, ← hq₀']
        _ = (p₀ : K⟦X⟧) := hmul₀
        _ = (g : K⟦X⟧) * (p₁ : K⟦X⟧) := hp₀'
    let c : K := (q₁.eval 0)⁻¹
    refine ⟨Polynomial.C c * p₁, Polynomial.C c * q₁, ?_, ?_, ?_⟩
    · obtain ⟨a, b, hab⟩ := hcop₁
      refine ⟨a * Polynomial.C (q₁.eval 0), b * Polynomial.C (q₁.eval 0), ?_⟩
      calc
        a * Polynomial.C (q₁.eval 0) * (Polynomial.C c * p₁) +
            b * Polynomial.C (q₁.eval 0) * (Polynomial.C c * q₁)
          = (Polynomial.C (q₁.eval 0) * Polynomial.C c) * (a * p₁ + b * q₁) := by ring
        _ = 1 := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hq₁0, Polynomial.C_1, one_mul, hab]
    · simp [c, inv_mul_cancel₀ hq₁0]
    · push_cast
      rw [mul_assoc, hmul₁]
  · rintro ⟨p, q, _, hq0, hmul⟩
    exact (isRational_iff_exists_eval_zero_eq_one f).mpr ⟨p, q, hq0, hmul⟩

/-- Over an integral domain `R`, the formal derivative of a rational formal power series is
rational. -/
theorem isRational_derivative {R : Type*} [CommRing R] [IsDomain R] {f : R⟦X⟧}
    (hf : f.IsRational) : (d⁄dX f).IsRational := by
  rw [PowerSeries.isRational_def] at hf ⊢
  obtain ⟨p, q, hq, hmul⟩ := hf
  refine ⟨q * Polynomial.derivative p - Polynomial.derivative q * p, q ^ 2, pow_ne_zero 2 hq, ?_⟩
  have hderiv := congrArg d⁄dX hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
    PowerSeries.derivative_coe] at hderiv
  push_cast
  calc
    (q : R⟦X⟧) ^ 2 * d⁄dX f
      = (q : R⟦X⟧) * ((q : R⟦X⟧) * d⁄dX f) := by ring
    _ = (q : R⟦X⟧) * ((Polynomial.derivative p : R⟦X⟧) -
          f * (Polynomial.derivative q : R⟦X⟧)) := by
        rw [← hderiv]
        ring
    _ = (q : R⟦X⟧) * (Polynomial.derivative p : R⟦X⟧) -
          (Polynomial.derivative q : R⟦X⟧) * ((q : R⟦X⟧) * f) := by ring
    _ = (q : R⟦X⟧) * (Polynomial.derivative p : R⟦X⟧) -
          (Polynomial.derivative q : R⟦X⟧) * (p : R⟦X⟧) := by rw [hmul]

/-! ### Complex denominator factorization and partial fraction existence -/

/-- Factor a complex polynomial `q` with `q.eval 0 = 1` into `C u * ∏ α ∈ A, (X - C α⁻¹) ^ n α`
with `u ≠ 0` and every `α ∈ A` nonzero. -/
private theorem factor_eval_zero_eq_one {q : ℂ[X]} (hq0 : q.eval 0 = 1) :
    ∃ (A : Finset ℂ) (u : ℂ) (n : ℂ → ℕ),
      (∀ α ∈ A, α ≠ 0) ∧ u ≠ 0 ∧
        q = Polynomial.C u * ∏ α ∈ A, (Polynomial.X - Polynomial.C α⁻¹) ^ n α := by
  classical
  have hq_ne : q ≠ 0 := fun h => by rw [h, Polynomial.eval_zero] at hq0; exact zero_ne_one hq0
  have hprod : q = Polynomial.C q.leadingCoeff *
      ∏ r ∈ q.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (q.roots.count r) := by
    rw [← Finset.prod_multiset_map_count q.roots (fun r => Polynomial.X - Polynomial.C r)]
    exact (IsAlgClosed.splits q).eq_prod_roots
  have hS0 : ∀ r ∈ q.roots.toFinset, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hroot : q.IsRoot 0 := (Polynomial.mem_roots hq_ne).mp (Multiset.mem_toFinset.mp hr)
    rw [Polynomial.IsRoot.def, hq0] at hroot
    exact one_ne_zero hroot
  let A : Finset ℂ := q.roots.toFinset.image Inv.inv
  have hA : ∀ α ∈ A, α ≠ 0 := by
    intro α hα
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hα
    exact inv_ne_zero (hS0 r hr)
  let n : ℂ → ℕ := fun α => q.roots.count (α⁻¹)
  refine ⟨A, q.leadingCoeff, n, hA, Polynomial.leadingCoeff_ne_zero.mpr hq_ne, ?_⟩
  have hrewrite :
      (∏ r ∈ q.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (q.roots.count r)) =
        ∏ α ∈ A, (Polynomial.X - Polynomial.C α⁻¹) ^ n α := by
    rw [Finset.prod_image (f := fun α => (Polynomial.X - Polynomial.C α⁻¹) ^ n α)
      (fun r₁ _ r₂ _ h => inv_injective h)]
    exact Finset.prod_congr rfl fun r _ => by simp only [n, inv_inv]
  conv_lhs => rw [hprod, hrewrite]

/-- Every complex polynomial `q` with `q.eval 0 = 1` factors as a finite product
`∏ α ∈ A, (1 - Polynomial.C α * Polynomial.X) ^ m α` with nonzero `α ∈ A` and `0 < m α`. -/
theorem exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one {q : ℂ[X]} (hq0 : q.eval 0 = 1) :
    ∃ (A : Finset ℂ) (m : ℂ → ℕ),
      (∀ α ∈ A, α ≠ 0) ∧ (∀ α ∈ A, 0 < m α) ∧
        q = ∏ α ∈ A, (1 - Polynomial.C α * Polynomial.X) ^ m α := by
  classical
  obtain ⟨A₀, u, n, hA₀, _, hq_prod⟩ := factor_eval_zero_eq_one hq0
  have hlin : ∀ α ∈ A₀,
      (Polynomial.X - Polynomial.C α⁻¹) =
        Polynomial.C (-α⁻¹) * (1 - Polynomial.C α * Polynomial.X) := by
    intro α hα
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ (hA₀ α hα)]
    simp only [map_neg, map_one]
    ring
  have hprod_rewrite :
      q = Polynomial.C (u * ∏ α ∈ A₀, (-α⁻¹) ^ n α) *
        ∏ α ∈ A₀, (1 - Polynomial.C α * Polynomial.X) ^ n α := by
    calc
      q = Polynomial.C u * ∏ α ∈ A₀, (Polynomial.X - Polynomial.C α⁻¹) ^ n α := hq_prod
      _ = Polynomial.C u * ∏ α ∈ A₀,
            (Polynomial.C ((-α⁻¹) ^ n α) * (1 - Polynomial.C α * Polynomial.X) ^ n α) := by
        congr 1
        refine Finset.prod_congr rfl fun α hα => ?_
        rw [hlin α hα, mul_pow, Polynomial.C_pow]
      _ = Polynomial.C (u * ∏ α ∈ A₀, (-α⁻¹) ^ n α) *
            ∏ α ∈ A₀, (1 - Polynomial.C α * Polynomial.X) ^ n α := by
        rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, ← mul_assoc, ← Polynomial.C_mul]
  have hcoeff1 : u * ∏ α ∈ A₀, (-α⁻¹) ^ n α = 1 := by
    have hev := congrArg (Polynomial.eval 0) hprod_rewrite
    rw [hq0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
    have hev_prod : (∏ α ∈ A₀, ((1 - Polynomial.C α * Polynomial.X) ^ n α).eval 0) = 1 :=
      Finset.prod_eq_one fun α _ => by simp
    rw [hev_prod, mul_one] at hev
    exact hev.symm
  rw [hcoeff1, Polynomial.C_1, one_mul] at hprod_rewrite
  let A : Finset ℂ := A₀.filter (fun α => 0 < n α)
  refine ⟨A, n, fun α hα => hA₀ α (Finset.filter_subset _ _ hα),
    fun α hα => (Finset.mem_filter.mp hα).2, ?_⟩
  rw [hprod_rewrite]
  refine (Finset.prod_subset (Finset.filter_subset _ A₀) fun α hα hnot => ?_).symm
  have hn0 : n α = 0 := by
    have : ¬ 0 < n α := fun hpos => hnot (Finset.mem_filter.mpr ⟨hα, hpos⟩)
    omega
  rw [hn0, pow_zero]

private theorem coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ((∑ x ∈ s, f x : ℂ[X]) : ℂ⟦X⟧) = ∑ x ∈ s, (f x : ℂ⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private theorem coeff_congr_pole (pf : PartialFractionRep) {j₁ j₂ : Fin pf.numPoles}
    (hj : j₁ = j₂) {i₁ i₂ : ℕ} (h₁ : i₁ < pf.poleOrder j₁) (h₂ : i₂ < pf.poleOrder j₂)
    (hi : i₁ = i₂) : pf.coeff j₁ ⟨i₁, h₁⟩ = pf.coeff j₂ ⟨i₂, h₂⟩ := by
  subst hj hi
  rfl

/-- Normalize an arbitrary finite sum of partial fraction terms into a canonical
`PartialFractionRep` by dropping poles whose coefficients all vanish and trimming trailing zero
coefficients at each remaining pole. -/
private theorem exists_partialFraction_of_sum (r : ℂ[X]) (A : Finset ℂ)
    (hA : ∀ α ∈ A, α ≠ 0) (N : ℂ → ℕ) (c : ℂ → ℕ → ℂ) :
    ∃ pf : PartialFractionRep,
      pf.toPowerSeries =
        (r : ℂ⟦X⟧) +
          ∑ α ∈ A, ∑ i ∈ Finset.range (N α), C (c α i) * invOneSubPowSeries α (i + 1) := by
  classical
  let act : ℂ → Finset ℕ := fun α => (Finset.range (N α)).filter (fun i => c α i ≠ 0)
  let A' : Finset ℂ := A.filter (fun α => (act α).Nonempty)
  let ord : ℂ → ℕ := fun α => if h : (act α).Nonempty then (act α).max' h + 1 else 0
  have hord_pos : ∀ α ∈ A', 0 < ord α := by
    intro α hα
    have hne : (act α).Nonempty := (Finset.mem_filter.mp hα).2
    dsimp only [ord]
    rw [dite_eq_left hne]
    exact Nat.succ_pos _
  have hord_le : ∀ α, ord α ≤ N α := by
    intro α
    dsimp only [ord]
    by_cases hne : (act α).Nonempty
    · rw [dite_eq_left hne]
      exact Finset.mem_range.mp (Finset.mem_filter.mp ((act α).max'_mem hne)).1
    · rw [dite_eq_right hne]
      exact Nat.zero_le _
  have htop_ne : ∀ α (hα : α ∈ A'), c α (ord α - 1) ≠ 0 := by
    intro α hα
    have hne : (act α).Nonempty := (Finset.mem_filter.mp hα).2
    have hsub : ord α - 1 = (act α).max' hne := by
      dsimp only [ord]
      rw [dite_eq_left hne, Nat.add_sub_cancel]
    rw [hsub]
    exact (Finset.mem_filter.mp ((act α).max'_mem hne)).2
  have hinner_eq : ∀ α,
      (∑ i ∈ Finset.range (N α), C (c α i) * invOneSubPowSeries α (i + 1)) =
        ∑ i ∈ Finset.range (ord α), C (c α i) * invOneSubPowSeries α (i + 1) := by
    intro α
    rw [← Finset.sum_subset (Finset.range_mono (hord_le α))]
    intro i hi hni
    have hci : c α i = 0 := by
      by_contra hne_c
      have hi_act : i ∈ act α := Finset.mem_filter.mpr ⟨hi, hne_c⟩
      have hne : (act α).Nonempty := ⟨i, hi_act⟩
      have hlt : i < ord α := by
        dsimp only [ord]
        rw [dite_eq_left hne]
        exact Nat.lt_succ_of_le (Finset.le_max' (act α) i hi_act)
      exact hni (Finset.mem_range.mpr hlt)
    simp [hci]
  let e : A' ≃ Fin A'.card := A'.equivFin
  refine ⟨{
    polyPart := r
    numPoles := A'.card
    poleInv := fun j => (e.symm j).1
    poleOrder := fun j => ord (e.symm j).1
    coeff := fun j i => c (e.symm j).1 i.1
    poleInv_ne_zero := fun j => hA _ (Finset.filter_subset _ _ (e.symm j).2)
    poleInv_injective := Subtype.val_injective.comp e.symm.injective
    poleOrder_pos := fun j => hord_pos _ (e.symm j).2
    topCoeff_ne_zero := fun j _ => htop_ne _ (e.symm j).2
  }, ?_⟩
  rw [PartialFractionRep.toPowerSeries_def]
  congr 1
  have hfin :
      (∑ j : Fin A'.card, ∑ i : Fin (ord (e.symm j).1),
          C (c (e.symm j).1 i.1) * invOneSubPowSeries (e.symm j).1 (i.1 + 1)) =
        ∑ α ∈ A', ∑ i ∈ Finset.range (ord α), C (c α i) * invOneSubPowSeries α (i + 1) := by
    trans ∑ x : A', ∑ i ∈ Finset.range (ord x.1), C (c x.1 i) * invOneSubPowSeries x.1 (i + 1)
    · refine Fintype.sum_equiv e.symm _ _ fun j => ?_
      exact Fin.sum_univ_eq_sum_range
        (fun i => C (c (e.symm j).1 i) * invOneSubPowSeries (e.symm j).1 (i + 1))
        (ord (e.symm j).1)
    · exact Finset.sum_coe_sort A'
        (fun α => ∑ i ∈ Finset.range (ord α), C (c α i) * invOneSubPowSeries α (i + 1))
  rw [hfin]
  have hA_eq :
      (∑ α ∈ A', ∑ i ∈ Finset.range (ord α), C (c α i) * invOneSubPowSeries α (i + 1)) =
        ∑ α ∈ A, ∑ i ∈ Finset.range (ord α), C (c α i) * invOneSubPowSeries α (i + 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ A) fun α hα hnot => ?_
    have hne : ¬ (act α).Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hα, h⟩)
    dsimp only [ord]
    rw [dite_eq_right hne]
    simp
  rw [hA_eq]
  exact Finset.sum_congr rfl fun α _ => (hinner_eq α).symm

/-- Cancellation identity used when dividing out the denominator `q = C u * ∏ α ∈ A, g α ^ n α`
in partial fraction existence. -/
private theorem denom_cancel_atom {q : ℂ[X]} {A : Finset ℂ} {g : ℂ → ℂ[X]} {n : ℂ → ℕ}
    (hg_eq : ∀ α, g α = Polynomial.X - Polynomial.C α⁻¹)
    {u : ℂ} (hu : u ≠ 0) (hq_prod : q = Polynomial.C u * ∏ β ∈ A, g β ^ n β)
    {α : ℂ} (hα : α ∈ A) (hα0 : α ≠ 0) {k : ℕ} (hkn : k ≤ n α) :
    (((g α ^ (n α - k) * ∏ β ∈ A.erase α, g β ^ n β : ℂ[X]) : ℂ⟦X⟧)) =
      (q : ℂ⟦X⟧) * (C ((-α) ^ k * u⁻¹) * invOneSubPowSeries α k) := by
  have hgα : Polynomial.C (-α) * g α = 1 - Polynomial.C α * Polynomial.X := by
    rw [hg_eq α, mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hα0]
    simp only [map_neg, map_one]
    ring
  have hpow_k : Polynomial.C ((-α) ^ k) * g α ^ k =
      (1 - Polynomial.C α * Polynomial.X) ^ k := by
    rw [Polynomial.C_pow, ← mul_pow, hgα]
  have hpoly :
      (1 - Polynomial.C α * Polynomial.X) ^ k *
          (g α ^ (n α - k) * ∏ β ∈ A.erase α, g β ^ n β) =
        Polynomial.C ((-α) ^ k * u⁻¹) * q := by
    calc
      (1 - Polynomial.C α * Polynomial.X) ^ k *
          (g α ^ (n α - k) * ∏ β ∈ A.erase α, g β ^ n β)
        = Polynomial.C ((-α) ^ k) *
            ((g α ^ k * g α ^ (n α - k)) * ∏ β ∈ A.erase α, g β ^ n β) := by
          rw [← hpow_k]
          ring
      _ = Polynomial.C ((-α) ^ k) * ∏ β ∈ A, g β ^ n β := by
          rw [← pow_add, add_tsub_cancel_of_le hkn, Finset.mul_prod_erase A (fun β => g β ^ n β) hα]
      _ = Polynomial.C ((-α) ^ k * u⁻¹) * q := by
          rw [hq_prod, Polynomial.C_mul, mul_assoc, ← mul_assoc (Polynomial.C u⁻¹),
            ← Polynomial.C_mul, inv_mul_cancel₀ hu, Polynomial.C_1, one_mul]
  have hps := congrArg (fun P : ℂ[X] => (P : ℂ⟦X⟧)) hpoly
  push_cast at hps
  calc
    (((g α ^ (n α - k) * ∏ β ∈ A.erase α, g β ^ n β : ℂ[X]) : ℂ⟦X⟧))
      = invOneSubPowSeries α k * ((1 - C α * X) ^ k *
          (((g α ^ (n α - k) * ∏ β ∈ A.erase α, g β ^ n β : ℂ[X]) : ℂ⟦X⟧))) := by
        rw [← mul_assoc, mul_comm (invOneSubPowSeries α k),
          one_sub_C_mul_X_pow_mul_invOneSubPowSeries α k, one_mul]
    _ = (q : ℂ⟦X⟧) * (C ((-α) ^ k * u⁻¹) * invOneSubPowSeries α k) := by
        push_cast
        rw [hps]
        ring

/-- Every rational formal power series over `ℂ` admits a canonical partial fraction
decomposition `PartialFractionRep`. -/
theorem exists_partialFraction_of_isRational {f : ℂ⟦X⟧} (hf : f.IsRational) :
    ∃ pf : PartialFractionRep, pf.toPowerSeries = f := by
  classical
  obtain ⟨p, q, hq0, hmul⟩ := (isRational_iff_exists_eval_zero_eq_one f).mp hf
  obtain ⟨A, u, n, hA, hu, hq_prod⟩ := factor_eval_zero_eq_one hq0
  let g : ℂ → ℂ[X] := fun α => Polynomial.X - Polynomial.C α⁻¹
  have hg_monic : ∀ α ∈ A, (g α).Monic := fun α _ => Polynomial.monic_X_sub_C α⁻¹
  have hg_cop : (A : Set ℂ).Pairwise fun α β => IsCoprime (g α) (g β) :=
    fun _ _ _ _ hab => (Polynomial.pairwise_coprime_X_sub_C inv_injective) hab
  obtain ⟨quo, rem, hdeg, hp_eq⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow p hg_monic hg_cop n
  have hrem_const : ∀ α ∈ A, ∀ j : Fin (n α),
      rem α j = Polynomial.C ((rem α j).coeff 0) := by
    intro α hα j
    have hd : (rem α j).degree < (1 : WithBot ℕ) := by
      simpa [g, Polynomial.degree_X_sub_C] using hdeg α hα j
    refine Polynomial.eq_C_of_natDegree_eq_zero ?_
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero]
    rcases hdeg_eq : (rem α j).degree with _ | d
    · exact bot_le
    · rw [hdeg_eq] at hd
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hd))
  let c : ℂ → ℕ → ℂ := fun α i =>
    if hi : i < n α then (rem α (⟨i, hi⟩ : Fin (n α)).rev).coeff 0 * (-α) ^ (i + 1) * u⁻¹
    else 0
  obtain ⟨pf, hpf⟩ := exists_partialFraction_of_sum (Polynomial.C u⁻¹ * quo) A hA n c
  refine ⟨pf, ?_⟩
  rw [hpf]
  have hq_ps_ne : (q : ℂ⟦X⟧) ≠ 0 := by
    intro h0
    have hq_zero : q = 0 := Polynomial.coe_injective ℂ (by simpa using h0)
    rw [hq_zero, Polynomial.eval_zero] at hq0
    exact zero_ne_one hq0
  apply mul_left_cancel₀ hq_ps_ne
  rw [hmul, mul_add]
  have hp_ps := congrArg (fun P : ℂ[X] => (P : ℂ⟦X⟧)) hp_eq
  rw [hp_ps]
  push_cast
  rw [coe_finset_sum]
  congr 1
  · have hprod_q : ((∏ α ∈ A, g α ^ n α : ℂ[X]) : ℂ⟦X⟧) = C u⁻¹ * (q : ℂ⟦X⟧) := by
      have h1 : (∏ α ∈ A, g α ^ n α : ℂ[X]) = Polynomial.C u⁻¹ * q := by
        rw [hq_prod, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu, Polynomial.C_1, one_mul]
      simpa using congrArg (fun P : ℂ[X] => (P : ℂ⟦X⟧)) h1
    rw [hprod_q]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [coe_finset_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
      (q : ℂ⟦X⟧) * (C (c α i) * invOneSubPowSeries α (i + 1))) (n α)]
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    set k := j.rev.1
    have hk_lt : k < n α := j.rev.isLt
    have hsub : n α - (k + 1) = j.1 := by simp only [k, Fin.val_rev]; omega
    have hrev_rev : (⟨k, hk_lt⟩ : Fin (n α)).rev = j := by
      ext; simp only [k, Fin.val_rev]; omega
    have hcancel := denom_cancel_atom (q := q) (A := A) (g := g) (n := n)
      (fun _ => rfl) hu hq_prod hα (hA α hα) (Nat.succ_le_of_lt hk_lt)
    rw [hsub] at hcancel
    rw [hrem_const α hα j, mul_assoc (Polynomial.C ((rem α j).coeff 0)), Polynomial.coe_mul,
      hcancel]
    push_cast
    dsimp only [c]
    rw [dite_eq_left hk_lt, hrev_rev, mul_assoc ((rem α j).coeff 0), map_mul]
    ring

/-! ### Uniqueness of partial fraction decompositions -/

/-- Clear denominators in `pf.toPowerSeries` against `Q = ∏ α ∈ S, (X - C α⁻¹) ^ N α` for
uniqueness of partial fraction decompositions. -/
private theorem clear_denom_partialFraction (pf : PartialFractionRep) {S : Finset ℂ}
    (hS : ∀ jp, pf.poleInv jp ∈ S) {N : ℂ → ℕ}
    (hN : ∀ jp, pf.poleOrder jp ≤ N (pf.poleInv jp)) :
    let g : ℂ → ℂ[X] := fun α => Polynomial.X - Polynomial.C α⁻¹
    let remOf : (α : ℂ) → Fin (N α) → ℂ[X] := fun α j =>
      if h : ∃ jp : Fin pf.numPoles, pf.poleInv jp = α ∧ j.rev.1 < pf.poleOrder jp
      then Polynomial.C
        (pf.coeff h.choose ⟨j.rev.1, h.choose_spec.2⟩ * (-α⁻¹) ^ (j.rev.1 + 1))
      else 0
    ((∏ α ∈ S, g α ^ N α : ℂ[X]) : ℂ⟦X⟧) * pf.toPowerSeries =
      ((pf.polyPart * ∏ α ∈ S, g α ^ N α +
        ∑ α ∈ S, ∑ j : Fin (N α), remOf α j * g α ^ j.1 * ∏ β ∈ S.erase α, g β ^ N β :
          ℂ[X]) : ℂ⟦X⟧) := by
  classical
  intro g remOf
  rw [PartialFractionRep.toPowerSeries_def, mul_add]
  push_cast
  congr 1
  · ring
  · have himg : Finset.univ.image pf.poleInv ⊆ S := by
      intro α hα
      obtain ⟨jp, _, rfl⟩ := Finset.mem_image.mp hα
      exact hS jp
    have hsum_sub :
        (∑ α ∈ S, ∑ j : Fin (N α), remOf α j * g α ^ j.1 * ∏ β ∈ S.erase α, g β ^ N β) =
          ∑ α ∈ Finset.univ.image pf.poleInv,
            ∑ j : Fin (N α), remOf α j * g α ^ j.1 * ∏ β ∈ S.erase α, g β ^ N β := by
      rw [← Finset.sum_subset himg]
      intro α _ hnot
      refine Finset.sum_eq_zero fun j _ => ?_
      have hno_jp : ¬ ∃ jp : Fin pf.numPoles,
          pf.poleInv jp = α ∧ j.rev.1 < pf.poleOrder jp := by
        rintro ⟨jp, rfl, _⟩
        exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ jp))
      simp only [remOf, dite_eq_right hno_jp, zero_mul]
    rw [hsum_sub, Finset.sum_image (fun j₁ _ j₂ _ h => pf.poleInv_injective h),
      coe_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jp _ => ?_
    set α := pf.poleInv jp
    have hα_mem : α ∈ S := hS jp
    have hα0 : α ≠ 0 := pf.poleInv_ne_zero jp
    rw [coe_finset_sum]
    conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply]
    have hsplit :
        (∑ j : Fin (N α),
          (((remOf α j.rev * g α ^ j.rev.1 * ∏ β ∈ S.erase α, g β ^ N β : ℂ[X]) : ℂ⟦X⟧))) =
          ∑ j : Fin (N α), if hj : j.1 < pf.poleOrder jp then
            ((∏ β ∈ S, g β ^ N β : ℂ[X]) : ℂ⟦X⟧) *
              (C (pf.coeff jp ⟨j.1, hj⟩) * invOneSubPowSeries α (j.1 + 1)) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < pf.poleOrder jp
      · rw [dite_eq_left hj]
        have hex : ∃ jp' : Fin pf.numPoles,
            pf.poleInv jp' = α ∧ j.rev.rev.1 < pf.poleOrder jp' := ⟨jp, rfl, by simpa using hj⟩
        have hchoose : hex.choose = jp := pf.poleInv_injective hex.choose_spec.1
        have hrem_eq : remOf α j.rev =
            Polynomial.C (pf.coeff jp ⟨j.1, hj⟩ * (-α⁻¹) ^ (j.1 + 1)) := by
          dsimp only [remOf]
          rw [dite_eq_left hex]
          simp only [Fin.rev_rev]
          congr 2
          exact coeff_congr_pole pf hchoose _ hj rfl
        have hgα : g α = Polynomial.C (-α⁻¹) * (1 - Polynomial.C α * Polynomial.X) := by
          dsimp only [g]
          rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hα0]
          simp only [map_neg, map_one]
          ring
        have hpowN : g α ^ N α =
            g α ^ j.rev.1 * Polynomial.C ((-α⁻¹) ^ (j.1 + 1)) *
              (1 - Polynomial.C α * Polynomial.X) ^ (j.1 + 1) := by
          have hexp : j.rev.1 + (j.1 + 1) = N α := by simp only [Fin.val_rev]; omega
          calc
            g α ^ N α = g α ^ j.rev.1 * g α ^ (j.1 + 1) := by conv_lhs => rw [← hexp, pow_add]
            _ = g α ^ j.rev.1 * Polynomial.C ((-α⁻¹) ^ (j.1 + 1)) *
                  (1 - Polynomial.C α * Polynomial.X) ^ (j.1 + 1) := by
                conv_lhs => arg 2; rw [hgα, mul_pow, ← Polynomial.C_pow]
                rw [mul_assoc]
        have hprodS : ∏ β ∈ S, g β ^ N β = g α ^ N α * ∏ β ∈ S.erase α, g β ^ N β :=
          (Finset.mul_prod_erase S (fun β => g β ^ N β) hα_mem).symm
        rw [hrem_eq, hprodS, hpowN]
        push_cast
        have hinv := one_sub_C_mul_X_pow_mul_invOneSubPowSeries α (j.1 + 1)
        calc
          C (pf.coeff jp ⟨j.1, hj⟩ * (-α⁻¹) ^ (j.1 + 1)) * (g α ^ j.rev.1 : ℂ⟦X⟧) *
              ((∏ β ∈ S.erase α, g β ^ N β : ℂ[X]) : ℂ⟦X⟧)
            = (g α ^ j.rev.1 : ℂ⟦X⟧) * C ((-α⁻¹) ^ (j.1 + 1)) *
                ((1 - C α * X) ^ (j.1 + 1) * invOneSubPowSeries α (j.1 + 1)) *
                ((∏ β ∈ S.erase α, g β ^ N β : ℂ[X]) : ℂ⟦X⟧) *
                C (pf.coeff jp ⟨j.1, hj⟩) := by rw [hinv, map_mul]; ring
          _ = _ := by ring
      · rw [dite_eq_right hj]
        have hno : ¬ ∃ jp' : Fin pf.numPoles,
            pf.poleInv jp' = α ∧ j.rev.rev.1 < pf.poleOrder jp' := by
          rintro ⟨jp', hjp', hlt⟩
          obtain rfl := (pf.poleInv_injective hjp').symm
          exact hj (by simpa using hlt)
        simp only [remOf, dite_eq_right hno, zero_mul, Polynomial.coe_zero]
    rw [hsplit, Fin.sum_univ_eq_sum_range (fun k => if hk : k < pf.poleOrder jp then
      ((∏ β ∈ S, g β ^ N β : ℂ[X]) : ℂ⟦X⟧) *
        (C (pf.coeff jp ⟨k, hk⟩) * invOneSubPowSeries α (k + 1)) else 0) (N α)]
    rw [← Finset.sum_subset (Finset.range_mono (hN jp))]
    · rw [Finset.mul_sum]
      exact Finset.sum_nbij (fun i : Fin (pf.poleOrder jp) => i.1)
        (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by rw [dite_eq_left i.isLt])
    · intro k _ hnk
      rw [dite_eq_right (fun hk => hnk (Finset.mem_range.mpr hk))]

private noncomputable def remPoly (pf : PartialFractionRep) (M : ℕ) (α : ℂ)
    (j : Fin M) : ℂ[X] :=
  if h : ∃ jp : Fin pf.numPoles, pf.poleInv jp = α ∧ j.rev.1 < pf.poleOrder jp
  then Polynomial.C
    (pf.coeff h.choose ⟨j.rev.1, h.choose_spec.2⟩ * (-α⁻¹) ^ (j.rev.1 + 1))
  else 0

/-- Pole inclusion and order bound deduced from equality of cleared-denominator remainders. -/
private theorem pole_mem_and_order_le_of_rem_eq {pf₁ pf₂ : PartialFractionRep}
    {S : Finset ℂ} {N : ℂ → ℕ} (hS₁ : ∀ jp, pf₁.poleInv jp ∈ S)
    (hN₁ : ∀ jp, pf₁.poleOrder jp ≤ N (pf₁.poleInv jp))
    (hrem : ∀ α ∈ S, ∀ j : Fin (N α), remPoly pf₁ (N α) α j = remPoly pf₂ (N α) α j)
    (j₁ : Fin pf₁.numPoles) :
    ∃ j₂ : Fin pf₂.numPoles,
      pf₂.poleInv j₂ = pf₁.poleInv j₁ ∧ pf₁.poleOrder j₁ ≤ pf₂.poleOrder j₂ := by
  classical
  set α := pf₁.poleInv j₁
  set m₁ := pf₁.poleOrder j₁
  have hm₁_pos : 0 < m₁ := pf₁.poleOrder_pos j₁
  let j₀ : Fin (N α) :=
    (⟨m₁ - 1, lt_of_lt_of_le (Nat.sub_lt hm₁_pos Nat.one_pos) (hN₁ j₁)⟩ : Fin (N α)).rev
  have hj₀_val : j₀.rev.1 = m₁ - 1 := by simp [j₀]
  have hex₁ : ∃ jp : Fin pf₁.numPoles, pf₁.poleInv jp = α ∧ j₀.rev.1 < pf₁.poleOrder jp :=
    ⟨j₁, rfl, by rw [hj₀_val]; exact Nat.sub_lt hm₁_pos Nat.one_pos⟩
  have hchoose₁ : hex₁.choose = j₁ := pf₁.poleInv_injective hex₁.choose_spec.1
  have hne₁ : remPoly pf₁ (N α) α j₀ ≠ 0 := by
    dsimp only [remPoly]
    rw [dite_eq_left hex₁, ne_eq, Polynomial.C_eq_zero]
    refine mul_ne_zero ?_ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pf₁.poleInv_ne_zero j₁))))
    rw [coeff_congr_pole pf₁ hchoose₁ _ (Nat.sub_lt hm₁_pos Nat.one_pos) hj₀_val]
    exact pf₁.topCoeff_ne_zero j₁ hm₁_pos
  rw [hrem α (hS₁ j₁) j₀] at hne₁
  by_cases hex₂ : ∃ jp : Fin pf₂.numPoles, pf₂.poleInv jp = α ∧ j₀.rev.1 < pf₂.poleOrder jp
  · obtain ⟨j₂, hj₂, hlt₂⟩ := hex₂
    rw [hj₀_val] at hlt₂
    exact ⟨j₂, hj₂, by omega⟩
  · dsimp only [remPoly] at hne₁
    rw [dite_eq_right hex₂] at hne₁
    exact absurd rfl hne₁

/-- Uniqueness of canonical partial fraction decompositions: if two `PartialFractionRep`s
evaluate to the same power series, they have identical polynomial parts, pole sets, pole orders,
and pole coefficients. -/
theorem partialFraction_unique {pf₁ pf₂ : PartialFractionRep}
    (h : pf₁.toPowerSeries = pf₂.toPowerSeries) :
    pf₁.polyPart = pf₂.polyPart ∧
      Set.range pf₁.poleInv = Set.range pf₂.poleInv ∧
      (∀ j₁ j₂, pf₁.poleInv j₁ = pf₂.poleInv j₂ → pf₁.poleOrder j₁ = pf₂.poleOrder j₂) ∧
      (∀ j₁ j₂, pf₁.poleInv j₁ = pf₂.poleInv j₂ → ∀ (i : ℕ)
        (hi₁ : i < pf₁.poleOrder j₁) (hi₂ : i < pf₂.poleOrder j₂),
        pf₁.coeff j₁ ⟨i, hi₁⟩ = pf₂.coeff j₂ ⟨i, hi₂⟩) := by
  classical
  let S : Finset ℂ := (Finset.univ.image pf₁.poleInv) ∪ (Finset.univ.image pf₂.poleInv)
  have hS₁ : ∀ jp, pf₁.poleInv jp ∈ S := fun jp =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ jp))
  have hS₂ : ∀ jp, pf₂.poleInv jp ∈ S := fun jp =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ jp))
  let N : ℂ → ℕ := fun α => max
    (if h : ∃ j₁, pf₁.poleInv j₁ = α then pf₁.poleOrder h.choose else 0)
    (if h : ∃ j₂, pf₂.poleInv j₂ = α then pf₂.poleOrder h.choose else 0)
  have hN₁ : ∀ jp, pf₁.poleOrder jp ≤ N (pf₁.poleInv jp) := by
    intro jp
    have hex : ∃ j₁, pf₁.poleInv j₁ = pf₁.poleInv jp := ⟨jp, rfl⟩
    simp only [N, dite_eq_left hex, pf₁.poleInv_injective hex.choose_spec]
    exact le_max_left _ _
  have hN₂ : ∀ jp, pf₂.poleOrder jp ≤ N (pf₂.poleInv jp) := by
    intro jp
    have hex : ∃ j₂, pf₂.poleInv j₂ = pf₂.poleInv jp := ⟨jp, rfl⟩
    simp only [N, dite_eq_left hex, pf₂.poleInv_injective hex.choose_spec]
    exact le_max_right _ _
  let g : ℂ → ℂ[X] := fun α => Polynomial.X - Polynomial.C α⁻¹
  have hclr₁ := clear_denom_partialFraction pf₁ hS₁ hN₁
  have hclr₂ := clear_denom_partialFraction pf₂ hS₂ hN₂
  have hpoly_eq :
      pf₁.polyPart * ∏ α ∈ S, g α ^ N α +
          ∑ α ∈ S, ∑ j : Fin (N α),
            remPoly pf₁ (N α) α j * g α ^ j.1 * ∏ β ∈ S.erase α, g β ^ N β =
        pf₂.polyPart * ∏ α ∈ S, g α ^ N α +
          ∑ α ∈ S, ∑ j : Fin (N α),
            remPoly pf₂ (N α) α j * g α ^ j.1 * ∏ β ∈ S.erase α, g β ^ N β := by
    apply Polynomial.coe_injective ℂ
    simpa only [remPoly] using (hclr₁.symm.trans (congrArg _ h)).trans hclr₂
  have hdeg : ∀ (pf : PartialFractionRep) (α : ℂ) (j : Fin (N α)),
      (remPoly pf (N α) α j).degree < (g α).degree := by
    intro pf α j
    rw [Polynomial.degree_X_sub_C]
    dsimp only [remPoly]
    by_cases hj : ∃ jp : Fin pf.numPoles, pf.poleInv jp = α ∧ j.rev.1 < pf.poleOrder jp
    · rw [dite_eq_left hj]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
    · rw [dite_eq_right hj, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 1
  obtain ⟨hpoly, hrem⟩ := Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    (fun α _ => Polynomial.monic_X_sub_C α⁻¹)
    (fun _ _ _ _ hab => (Polynomial.pairwise_coprime_X_sub_C inv_injective) hab)
    (fun α _ j => hdeg pf₁ α j) (fun α _ j => hdeg pf₂ α j) hpoly_eq
  have hrem_fun : ∀ α ∈ S, ∀ j : Fin (N α), remPoly pf₁ (N α) α j = remPoly pf₂ (N α) α j :=
    fun α hα j => congrFun (hrem α hα) j
  have h12 := pole_mem_and_order_le_of_rem_eq hS₁ hN₁ hrem_fun
  have h21 := pole_mem_and_order_le_of_rem_eq hS₂ hN₂ fun α hα j => (hrem_fun α hα j).symm
  refine ⟨hpoly, ?_, ?_, ?_⟩
  · ext α
    simp only [Set.mem_range]
    exact ⟨fun ⟨j₁, h₁⟩ => let ⟨j₂, hj₂, _⟩ := h12 j₁; ⟨j₂, h₁ ▸ hj₂⟩,
      fun ⟨j₂, h₂⟩ => let ⟨j₁, hj₁, _⟩ := h21 j₂; ⟨j₁, h₂ ▸ hj₁⟩⟩
  · intro j₁ j₂ hα
    obtain ⟨j₂', hj₂', hle₁⟩ := h12 j₁
    obtain rfl := (pf₂.poleInv_injective (hj₂'.trans hα)).symm
    obtain ⟨j₁', hj₁', hle₂⟩ := h21 j₂
    obtain rfl := (pf₁.poleInv_injective (hj₁'.trans hα.symm)).symm
    exact le_antisymm hle₁ hle₂
  · intro j₁ j₂ hα i hi₁ hi₂
    set α := pf₁.poleInv j₁
    let j₀ : Fin (N α) := (⟨i, lt_of_lt_of_le hi₁ (hN₁ j₁)⟩ : Fin (N α)).rev
    have hj₀ : j₀.rev.1 = i := by simp [j₀]
    have hex₁ : ∃ jp : Fin pf₁.numPoles, pf₁.poleInv jp = α ∧ j₀.rev.1 < pf₁.poleOrder jp :=
      ⟨j₁, rfl, by rw [hj₀]; exact hi₁⟩
    have hex₂ : ∃ jp : Fin pf₂.numPoles, pf₂.poleInv jp = α ∧ j₀.rev.1 < pf₂.poleOrder jp :=
      ⟨j₂, hα.symm, by rw [hj₀]; exact hi₂⟩
    have hc₁ : hex₁.choose = j₁ := pf₁.poleInv_injective hex₁.choose_spec.1
    have hc₂ : hex₂.choose = j₂ := pf₂.poleInv_injective (hex₂.choose_spec.1.trans hα)
    have hrem_eq := hrem_fun α (hS₁ j₁) j₀
    dsimp only [remPoly] at hrem_eq
    rw [dite_eq_left hex₁, dite_eq_left hex₂] at hrem_eq
    have hcoeff_mul :
        pf₁.coeff j₁ ⟨i, hi₁⟩ * (-α⁻¹) ^ (i + 1) =
          pf₂.coeff j₂ ⟨i, hi₂⟩ * (-α⁻¹) ^ (i + 1) := by
      have hC := Polynomial.C_injective hrem_eq
      rwa [coeff_congr_pole pf₁ hc₁ _ hi₁ hj₀, coeff_congr_pole pf₂ hc₂ _ hi₂ hj₀, hj₀] at hC
    exact mul_right_cancel₀
      (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pf₁.poleInv_ne_zero j₁)))) hcoeff_mul

/-- Crucial pole-order obstruction: if `pf₁` and `pf₂` represent the same rational power series
and `pf₁` has a pole of order `1`, then `pf₂` cannot have zero poles or have all poles of order
at least `2`. -/
theorem not_all_poles_ge_two_of_pole_order_one {pf₁ pf₂ : PartialFractionRep}
    (h : pf₁.toPowerSeries = pf₂.toPowerSeries) (h1 : ∃ j₁, pf₁.poleOrder j₁ = 1) :
    ¬ (pf₂.numPoles = 0 ∨ ∀ j₂, 2 ≤ pf₂.poleOrder j₂) := by
  rintro hbad
  obtain ⟨j₁, hj₁⟩ := h1
  obtain ⟨_, hrange, hord, _⟩ := partialFraction_unique h
  have hmem : pf₁.poleInv j₁ ∈ Set.range pf₂.poleInv := by
    rw [← hrange]
    exact Set.mem_range_self j₁
  obtain ⟨j₂, hj₂⟩ := hmem
  rcases hbad with h0 | hge2
  · exact Fin.elim0 (Fin.cast h0 j₂)
  · have hle := hge2 j₂
    rw [← hord j₁ j₂ hj₂.symm, hj₁] at hle
    omega

end Papers.arxiv_2601_01019
