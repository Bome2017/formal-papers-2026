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

public import Papers.arxiv_2606_02975.DiagonalCondition
public import Papers.arxiv_2606_02975.GaussianPreliminaries

import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Main Results: Diagonal Condition in $\mathbb{Z}[i] / (\alpha)$

This module formalizes Section 3 ("Main results") and the Gaussian integer diagonal-condition
question from the Abstract of Chadaphorn Kodsueb,
*Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$*
(`Chadaphorn_S_Kodsueb.tex`, `arXiv:2606.02975`, 2026-06-02).

## Main declarations

- **Abstract / Section 1 on $\mathbb{Z}[i]$**:
  `not_hasDiagonalMulTable_gaussianInt`.
- **Chinese Remainder Theorem decomposition (`Theorem 3.1`, repaired)**:
  `quotientPrimePowRingEquiv`, `quotientPrimePowRingEquiv_mk`,
  `hasDiagonalMulTable_quotient_unit_mul_prod_iff`.
- **Powers of $1 + i$ (`Theorem 3.2`)**:
  `hasDiagonalMulTable_quotient_one_add_i_pow_zero`,
  `hasDiagonalMulTable_quotient_one_add_i`,
  `hasDiagonalMulTable_quotient_one_add_i_sq`,
  `not_hasDiagonalMulTable_quotient_one_add_i_pow_three`,
  `not_hasDiagonalMulTable_quotient_one_add_i_pow`,
  `hasDiagonalMulTable_quotient_one_add_i_pow_iff`.
- **Inert and split prime powers (`Lemma 3.4`, `Theorem 3.5`, `Lemma 3.6`, `Theorem 3.7`)**:
  `not_hasDiagonalMulTable_quotient_nat_prime_of_mod_four_eq_three`,
  `not_hasDiagonalMulTable_quotient_nat_prime_pow_of_mod_four_eq_three`,
  `not_hasDiagonalMulTable_quotient_of_mul_star_eq_nat_prime`,
  `not_hasDiagonalMulTable_quotient_pow_of_mul_star_eq_nat_prime`.
- **Main classification (`Theorem 3.8`)**:
  `hasDiagonalMulTable_quotient_iff`,
  `hasDiagonalMulTable_quotient_iff_of_not_isUnit`,
  `hasDiagonalMulTable_quotient_iff_mem_finset`.

## Source correspondence

All references are to `Chadaphorn_S_Kodsueb.tex`
(`arXiv:2606.02975`):
- Abstract (line 69): `not_hasDiagonalMulTable_gaussianInt`.
- Section 3, Theorem 3.1 (lines 267–271): `quotientPrimePowRingEquiv`,
  `quotientPrimePowRingEquiv_mk`, `hasDiagonalMulTable_quotient_unit_mul_prod_iff`.
- Section 3, Theorem 3.2 (lines 273–277):
  `hasDiagonalMulTable_quotient_one_add_i_pow_zero`,
  `hasDiagonalMulTable_quotient_one_add_i`,
  `hasDiagonalMulTable_quotient_one_add_i_sq`,
  `not_hasDiagonalMulTable_quotient_one_add_i_pow_three`,
  `not_hasDiagonalMulTable_quotient_one_add_i_pow`,
  `hasDiagonalMulTable_quotient_one_add_i_pow_iff`.
- Section 3, Lemma 3.4 (lines 282–286):
  `not_hasDiagonalMulTable_quotient_nat_prime_of_mod_four_eq_three`.
- Section 3, Theorem 3.5 (lines 288–292):
  `not_hasDiagonalMulTable_quotient_nat_prime_pow_of_mod_four_eq_three`.
- Section 3, Lemma 3.6 (lines 294–298):
  `not_hasDiagonalMulTable_quotient_of_mul_star_eq_nat_prime`.
- Section 3, Theorem 3.7 (lines 300–304):
  `not_hasDiagonalMulTable_quotient_pow_of_mul_star_eq_nat_prime`.
- Section 3, Theorem 3.8 (line 308): `hasDiagonalMulTable_quotient_iff`,
  `hasDiagonalMulTable_quotient_iff_of_not_isUnit`,
  `hasDiagonalMulTable_quotient_iff_mem_finset`.

## Formalization Notes

- **Theorem 3.1 (`line 267`)**: The source states $u \not\sim \pi_i$ in place of pairwise
  non-associateness $\pi_i \not\sim \pi_j$ for $i \ne j$. Both `quotientPrimePowRingEquiv`
  and `hasDiagonalMulTable_quotient_unit_mul_prod_iff` assume
  `Pairwise (fun i j ↦ ¬ Associated (π i) (π j))`.
- **Theorem 3.8 (`line 308`)**: Because $(\alpha) = (v \alpha)$ for every unit
  $v \in \mathbb{Z}[i]^\times$, $\mathbb{Z}[i]/(\alpha)$ satisfies the diagonal condition iff
  $\alpha$ is a unit or is associated to $1 + i$ or $(1 + i)^2$ (explicitly, one of the $12$
  elements $\{\pm 1, \pm i, \pm(1 + i), \pm(1 - i), \pm 2, \pm 2i\}$), formalized in
  `hasDiagonalMulTable_quotient_iff`,
  `hasDiagonalMulTable_quotient_iff_of_not_isUnit`,
  and `hasDiagonalMulTable_quotient_iff_mem_finset`.
-/

public section

namespace Papers.arxiv_2606_02975

open Zsqrtd GaussianInt

/-! ### 1. Diagonal Condition in $\mathbb{Z}[i]$ and Chinese Remainder Decomposition -/

/-- The ring of Gaussian integers $\mathbb{Z}[i]$ itself does not satisfy the diagonal
multiplication table condition, since $i \cdot (-i) = 1$ while $i \ne -i$. -/
theorem not_hasDiagonalMulTable_gaussianInt : ¬ HasDiagonalMulTable GaussianInt := by
  rw [hasDiagonalMulTable_iff]
  intro h
  have heq : (⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := h _ _ (by decide)
  exact (by decide : (⟨0, 1⟩ : GaussianInt) ≠ ⟨0, -1⟩) heq

private lemma span_singleton_eq_of_associated {α β : GaussianInt} (h : Associated α β) :
    Ideal.span {α} = Ideal.span {β} :=
  Ideal.span_singleton_eq_span_singleton.mpr h

private lemma associated_pow {a b : GaussianInt} (n : ℕ) (h : Associated a b) :
    Associated (a ^ n) (b ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [mul_pow, Units.val_pow_eq_pow_val]⟩

private lemma isCoprime_span_singleton_of_isCoprime {a b : GaussianInt} (h : IsCoprime a b) :
    IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨Ideal.span {u}, Ideal.span {v}, ?_⟩
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.one_eq_top, Ideal.eq_top_iff_one, Submodule.add_eq_sup, Submodule.mem_sup]
  exact ⟨u * a, Ideal.subset_span rfl, v * b, Ideal.subset_span rfl, huv⟩

private lemma inf_span_singleton_eq_of_isCoprime {a b : GaussianInt} (h : IsCoprime a b) :
    Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {a * b} := by
  ext x
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
  exact ⟨fun ⟨ha, hb⟩ ↦ h.mul_dvd ha hb,
    fun hab ↦ ⟨(dvd_mul_right a b).trans hab, (dvd_mul_left b a).trans hab⟩⟩

private lemma iInf_span_prime_pow_eq_span_prod {r : ℕ} {π : Fin r → GaussianInt} {c : Fin r → ℕ}
    (hπ : ∀ i, Prime (π i)) (hpair : Pairwise (fun i j ↦ ¬ Associated (π i) (π j))) :
    (⨅ i : Fin r, Ideal.span {π i ^ c i}) = Ideal.span {∏ i : Fin r, π i ^ c i} := by
  classical
  have hcop_el : Pairwise (fun i j : Fin r ↦ IsCoprime (π i ^ c i) (π j ^ c j)) := by
    intro i j hij
    have hcop_π : IsCoprime (π i) (π j) :=
      (hπ i).coprime_iff_not_dvd.mpr fun hdvd ↦
        hpair hij ((Prime.dvd_prime_iff_associated (hπ i) (hπ j)).mp hdvd)
    exact hcop_π.pow
  have hfin : ∀ s : Finset (Fin r),
      (⨅ i ∈ s, Ideal.span {π i ^ c i}) = Ideal.span {∏ i ∈ s, π i ^ c i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.iInf_insert, Finset.prod_insert ha, ih]
      have hcop_prod : IsCoprime (π a ^ c a) (∏ i ∈ s, π i ^ c i) :=
        IsCoprime.prod_right fun i hi ↦ hcop_el (ne_of_mem_of_not_mem hi ha).symm
      exact inf_span_singleton_eq_of_isCoprime hcop_prod
  simpa using hfin Finset.univ

/-- Chinese Remainder ring isomorphism
$\mathbb{Z}[i] / (u \prod_i \pi_i^{c_i}) \simeq+*
  \mathbb{Z}[i] / (u) \times \prod_i \mathbb{Z}[i] / (\pi_i^{c_i})$
for a unit $u$ and pairwise non-associated Gaussian primes $\pi_i$. -/
noncomputable def quotientPrimePowRingEquiv {r : ℕ} {u : GaussianInt}
    {π : Fin r → GaussianInt} {c : Fin r → ℕ}
    (hu : IsUnit u) (hπ : ∀ i, Prime (π i))
    (hpair : Pairwise (fun i j ↦ ¬ Associated (π i) (π j))) :
    (GaussianInt ⧸ Ideal.span {u * ∏ i, π i ^ c i}) ≃+*
      ((GaussianInt ⧸ Ideal.span {u}) ×
        ∀ i : Fin r, GaussianInt ⧸ Ideal.span {π i ^ c i}) := by
  have hcop_id : Pairwise (fun i j : Fin r ↦
      IsCoprime (Ideal.span {π i ^ c i}) (Ideal.span {π j ^ c j})) := by
    intro i j hij
    have hcop_π : IsCoprime (π i) (π j) :=
      (hπ i).coprime_iff_not_dvd.mpr fun hdvd ↦
        hpair hij ((Prime.dvd_prime_iff_associated (hπ i) (hπ j)).mp hdvd)
    exact isCoprime_span_singleton_of_isCoprime hcop_π.pow
  have hspan_eq :
      Ideal.span {u * ∏ i, π i ^ c i} = ⨅ i : Fin r, Ideal.span {π i ^ c i} := by
    rw [iInf_span_prime_pow_eq_span_prod hπ hpair]
    refine Ideal.span_singleton_eq_span_singleton.mpr ⟨hu.unit⁻¹, ?_⟩
    calc
      (u * ∏ i, π i ^ c i) * ↑(hu.unit⁻¹)
        = ((hu.unit : GaussianInt) * ↑(hu.unit⁻¹)) * ∏ i, π i ^ c i := by
            rw [IsUnit.unit_spec]; ring
      _ = ∏ i, π i ^ c i := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {u}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    exact Ideal.span_singleton_eq_top.mpr hu
  let e₁ : (GaussianInt ⧸ Ideal.span {u * ∏ i, π i ^ c i}) ≃+*
      (GaussianInt ⧸ ⨅ i : Fin r, Ideal.span {π i ^ c i}) :=
    Ideal.quotEquivOfEq hspan_eq
  let e₂ : (GaussianInt ⧸ ⨅ i : Fin r, Ideal.span {π i ^ c i}) ≃+*
      ∀ i : Fin r, GaussianInt ⧸ Ideal.span {π i ^ c i} :=
    Ideal.quotientInfRingEquivPiQuotient (fun i : Fin r ↦ Ideal.span {π i ^ c i}) hcop_id
  let e₃ : (∀ i : Fin r, GaussianInt ⧸ Ideal.span {π i ^ c i}) ≃+*
      ((GaussianInt ⧸ Ideal.span {u}) ×
        ∀ i : Fin r, GaussianInt ⧸ Ideal.span {π i ^ c i}) :=
    { toFun := fun f ↦ (0, f)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_mul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  exact (e₁.trans e₂).trans e₃

/-- Evaluation of `quotientPrimePowRingEquiv` on quotient representatives. -/
@[simp]
theorem quotientPrimePowRingEquiv_mk {r : ℕ} {u : GaussianInt}
    {π : Fin r → GaussianInt} {c : Fin r → ℕ}
    (hu : IsUnit u) (hπ : ∀ i, Prime (π i))
    (hpair : Pairwise (fun i j ↦ ¬ Associated (π i) (π j))) (z : GaussianInt) :
    quotientPrimePowRingEquiv hu hπ hpair
        (Ideal.Quotient.mk (Ideal.span {u * ∏ i, π i ^ c i}) z) =
      (Ideal.Quotient.mk (Ideal.span {u}) z,
        fun i ↦ Ideal.Quotient.mk (Ideal.span {π i ^ c i}) z) := by
  have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {u}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    exact Ideal.span_singleton_eq_top.mpr hu
  dsimp [quotientPrimePowRingEquiv]
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-- Under a prime-power factorization $\alpha = u \prod_i \pi_i^{c_i}$ with $u$ a unit and $\pi_i$
pairwise non-associated Gaussian primes, $\mathbb{Z}[i] / (\alpha)$ satisfies the diagonal
condition iff each prime-power factor $\mathbb{Z}[i] / (\pi_i^{c_i})$ does. -/
theorem hasDiagonalMulTable_quotient_unit_mul_prod_iff {r : ℕ} {u : GaussianInt}
    {π : Fin r → GaussianInt} {c : Fin r → ℕ}
    (hu : IsUnit u) (hπ : ∀ i, Prime (π i))
    (hpair : Pairwise (fun i j ↦ ¬ Associated (π i) (π j))) :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {u * ∏ i, π i ^ c i}) ↔
      ∀ i, HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {π i ^ c i}) := by
  have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {u}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    exact Ideal.span_singleton_eq_top.mpr hu
  rw [ringEquiv_hasDiagonalMulTable_iff (quotientPrimePowRingEquiv hu hπ hpair),
    hasDiagonalMulTable_prod_iff, hasDiagonalMulTable_pi_iff]
  exact and_iff_right inferInstance

/-! ### 2. Powers of $1 + i$ -/

/-- $\mathbb{Z}[i] / ((1 + i)^0)$ is trivial and satisfies the diagonal condition. -/
theorem hasDiagonalMulTable_quotient_one_add_i_pow_zero :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ 0}) := by
  have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ 0}) := by
    rw [Ideal.Quotient.subsingleton_iff, pow_zero]
    exact Ideal.span_singleton_eq_top.mpr isUnit_one
  infer_instance

/-- $\mathbb{Z}[i] / (1 + i)$ satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_quotient_one_add_i :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt)}) := by
  let I : Ideal GaussianInt := Ideal.span {(⟨1, 1⟩ : GaussianInt)}
  change HasDiagonalMulTable (GaussianInt ⧸ I)
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro q hq
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with h0 | h1
  · have hdvd : (⟨1, 1⟩ : GaussianInt) ∣ z :=
      (one_add_i_dvd_iff_even_add z).mpr (Int.even_iff.mpr h0)
    have hq0 : Ideal.Quotient.mk I z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [hq0] at hq ⊢
    obtain ⟨u, hu⟩ := hq
    have h01 : (0 : GaussianInt ⧸ I) = 1 := by
      calc
        (0 : GaussianInt ⧸ I) = 0 * ↑u⁻¹ := (zero_mul _).symm
        _ = ↑u * ↑u⁻¹ := by rw [hu]
        _ = 1 := u.mul_inv
    rw [sq, zero_mul, h01]
  · have hdvd : (⟨1, 1⟩ : GaussianInt) ∣ z - 1 := by
      rw [one_add_i_dvd_iff_even_add]
      simp only [re_sub, re_one, im_sub, im_one]
      exact Int.even_iff.mpr (by omega)
    have hq1 : Ideal.Quotient.mk I (z - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, map_one] at hq1
    rw [sub_eq_zero.mp hq1, one_pow]

/-- $\mathbb{Z}[i] / ((1 + i)^2)$ satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_quotient_one_add_i_sq :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ 2}) := by
  have h2 : Associated ((⟨1, 1⟩ : GaussianInt) ^ 2) 2 := by
    let u : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
    exact ⟨u, by decide⟩
  rw [span_singleton_eq_of_associated h2]
  let I : Ideal GaussianInt := Ideal.span {(2 : GaussianInt)}
  change HasDiagonalMulTable (GaussianInt ⧸ I)
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro q hq
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hnt : Nontrivial (GaussianInt ⧸ I) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top, isUnit_iff_eq]
    decide
  rcases Int.emod_two_eq_zero_or_one z.re with hre | hre <;>
    rcases Int.emod_two_eq_zero_or_one z.im with him | him
  · exfalso
    have hdvd : (2 : GaussianInt) ∣ z := by
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) from rfl, Zsqrtd.intCast_dvd]
      exact ⟨Int.dvd_of_emod_eq_zero hre, Int.dvd_of_emod_eq_zero him⟩
    have hq0 : Ideal.Quotient.mk I z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [hq0] at hq
    exact not_isUnit_zero hq
  · have hdvd : (2 : GaussianInt) ∣ z ^ 2 - 1 := by
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) from rfl, Zsqrtd.intCast_dvd]
      set k : ℤ := z.re / 2
      set m : ℤ := z.im / 2
      have h1 : z.re = 2 * k := by omega
      have h2' : z.im = 2 * m + 1 := by omega
      refine ⟨⟨2 * k * k - 2 * m * m - 2 * m - 1, ?_⟩, ⟨z.re * z.im, ?_⟩⟩
      · simp only [re_sub, sq, re_mul, re_one]
        rw [h1, h2']
        ring
      · simp only [im_sub, sq, im_mul, im_one]
        ring
    have hz0 : Ideal.Quotient.mk I (z ^ 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, map_pow, map_one] at hz0
    exact sub_eq_zero.mp hz0
  · have hdvd : (2 : GaussianInt) ∣ z ^ 2 - 1 := by
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) from rfl, Zsqrtd.intCast_dvd]
      set k : ℤ := z.re / 2
      set m : ℤ := z.im / 2
      have h1 : z.re = 2 * k + 1 := by omega
      have h2' : z.im = 2 * m := by omega
      refine ⟨⟨2 * k * k + 2 * k - 2 * m * m, ?_⟩, ⟨z.re * z.im, ?_⟩⟩
      · simp only [re_sub, sq, re_mul, re_one]
        rw [h1, h2']
        ring
      · simp only [im_sub, sq, im_mul, im_one]
        ring
    have hz0 : Ideal.Quotient.mk I (z ^ 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, map_pow, map_one] at hz0
    exact sub_eq_zero.mp hz0
  · exfalso
    let w : GaussianInt ⧸ I := Ideal.Quotient.mk I ⟨1, 1⟩
    have hmul0 : Ideal.Quotient.mk I z * w = 0 := by
      rw [← map_mul]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) from rfl, Zsqrtd.intCast_dvd]
      refine ⟨⟨(z.re - z.im) / 2, ?_⟩, ⟨(z.re + z.im) / 2, ?_⟩⟩
      · simp only [re_mul]
        omega
      · simp only [im_mul]
        omega
    obtain ⟨u, hu⟩ := hq
    have hw0 : w = 0 := by
      calc
        w = (↑u⁻¹ * ↑u) * w := by rw [u.inv_mul, one_mul]
        _ = ↑u⁻¹ * (Ideal.Quotient.mk I z * w) := by rw [hu, mul_assoc]
        _ = 0 := by rw [hmul0, mul_zero]
    have hdvd11 : (2 : GaussianInt) ∣ ⟨1, 1⟩ :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hw0)
    exact absurd (norm_dvd_norm_of_dvd hdvd11) (by decide)

private lemma not_one_add_i_pow_three_dvd_neg_two_add_i_sq_sub_one :
    ¬ ((⟨1, 1⟩ : GaussianInt) ^ 3 ∣ (⟨-2, 1⟩ : GaussianInt) ^ 2 - 1) := by
  intro hdvd
  exact absurd (norm_dvd_norm_of_dvd hdvd) (by decide)

/-- $\mathbb{Z}[i] / ((1 + i)^3)$ fails the diagonal multiplication table condition, witnessed by
$-2 + i$. -/
theorem not_hasDiagonalMulTable_quotient_one_add_i_pow_three :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ 3}) := by
  intro h
  have hcop : IsCoprime (⟨-2, 1⟩ : GaussianInt) ((⟨1, 1⟩ : GaussianInt) ^ 3) := by
    have h11 : Prime (⟨1, 1⟩ : GaussianInt) :=
      prime_of_nat_prime_natAbs_norm (by decide)
    have hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ ⟨-2, 1⟩ := fun hdvd ↦
      absurd (norm_dvd_norm_of_dvd hdvd) (by decide)
    exact (h11.coprime_iff_not_dvd.mpr hndvd).symm.pow_right
  exact not_one_add_i_pow_three_dvd_neg_two_add_i_sq_sub_one
    (dvd_sq_sub_one_of_hasDiagonalMulTable_quotient hcop)

/-- For every $n \ge 3$, $\mathbb{Z}[i] / ((1 + i)^n)$ does not satisfy the diagonal
multiplication table condition. -/
theorem not_hasDiagonalMulTable_quotient_one_add_i_pow {n : ℕ} (hn : 3 ≤ n) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ n}) := by
  intro h
  have hcop : IsCoprime (⟨-2, 1⟩ : GaussianInt) ((⟨1, 1⟩ : GaussianInt) ^ n) := by
    have h11 : Prime (⟨1, 1⟩ : GaussianInt) :=
      prime_of_nat_prime_natAbs_norm (by decide)
    have hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ ⟨-2, 1⟩ := fun hdvd ↦
      absurd (norm_dvd_norm_of_dvd hdvd) (by decide)
    exact (h11.coprime_iff_not_dvd.mpr hndvd).symm.pow_right
  have hdvd_n : (⟨1, 1⟩ : GaussianInt) ^ n ∣ (⟨-2, 1⟩ : GaussianInt) ^ 2 - 1 :=
    dvd_sq_sub_one_of_hasDiagonalMulTable_quotient hcop
  exact not_one_add_i_pow_three_dvd_neg_two_add_i_sq_sub_one
    ((pow_dvd_pow (⟨1, 1⟩ : GaussianInt) hn).trans hdvd_n)

/-- Exact characterization for powers of $1 + i$: $\mathbb{Z}[i] / ((1 + i)^n)$ satisfies the
diagonal multiplication table condition iff $n \le 2$. -/
theorem hasDiagonalMulTable_quotient_one_add_i_pow_iff (n : ℕ) :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ n}) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hgt
    exact not_hasDiagonalMulTable_quotient_one_add_i_pow (by omega : 3 ≤ n) h
  · intro hle
    interval_cases n
    · exact hasDiagonalMulTable_quotient_one_add_i_pow_zero
    · rw [pow_one]
      exact hasDiagonalMulTable_quotient_one_add_i
    · exact hasDiagonalMulTable_quotient_one_add_i_sq

/-! ### 3. Inert Primes $p \equiv 3 \pmod 4$ and Split Primes $p \equiv 1 \pmod 4$ -/

private lemma not_hasDiagonalMulTable_quotient_of_prime_of_four_le_norm {π : GaussianInt}
    (hπ : Prime π) (hnorm : 4 ≤ π.norm.natAbs) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {π}) := by
  classical
  have hmax : (Ideal.span {π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hπ)
  let _ : Field (GaussianInt ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  have hfin : Finite (GaussianInt ⧸ Ideal.span {π}) :=
    finite_quotient_of_ne_zero hπ.ne_zero
  let _ : Fintype (GaussianInt ⧸ Ideal.span {π}) := Fintype.ofFinite _
  have hcard : Nat.card (GaussianInt ⧸ Ideal.span {π})ˣ = π.norm.natAbs - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      ← quotientCard_def, quotientCard_eq_natAbs_norm]
  exact not_hasDiagonalMulTable_of_isCyclic_units (by omega : 3 ≤ Nat.card _)

/-- For any rational prime $p \equiv 3 \pmod 4$, $\mathbb{Z}[i] / (p)$ does not satisfy the
diagonal multiplication table condition. -/
theorem not_hasDiagonalMulTable_quotient_nat_prime_of_mod_four_eq_three {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(p : GaussianInt)}) := by
  have hπ : Prime (p : GaussianInt) := prime_natCast_of_mod_four_eq_three hp hp4
  have hnorm : 4 ≤ (p : GaussianInt).norm.natAbs := by
    rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]
    have := hp.two_le
    have : 3 ≤ p := by omega
    nlinarith
  exact not_hasDiagonalMulTable_quotient_of_prime_of_four_le_norm hπ hnorm

/-- For any rational prime $p \equiv 3 \pmod 4$ and $n \ge 1$ (in particular $n \ge 2$),
$\mathbb{Z}[i] / (p^n)$ does not satisfy the diagonal multiplication table condition. -/
theorem not_hasDiagonalMulTable_quotient_nat_prime_pow_of_mod_four_eq_three {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(p : GaussianInt) ^ n}) :=
  not_hasDiagonalMulTable_quotient_pow_of_not_quotient_prime
    (prime_natCast_of_mod_four_eq_three hp hp4) hn
    (not_hasDiagonalMulTable_quotient_nat_prime_of_mod_four_eq_three hp hp4)

/-- For any rational prime $p \equiv 1 \pmod 4$ factoring in $\mathbb{Z}[i]$ as
$p = \pi \overline{\pi}$, neither $\mathbb{Z}[i] / (\pi)$ nor $\mathbb{Z}[i] / (\overline{\pi})$
satisfies the diagonal multiplication table condition. -/
theorem not_hasDiagonalMulTable_quotient_of_mul_star_eq_nat_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hπp : (p : GaussianInt) = π * star π) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {π}) ∧
      ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {star π}) := by
  obtain ⟨hπ, hπs, _⟩ := prime_and_not_associated_star_of_mul_star_eq_nat_prime hp hp4 hπp
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hnorm : π.norm.natAbs = p := by
    have hnorm_cast : (π.norm : GaussianInt) = (p : GaussianInt) := by
      rw [Zsqrtd.norm_eq_mul_conj, ← hπp]
    have hnorm_eq : π.norm = (p : ℤ) := Int.cast_injective hnorm_cast
    rw [hnorm_eq, Int.natAbs_natCast]
  have hnorm_s : (star π).norm.natAbs = p := by
    rw [Zsqrtd.norm_conj, hnorm]
  exact ⟨not_hasDiagonalMulTable_quotient_of_prime_of_four_le_norm hπ (by omega),
    not_hasDiagonalMulTable_quotient_of_prime_of_four_le_norm hπs (by omega)⟩

/-- For any rational prime $p \equiv 1 \pmod 4$ with $p = \pi \overline{\pi}$ and $n \ge 1$ (in
particular $n \ge 2$), neither $\mathbb{Z}[i] / (\pi^n)$ nor
$\mathbb{Z}[i] / (\overline{\pi}^n)$ satisfies the diagonal multiplication table condition. -/
theorem not_hasDiagonalMulTable_quotient_pow_of_mul_star_eq_nat_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hπp : (p : GaussianInt) = π * star π)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {π ^ n}) ∧
      ¬ HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(star π) ^ n}) := by
  obtain ⟨hπ, hπs, _⟩ := prime_and_not_associated_star_of_mul_star_eq_nat_prime hp hp4 hπp
  obtain ⟨hnot1, hnot2⟩ := not_hasDiagonalMulTable_quotient_of_mul_star_eq_nat_prime hp hp4 hπp
  exact ⟨not_hasDiagonalMulTable_quotient_pow_of_not_quotient_prime hπ hn hnot1,
    not_hasDiagonalMulTable_quotient_pow_of_not_quotient_prime hπs hn hnot2⟩

/-! ### 4. Complete Classification of $\mathbb{Z}[i] / (\alpha)$ with the Diagonal Condition -/

/-- Main classification theorem: for $\alpha \in \mathbb{Z}[i]$, the quotient ring
$\mathbb{Z}[i] / (\alpha)$ satisfies the diagonal multiplication table condition if and only if
$\alpha$ is a unit or is associated to $1 + i$ or $(1 + i)^2$. -/
theorem hasDiagonalMulTable_quotient_iff (α : GaussianInt) :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α}) ↔
      IsUnit α ∨ Associated α ⟨1, 1⟩ ∨ Associated α ((⟨1, 1⟩ : GaussianInt) ^ 2) := by
  constructor
  · intro h
    have hα0 : α ≠ 0 := by
      rintro rfl
      have hbot : Ideal.span {(0 : GaussianInt)} = ⊥ := by simp
      rw [hbot, ringEquiv_hasDiagonalMulTable_iff (RingEquiv.quotientBot GaussianInt)] at h
      exact not_hasDiagonalMulTable_gaussianInt h
    by_cases hu : IsUnit α
    · exact Or.inl hu
    · right
      obtain ⟨u, r, π, c, hu_u, hπ, hc_pos, hpair, hfac⟩ := exists_unit_mul_prod_prime_pow hα0
      have hq_all : ∀ i, HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {π i ^ c i}) := by
        rw [← hasDiagonalMulTable_quotient_unit_mul_prod_iff hu_u hπ hpair, ← hfac]
        exact h
      have hπ_11 : ∀ i, Associated (π i) ⟨1, 1⟩ := by
        intro i
        rcases prime_iff_associated_classification.mp (hπ i) with
          h11 | ⟨p, hp, hp3, hp_assoc⟩ | ⟨p, hp, hp1, hp_norm⟩
        · exact h11
        · exfalso
          have hpow_assoc : Associated (π i ^ c i) ((p : GaussianInt) ^ c i) :=
            associated_pow (c i) hp_assoc
          have hqi := hq_all i
          rw [span_singleton_eq_of_associated hpow_assoc] at hqi
          exact not_hasDiagonalMulTable_quotient_nat_prime_pow_of_mod_four_eq_three
            hp hp3 (hc_pos i) hqi
        · exfalso
          have hπp : ((p : ℕ) : GaussianInt) = π i * star (π i) := by
            rw [← Zsqrtd.norm_eq_mul_conj, hp_norm]
            norm_cast
          exact (not_hasDiagonalMulTable_quotient_pow_of_mul_star_eq_nat_prime
            hp hp1 hπp (hc_pos i)).1 (hq_all i)
      have hr_le : r ≤ 1 := by
        by_contra hgt
        have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp
        exact hpair h01 ((hπ_11 _).trans (hπ_11 _).symm)
      have hr_ne : r ≠ 0 := by
        rintro rfl
        rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hfac
        exact hu (hfac ▸ hu_u)
      have hr1 : r = 1 := by omega
      subst hr1
      have hα_assoc : Associated α ((⟨1, 1⟩ : GaussianInt) ^ c 0) := by
        rw [hfac, Fin.prod_univ_one]
        obtain ⟨v, hv⟩ := associated_pow (c 0) (hπ_11 0)
        refine ⟨(hu_u.unit⁻¹ : GaussianIntˣ) * v, ?_⟩
        calc
          (u * π 0 ^ c 0) * (((hu_u.unit⁻¹ : GaussianIntˣ) * v : GaussianIntˣ) : GaussianInt)
            = ((hu_u.unit : GaussianInt) * ((hu_u.unit⁻¹ : GaussianIntˣ) : GaussianInt)) *
                (π 0 ^ c 0 * (v : GaussianInt)) := by
                rw [Units.val_mul, IsUnit.unit_spec]; ring
          _ = (⟨1, 1⟩ : GaussianInt) ^ c 0 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, hv]
      have hq_pow :
          HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt) ^ c 0}) := by
        rw [← span_singleton_eq_of_associated hα_assoc]
        exact h
      have hc_le : c 0 ≤ 2 := (hasDiagonalMulTable_quotient_one_add_i_pow_iff (c 0)).mp hq_pow
      have hc0 := hc_pos 0
      rcases (by omega : c 0 = 1 ∨ c 0 = 2) with h1 | h2
      · left
        simpa [h1] using hα_assoc
      · right
        simpa [h2] using hα_assoc
  · rintro (hu | h1 | h2)
    · have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {α}) := by
        rw [Ideal.Quotient.subsingleton_iff]
        exact Ideal.span_singleton_eq_top.mpr hu
      infer_instance
    · rw [span_singleton_eq_of_associated h1]
      exact hasDiagonalMulTable_quotient_one_add_i
    · rw [span_singleton_eq_of_associated h2]
      exact hasDiagonalMulTable_quotient_one_add_i_sq

/-- Classification for non-unit $\alpha \in \mathbb{Z}[i]$: $\mathbb{Z}[i] / (\alpha)$ satisfies the
diagonal multiplication table condition iff $\alpha \sim 1 + i$ or $\alpha \sim (1 + i)^2$. -/
theorem hasDiagonalMulTable_quotient_iff_of_not_isUnit
    {α : GaussianInt} (hαu : ¬ IsUnit α) :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α}) ↔
      Associated α ⟨1, 1⟩ ∨ Associated α ((⟨1, 1⟩ : GaussianInt) ^ 2) := by
  rw [hasDiagonalMulTable_quotient_iff]
  exact ⟨fun h ↦ h.resolve_left hαu, fun h ↦ Or.inr h⟩

/-- Explicit twelve-element enumeration of all $\alpha \in \mathbb{Z}[i]$ for which
$\mathbb{Z}[i] / (\alpha)$ satisfies the diagonal multiplication table condition:
$\alpha \in \{\pm 1, \pm i, \pm(1 + i), \pm(1 - i), \pm 2, \pm 2i\}$. -/
theorem hasDiagonalMulTable_quotient_iff_mem_finset (α : GaussianInt) :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α}) ↔
      α ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩,
        2, -2, ⟨0, 2⟩, ⟨0, -2⟩} : Finset GaussianInt) := by
  rw [hasDiagonalMulTable_quotient_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨u, hu⟩ | ⟨u, hu⟩)
    · rcases isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> tauto
    · have hα : α = (⟨1, 1⟩ : GaussianInt) * (↑u⁻¹ : GaussianInt) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rcases isUnit_iff_eq.mp u⁻¹.isUnit with h | h | h | h
      · have : α = ⟨1, 1⟩ := by rw [hα, h]; decide
        tauto
      · have : α = ⟨-1, -1⟩ := by rw [hα, h]; decide
        tauto
      · have : α = ⟨-1, 1⟩ := by rw [hα, h]; decide
        tauto
      · have : α = ⟨1, -1⟩ := by rw [hα, h]; decide
        tauto
    · have hα : α = ((⟨1, 1⟩ : GaussianInt) ^ 2) * (↑u⁻¹ : GaussianInt) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rcases isUnit_iff_eq.mp u⁻¹.isUnit with h | h | h | h
      · have : α = ⟨0, 2⟩ := by rw [hα, h]; decide
        tauto
      · have : α = ⟨0, -2⟩ := by rw [hα, h]; decide
        tauto
      · have : α = -2 := by rw [hα, h]; decide
        tauto
      · have : α = 2 := by rw [hα, h]; decide
        tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (isUnit_iff_eq.mpr (by decide))
    · exact Or.inl (isUnit_iff_eq.mpr (by decide))
    · exact Or.inl (isUnit_iff_eq.mpr (by decide))
    · exact Or.inl (isUnit_iff_eq.mpr (by decide))
    · exact Or.inr (Or.inl Associated.rfl)
    · exact Or.inr (Or.inl ⟨-1, by decide⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, by decide⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, by decide⟩)
    · exact Or.inr (Or.inr ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, by decide⟩)
    · exact Or.inr (Or.inr ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨-1, by decide⟩)

end Papers.arxiv_2606_02975

end
