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

public import Papers.arxiv_2605_19177.QuadraticFieldTools

import PaperLib.RingTheory.DedekindDomain.CarlitzElasticity
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Basic

/-!
# Quadratic Field Examples: $\mathbb{Q}(\sqrt{10})$ and $\mathbb{Q}(\sqrt{195})$

This module formalizes the first two concrete quadratic number field examples from Section 2 of
Ángel Martínez-Avelar and Mario Pineda-Ruelas, *A formula of counting divisors in integers rings:
a generalization of the divisor function $d_0(n)$* (`arXiv:2605.19177`), together with compiling
counterexamples to the two definitional discrepancies in Section 1.1:

1. **$\mathbb{Q}(\sqrt{10})$ (Example 1, Remark 2, cyclic class group $h = 2$, and Section 1.1
   errata)**:
   * $\mathfrak{p}_2 = (2, \sqrt{10})$ and $\mathfrak{p}_3 = (3, 1 + \sqrt{10})$ are non-principal
     prime ideals of norms $2$ and $3$;
   * $I = (18, 10 + \sqrt{10}) = \mathfrak{p}_2 \mathfrak{p}_3^2$ has two distinct maximal
     principal ideal divisors $(-2 + \sqrt{10}) = \mathfrak{p}_2 \mathfrak{p}_3$ and
     $(1 + \sqrt{10}) = \mathfrak{p}_3^2$;
   * via Minkowski's bound, $\mathrm{Cl}(\mathbb{Q}(\sqrt{10}))$ is cyclic of order $2$, providing
     a non-PID intended-domain instantiation of the cyclic class group decomposition theorem;
   * compiling counterexamples on $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$ establish both the reversed
     set inclusion in Section 1.1 item 2 and the non-existence of a greatest common principal ideal
     divisor in Section 1.1 item 4.
2. **$\mathbb{Q}(\sqrt{195})$ (Example 2, Klein four-group relations and unequal lengths)**:
   * $\mathrm{discr}(\mathbb{Q}(\sqrt{195})) = 780$;
   * $\mathfrak{p}_3 = (3, \sqrt{195})$, $\mathfrak{p}_5 = (5, \sqrt{195})$, and
     $\mathfrak{p}_{13} = (13, \sqrt{195})$ satisfy all four class-group relations
     $[\mathfrak{p}_i] \neq 1$, $[\mathfrak{p}_i]^2 = 1$,
     $[\mathfrak{p}_3][\mathfrak{p}_5][\mathfrak{p}_{13}] = 1$ with
     $\mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_{13} = (\sqrt{195})$, and
     $[\mathfrak{p}_i][\mathfrak{p}_j] \neq 1$ for $i \neq j$;
   * $I = \mathfrak{p}_3^2 \mathfrak{p}_5^2 \mathfrak{p}_{13}$ admits two maximal principal ideal
     divisors $J_1 = \mathfrak{p}_3^2 \mathfrak{p}_5^2 = (15)$ and
     $J_2 = \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_{13} = (\sqrt{195})$ of distinct prime-factor
     lengths $4$ and $3$, and `Ideal.principalDivisorCount I = 5`.

## Main declarations

* `QuadraticExamples.squarefree_10`, `QuadraticExamples.mod_four_ne_one_10`,
  `QuadraticExamples.quad10Equiv`, `QuadraticExamples.classNumber_quad10`,
  `QuadraticExamples.isCyclic_classGroup_quad10`, `QuadraticExamples.quad10_example1`,
  `QuadraticExamples.erratum_maximal_principal_reversed_inclusion`,
  `QuadraticExamples.erratum_no_greatest_common_principal_divisor_quad10`,
  `QuadraticExamples.squarefree_195`, `QuadraticExamples.mod_four_ne_one_195`,
  `QuadraticExamples.quad195Equiv`, `QuadraticExamples.discr_quad195`,
  `QuadraticExamples.quad195_example2`, `QuadraticExamples.classGroup_quad195_equiv`,
  `QuadraticExamples.classNumber_quad195`.

## Source correspondence

Corresponds to `angel-mario.tex` Section 1.1 (items 2 and 4,
lines 71 and 73), Section 2 Remark 2 (lines 165–167), Example 1 (lines 175–183), and Example 2
(lines 188–204).

## Formalization notes

* Section 1.1, item 2 (line 71): `QuadraticExamples.erratum_maximal_principal_reversed_inclusion`
  shows that under the printed reversed inclusion $(b) \subsetneq J \subseteq I$, even $\top = (1)$
  vacuously satisfies the condition for $I = (1 + \sqrt{10}) \subseteq
  \mathcal{O}_{\mathbb{Q}(\sqrt{10})}$.
* Section 1.1, item 4 (line 73):
  `QuadraticExamples.erratum_no_greatest_common_principal_divisor_quad10` shows that $18$ and
  $10 + \sqrt{10}$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$ admit no greatest common principal
  ideal divisor $(\ell)$ satisfying $(\gamma) \mid (\ell)$ for every common principal divisor
  $(\gamma)$.
-/

public section

namespace Papers.arxiv_2605_19177

namespace QuadraticExamples

open scoped _root_.NumberField
open QuadraticTools

private lemma nat_squarefree_mul {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : Squarefree a) (hb : Squarefree b) : Squarefree (a * b) := by
  intro x hx
  by_contra hxu
  have hx1 : x ≠ 1 := fun h ↦ hxu (h ▸ isUnit_one)
  have hp : x.minFac.Prime := Nat.minFac_prime hx1
  have hpx : x.minFac ∣ x := Nat.minFac_dvd x
  have hpp : x.minFac * x.minFac ∣ a * b := (mul_dvd_mul hpx hpx).trans hx
  have hpa_or_b : x.minFac ∣ a ∨ x.minFac ∣ b :=
    hp.dvd_mul.mp (dvd_trans (dvd_mul_left _ _) hpp)
  rcases hpa_or_b with hpa | hpb
  · have hnpb : ¬ x.minFac ∣ b := fun hpb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pb : Nat.Coprime (x.minFac * x.minFac) b :=
      (hp.coprime_iff_not_dvd.mpr hnpb).mul_left (hp.coprime_iff_not_dvd.mpr hnpb)
    exact hp.not_isUnit (ha x.minFac (hcop_pb.dvd_of_dvd_mul_right hpp))
  · have hnpa : ¬ x.minFac ∣ a := fun hpa ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pa : Nat.Coprime (x.minFac * x.minFac) a :=
      (hp.coprime_iff_not_dvd.mpr hnpa).mul_left (hp.coprime_iff_not_dvd.mpr hnpa)
    exact hp.not_isUnit (hb x.minFac (hcop_pa.dvd_of_dvd_mul_left hpp))

private lemma span_singleton_le_quadIdeal {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {n : ℕ} {r : ℤ}
    (hr : (r ^ 2 - d) % (n : ℤ) = 0) (z : QuadraticAlgebra ℤ d 0)
    (hz : (z.re - r * z.im) % (n : ℤ) = 0) :
    Ideal.span ({(QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z} : Set _) ≤
      quadIdeal hsf hd4 n r := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (mem_quadIdeal_iff hsf hd4 hr z).mpr hz

private lemma isPrime_of_absNorm_prime {R : Type*} [CommRing R] [_root_.IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {I : Ideal R} {p : ℕ} (hp : p.Prime)
    (hnorm : Ideal.absNorm I = p) : I.IsPrime := by
  have hI0 : I ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; exact hp.ne_zero hnorm.symm
  have hItop : I ≠ ⊤ := fun h ↦ by rw [h, Ideal.absNorm_top] at hnorm; exact hp.ne_one hnorm.symm
  obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hItop
  have hMdvd : Ideal.absNorm M ∣ p := by
    rw [← hnorm]
    exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hIM)
  have hMne1 : Ideal.absNorm M ≠ 1 := fun h1 ↦ hMmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hMnorm : Ideal.absNorm M = p := (hp.eq_one_or_self_of_dvd _ hMdvd).resolve_left hMne1
  have hIeq : I = M := ideal_eq_of_le_of_absNorm_eq hIM hI0 (hnorm.trans hMnorm.symm)
  rw [hIeq]
  exact hMmax.isPrime

/-! ### 1. Example 1: $K = \mathbb{Q}(\sqrt{10})$, class number $2$, and Section 1.1 errata -/

section Quad10

/-- Certificate that $10$ is not a square in $\mathbb{Z}$. -/
local instance instFactNotIsSquare10 : Fact (¬ IsSquare (10 : ℤ)) :=
  ⟨not_isSquare_of_between_sq (k := 3) (by norm_num) (by norm_num) (by norm_num)⟩

/-- $10 = 2 \cdot 5$ is squarefree in $\mathbb{Z}$. -/
theorem squarefree_10 : Squarefree (10 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  change Squarefree (2 * 5 : ℕ)
  exact nat_squarefree_mul (by decide) Nat.prime_two.squarefree Nat.prime_five.squarefree

/-- $10 \not\equiv 1 \pmod 4$. -/
theorem mod_four_ne_one_10 : (10 : ℤ) % 4 ≠ 1 := by decide

/-- Ring-of-integers isomorphism $\mathcal{O}_{\mathbb{Q}(\sqrt{10})} \simeq_{\mathbb{Z}}
\mathbb{Z}[\sqrt{10}]$. -/
noncomputable def quad10Equiv :
    𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 10 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv squarefree_10 mod_four_ne_one_10

private lemma quad10Equiv_def :
    quad10Equiv = QuadraticAlgebra.ringOfIntegersEquiv squarefree_10 mod_four_ne_one_10 := rfl

private lemma not_isSquare_mod5 {m : ℤ} (hm : m % 5 = 2 ∨ m % 5 = 3) : ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  have h1 : (r * r) % 5 = m % 5 := by rw [← hr]
  have hmod : (r % 5 * (r % 5)) % 5 = m % 5 := by
    rw [← Int.mul_emod, h1]
  have hr5 : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases hr5 with h | h | h | h | h <;> rw [h] at hmod <;> omega

private lemma quad10_norm_ne_two_or_three {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ¬ ∃ α : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0), (Algebra.norm ℤ α).natAbs = n := by
  rintro ⟨α, hα⟩
  have hform : Algebra.norm ℤ α = (quad10Equiv α).re ^ 2 - 10 * (quad10Equiv α).im ^ 2 := by
    have h := QuadraticAlgebra.norm_ringOfIntegersEquiv_symm squarefree_10 mod_four_ne_one_10
      (quad10Equiv α)
    simpa [quad10Equiv_def] using h
  rw [hform] at hα
  have hcases : (quad10Equiv α).re ^ 2 - 10 * (quad10Equiv α).im ^ 2 = (n : ℤ) ∨
      (quad10Equiv α).re ^ 2 - 10 * (quad10Equiv α).im ^ 2 = -(n : ℤ) := by
    rcases Int.natAbs_eq ((quad10Equiv α).re ^ 2 - 10 * (quad10Equiv α).im ^ 2) with h | h
    · left; rw [h, hα]
    · right; rw [hα] at h; linarith
  have hmod5 : ((quad10Equiv α).re ^ 2) % 5 = 2 ∨ ((quad10Equiv α).re ^ 2) % 5 = 3 := by
    rcases hcases with h | h <;> rcases hn with rfl | rfl <;> omega
  exact not_isSquare_mod5 hmod5 ⟨(quad10Equiv α).re, by ring⟩

private lemma quad10_natCast (k : ℕ) :
    (k : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) = quad10Equiv.symm ⟨k, 0⟩ := by
  apply quad10Equiv.injective
  rw [map_natCast, quad10Equiv.apply_symm_apply]
  apply QuadraticAlgebra.ext <;> simp

private lemma quad10_primes_and_factorizations :
    let 𝔭₂ := quadIdeal squarefree_10 mod_four_ne_one_10 2 0
    let 𝔭₃ := quadIdeal squarefree_10 mod_four_ne_one_10 3 1
    let 𝔭₃' := quadIdeal squarefree_10 mod_four_ne_one_10 3 (-1)
    (𝔭₂.IsPrime ∧ ¬ 𝔭₂.IsPrincipal ∧ Ideal.absNorm 𝔭₂ = 2) ∧
    (𝔭₃.IsPrime ∧ ¬ 𝔭₃.IsPrincipal ∧ Ideal.absNorm 𝔭₃ = 3) ∧
    (𝔭₃'.IsPrime ∧ Ideal.absNorm 𝔭₃' = 3) ∧
    Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) = 𝔭₂ ^ 2 ∧
    Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) = 𝔭₃ * 𝔭₃' ∧
    Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ ∧
    Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _) = 𝔭₃ ^ 2 ∧
    Ideal.span ({(18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)),
      quad10Equiv.symm ⟨10, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ ^ 2 := by
  dsimp only
  set 𝔭₂ := quadIdeal squarefree_10 mod_four_ne_one_10 2 0
  set 𝔭₃ := quadIdeal squarefree_10 mod_four_ne_one_10 3 1
  set 𝔭₃' := quadIdeal squarefree_10 mod_four_ne_one_10 3 (-1)
  have h2m : ((0 : ℤ) ^ 2 - 10) % (2 : ℕ) = 0 := by decide
  have h3m : ((1 : ℤ) ^ 2 - 10) % (3 : ℕ) = 0 := by decide
  have h3'm : ((-1 : ℤ) ^ 2 - 10) % (3 : ℕ) = 0 := by decide
  have hp₂ : 𝔭₂.IsPrime := isPrime_quadIdeal squarefree_10 mod_four_ne_one_10 Nat.prime_two h2m
  have hp₃ : 𝔭₃.IsPrime := isPrime_quadIdeal squarefree_10 mod_four_ne_one_10 Nat.prime_three h3m
  have hp₃' : 𝔭₃'.IsPrime :=
    isPrime_quadIdeal squarefree_10 mod_four_ne_one_10 Nat.prime_three h3'm
  have hn₂ : Ideal.absNorm 𝔭₂ = 2 :=
    absNorm_quadIdeal squarefree_10 mod_four_ne_one_10 (by norm_num) h2m
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 :=
    absNorm_quadIdeal squarefree_10 mod_four_ne_one_10 (by norm_num) h3m
  have hn₃' : Ideal.absNorm 𝔭₃' = 3 :=
    absNorm_quadIdeal squarefree_10 mod_four_ne_one_10 (by norm_num) h3'm
  have hnp₂ : ¬ 𝔭₂.IsPrincipal :=
    NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_natAbs_norm_eq
      (by rw [hn₂]; exact quad10_norm_ne_two_or_three (Or.inl rfl))
  have hnp₃ : ¬ 𝔭₃.IsPrincipal :=
    NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_natAbs_norm_eq
      (by rw [hn₃]; exact quad10_norm_ne_two_or_three (Or.inr rfl))
  have h2_eq : Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) = 𝔭₂ ^ 2 := by
    have hle : 𝔭₂ ^ 2 ≤ Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) := by
      rw [show 𝔭₂ = quadIdeal squarefree_10 mod_four_ne_one_10 2 0 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad10Equiv.symm ⟨0, 1⟩ * quad10Equiv.symm ⟨0, 1⟩ =
            (2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) * (5 : _) := by
          apply quad10Equiv.injective
          simp only [map_mul, map_ofNat, quad10Equiv.apply_symm_apply]
          decide
        change quad10Equiv.symm ⟨0, 1⟩ * quad10Equiv.symm ⟨0, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hne : 𝔭₂ ^ 2 ≠ ⊥ := pow_ne_zero 2 (quadIdeal_ne_bot squarefree_10 mod_four_ne_one_10
      (by norm_num) h2m)
    have hnorm2 : Ideal.absNorm
        (Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _)) = 4 := by
      rw [show (2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) = quad10Equiv.symm ⟨2, 0⟩ from
        by simpa using quad10_natCast 2, quad10Equiv_def, absNorm_span_singleton_symm]
      decide
    exact (ideal_eq_of_le_of_absNorm_eq hle hne (by rw [map_pow, hn₂, hnorm2]; norm_num)).symm
  have h3_ne : 𝔭₃ ≠ 𝔭₃' := by
    intro heq
    have hmem : quad10Equiv.symm ⟨1, 1⟩ ∈ 𝔭₃' := by
      rw [← heq, show 𝔭₃ = quadIdeal squarefree_10 mod_four_ne_one_10 3 1 from rfl, quadIdeal_def]
      exact Ideal.subset_span (by simp [quad10Equiv_def])
    rw [quad10Equiv_def, mem_quadIdeal_iff squarefree_10 mod_four_ne_one_10 h3'm] at hmem
    norm_num at hmem
  have h3_cop : IsCoprime 𝔭₃ 𝔭₃' := by
    rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff]
    exact (isMaximal_quadIdeal squarefree_10 mod_four_ne_one_10 Nat.prime_three h3m).coprime_of_ne
      (isMaximal_quadIdeal squarefree_10 mod_four_ne_one_10 Nat.prime_three h3'm) h3_ne
  have h3_eq : Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) = 𝔭₃ * 𝔭₃' := by
    have h3_cast : (3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) = quad10Equiv.symm ⟨3, 0⟩ := by
      simpa using quad10_natCast 3
    have h3_le3 : Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₃ := by
      rw [h3_cast, quad10Equiv_def]
      exact span_singleton_le_quadIdeal squarefree_10 mod_four_ne_one_10 h3m ⟨3, 0⟩ (by decide)
    have h3_le3' : Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₃' := by
      rw [h3_cast, quad10Equiv_def]
      exact span_singleton_le_quadIdeal squarefree_10 mod_four_ne_one_10 h3'm ⟨3, 0⟩ (by decide)
    have h3_le :
        Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₃ * 𝔭₃' := by
      rw [Ideal.mul_eq_inf_of_isCoprime h3_cop]
      exact le_inf h3_le3 h3_le3'
    have h3norm : Ideal.absNorm
        (Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _)) = 9 := by
      rw [h3_cast, quad10Equiv_def, absNorm_span_singleton_symm]
      decide
    have h3ne : Ideal.span ({(3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _) ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at h3norm
      omega
    exact ideal_eq_of_le_of_absNorm_eq h3_le h3ne (by rw [map_mul, hn₃, hn₃', h3norm])
  have hm2_eq : Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ := by
    have hle2 : Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _) ≤ 𝔭₂ :=
      span_singleton_le_quadIdeal squarefree_10 mod_four_ne_one_10 h2m ⟨-2, 1⟩ (by decide)
    have hle3 : Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _) ≤ 𝔭₃ :=
      span_singleton_le_quadIdeal squarefree_10 mod_four_ne_one_10 h3m ⟨-2, 1⟩ (by decide)
    have hnorm : Ideal.absNorm (Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _)) = 6 := by
      rw [quad10Equiv_def, absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _) ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hnorm
      omega
    exact eq_mul_of_le_of_coprime_absNorm hle2 hle3 hne (by rw [hn₂, hn₃]; decide)
      (by rw [hn₂, hn₃, hnorm])
  have h1_eq : Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _) = 𝔭₃ ^ 2 := by
    have hle : 𝔭₃ ^ 2 ≤ Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _) := by
      rw [show 𝔭₃ = quadIdeal squarefree_10 mod_four_ne_one_10 3 1 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have h9 : (3 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) * 3 =
            quad10Equiv.symm ⟨-1, 1⟩ * quad10Equiv.symm ⟨1, 1⟩ := by
          apply quad10Equiv.injective
          simp only [map_mul, map_ofNat, quad10Equiv.apply_symm_apply]
          decide
        change (3 : _) * 3 ∈ _
        rw [h9]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · change (3 : _) * quad10Equiv.symm ⟨1, 1⟩ ∈ _
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · change quad10Equiv.symm ⟨1, 1⟩ * (3 : _) ∈ _
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · change quad10Equiv.symm ⟨1, 1⟩ * quad10Equiv.symm ⟨1, 1⟩ ∈ _
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hne : 𝔭₃ ^ 2 ≠ ⊥ := pow_ne_zero 2 (quadIdeal_ne_bot squarefree_10 mod_four_ne_one_10
      (by norm_num) h3m)
    have hnorm : Ideal.absNorm (Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)) = 9 := by
      rw [quad10Equiv_def, absNorm_span_singleton_symm]
      decide
    exact (ideal_eq_of_le_of_absNorm_eq hle hne (by rw [map_pow, hn₃, hnorm]; norm_num)).symm
  have hI_eq :
      Ideal.span ({(18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)),
        quad10Equiv.symm ⟨10, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ ^ 2 := by
    rw [← h1_eq, show 𝔭₂ = quadIdeal squarefree_10 mod_four_ne_one_10 2 0 from rfl, quadIdeal_def,
      Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · have h18 : (18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) =
            quad10Equiv.symm ⟨-1, 1⟩ * (2 * quad10Equiv.symm ⟨1, 1⟩) := by
          apply quad10Equiv.injective
          simp only [map_mul, map_ofNat, quad10Equiv.apply_symm_apply]
          decide
        rw [h18]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨2, by simp, quad10Equiv.symm ⟨1, 1⟩, rfl, rfl⟩)
      · have h10 : quad10Equiv.symm ⟨10, 1⟩ =
            quad10Equiv.symm ⟨0, 1⟩ * quad10Equiv.symm ⟨1, 1⟩ := by
          apply quad10Equiv.injective
          rw [map_mul, quad10Equiv.apply_symm_apply, quad10Equiv.apply_symm_apply,
            quad10Equiv.apply_symm_apply]
          decide
        rw [h10]
        exact Ideal.subset_span
          ⟨quad10Equiv.symm ⟨0, 1⟩, by simp [quad10Equiv_def], quad10Equiv.symm ⟨1, 1⟩, rfl, rfl⟩
    · rw [Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases hb with rfl
      rcases ha with rfl | rfl
      · have h2 : (2 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) * quad10Equiv.symm ⟨1, 1⟩ =
            2 * quad10Equiv.symm ⟨10, 1⟩ - 18 := by
          apply quad10Equiv.injective
          simp only [map_mul, map_sub, map_ofNat, quad10Equiv.apply_symm_apply]
          decide
        change (2 : _) * quad10Equiv.symm ⟨1, 1⟩ ∈ _
        rw [h2]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · have h10 : quad10Equiv.symm ⟨0, 1⟩ * quad10Equiv.symm ⟨1, 1⟩ =
            quad10Equiv.symm ⟨10, 1⟩ := by
          apply quad10Equiv.injective
          rw [map_mul, quad10Equiv.apply_symm_apply, quad10Equiv.apply_symm_apply,
            quad10Equiv.apply_symm_apply]
          decide
        change quad10Equiv.symm ⟨0, 1⟩ * quad10Equiv.symm ⟨1, 1⟩ ∈ _
        rw [h10]
        exact Ideal.subset_span (by simp)
  exact ⟨⟨hp₂, hnp₂, hn₂⟩, ⟨hp₃, hnp₃, hn₃⟩, ⟨hp₃', hn₃'⟩, h2_eq, h3_eq, hm2_eq, h1_eq, hI_eq⟩

/-- **Class number of $\mathbb{Q}(\sqrt{10})$ equals $2$**: via Minkowski's bound
$\sqrt{10} < 4$, every ideal class in $\mathrm{Cl}(\mathbb{Q}(\sqrt{10}))$ is represented by
$\top$ or $\mathfrak{p}_2 = (2, \sqrt{10})$. -/
theorem classNumber_quad10 :
    _root_.NumberField.classNumber (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) = 2 := by
  classical
  have hdata := quad10_primes_and_factorizations
  set 𝔭₂ := quadIdeal squarefree_10 mod_four_ne_one_10 2 0
  set 𝔭₃ := quadIdeal squarefree_10 mod_four_ne_one_10 3 1
  set 𝔭₃' := quadIdeal squarefree_10 mod_four_ne_one_10 3 (-1)
  have hnp₂ : ¬ 𝔭₂.IsPrincipal := hdata.1.2.1
  have hn₂ : Ideal.absNorm 𝔭₂ = 2 := hdata.1.2.2
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 := hdata.2.1.2.2
  have hn₃' : Ideal.absNorm 𝔭₃' = 3 := hdata.2.2.1.2
  have h2_eq := hdata.2.2.2.1
  have h3_eq := hdata.2.2.2.2.1
  have hm2_eq := hdata.2.2.2.2.2.1
  have h𝔭₂0 : 𝔭₂ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hn₂; omega
  have h𝔭₃0 : 𝔭₃ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hn₃; omega
  have h𝔭₃'0 : 𝔭₃' ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hn₃'; omega
  let c₂ : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    IsDedekindDomain.idealClass 𝔭₂
  have hc₂_ne : c₂ ≠ 1 := by
    intro h1
    exact hnp₂ ((IsDedekindDomain.idealClass_eq_one_iff h𝔭₂0).mp h1)
  have hc₂_sq : c₂ * c₂ = 1 := by
    rw [← IsDedekindDomain.idealClass_mul h𝔭₂0 h𝔭₂0, ← sq, ← h2_eq,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [h2_eq]; exact pow_ne_zero 2 h𝔭₂0)]
    exact ⟨⟨2, rfl⟩⟩
  have hc₃_eq : IsDedekindDomain.idealClass 𝔭₃ = c₂ := by
    have hmul : c₂ * IsDedekindDomain.idealClass 𝔭₃ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h𝔭₂0 h𝔭₃0, ← hm2_eq,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [hm2_eq]; exact mul_ne_zero h𝔭₂0 h𝔭₃0)]
      exact ⟨⟨quad10Equiv.symm ⟨-2, 1⟩, rfl⟩⟩
    calc IsDedekindDomain.idealClass 𝔭₃ = 1 * IsDedekindDomain.idealClass 𝔭₃ := (one_mul _).symm
      _ = (c₂ * c₂) * IsDedekindDomain.idealClass 𝔭₃ := by rw [hc₂_sq]
      _ = c₂ * (c₂ * IsDedekindDomain.idealClass 𝔭₃) := mul_assoc _ _ _
      _ = c₂ := by rw [hmul, mul_one]
  have hc₃'_eq : IsDedekindDomain.idealClass 𝔭₃' = c₂ := by
    have hmul : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₃' = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h𝔭₃0 h𝔭₃'0, ← h3_eq,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [h3_eq]; exact mul_ne_zero h𝔭₃0 h𝔭₃'0)]
      exact ⟨⟨3, rfl⟩⟩
    rw [hc₃_eq] at hmul
    calc IsDedekindDomain.idealClass 𝔭₃' = 1 * IsDedekindDomain.idealClass 𝔭₃' := (one_mul _).symm
      _ = (c₂ * c₂) * IsDedekindDomain.idealClass 𝔭₃' := by rw [hc₂_sq]
      _ = c₂ * (c₂ * IsDedekindDomain.idealClass 𝔭₃') := mul_assoc _ _ _
      _ = c₂ := by rw [hmul, mul_one]
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : _root_.NumberField.discr (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) = 40 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_10 mod_four_ne_one_10]
    norm_num
  have hcx : _root_.NumberField.InfinitePlace.nrComplexPlaces
      (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) = 0 :=
    _root_.NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr
      (by omega) (by omega)
  have hM : (4 / Real.pi) ^ _root_.NumberField.InfinitePlace.nrComplexPlaces
        (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) *
      (((Module.finrank ℚ (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)).factorial : ℝ) /
        (Module.finrank ℚ (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) ^
          Module.finrank ℚ (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) *
        Real.sqrt |(_root_.NumberField.discr (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) : ℝ)|) < 4 := by
    rw [hcx, pow_zero, one_mul, hfin, hdiscr]
    norm_num
    have hsq : Real.sqrt 40 < 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hall : ∀ C : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)), C = 1 ∨ C = c₂ := by
    intro C
    obtain ⟨I, hIC, hIle⟩ := _root_.NumberField.exists_ideal_in_class_of_norm_le C
    have hIlt : (I.1.absNorm : ℝ) < 4 := hIle.trans_lt hM
    have hIle3 : I.1.absNorm ≤ 3 := by
      have : I.1.absNorm < 4 := by exact_mod_cast hIlt
      omega
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hIpos : 0 < I.1.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
    have hCeq : C = IsDedekindDomain.idealClass I.1 := by
      rw [← hIC, IsDedekindDomain.idealClass_eq_mk0 hI0]
    rcases (by omega : I.1.absNorm = 1 ∨ I.1.absNorm = 2 ∨ I.1.absNorm = 3) with h1 | h2 | h3
    · left
      rw [hCeq, Ideal.absNorm_eq_one_iff.mp h1, IsDedekindDomain.idealClass_top]
    · right
      have hdvd : I.1 ∣ 𝔭₂ ^ 2 := by
        rw [← h2_eq, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
        simpa [h2] using Ideal.absNorm_mem I.1
      have hIeq : I.1 = 𝔭₂ := by
        have hIprime : I.1.IsPrime := isPrime_of_absNorm_prime Nat.prime_two h2
        have hIp : Prime I.1 := Ideal.prime_of_isPrime hI0 hIprime
        have hIdvd2 : I.1 ∣ 𝔭₂ := hIp.dvd_of_dvd_pow hdvd
        exact (ideal_eq_of_le_of_absNorm_eq (Ideal.le_of_dvd hIdvd2) h𝔭₂0 (by rw [h2, hn₂])).symm
      rw [hCeq, hIeq]
    · right
      have hdvd : I.1 ∣ 𝔭₃ * 𝔭₃' := by
        rw [← h3_eq, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
        simpa [h3] using Ideal.absNorm_mem I.1
      have hIprime : I.1.IsPrime := isPrime_of_absNorm_prime Nat.prime_three h3
      have hIp : Prime I.1 := Ideal.prime_of_isPrime hI0 hIprime
      rcases hIp.dvd_or_dvd hdvd with hd3 | hd3'
      · have hIeq : I.1 = 𝔭₃ :=
          (ideal_eq_of_le_of_absNorm_eq (Ideal.le_of_dvd hd3) h𝔭₃0 (by rw [h3, hn₃])).symm
        rw [hCeq, hIeq, hc₃_eq]
      · have hIeq : I.1 = 𝔭₃' :=
          (ideal_eq_of_le_of_absNorm_eq (Ideal.le_of_dvd hd3') h𝔭₃'0 (by rw [h3, hn₃'])).symm
        rw [hCeq, hIeq, hc₃'_eq]
  have huniv : (Finset.univ : Finset (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)))) =
      {1, c₂} := by
    ext C
    simp [hall C]
  change Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))) = 2
  rw [← Finset.card_univ, huniv, Finset.card_pair hc₂_ne.symm]

/-- **$\mathrm{Cl}(\mathbb{Q}(\sqrt{10}))$ is cyclic (of prime order $2$)**: provides a concrete
non-PID number-field instantiation of the cyclic class group structure theorem. -/
theorem isCyclic_classGroup_quad10 :
    IsCyclic (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))) := by
  have hcard : Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact classNumber_quad10
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isCyclic_of_prime_card hcard

/-- **Non-uniqueness of maximal principal ideal divisors in $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$**:
the ideal $I = (18, 10 + \sqrt{10}) = (2, \sqrt{10})(3, 1 + \sqrt{10})^2$ admits two distinct
maximal principal ideal divisors $(-2 + \sqrt{10}) = (2, \sqrt{10})(3, 1 + \sqrt{10})$ and
$(1 + \sqrt{10}) = (3, 1 + \sqrt{10})^2$. -/
theorem quad10_example1 :
    let 𝔭₂ := quadIdeal squarefree_10 mod_four_ne_one_10 2 0
    let 𝔭₃ := quadIdeal squarefree_10 mod_four_ne_one_10 3 1
    let I : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
      Ideal.span ({(18 : _), quad10Equiv.symm ⟨10, 1⟩} : Set _)
    let J₁ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
      Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _)
    let J₂ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
      Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)
    I = 𝔭₂ * 𝔭₃ ^ 2 ∧
      J₁ = 𝔭₂ * 𝔭₃ ∧
      J₂ = 𝔭₃ ^ 2 ∧
      Ideal.IsMaximalPrincipalDivisor J₁ I ∧
      Ideal.IsMaximalPrincipalDivisor J₂ I ∧
      J₁ ≠ J₂ := by
  dsimp only
  have hdata := quad10_primes_and_factorizations
  set 𝔭₂ := quadIdeal squarefree_10 mod_four_ne_one_10 2 0
  set 𝔭₃ := quadIdeal squarefree_10 mod_four_ne_one_10 3 1
  set I : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({(18 : _), quad10Equiv.symm ⟨10, 1⟩} : Set _)
  set J₁ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _)
  set J₂ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)
  have hp₂ : 𝔭₂.IsPrime := hdata.1.1
  have hn₂ : Ideal.absNorm 𝔭₂ = 2 := hdata.1.2.2
  have hp₃ : 𝔭₃.IsPrime := hdata.2.1.1
  have hnp₃ : ¬ 𝔭₃.IsPrincipal := hdata.2.1.2.1
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 := hdata.2.1.2.2
  have hJ₁ : J₁ = 𝔭₂ * 𝔭₃ := hdata.2.2.2.2.2.1
  have hJ₂ : J₂ = 𝔭₃ ^ 2 := hdata.2.2.2.2.2.2.1
  have hI : I = 𝔭₂ * 𝔭₃ ^ 2 := hdata.2.2.2.2.2.2.2
  have h𝔭₂0 : 𝔭₂ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hn₂; omega
  have h𝔭₃0 : 𝔭₃ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hn₃; omega
  have hI0 : I ≠ ⊥ := hI ▸ mul_ne_zero h𝔭₂0 (pow_ne_zero 2 h𝔭₃0)
  have hJ₁0 : J₁ ≠ ⊥ := hJ₁ ▸ mul_ne_zero h𝔭₂0 h𝔭₃0
  have hJ₂0 : J₂ ≠ ⊥ := hJ₂ ▸ pow_ne_zero 2 h𝔭₃0
  have hIJ₁ : I = J₁ * 𝔭₃ := by rw [hI, hJ₁, sq, mul_assoc]
  have hIJ₂ : I = J₂ * 𝔭₂ := by rw [hI, hJ₂, mul_comm]
  have hInot : ¬ I.IsPrincipal := by
    intro hIp
    have hcl : IsDedekindDomain.idealClass J₁ * IsDedekindDomain.idealClass 𝔭₃ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul hJ₁0 h𝔭₃0, ← hIJ₁,
        IsDedekindDomain.idealClass_eq_one_iff hI0]
      exact hIp
    have hJ₁1 : IsDedekindDomain.idealClass J₁ = 1 :=
      (IsDedekindDomain.idealClass_eq_one_iff hJ₁0).mpr ⟨⟨quad10Equiv.symm ⟨-2, 1⟩, rfl⟩⟩
    rw [hJ₁1, one_mul, IsDedekindDomain.idealClass_eq_one_iff h𝔭₃0] at hcl
    exact hnp₃ hcl
  have hmax₁ : Ideal.IsMaximalPrincipalDivisor J₁ I := by
    rw [Ideal.isMaximalPrincipalDivisor_iff, Ideal.isPrincipalIdealDivisor_iff,
      Ideal.isIdealDivisor_iff]
    refine ⟨⟨⟨hI0, ⟨𝔭₃, hIJ₁⟩⟩, ⟨⟨quad10Equiv.symm ⟨-2, 1⟩, rfl⟩⟩⟩, fun K hK hJ₁K ↦ ?_⟩
    rw [Ideal.isPrincipalIdealDivisor_iff, Ideal.isIdealDivisor_iff] at hK
    obtain ⟨L, rfl⟩ := hJ₁K
    obtain ⟨M, hM⟩ := hK.1.2
    have hLM : L * M = 𝔭₃ := mul_left_cancel₀ hJ₁0 (by rw [← mul_assoc, ← hM, hIJ₁])
    have hirr : Irreducible 𝔭₃ := (Ideal.prime_of_isPrime h𝔭₃0 hp₃).irreducible
    rcases hirr.isUnit_or_isUnit hLM.symm with hLu | hMu
    · rw [Ideal.isUnit_iff.mp hLu, Ideal.mul_top]
    · have hLeq : L = 𝔭₃ := by rw [← hLM, Ideal.isUnit_iff.mp hMu, Ideal.mul_top]
      exact absurd (hIJ₁.symm ▸ hLeq ▸ hK.2) hInot
  have hmax₂ : Ideal.IsMaximalPrincipalDivisor J₂ I := by
    rw [Ideal.isMaximalPrincipalDivisor_iff, Ideal.isPrincipalIdealDivisor_iff,
      Ideal.isIdealDivisor_iff]
    refine ⟨⟨⟨hI0, ⟨𝔭₂, hIJ₂⟩⟩, ⟨⟨quad10Equiv.symm ⟨1, 1⟩, rfl⟩⟩⟩, fun K hK hJ₂K ↦ ?_⟩
    rw [Ideal.isPrincipalIdealDivisor_iff, Ideal.isIdealDivisor_iff] at hK
    obtain ⟨L, rfl⟩ := hJ₂K
    obtain ⟨M, hM⟩ := hK.1.2
    have hLM : L * M = 𝔭₂ := mul_left_cancel₀ hJ₂0 (by rw [← mul_assoc, ← hM, hIJ₂])
    have hirr : Irreducible 𝔭₂ := (Ideal.prime_of_isPrime h𝔭₂0 hp₂).irreducible
    rcases hirr.isUnit_or_isUnit hLM.symm with hLu | hMu
    · rw [Ideal.isUnit_iff.mp hLu, Ideal.mul_top]
    · have hLeq : L = 𝔭₂ := by rw [← hLM, Ideal.isUnit_iff.mp hMu, Ideal.mul_top]
      exact absurd (hIJ₂.symm ▸ hLeq ▸ hK.2) hInot
  have hne : J₁ ≠ J₂ := by
    intro heq
    have hnorm := congrArg Ideal.absNorm heq
    rw [hJ₁, hJ₂, map_mul, map_pow, hn₂, hn₃] at hnorm
    omega
  exact ⟨hI, hJ₁, hJ₂, hmax₁, hmax₂, hne⟩

/-- **Counterexample to the reversed-inclusion maximal principal divisor condition**: for
$I = (1 + \sqrt{10}) \subseteq \mathcal{O}_{\mathbb{Q}(\sqrt{10})}$, the unit ideal $\top = (1)$
vacuously satisfies the reversed-inclusion condition
$\neg \exists J,\; \mathrm{IsPrincipalIdealDivisor}\; J\; I \land \top < J \land J \le I$, yet
$\top$ is not a maximal principal ideal divisor of $I$ because $I$ itself is a proper principal
divisor of $I$. -/
theorem erratum_maximal_principal_reversed_inclusion :
    let I : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
      Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)
    Ideal.IsPrincipalIdealDivisor (⊤ : Ideal _) I ∧
      (¬ ∃ J : Ideal _, Ideal.IsPrincipalIdealDivisor J I ∧ (⊤ : Ideal _) < J ∧ J ≤ I) ∧
      ¬ Ideal.IsMaximalPrincipalDivisor (⊤ : Ideal _) I := by
  dsimp only
  set I : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)
  have hnorm : Ideal.absNorm I = 9 := by
    rw [show I = Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _) from rfl, quad10Equiv_def,
      absNorm_span_singleton_symm]
    decide
  have hI0 : I ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
  have hItop : I ≠ ⊤ := fun h ↦ by rw [h, Ideal.absNorm_top] at hnorm; omega
  refine ⟨Ideal.isPrincipalIdealDivisor_top_left.mpr hI0, ?_, ?_⟩
  · rintro ⟨J, -, htopJ, -⟩
    exact not_top_lt htopJ
  · intro hmax
    have hII : Ideal.IsPrincipalIdealDivisor I I := by
      rw [Ideal.isPrincipalIdealDivisor_iff, Ideal.isIdealDivisor_iff]
      exact ⟨⟨hI0, dvd_rfl⟩, ⟨⟨quad10Equiv.symm ⟨1, 1⟩, rfl⟩⟩⟩
    have hIeq : I = ⊤ := (Ideal.isMaximalPrincipalDivisor_iff.mp hmax).2 I hII
      (Ideal.one_eq_top (R := 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) ▸ one_dvd I)
    exact hItop hIeq

/-- **Non-existence of a greatest common principal ideal divisor in
$\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$**: the elements $\alpha = 18$ and $\beta = 10 + \sqrt{10}$
admit no greatest common principal ideal divisor $(\ell)$ satisfying $(\gamma) \mid (\ell)$ for
every common principal ideal divisor $(\gamma)$, because $(-2 + \sqrt{10})$ and $(1 + \sqrt{10})$
are incomparable maximal common principal ideal divisors of norms $6$ and $9$. -/
theorem erratum_no_greatest_common_principal_divisor_quad10 :
    ¬ ∃ J : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)),
      Ideal.IsGreatestCommonPrincipalDivisor J 18 (quad10Equiv.symm ⟨10, 1⟩) := by
  rintro ⟨J, hJ⟩
  rcases Ideal.isGreatestCommonPrincipalDivisor_iff.mp hJ with ⟨hJcomm, hJgreat⟩
  have hex := quad10_example1
  set I : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({(18 : _), quad10Equiv.symm ⟨10, 1⟩} : Set _)
  set J₁ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({quad10Equiv.symm ⟨-2, 1⟩} : Set _)
  set J₂ : Ideal (𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) :=
    Ideal.span ({quad10Equiv.symm ⟨1, 1⟩} : Set _)
  have hαβ : (18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) ≠ 0 ∨
      quad10Equiv.symm ⟨10, 1⟩ ≠ 0 := by
    left
    intro h0
    have hnorm : Ideal.absNorm
        (Ideal.span ({(18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0))} : Set _)) = 324 := by
      rw [show (18 : 𝓞 (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0)) = quad10Equiv.symm ⟨18, 0⟩ from
        by simpa using quad10_natCast 18, quad10Equiv_def, absNorm_span_singleton_symm]
      decide
    rw [h0, Ideal.span_singleton_zero, Ideal.absNorm_bot] at hnorm
    omega
  have hJI : Ideal.IsPrincipalIdealDivisor J I :=
    (Ideal.isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mp hJcomm
  have hJ₁max := Ideal.isMaximalPrincipalDivisor_iff.mp hex.2.2.2.1
  have hJ₂max := Ideal.isMaximalPrincipalDivisor_iff.mp hex.2.2.2.2.1
  have hJ₁comm : Ideal.IsCommonPrincipalDivisor J₁ 18 (quad10Equiv.symm ⟨10, 1⟩) :=
    (Ideal.isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mpr hJ₁max.1
  have hJ₂comm : Ideal.IsCommonPrincipalDivisor J₂ 18 (quad10Equiv.symm ⟨10, 1⟩) :=
    (Ideal.isCommonPrincipalDivisor_iff_isPrincipalIdealDivisor_span_pair hαβ).mpr hJ₂max.1
  have hJeq₁ : J = J₁ := hJ₁max.2 J hJI (hJgreat J₁ hJ₁comm)
  have hJeq₂ : J = J₂ := hJ₂max.2 J hJI (hJgreat J₂ hJ₂comm)
  exact hex.2.2.2.2.2 (hJeq₁.symm.trans hJeq₂)

end Quad10

/-! ### 2. Example 2: $K = \mathbb{Q}(\sqrt{195})$, $C_2 \times C_2$ relations, unequal lengths -/

section Quad195

/-- Certificate that $195$ is not a square in $\mathbb{Z}$. -/
local instance instFactNotIsSquare195 : Fact (¬ IsSquare (195 : ℤ)) :=
  ⟨not_isSquare_of_between_sq (k := 13) (by norm_num) (by norm_num) (by norm_num)⟩

/-- $195 = 3 \cdot 5 \cdot 13$ is squarefree in $\mathbb{Z}$. -/
theorem squarefree_195 : Squarefree (195 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  have hp13 : Nat.Prime 13 := by decide
  have h15 : Squarefree (3 * 5 : ℕ) :=
    nat_squarefree_mul (by decide) Nat.prime_three.squarefree Nat.prime_five.squarefree
  change Squarefree ((3 * 5) * 13 : ℕ)
  exact nat_squarefree_mul (by decide) h15 hp13.squarefree

/-- $195 \not\equiv 1 \pmod 4$. -/
theorem mod_four_ne_one_195 : (195 : ℤ) % 4 ≠ 1 := by decide

/-- Ring-of-integers isomorphism $\mathcal{O}_{\mathbb{Q}(\sqrt{195})} \simeq_{\mathbb{Z}}
\mathbb{Z}[\sqrt{195}]$. -/
noncomputable def quad195Equiv :
    𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 195 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv squarefree_195 mod_four_ne_one_195

private lemma quad195Equiv_def :
    quad195Equiv = QuadraticAlgebra.ringOfIntegersEquiv squarefree_195 mod_four_ne_one_195 := rfl

private lemma quad195_natCast (k : ℕ) :
    (k : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) = quad195Equiv.symm ⟨k, 0⟩ := by
  apply quad195Equiv.injective
  rw [map_natCast, quad195Equiv.apply_symm_apply]
  apply QuadraticAlgebra.ext <;> simp

/-- The discriminant of $\mathbb{Q}(\sqrt{195})$ is $780 = 2^2 \cdot 3 \cdot 5 \cdot 13$. -/
theorem discr_quad195 :
    _root_.NumberField.discr (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) = 780 := by
  rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_195 mod_four_ne_one_195]
  norm_num

private lemma quad195_not_isPrincipal_of_absNorm_lt_26
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} {n : ℕ}
    (hn0 : 0 < n) (hn26 : n < 26) (hnsq : ¬ IsSquare (n : ℤ)) (hnorm : Ideal.absNorm I = n) :
    ¬ I.IsPrincipal := by
  refine not_isPrincipal_of_absNorm_and_pell_unit squarefree_195 mod_four_ne_one_195
    (u := 14) (v := 1) (by norm_num) (by norm_num) (by norm_num) hn0 hnorm ?_
  intro y hy
  have hy0 : y = 0 := by nlinarith
  subst hy0
  refine ⟨by simpa using hnsq, ?_⟩
  rintro ⟨r, hr⟩
  have h0 : 0 ≤ r * r := mul_self_nonneg r
  omega

/-- **Maximal principal ideal divisors of unequal lengths in
$\mathcal{O}_{\mathbb{Q}(\sqrt{195})}$**: the prime ideals $\mathfrak{p}_3 = (3, \sqrt{195})$,
$\mathfrak{p}_5 = (5, \sqrt{195})$, and $\mathfrak{p}_{13} = (13, \sqrt{195})$ satisfy
$[\mathfrak{p}_i] \neq 1$, $[\mathfrak{p}_i]^2 = 1$,
$\mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_{13} = (\sqrt{195})$, and
$[\mathfrak{p}_i][\mathfrak{p}_j] \neq 1$ for $i \neq j$. For
$I = \mathfrak{p}_3^2 \mathfrak{p}_5^2 \mathfrak{p}_{13}$, both
$J_1 = \mathfrak{p}_3^2 \mathfrak{p}_5^2 = (15)$ and
$J_2 = \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_{13} = (\sqrt{195})$ are maximal principal ideal
divisors of $I$ of distinct prime-factor lengths $4$ and $3$, and
`Ideal.principalDivisorCount I = 5`.
-/
theorem quad195_example2 :
    let 𝔭₃ := quadIdeal squarefree_195 mod_four_ne_one_195 3 0
    let 𝔭₅ := quadIdeal squarefree_195 mod_four_ne_one_195 5 0
    let 𝔭₁₃ := quadIdeal squarefree_195 mod_four_ne_one_195 13 0
    let I := 𝔭₃ ^ 2 * 𝔭₅ ^ 2 * 𝔭₁₃
    let J₁ := 𝔭₃ ^ 2 * 𝔭₅ ^ 2
    let J₂ := 𝔭₃ * 𝔭₅ * 𝔭₁₃
    (𝔭₃.IsPrime ∧ 𝔭₅.IsPrime ∧ 𝔭₁₃.IsPrime) ∧
    (IsDedekindDomain.idealClass 𝔭₃ ≠ 1 ∧ IsDedekindDomain.idealClass 𝔭₅ ≠ 1 ∧
      IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1) ∧
    (IsDedekindDomain.idealClass 𝔭₃ ^ 2 = 1 ∧ IsDedekindDomain.idealClass 𝔭₅ ^ 2 = 1 ∧
      IsDedekindDomain.idealClass 𝔭₁₃ ^ 2 = 1) ∧
    (J₂ = Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ∧
      IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ *
        IsDedekindDomain.idealClass 𝔭₁₃ = 1) ∧
    (IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ ≠ 1 ∧
      IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1 ∧
      IsDedekindDomain.idealClass 𝔭₅ * IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1) ∧
    (J₁ = Ideal.span ({(15 : _)} : Set _) ∧
      Ideal.IsMaximalPrincipalDivisor J₁ I ∧
      Ideal.IsMaximalPrincipalDivisor J₂ I ∧
      (UniqueFactorizationMonoid.normalizedFactors J₁).card = 4 ∧
      (UniqueFactorizationMonoid.normalizedFactors J₂).card = 3 ∧
      Ideal.principalDivisorCount I = 5) := by
  dsimp only
  set 𝔭₃ := quadIdeal squarefree_195 mod_four_ne_one_195 3 0
  set 𝔭₅ := quadIdeal squarefree_195 mod_four_ne_one_195 5 0
  set 𝔭₁₃ := quadIdeal squarefree_195 mod_four_ne_one_195 13 0
  set I := 𝔭₃ ^ 2 * 𝔭₅ ^ 2 * 𝔭₁₃
  set J₁ := 𝔭₃ ^ 2 * 𝔭₅ ^ 2
  set J₂ := 𝔭₃ * 𝔭₅ * 𝔭₁₃
  have h3m : ((0 : ℤ) ^ 2 - 195) % (3 : ℕ) = 0 := by decide
  have h5m : ((0 : ℤ) ^ 2 - 195) % (5 : ℕ) = 0 := by decide
  have h13m : ((0 : ℤ) ^ 2 - 195) % (13 : ℕ) = 0 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp₃ : 𝔭₃.IsPrime := isPrime_quadIdeal squarefree_195 mod_four_ne_one_195 Nat.prime_three h3m
  have hp₅ : 𝔭₅.IsPrime := isPrime_quadIdeal squarefree_195 mod_four_ne_one_195 Nat.prime_five h5m
  have hp₁₃ : 𝔭₁₃.IsPrime := isPrime_quadIdeal squarefree_195 mod_four_ne_one_195 hp13 h13m
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 :=
    absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h3m
  have hn₅ : Ideal.absNorm 𝔭₅ = 5 :=
    absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h5m
  have hn₁₃ : Ideal.absNorm 𝔭₁₃ = 13 :=
    absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h13m
  have h0₃ : 𝔭₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h3m
  have h0₅ : 𝔭₅ ≠ ⊥ := quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h5m
  have h0₁₃ : 𝔭₁₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h13m
  have hnp₃ : ¬ 𝔭₃.IsPrincipal := quad195_not_isPrincipal_of_absNorm_lt_26 (n := 3) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num)) hn₃
  have hnp₅ : ¬ 𝔭₅.IsPrincipal := quad195_not_isPrincipal_of_absNorm_lt_26 (n := 5) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num)) hn₅
  have hnp₁₃ : ¬ 𝔭₁₃.IsPrincipal := quad195_not_isPrincipal_of_absNorm_lt_26 (n := 13) (by norm_num)
    (by norm_num) (not_isSquare_of_between_sq (k := 3) (by norm_num) (by norm_num) (by norm_num))
    hn₁₃
  have hram_sq : ∀ {p : ℕ} (hp : p ∣ 195) (hpm : ((0 : ℤ) ^ 2 - 195) % (p : ℕ) = 0),
      0 < p →
      quadIdeal squarefree_195 mod_four_ne_one_195 p 0 ^ 2 =
        Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
    intro p hp hpm hp0
    obtain ⟨q, hq⟩ := hp
    have hle : quadIdeal squarefree_195 mod_four_ne_one_195 p 0 ^ 2 ≤
        Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
      rw [sq, quadIdeal_def, Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad195Equiv.symm ⟨0, 1⟩ * quad195Equiv.symm ⟨0, 1⟩ =
            (p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) * (q : _) := by
          apply quad195Equiv.injective
          rw [map_mul, map_mul, quad195Equiv.apply_symm_apply, map_natCast, map_natCast]
          apply QuadraticAlgebra.ext
          · change (0 : ℤ) * 0 + 195 * 1 * 1 = ((p : QuadraticAlgebra ℤ 195 0) * q).re
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
              QuadraticAlgebra.im_natCast]
            have hqz : (195 : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
            linarith
          · change (0 : ℤ) * 1 + 1 * 0 + 0 * 1 * 1 = ((p : QuadraticAlgebra ℤ 195 0) * q).im
            simp
        change quad195Equiv.symm ⟨0, 1⟩ * quad195Equiv.symm ⟨0, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hnormp : Ideal.absNorm
        (Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _)) = p ^ 2 := by
      rw [quad195_natCast p, quad195Equiv_def, absNorm_span_singleton_symm]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      rw [← Int.natCast_pow, Int.natAbs_natCast]
    have hne : quadIdeal squarefree_195 mod_four_ne_one_195 p 0 ^ 2 ≠ ⊥ :=
      pow_ne_zero 2 (quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 hp0 hpm)
    exact ideal_eq_of_le_of_absNorm_eq hle hne
      (by rw [map_pow, absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 hp0 hpm, hnormp])
  have hsq₃ : 𝔭₃ ^ 2 = Ideal.span ({(3 : _)} : Set _) := hram_sq (by decide) h3m (by norm_num)
  have hsq₅ : 𝔭₅ ^ 2 = Ideal.span ({(5 : _)} : Set _) := hram_sq (by decide) h5m (by norm_num)
  have hsq₁₃ : 𝔭₁₃ ^ 2 = Ideal.span ({(13 : _)} : Set _) := hram_sq (by decide) h13m (by norm_num)
  have hJ₁_eq : J₁ = Ideal.span ({(15 : _)} : Set _) := by
    rw [show J₁ = 𝔭₃ ^ 2 * 𝔭₅ ^ 2 from rfl, hsq₃, hsq₅, Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hJ₂_eq : J₂ = Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) := by
    have hle3 : Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₃ :=
      span_singleton_le_quadIdeal squarefree_195 mod_four_ne_one_195 h3m ⟨0, 1⟩ (by decide)
    have hle5 : Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₅ :=
      span_singleton_le_quadIdeal squarefree_195 mod_four_ne_one_195 h5m ⟨0, 1⟩ (by decide)
    have hle13 : Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₁₃ :=
      span_singleton_le_quadIdeal squarefree_195 mod_four_ne_one_195 h13m ⟨0, 1⟩ (by decide)
    have hle35 : Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₃ * 𝔭₅ :=
      le_mul_of_le_of_coprime_absNorm hle3 hle5 (by rw [hn₃, hn₅]; decide)
    have hnorm : Ideal.absNorm (Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _)) = 195 := by
      rw [quad195Equiv_def, absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({quad195Equiv.symm ⟨0, 1⟩} : Set _) ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hnorm
      omega
    exact (eq_mul_of_le_of_coprime_absNorm hle35 hle13 hne
      (by rw [map_mul, hn₃, hn₅, hn₁₃]; decide)
      (by rw [map_mul, hn₃, hn₅, hn₁₃, hnorm])).symm
  have hc₃ : IsDedekindDomain.idealClass 𝔭₃ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₃).mp hnp₃
  have hc₅ : IsDedekindDomain.idealClass 𝔭₅ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₅).mp hnp₅
  have hc₁₃ : IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₁₃).mp hnp₁₃
  have hc₃_sq : IsDedekindDomain.idealClass 𝔭₃ ^ 2 = 1 := by
    rw [sq, ← IsDedekindDomain.idealClass_mul h0₃ h0₃, ← sq, hsq₃,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← hsq₃]; exact pow_ne_zero 2 h0₃)]
    exact ⟨⟨3, rfl⟩⟩
  have hc₅_sq : IsDedekindDomain.idealClass 𝔭₅ ^ 2 = 1 := by
    rw [sq, ← IsDedekindDomain.idealClass_mul h0₅ h0₅, ← sq, hsq₅,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← hsq₅]; exact pow_ne_zero 2 h0₅)]
    exact ⟨⟨5, rfl⟩⟩
  have hc₁₃_sq : IsDedekindDomain.idealClass 𝔭₁₃ ^ 2 = 1 := by
    rw [sq, ← IsDedekindDomain.idealClass_mul h0₁₃ h0₁₃, ← sq, hsq₁₃,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← hsq₁₃]; exact pow_ne_zero 2 h0₁₃)]
    exact ⟨⟨13, rfl⟩⟩
  have hc_prod : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ *
      IsDedekindDomain.idealClass 𝔭₁₃ = 1 := by
    rw [← IsDedekindDomain.idealClass_mul h0₃ h0₅,
      ← IsDedekindDomain.idealClass_mul (mul_ne_zero h0₃ h0₅) h0₁₃,
      show 𝔭₃ * 𝔭₅ * 𝔭₁₃ = J₂ from rfl, hJ₂_eq,
      IsDedekindDomain.idealClass_eq_one_iff
        (by rw [← hJ₂_eq]; exact mul_ne_zero (mul_ne_zero h0₃ h0₅) h0₁₃)]
    exact ⟨⟨quad195Equiv.symm ⟨0, 1⟩, rfl⟩⟩
  have hc35 : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ ≠ 1 := by
    intro h
    rw [h, one_mul] at hc_prod
    exact hc₁₃ hc_prod
  have hc313 : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1 := by
    intro h
    have h' : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₁₃ *
        IsDedekindDomain.idealClass 𝔭₅ = 1 := by
      calc _ = IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ *
            IsDedekindDomain.idealClass 𝔭₁₃ := by ac_rfl
        _ = 1 := hc_prod
    rw [h, one_mul] at h'
    exact hc₅ h'
  have hc513 : IsDedekindDomain.idealClass 𝔭₅ * IsDedekindDomain.idealClass 𝔭₁₃ ≠ 1 := by
    intro h
    rw [mul_assoc, h, mul_one] at hc_prod
    exact hc₃ hc_prod
  have hI0 : I ≠ ⊥ := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0₃) (pow_ne_zero 2 h0₅)) h0₁₃
  have hJ₁0 : J₁ ≠ ⊥ := mul_ne_zero (pow_ne_zero 2 h0₃) (pow_ne_zero 2 h0₅)
  have hJ₂0 : J₂ ≠ ⊥ := mul_ne_zero (mul_ne_zero h0₃ h0₅) h0₁₃
  have hJ₁_prin : J₁.IsPrincipal := hJ₁_eq ▸ ⟨⟨15, rfl⟩⟩
  have hJ₂_prin : J₂.IsPrincipal := hJ₂_eq ▸ ⟨⟨quad195Equiv.symm ⟨0, 1⟩, rfl⟩⟩
  have hInot : ¬ I.IsPrincipal := by
    intro hIp
    have hcl : IsDedekindDomain.idealClass J₁ * IsDedekindDomain.idealClass 𝔭₁₃ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul hJ₁0 h0₁₃, show J₁ * 𝔭₁₃ = I from rfl,
        IsDedekindDomain.idealClass_eq_one_iff hI0]
      exact hIp
    have hJ₁1 : IsDedekindDomain.idealClass J₁ = 1 :=
      (IsDedekindDomain.idealClass_eq_one_iff hJ₁0).mpr hJ₁_prin
    rw [hJ₁1, one_mul, IsDedekindDomain.idealClass_eq_one_iff h0₁₃] at hcl
    exact hnp₁₃ hcl
  have hmax₁ : Ideal.IsMaximalPrincipalDivisor J₁ I := by
    rw [Ideal.isMaximalPrincipalDivisor_iff, Ideal.isPrincipalIdealDivisor_iff,
      Ideal.isIdealDivisor_iff]
    refine ⟨⟨⟨hI0, ⟨𝔭₁₃, rfl⟩⟩, hJ₁_prin⟩, fun K hK hJ₁K ↦ ?_⟩
    rw [Ideal.isPrincipalIdealDivisor_iff, Ideal.isIdealDivisor_iff] at hK
    obtain ⟨L, rfl⟩ := hJ₁K
    obtain ⟨M, hM⟩ := hK.1.2
    have hLM : L * M = 𝔭₁₃ := mul_left_cancel₀ hJ₁0 (by rw [← mul_assoc, ← hM])
    have hirr : Irreducible 𝔭₁₃ := (Ideal.prime_of_isPrime h0₁₃ hp₁₃).irreducible
    rcases hirr.isUnit_or_isUnit hLM.symm with hLu | hMu
    · rw [Ideal.isUnit_iff.mp hLu, Ideal.mul_top]
    · have hLeq : L = 𝔭₁₃ := by rw [← hLM, Ideal.isUnit_iff.mp hMu, Ideal.mul_top]
      have hKeq : J₁ * L = I := by rw [hLeq]
      exact absurd (hKeq ▸ hK.2) hInot
  have hIJ₂ : I = J₂ * (𝔭₃ * 𝔭₅) := by
    change 𝔭₃ ^ 2 * 𝔭₅ ^ 2 * 𝔭₁₃ = (𝔭₃ * 𝔭₅ * 𝔭₁₃) * (𝔭₃ * 𝔭₅)
    ring
  have hmax₂ : Ideal.IsMaximalPrincipalDivisor J₂ I := by
    rw [Ideal.isMaximalPrincipalDivisor_iff, Ideal.isPrincipalIdealDivisor_iff,
      Ideal.isIdealDivisor_iff]
    refine ⟨⟨⟨hI0, ⟨𝔭₃ * 𝔭₅, hIJ₂⟩⟩, hJ₂_prin⟩, fun K hK hJ₂K ↦ ?_⟩
    rw [Ideal.isPrincipalIdealDivisor_iff, Ideal.isIdealDivisor_iff] at hK
    obtain ⟨L, rfl⟩ := hJ₂K
    obtain ⟨M, hM⟩ := hK.1.2
    have hLM : L * M = 𝔭₃ * 𝔭₅ := mul_left_cancel₀ hJ₂0 (by rw [← mul_assoc, ← hM, hIJ₂])
    have hL0 : L ≠ ⊥ := left_ne_zero_of_mul (hLM ▸ mul_ne_zero h0₃ h0₅)
    have hLprin : L.IsPrincipal := by
      have hcl : IsDedekindDomain.idealClass J₂ * IsDedekindDomain.idealClass L = 1 := by
        rw [← IsDedekindDomain.idealClass_mul hJ₂0 hL0,
          IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero hJ₂0 hL0)]
        exact hK.2
      have hJ₂1 : IsDedekindDomain.idealClass J₂ = 1 :=
        (IsDedekindDomain.idealClass_eq_one_iff hJ₂0).mpr hJ₂_prin
      rw [hJ₂1, one_mul, IsDedekindDomain.idealClass_eq_one_iff hL0] at hcl
      exact hcl
    have hLdvd : L ∣ 𝔭₃ * 𝔭₅ := ⟨M, hLM.symm⟩
    have hLnorm_dvd : Ideal.absNorm L ∣ 15 := by
      simpa [map_mul, hn₃, hn₅] using map_dvd Ideal.absNorm hLdvd
    have hLpos : 0 < Ideal.absNorm L := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hL0)
    have hL1 : Ideal.absNorm L = 1 := by
      by_contra hne1
      have hle15 : Ideal.absNorm L ≤ 15 := Nat.le_of_dvd (by norm_num) hLnorm_dvd
      have hlt26 : Ideal.absNorm L < 26 := by omega
      have hcases : Ideal.absNorm L = 3 ∨ Ideal.absNorm L = 5 ∨ Ideal.absNorm L = 15 := by
        obtain ⟨k, hk⟩ := hLnorm_dvd
        have hk15 : k ≤ 15 := by nlinarith
        interval_cases k <;> omega
      have hnsq : ¬ IsSquare (Ideal.absNorm L : ℤ) := by
        rcases hcases with h | h | h <;> rw [h]
        · exact not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num)
        · exact not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num)
        · exact not_isSquare_of_between_sq (k := 3) (by norm_num) (by norm_num) (by norm_num)
      exact quad195_not_isPrincipal_of_absNorm_lt_26 hLpos hlt26 hnsq rfl hLprin
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top]
  have hlen₁ : (UniqueFactorizationMonoid.normalizedFactors J₁).card = 4 := by
    rw [show J₁ = 𝔭₃ ^ 2 * 𝔭₅ ^ 2 from rfl,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 h0₃) (pow_ne_zero 2 h0₅),
      UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow
        (Ideal.prime_of_isPrime h0₃ hp₃).irreducible 2,
      UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow
        (Ideal.prime_of_isPrime h0₅ hp₅).irreducible 2]
    simp
  have hlen₂ : (UniqueFactorizationMonoid.normalizedFactors J₂).card = 3 := by
    rw [show J₂ = 𝔭₃ * 𝔭₅ * 𝔭₁₃ from rfl,
      UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero h0₃ h0₅) h0₁₃,
      UniqueFactorizationMonoid.normalizedFactors_mul h0₃ h0₅,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime h0₃ hp₃).irreducible,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime h0₅ hp₅).irreducible,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime h0₁₃ hp₁₃).irreducible]
    simp
  have hcount : Ideal.principalDivisorCount I = 5 := by
    let P : Fin 3 → _root_.IsDedekindDomain.HeightOneSpectrum
        (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) :=
      ![⟨𝔭₃, hp₃, h0₃⟩, ⟨𝔭₅, hp₅, h0₅⟩, ⟨𝔭₁₃, hp₁₃, h0₁₃⟩]
    have hPinj : Function.Injective P := by
      intro i j hij
      have hnorm := congrArg (fun v ↦ Ideal.absNorm v.asIdeal) hij
      fin_cases i <;> fin_cases j <;> simp [P, hn₃, hn₅, hn₁₃] at hnorm ⊢
    have hIprod : I = ∏ i : Fin 3, (P i).asIdeal ^ (![2, 2, 1] i) := by
      simp [P, I, Fin.prod_univ_three]
    rw [hIprod, Ideal.principalDivisorCount_prod_pow_eq_oneProdMultCount hPinj ![2, 2, 1]]
    let rKlein : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]
    have hsub : CommMonoid.oneProdSubseqTuples
        (fun i : Fin 3 ↦ IsDedekindDomain.idealClass (P i).asIdeal) ![2, 2, 1] =
      AddCommMonoid.zeroSumSubseqTuples rKlein ![2, 2, 1] := by
      ext f
      rw [CommMonoid.mem_oneProdSubseqTuples, AddCommMonoid.mem_zeroSumSubseqTuples]
      refine and_congr_right fun hle ↦ ?_
      have h0 : f 0 ≤ 2 := hle 0
      have h1 : f 1 ≤ 2 := hle 1
      have h2 : f 2 ≤ 1 := hle 2
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, P, rKlein, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      interval_cases (f 0) <;> interval_cases (f 1) <;> interval_cases (f 2) <;>
        first
        | exact iff_of_true (by simp [hc₃_sq, hc₅_sq, hc_prod]) (by decide)
        | exact iff_of_false
            (by simp [hc₃_sq, hc₅_sq, hc₃, hc₅, hc₁₃, hc35, hc313, hc513]) (by decide)
    rw [CommMonoid.oneProdMultCount_def, hsub, ← AddCommMonoid.zeroSumMultCount_def]
    exact AddCommMonoid.zeroSumMultCount_klein_four_example.1
  exact ⟨⟨hp₃, hp₅, hp₁₃⟩, ⟨hc₃, hc₅, hc₁₃⟩, ⟨hc₃_sq, hc₅_sq, hc₁₃_sq⟩, ⟨hJ₂_eq, hc_prod⟩,
    ⟨hc35, hc313, hc513⟩, ⟨hJ₁_eq, hmax₁, hmax₂, hlen₁, hlen₂, hcount⟩⟩

/-- **Class group of $\mathbb{Q}(\sqrt{195})$ is isomorphic to the Klein four-group
$C_2 \times C_2$**: proved via Minkowski's bound ($\sqrt{195} < 14$) using the ramified primes
$2, 3, 5, 13$ and the inert primes $7, 11$. -/
theorem classGroup_quad195_equiv :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  have hex := quad195_example2
  set 𝔭₂ := quadIdeal squarefree_195 mod_four_ne_one_195 2 1
  set 𝔭₃ := quadIdeal squarefree_195 mod_four_ne_one_195 3 0
  set 𝔭₅ := quadIdeal squarefree_195 mod_four_ne_one_195 5 0
  set 𝔭₁₃ := quadIdeal squarefree_195 mod_four_ne_one_195 13 0
  set c₃ := IsDedekindDomain.idealClass 𝔭₃
  set c₅ := IsDedekindDomain.idealClass 𝔭₅
  set c₁₃ := IsDedekindDomain.idealClass 𝔭₁₃
  have h2m : ((1 : ℤ) ^ 2 - 195) % (2 : ℕ) = 0 := by decide
  have h3m : ((0 : ℤ) ^ 2 - 195) % (3 : ℕ) = 0 := by decide
  have h5m : ((0 : ℤ) ^ 2 - 195) % (5 : ℕ) = 0 := by decide
  have h13m : ((0 : ℤ) ^ 2 - 195) % (13 : ℕ) = 0 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hc₃ : c₃ ≠ 1 := hex.2.1.1
  have hc₅ : c₅ ≠ 1 := hex.2.1.2.1
  have hc₃_sq : c₃ ^ 2 = 1 := hex.2.2.1.1
  have hc₅_sq : c₅ ^ 2 = 1 := hex.2.2.1.2.1
  have hc₁₃_sq : c₁₃ ^ 2 = 1 := hex.2.2.1.2.2
  have hc_prod : c₃ * c₅ * c₁₃ = 1 := hex.2.2.2.1.2
  have hc35 : c₃ * c₅ ≠ 1 := hex.2.2.2.2.1.1
  have hc₁₃_eq : c₁₃ = c₃ * c₅ := by
    calc c₁₃ = 1 * c₁₃ := (one_mul _).symm
      _ = (c₃ * c₅ * c₁₃) * c₁₃ := by rw [hc_prod]
      _ = (c₃ * c₅) * c₁₃ ^ 2 := by rw [sq, mul_assoc]
      _ = c₃ * c₅ := by rw [hc₁₃_sq, mul_one]
  have hpow : ∀ (g : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))),
      g ^ 2 = 1 → ∀ a b : ZMod 2, g ^ (a + b).val = g ^ a.val * g ^ b.val := by
    intro g hg a b
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 2, pow_add, pow_mul, hg, one_pow, one_mul]
  let φ : Multiplicative (ZMod 2 × ZMod 2) →*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) :=
    { toFun := fun x ↦ c₃ ^ (Multiplicative.toAdd x).1.val * c₅ ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, hpow c₃ hc₃_sq, hpow c₅ hc₅_sq]
        ac_rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hker : ∀ a b : ZMod 2, c₃ ^ a.val * c₅ ^ b.val = 1 → a = 0 ∧ b = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact ⟨rfl, rfl⟩
      · exact absurd (by simpa using (show c₃ ^ 0 * c₅ ^ 1 = 1 from hab)) hc₅
      · exact absurd (by simpa using (show c₃ ^ 1 * c₅ ^ 0 = 1 from hab)) hc₃
      · exact absurd (by simpa using (show c₃ ^ 1 * c₅ ^ 1 = 1 from hab)) hc35
    have h1 := hker (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2 hx
    exact Multiplicative.toAdd.injective (Prod.ext h1.1 h1.2)
  have hram_sq : ∀ {p : ℕ}, p ∣ 195 → ((0 : ℤ) ^ 2 - 195) % (p : ℕ) = 0 → 0 < p →
      quadIdeal squarefree_195 mod_four_ne_one_195 p 0 ^ 2 =
        Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
    intro p hp hpm hp0
    obtain ⟨q, hq⟩ := hp
    have hle : quadIdeal squarefree_195 mod_four_ne_one_195 p 0 ^ 2 ≤
        Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
      rw [sq, quadIdeal_def, Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad195Equiv.symm ⟨0, 1⟩ * quad195Equiv.symm ⟨0, 1⟩ =
            (p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) * (q : _) := by
          apply quad195Equiv.injective
          rw [map_mul, map_mul, quad195Equiv.apply_symm_apply, map_natCast, map_natCast]
          apply QuadraticAlgebra.ext
          · change (0 : ℤ) * 0 + 195 * 1 * 1 = ((p : QuadraticAlgebra ℤ 195 0) * q).re
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
              QuadraticAlgebra.im_natCast]
            have hqz : (195 : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
            linarith
          · change (0 : ℤ) * 1 + 1 * 0 + 0 * 1 * 1 = ((p : QuadraticAlgebra ℤ 195 0) * q).im
            simp
        change quad195Equiv.symm ⟨0, 1⟩ * quad195Equiv.symm ⟨0, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hnormp : Ideal.absNorm
        (Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _)) = p ^ 2 := by
      rw [quad195_natCast p, quad195Equiv_def, absNorm_span_singleton_symm]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      rw [← Int.natCast_pow, Int.natAbs_natCast]
    exact ideal_eq_of_le_of_absNorm_eq hle
      (pow_ne_zero 2 (quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 hp0 hpm))
      (by rw [map_pow, absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 hp0 hpm, hnormp])
  have hsq2 : 𝔭₂ ^ 2 =
      Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
    have hle : 𝔭₂ ^ 2 ≤
        Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _) := by
      rw [show 𝔭₂ = quadIdeal squarefree_195 mod_four_ne_one_195 2 1 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad195Equiv.symm ⟨1, 1⟩ * quad195Equiv.symm ⟨1, 1⟩ =
            ((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) * quad195Equiv.symm ⟨98, 1⟩ := by
          apply quad195Equiv.injective
          simp only [map_mul, map_natCast, quad195Equiv.apply_symm_apply]
          decide
        change quad195Equiv.symm ⟨1, 1⟩ * quad195Equiv.symm ⟨1, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hn2 : Ideal.absNorm 𝔭₂ = 2 :=
      absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h2m
    have hnorm2 : Ideal.absNorm
        (Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))} : Set _)) = 4 := by
      rw [quad195_natCast 2, quad195Equiv_def, absNorm_span_singleton_symm]
      decide
    exact ideal_eq_of_le_of_absNorm_eq hle
      (pow_ne_zero 2 (quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h2m))
      (by rw [map_pow, hn2, hnorm2]; norm_num)
  have h13_2 : Ideal.span ({quad195Equiv.symm ⟨13, 1⟩} : Set _) = 𝔭₂ * 𝔭₁₃ := by
    have hle2 : Ideal.span ({quad195Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₂ :=
      span_singleton_le_quadIdeal squarefree_195 mod_four_ne_one_195 h2m ⟨13, 1⟩ (by decide)
    have hle13 : Ideal.span ({quad195Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₁₃ :=
      span_singleton_le_quadIdeal squarefree_195 mod_four_ne_one_195 h13m ⟨13, 1⟩ (by decide)
    have hnorm : Ideal.absNorm (Ideal.span ({quad195Equiv.symm ⟨13, 1⟩} : Set _)) = 26 := by
      rw [quad195Equiv_def, absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({quad195Equiv.symm ⟨13, 1⟩} : Set _) ≠ ⊥ :=
      fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
    have hn2 : Ideal.absNorm 𝔭₂ = 2 :=
      absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h2m
    have hn13 : Ideal.absNorm 𝔭₁₃ = 13 :=
      absNorm_quadIdeal squarefree_195 mod_four_ne_one_195 (by norm_num) h13m
    exact eq_mul_of_le_of_coprime_absNorm hle2 hle13 hne (by rw [hn2, hn13]; decide)
      (by rw [hn2, hn13, hnorm])
  have hc₂_eq : IsDedekindDomain.idealClass 𝔭₂ = c₁₃ := by
    have h0₂ : 𝔭₂ ≠ ⊥ := quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h2m
    have h0₁₃ : 𝔭₁₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_195 mod_four_ne_one_195 (by norm_num) h13m
    have hmul : IsDedekindDomain.idealClass 𝔭₂ * c₁₃ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₂ h0₁₃, ← h13_2,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [h13_2]; exact mul_ne_zero h0₂ h0₁₃)]
      exact ⟨⟨quad195Equiv.symm ⟨13, 1⟩, rfl⟩⟩
    calc IsDedekindDomain.idealClass 𝔭₂ = IsDedekindDomain.idealClass 𝔭₂ * 1 := (mul_one _).symm
      _ = IsDedekindDomain.idealClass 𝔭₂ * (c₁₃ * c₁₃) := by rw [← sq, hc₁₃_sq]
      _ = (IsDedekindDomain.idealClass 𝔭₂ * c₁₃) * c₁₃ := (mul_assoc _ _ _).symm
      _ = c₁₃ := by rw [hmul, one_mul]
  have hc₃_mem : c₃ ∈ φ.range :=
    ⟨Multiplicative.ofAdd (1, 0), by change c₃ ^ 1 * c₅ ^ 0 = c₃; simp⟩
  have hc₅_mem : c₅ ∈ φ.range :=
    ⟨Multiplicative.ofAdd (0, 1), by change c₃ ^ 0 * c₅ ^ 1 = c₅; simp⟩
  have hc₁₃_mem : c₁₃ ∈ φ.range := hc₁₃_eq ▸ φ.range.mul_mem hc₃_mem hc₅_mem
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hcx : _root_.NumberField.InfinitePlace.nrComplexPlaces
      (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) = 0 :=
    _root_.NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr
      (by rw [discr_quad195]; norm_num) (by omega)
  have hM : (4 / Real.pi) ^ _root_.NumberField.InfinitePlace.nrComplexPlaces
        (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) *
      (((Module.finrank ℚ (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)).factorial : ℝ) /
        (Module.finrank ℚ (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)) ^
          Module.finrank ℚ (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) *
        Real.sqrt |(_root_.NumberField.discr (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) : ℝ)|) <
          14 := by
    rw [hcx, pow_zero, one_mul, hfin, discr_quad195]
    norm_num
    have hsq : Real.sqrt 780 < 28 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hprime_mem : ∀ P : Ideal (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0)),
      P.IsPrime → P ≠ ⊥ → Ideal.absNorm P ≤ 13 → IsDedekindDomain.idealClass P ∈ φ.range := by
    intro P hP hP0 hPle
    obtain ⟨p, hp, hpdvd, hPspan⟩ := exists_prime_dvd_span_of_isPrime hP hP0
    have hPpos : 0 < Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
    have hple : p ≤ 13 := le_trans (Nat.le_of_dvd hPpos hpdvd) hPle
    have hIp : Prime P := Ideal.prime_of_isPrime hP0 hP
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [← hsq2] at hPspan
      have hPeq : P = 𝔭₂ :=
        ((isMaximal_quadIdeal squarefree_195 mod_four_ne_one_195 Nat.prime_two h2m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq, hc₂_eq]
      exact hc₁₃_mem
    · rw [← hram_sq (by decide) h3m (by norm_num)] at hPspan
      have hPeq : P = 𝔭₃ :=
        ((isMaximal_quadIdeal squarefree_195 mod_four_ne_one_195 Nat.prime_three h3m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq]
      exact hc₃_mem
    · exact absurd hp (by decide)
    · rw [← hram_sq (by decide) h5m (by norm_num)] at hPspan
      have hPeq : P = 𝔭₅ :=
        ((isMaximal_quadIdeal squarefree_195 mod_four_ne_one_195 Nat.prime_five h5m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq]
      exact hc₅_mem
    · exact absurd hp (by decide)
    · have hPeq := eq_span_prime_of_prime_dvd_span_of_not_sq_mod squarefree_195 mod_four_ne_one_195
        hp (by decide) hP hPspan
      have hcl1 : IsDedekindDomain.idealClass P = 1 :=
        (IsDedekindDomain.idealClass_eq_one_iff hP0).mpr (hPeq ▸ ⟨⟨7, rfl⟩⟩)
      rw [hcl1]
      exact φ.range.one_mem
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · have hPeq := eq_span_prime_of_prime_dvd_span_of_not_sq_mod squarefree_195 mod_four_ne_one_195
        hp (by decide) hP hPspan
      have hcl1 : IsDedekindDomain.idealClass P = 1 :=
        (IsDedekindDomain.idealClass_eq_one_iff hP0).mpr (hPeq ▸ ⟨⟨11, rfl⟩⟩)
      rw [hcl1]
      exact φ.range.one_mem
    · exact absurd hp (by decide)
    · rw [← hram_sq (by decide) h13m (by norm_num)] at hPspan
      have hPeq : P = 𝔭₁₃ :=
        ((isMaximal_quadIdeal squarefree_195 mod_four_ne_one_195 hp13 h13m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq]
      exact hc₁₃_mem
  have hsurj : Function.Surjective φ := by
    intro C
    obtain ⟨I, hIC, hIle⟩ := _root_.NumberField.exists_ideal_in_class_of_norm_le C
    have hIlt : (I.1.absNorm : ℝ) < 14 := hIle.trans_lt hM
    have hIle13 : I.1.absNorm ≤ 13 := by
      have : I.1.absNorm < 14 := by exact_mod_cast hIlt
      omega
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hCeq : C = IsDedekindDomain.idealClass I.1 := by
      rw [← hIC, IsDedekindDomain.idealClass_eq_mk0 hI0]
    rw [hCeq]
    exact idealClass_mem_of_forall_prime_norm_le hprime_mem hI0 hIle13
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- **Class number of $\mathbb{Q}(\sqrt{195})$ equals $4$**. -/
theorem classNumber_quad195 :
    _root_.NumberField.classNumber (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0) = 4 := by
  obtain ⟨e⟩ := classGroup_quad195_equiv
  change Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((195 : ℤ) : ℚ) 0))) = 4
  rw [Fintype.card_congr e.toEquiv]
  decide

end Quad195

end QuadraticExamples

end Papers.arxiv_2605_19177

end
