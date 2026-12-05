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
# Quadratic Field Examples: $\mathbb{Q}(\sqrt{219})$ and $\mathbb{Q}(\sqrt{399})$

This module formalizes the remaining two concrete quadratic number field examples from Sections 2
and 3 of Ángel Martínez-Avelar and Mario Pineda-Ruelas, *A formula of counting divisors in
integers rings: a generalization of the divisor function $d_0(n)$* (`arXiv:2605.19177`):

1. **$\mathbb{Q}(\sqrt{219})$ (Section 2, `\label{ej1}`, lines 206–258)**:
   * $\mathrm{Cl}(\mathbb{Q}(\sqrt{219})) \cong \mathbb{Z}/4\mathbb{Z}$ (proved unconditionally
     via Minkowski's bound, with class number $4$ and cyclic class group);
   * $\mathfrak{p}_2 = (2, 1 + \sqrt{219})$, $\mathfrak{p}_3 = (3, \sqrt{219})$,
     $\mathfrak{p}_5 = (5, 3 + \sqrt{219})$, and $\mathfrak{p}_7 = (7, 3 + \sqrt{219})$ are four
     distinct non-principal prime ideals of norms $2, 3, 5, 7$;
   * $(3 + \sqrt{219}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_7$;
   * all six two-factor products and all four three-factor products match the explicit ideals listed
     in the paper, with only $\mathfrak{p}_2 \mathfrak{p}_3 = (-15 + \sqrt{219})$ and
     $\mathfrak{p}_5 \mathfrak{p}_7 = (-29 + 2\sqrt{219})$ being principal;
   * `Ideal.principalDivisorCount (Ideal.span {3 + √219}) = 4`, the element factorizations
     $3 + \sqrt{219} = (-15 + \sqrt{219})(-44 - 3\sqrt{219}) = (-29 + 2\sqrt{219})(15 + \sqrt{219})$
     hold, $[\mathfrak{p}_5]$ has order $4$ in $\mathrm{Cl}(\mathbb{Q}(\sqrt{219}))$, and
     $3 + \sqrt{219}$ is reducible (providing a genuine number-field counterexample showing that a
     product of four non-principal prime ideals need not be irreducible).
2. **$\mathbb{Q}(\sqrt{399})$ (Section 3, lines 347–354 — compiling errata disproof)**:
   * $\mathfrak{p}_1 = (2, 1 + \sqrt{399})$, $\mathfrak{p}_2 = (3, \sqrt{399})$,
     $\mathfrak{p}_3 = (7, \sqrt{399})$, and $\mathfrak{p}_4 = (19, \sqrt{399})$ are four distinct
     non-principal prime ideals of norms $2, 3, 7, 19$;
   * all three printed ideal equalities on lines 349 and 353 are disproved:
     $(\sqrt{399}) \neq \mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$ (norms $399
     \neq 798$; in fact $(\sqrt{399}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$, so
     $\sqrt{399}$ is irreducible and $\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$
     is non-principal), $(19 + \sqrt{399}) \neq \mathfrak{p}_1 \mathfrak{p}_2$ (norms $38 \neq 6$;
     in fact $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_4$ and $\mathfrak{p}_1 \mathfrak{p}_2$
     is non-principal), and $(2 + \sqrt{399}) \neq \mathfrak{p}_3 \mathfrak{p}_4$ (norms $395 \neq
     133$, and $\mathfrak{p}_3 \mathfrak{p}_4$ is non-principal).

## Main declarations

* `QuadraticExamples.squarefree_219`, `QuadraticExamples.mod_four_ne_one_219`,
  `QuadraticExamples.quad219Equiv`, `QuadraticExamples.quad219_example3`,
  `QuadraticExamples.classGroup_quad219_equiv`, `QuadraticExamples.classNumber_quad219`,
  `QuadraticExamples.isCyclic_classGroup_quad219`,
  `QuadraticExamples.squarefree_399`, `QuadraticExamples.mod_four_ne_one_399`,
  `QuadraticExamples.quad399Equiv`, `QuadraticExamples.quad399_erratum_disproof`.

## Source correspondence

Corresponds to `angel-mario.tex` Section 2 `\label{ej1}`
(lines 206–258) and Section 3 (lines 347–354).

## Formalization notes

* Section 3 (lines 347–354): `QuadraticExamples.quad399_erratum_disproof` disproves the three
  printed ideal identities $(\sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3
  \mathfrak{p}_4$, $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_2$, and
  $(2 + \sqrt{399}) = \mathfrak{p}_3 \mathfrak{p}_4$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{399})}$,
  and proves the actual factorizations $(\sqrt{399}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$
  (whence $\sqrt{399}$ is irreducible) and $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_4$. The
  general four-factor non-irreducibility claim remains true and is witnessed on a genuine number
  ring by $3 + \sqrt{219} = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_7$ in
  `QuadraticExamples.quad219_example3`.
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

private lemma span_le_quadIdeal {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {n : ℕ} {r : ℤ}
    (hr : (r ^ 2 - d) % (n : ℤ) = 0) (z : QuadraticAlgebra ℤ d 0)
    (hz : (z.re - r * z.im) % (n : ℤ) = 0) :
    Ideal.span ({(QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z} : Set _) ≤
      quadIdeal hsf hd4 n r := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (mem_quadIdeal_iff hsf hd4 hr z).mpr hz

/-! ### 1. Example 3 (`\label{ej1}`): $K = \mathbb{Q}(\sqrt{219})$ -/

section Quad219

/-- Certificate that $219$ is not a square in $\mathbb{Z}$. -/
local instance instFactNotIsSquare219 : Fact (¬ IsSquare (219 : ℤ)) :=
  ⟨not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num)⟩

/-- $219 = 3 \cdot 73$ is squarefree in $\mathbb{Z}$. -/
theorem squarefree_219 : Squarefree (219 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  have hp73 : Nat.Prime 73 := by decide
  change Squarefree (3 * 73 : ℕ)
  exact nat_squarefree_mul (by decide) Nat.prime_three.squarefree hp73.squarefree

/-- $219 \not\equiv 1 \pmod 4$. -/
theorem mod_four_ne_one_219 : (219 : ℤ) % 4 ≠ 1 := by decide

/-- Ring-of-integers isomorphism $\mathcal{O}_{\mathbb{Q}(\sqrt{219})} \simeq_{\mathbb{Z}}
\mathbb{Z}[\sqrt{219}]$. -/
noncomputable def quad219Equiv :
    𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 219 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv squarefree_219 mod_four_ne_one_219

private lemma quad219Equiv_def :
    quad219Equiv = QuadraticAlgebra.ringOfIntegersEquiv squarefree_219 mod_four_ne_one_219 := rfl

private lemma quad219_natCast (k : ℕ) :
    (k : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) = quad219Equiv.symm ⟨k, 0⟩ := by
  apply quad219Equiv.injective
  rw [map_natCast, quad219Equiv.apply_symm_apply]
  apply QuadraticAlgebra.ext <;> simp

private lemma quad219_not_isPrincipal_of_absNorm_le_10
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} {n : ℕ}
    (hn0 : 0 < n) (hn10 : n ≤ 10)
    (h0 : ¬ IsSquare (n : ℤ))
    (h1p : ¬ IsSquare (219 + (n : ℤ))) (h1m : ¬ IsSquare (219 - (n : ℤ)))
    (hnorm : Ideal.absNorm I = n) :
    ¬ I.IsPrincipal := by
  refine not_isPrincipal_of_absNorm_and_pell_unit squarefree_219 mod_four_ne_one_219
    (u := 74) (v := 5) (by norm_num) (by norm_num) (by norm_num) hn0 hnorm ?_
  intro y hy
  have hy1 : y ≤ 1 := by nlinarith
  interval_cases y
  · refine ⟨by simpa using h0, ?_⟩
    rintro ⟨r, hr⟩
    have hsq0 : 0 ≤ r * r := mul_self_nonneg r
    omega
  · simpa using And.intro h1p h1m

/-- **Principal ideal divisors of $3 + \sqrt{219}$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{219})}$**:
verifies the prime factorization
$(3 + \sqrt{219}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_7$ into four
non-principal primes, all six two-factor and four three-factor ideal products, exact principality
classification, `Ideal.principalDivisorCount (Ideal.span {3 + √219}) = 4`, both element
factorizations of $3 + \sqrt{219}$, `orderOf (idealClass 𝔭₅) = 4`, and
`¬ Irreducible (3 + √219)`. -/
theorem quad219_example3 :
    let 𝔭₂ := quadIdeal squarefree_219 mod_four_ne_one_219 2 1
    let 𝔭₃ := quadIdeal squarefree_219 mod_four_ne_one_219 3 0
    let 𝔭₅ := quadIdeal squarefree_219 mod_four_ne_one_219 5 3
    let 𝔭₇ := quadIdeal squarefree_219 mod_four_ne_one_219 7 3
    let α := quad219Equiv.symm ⟨3, 1⟩
    let β₁ := quad219Equiv.symm ⟨-15, 1⟩
    let β₂ := quad219Equiv.symm ⟨-29, 2⟩
    (𝔭₂.IsPrime ∧ ¬ 𝔭₂.IsPrincipal ∧
      𝔭₃.IsPrime ∧ ¬ 𝔭₃.IsPrincipal ∧
      𝔭₅.IsPrime ∧ ¬ 𝔭₅.IsPrincipal ∧
      𝔭₇.IsPrime ∧ ¬ 𝔭₇.IsPrincipal) ∧
    (Ideal.span ({α} : Set _) = 𝔭₂ * 𝔭₃ * 𝔭₅ * 𝔭₇ ∧
      Ideal.absNorm (Ideal.span ({α} : Set _)) = 2 * 3 * 5 * 7) ∧
    (𝔭₂ * 𝔭₃ = Ideal.span ({β₁} : Set _) ∧
      𝔭₂ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 10 3 ∧ ¬ (𝔭₂ * 𝔭₅).IsPrincipal ∧
      𝔭₂ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 14 3 ∧ ¬ (𝔭₂ * 𝔭₇).IsPrincipal ∧
      𝔭₃ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 15 3 ∧ ¬ (𝔭₃ * 𝔭₅).IsPrincipal ∧
      𝔭₃ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 21 3 ∧ ¬ (𝔭₃ * 𝔭₇).IsPrincipal ∧
      𝔭₅ * 𝔭₇ = Ideal.span ({β₂} : Set _)) ∧
    (𝔭₂ * 𝔭₃ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 30 3 ∧
        ¬ (𝔭₂ * 𝔭₃ * 𝔭₅).IsPrincipal ∧
      𝔭₂ * 𝔭₃ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 42 3 ∧
        ¬ (𝔭₂ * 𝔭₃ * 𝔭₇).IsPrincipal ∧
      𝔭₂ * 𝔭₅ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 70 3 ∧
        ¬ (𝔭₂ * 𝔭₅ * 𝔭₇).IsPrincipal ∧
      𝔭₃ * 𝔭₅ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 105 3 ∧
        ¬ (𝔭₃ * 𝔭₅ * 𝔭₇).IsPrincipal) ∧
    (Ideal.principalDivisorCount (Ideal.span ({α} : Set _)) = 4 ∧
      α = β₁ * quad219Equiv.symm ⟨-44, -3⟩ ∧
      α = β₂ * quad219Equiv.symm ⟨15, 1⟩ ∧
      orderOf (IsDedekindDomain.idealClass 𝔭₅) = 4 ∧
      ¬ Irreducible α) := by
  dsimp only
  set 𝔭₂ := quadIdeal squarefree_219 mod_four_ne_one_219 2 1
  set 𝔭₃ := quadIdeal squarefree_219 mod_four_ne_one_219 3 0
  set 𝔭₅ := quadIdeal squarefree_219 mod_four_ne_one_219 5 3
  set 𝔭₇ := quadIdeal squarefree_219 mod_four_ne_one_219 7 3
  set α := quad219Equiv.symm ⟨3, 1⟩
  set β₁ := quad219Equiv.symm ⟨-15, 1⟩
  set β₂ := quad219Equiv.symm ⟨-29, 2⟩
  have h2m : ((1 : ℤ) ^ 2 - 219) % (2 : ℕ) = 0 := by decide
  have h3m : ((0 : ℤ) ^ 2 - 219) % (3 : ℕ) = 0 := by decide
  have h5m : ((3 : ℤ) ^ 2 - 219) % (5 : ℕ) = 0 := by decide
  have h7m : ((3 : ℤ) ^ 2 - 219) % (7 : ℕ) = 0 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp₂ : 𝔭₂.IsPrime := isPrime_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_two h2m
  have hp₃ : 𝔭₃.IsPrime := isPrime_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_three h3m
  have hp₅ : 𝔭₅.IsPrime := isPrime_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_five h5m
  have hp₇ : 𝔭₇.IsPrime := isPrime_quadIdeal squarefree_219 mod_four_ne_one_219 hp7 h7m
  have hn₂ : Ideal.absNorm 𝔭₂ = 2 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h2m
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h3m
  have hn₅ : Ideal.absNorm 𝔭₅ = 5 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h5m
  have hn₇ : Ideal.absNorm 𝔭₇ = 7 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h7m
  have h0₂ : 𝔭₂ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h2m
  have h0₃ : 𝔭₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h3m
  have h0₅ : 𝔭₅ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h5m
  have h0₇ : 𝔭₇ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h7m
  have hnp₂ : ¬ 𝔭₂.IsPrincipal := quad219_not_isPrincipal_of_absNorm_le_10 (n := 2) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num)) hn₂
  have hnp₃ : ¬ 𝔭₃.IsPrincipal := quad219_not_isPrincipal_of_absNorm_le_10 (n := 3) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num)) hn₃
  have hnp₅ : ¬ 𝔭₅.IsPrincipal := quad219_not_isPrincipal_of_absNorm_le_10 (n := 5) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num)) hn₅
  have hnp₇ : ¬ 𝔭₇.IsPrincipal := quad219_not_isPrincipal_of_absNorm_le_10 (n := 7) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 15) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num)) hn₇
  have hle_comp : ∀ {n : ℕ} (_ : ((3 : ℤ) ^ 2 - 219) % (n : ℕ) = 0)
      {p : ℕ} {r : ℤ} (hpm : (r ^ 2 - 219) % (p : ℕ) = 0),
      (p : ℤ) ∣ (n : ℤ) → (3 - r) % (p : ℤ) = 0 →
      quadIdeal squarefree_219 mod_four_ne_one_219 n 3 ≤
        quadIdeal squarefree_219 mod_four_ne_one_219 p r := by
    intro n _ p r hpm hpn h3r
    rw [quadIdeal_def, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, quad219_natCast n, quad219Equiv_def,
        mem_quadIdeal_iff squarefree_219 mod_four_ne_one_219 hpm]
      simpa using Int.emod_eq_zero_of_dvd hpn
    · rw [SetLike.mem_coe, mem_quadIdeal_iff squarefree_219 mod_four_ne_one_219 hpm]
      simpa using h3r
  have h23 : 𝔭₂ * 𝔭₃ = Ideal.span ({β₁} : Set _) := by
    have hle2 : Ideal.span ({β₁} : Set _) ≤ 𝔭₂ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h2m ⟨-15, 1⟩ (by decide)
    have hle3 : Ideal.span ({β₁} : Set _) ≤ 𝔭₃ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h3m ⟨-15, 1⟩ (by decide)
    have hnorm : Ideal.absNorm (Ideal.span ({β₁} : Set _)) = 6 := by
      rw [show β₁ = quad219Equiv.symm ⟨-15, 1⟩ from rfl, quad219Equiv_def,
        absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({β₁} : Set _) ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
    exact (eq_mul_of_le_of_coprime_absNorm hle2 hle3 hne (by rw [hn₂, hn₃]; decide)
      (by rw [hn₂, hn₃, hnorm])).symm
  have h57 : 𝔭₅ * 𝔭₇ = Ideal.span ({β₂} : Set _) := by
    have hle5 : Ideal.span ({β₂} : Set _) ≤ 𝔭₅ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h5m ⟨-29, 2⟩ (by decide)
    have hle7 : Ideal.span ({β₂} : Set _) ≤ 𝔭₇ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h7m ⟨-29, 2⟩ (by decide)
    have hnorm : Ideal.absNorm (Ideal.span ({β₂} : Set _)) = 35 := by
      rw [show β₂ = quad219Equiv.symm ⟨-29, 2⟩ from rfl, quad219Equiv_def,
        absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({β₂} : Set _) ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
    exact (eq_mul_of_le_of_coprime_absNorm hle5 hle7 hne (by rw [hn₅, hn₇]; decide)
      (by rw [hn₅, hn₇, hnorm])).symm
  have hαnorm : Ideal.absNorm (Ideal.span ({α} : Set _)) = 2 * 3 * 5 * 7 := by
    rw [show α = quad219Equiv.symm ⟨3, 1⟩ from rfl, quad219Equiv_def, absNorm_span_singleton_symm]
    decide
  have hαfac : Ideal.span ({α} : Set _) = 𝔭₂ * 𝔭₃ * 𝔭₅ * 𝔭₇ := by
    have hα2 : Ideal.span ({α} : Set _) ≤ 𝔭₂ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h2m ⟨3, 1⟩ (by decide)
    have hα3 : Ideal.span ({α} : Set _) ≤ 𝔭₃ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h3m ⟨3, 1⟩ (by decide)
    have hα5 : Ideal.span ({α} : Set _) ≤ 𝔭₅ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h5m ⟨3, 1⟩ (by decide)
    have hα7 : Ideal.span ({α} : Set _) ≤ 𝔭₇ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h7m ⟨3, 1⟩ (by decide)
    have hα23 : Ideal.span ({α} : Set _) ≤ 𝔭₂ * 𝔭₃ :=
      le_mul_of_le_of_coprime_absNorm hα2 hα3 (by rw [hn₂, hn₃]; decide)
    have hα235 : Ideal.span ({α} : Set _) ≤ 𝔭₂ * 𝔭₃ * 𝔭₅ :=
      le_mul_of_le_of_coprime_absNorm hα23 hα5 (by rw [map_mul, hn₂, hn₃, hn₅]; decide)
    have hαne : Ideal.span ({α} : Set _) ≠ ⊥ :=
      fun h ↦ by rw [h, Ideal.absNorm_bot] at hαnorm; omega
    exact eq_mul_of_le_of_coprime_absNorm hα235 hα7 hαne
      (by rw [map_mul, map_mul, hn₂, hn₃, hn₅, hn₇]; decide)
      (by rw [map_mul, map_mul, hn₂, hn₃, hn₅, hn₇, hαnorm])
  have h25 : 𝔭₂ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 10 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (10 : ℕ) = 0 := by decide
    exact (eq_mul_of_le_of_coprime_absNorm
      (hle_comp hm h2m (by decide) (by decide)) (hle_comp hm h5m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [hn₂, hn₅]; decide)
      (by
        rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm, hn₂, hn₅])).symm
  have h27 : 𝔭₂ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 14 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (14 : ℕ) = 0 := by decide
    exact (eq_mul_of_le_of_coprime_absNorm
      (hle_comp hm h2m (by decide) (by decide)) (hle_comp hm h7m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [hn₂, hn₇]; decide)
      (by
        rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm, hn₂, hn₇])).symm
  have h35 : 𝔭₃ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 15 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (15 : ℕ) = 0 := by decide
    exact (eq_mul_of_le_of_coprime_absNorm
      (hle_comp hm h3m (by decide) (by decide)) (hle_comp hm h5m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [hn₃, hn₅]; decide)
      (by
        rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm, hn₃, hn₅])).symm
  have h37 : 𝔭₃ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 21 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (21 : ℕ) = 0 := by decide
    exact (eq_mul_of_le_of_coprime_absNorm
      (hle_comp hm h3m (by decide) (by decide)) (hle_comp hm h7m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [hn₃, hn₇]; decide)
      (by
        rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm, hn₃, hn₇])).symm
  have h235 : 𝔭₂ * 𝔭₃ * 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 30 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (30 : ℕ) = 0 := by decide
    have hle23 : quadIdeal squarefree_219 mod_four_ne_one_219 30 3 ≤ 𝔭₂ * 𝔭₃ :=
      le_mul_of_le_of_coprime_absNorm (hle_comp hm h2m (by decide) (by decide))
        (hle_comp hm h3m (by decide) (by decide)) (by rw [hn₂, hn₃]; decide)
    exact (eq_mul_of_le_of_coprime_absNorm hle23 (hle_comp hm h5m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [map_mul, hn₂, hn₃, hn₅]; decide)
      (by rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm,
        map_mul, hn₂, hn₃, hn₅])).symm
  have h237 : 𝔭₂ * 𝔭₃ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 42 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (42 : ℕ) = 0 := by decide
    have hle23 : quadIdeal squarefree_219 mod_four_ne_one_219 42 3 ≤ 𝔭₂ * 𝔭₃ :=
      le_mul_of_le_of_coprime_absNorm (hle_comp hm h2m (by decide) (by decide))
        (hle_comp hm h3m (by decide) (by decide)) (by rw [hn₂, hn₃]; decide)
    exact (eq_mul_of_le_of_coprime_absNorm hle23 (hle_comp hm h7m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [map_mul, hn₂, hn₃, hn₇]; decide)
      (by rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm,
        map_mul, hn₂, hn₃, hn₇])).symm
  have h257 : 𝔭₂ * 𝔭₅ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 70 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (70 : ℕ) = 0 := by decide
    have hle25 : quadIdeal squarefree_219 mod_four_ne_one_219 70 3 ≤ 𝔭₂ * 𝔭₅ :=
      le_mul_of_le_of_coprime_absNorm (hle_comp hm h2m (by decide) (by decide))
        (hle_comp hm h5m (by decide) (by decide)) (by rw [hn₂, hn₅]; decide)
    exact (eq_mul_of_le_of_coprime_absNorm hle25 (hle_comp hm h7m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [map_mul, hn₂, hn₅, hn₇]; decide)
      (by rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm,
        map_mul, hn₂, hn₅, hn₇])).symm
  have h357 : 𝔭₃ * 𝔭₅ * 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 105 3 := by
    have hm : ((3 : ℤ) ^ 2 - 219) % (105 : ℕ) = 0 := by decide
    have hle35 : quadIdeal squarefree_219 mod_four_ne_one_219 105 3 ≤ 𝔭₃ * 𝔭₅ :=
      le_mul_of_le_of_coprime_absNorm (hle_comp hm h3m (by decide) (by decide))
        (hle_comp hm h5m (by decide) (by decide)) (by rw [hn₃, hn₅]; decide)
    exact (eq_mul_of_le_of_coprime_absNorm hle35 (hle_comp hm h7m (by decide) (by decide))
      (quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) hm)
      (by rw [map_mul, hn₃, hn₅, hn₇]; decide)
      (by rw [absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) hm,
        map_mul, hn₃, hn₅, hn₇])).symm
  have hsq2 : 𝔭₂ ^ 2 = Ideal.span ({(2 : _)} : Set _) := by
    have hle : 𝔭₂ ^ 2 ≤ Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) := by
      rw [show 𝔭₂ = quadIdeal squarefree_219 mod_four_ne_one_219 2 1 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad219Equiv.symm ⟨1, 1⟩ * quad219Equiv.symm ⟨1, 1⟩ =
            (2 : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) * quad219Equiv.symm ⟨110, 1⟩ := by
          apply quad219Equiv.injective
          simp only [map_mul, map_ofNat, quad219Equiv.apply_symm_apply]
          decide
        change quad219Equiv.symm ⟨1, 1⟩ * quad219Equiv.symm ⟨1, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hnorm2 : Ideal.absNorm
        (Ideal.span ({(2 : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _)) = 4 := by
      rw [show (2 : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) = quad219Equiv.symm ⟨2, 0⟩ from
        by simpa using quad219_natCast 2, quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    exact ideal_eq_of_le_of_absNorm_eq hle (pow_ne_zero 2 h0₂)
      (by rw [map_pow, hn₂, hnorm2]; norm_num)
  have hc₂ : IsDedekindDomain.idealClass 𝔭₂ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₂).mp hnp₂
  have hc₃ : IsDedekindDomain.idealClass 𝔭₃ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₃).mp hnp₃
  have hc₅ : IsDedekindDomain.idealClass 𝔭₅ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₅).mp hnp₅
  have hc₇ : IsDedekindDomain.idealClass 𝔭₇ ≠ 1 :=
    mt (IsDedekindDomain.idealClass_eq_one_iff h0₇).mp hnp₇
  have hc₂_sq : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₂ = 1 := by
    rw [← IsDedekindDomain.idealClass_mul h0₂ h0₂, ← sq, hsq2,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← hsq2]; exact pow_ne_zero 2 h0₂)]
    exact ⟨⟨2, rfl⟩⟩
  have hc23 : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₃ = 1 := by
    rw [← IsDedekindDomain.idealClass_mul h0₂ h0₃, h23,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← h23]; exact mul_ne_zero h0₂ h0₃)]
    exact ⟨⟨β₁, rfl⟩⟩
  have hc57 : IsDedekindDomain.idealClass 𝔭₅ * IsDedekindDomain.idealClass 𝔭₇ = 1 := by
    rw [← IsDedekindDomain.idealClass_mul h0₅ h0₇, h57,
      IsDedekindDomain.idealClass_eq_one_iff (by rw [← h57]; exact mul_ne_zero h0₅ h0₇)]
    exact ⟨⟨β₂, rfl⟩⟩
  have hc₃_eq : IsDedekindDomain.idealClass 𝔭₃ = IsDedekindDomain.idealClass 𝔭₂ := by
    calc IsDedekindDomain.idealClass 𝔭₃ = 1 * IsDedekindDomain.idealClass 𝔭₃ := (one_mul _).symm
      _ = (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₂) *
            IsDedekindDomain.idealClass 𝔭₃ := by rw [hc₂_sq]
      _ = IsDedekindDomain.idealClass 𝔭₂ *
            (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₃) := mul_assoc _ _ _
      _ = IsDedekindDomain.idealClass 𝔭₂ := by rw [hc23, mul_one]
  have hnp25 : ¬ (𝔭₂ * 𝔭₅).IsPrincipal := quad219_not_isPrincipal_of_absNorm_le_10 (n := 10)
    (by norm_num) (by norm_num)
    (not_isSquare_of_between_sq (k := 3) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 15) (by norm_num) (by norm_num) (by norm_num))
    (not_isSquare_of_between_sq (k := 14) (by norm_num) (by norm_num) (by norm_num))
    (by rw [map_mul, hn₂, hn₅])
  have hc25 : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅ ≠ 1 := by
    rw [← IsDedekindDomain.idealClass_mul h0₂ h0₅]
    exact mt (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₂ h0₅)).mp hnp25
  have hnp35 : ¬ (𝔭₃ * 𝔭₅).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₃ h0₅),
      IsDedekindDomain.idealClass_mul h0₃ h0₅, hc₃_eq]
    exact hc25
  have hnp27 : ¬ (𝔭₂ * 𝔭₇).IsPrincipal := by
    intro hp
    have h1 : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₇ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₂ h0₇,
        IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₂ h0₇)]
      exact hp
    have h2 : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅ = 1 := by
      calc IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅
          = (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅) *
              (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₇) := by
                rw [h1, mul_one]
        _ = (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₂) *
              (IsDedekindDomain.idealClass 𝔭₅ * IsDedekindDomain.idealClass 𝔭₇) := by ac_rfl
        _ = 1 := by rw [hc₂_sq, hc57, mul_one]
    exact hc25 h2
  have hnp37 : ¬ (𝔭₃ * 𝔭₇).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₃ h0₇),
      IsDedekindDomain.idealClass_mul h0₃ h0₇, hc₃_eq,
      ← IsDedekindDomain.idealClass_mul h0₂ h0₇,
      IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₂ h0₇)]
    exact hnp27
  have hnp235 : ¬ (𝔭₂ * 𝔭₃ * 𝔭₅).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero (mul_ne_zero h0₂ h0₃) h0₅),
      IsDedekindDomain.idealClass_mul (mul_ne_zero h0₂ h0₃) h0₅,
      IsDedekindDomain.idealClass_mul h0₂ h0₃, hc23, one_mul]
    exact hc₅
  have hnp237 : ¬ (𝔭₂ * 𝔭₃ * 𝔭₇).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero (mul_ne_zero h0₂ h0₃) h0₇),
      IsDedekindDomain.idealClass_mul (mul_ne_zero h0₂ h0₃) h0₇,
      IsDedekindDomain.idealClass_mul h0₂ h0₃, hc23, one_mul]
    exact hc₇
  have hnp257 : ¬ (𝔭₂ * 𝔭₅ * 𝔭₇).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero (mul_ne_zero h0₂ h0₅) h0₇),
      IsDedekindDomain.idealClass_mul (mul_ne_zero h0₂ h0₅) h0₇,
      IsDedekindDomain.idealClass_mul h0₂ h0₅, mul_assoc, hc57, mul_one]
    exact hc₂
  have hnp357 : ¬ (𝔭₃ * 𝔭₅ * 𝔭₇).IsPrincipal := by
    rw [← IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero (mul_ne_zero h0₃ h0₅) h0₇),
      IsDedekindDomain.idealClass_mul (mul_ne_zero h0₃ h0₅) h0₇,
      IsDedekindDomain.idealClass_mul h0₃ h0₅, mul_assoc, hc57, mul_one]
    exact hc₃
  have h13_eq : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) = 𝔭₂ * 𝔭₅ ^ 2 := by
    have hle2 : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₂ :=
      span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h2m ⟨13, 1⟩ (by decide)
    have hle52 : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₅ ^ 2 := by
      have h13 : quad219Equiv.symm ⟨13, 1⟩ =
          quad219Equiv.symm ⟨-8, 0⟩ * ((5 : _) * 5) +
          quad219Equiv.symm ⟨-1, 0⟩ * ((5 : _) * quad219Equiv.symm ⟨3, 1⟩) +
          quad219Equiv.symm ⟨1, 0⟩ * (quad219Equiv.symm ⟨3, 1⟩ * quad219Equiv.symm ⟨3, 1⟩) := by
        apply quad219Equiv.injective
        simp only [map_add, map_mul, quad219Equiv.apply_symm_apply, map_ofNat]
        decide
      rw [Ideal.span_le, Set.singleton_subset_iff,
        show 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 5 3 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span]
      rw [h13]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨5, by simp, 5, by simp, rfl⟩)
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span
            ⟨5, by simp, quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def], rfl⟩)
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def],
            quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def], rfl⟩)
    have hnorm : Ideal.absNorm (Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _)) = 50 := by
      rw [quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    have hne : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≠ ⊥ :=
      fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
    exact eq_mul_of_le_of_coprime_absNorm hle2 hle52 hne
      (by rw [hn₂, map_pow, hn₅]; decide)
      (by rw [hn₂, map_pow, hn₅, hnorm]; norm_num)
  have hc₅_sq_eq : IsDedekindDomain.idealClass 𝔭₅ ^ 2 = IsDedekindDomain.idealClass 𝔭₂ := by
    have h1 : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅ ^ 2 = 1 := by
      rw [sq, ← IsDedekindDomain.idealClass_mul h0₅ h0₅,
        ← IsDedekindDomain.idealClass_mul h0₂ (mul_ne_zero h0₅ h0₅), ← sq, ← h13_eq,
        IsDedekindDomain.idealClass_eq_one_iff
          (by rw [h13_eq]; exact mul_ne_zero h0₂ (pow_ne_zero 2 h0₅))]
      exact ⟨⟨quad219Equiv.symm ⟨13, 1⟩, rfl⟩⟩
    calc IsDedekindDomain.idealClass 𝔭₅ ^ 2 = 1 * IsDedekindDomain.idealClass 𝔭₅ ^ 2 :=
          (one_mul _).symm
      _ = (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₂) *
            IsDedekindDomain.idealClass 𝔭₅ ^ 2 := by rw [hc₂_sq]
      _ = IsDedekindDomain.idealClass 𝔭₂ *
            (IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅ ^ 2) := mul_assoc _ _ _
      _ = IsDedekindDomain.idealClass 𝔭₂ := by rw [h1, mul_one]
  have hord₅ : orderOf (IsDedekindDomain.idealClass 𝔭₅) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, fun m hm0 hm4 ↦ ?_⟩
    · calc IsDedekindDomain.idealClass 𝔭₅ ^ 4
          = IsDedekindDomain.idealClass 𝔭₅ ^ 2 * IsDedekindDomain.idealClass 𝔭₅ ^ 2 := by
              rw [← pow_add]
        _ = IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₂ := by rw [hc₅_sq_eq]
        _ = 1 := hc₂_sq
    · interval_cases m
      · simpa using hc₅
      · rw [hc₅_sq_eq]; exact hc₂
      · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hc₅_sq_eq]; exact hc25
  have hcount : Ideal.principalDivisorCount (Ideal.span ({α} : Set _)) = 4 := by
    let P : Fin 4 → _root_.IsDedekindDomain.HeightOneSpectrum
        (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) :=
      ![⟨𝔭₂, hp₂, h0₂⟩, ⟨𝔭₃, hp₃, h0₃⟩, ⟨𝔭₅, hp₅, h0₅⟩, ⟨𝔭₇, hp₇, h0₇⟩]
    have hPinj : Function.Injective P := by
      intro i j hij
      have hnorm := congrArg (fun v ↦ Ideal.absNorm v.asIdeal) hij
      fin_cases i <;> fin_cases j <;> simp [P, hn₂, hn₃, hn₅, hn₇] at hnorm ⊢
    have hαprod : Ideal.span ({α} : Set _) = ∏ i : Fin 4, (P i).asIdeal ^ (![1, 1, 1, 1] i) := by
      rw [hαfac]
      simp [P, Fin.prod_univ_four]
    rw [hαprod, Ideal.principalDivisorCount_prod_pow_eq_oneProdMultCount hPinj ![1, 1, 1, 1]]
    have hnp27_cl : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₇ ≠ 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₂ h0₇]
      exact mt (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₂ h0₇)).mp hnp27
    have hnp35_cl : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ ≠ 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₃ h0₅]
      exact mt (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₃ h0₅)).mp hnp35
    have hnp37_cl : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₇ ≠ 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₃ h0₇]
      exact mt (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₃ h0₇)).mp hnp37
    have hnp257_cl : IsDedekindDomain.idealClass 𝔭₂ * IsDedekindDomain.idealClass 𝔭₅ *
        IsDedekindDomain.idealClass 𝔭₇ ≠ 1 := by
      rw [mul_assoc, hc57, mul_one]; exact hc₂
    have hnp357_cl : IsDedekindDomain.idealClass 𝔭₃ * IsDedekindDomain.idealClass 𝔭₅ *
        IsDedekindDomain.idealClass 𝔭₇ ≠ 1 := by
      rw [mul_assoc, hc57, mul_one]; exact hc₃
    let rZ4 : Fin 4 → ZMod 4 := ![2, 2, 3, 1]
    have hsub : CommMonoid.oneProdSubseqTuples
        (fun i : Fin 4 ↦ IsDedekindDomain.idealClass (P i).asIdeal) ![1, 1, 1, 1] =
      AddCommMonoid.zeroSumSubseqTuples rZ4 ![1, 1, 1, 1] := by
      ext f
      rw [CommMonoid.mem_oneProdSubseqTuples, AddCommMonoid.mem_zeroSumSubseqTuples]
      refine and_congr_right fun hle ↦ ?_
      have h0 : f 0 ≤ 1 := hle 0
      have h1 : f 1 ≤ 1 := hle 1
      have h2 : f 2 ≤ 1 := hle 2
      have h3 : f 3 ≤ 1 := hle 3
      simp only [Fin.prod_univ_four, Fin.sum_univ_four, P, rZ4, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      interval_cases (f 0) <;> interval_cases (f 1) <;> interval_cases (f 2) <;>
        interval_cases (f 3) <;>
        first
        | exact iff_of_true (by simp [hc23, hc57]) (by decide)
        | exact iff_of_false
            (by simp [hc₂, hc₃, hc₅, hc₇, hc23, hc25, hnp27_cl, hnp35_cl, hnp37_cl,
              hnp257_cl, hnp357_cl]) (by decide)
    rw [CommMonoid.oneProdMultCount_def, hsub, ← AddCommMonoid.zeroSumMultCount_def]
    exact AddCommMonoid.zeroSumMultCount_zmod_four_example
  have hfac1 : α = β₁ * quad219Equiv.symm ⟨-44, -3⟩ := by
    apply quad219Equiv.injective
    rw [map_mul, quad219Equiv.apply_symm_apply, quad219Equiv.apply_symm_apply,
      quad219Equiv.apply_symm_apply]
    decide
  have hfac2 : α = β₂ * quad219Equiv.symm ⟨15, 1⟩ := by
    apply quad219Equiv.injective
    rw [map_mul, quad219Equiv.apply_symm_apply, quad219Equiv.apply_symm_apply,
      quad219Equiv.apply_symm_apply]
    decide
  have hnot_irr : ¬ Irreducible α :=
    (IsDedekindDomain.not_irreducible_of_span_eq_mul_four_with_principal_pair
      h0₂ hp₂ h0₃ hp₃ h0₅ hp₅ h0₇ hp₇ hαfac h23).1
  exact ⟨⟨hp₂, hnp₂, hp₃, hnp₃, hp₅, hnp₅, hp₇, hnp₇⟩,
    ⟨hαfac, hαnorm⟩,
    ⟨h23, h25, hnp25, h27, hnp27, h35, hnp35, h37, hnp37, h57⟩,
    ⟨h235, hnp235, h237, hnp237, h257, hnp257, h357, hnp357⟩,
    ⟨hcount, hfac1, hfac2, hord₅, hnot_irr⟩⟩

/-- **Class group of $\mathbb{Q}(\sqrt{219})$ is cyclic of order $4$**: proved unconditionally via
Minkowski's bound ($\sqrt{219} < 15$) using the ramified primes $2, 3$, the split primes $5, 7$,
and the inert primes $11, 13$. -/
theorem classGroup_quad219_equiv :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) ≃*
      Multiplicative (ZMod 4)) := by
  classical
  have hex := quad219_example3
  set 𝔭₂ := quadIdeal squarefree_219 mod_four_ne_one_219 2 1
  set 𝔭₃ := quadIdeal squarefree_219 mod_four_ne_one_219 3 0
  set 𝔭₅ := quadIdeal squarefree_219 mod_four_ne_one_219 5 3
  set 𝔭₅' := quadIdeal squarefree_219 mod_four_ne_one_219 5 (-3)
  set 𝔭₇ := quadIdeal squarefree_219 mod_four_ne_one_219 7 3
  set 𝔭₇' := quadIdeal squarefree_219 mod_four_ne_one_219 7 (-3)
  set c₂ := IsDedekindDomain.idealClass 𝔭₂
  set c₃ := IsDedekindDomain.idealClass 𝔭₃
  set c₅ := IsDedekindDomain.idealClass 𝔭₅
  set c₇ := IsDedekindDomain.idealClass 𝔭₇
  have h2m : ((1 : ℤ) ^ 2 - 219) % (2 : ℕ) = 0 := by decide
  have h3m : ((0 : ℤ) ^ 2 - 219) % (3 : ℕ) = 0 := by decide
  have h5m : ((3 : ℤ) ^ 2 - 219) % (5 : ℕ) = 0 := by decide
  have h5'm : ((-3 : ℤ) ^ 2 - 219) % (5 : ℕ) = 0 := by decide
  have h7m : ((3 : ℤ) ^ 2 - 219) % (7 : ℕ) = 0 := by decide
  have h7'm : ((-3 : ℤ) ^ 2 - 219) % (7 : ℕ) = 0 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have h0₂ : 𝔭₂ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h2m
  have h0₃ : 𝔭₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h3m
  have h0₅ : 𝔭₅ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h5m
  have h0₅' : 𝔭₅' ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h5'm
  have h0₇ : 𝔭₇ ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h7m
  have h0₇' : 𝔭₇' ≠ ⊥ := quadIdeal_ne_bot squarefree_219 mod_four_ne_one_219 (by norm_num) h7'm
  have hn₂ : Ideal.absNorm 𝔭₂ = 2 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h2m
  have hn₃ : Ideal.absNorm 𝔭₃ = 3 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h3m
  have hn₅ : Ideal.absNorm 𝔭₅ = 5 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h5m
  have hn₅' : Ideal.absNorm 𝔭₅' = 5 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h5'm
  have hn₇ : Ideal.absNorm 𝔭₇ = 7 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h7m
  have hn₇' : Ideal.absNorm 𝔭₇' = 7 :=
    absNorm_quadIdeal squarefree_219 mod_four_ne_one_219 (by norm_num) h7'm
  have h23 : 𝔭₂ * 𝔭₃ = Ideal.span ({quad219Equiv.symm ⟨-15, 1⟩} : Set _) := hex.2.2.1.1
  have h57 : 𝔭₅ * 𝔭₇ = Ideal.span ({quad219Equiv.symm ⟨-29, 2⟩} : Set _) :=
    hex.2.2.1.2.2.2.2.2.2.2.2.2
  have hord₅ : orderOf c₅ = 4 := hex.2.2.2.2.2.2.2.1
  have hc₅_4 : c₅ ^ 4 = 1 := hord₅ ▸ pow_orderOf_eq_one c₅
  have hpow : ∀ a b : ZMod 4, c₅ ^ (a + b).val = c₅ ^ a.val * c₅ ^ b.val := by
    intro a b
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4, pow_add, pow_mul, hc₅_4, one_pow, one_mul]
  let ψ : Multiplicative (ZMod 4) →*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) :=
    { toFun := fun x ↦ c₅ ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, hpow] }
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hker : ∀ a : ZMod 4, c₅ ^ a.val = 1 → a = 0 := by
      intro a ha
      have hne1 : c₅ ^ 1 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
      have hne2 : c₅ ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
      have hne3 : c₅ ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
      fin_cases a
      · rfl
      · exact absurd (show c₅ ^ 1 = 1 from ha) hne1
      · exact absurd (show c₅ ^ 2 = 1 from ha) hne2
      · exact absurd (show c₅ ^ 3 = 1 from ha) hne3
    exact Multiplicative.toAdd.injective (hker (Multiplicative.toAdd x) hx)
  have hc₅_mem : c₅ ∈ ψ.range := ⟨Multiplicative.ofAdd 1, by change c₅ ^ 1 = c₅; simp⟩
  have hsq2 : 𝔭₂ ^ 2 =
      Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) := by
    have hle : 𝔭₂ ^ 2 ≤
        Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) := by
      rw [show 𝔭₂ = quadIdeal squarefree_219 mod_four_ne_one_219 2 1 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad219Equiv.symm ⟨1, 1⟩ * quad219Equiv.symm ⟨1, 1⟩ =
            ((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) * quad219Equiv.symm ⟨110, 1⟩ := by
          apply quad219Equiv.injective
          simp only [map_mul, map_natCast, quad219Equiv.apply_symm_apply]
          decide
        change quad219Equiv.symm ⟨1, 1⟩ * quad219Equiv.symm ⟨1, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hnorm2 : Ideal.absNorm
        (Ideal.span ({((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _)) = 4 := by
      rw [quad219_natCast 2, quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    exact ideal_eq_of_le_of_absNorm_eq hle (pow_ne_zero 2 h0₂)
      (by rw [map_pow, hn₂, hnorm2]; norm_num)
  have hsq3 : 𝔭₃ ^ 2 =
      Ideal.span ({((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) := by
    have hle : 𝔭₃ ^ 2 ≤
        Ideal.span ({((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) := by
      rw [show 𝔭₃ = quadIdeal squarefree_219 mod_four_ne_one_219 3 0 from rfl, sq, quadIdeal_def,
        Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hsq : quad219Equiv.symm ⟨0, 1⟩ * quad219Equiv.symm ⟨0, 1⟩ =
            ((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) * (73 : _) := by
          apply quad219Equiv.injective
          simp only [map_mul, map_natCast, map_ofNat, quad219Equiv.apply_symm_apply]
          decide
        change quad219Equiv.symm ⟨0, 1⟩ * quad219Equiv.symm ⟨0, 1⟩ ∈ _
        rw [hsq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hnorm3 : Ideal.absNorm
        (Ideal.span ({((3 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _)) = 9 := by
      rw [quad219_natCast 3, quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    exact ideal_eq_of_le_of_absNorm_eq hle (pow_ne_zero 2 h0₃)
      (by rw [map_pow, hn₃, hnorm3]; norm_num)
  have h5_split :
      Ideal.span ({((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) = 𝔭₅ * 𝔭₅' := by
    have hne : 𝔭₅ ≠ 𝔭₅' := by
      intro heq
      have hmem : quad219Equiv.symm ⟨3, 1⟩ ∈ 𝔭₅' := by
        rw [← heq, show 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 5 3 from rfl,
          quadIdeal_def]
        exact Ideal.subset_span (by simp [quad219Equiv_def])
      rw [quad219Equiv_def, mem_quadIdeal_iff squarefree_219 mod_four_ne_one_219 h5'm] at hmem
      norm_num at hmem
    have hcop : IsCoprime 𝔭₅ 𝔭₅' := by
      rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff]
      exact (isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219
        Nat.prime_five h5m).coprime_of_ne
        (isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_five h5'm) hne
    have hle5 :
        Ideal.span ({((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₅ := by
      rw [quad219_natCast 5, quad219Equiv_def]
      exact span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h5m ⟨5, 0⟩ (by decide)
    have hle5' :
        Ideal.span ({((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₅' := by
      rw [quad219_natCast 5, quad219Equiv_def]
      exact span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h5'm ⟨5, 0⟩ (by decide)
    have hnorm5 : Ideal.absNorm
        (Ideal.span ({((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _)) = 25 := by
      rw [quad219_natCast 5, quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    have h05 :
        Ideal.span ({((5 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≠ ⊥ :=
      fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm5; omega
    exact ideal_eq_of_le_of_absNorm_eq
      (by rw [Ideal.mul_eq_inf_of_isCoprime hcop]; exact le_inf hle5 hle5') h05
      (by rw [map_mul, hn₅, hn₅', hnorm5])
  have h7_split :
      Ideal.span ({((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) = 𝔭₇ * 𝔭₇' := by
    have hne : 𝔭₇ ≠ 𝔭₇' := by
      intro heq
      have hmem : quad219Equiv.symm ⟨3, 1⟩ ∈ 𝔭₇' := by
        rw [← heq, show 𝔭₇ = quadIdeal squarefree_219 mod_four_ne_one_219 7 3 from rfl,
          quadIdeal_def]
        exact Ideal.subset_span (by simp [quad219Equiv_def])
      rw [quad219Equiv_def, mem_quadIdeal_iff squarefree_219 mod_four_ne_one_219 h7'm] at hmem
      norm_num at hmem
    have hcop : IsCoprime 𝔭₇ 𝔭₇' := by
      rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff]
      exact (isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 hp7 h7m).coprime_of_ne
        (isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 hp7 h7'm) hne
    have hle7 :
        Ideal.span ({((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₇ := by
      rw [quad219_natCast 7, quad219Equiv_def]
      exact span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h7m ⟨7, 0⟩ (by decide)
    have hle7' :
        Ideal.span ({((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≤ 𝔭₇' := by
      rw [quad219_natCast 7, quad219Equiv_def]
      exact span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h7'm ⟨7, 0⟩ (by decide)
    have hnorm7 : Ideal.absNorm
        (Ideal.span ({((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _)) = 49 := by
      rw [quad219_natCast 7, quad219Equiv_def, absNorm_span_singleton_symm]
      decide
    have h07 :
        Ideal.span ({((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))} : Set _) ≠ ⊥ :=
      fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm7; omega
    exact ideal_eq_of_le_of_absNorm_eq
      (by rw [Ideal.mul_eq_inf_of_isCoprime hcop]; exact le_inf hle7 hle7') h07
      (by rw [map_mul, hn₇, hn₇', hnorm7])
  have hc₂_mem : c₂ ∈ ψ.range := by
    have h13_eq : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) = 𝔭₂ * 𝔭₅ ^ 2 := by
      have hle2 : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₂ :=
        span_le_quadIdeal squarefree_219 mod_four_ne_one_219 h2m ⟨13, 1⟩ (by decide)
      have hle52 : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≤ 𝔭₅ ^ 2 := by
        have h13 : quad219Equiv.symm ⟨13, 1⟩ =
            quad219Equiv.symm ⟨-8, 0⟩ * ((5 : _) * 5) +
            quad219Equiv.symm ⟨-1, 0⟩ * ((5 : _) * quad219Equiv.symm ⟨3, 1⟩) +
            quad219Equiv.symm ⟨1, 0⟩ * (quad219Equiv.symm ⟨3, 1⟩ * quad219Equiv.symm ⟨3, 1⟩) := by
          apply quad219Equiv.injective
          simp only [map_add, map_mul, quad219Equiv.apply_symm_apply, map_ofNat]
          decide
        rw [Ideal.span_le, Set.singleton_subset_iff,
          show 𝔭₅ = quadIdeal squarefree_219 mod_four_ne_one_219 5 3 from rfl, sq, quadIdeal_def,
          Ideal.span_mul_span, h13]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨5, by simp, 5, by simp, rfl⟩)
        · exact Ideal.mul_mem_left _ _
            (Ideal.subset_span
              ⟨5, by simp, quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def], rfl⟩)
        · exact Ideal.mul_mem_left _ _
            (Ideal.subset_span ⟨quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def],
              quad219Equiv.symm ⟨3, 1⟩, by simp [quad219Equiv_def], rfl⟩)
      have hnorm : Ideal.absNorm (Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _)) = 50 := by
        rw [quad219Equiv_def, absNorm_span_singleton_symm]
        decide
      have hne : Ideal.span ({quad219Equiv.symm ⟨13, 1⟩} : Set _) ≠ ⊥ :=
        fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm; omega
      exact eq_mul_of_le_of_coprime_absNorm hle2 hle52 hne
        (by rw [hn₂, map_pow, hn₅]; decide) (by rw [hn₂, map_pow, hn₅, hnorm]; norm_num)
    have hmul : c₂ * c₅ ^ 2 = 1 := by
      rw [sq, ← IsDedekindDomain.idealClass_mul h0₅ h0₅,
        ← IsDedekindDomain.idealClass_mul h0₂ (mul_ne_zero h0₅ h0₅), ← sq, ← h13_eq,
        IsDedekindDomain.idealClass_eq_one_iff
          (by rw [h13_eq]; exact mul_ne_zero h0₂ (pow_ne_zero 2 h0₅))]
      exact ⟨⟨quad219Equiv.symm ⟨13, 1⟩, rfl⟩⟩
    have hc₂_eq : c₂ = (c₅ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [hc₂_eq]
    exact ψ.range.inv_mem (ψ.range.pow_mem hc₅_mem 2)
  have hc₃_mem : c₃ ∈ ψ.range := by
    have hmul : c₂ * c₃ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₂ h0₃, h23,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [← h23]; exact mul_ne_zero h0₂ h0₃)]
      exact ⟨⟨quad219Equiv.symm ⟨-15, 1⟩, rfl⟩⟩
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact ψ.range.inv_mem hc₂_mem
  have hc₅'_mem : IsDedekindDomain.idealClass 𝔭₅' ∈ ψ.range := by
    have hmul : c₅ * IsDedekindDomain.idealClass 𝔭₅' = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₅ h0₅', ← h5_split,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [h5_split]; exact mul_ne_zero h0₅ h0₅')]
      exact ⟨⟨(5 : ℕ), rfl⟩⟩
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact ψ.range.inv_mem hc₅_mem
  have hc₇_mem : c₇ ∈ ψ.range := by
    have hmul : c₅ * c₇ = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₅ h0₇, h57,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [← h57]; exact mul_ne_zero h0₅ h0₇)]
      exact ⟨⟨quad219Equiv.symm ⟨-29, 2⟩, rfl⟩⟩
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact ψ.range.inv_mem hc₅_mem
  have hc₇'_mem : IsDedekindDomain.idealClass 𝔭₇' ∈ ψ.range := by
    have hmul : c₇ * IsDedekindDomain.idealClass 𝔭₇' = 1 := by
      rw [← IsDedekindDomain.idealClass_mul h0₇ h0₇', ← h7_split,
        IsDedekindDomain.idealClass_eq_one_iff (by rw [h7_split]; exact mul_ne_zero h0₇ h0₇')]
      exact ⟨⟨(7 : ℕ), rfl⟩⟩
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact ψ.range.inv_mem hc₇_mem
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : _root_.NumberField.discr (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) = 876 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_219 mod_four_ne_one_219]
    norm_num
  have hcx : _root_.NumberField.InfinitePlace.nrComplexPlaces
      (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) = 0 :=
    _root_.NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr
      (by omega) (by omega)
  have hM : (4 / Real.pi) ^ _root_.NumberField.InfinitePlace.nrComplexPlaces
        (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) *
      (((Module.finrank ℚ (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)).factorial : ℝ) /
        (Module.finrank ℚ (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)) ^
          Module.finrank ℚ (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) *
        Real.sqrt |(_root_.NumberField.discr (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) : ℝ)|) <
          15 := by
    rw [hcx, pow_zero, one_mul, hfin, hdiscr]
    norm_num
    have hsq : Real.sqrt 876 < 30 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hprime_mem : ∀ P : Ideal (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0)),
      P.IsPrime → P ≠ ⊥ → Ideal.absNorm P ≤ 14 → IsDedekindDomain.idealClass P ∈ ψ.range := by
    intro P hP hP0 hPle
    obtain ⟨p, hp, hpdvd, hPspan⟩ := exists_prime_dvd_span_of_isPrime hP hP0
    have hPpos : 0 < Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
    have hple : p ≤ 14 := le_trans (Nat.le_of_dvd hPpos hpdvd) hPle
    have hIp : Prime P := Ideal.prime_of_isPrime hP0 hP
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [← hsq2] at hPspan
      have hPeq : P = 𝔭₂ :=
        ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_two h2m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq]
      exact hc₂_mem
    · rw [← hsq3] at hPspan
      have hPeq : P = 𝔭₃ :=
        ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_three h3m).eq_of_le
          hP.ne_top (Ideal.le_of_dvd (hIp.dvd_of_dvd_pow hPspan))).symm
      rw [hPeq]
      exact hc₃_mem
    · exact absurd hp (by decide)
    · rw [h5_split] at hPspan
      rcases hIp.dvd_or_dvd hPspan with hd | hd
      · have hPeq : P = 𝔭₅ :=
          ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_five h5m).eq_of_le
            hP.ne_top (Ideal.le_of_dvd hd)).symm
        rw [hPeq]
        exact hc₅_mem
      · have hPeq : P = 𝔭₅' :=
          ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 Nat.prime_five h5'm).eq_of_le
            hP.ne_top (Ideal.le_of_dvd hd)).symm
        rw [hPeq]
        exact hc₅'_mem
    · exact absurd hp (by decide)
    · rw [h7_split] at hPspan
      rcases hIp.dvd_or_dvd hPspan with hd | hd
      · have hPeq : P = 𝔭₇ :=
          ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 hp7 h7m).eq_of_le
            hP.ne_top (Ideal.le_of_dvd hd)).symm
        rw [hPeq]
        exact hc₇_mem
      · have hPeq : P = 𝔭₇' :=
          ((isMaximal_quadIdeal squarefree_219 mod_four_ne_one_219 hp7 h7'm).eq_of_le
            hP.ne_top (Ideal.le_of_dvd hd)).symm
        rw [hPeq]
        exact hc₇'_mem
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · have hPeq := eq_span_prime_of_prime_dvd_span_of_not_sq_mod squarefree_219 mod_four_ne_one_219
        hp (by decide) hP hPspan
      have hcl1 : IsDedekindDomain.idealClass P = 1 :=
        (IsDedekindDomain.idealClass_eq_one_iff hP0).mpr (hPeq ▸ ⟨⟨11, rfl⟩⟩)
      rw [hcl1]
      exact ψ.range.one_mem
    · exact absurd hp (by decide)
    · have hPeq := eq_span_prime_of_prime_dvd_span_of_not_sq_mod squarefree_219 mod_four_ne_one_219
        hp (by decide) hP hPspan
      have hcl1 : IsDedekindDomain.idealClass P = 1 :=
        (IsDedekindDomain.idealClass_eq_one_iff hP0).mpr (hPeq ▸ ⟨⟨13, rfl⟩⟩)
      rw [hcl1]
      exact ψ.range.one_mem
    · exact absurd hp (by decide)
  have hsurj : Function.Surjective ψ := by
    intro C
    obtain ⟨I, hIC, hIle⟩ := _root_.NumberField.exists_ideal_in_class_of_norm_le C
    have hIlt : (I.1.absNorm : ℝ) < 15 := hIle.trans_lt hM
    have hIle14 : I.1.absNorm ≤ 14 := by
      have : I.1.absNorm < 15 := by exact_mod_cast hIlt
      omega
    have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hCeq : C = IsDedekindDomain.idealClass I.1 := by
      rw [← hIC, IsDedekindDomain.idealClass_eq_mk0 hI0]
    rw [hCeq]
    exact idealClass_mem_of_forall_prime_norm_le hprime_mem hI0 hIle14
  exact ⟨(MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm⟩

/-- **Class number of $\mathbb{Q}(\sqrt{219})$ equals $4$**. -/
theorem classNumber_quad219 :
    _root_.NumberField.classNumber (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0) = 4 := by
  obtain ⟨e⟩ := classGroup_quad219_equiv
  change Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))) = 4
  rw [Fintype.card_congr e.toEquiv]
  decide

/-- **$\mathrm{Cl}(\mathbb{Q}(\sqrt{219}))$ is cyclic of order $4$**. -/
theorem isCyclic_classGroup_quad219 :
    IsCyclic (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((219 : ℤ) : ℚ) 0))) := by
  obtain ⟨e⟩ := classGroup_quad219_equiv
  exact isCyclic_of_surjective e.symm e.symm.surjective

end Quad219

/-! ### 2. Section 3 four-factor example: $\mathbb{Q}(\sqrt{399})$ erratum disproof -/

section Quad399

/-- Certificate that $399$ is not a square in $\mathbb{Z}$. -/
local instance instFactNotIsSquare399 : Fact (¬ IsSquare (399 : ℤ)) :=
  ⟨not_isSquare_of_between_sq (k := 19) (by norm_num) (by norm_num) (by norm_num)⟩

/-- $399 = 3 \cdot 7 \cdot 19$ is squarefree in $\mathbb{Z}$. -/
theorem squarefree_399 : Squarefree (399 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have h21 : Squarefree (3 * 7 : ℕ) :=
    nat_squarefree_mul (by decide) Nat.prime_three.squarefree hp7.squarefree
  change Squarefree ((3 * 7) * 19 : ℕ)
  exact nat_squarefree_mul (by decide) h21 hp19.squarefree

/-- $399 \not\equiv 1 \pmod 4$. -/
theorem mod_four_ne_one_399 : (399 : ℤ) % 4 ≠ 1 := by decide

/-- Ring-of-integers isomorphism $\mathcal{O}_{\mathbb{Q}(\sqrt{399})} \simeq_{\mathbb{Z}}
\mathbb{Z}[\sqrt{399}]$. -/
noncomputable def quad399Equiv :
    𝓞 (QuadraticAlgebra ℚ ((399 : ℤ) : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 399 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv squarefree_399 mod_four_ne_one_399

private lemma quad399Equiv_def :
    quad399Equiv = QuadraticAlgebra.ringOfIntegersEquiv squarefree_399 mod_four_ne_one_399 := rfl

private lemma quad399_not_isPrincipal_of_absNorm_lt_38
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ ((399 : ℤ) : ℚ) 0))} {n : ℕ}
    (hn0 : 0 < n) (hn38 : n < 38) (hnsq : ¬ IsSquare (n : ℤ)) (hnorm : Ideal.absNorm I = n) :
    ¬ I.IsPrincipal := by
  refine not_isPrincipal_of_absNorm_and_pell_unit squarefree_399 mod_four_ne_one_399
    (u := 20) (v := 1) (by norm_num) (by norm_num) (by norm_num) hn0 hnorm ?_
  intro y hy
  have hy0 : y = 0 := by nlinarith
  subst hy0
  refine ⟨by simpa using hnsq, ?_⟩
  rintro ⟨r, hr⟩
  have h0 : 0 ≤ r * r := mul_self_nonneg r
  omega

/-- **Disproof of the $\mathbb{Q}(\sqrt{399})$ four-factor ideal identities**: the four ideals
$\mathfrak{p}_1 = (2, 1 + \sqrt{399})$, $\mathfrak{p}_2 = (3, \sqrt{399})$,
$\mathfrak{p}_3 = (7, \sqrt{399})$, and $\mathfrak{p}_4 = (19, \sqrt{399})$ are non-principal
prime ideals, and the three ideal equalities fail:
* $(\sqrt{399}) \neq \mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$; in fact
  $(\sqrt{399}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$, $\sqrt{399}$ is irreducible, and
  $\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$ is not principal;
* $(19 + \sqrt{399}) \neq \mathfrak{p}_1 \mathfrak{p}_2$; in fact
  $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_4$ and $\mathfrak{p}_1 \mathfrak{p}_2$ is not
  principal;
* $(2 + \sqrt{399}) \neq \mathfrak{p}_3 \mathfrak{p}_4$, and $\mathfrak{p}_3 \mathfrak{p}_4$ is
  not principal. -/
theorem quad399_erratum_disproof :
    let 𝔭₁ := quadIdeal squarefree_399 mod_four_ne_one_399 2 1
    let 𝔭₂ := quadIdeal squarefree_399 mod_four_ne_one_399 3 0
    let 𝔭₃ := quadIdeal squarefree_399 mod_four_ne_one_399 7 0
    let 𝔭₄ := quadIdeal squarefree_399 mod_four_ne_one_399 19 0
    (𝔭₁.IsPrime ∧ ¬ 𝔭₁.IsPrincipal ∧
      𝔭₂.IsPrime ∧ ¬ 𝔭₂.IsPrincipal ∧
      𝔭₃.IsPrime ∧ ¬ 𝔭₃.IsPrincipal ∧
      𝔭₄.IsPrime ∧ ¬ 𝔭₄.IsPrincipal) ∧
    (Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≠ 𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄ ∧
      Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ * 𝔭₄ ∧
      Irreducible (quad399Equiv.symm ⟨0, 1⟩) ∧
      ¬ (𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄).IsPrincipal) ∧
    (Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) ≠ 𝔭₁ * 𝔭₂ ∧
      Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) = 𝔭₁ * 𝔭₄ ∧
      ¬ (𝔭₁ * 𝔭₂).IsPrincipal) ∧
    (Ideal.span ({quad399Equiv.symm ⟨2, 1⟩} : Set _) ≠ 𝔭₃ * 𝔭₄ ∧
      ¬ (𝔭₃ * 𝔭₄).IsPrincipal) := by
  dsimp only
  set 𝔭₁ := quadIdeal squarefree_399 mod_four_ne_one_399 2 1
  set 𝔭₂ := quadIdeal squarefree_399 mod_four_ne_one_399 3 0
  set 𝔭₃ := quadIdeal squarefree_399 mod_four_ne_one_399 7 0
  set 𝔭₄ := quadIdeal squarefree_399 mod_four_ne_one_399 19 0
  have h1m : ((1 : ℤ) ^ 2 - 399) % (2 : ℕ) = 0 := by decide
  have h2m : ((0 : ℤ) ^ 2 - 399) % (3 : ℕ) = 0 := by decide
  have h3m : ((0 : ℤ) ^ 2 - 399) % (7 : ℕ) = 0 := by decide
  have h4m : ((0 : ℤ) ^ 2 - 399) % (19 : ℕ) = 0 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp₁ : 𝔭₁.IsPrime := isPrime_quadIdeal squarefree_399 mod_four_ne_one_399 Nat.prime_two h1m
  have hp₂ : 𝔭₂.IsPrime := isPrime_quadIdeal squarefree_399 mod_four_ne_one_399 Nat.prime_three h2m
  have hp₃ : 𝔭₃.IsPrime := isPrime_quadIdeal squarefree_399 mod_four_ne_one_399 hp7 h3m
  have hp₄ : 𝔭₄.IsPrime := isPrime_quadIdeal squarefree_399 mod_four_ne_one_399 hp19 h4m
  have hn₁ : Ideal.absNorm 𝔭₁ = 2 :=
    absNorm_quadIdeal squarefree_399 mod_four_ne_one_399 (by norm_num) h1m
  have hn₂ : Ideal.absNorm 𝔭₂ = 3 :=
    absNorm_quadIdeal squarefree_399 mod_four_ne_one_399 (by norm_num) h2m
  have hn₃ : Ideal.absNorm 𝔭₃ = 7 :=
    absNorm_quadIdeal squarefree_399 mod_four_ne_one_399 (by norm_num) h3m
  have hn₄ : Ideal.absNorm 𝔭₄ = 19 :=
    absNorm_quadIdeal squarefree_399 mod_four_ne_one_399 (by norm_num) h4m
  have h0₁ : 𝔭₁ ≠ ⊥ := quadIdeal_ne_bot squarefree_399 mod_four_ne_one_399 (by norm_num) h1m
  have h0₂ : 𝔭₂ ≠ ⊥ := quadIdeal_ne_bot squarefree_399 mod_four_ne_one_399 (by norm_num) h2m
  have h0₃ : 𝔭₃ ≠ ⊥ := quadIdeal_ne_bot squarefree_399 mod_four_ne_one_399 (by norm_num) h3m
  have h0₄ : 𝔭₄ ≠ ⊥ := quadIdeal_ne_bot squarefree_399 mod_four_ne_one_399 (by norm_num) h4m
  have hnp₁ : ¬ 𝔭₁.IsPrincipal := quad399_not_isPrincipal_of_absNorm_lt_38 (n := 2) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num)) hn₁
  have hnp₂ : ¬ 𝔭₂.IsPrincipal := quad399_not_isPrincipal_of_absNorm_lt_38 (n := 3) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 1) (by norm_num) (by norm_num) (by norm_num)) hn₂
  have hnp₃ : ¬ 𝔭₃.IsPrincipal := quad399_not_isPrincipal_of_absNorm_lt_38 (n := 7) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num)) hn₃
  have hnp₄ : ¬ 𝔭₄.IsPrincipal := quad399_not_isPrincipal_of_absNorm_lt_38 (n := 19) (by norm_num)
    (by norm_num)
    (not_isSquare_of_between_sq (k := 4) (by norm_num) (by norm_num) (by norm_num)) hn₄
  have hsqrt_norm : Ideal.absNorm (Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _)) = 399 := by
    rw [quad399Equiv_def, absNorm_span_singleton_symm]
    decide
  have hsqrt_ne : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≠ ⊥ :=
    fun h ↦ by rw [h, Ideal.absNorm_bot] at hsqrt_norm; omega
  have hsqrt_fac : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) = 𝔭₂ * 𝔭₃ * 𝔭₄ := by
    have hle2 : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₂ :=
      span_le_quadIdeal squarefree_399 mod_four_ne_one_399 h2m ⟨0, 1⟩ (by decide)
    have hle3 : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₃ :=
      span_le_quadIdeal squarefree_399 mod_four_ne_one_399 h3m ⟨0, 1⟩ (by decide)
    have hle4 : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₄ :=
      span_le_quadIdeal squarefree_399 mod_four_ne_one_399 h4m ⟨0, 1⟩ (by decide)
    have hle23 : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≤ 𝔭₂ * 𝔭₃ :=
      le_mul_of_le_of_coprime_absNorm hle2 hle3 (by rw [hn₂, hn₃]; decide)
    exact eq_mul_of_le_of_coprime_absNorm hle23 hle4 hsqrt_ne
      (by rw [map_mul, hn₂, hn₃, hn₄]; decide)
      (by rw [map_mul, hn₂, hn₃, hn₄, hsqrt_norm])
  have hsqrt_irr : Irreducible (quad399Equiv.symm ⟨0, 1⟩) :=
    (IsDedekindDomain.irreducible_of_span_eq_mul_three_nonPrincipal_prime
      h0₂ hp₂ hnp₂ h0₃ hp₃ hnp₃ h0₄ hp₄ hnp₄ hsqrt_fac).2
  have hsqrt_ne_four : Ideal.span ({quad399Equiv.symm ⟨0, 1⟩} : Set _) ≠ 𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄ := by
    intro heq
    have hnorm := congrArg Ideal.absNorm heq
    rw [hsqrt_norm, map_mul, map_mul, map_mul, hn₁, hn₂, hn₃, hn₄] at hnorm
    omega
  have hfour_np : ¬ (𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄).IsPrincipal := by
    have h234_1 : IsDedekindDomain.idealClass (𝔭₂ * 𝔭₃ * 𝔭₄) = 1 :=
      (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero (mul_ne_zero h0₂ h0₃) h0₄)).mpr
        (hsqrt_fac ▸ ⟨⟨quad399Equiv.symm ⟨0, 1⟩, rfl⟩⟩)
    rw [show 𝔭₁ * 𝔭₂ * 𝔭₃ * 𝔭₄ = 𝔭₁ * (𝔭₂ * 𝔭₃ * 𝔭₄) by ring,
      ← IsDedekindDomain.idealClass_eq_one_iff
        (mul_ne_zero h0₁ (mul_ne_zero (mul_ne_zero h0₂ h0₃) h0₄)),
      IsDedekindDomain.idealClass_mul h0₁ (mul_ne_zero (mul_ne_zero h0₂ h0₃) h0₄),
      h234_1, mul_one, IsDedekindDomain.idealClass_eq_one_iff h0₁]
    exact hnp₁
  have h19_norm : Ideal.absNorm (Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _)) = 38 := by
    rw [quad399Equiv_def, absNorm_span_singleton_symm]
    decide
  have h19_ne : Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) ≠ ⊥ :=
    fun h ↦ by rw [h, Ideal.absNorm_bot] at h19_norm; omega
  have h19_fac : Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) = 𝔭₁ * 𝔭₄ := by
    have hle1 : Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) ≤ 𝔭₁ :=
      span_le_quadIdeal squarefree_399 mod_four_ne_one_399 h1m ⟨19, 1⟩ (by decide)
    have hle4 : Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) ≤ 𝔭₄ :=
      span_le_quadIdeal squarefree_399 mod_four_ne_one_399 h4m ⟨19, 1⟩ (by decide)
    exact eq_mul_of_le_of_coprime_absNorm hle1 hle4 h19_ne
      (by rw [hn₁, hn₄]; decide) (by rw [hn₁, hn₄, h19_norm])
  have h19_ne_12 : Ideal.span ({quad399Equiv.symm ⟨19, 1⟩} : Set _) ≠ 𝔭₁ * 𝔭₂ := by
    intro heq
    have hnorm := congrArg Ideal.absNorm heq
    rw [h19_norm, map_mul, hn₁, hn₂] at hnorm
    omega
  have h12_np : ¬ (𝔭₁ * 𝔭₂).IsPrincipal := quad399_not_isPrincipal_of_absNorm_lt_38 (n := 6)
    (by norm_num) (by norm_num)
    (not_isSquare_of_between_sq (k := 2) (by norm_num) (by norm_num) (by norm_num))
    (by rw [map_mul, hn₁, hn₂])
  have h2_ne_34 : Ideal.span ({quad399Equiv.symm ⟨2, 1⟩} : Set _) ≠ 𝔭₃ * 𝔭₄ := by
    intro heq
    have hnorm := congrArg Ideal.absNorm heq
    rw [quad399Equiv_def, absNorm_span_singleton_symm, map_mul, hn₃, hn₄] at hnorm
    norm_num at hnorm
  have h34_np : ¬ (𝔭₃ * 𝔭₄).IsPrincipal := by
    intro h34p
    have h34_1 : IsDedekindDomain.idealClass (𝔭₃ * 𝔭₄) = 1 :=
      (IsDedekindDomain.idealClass_eq_one_iff (mul_ne_zero h0₃ h0₄)).mpr h34p
    have h234_1 : IsDedekindDomain.idealClass (𝔭₂ * (𝔭₃ * 𝔭₄)) = 1 := by
      rw [← mul_assoc, ← hsqrt_fac, IsDedekindDomain.idealClass_eq_one_iff hsqrt_ne]
      exact ⟨⟨quad399Equiv.symm ⟨0, 1⟩, rfl⟩⟩
    rw [IsDedekindDomain.idealClass_mul h0₂ (mul_ne_zero h0₃ h0₄), h34_1, mul_one,
      IsDedekindDomain.idealClass_eq_one_iff h0₂] at h234_1
    exact hnp₂ h234_1
  exact ⟨⟨hp₁, hnp₁, hp₂, hnp₂, hp₃, hnp₃, hp₄, hnp₄⟩,
    ⟨hsqrt_ne_four, hsqrt_fac, hsqrt_irr, hfour_np⟩,
    ⟨h19_ne_12, h19_fac, h12_np⟩,
    ⟨h2_ne_34, h34_np⟩⟩

end Quad399

end QuadraticExamples

end Papers.arxiv_2605_19177

end
