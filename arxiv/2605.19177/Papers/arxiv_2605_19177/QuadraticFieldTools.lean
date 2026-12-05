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

public import Papers.arxiv_2605_19177.PrincipalDivisorFormula
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Quadratic Number Field Ideal and Norm-Descent Tools

This module provides reusable arithmetic infrastructure over the canonical quadratic number field
model `QuadraticAlgebra ℚ (d : ℚ) 0` and its ring of integers
`𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0` (for squarefree $d \not\equiv 1
\pmod 4$) used to formalize the concrete quadratic number field examples in Sections 2 and 3 of
Ángel Martínez-Avelar and Mario Pineda-Ruelas, *A formula of counting divisors in integers rings:
a generalization of the divisor function $d_0(n)$* (`arXiv:2605.19177`).

## Main declarations

* **Squarefree and nonsquare certificates**:
  `QuadraticTools.not_isSquare_of_between_sq`.
* **Modular quotient homomorphisms, ideal norms, and primality**:
  `QuadraticTools.quadModHom`, `QuadraticTools.quadModHom_apply`,
  `QuadraticTools.surjective_quadModHom`, `QuadraticTools.ker_quadModHom_eq_span`,
  `QuadraticTools.quadIdeal`, `QuadraticTools.quadIdeal_def`,
  `QuadraticTools.mem_quadIdeal_iff`, `QuadraticTools.absNorm_quadIdeal`,
  `QuadraticTools.isMaximal_quadIdeal`, `QuadraticTools.isPrime_quadIdeal`,
  `QuadraticTools.quadIdeal_ne_bot`, `QuadraticTools.absNorm_span_singleton_symm`.
* **Coprime ideal-norm multiplication criteria**:
  `QuadraticTools.ideal_eq_of_le_of_absNorm_eq`,
  `QuadraticTools.isCoprime_of_coprime_absNorm`,
  `QuadraticTools.le_mul_of_le_of_coprime_absNorm`,
  `QuadraticTools.eq_mul_of_le_of_coprime_absNorm`.
* **Pell-unit norm descent and non-principality**:
  `QuadraticTools.exists_small_norm_sol_of_pell_unit`,
  `QuadraticTools.not_exists_norm_natAbs_eq_of_pell_unit`,
  `QuadraticTools.not_isPrincipal_of_absNorm_and_pell_unit`.
* **Prime-norm generation and inert-prime criteria for class-group computation**:
  `QuadraticTools.exists_prime_dvd_span_of_isPrime`,
  `QuadraticTools.idealClass_mem_of_forall_prime_norm_le`,
  `QuadraticTools.eq_span_prime_of_prime_dvd_span_of_not_sq_mod`.

## Source correspondence

Supporting arithmetic lemmas for the concrete quadratic number field examples and counterexamples
in `angel-mario.tex` Section 1.2 (`\label{princi}`, lines 111–121),
Section 2 (Examples 1–3, lines 175–258), and Section 3 (lines 347–354).
-/

public section

namespace Papers.arxiv_2605_19177

namespace QuadraticTools

open scoped _root_.NumberField

/-! ### 1. Nonsquare certificate -/

/-- Any integer $d$ strictly between consecutive squares $k^2 < d < (k + 1)^2$ ($k \ge 0$) is not
a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_between_sq {d k : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < d)
    (h2 : d < (k + 1) ^ 2) : ¬ IsSquare d := by
  rintro ⟨r, hr⟩
  have hsq : |r| ^ 2 = d := by
    rw [sq_abs]
    linarith [sq r]
  have hle : |r| ≤ k ∨ k + 1 ≤ |r| := by omega
  rcases hle with h | h
  · nlinarith [abs_nonneg r]
  · nlinarith [abs_nonneg r]

/-! ### 2. Modular ring homomorphisms and ideals `(n, r + √d)` in `ℤ[√d]` -/

/-- The canonical ring homomorphism $\mathbb{Z}[\sqrt{d}] \to \mathbb{Z}/n\mathbb{Z}$ sending
$a + b\sqrt{d} \mapsto a - r b \pmod n$, well-defined whenever $n \mid r^2 - d$. -/
def quadModHom (d : ℤ) (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    QuadraticAlgebra ℤ d 0 →+* ZMod n where
  toFun z := (z.re : ZMod n) - (r : ZMod n) * (z.im : ZMod n)
  map_one' := by
    change ((1 : ℤ) : ZMod n) - (r : ZMod n) * ((0 : ℤ) : ZMod n) = 1
    simp
  map_mul' z w := by
    have hdvd : (n : ℤ) ∣ r ^ 2 - d := Int.dvd_of_emod_eq_zero hr
    have hmod : ((r ^ 2 - d : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 - d) n).mpr hdvd
    have hr2 : (d : ZMod n) = (r : ZMod n) ^ 2 := by
      have hsub : (r : ZMod n) ^ 2 - (d : ZMod n) = 0 := by
        simpa [Int.cast_sub, Int.cast_pow] using hmod
      exact (sub_eq_zero.mp hsub).symm
    change ((z.re * w.re + d * z.im * w.im : ℤ) : ZMod n) -
        (r : ZMod n) * ((z.re * w.im + z.im * w.re + 0 * z.im * w.im : ℤ) : ZMod n) =
      ((z.re : ZMod n) - (r : ZMod n) * (z.im : ZMod n)) *
        ((w.re : ZMod n) - (r : ZMod n) * (w.im : ZMod n))
    simp only [Int.cast_add, Int.cast_mul, zero_mul, add_zero, hr2]
    ring
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    ring

/-- Evaluation of `QuadraticTools.quadModHom`. -/
@[simp]
theorem quadModHom_apply (d : ℤ) (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0)
    (z : QuadraticAlgebra ℤ d 0) :
    quadModHom d n r hr z = (z.re : ZMod n) - (r : ZMod n) * (z.im : ZMod n) := by
  rfl

/-- `QuadraticTools.quadModHom` is always surjective onto `ZMod n`. -/
theorem surjective_quadModHom (d : ℤ) (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    Function.Surjective (quadModHom d n r hr) := by
  intro y
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨⟨k, 0⟩, by simp⟩

/-- The kernel of `QuadraticTools.quadModHom d n r hr` equals the ideal
$\mathrm{span}\{n, r + \sqrt{d}\}$ in $\mathbb{Z}[\sqrt{d}]$. -/
theorem ker_quadModHom_eq_span (d : ℤ) (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    RingHom.ker (quadModHom d n r hr) =
      Ideal.span ({(n : QuadraticAlgebra ℤ d 0), ⟨r, 1⟩} : Set (QuadraticAlgebra ℤ d 0)) := by
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker, quadModHom_apply] at hz
    have hz' : ((z.re - r * z.im : ℤ) : ZMod n) = 0 := by
      simpa [Int.cast_sub, Int.cast_mul] using hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re - r * z.im) n).mp hz'
    have hdecomp : z = ⟨k, 0⟩ * (n : QuadraticAlgebra ℤ d 0) + ⟨z.im, 0⟩ * ⟨r, 1⟩ := by
      apply QuadraticAlgebra.ext
      · change z.re = k * (n : ℤ) + d * 0 * 0 + (z.im * r + d * 0 * 1)
        linarith
      · change z.im = k * 0 + 0 * (n : ℤ) + 0 * 0 * 0 + (z.im * 1 + 0 * r + 0 * 0 * 1)
        ring
    rw [hdecomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, quadModHom_apply]
      simp

/-! ### 3. Transport to `𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)` -/

section RingOfIntegers

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- For squarefree $d \not\equiv 1 \pmod 4$, `quadIdeal hsf hd4 n r` is the ideal
$\mathrm{span}\{n, r + \sqrt{d}\}$ inside $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
noncomputable def quadIdeal (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (n : ℕ) (r : ℤ) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :=
  Ideal.span
    ({(n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm ⟨r, 1⟩} :
      Set (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))

/-- Definitional unfolding of `QuadraticTools.quadIdeal`. -/
theorem quadIdeal_def (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (n : ℕ) (r : ℤ) :
    quadIdeal hsf hd4 n r =
      Ideal.span
        ({(n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
          (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm ⟨r, 1⟩} :
          Set (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) := by
  rfl

private noncomputable def ringOfIntegersModHom (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) →+* ZMod n :=
  (quadModHom d n r hr).comp (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toRingHom

private lemma ker_ringOfIntegersModHom (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (n : ℕ) (r : ℤ) (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    RingHom.ker (ringOfIntegersModHom hsf hd4 n r hr) = quadIdeal hsf hd4 n r := by
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  have hmap : Ideal.map e.symm.toRingHom (RingHom.ker (quadModHom d n r hr)) =
      quadIdeal hsf hd4 n r := by
    rw [ker_quadModHom_eq_span, Ideal.map_span, Set.image_pair, quadIdeal_def]
    simp [e]
  rw [← hmap]
  ext x
  rw [Ideal.mem_map_iff_of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective]
  refine ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  change quadModHom d n r hr (e (e.symm z)) = 0
  rw [e.apply_symm_apply]
  exact hz

/-- Membership test in `quadIdeal hsf hd4 n r` when $n \mid r^2 - d$: an element $a + b\sqrt{d}$
lies in $(n, r + \sqrt{d})$ if and only if $n \mid a - r b$. -/
theorem mem_quadIdeal_iff (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {n : ℕ} {r : ℤ}
    (hr : (r ^ 2 - d) % (n : ℤ) = 0) (z : QuadraticAlgebra ℤ d 0) :
    (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z ∈ quadIdeal hsf hd4 n r ↔
      (z.re - r * z.im) % (n : ℤ) = 0 := by
  rw [← ker_ringOfIntegersModHom hsf hd4 n r hr, RingHom.mem_ker]
  change quadModHom d n r hr
      ((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4)
        ((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z)) = 0 ↔ _
  rw [(QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).apply_symm_apply, quadModHom_apply]
  have hcast :
      (z.re : ZMod n) - (r : ZMod n) * (z.im : ZMod n) = ((z.re - r * z.im : ℤ) : ZMod n) := by
    simp [Int.cast_sub, Int.cast_mul]
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-- For $n \ge 1$ dividing $r^2 - d$, the ideal norm of `quadIdeal hsf hd4 n r` equals $n$. -/
theorem absNorm_quadIdeal (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {n : ℕ} (hn : 0 < n) {r : ℤ}
    (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    Ideal.absNorm (quadIdeal hsf hd4 n r) = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsurj : Function.Surjective (ringOfIntegersModHom hsf hd4 n r hr) :=
    (surjective_quadModHom d n r hr).comp (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).surjective
  let eQ := RingHom.quotientKerEquivOfSurjective hsurj
  rw [← ker_ringOfIntegersModHom hsf hd4 n r hr, Ideal.absNorm_eq_natCard,
    Nat.card_congr eQ.toEquiv, Nat.card_zmod]

/-- When $p$ is prime and $p \mid r^2 - d$, `quadIdeal hsf hd4 p r` is a maximal ideal of
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem isMaximal_quadIdeal (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {p : ℕ} (hp : p.Prime)
    {r : ℤ} (hr : (r ^ 2 - d) % (p : ℤ) = 0) :
    (quadIdeal hsf hd4 p r).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  have hsurj : Function.Surjective (ringOfIntegersModHom hsf hd4 p r hr) :=
    (surjective_quadModHom d p r hr).comp (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).surjective
  rw [← ker_ringOfIntegersModHom hsf hd4 p r hr]
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- When $p$ is prime and $p \mid r^2 - d$, `quadIdeal hsf hd4 p r` is a prime ideal of
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem isPrime_quadIdeal (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {p : ℕ} (hp : p.Prime)
    {r : ℤ} (hr : (r ^ 2 - d) % (p : ℤ) = 0) :
    (quadIdeal hsf hd4 p r).IsPrime :=
  (isMaximal_quadIdeal hsf hd4 hp hr).isPrime

/-- When $n \ge 1$ divides $r^2 - d$, `quadIdeal hsf hd4 n r` is a nonzero ideal. -/
theorem quadIdeal_ne_bot (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {n : ℕ} (hn : 0 < n) {r : ℤ}
    (hr : (r ^ 2 - d) % (n : ℤ) = 0) :
    quadIdeal hsf hd4 n r ≠ ⊥ := by
  intro hbot
  have hnorm := absNorm_quadIdeal hsf hd4 hn hr
  rw [hbot, Ideal.absNorm_bot] at hnorm
  omega

/-- The ideal norm of the principal ideal generated by $a + b\sqrt{d}$ in
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ ($d \not\equiv 1 \pmod 4$) equals $|a^2 - d b^2|$. -/
theorem absNorm_span_singleton_symm (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (z : QuadraticAlgebra ℤ d 0) :
    Ideal.absNorm
        (Ideal.span ({(QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z} :
          Set (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))) =
      (z.re ^ 2 - d * z.im ^ 2).natAbs := by
  rw [Ideal.absNorm_span_singleton, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]

end RingOfIntegers

/-! ### 4. Ideal-norm equality and coprime product criteria -/

section IdealNormCriteria

variable {R : Type*} [CommRing R] [_root_.IsDedekindDomain R]

/-- In a Dedekind domain with finite ideal quotients, two ideals satisfying $A \le B$,
$A \neq \bot$, and $N(A) = N(B)$ are equal. -/
theorem ideal_eq_of_le_of_absNorm_eq [Ring.HasFiniteQuotients R] {A B : Ideal R} (hle : A ≤ B)
    (hA : A ≠ ⊥) (hnorm : Ideal.absNorm A = Ideal.absNorm B) : A = B := by
  obtain ⟨C, hAC⟩ := Ideal.dvd_iff_le.mpr hle
  have hApos : 0 < Ideal.absNorm A := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hA)
  have hmul : Ideal.absNorm A = Ideal.absNorm B * Ideal.absNorm C := by
    rw [hAC, map_mul]
  have hC1 : Ideal.absNorm C = 1 := by
    have hmul' : Ideal.absNorm A * 1 = Ideal.absNorm A * Ideal.absNorm C := by
      rw [mul_one, hnorm]; exact hnorm ▸ hmul
    exact (Nat.eq_of_mul_eq_mul_left hApos hmul').symm
  rw [hAC, Ideal.absNorm_eq_one_iff.mp hC1, Ideal.mul_top]

/-- Two ideals with coprime ideal norms are comaximal (`IsCoprime`). -/
theorem isCoprime_of_coprime_absNorm {B C : Ideal R}
    (hcop : Nat.Coprime (Ideal.absNorm B) (Ideal.absNorm C)) : IsCoprime B C := by
  rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff, Ideal.eq_top_iff_one]
  have hB : ((Ideal.absNorm B : ℤ) : R) ∈ B := by
    simpa using Ideal.absNorm_mem B
  have hC : ((Ideal.absNorm C : ℤ) : R) ∈ C := by
    simpa using Ideal.absNorm_mem C
  have hbez := Nat.gcd_eq_gcd_ab (Ideal.absNorm B) (Ideal.absNorm C)
  rw [hcop.gcd_eq_one] at hbez
  have h1 : (1 : R) =
      ((Nat.gcdA (Ideal.absNorm B) (Ideal.absNorm C) : ℤ) : R) * ((Ideal.absNorm B : ℤ) : R) +
      ((Nat.gcdB (Ideal.absNorm B) (Ideal.absNorm C) : ℤ) : R) * ((Ideal.absNorm C : ℤ) : R) := by
    have h1z := congrArg (Int.cast (R := R)) hbez
    simpa [mul_comm] using h1z
  rw [h1]
  exact Submodule.add_mem_sup (B.mul_mem_left _ hB) (C.mul_mem_left _ hC)

/-- If $A \le B$, $A \le C$, and $\gcd(N(B), N(C)) = 1$, then $A \le B \cdot C$. -/
theorem le_mul_of_le_of_coprime_absNorm {A B C : Ideal R} (hB : A ≤ B) (hC : A ≤ C)
    (hcop : Nat.Coprime (Ideal.absNorm B) (Ideal.absNorm C)) : A ≤ B * C := by
  rw [Ideal.mul_eq_inf_of_isCoprime (isCoprime_of_coprime_absNorm hcop)]
  exact le_inf hB hC

/-- If $A \le B$, $A \le C$, $A \neq \bot$, $\gcd(N(B), N(C)) = 1$, and
$N(A) = N(B) \cdot N(C)$, then $A = B \cdot C$. -/
theorem eq_mul_of_le_of_coprime_absNorm [Ring.HasFiniteQuotients R] {A B C : Ideal R}
    (hB : A ≤ B) (hC : A ≤ C) (hA : A ≠ ⊥)
    (hcop : Nat.Coprime (Ideal.absNorm B) (Ideal.absNorm C))
    (hnorm : Ideal.absNorm A = Ideal.absNorm B * Ideal.absNorm C) : A = B * C :=
  ideal_eq_of_le_of_absNorm_eq (le_mul_of_le_of_coprime_absNorm hB hC hcop) hA
    (by rw [hnorm, map_mul])

end IdealNormCriteria

/-! ### 5. Pure-integer Pell-unit descent for norm equations -/

/-- **Pell-unit norm descent**: given a Pell unit $(u, v)$ with $u \ge 2$, $v \ge 1$, and
$u^2 - d v^2 = 1$, any integer solution to $x^2 - d y^2 = N$ yields a nonnegative solution
$(x, y)$ satisfying $2(u + 1) y^2 \le v^2 N$ when $N > 0$ and $2(u - 1) y^2 \le v^2 (-N)$ when
$N < 0$. -/
theorem exists_small_norm_sol_of_pell_unit {d u v N : ℤ} (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - d * v ^ 2 = 1) (hsol : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = N) :
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 - d * y ^ 2 = N ∧
      (0 < N → 2 * (u + 1) * y ^ 2 ≤ v ^ 2 * N) ∧
      (N < 0 → 2 * (u - 1) * y ^ 2 ≤ v ^ 2 * (-N)) := by
  classical
  have hex : ∃ n : ℕ, ∃ x : ℤ, x ^ 2 - d * (n : ℤ) ^ 2 = N := by
    rcases hsol with ⟨x, y, hxy⟩
    exact ⟨y.natAbs, x, by simpa [sq_abs] using hxy⟩
  let n₀ : ℕ := Nat.find hex
  obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex
  let x : ℤ := |x₀|
  let y : ℤ := (n₀ : ℤ)
  have hx0 : 0 ≤ x := abs_nonneg x₀
  have hy0 : 0 ≤ y := Nat.cast_nonneg n₀
  have hxy : x ^ 2 - d * y ^ 2 = N := by
    dsimp [x, y]
    rwa [sq_abs]
  let x' : ℤ := u * x - d * v * y
  let y' : ℤ := u * y - v * x
  have hxy' : x' ^ 2 - d * y' ^ 2 = N := by
    have hid : (u * x - d * v * y) ^ 2 - d * (u * y - v * x) ^ 2 =
        (u ^ 2 - d * v ^ 2) * (x ^ 2 - d * y ^ 2) := by ring
    dsimp [x', y']
    rw [hid, hpell, hxy, one_mul]
  have hmin : n₀ ≤ y'.natAbs := by
    by_contra hlt
    exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨x', by simpa [sq_abs] using hxy'⟩
  have habs : y ≤ |y'| := by
    dsimp [y]
    rw [← Int.natCast_natAbs y']
    exact Int.ofNat_le.mpr hmin
  have hcases : (u - 1) * y ≥ v * x ∨ v * x ≥ (u + 1) * y := by
    rcases le_abs.mp habs with h1 | h2
    · left; dsimp [y'] at h1; linarith
    · right; dsimp [y'] at h2; linarith
  have hdv : d * v ^ 2 = u ^ 2 - 1 := by linarith
  have hvx0 : 0 ≤ v * x := mul_nonneg (by omega) hx0
  have huy_sub0 : 0 ≤ (u - 1) * y := mul_nonneg (by omega) hy0
  have huy_add0 : 0 ≤ (u + 1) * y := mul_nonneg (by omega) hy0
  have hpos_bound : 0 < N → 2 * (u + 1) * y ^ 2 ≤ v ^ 2 * N := by
    intro hN
    rcases hcases with h1 | h2
    · have hsq : (v * x) ^ 2 ≤ ((u - 1) * y) ^ 2 := by nlinarith
      have hcontra : 2 * (u - 1) * y ^ 2 + v ^ 2 * N ≤ 0 := by nlinarith
      have hy2 : 0 ≤ 2 * (u - 1) * y ^ 2 := by nlinarith [sq_nonneg y]
      have hvN : 0 < v ^ 2 * N := by nlinarith [sq_nonneg v]
      linarith
    · have hsq : ((u + 1) * y) ^ 2 ≤ (v * x) ^ 2 := by nlinarith
      nlinarith
  have hneg_bound : N < 0 → 2 * (u - 1) * y ^ 2 ≤ v ^ 2 * (-N) := by
    intro hN
    rcases hcases with h1 | h2
    · have hsq : (v * x) ^ 2 ≤ ((u - 1) * y) ^ 2 := by nlinarith
      nlinarith
    · have hsq : ((u + 1) * y) ^ 2 ≤ (v * x) ^ 2 := by nlinarith
      have hcontra : 2 * (u + 1) * y ^ 2 ≤ v ^ 2 * N := by nlinarith
      have hy2 : 0 ≤ 2 * (u + 1) * y ^ 2 := by nlinarith [sq_nonneg y]
      have hvN : v ^ 2 * N < 0 := by nlinarith [sq_nonneg v]
      linarith
  exact ⟨x, y, hx0, hy0, hxy, hpos_bound, hneg_bound⟩

/-- Finite-search criterion from Pell-unit norm descent: if no $y \in \mathbb{N}$ satisfying
$2(u - 1) y^2 \le v^2 n$ makes $d y^2 \pm n$ a square in $\mathbb{Z}$, then no element of
$\mathbb{Z}[\sqrt{d}]$ has absolute norm $n$. -/
theorem not_exists_norm_natAbs_eq_of_pell_unit {d u v : ℤ} (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - d * v ^ 2 = 1) {n : ℕ} (hn : 0 < n)
    (hcheck : ∀ y : ℕ, 2 * (u - 1) * (y : ℤ) ^ 2 ≤ v ^ 2 * (n : ℤ) →
      ¬ IsSquare (d * (y : ℤ) ^ 2 + (n : ℤ)) ∧ ¬ IsSquare (d * (y : ℤ) ^ 2 - (n : ℤ))) :
    ¬ ∃ z : QuadraticAlgebra ℤ d 0, (z.re ^ 2 - d * z.im ^ 2).natAbs = n := by
  rintro ⟨z, hz⟩
  have hcases : z.re ^ 2 - d * z.im ^ 2 = (n : ℤ) ∨ z.re ^ 2 - d * z.im ^ 2 = -(n : ℤ) := by
    rcases Int.natAbs_eq (z.re ^ 2 - d * z.im ^ 2) with h | h
    · left; rw [h, hz]
    · right; rw [hz] at h; linarith
  rcases hcases with hpos | hneg
  · obtain ⟨x, y, -, hy0, hxy, hbound, -⟩ :=
      exists_small_norm_sol_of_pell_unit hu hv hpell ⟨z.re, z.im, hpos⟩
    have hy_le : 2 * (u - 1) * y ^ 2 ≤ v ^ 2 * (n : ℤ) := by
      have h1 := hbound (by exact_mod_cast hn)
      nlinarith [sq_nonneg y]
    lift y to ℕ using hy0
    exact (hcheck y hy_le).1 ⟨x, by linarith [sq x]⟩
  · obtain ⟨x, y, -, hy0, hxy, -, hbound⟩ :=
      exists_small_norm_sol_of_pell_unit hu hv hpell ⟨z.re, z.im, hneg⟩
    have hy_le : 2 * (u - 1) * y ^ 2 ≤ v ^ 2 * (n : ℤ) := by
      simpa using hbound (by omega)
    lift y to ℕ using hy0
    exact (hcheck y hy_le).2 ⟨x, by linarith [sq x]⟩

/-- Non-principality of any ideal $I \subseteq \mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ ($d$
squarefree, $d \not\equiv 1 \pmod 4$) whose norm $n > 0$ fails the finite Pell-unit norm check. -/
theorem not_isPrincipal_of_absNorm_and_pell_unit {d u v : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - d * v ^ 2 = 1) {I : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}
    {n : ℕ} (hn : 0 < n) (hnorm : Ideal.absNorm I = n)
    (hcheck : ∀ y : ℕ, 2 * (u - 1) * (y : ℤ) ^ 2 ≤ v ^ 2 * (n : ℤ) →
      ¬ IsSquare (d * (y : ℤ) ^ 2 + (n : ℤ)) ∧ ¬ IsSquare (d * (y : ℤ) ^ 2 - (n : ℤ))) :
    ¬ I.IsPrincipal := by
  rintro ⟨⟨α, hα⟩⟩
  have hα_eq : I = Ideal.span ({α} : Set _) := hα.trans Ideal.submodule_span_eq
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  have hnorm_α : ((e α).re ^ 2 - d * (e α).im ^ 2).natAbs = n := by
    have h1 := absNorm_span_singleton_symm hsf hd4 (e α)
    rw [e.symm_apply_apply, ← hα_eq, hnorm] at h1
    exact h1.symm
  exact not_exists_norm_natAbs_eq_of_pell_unit hu hv hpell hn hcheck ⟨e α, hnorm_α⟩

/-! ### 6. Prime-norm generation and inert-prime criteria for class-group computation -/

/-- Every nonzero prime ideal $P$ in a Dedekind domain with finite ideal quotients divides the
principal ideal $(p)$ for some rational prime $p \mid N(P)$. -/
theorem exists_prime_dvd_span_of_isPrime {R : Type*} [CommRing R] [_root_.IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Ideal.absNorm P ∧ P ∣ Ideal.span ({(p : R)} : Set R) := by
  have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
  have hmem : ((Ideal.absNorm P : ℕ) : R) ∈ P := Ideal.absNorm_mem P
  have hprod : ((Ideal.absNorm P).primeFactorsList.map (fun p : ℕ ↦ (p : R))).prod ∈ P := by
    change ((Ideal.absNorm P).primeFactorsList.map (Nat.castRingHom R)).prod ∈ P
    rw [← map_list_prod (Nat.castRingHom R), Nat.prod_primeFactorsList hne0]
    exact hmem
  have hex : ∀ l : List ℕ, (l.map (fun p : ℕ ↦ (p : R))).prod ∈ P → ∃ p ∈ l, (p : R) ∈ P := by
    intro l
    induction l with
    | nil =>
      intro h1
      exact absurd (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one) hP.ne_top
    | cons a t ih =>
      intro h
      rw [List.map_cons, List.prod_cons] at h
      rcases hP.mem_or_mem h with ha | ht
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨p, hp, hpmem⟩ := ih ht
        exact ⟨p, List.mem_cons_of_mem a hp, hpmem⟩
  obtain ⟨p, hpmem, hpP⟩ := hex _ hprod
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hpmem, Nat.dvd_of_mem_primeFactorsList hpmem,
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP))⟩

/-- If a subgroup $H \le \mathrm{Cl}(R)$ contains $[P]$ for every nonzero prime ideal $P$ with
$N(P) \le B$, then $H$ contains $[I]$ for every nonzero ideal $I$ with $N(I) \le B$. -/
theorem idealClass_mem_of_forall_prime_norm_le {R : Type*} [CommRing R]
    [_root_.IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    {H : Subgroup (ClassGroup R)} {B : ℕ}
    (hH : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → Ideal.absNorm P ≤ B →
      IsDedekindDomain.idealClass P ∈ H)
    {I : Ideal R} (hI0 : I ≠ ⊥) (hIB : Ideal.absNorm I ≤ B) :
    IsDedekindDomain.idealClass I ∈ H := by
  suffices ∀ n : ℕ, ∀ I : Ideal R, I ≠ ⊥ → Ideal.absNorm I ≤ B → Ideal.absNorm I = n →
      IsDedekindDomain.idealClass I ∈ H from this _ I hI0 hIB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hI0 hIB hn
    by_cases htop : I = ⊤
    · rw [htop, IsDedekindDomain.idealClass_top]
      exact H.one_mem
    · obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I htop
      have hP : P.IsPrime := hPmax.isPrime
      have hP0 : P ≠ ⊥ := fun h ↦ hI0 (le_bot_iff.mp (h ▸ hIP))
      obtain ⟨Q, hIQ⟩ := Ideal.dvd_iff_le.mpr hIP
      have hQ0 : Q ≠ ⊥ := right_ne_zero_of_mul (hIQ ▸ hI0)
      have hnorm : Ideal.absNorm I = Ideal.absNorm P * Ideal.absNorm Q := by rw [hIQ, map_mul]
      have hPgt1 : 1 < Ideal.absNorm P := by
        have h0 : 0 < Ideal.absNorm P :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
        have h1 : Ideal.absNorm P ≠ 1 := fun h ↦ hPmax.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      have hQpos : 0 < Ideal.absNorm Q :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hQ0)
      have hPle : Ideal.absNorm P ≤ B :=
        le_trans (Nat.le_mul_of_pos_right _ hQpos) (hnorm ▸ hIB)
      have hQltI : Ideal.absNorm Q < Ideal.absNorm I :=
        hnorm ▸ lt_mul_of_one_lt_left hQpos hPgt1
      have hQlt : Ideal.absNorm Q < n := hn ▸ hQltI
      have hQle : Ideal.absNorm Q ≤ B := le_trans (le_of_lt hQltI) hIB
      rw [hIQ, IsDedekindDomain.idealClass_mul hP0 hQ0]
      exact H.mul_mem (hH P hP hP0 hPle) (ih _ hQlt Q hQ0 hQle rfl)

/-- **Inert-prime criterion**: in $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ ($d$ squarefree,
$d \not\equiv 1 \pmod 4$), if a rational prime $p$ satisfies $p \nmid r^2 - d$ for all $r$, then
any prime ideal $P \mid (p)$ equals the principal ideal $(p)$. -/
theorem eq_span_prime_of_prime_dvd_span_of_not_sq_mod {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {p : ℕ} (hp : p.Prime)
    (hnonsq : ∀ r : Fin p, ((r.1 : ℤ) ^ 2 - d) % (p : ℤ) ≠ 0)
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} (hP : P.IsPrime)
    (hPdvd : P ∣ Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _)) :
    P = Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _) := by
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  have hcast : ∀ m : ℤ, (m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = e.symm ⟨m, 0⟩ := by
    intro m
    apply e.injective
    rw [map_intCast, e.apply_symm_apply]
    apply QuadraticAlgebra.ext <;> simp
  have hnorm_int : ∀ m : ℤ,
      Ideal.absNorm (Ideal.span ({(m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _)) =
        m.natAbs ^ 2 := by
    intro m
    rw [hcast m, absNorm_span_singleton_symm]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, Int.natAbs_pow]
  have hspan_norm :
      Ideal.absNorm (Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _)) = p ^ 2 := by
    simpa using hnorm_int (p : ℤ)
  have hspan0 : Ideal.span ({(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _) ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hspan_norm
    exact pow_ne_zero 2 hp.ne_zero hspan_norm.symm
  have hPnorm_dvd : Ideal.absNorm P ∣ p ^ 2 := by
    rw [← hspan_norm]
    exact map_dvd Ideal.absNorm hPdvd
  obtain ⟨k, hk2, hPk⟩ := (Nat.dvd_prime_pow hp).mp hPnorm_dvd
  interval_cases k
  · simp only [pow_zero, Ideal.absNorm_eq_one_iff] at hPk
    exact absurd hPk hP.ne_top
  · exfalso
    rw [pow_one] at hPk
    have hcard : Nat.card (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸ P) = p := by
      rw [← Ideal.absNorm_eq_natCard, hPk]
    have hfin : Finite (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸ P) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
    let f : Fin p → 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸ P :=
      fun k ↦ Ideal.Quotient.mk P (k.1 : _)
    have hfinj : Function.Injective f := by
      intro a b hab
      let m : ℤ := (a.1 : ℤ) - (b.1 : ℤ)
      have hsub : (m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P := by
        have h1 : Ideal.Quotient.mk P ((a.1 : _) - (b.1 : _)) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact hab
        simpa [m, Int.cast_sub] using Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hdvd1 : P ∣ Ideal.span ({(m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _) :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsub))
      have hdvd2 : p ∣ m.natAbs ^ 2 := by
        have h := map_dvd Ideal.absNorm hdvd1
        rw [hPk, hnorm_int m] at h
        exact h
      have hdvd3 : p ∣ m.natAbs := hp.dvd_of_dvd_pow hdvd2
      have hlt : m.natAbs < p := by dsimp [m]; omega
      have h0 : m.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd3 hlt
      exact Fin.ext (by dsimp [m] at h0; omega)
    have hfsurj : Function.Surjective f := by
      have : Fintype (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸ P) := Fintype.ofFinite _
      exact ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩).2
    obtain ⟨r, hr⟩ := hfsurj (Ideal.Quotient.mk P (e.symm ⟨0, 1⟩))
    have hrmem : e.symm ⟨(r.1 : ℤ), -1⟩ ∈ P := by
      have hsub : (r.1 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) - e.symm ⟨0, 1⟩ ∈ P :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, sub_eq_zero]; exact hr)
      have heq : (r.1 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) - e.symm ⟨0, 1⟩ =
          e.symm ⟨(r.1 : ℤ), -1⟩ := by
        apply e.injective
        rw [map_sub, map_natCast, e.apply_symm_apply, e.apply_symm_apply]
        apply QuadraticAlgebra.ext <;> simp
      rwa [← heq]
    let m : ℤ := (r.1 : ℤ) ^ 2 - d
    have hprodmem : (m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P := by
      have hmul := P.mul_mem_right (e.symm ⟨(r.1 : ℤ), 1⟩) hrmem
      have heq : e.symm ⟨(r.1 : ℤ), -1⟩ * e.symm ⟨(r.1 : ℤ), 1⟩ =
          (m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
        rw [hcast m]
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        apply QuadraticAlgebra.ext
        · change (r.1 : ℤ) * (r.1 : ℤ) + d * (-1) * 1 = m
          dsimp [m]
          ring
        · change (r.1 : ℤ) * 1 + (-1) * (r.1 : ℤ) + 0 * (-1) * 1 = 0
          ring
      rwa [← heq]
    have hdvd1 : P ∣ Ideal.span ({(m : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} : Set _) :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hprodmem))
    have hdvd2 : p ∣ m.natAbs ^ 2 := by
      have h := map_dvd Ideal.absNorm hdvd1
      rw [hPk, hnorm_int m] at h
      exact h
    have hdvd3 : p ∣ m.natAbs := hp.dvd_of_dvd_pow hdvd2
    have hdvd4 : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hdvd3
    exact hnonsq r (Int.emod_eq_zero_of_dvd hdvd4)
  · exact (ideal_eq_of_le_of_absNorm_eq (Ideal.le_of_dvd hPdvd) hspan0
      (hspan_norm.trans hPk.symm)).symm

end QuadraticTools

end Papers.arxiv_2605_19177

end
