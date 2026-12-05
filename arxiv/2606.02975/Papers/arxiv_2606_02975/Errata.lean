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

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2606.02975`

This module records formal counterexamples on $\mathbb{Z}[i]$ (`GaussianInt`) and its quotient rings
$\mathbb{Z}[i] / (\alpha)$ documenting five statement discrepancies in Chadaphorn Kodsueb,
*Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$*
(`arXiv:2606.02975`, 2026-06-02):

1. **Half-norm division bound (`Theorem 2.1.5`, line 127)**: The statement writes the strict
   inequality $\mathcal{N}(\rho) < \frac{1}{2}\mathcal{N}(\beta)$, whereas the geometric argument on
   line 135 establishes $\mathcal{N}(\rho) \le \frac{1}{2}\mathcal{N}(\beta)$. For $\alpha = 1$ and
   $\beta = 1 + i$, equality $\mathcal{N}(\rho) = \frac{1}{2}\mathcal{N}(\beta) = 1$ is unavoidable.
2. **Unit associates in the Gaussian prime list (`Theorem 2.3.7`, lines 237–245)**: Line 245 writes
   $1 + i \not\sim 1 - i$, whereas $1 - i = -i(1 + i)$ is associated to $1 + i$; likewise, primes
   such as $1 - i$ and $-3$ show that the three families listed in Theorem 2.3.7 classify Gaussian
   primes up to multiplication by units $\{\pm 1, \pm i\}$.
3. **Pairwise non-associateness in the Chinese Remainder isomorphism (`Theorem 3.1`, line 267)**:
   The hypothesis writes $u \not\sim \pi_i$ (automatic for a unit $u$ and primes $\pi_i$) in place
   of pairwise non-associateness $\pi_i \not\sim \pi_j$ for $i \ne j$. Taking $u = 1$,
   $\pi_1 = 1 + i$, $\pi_2 = 1 - i$, and $c_1 = c_2 = 1$ gives $\alpha = 2$, where
   $\mathbb{Z}[i] / (2)$ has a nonzero nilpotent coset $1 + i + (2)$ while the product on the right
   is reduced.
4. **Quotient cardinality versus unit order (`Remark 3.3`, lines 279–280)**: The remark states that
   if the order of $\mathbb{Z}[i] / (\alpha)$ is at least $3$, then $\mathbb{Z}[i] / (\alpha)$ fails
   the diagonal condition. For $\alpha = (1 + i)^2$, $|\mathbb{Z}[i] / (\alpha)| = 4 \ge 3$ yet
   $\mathbb{Z}[i] / (\alpha)$ satisfies the diagonal condition; the intended obstruction concerns a
   unit of multiplicative order at least $3$.
5. **Associate generators and units in the main classification (`Theorem 3.8`, line 308)**: Because
   $(\alpha) = (u \alpha)$ for every $u \in \mathbb{Z}[i]^\times$, non-unit associates such as
   $\alpha_1 = 2 \sim (1 + i)^2$ and $\alpha_2 = 1 - i \sim 1 + i$ also yield quotients satisfying
   the diagonal condition, as does any unit $u$ (e.g., $u = 1$, where $\mathbb{Z}[i] / (1)$ is the
   trivial ring).

The corresponding repaired statements are proved in `Papers.arxiv_2606_02975.DiagonalCondition`,
`Papers.arxiv_2606_02975.GaussianPreliminaries`, and `Papers.arxiv_2606_02975.MainResults`.

## Main declarations

- `erratum_thm215_strict_half_norm_counterexample`,
  `erratum_thm215_two_mul_norm_lt_counterexample`: no Gaussian quotient and remainder
  for $\alpha = 1$ and $\beta = 1 + i$ satisfy $\mathrm{Nm}(\rho) < \frac{1}{2}\mathrm{Nm}(\beta)$
  (equivalently $2\,\mathrm{Nm}(\rho) < \mathrm{Nm}(\beta)$).
- `erratum_thm237_one_add_i_associated_one_sub_i`,
  `erratum_thm237_prime_associates_not_literal`,
  `erratum_thm237_neg_three_prime_not_literal`: $1 + i$ and $1 - i$ are associated in
  $\mathbb{Z}[i]$, and the Gaussian primes $1 - i$ and $-3$ lie outside the literal un-associated
  representatives before passing to unit associates.
- `erratum_thm31_crt_associated_primes_counterexample`: for $u = 1$,
  $\pi = ![1 + i, 1 - i]$, $c = ![1, 1]$, and $\alpha = u \prod_i \pi_i^{c_i} = 2$, no ring
  isomorphism exists between $\mathbb{Z}[i] / (\alpha)$ and
  $\mathbb{Z}[i] / (u) \times \prod_i \mathbb{Z}[i] / (\pi_i^{c_i})$.
- `erratum_rem33_quotient_card_ge_three_counterexample`: for $\alpha = (1 + i)^2$,
  `3 ≤ quotientCard α` holds together with `HasDiagonalMulTable` on
  $\mathbb{Z}[i] / (\alpha)$.
- `erratum_thm38_nonunit_associates_counterexample`,
  `erratum_thm38_unit_quotient_counterexample`: the non-unit associates $\alpha_1 = 2$
  and $\alpha_2 = 1 - i$, as well as the unit $u = 1$, yield quotients satisfying
  `HasDiagonalMulTable` while being distinct from $1 + i$ and $(1 + i)^2$.

## Source correspondence

All section and theorem references are to `arXiv:2606.02975` (2026-06-02):
- Section 2.1, Theorem 2.1.5 (`line 127`):
  `erratum_thm215_strict_half_norm_counterexample`,
  `erratum_thm215_two_mul_norm_lt_counterexample`.
- Section 2.3, Theorem 2.3.7 (`lines 237–245`):
  `erratum_thm237_one_add_i_associated_one_sub_i`,
  `erratum_thm237_prime_associates_not_literal`,
  `erratum_thm237_neg_three_prime_not_literal`.
- Section 3, Theorem 3.1 (`line 267`):
  `erratum_thm31_crt_associated_primes_counterexample`.
- Section 3, Remark 3.3 (`lines 279–280`):
  `erratum_rem33_quotient_card_ge_three_counterexample`.
- Section 3, Theorem 3.8 (`line 308`):
  `erratum_thm38_nonunit_associates_counterexample`,
  `erratum_thm38_unit_quotient_counterexample`.
-/

public section

namespace Papers.arxiv_2606_02975

open Zsqrtd GaussianInt

/-! ### 1. Strict Half-Norm Bound in Gaussian Division -/

/-- Dividing $1 \in \mathbb{Z}[i]$ by $1 + i$ admits no quotient $\kappa$ and remainder $\rho$ with
$2\,\mathrm{Nm}(\rho) < \mathrm{Nm}(1 + i)$. -/
theorem erratum_thm215_two_mul_norm_lt_counterexample :
    ¬ ∃ κ ρ : GaussianInt,
      (1 : GaussianInt) = ⟨1, 1⟩ * κ + ρ ∧ 2 * ρ.norm < (⟨1, 1⟩ : GaussianInt).norm := by
  rintro ⟨κ, ρ, hdiv, hlt⟩
  have hβ_norm : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
  have hρ_nonneg : 0 ≤ ρ.norm := norm_nonneg ρ
  have hρ_norm : ρ.norm = 0 := by omega
  have hρ0 : ρ = 0 := norm_eq_zero.mp hρ_norm
  rw [hρ0, add_zero] at hdiv
  have hu : IsUnit (⟨1, 1⟩ : GaussianInt) := isUnit_iff_dvd_one.mpr ⟨κ, hdiv⟩
  rw [isUnit_iff_eq] at hu
  exact absurd hu (by decide)

/-- For $\alpha = 1$ and the nonzero non-unit divisor $\beta = 1 + i$ in $\mathbb{Z}[i]$, no
Gaussian integers $\kappa, \rho$ satisfy $\alpha = \beta \kappa + \rho$ together with the strict
rational bound $\mathrm{Nm}(\rho) < \frac{1}{2}\,\mathrm{Nm}(\beta)$. -/
theorem erratum_thm215_strict_half_norm_counterexample :
    let α : GaussianInt := 1
    let β : GaussianInt := ⟨1, 1⟩
    β ≠ 0 ∧ ¬ IsUnit β ∧
      ¬ ∃ κ ρ : GaussianInt, α = β * κ + ρ ∧ ((ρ.norm : ℚ) < (1 / 2 : ℚ) * β.norm) := by
  refine ⟨by decide, by rw [isUnit_iff_eq]; decide, ?_⟩
  rintro ⟨κ, ρ, hdiv, hlt⟩
  have hlt_int : 2 * ρ.norm < (⟨1, 1⟩ : GaussianInt).norm := by
    have hq : ((2 * ρ.norm : ℤ) : ℚ) < ((⟨1, 1⟩ : GaussianInt).norm : ℚ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp hq
  exact erratum_thm215_two_mul_norm_lt_counterexample ⟨κ, ρ, hdiv, hlt_int⟩

/-! ### 2. Unit Associates Among Gaussian Primes -/

/-- The Gaussian primes $1 + i$ and $1 - i$ are associated in $\mathbb{Z}[i]$ via
$(1 + i)(-i) = 1 - i$. -/
theorem erratum_thm237_one_add_i_associated_one_sub_i :
    Associated (⟨1, 1⟩ : GaussianInt) ⟨1, -1⟩ := by
  let u : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
  exact ⟨u, by decide⟩

/-- The Gaussian integer $1 - i$ is prime in $\mathbb{Z}[i]$, yet it is neither equal to $1 + i$,
nor equal to a natural prime $p \equiv 3 \pmod 4$, nor of norm equal to a natural prime
$p \equiv 1 \pmod 4$. -/
theorem erratum_thm237_prime_associates_not_literal :
    Prime (⟨1, -1⟩ : GaussianInt) ∧
      (⟨1, -1⟩ : GaussianInt) ≠ ⟨1, 1⟩ ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → (⟨1, -1⟩ : GaussianInt) ≠ (p : GaussianInt)) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 1 → (⟨1, -1⟩ : GaussianInt).norm ≠ (p : ℤ)) := by
  refine ⟨prime_of_nat_prime_natAbs_norm (by decide), by decide, ?_, ?_⟩
  · rintro p - - h
    have him := congrArg Zsqrtd.im h
    simp at him
  · rintro p - hp4 h
    have hn : (⟨1, -1⟩ : GaussianInt).norm = 2 := by decide
    rw [hn] at h
    omega

/-- The Gaussian integer $-3$ is prime in $\mathbb{Z}[i]$, yet it is neither equal to $1 + i$, nor
equal to a natural prime $p \equiv 3 \pmod 4$, nor of norm equal to a natural prime
$p \equiv 1 \pmod 4$. -/
theorem erratum_thm237_neg_three_prime_not_literal :
    Prime (-3 : GaussianInt) ∧
      (-3 : GaussianInt) ≠ ⟨1, 1⟩ ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → (-3 : GaussianInt) ≠ (p : GaussianInt)) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 1 → (-3 : GaussianInt).norm ≠ (p : ℤ)) := by
  have hp3 : Prime (3 : GaussianInt) :=
    prime_natCast_of_mod_four_eq_three Nat.prime_three (by decide)
  have hassoc : Associated (3 : GaussianInt) (-3 : GaussianInt) := ⟨-1, by decide⟩
  refine ⟨hassoc.prime hp3, by decide, ?_, ?_⟩
  · rintro p - - h
    have hre := congrArg Zsqrtd.re h
    simp at hre
  · rintro p hp - h
    have hn : (-3 : GaussianInt).norm = 9 := by decide
    rw [hn] at h
    have hp9 : p = 9 := by omega
    subst hp9
    exact absurd hp (by decide)

/-! ### 3. Associated Prime Factors in the Quotient Decomposition -/

/-- For the unit $u = 1$, distinct associated Gaussian primes $\pi_0 = 1 + i$ and $\pi_1 = 1 - i$,
and exponents $c_0 = c_1 = 1$, the product $\alpha = u \prod_i \pi_i^{c_i} = 2$ is a nonzero
non-unit with $u \not\sim \pi_i$, yet $\mathbb{Z}[i] / (\alpha)$ is not ring-isomorphic to
$\mathbb{Z}[i] / (u) \times \prod_i \mathbb{Z}[i] / (\pi_i^{c_i})$. -/
theorem erratum_thm31_crt_associated_primes_counterexample :
    let u : GaussianInt := 1
    let π : Fin 2 → GaussianInt := ![⟨1, 1⟩, ⟨1, -1⟩]
    let c : Fin 2 → ℕ := ![1, 1]
    let α : GaussianInt := u * ∏ i, π i ^ c i
    α ≠ 0 ∧ ¬ IsUnit α ∧ IsUnit u ∧ (∀ i, Prime (π i)) ∧ π 0 ≠ π 1 ∧
      (∀ i, ¬ Associated u (π i)) ∧
      IsEmpty ((GaussianInt ⧸ Ideal.span {α}) ≃+*
        ((GaussianInt ⧸ Ideal.span {u}) × ∀ i : Fin 2, GaussianInt ⧸ Ideal.span {π i ^ c i})) := by
  intro u π c α
  have hα_eq : α = 2 := by decide
  have hπ : ∀ i, Prime (π i) :=
    Fin.forall_fin_two.mpr
      ⟨prime_of_nat_prime_natAbs_norm (by decide), prime_of_nat_prime_natAbs_norm (by decide)⟩
  refine ⟨by rw [hα_eq]; decide, by rw [hα_eq, isUnit_iff_eq]; decide, isUnit_one, hπ,
    by simp only [π]; decide, fun i hassoc ↦ (hπ i).not_isUnit (hassoc.isUnit_iff.mp isUnit_one),
    ⟨fun e ↦ ?_⟩⟩
  let x : GaussianInt ⧸ Ideal.span {α} := Ideal.Quotient.mk (Ideal.span {α}) ⟨1, 1⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hdvd : α ∣ ⟨1, 1⟩ := (Ideal.Quotient.eq_zero_iff_dvd α ⟨1, 1⟩).mp hx0
    rw [hα_eq] at hdvd
    have hndvd := norm_dvd_norm_of_dvd hdvd
    exact absurd hndvd (by decide)
  have hx_sq : x ^ 2 = 0 := by
    change Ideal.Quotient.mk (Ideal.span {α}) ⟨1, 1⟩ ^ 2 = 0
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd α (⟨1, 1⟩ ^ 2)).mpr ⟨⟨0, 1⟩, by rw [hα_eq]; decide⟩
  have hy_sq : (e x) ^ 2 = 0 := by
    rw [← map_pow, hx_sq, map_zero]
  have hy1 : (e x).1 = 0 := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e x).1
    rw [← hz]
    exact (Ideal.Quotient.eq_zero_iff_dvd u z).mpr (one_dvd z)
  have hy2 : (e x).2 = 0 := by
    ext i
    have hqi_sq : ((e x).2 i) ^ 2 = 0 := congrFun (congrArg Prod.snd hy_sq) i
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((e x).2 i)
    rw [← hz] at hqi_sq ⊢
    rw [← map_pow] at hqi_sq
    have hci : c i = 1 := by
      match i with
      | 0 => rfl
      | 1 => rfl
    have hdvd_sq : π i ∣ z ^ 2 := by
      have hm := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqi_sq)
      simpa [hci] using hm
    have hdvd_z : π i ^ c i ∣ z := by
      simpa [hci] using (hπ i).dvd_of_dvd_pow hdvd_sq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_z)
  have hex0 : e x = 0 := Prod.ext hy1 hy2
  exact hx_ne (e.injective (hex0.trans e.map_zero.symm))

/-! ### 4 & 5. Diagonal Condition on $\mathbb{Z}[i] / (2)$, $\mathbb{Z}[i] / ((1 + i)^2)$,
$\mathbb{Z}[i] / (1 - i)$, and $\mathbb{Z}[i] / (1)$ -/

private lemma hasDiagonalMulTable_quotient_two :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(2 : GaussianInt)}) := by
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
      have h2 : z.im = 2 * m + 1 := by omega
      refine ⟨⟨2 * k * k - 2 * m * m - 2 * m - 1, ?_⟩, ⟨z.re * z.im, ?_⟩⟩
      · simp only [re_sub, sq, re_mul, re_one]
        rw [h1, h2]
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
      have h2 : z.im = 2 * m := by omega
      refine ⟨⟨2 * k * k + 2 * k - 2 * m * m, ?_⟩, ⟨z.re * z.im, ?_⟩⟩
      · simp only [re_sub, sq, re_mul, re_one]
        rw [h1, h2]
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

private lemma hasDiagonalMulTable_quotient_one_sub_i :
    HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {(⟨1, -1⟩ : GaussianInt)}) := by
  let J : Ideal GaussianInt := Ideal.span {(⟨1, -1⟩ : GaussianInt)}
  change HasDiagonalMulTable (GaussianInt ⧸ J)
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro q hq
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  rcases Int.emod_two_eq_zero_or_one (z.re - z.im) with h0 | h1
  · have hdvd : (⟨1, -1⟩ : GaussianInt) ∣ z := by
      refine ⟨⟨(z.re - z.im) / 2, (z.re - z.im) / 2 + z.im⟩, ?_⟩
      ext
      · simp only [re_mul]
        omega
      · simp only [im_mul]
        omega
    have hq0 : Ideal.Quotient.mk J z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [hq0] at hq ⊢
    obtain ⟨u, hu⟩ := hq
    have h01 : (0 : GaussianInt ⧸ J) = 1 := by
      calc
        (0 : GaussianInt ⧸ J) = 0 * ↑u⁻¹ := (zero_mul _).symm
        _ = ↑u * ↑u⁻¹ := by rw [hu]
        _ = 1 := u.mul_inv
    rw [sq, zero_mul, h01]
  · have hdvd : (⟨1, -1⟩ : GaussianInt) ∣ z - 1 := by
      refine ⟨⟨(z.re - z.im - 1) / 2, (z.re - z.im - 1) / 2 + z.im⟩, ?_⟩
      ext
      · simp only [re_sub, re_one, re_mul]
        omega
      · simp only [im_sub, im_one, im_mul]
        omega
    have hq1 : Ideal.Quotient.mk J (z - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, map_one] at hq1
    rw [sub_eq_zero.mp hq1, one_pow]

/-- For the nonzero non-unit $\alpha = (1 + i)^2$, the quotient ring $\mathbb{Z}[i] / (\alpha)$ has
cardinality $|\mathbb{Z}[i] / (\alpha)| = 4 \ge 3$ and satisfies the diagonal multiplication table
condition. -/
theorem erratum_rem33_quotient_card_ge_three_counterexample :
    let α : GaussianInt := (⟨1, 1⟩ : GaussianInt) ^ 2
    α ≠ 0 ∧ ¬ IsUnit α ∧ 3 ≤ quotientCard α ∧
      HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α}) := by
  intro α
  have hcard : 3 ≤ quotientCard α := by
    rw [quotientCard_eq_natAbs_norm]
    decide
  have hspan : Ideal.span {α} = Ideal.span {(2 : GaussianInt)} := by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    let u : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
    exact ⟨u, by decide⟩
  refine ⟨by decide, by rw [isUnit_iff_eq]; decide, hcard, ?_⟩
  rw [hspan]
  exact hasDiagonalMulTable_quotient_two

/-- Both $\alpha_1 = 2$ and $\alpha_2 = 1 - i$ are nonzero non-unit Gaussian integers distinct from
$1 + i$ and $(1 + i)^2$ whose quotient rings $\mathbb{Z}[i] / (\alpha_1)$ and
$\mathbb{Z}[i] / (\alpha_2)$ satisfy the diagonal multiplication table condition. -/
theorem erratum_thm38_nonunit_associates_counterexample :
    let α₁ : GaussianInt := 2
    let α₂ : GaussianInt := ⟨1, -1⟩
    α₁ ≠ 0 ∧ ¬ IsUnit α₁ ∧ α₁ ≠ ⟨1, 1⟩ ∧ α₁ ≠ (⟨1, 1⟩ : GaussianInt) ^ 2 ∧
      HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α₁}) ∧
      α₂ ≠ 0 ∧ ¬ IsUnit α₂ ∧ α₂ ≠ ⟨1, 1⟩ ∧ α₂ ≠ (⟨1, 1⟩ : GaussianInt) ^ 2 ∧
      HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α₂}) := by
  refine ⟨by decide, by rw [isUnit_iff_eq]; decide, by decide, by decide,
    hasDiagonalMulTable_quotient_two,
    by decide, by rw [isUnit_iff_eq]; decide, by decide, by decide,
    hasDiagonalMulTable_quotient_one_sub_i⟩

/-- The unit $u = 1 \in \mathbb{Z}[i]$ is nonzero and distinct from $1 + i$ and $(1 + i)^2$, and
its trivial quotient ring $\mathbb{Z}[i] / (u)$ satisfies the diagonal multiplication table
condition. -/
theorem erratum_thm38_unit_quotient_counterexample :
    let u : GaussianInt := 1
    u ≠ 0 ∧ IsUnit u ∧ u ≠ ⟨1, 1⟩ ∧ u ≠ (⟨1, 1⟩ : GaussianInt) ^ 2 ∧
      HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {u}) := by
  intro u
  have hsub : Subsingleton (GaussianInt ⧸ Ideal.span {u}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    exact Ideal.span_singleton_eq_top.mpr isUnit_one
  exact ⟨by decide, isUnit_one, by decide, by decide, inferInstance⟩

end Papers.arxiv_2606_02975
