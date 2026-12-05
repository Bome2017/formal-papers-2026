module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials", arXiv:2606.28400 (v1),
   https://arxiv.org/abs/2606.28400, DOI: https://doi.org/10.1051/ita/2026017. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28400.MixedAdditionAndDerivatives

/-!
# Quadratic Convolutions and Weighted $M$-Integrals

Quadratic $M$-binomial convolution identities for order-$1$ Apostol-Mersenne-Bernoulli and
Apostol-Mersenne-Euler numbers, together with closed-form recurrences for weighted $M$-integrals
on $[0, 1]$.

## Main declarations

- `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_conv`: quadratic $M$-binomial
  convolution identity for $\mathbb{B}_{n,M}^{(1)}(\lambda)$ ($n \ge 1$).
- `Papers.arxiv_2606_28400.apostolMersenneEulerNumber_conv`: quadratic $M$-binomial
  convolution identity for $\mathbb{E}_{n,M}^{(1)}(\lambda)$ ($n \ge 0$).
- `Papers.arxiv_2606_28400.bernoulliWeightedIntegral`: weighted $M$-integral
  $I_{m,n}^{(\alpha)} = \int_0^1 x^n \mathbb{B}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$.
- `Papers.arxiv_2606_28400.eulerWeightedIntegral`: weighted $M$-integral
  $J_{m,n}^{(\alpha)} = \int_0^1 x^n \mathbb{E}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulli_weighted_integral`: closed-form formula for
  $I_{m,n}^{(\alpha)}$.
- `Papers.arxiv_2606_28400.apostolMersenneEuler_weighted_integral`: closed-form formula for
  $J_{m,n}^{(\alpha)}$.

## Source correspondence

- `main.tex` (`arXiv:2606.28400v1`), Section 3 (lines 389–586):
  Theorem 3.10 (lines 389–394), Theorem 3.11 (lines 433–438), Theorem 3.12
  (`thm:int-bernoulli-recurrence`), and Theorem 3.13 (`thm:int-euler-recurrence`).
- In Theorem 3.10 (`main.tex:390-394`), the hypothesis $n \ge 1$ (used in the proof's series index
  `main.tex:428`) was omitted from the statement; `apostolMersenneBernoulliNumber_conv` includes
  `1 ≤ n`.
- In Theorem 3.11 (`main.tex:434-438`), $\mathcal{D}^t(g(t)) = \sum_{n=0}^\infty e_{n+1}
  \frac{t^n}{M_n!}$ was mis-indexed as $\sum_{n=1}^\infty M_n e_{n-1} \frac{t^n}{M_n!}$ and then
  written with $M_{n+1} e_{n-1}$, yielding $2(2^n e_n + M_{n+1} e_{n-1})$ instead of the true
  right-hand side $2(2^n e_n + e_{n+1})$ formalized in `apostolMersenneEulerNumber_conv`.
-/

@[expose] public section

namespace Papers.arxiv_2606_28400

open Finset Polynomial PowerSeries QAnalogue

section Convolutions

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem rescale_C_eq (a c : K) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp

/-- Quadratic $M$-binomial convolution identity for order-$1$ Apostol-Mersenne-Bernoulli numbers
$b_n = \mathbb{B}_{n,M}^{(1)}(\lambda)$ ($n \ge 1$):
$\sum_{k=0}^n \binom{n}{k}_M 2^k b_k b_{n-k} =
-2\bigl(M_{n-1} b_n + 2^{n-2} M_n b_{n-1}\bigr)$. -/
theorem apostolMersenneBernoulliNumber_conv {n : ℕ} (hn : 1 ≤ n) (lam : K) :
    ∑ k ∈ range (n + 1),
      qBinom (2 : K) n k * (2 : K) ^ k *
        apostolMersenneBernoulliNumber k 1 lam *
        apostolMersenneBernoulliNumber (n - k) 1 lam =
      -2 * (qInt (2 : K) (n - 1) * apostolMersenneBernoulliNumber n 1 lam +
        (2 : K) ^ ((n : ℤ) - 2) * qInt (2 : K) n *
          apostolMersenneBernoulliNumber (n - 1) 1 lam) := by
  let f : PowerSeries K := apostolMersenneBernoulliBaseSeries 1 lam
  have hf_eq : f * (PowerSeries.C lam * mersenneExp 1 - 1) = PowerSeries.X :=
    apostolMersenneBernoulliBaseSeries_one_mul lam
  have hf_deriv : (PowerSeries.C lam * PowerSeries.rescale (2 : K) (mersenneExp 1) - 1) *
      mersenneDerivPS f + f * (PowerSeries.C lam * mersenneExp 1) = 1 := by
    have hd := congrArg mersenneDerivPS hf_eq
    have hdenom : mersenneDerivPS (PowerSeries.C lam * mersenneExp 1 - 1) =
        PowerSeries.C lam * mersenneExp 1 := by
      ext m
      cases m with
      | zero =>
        simp [coeff_mersenneDerivPS, coeff_mersenneExp]
      | succ m =>
        have hq : qInt (2 : K) (m + 2) ≠ 0 := qInt_two_ne_zero (by omega)
        simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, sub_zero, coeff_mersenneDerivPS,
          coeff_mersenneExp, one_pow, qFactorial_succ]
        field_simp [hq]
    rw [mersenneDerivPS_mul, map_sub, map_mul, rescale_C_eq, map_one, hdenom] at hd
    have hX : mersenneDerivPS (PowerSeries.X : PowerSeries K) = 1 := by
      ext m
      cases m with
      | zero => simp
      | succ m => simp [PowerSeries.coeff_X]
    rw [hX] at hd
    simpa [mul_assoc] using hd
  have hf2_eq : PowerSeries.rescale (2 : K) f *
      (PowerSeries.C lam * PowerSeries.rescale (2 : K) (mersenneExp 1) - 1) =
      PowerSeries.C (2 : K) * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : K)) hf_eq
    simp only [map_mul, map_sub, map_one, rescale_C_eq, PowerSeries.rescale_X] at h
    exact h
  have hf_lam : f * (PowerSeries.C lam * mersenneExp 1) = PowerSeries.X + f := by
    calc
      f * (PowerSeries.C lam * mersenneExp 1)
        = f * (PowerSeries.C lam * mersenneExp 1 - 1) + f := by ring
      _ = PowerSeries.X + f := by rw [hf_eq]
  have hquad : PowerSeries.rescale (2 : K) f * f =
      PowerSeries.rescale (2 : K) f - PowerSeries.X * PowerSeries.rescale (2 : K) f -
        PowerSeries.C (2 : K) * PowerSeries.X * mersenneDerivPS f := by
    have h := congrArg (PowerSeries.rescale (2 : K) f * ·) hf_deriv
    rw [mul_one, mul_add, ← mul_assoc, hf2_eq, hf_lam] at h
    calc
      PowerSeries.rescale (2 : K) f * f
        = PowerSeries.rescale (2 : K) f -
            (PowerSeries.C (2 : K) * PowerSeries.X * mersenneDerivPS f +
              PowerSeries.rescale (2 : K) f * (PowerSeries.X + f)) +
            PowerSeries.rescale (2 : K) f * f := by rw [h]; ring
      _ = PowerSeries.rescale (2 : K) f - PowerSeries.X * PowerSeries.rescale (2 : K) f -
            PowerSeries.C (2 : K) * PowerSeries.X * mersenneDerivPS f := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) (m + 1) * PowerSeries.coeff (m + 1) F) hquad
  have hleft : qFactorial (2 : K) (m + 1) *
      PowerSeries.coeff (m + 1) (PowerSeries.rescale (2 : K) f * f) =
      ∑ k ∈ range (m + 1 + 1),
        qBinom (2 : K) (m + 1) k * (2 : K) ^ k *
          apostolMersenneBernoulliNumber k 1 lam *
          apostolMersenneBernoulliNumber (m + 1 - k) 1 lam := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_rescale, coeff_apostolMersenneBernoulliBaseSeries,
      coeff_apostolMersenneBernoulliBaseSeries, qBinom_two_eq_div hkn]
    have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
    have hfnk : qFactorial (2 : K) (m + 1 - k) ≠ 0 := qFactorial_two_ne_zero (m + 1 - k)
    have hfn : qFactorial (2 : K) (m + 1) ≠ 0 := qFactorial_two_ne_zero (m + 1)
    field_simp [hfk, hfnk, hfn]
  have hright : qFactorial (2 : K) (m + 1) *
      PowerSeries.coeff (m + 1)
        (PowerSeries.rescale (2 : K) f - PowerSeries.X * PowerSeries.rescale (2 : K) f -
          PowerSeries.C (2 : K) * PowerSeries.X * mersenneDerivPS f) =
      -2 * (qInt (2 : K) m * apostolMersenneBernoulliNumber (m + 1) 1 lam +
        (2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2) * qInt (2 : K) (m + 1) *
          apostolMersenneBernoulliNumber m 1 lam) := by
    rw [map_sub, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, mul_assoc (PowerSeries.C (2 : K)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_mersenneDerivPS, coeff_apostolMersenneBernoulliBaseSeries,
      coeff_apostolMersenneBernoulliBaseSeries, qFactorial_succ]
    have hfm : qFactorial (2 : K) m ≠ 0 := qFactorial_two_ne_zero m
    have hqm : qInt (2 : K) (m + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos m)
    have hq_rel : (2 : K) ^ (m + 1) - 2 * qInt (2 : K) (m + 1) = -2 * qInt (2 : K) m := by
      have h1 : qInt (2 : K) (m + 1) = 2 ^ (m + 1) - 1 := by
        linear_combination qInt_mul_sub_one (2 : K) (m + 1)
      have h2 : qInt (2 : K) m = 2 ^ m - 1 := by
        linear_combination qInt_mul_sub_one (2 : K) m
      rw [h1, h2, pow_succ']
      ring
    have hzpow : (2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2) * 2 = (2 : K) ^ m := by
      have hexp : (((m + 1 : ℕ) : ℤ) - 2) + 1 = (m : ℤ) := by omega
      calc
        (2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2) * 2
          = (2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2 + 1) := (zpow_add_one₀ (by norm_num) _).symm
        _ = (2 : K) ^ (m : ℤ) := by rw [hexp]
        _ = (2 : K) ^ m := zpow_natCast (2 : K) m
    calc
      qFactorial (2 : K) m * qInt (2 : K) (m + 1) *
          ((2 : K) ^ (m + 1) *
              (apostolMersenneBernoulliNumber (m + 1) 1 lam /
                (qFactorial (2 : K) m * qInt (2 : K) (m + 1))) -
            (2 : K) ^ m * (apostolMersenneBernoulliNumber m 1 lam / qFactorial (2 : K) m) -
            2 * (qInt (2 : K) (m + 1) *
              (apostolMersenneBernoulliNumber (m + 1) 1 lam /
                (qFactorial (2 : K) m * qInt (2 : K) (m + 1)))))
        = ((2 : K) ^ (m + 1) - 2 * qInt (2 : K) (m + 1)) *
            apostolMersenneBernoulliNumber (m + 1) 1 lam -
            (2 : K) ^ m * qInt (2 : K) (m + 1) * apostolMersenneBernoulliNumber m 1 lam := by
            field_simp [hfm, hqm]
            ring
      _ = (-2 * qInt (2 : K) m) * apostolMersenneBernoulliNumber (m + 1) 1 lam -
            ((2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2) * 2) * qInt (2 : K) (m + 1) *
              apostolMersenneBernoulliNumber m 1 lam := by rw [hq_rel, hzpow]
      _ = -2 * (qInt (2 : K) m * apostolMersenneBernoulliNumber (m + 1) 1 lam +
            (2 : K) ^ (((m + 1 : ℕ) : ℤ) - 2) * qInt (2 : K) (m + 1) *
              apostolMersenneBernoulliNumber m 1 lam) := by ring
  rw [hleft, hright] at hcoeff
  simpa using hcoeff

/-- Quadratic $M$-binomial convolution identity for order-$1$ Apostol-Mersenne-Euler numbers
$e_n = \mathbb{E}_{n,M}^{(1)}(\lambda)$ (corrected from Theorem 3.11 of the source preprint by
replacing the mis-indexed $M_{n+1} e_{n-1}$ term with $e_{n+1}$):
$\sum_{k=0}^n \binom{n}{k}_M 2^k e_k e_{n-k} = 2\bigl(2^n e_n + e_{n+1}\bigr)$. -/
theorem apostolMersenneEulerNumber_conv (n : ℕ) {lam : K} (hlam : lam ≠ -1) :
    ∑ k ∈ range (n + 1),
      qBinom (2 : K) n k * (2 : K) ^ k *
        apostolMersenneEulerNumber k 1 lam *
        apostolMersenneEulerNumber (n - k) 1 lam =
      2 * ((2 : K) ^ n * apostolMersenneEulerNumber n 1 lam +
        apostolMersenneEulerNumber (n + 1) 1 lam) := by
  let g : PowerSeries K := apostolMersenneEulerBaseSeries 1 lam
  have hg_eq : g * (PowerSeries.C lam * mersenneExp 1 + 1) = PowerSeries.C 2 :=
    apostolMersenneEulerBaseSeries_one_mul hlam
  have hg_deriv : (PowerSeries.C lam * PowerSeries.rescale (2 : K) (mersenneExp 1) + 1) *
      mersenneDerivPS g + g * (PowerSeries.C lam * mersenneExp 1) = 0 := by
    have hd := congrArg mersenneDerivPS hg_eq
    have hdenom : mersenneDerivPS (PowerSeries.C lam * mersenneExp 1 + 1) =
        PowerSeries.C lam * mersenneExp 1 := by
      ext m
      cases m with
      | zero =>
        rw [coeff_mersenneDerivPS]
        simp [coeff_mersenneExp]
      | succ m =>
        have hq : qInt (2 : K) (m + 2) ≠ 0 := qInt_two_ne_zero (by omega)
        simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, add_zero, coeff_mersenneDerivPS,
          coeff_mersenneExp, one_pow, qFactorial_succ]
        field_simp [hq]
    have hC2 : mersenneDerivPS (PowerSeries.C (2 : K)) = 0 := mersenneDerivPS_C (2 : K)
    rw [mersenneDerivPS_mul, map_add, map_mul, rescale_C_eq, map_one, hdenom, hC2] at hd
    simpa [mul_assoc] using hd
  have hg2_eq : PowerSeries.rescale (2 : K) g *
      (PowerSeries.C lam * PowerSeries.rescale (2 : K) (mersenneExp 1) + 1) = PowerSeries.C 2 := by
    have h := congrArg (PowerSeries.rescale (2 : K)) hg_eq
    simp only [map_mul, map_add, map_one, rescale_C_eq] at h
    exact h
  have hg_lam : g * (PowerSeries.C lam * mersenneExp 1) = PowerSeries.C 2 - g := by
    calc
      g * (PowerSeries.C lam * mersenneExp 1)
        = g * (PowerSeries.C lam * mersenneExp 1 + 1) - g := by ring
      _ = PowerSeries.C 2 - g := by rw [hg_eq]
  have hquad : PowerSeries.rescale (2 : K) g * g =
      PowerSeries.C (2 : K) * (PowerSeries.rescale (2 : K) g + mersenneDerivPS g) := by
    have h := congrArg (PowerSeries.rescale (2 : K) g * ·) hg_deriv
    rw [mul_zero, mul_add, ← mul_assoc, hg2_eq, hg_lam] at h
    calc
      PowerSeries.rescale (2 : K) g * g
        = PowerSeries.C (2 : K) * (PowerSeries.rescale (2 : K) g + mersenneDerivPS g) -
            (PowerSeries.C 2 * mersenneDerivPS g +
              PowerSeries.rescale (2 : K) g * (PowerSeries.C 2 - g)) := by ring
      _ = PowerSeries.C (2 : K) * (PowerSeries.rescale (2 : K) g + mersenneDerivPS g) := by
            rw [h, sub_zero]
  have hcoeff := congrArg (fun F ↦ qFactorial (2 : K) n * PowerSeries.coeff n F) hquad
  have hleft : qFactorial (2 : K) n *
      PowerSeries.coeff n (PowerSeries.rescale (2 : K) g * g) =
      ∑ k ∈ range (n + 1),
        qBinom (2 : K) n k * (2 : K) ^ k *
          apostolMersenneEulerNumber k 1 lam *
          apostolMersenneEulerNumber (n - k) 1 lam := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_rescale, coeff_apostolMersenneEulerBaseSeries,
      coeff_apostolMersenneEulerBaseSeries, qBinom_two_eq_div hkn]
    have hfk : qFactorial (2 : K) k ≠ 0 := qFactorial_two_ne_zero k
    have hfnk : qFactorial (2 : K) (n - k) ≠ 0 := qFactorial_two_ne_zero (n - k)
    have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
    field_simp [hfk, hfnk, hfn]
  have hright : qFactorial (2 : K) n *
      PowerSeries.coeff n
        (PowerSeries.C (2 : K) * (PowerSeries.rescale (2 : K) g + mersenneDerivPS g)) =
      2 * ((2 : K) ^ n * apostolMersenneEulerNumber n 1 lam +
        apostolMersenneEulerNumber (n + 1) 1 lam) := by
    rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_rescale, coeff_mersenneDerivPS,
      coeff_apostolMersenneEulerBaseSeries, coeff_apostolMersenneEulerBaseSeries, qFactorial_succ]
    have hfn : qFactorial (2 : K) n ≠ 0 := qFactorial_two_ne_zero n
    have hqn : qInt (2 : K) (n + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n)
    field_simp [hfn, hqn]
  rw [hleft, hright] at hcoeff
  exact hcoeff

end Convolutions

section WeightedIntegrals

variable {K : Type*} [Field K]

/-- Weighted $M$-integral $I_{m,n}^{(\alpha)} = \int_0^1 x^n
\mathbb{B}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$. -/
noncomputable def bernoulliWeightedIntegral (m n : ℕ) (alpha : ℤ) (lam : K) : K :=
  mersenneIntegralPoly ((Polynomial.X : K[X]) ^ n * apostolMersenneBernoulliPoly m alpha lam) 0 1

theorem bernoulliWeightedIntegral_def (m n : ℕ) (alpha : ℤ) (lam : K) :
    bernoulliWeightedIntegral m n alpha lam =
      mersenneIntegralPoly
        ((Polynomial.X : K[X]) ^ n * apostolMersenneBernoulliPoly m alpha lam) 0 1 := rfl

/-- Weighted $M$-integral $J_{m,n}^{(\alpha)} = \int_0^1 x^n
\mathbb{E}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$. -/
noncomputable def eulerWeightedIntegral (m n : ℕ) (alpha : ℤ) (lam : K) : K :=
  mersenneIntegralPoly ((Polynomial.X : K[X]) ^ n * apostolMersenneEulerPoly m alpha lam) 0 1

theorem eulerWeightedIntegral_def (m n : ℕ) (alpha : ℤ) (lam : K) :
    eulerWeightedIntegral m n alpha lam =
      mersenneIntegralPoly
        ((Polynomial.X : K[X]) ^ n * apostolMersenneEulerPoly m alpha lam) 0 1 := rfl

private theorem integral_X_pow_mul_bernoulliPoly_comp_two (m n : ℕ) (alpha : ℤ) (lam : K) :
    mersenneIntegralPoly
        ((Polynomial.X : K[X]) ^ n *
          (apostolMersenneBernoulliPoly (m + 1) alpha lam).comp (2 • Polynomial.X)) 0 1 =
      ∑ k ∈ range (m + 2),
        qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
          ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n + m + 2 - k)) := by
  have hcomp : (Polynomial.X : K[X]) ^ n *
      (apostolMersenneBernoulliPoly (m + 1) alpha lam).comp (2 • Polynomial.X) =
      ∑ k ∈ range (m + 2),
        (qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
          (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k)) := by
    rw [apostolMersenneBernoulliPoly_def, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.smul_eq_C_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_pow,
      map_mul, map_pow, map_ofNat, pow_add]
    ring
  have hint_sum : ∀ s : Finset ℕ,
      mersenneIntegralPoly
          (∑ k ∈ s,
            (qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
              (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k))) 0 1 =
        ∑ k ∈ s,
          mersenneIntegralPoly
            ((qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
              (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k))) 0 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [mersenneIntegralPoly_def, mersenneAntiderivPoly_def]
    | insert a s ha ih =>
      simp [Finset.sum_insert ha, ih]
  rw [hcomp, hint_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : n + (m + 1 - k) + 1 = n + m + 2 - k := by omega
  rw [mersenneIntegralPoly_smul, mersenneIntegralPoly_X_pow_zero_one, hidx]
  ring

private theorem integral_X_pow_mul_eulerPoly_comp_two (m n : ℕ) (alpha : ℤ) (lam : K) :
    mersenneIntegralPoly
        ((Polynomial.X : K[X]) ^ n *
          (apostolMersenneEulerPoly (m + 1) alpha lam).comp (2 • Polynomial.X)) 0 1 =
      ∑ k ∈ range (m + 2),
        qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
          ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n + m + 2 - k)) := by
  have hcomp : (Polynomial.X : K[X]) ^ n *
      (apostolMersenneEulerPoly (m + 1) alpha lam).comp (2 • Polynomial.X) =
      ∑ k ∈ range (m + 2),
        (qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
          (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k)) := by
    rw [apostolMersenneEulerPoly_def, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.smul_eq_C_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_pow,
      map_mul, map_pow, map_ofNat, pow_add]
    ring
  have hint_sum : ∀ s : Finset ℕ,
      mersenneIntegralPoly
          (∑ k ∈ s,
            (qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
              (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k))) 0 1 =
        ∑ k ∈ s,
          mersenneIntegralPoly
            ((qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
              (2 : K) ^ (m + 1 - k)) • (Polynomial.X : K[X]) ^ (n + (m + 1 - k))) 0 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [mersenneIntegralPoly_def, mersenneAntiderivPoly_def]
    | insert a s ha ih =>
      simp [Finset.sum_insert ha, ih]
  rw [hcomp, hint_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : n + (m + 1 - k) + 1 = n + m + 2 - k := by omega
  rw [mersenneIntegralPoly_smul, mersenneIntegralPoly_X_pow_zero_one, hidx]
  ring

/-- Closed-form representation for the weighted $M$-integral of Apostol-Mersenne-Bernoulli
polynomials ($m, n \ge 1$, $\lambda \ne 0$, and $\lambda = 1 \lor 1 \le \alpha$):
$I_{m,n}^{(\alpha)} = \bigl(\frac{1}{\lambda} - 1\bigr)
\frac{\mathbb{B}_{m+1,M}^{(\alpha)}(\lambda)}{M_{m+1}} +
\frac{1}{\lambda}\mathbb{B}_{m,M}^{(\alpha-1)}(\lambda) -
\frac{M_n}{M_{m+1}}\sum_{k=0}^m \binom{m+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda)
\frac{2^{m+1-k}}{M_{n+m-k+1}}$. -/
theorem apostolMersenneBernoulli_weighted_integral [CharZero K] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {alpha : ℤ} {lam : K} (hlam0 : lam ≠ 0) (hadm : lam = 1 ∨ 1 ≤ alpha) :
    bernoulliWeightedIntegral m n alpha lam =
      (1 / lam - 1) *
          (apostolMersenneBernoulliNumber (m + 1) alpha lam / qInt (2 : K) (m + 1)) +
        (1 / lam) * apostolMersenneBernoulliNumber m (alpha - 1) lam -
        (qInt (2 : K) n / qInt (2 : K) (m + 1)) *
          ∑ k ∈ range (m + 1),
            qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
              ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n + m - k + 1)) := by
  have _ := hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hqm1 : qInt (2 : K) (m + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos m)
  have hqn1 : qInt (2 : K) (n' + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n')
  have hlower : (Polynomial.X : K[X]) ^ (n' + 1) * apostolMersenneBernoulliPoly m alpha lam =
      (qInt (2 : K) (m + 1))⁻¹ •
        ((Polynomial.X : K[X]) ^ (n' + 1) *
          mersenneDerivPoly (apostolMersenneBernoulliPoly (m + 1) alpha lam)) := by
    rw [apostolMersenneBernoulliPoly_mersenneDeriv, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hqm1, one_smul]
  rw [bernoulliWeightedIntegral_def, hlower, mersenneIntegralPoly_smul,
    mersenneIntegralPoly_mul_mersenneDerivPoly, mersenneDerivPoly_X_pow,
    smul_mul_assoc, mersenneIntegralPoly_smul]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, zero_pow (Nat.succ_ne_zero n'),
    zero_mul, one_mul, sub_zero, eval_apostolMersenneBernoulliPoly, Nat.succ_sub_one]
  rw [integral_X_pow_mul_bernoulliPoly_comp_two, Finset.sum_range_succ]
  simp only [qBinom_self, one_mul, Nat.sub_self, pow_zero,
    show n' + m + 2 - (m + 1) = n' + 1 by omega]
  have hval1 : apostolMersenneBernoulli (m + 1) alpha lam 1 =
      mersenneAddEval (apostolMersenneBernoulliPoly (m + 1) alpha lam) 0 1 := by
    rw [mersenneAddEval_zero_left, eval_apostolMersenneBernoulliPoly]
  have hdiff := apostolMersenneBernoulli_diff (Nat.succ_pos m) hadm (0 : K)
  rw [← hval1, apostolMersenneBernoulli_zero_x, apostolMersenneBernoulli_zero_x,
    Nat.succ_sub_one] at hdiff
  have hb1 : apostolMersenneBernoulli (m + 1) alpha lam 1 -
      apostolMersenneBernoulliNumber (m + 1) alpha lam =
      (1 / lam - 1) * apostolMersenneBernoulliNumber (m + 1) alpha lam +
        (1 / lam) * qInt (2 : K) (m + 1) * apostolMersenneBernoulliNumber m (alpha - 1) lam := by
    have h1 : apostolMersenneBernoulli (m + 1) alpha lam 1 * lam =
        apostolMersenneBernoulliNumber (m + 1) alpha lam +
          qInt (2 : K) (m + 1) * apostolMersenneBernoulliNumber m (alpha - 1) lam := by
      linear_combination hdiff
    have h2 : apostolMersenneBernoulli (m + 1) alpha lam 1 =
        (apostolMersenneBernoulliNumber (m + 1) alpha lam +
          qInt (2 : K) (m + 1) * apostolMersenneBernoulliNumber m (alpha - 1) lam) / lam :=
      eq_div_of_mul_eq hlam0 h1
    rw [h2]
    field_simp [hlam0]
    ring
  have hsum_idx : ∑ k ∈ range (m + 1),
      qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
        ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + m + 2 - k)) =
      ∑ k ∈ range (m + 1),
        qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
          ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 2
    have hidx : n' + m + 2 - k = n' + 1 + m - k + 1 := by omega
    rw [hidx]
  rw [hsum_idx]
  calc
    (qInt (2 : K) (m + 1))⁻¹ *
        (apostolMersenneBernoulli (m + 1) alpha lam 1 -
          qInt (2 : K) (n' + 1) *
            ((∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) +
              apostolMersenneBernoulliNumber (m + 1) alpha lam *
                (1 / qInt (2 : K) (n' + 1))))
      = (qInt (2 : K) (m + 1))⁻¹ *
          ((apostolMersenneBernoulli (m + 1) alpha lam 1 -
            apostolMersenneBernoulliNumber (m + 1) alpha lam) -
            qInt (2 : K) (n' + 1) *
              ∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) := by
          field_simp [hqn1]
          ring
    _ = (qInt (2 : K) (m + 1))⁻¹ *
          (((1 / lam - 1) * apostolMersenneBernoulliNumber (m + 1) alpha lam +
            (1 / lam) * qInt (2 : K) (m + 1) * apostolMersenneBernoulliNumber m (alpha - 1) lam) -
            qInt (2 : K) (n' + 1) *
              ∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) := by rw [hb1]
    _ = (1 / lam - 1) *
          (apostolMersenneBernoulliNumber (m + 1) alpha lam / qInt (2 : K) (m + 1)) +
        (1 / lam) * apostolMersenneBernoulliNumber m (alpha - 1) lam -
        (qInt (2 : K) (n' + 1) / qInt (2 : K) (m + 1)) *
          ∑ k ∈ range (m + 1),
            qBinom (2 : K) (m + 1) k * apostolMersenneBernoulliNumber k alpha lam *
              ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1)) := by
          field_simp [hqm1]

/-- Closed-form representation for the weighted $M$-integral of Apostol-Mersenne-Euler
polynomials ($m, n \ge 1$, $\lambda \ne 0$, and $\lambda \ne -1$):
$J_{m,n}^{(\alpha)} = -\bigl(\frac{1}{\lambda} + 1\bigr)
\frac{\mathbb{E}_{m+1,M}^{(\alpha)}(\lambda)}{M_{m+1}} +
\frac{2}{\lambda}\frac{\mathbb{E}_{m+1,M}^{(\alpha-1)}(\lambda)}{M_{m+1}} -
\frac{M_n}{M_{m+1}}\sum_{k=0}^m \binom{m+1}{k}_M \mathbb{E}_{k,M}^{(\alpha)}(\lambda)
\frac{2^{m+1-k}}{M_{n+m-k+1}}$. -/
theorem apostolMersenneEuler_weighted_integral [CharZero K] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (alpha : ℤ) {lam : K} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ -1) :
    eulerWeightedIntegral m n alpha lam =
      -(1 / lam + 1) *
          (apostolMersenneEulerNumber (m + 1) alpha lam / qInt (2 : K) (m + 1)) +
        (2 / lam) *
          (apostolMersenneEulerNumber (m + 1) (alpha - 1) lam / qInt (2 : K) (m + 1)) -
        (qInt (2 : K) n / qInt (2 : K) (m + 1)) *
          ∑ k ∈ range (m + 1),
            qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
              ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n + m - k + 1)) := by
  have _ := hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hqm1 : qInt (2 : K) (m + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos m)
  have hqn1 : qInt (2 : K) (n' + 1) ≠ 0 := qInt_two_ne_zero (Nat.succ_pos n')
  have hlower : (Polynomial.X : K[X]) ^ (n' + 1) * apostolMersenneEulerPoly m alpha lam =
      (qInt (2 : K) (m + 1))⁻¹ •
        ((Polynomial.X : K[X]) ^ (n' + 1) *
          mersenneDerivPoly (apostolMersenneEulerPoly (m + 1) alpha lam)) := by
    rw [apostolMersenneEulerPoly_mersenneDeriv, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hqm1, one_smul]
  rw [eulerWeightedIntegral_def, hlower, mersenneIntegralPoly_smul,
    mersenneIntegralPoly_mul_mersenneDerivPoly, mersenneDerivPoly_X_pow]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, zero_pow (Nat.succ_ne_zero n'),
    zero_mul, one_mul, sub_zero, eval_apostolMersenneEulerPoly, Nat.succ_sub_one]
  have hpull : mersenneIntegralPoly
      ((qInt (2 : K) (n' + 1) • (Polynomial.X : K[X]) ^ n') *
        (apostolMersenneEulerPoly (m + 1) alpha lam).comp (2 • Polynomial.X)) 0 1 =
      qInt (2 : K) (n' + 1) * mersenneIntegralPoly
        ((Polynomial.X : K[X]) ^ n' *
          (apostolMersenneEulerPoly (m + 1) alpha lam).comp (2 • Polynomial.X)) 0 1 := by
    rw [smul_mul_assoc, mersenneIntegralPoly_smul]
  rw [hpull, integral_X_pow_mul_eulerPoly_comp_two, Finset.sum_range_succ]
  simp only [qBinom_self, one_mul, Nat.sub_self, pow_zero,
    show n' + m + 2 - (m + 1) = n' + 1 by omega]
  have hval1 : apostolMersenneEuler (m + 1) alpha lam 1 =
      mersenneAddEval (apostolMersenneEulerPoly (m + 1) alpha lam) 0 1 := by
    rw [mersenneAddEval_zero_left, eval_apostolMersenneEulerPoly]
  have hdiff := apostolMersenneEuler_diff (m + 1) alpha hlam1 (0 : K)
  rw [← hval1, apostolMersenneEuler_zero_x, apostolMersenneEuler_zero_x] at hdiff
  have he1 : apostolMersenneEuler (m + 1) alpha lam 1 -
      apostolMersenneEulerNumber (m + 1) alpha lam =
      -(1 / lam + 1) * apostolMersenneEulerNumber (m + 1) alpha lam +
        (2 / lam) * apostolMersenneEulerNumber (m + 1) (alpha - 1) lam := by
    have h1 : apostolMersenneEuler (m + 1) alpha lam 1 * lam =
        2 * apostolMersenneEulerNumber (m + 1) (alpha - 1) lam -
          apostolMersenneEulerNumber (m + 1) alpha lam := by
      linear_combination hdiff
    have h2 : apostolMersenneEuler (m + 1) alpha lam 1 =
        (2 * apostolMersenneEulerNumber (m + 1) (alpha - 1) lam -
          apostolMersenneEulerNumber (m + 1) alpha lam) / lam :=
      eq_div_of_mul_eq hlam0 h1
    rw [h2]
    field_simp [hlam0]
    ring
  have hsum_idx : ∑ k ∈ range (m + 1),
      qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
        ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + m + 2 - k)) =
      ∑ k ∈ range (m + 1),
        qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
          ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 2
    have hidx : n' + m + 2 - k = n' + 1 + m - k + 1 := by omega
    rw [hidx]
  rw [hsum_idx]
  calc
    (qInt (2 : K) (m + 1))⁻¹ *
        (apostolMersenneEuler (m + 1) alpha lam 1 -
          qInt (2 : K) (n' + 1) *
            ((∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) +
              apostolMersenneEulerNumber (m + 1) alpha lam *
                (1 / qInt (2 : K) (n' + 1))))
      = (qInt (2 : K) (m + 1))⁻¹ *
          ((apostolMersenneEuler (m + 1) alpha lam 1 -
            apostolMersenneEulerNumber (m + 1) alpha lam) -
            qInt (2 : K) (n' + 1) *
              ∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) := by
          field_simp [hqn1]
          ring
    _ = (qInt (2 : K) (m + 1))⁻¹ *
          ((-(1 / lam + 1) * apostolMersenneEulerNumber (m + 1) alpha lam +
            (2 / lam) * apostolMersenneEulerNumber (m + 1) (alpha - 1) lam) -
            qInt (2 : K) (n' + 1) *
              ∑ k ∈ range (m + 1),
                qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
                  ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1))) := by rw [he1]
    _ = -(1 / lam + 1) *
          (apostolMersenneEulerNumber (m + 1) alpha lam / qInt (2 : K) (m + 1)) +
        (2 / lam) *
          (apostolMersenneEulerNumber (m + 1) (alpha - 1) lam / qInt (2 : K) (m + 1)) -
        (qInt (2 : K) (n' + 1) / qInt (2 : K) (m + 1)) *
          ∑ k ∈ range (m + 1),
            qBinom (2 : K) (m + 1) k * apostolMersenneEulerNumber k alpha lam *
              ((2 : K) ^ (m + 1 - k) / qInt (2 : K) (n' + 1 + m - k + 1)) := by
          field_simp [hqm1]

end WeightedIntegrals

end Papers.arxiv_2606_28400
