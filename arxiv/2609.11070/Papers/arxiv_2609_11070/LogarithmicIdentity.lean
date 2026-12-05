module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2609_11070.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Logarithmic Identity and Dyadic Cutoff

Phase-independent logarithmic decomposition of exponential sums with multiplicative coefficients
in the Montgomery–Vaughan class $\mathcal{F}_A$ and dyadic power-of-two cutoff API under standard
Lean axioms for Nicolas Robles, *Effective estimates for exponential sums with multiplicative
coefficients* (`arXiv:2609.11070`):

- Partial-summation comparison of $(\log N) S_f(N, \alpha)$ with the $\log n$-weighted exponential
  sum, prime-power factorization splitting into exact prime powers $p^j \parallel n$, cancellation
  of the $j = 1$ linear prime contribution via $f(1) = 1$, and prime-power error control via
  Cauchy–Schwarz against $\sum_{n \ge 1} |f(n)|^2 / n^{4/3}$ without pointwise bounds on
  $f(p^j)$ for $j \ge 2$ (`exists_log_mul_multExpSum_sub_prime_sum_le`).
- The least power of two not smaller than a real threshold $X$, realized as
  `leastDyadicGe X = 2 ^ Nat.clog 2 ⌈X⌉₊`, together with its order and minimality properties.

## Main declarations

- `Papers.«arxiv-2609.11070».exists_log_mul_multExpSum_sub_prime_sum_le`
- `Papers.«arxiv-2609.11070».leastDyadicGe`,
  `Papers.«arxiv-2609.11070».leastDyadicGe_def`,
  `Papers.«arxiv-2609.11070».exists_pow_two_eq_leastDyadicGe`,
  `Papers.«arxiv-2609.11070».one_le_leastDyadicGe`,
  `Papers.«arxiv-2609.11070».le_leastDyadicGe`,
  `Papers.«arxiv-2609.11070».leastDyadicGe_lt_two_mul`,
  `Papers.«arxiv-2609.11070».isLeast_dyadic_leastDyadicGe`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{sec:small}`, `\label{lem:log}`, `\label{eq:log-identity}`,
  `\label{eq:prime-power-error}`: `exists_log_mul_multExpSum_sub_prime_sum_le`.
- `\label{eq:polynomial-cutoff}`: `leastDyadicGe`, `leastDyadicGe_def`,
  `exists_pow_two_eq_leastDyadicGe`, `one_le_leastDyadicGe`, `le_leastDyadicGe`,
  `leastDyadicGe_lt_two_mul`, `isLeast_dyadic_leastDyadicGe`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Step 1: Partial summation for the $\log(N / n)$ weight -/

private lemma abel_sum_Icc_one (a w : ℕ → ℝ) :
    ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, a n * w n =
        (∑ j ∈ Finset.Icc 1 M, a j) * w M +
          ∑ n ∈ Finset.Ico 1 M, (∑ j ∈ Finset.Icc 1 n, a j) * (w n - w (n + 1)) := by
  refine Nat.le_induction (by simp) fun M _ ih ↦ ?_
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hIco,
    Finset.sum_insert (by simp), ih]
  ring

private lemma sum_norm_mul_log_div_le {A : ℝ} {f : ℕ → ℂ} (hf : IsMontgomeryVaughanClass A f)
    {N : ℝ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖f n‖ * Real.log (N / (n : ℝ)) ≤ A * (N - 1) := by
  set M : ℕ := ⌊N⌋₊
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hA0 : 0 ≤ A := hf.pos.le
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hN
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hMN : (M : ℝ) ≤ N := Nat.floor_le hN0.le
  let w : ℕ → ℝ := fun n ↦ Real.log (N / (n : ℝ))
  have hw_diff : ∀ n : ℕ, 1 ≤ n →
      w n - w (n + 1) = Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [w]
    rw [Real.log_div hN0.ne' hn0, Real.log_div hN0.ne' hn10, Real.log_div hn10 hn0]
    ring
  have hw_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n - w (n + 1) := fun n hn ↦ by
    rw [hw_diff n hn]
    exact Real.log_nonneg
      ((one_le_div (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast Nat.le_succ n))
  have hw_le : ∀ n : ℕ, 1 ≤ n → w n - w (n + 1) ≤ 1 / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hw_diff n hn]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    push_cast
    rw [add_div, div_self hn_pos.ne', add_sub_cancel_left]
  have hwM_nonneg : 0 ≤ w M := Real.log_nonneg ((one_le_div hM_pos).mpr hMN)
  have hwM_le : w M ≤ (N - (M : ℝ)) / (M : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hN0 hM_pos)).trans ?_
    rw [sub_div, div_self hM_pos.ne']
  have hsum_f : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 1 m, ‖f j‖ ≤ A * (m : ℝ) := fun m hm ↦ by
    simpa [Nat.floor_natCast] using hf.sum_norm_le (x := (m : ℝ)) (by exact_mod_cast hm)
  have htop : (∑ j ∈ Finset.Icc 1 M, ‖f j‖) * w M ≤ A * (N - (M : ℝ)) := by
    calc (∑ j ∈ Finset.Icc 1 M, ‖f j‖) * w M
        ≤ (A * (M : ℝ)) * ((N - (M : ℝ)) / (M : ℝ)) :=
          mul_le_mul (hsum_f M hM1) hwM_le hwM_nonneg (by positivity)
      _ = A * (N - (M : ℝ)) := by field_simp [hM_pos.ne']
  have hmid : ∑ n ∈ Finset.Ico 1 M, (∑ j ∈ Finset.Icc 1 n, ‖f j‖) * (w n - w (n + 1)) ≤
      A * ((M : ℝ) - 1) := by
    calc ∑ n ∈ Finset.Ico 1 M, (∑ j ∈ Finset.Icc 1 n, ‖f j‖) * (w n - w (n + 1))
        ≤ ∑ _n ∈ Finset.Ico 1 M, A := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          calc (∑ j ∈ Finset.Icc 1 n, ‖f j‖) * (w n - w (n + 1))
              ≤ (A * (n : ℝ)) * (1 / (n : ℝ)) :=
                mul_le_mul (hsum_f n hn1) (hw_le n hn1) (hw_nonneg n hn1) (by positivity)
            _ = A := by field_simp [hn_pos.ne']
      _ = A * ((M : ℝ) - 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hM1, Nat.cast_one,
            mul_comm]
  rw [abel_sum_Icc_one (fun n ↦ ‖f n‖) w M hM1]
  linarith

private lemma norm_log_mul_multExpSum_sub_weighted_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖(Real.log N : ℂ) * multExpSum f N α -
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      A * N := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hA0 : 0 ≤ A := hf.pos.le
  have hdiff : (Real.log N : ℂ) * multExpSum f N α -
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        f n * (Real.log (N / (n : ℝ)) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) := by
    rw [multExpSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [Real.log_div hN0.ne' hn0]
    push_cast
    ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        ‖f n * (Real.log (N / (n : ℝ)) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖f n‖ * Real.log (N / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnN : (n : ℝ) ≤ N := (Nat.cast_le.mpr hnM).trans (Nat.floor_le hN0.le)
    have hlog_nn : 0 ≤ Real.log (N / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr hnN)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      CircleMethod.norm_stdExp, mul_one]
  rw [hterm]
  exact (sum_norm_mul_log_div_le hf hN).trans (by linarith)

/-! ### Steps 2 & 3: Prime-power decomposition and $j = 1$ cancellation -/

private lemma log_natCast_eq_sum_primes {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    Real.log (n : ℝ) =
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
  have hlog : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [hprod]
    rw [Real.log_prod fun p hp ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      exact (pow_pos hp_pos _).ne']
    refine Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)
  rw [hlog]
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hp_not ↦ ?_)
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ M := (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnM
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime⟩
  · have hfp0 : n.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_not
    simp [hfp0]

private lemma mul_le_floor_iff_le_floor_div {N : ℝ} (hN : 0 ≤ N) {q m : ℕ} (hq : 1 ≤ q) :
    q * m ≤ ⌊N⌋₊ ↔ m ≤ ⌊N / (q : ℝ)⌋₊ := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Nat.le_floor_iff hN, Nat.le_floor_iff (div_nonneg hN hq_pos.le), le_div_iff₀ hq_pos,
    mul_comm, Nat.cast_mul]

private noncomputable def coprimeRange (N : ℝ) (p j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊N / (p : ℝ) ^ j⌋₊).filter (fun m ↦ ¬ p ∣ m)

private lemma factorization_pow_mul_of_not_dvd {p j m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m)
    (hm_ndvd : ¬ p ∣ m) : (p ^ j * m).factorization p = j := by
  have hpj0 : p ^ j ≠ 0 := (Nat.pow_pos hp.pos).ne'
  have hm0 : m ≠ 0 := by omega
  rw [Nat.factorization_mul hpj0 hm0, Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hm_ndvd, add_zero]

private lemma sum_factorization_mul_exp_eq {f : ℕ → ℂ} (hf : IsMultiplicativeOnPos f)
    {N : ℝ} (hN : 0 ≤ N) (α : ℝ) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        (n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ j ∈ Finset.Icc 1 ⌊N⌋₊, ∑ m ∈ coprimeRange N p j,
        (j : ℂ) * f (p ^ j) * f m * CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α) := by
  have hflt : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        (n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n ↦ 1 ≤ n.factorization p),
        (n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn_not ↦ ?_).symm
    have h0 : n.factorization p = 0 := by
      simp only [Finset.mem_filter, hn, true_and, not_le] at hn_not
      omega
    simp [h0]
  rw [hflt, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun n ↦ (⟨n.factorization p, ordCompl[p] n⟩ : Σ _ : ℕ, ℕ))
    (fun x ↦ p ^ x.1 * x.2)
    (fun n hn ↦ ?_) (fun x hx ↦ ?_) (fun n _ ↦ ?_) (fun x hx ↦ ?_) (fun n hn ↦ ?_)
  · obtain ⟨hn_Icc, hfp1⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn_Icc
    have hn0 : n ≠ 0 := by omega
    have hj_lt : n.factorization p < n := Nat.factorization_lt p hn0
    have hprod : p ^ n.factorization p * ordCompl[p] n = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm_le : ordCompl[p] n ≤ ⌊N / (p : ℝ) ^ n.factorization p⌋₊ := by
      have h1 := (mul_le_floor_iff_le_floor_div hN
        (Nat.one_le_pow _ _ hp.pos) (m := ordCompl[p] n)).mp (hprod.le.trans hnM)
      rwa [Nat.cast_pow] at h1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hfp1, hj_lt.le.trans hnM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p hn0, hm_le⟩,
        Nat.not_dvd_ordCompl hp hn0⟩⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hx1
    obtain ⟨hm_Icc, hm_ndvd⟩ := Finset.mem_filter.mp hx2
    obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm_Icc
    have hm_le' : x.2 ≤ ⌊N / ((p ^ x.1 : ℕ) : ℝ)⌋₊ := by rwa [Nat.cast_pow]
    have hmul_le : p ^ x.1 * x.2 ≤ ⌊N⌋₊ :=
      (mul_le_floor_iff_le_floor_div hN (Nat.one_le_pow _ _ hp.pos)).mpr hm_le'
    have hmul1 : 1 ≤ p ^ x.1 * x.2 := Nat.mul_pos (Nat.pow_pos hp.pos) hm1
    have hfp : (p ^ x.1 * x.2).factorization p = x.1 :=
      factorization_pow_mul_of_not_dvd hp hm1 hm_ndvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmul1, hmul_le⟩, by omega⟩
  · exact Nat.ordProj_mul_ordCompl_eq_self n p
  · obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hm_Icc, hm_ndvd⟩ := Finset.mem_filter.mp hx2
    have hm1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hm_Icc).1
    rcases x with ⟨j, m⟩
    dsimp only
    exact Sigma.ext (factorization_pow_mul_of_not_dvd hp hm1 hm_ndvd)
      (heq_of_eq (Nat.ordCompl_pow_mul_of_not_dvd j hp hm_ndvd))
  · obtain ⟨hn_Icc, _⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn_Icc).1; omega
    have hprod : p ^ n.factorization p * ordCompl[p] n = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm_ndvd : ¬ p ∣ ordCompl[p] n := Nat.not_dvd_ordCompl hp hn0
    have hcop : (p ^ n.factorization p).Coprime (ordCompl[p] n) :=
      (hp.coprime_iff_not_dvd.mpr hm_ndvd).pow_left _
    have hfn : f n = f (p ^ n.factorization p) * f (ordCompl[p] n) := by
      conv_lhs => rw [← hprod]
      exact hf.map_mul_of_coprime (Nat.one_le_pow _ _ hp.pos) (Nat.ordCompl_pos p hn0) hcop
    dsimp only
    rw [hfn, hprod]
    ring

private lemma prime_mul_multExpSum_eq {f : ℕ → ℂ} (hf : IsMultiplicativeOnPos f)
    {N : ℝ} (hN : 0 ≤ N) (α : ℝ) {p : ℕ} (hp : p.Prime) :
    f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) =
      ∑ j ∈ Finset.Icc 1 ⌊N⌋₊, ∑ m ∈ coprimeRange N p j,
        f p * f (p ^ (j - 1)) * f m * CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α) := by
  rw [multExpSum_def, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun k ↦ (⟨k.factorization p + 1, ordCompl[p] k⟩ : Σ _ : ℕ, ℕ))
    (fun x ↦ p ^ (x.1 - 1) * x.2)
    (fun k hk ↦ ?_) (fun x hx ↦ ?_) (fun k _ ↦ ?_) (fun x hx ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := by omega
    have hpk_le : p * k ≤ ⌊N⌋₊ := (mul_le_floor_iff_le_floor_div hN hp.one_le).mpr hk_hi
    have hpk0 : p * k ≠ 0 := Nat.mul_ne_zero hp.ne_zero hk0
    have hfp_pk : (p * k).factorization p = k.factorization p + 1 := by
      rw [Nat.factorization_mul hp.ne_zero hk0, Finsupp.add_apply, hp.factorization_self,
        add_comm]
    have hj_le : k.factorization p + 1 ≤ ⌊N⌋₊ := by
      have hlt := Nat.factorization_lt p hpk0
      omega
    have hprod_pk : p ^ (k.factorization p + 1) * ordCompl[p] k = p * k := by
      rw [pow_succ', mul_assoc, Nat.ordProj_mul_ordCompl_eq_self k p]
    have hm_le : ordCompl[p] k ≤ ⌊N / (p : ℝ) ^ (k.factorization p + 1)⌋₊ := by
      have h1 := (mul_le_floor_iff_le_floor_div hN
        (Nat.one_le_pow _ _ hp.pos) (m := ordCompl[p] k)).mp (hprod_pk.le.trans hpk_le)
      rwa [Nat.cast_pow] at h1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, hj_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p hk0, hm_le⟩,
        Nat.not_dvd_ordCompl hp hk0⟩⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hx1
    obtain ⟨hm_Icc, _⟩ := Finset.mem_filter.mp hx2
    obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm_Icc
    have hm_le' : x.2 ≤ ⌊N / ((p ^ x.1 : ℕ) : ℝ)⌋₊ := by rwa [Nat.cast_pow]
    have hmul_le : p ^ x.1 * x.2 ≤ ⌊N⌋₊ :=
      (mul_le_floor_iff_le_floor_div hN (Nat.one_le_pow _ _ hp.pos)).mpr hm_le'
    have hpk_eq : p * (p ^ (x.1 - 1) * x.2) = p ^ x.1 * x.2 := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
    have hk_hi : p ^ (x.1 - 1) * x.2 ≤ ⌊N / (p : ℝ)⌋₊ :=
      (mul_le_floor_iff_le_floor_div hN hp.one_le).mp (hpk_eq.le.trans hmul_le)
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hm1, hk_hi⟩
  · exact Nat.ordProj_mul_ordCompl_eq_self k p
  · obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    have hj1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hx1).1
    obtain ⟨hm_Icc, hm_ndvd⟩ := Finset.mem_filter.mp hx2
    have hm1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hm_Icc).1
    rcases x with ⟨j, m⟩
    dsimp only at hj1 hm1 hm_ndvd ⊢
    have hfp : (p ^ (j - 1) * m).factorization p + 1 = j := by
      rw [factorization_pow_mul_of_not_dvd hp hm1 hm_ndvd, Nat.sub_add_cancel hj1]
    exact Sigma.ext hfp (heq_of_eq (Nat.ordCompl_pow_mul_of_not_dvd (j - 1) hp hm_ndvd))
  · have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hprod : p ^ k.factorization p * ordCompl[p] k = k := Nat.ordProj_mul_ordCompl_eq_self k p
    have hm_ndvd : ¬ p ∣ ordCompl[p] k := Nat.not_dvd_ordCompl hp hk0
    have hcop : (p ^ k.factorization p).Coprime (ordCompl[p] k) :=
      (hp.coprime_iff_not_dvd.mpr hm_ndvd).pow_left _
    have hfk : f k = f (p ^ k.factorization p) * f (ordCompl[p] k) := by
      conv_lhs => rw [← hprod]
      exact hf.map_mul_of_coprime (Nat.one_le_pow _ _ hp.pos) (Nat.ordCompl_pos p hk0) hcop
    have hphase : (k : ℝ) * ((p : ℝ) * α) =
        (((p ^ (k.factorization p + 1) * ordCompl[p] k : ℕ) : ℝ)) * α := by
      rw [pow_succ', mul_assoc, hprod, Nat.cast_mul]
      ring
    dsimp only
    rw [Nat.add_sub_cancel, hfk, hphase]
    ring

private lemma norm_weighted_sub_prime_sum_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)) -
        ∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime,
          f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
      A * N * ∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime, ∑ j ∈ Finset.Icc 2 ⌊N⌋₊,
        (Real.log (p : ℝ) / (p : ℝ) ^ j) * ((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖) := by
  set M : ℕ := ⌊N⌋₊
  set P_N : Finset ℕ := (Finset.Icc 1 M).filter Nat.Prime
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hN
  have hA0 : 0 ≤ A := hf.pos.le
  have hswap : ∑ n ∈ Finset.Icc 1 M,
        f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ p ∈ P_N, (∑ n ∈ Finset.Icc 1 M,
        (n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α)) *
          (Real.log (p : ℝ) : ℂ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M,
          f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
        ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ P_N,
          ((n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α)) *
            (Real.log (p : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
      rw [log_natCast_eq_sum_primes hn1 hnM]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp_mem ↦ ?_
  have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have hp_diff : (∑ n ∈ Finset.Icc 1 M,
          (n.factorization p : ℂ) * f n * CircleMethod.stdExp ((n : ℝ) * α)) *
            (Real.log (p : ℝ) : ℂ) -
        f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ) =
      (∑ j ∈ Finset.Icc 2 M, ∑ m ∈ coprimeRange N p j,
        ((j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))) * f m *
          CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α)) * (Real.log (p : ℝ) : ℂ) := by
    rw [← sub_mul, sum_factorization_mul_exp_eq hf.multiplicative hN0 α hp,
      prime_mul_multExpSum_eq hf.multiplicative hN0 α hp, ← Finset.sum_sub_distrib]
    congr 1
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hj1_zero : (∑ m ∈ coprimeRange N p 1,
          ((1 : ℕ) : ℂ) * f (p ^ 1) * f m * CircleMethod.stdExp (((p ^ 1 * m : ℕ) : ℝ) * α)) -
        ∑ m ∈ coprimeRange N p 1,
          f p * f (p ^ (1 - 1)) * f m * CircleMethod.stdExp (((p ^ 1 * m : ℕ) : ℝ) * α) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [hf.multiplicative.map_one]
    rw [hj1_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hp_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hlogp_nn).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpj_pos : 0 < (p : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr hp.pos) j
  have hsum_m : ∑ m ∈ coprimeRange N p j, ‖f m‖ ≤ A * (N / (p : ℝ) ^ j) := by
    have hsub : ∑ m ∈ coprimeRange N p j, ‖f m‖ ≤
        ∑ m ∈ Finset.Icc 1 ⌊N / (p : ℝ) ^ j⌋₊, ‖f m‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ norm_nonneg _)
    rcases lt_or_ge (N / (p : ℝ) ^ j) 1 with hlt | hge
    · rw [Nat.floor_eq_zero.mpr hlt] at hsub
      simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty] at hsub
      exact hsub.trans (mul_nonneg hA0 (div_nonneg hN0 hpj_pos.le))
    · exact hsub.trans (hf.sum_norm_le hge)
  have hcoef : ‖(j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))‖ ≤
      (j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖ := by
    calc ‖(j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))‖
        ≤ ‖(j : ℂ) * f (p ^ j)‖ + ‖f p * f (p ^ (j - 1))‖ := norm_sub_le _ _
      _ = (j : ℝ) * ‖f (p ^ j)‖ + ‖f p‖ * ‖f (p ^ (j - 1))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ ≤ (j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right (hf.norm_prime_le hp) (norm_nonneg _)) _
  have hinner : ‖∑ m ∈ coprimeRange N p j,
        ((j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))) * f m *
          CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α)‖ ≤
      ((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖) * (A * (N / (p : ℝ) ^ j)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∑ m ∈ coprimeRange N p j,
          ‖((j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))) * f m *
            CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α)‖ =
        ‖(j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))‖ * ∑ m ∈ coprimeRange N p j, ‖f m‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one]
    rw [hterm]
    exact mul_le_mul hcoef hsum_m (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  calc ‖∑ m ∈ coprimeRange N p j,
          ((j : ℂ) * f (p ^ j) - f p * f (p ^ (j - 1))) * f m *
            CircleMethod.stdExp (((p ^ j * m : ℕ) : ℝ) * α)‖ * Real.log (p : ℝ)
      ≤ (((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖) * (A * (N / (p : ℝ) ^ j))) *
          Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hinner hlogp_nn
    _ = A * N * ((Real.log (p : ℝ) / (p : ℝ) ^ j) *
          ((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖)) := by ring

/-! ### Step 4: Cauchy–Schwarz and prime-power series bounds -/

private lemma sum_range_sq_add_two_mul_two_thirds_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ k ≤ 66 := by
  have heq : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ k =
      66 - (3 * (K : ℝ) ^ 2 + 24 * (K : ℝ) + 66) * (2 / 3 : ℝ) ^ K := by
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  have hrem : 0 ≤ (3 * (K : ℝ) ^ 2 + 24 * (K : ℝ) + 66) * (2 / 3 : ℝ) ^ K := by positivity
  linarith

private lemma sum_Icc_sq_div_rpow_two_thirds_le {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ j ∈ Finset.Icc 2 M, (j : ℝ) ^ 2 / (p : ℝ) ^ (2 * (j : ℝ) / 3) ≤
      66 / (p : ℝ) ^ ((4 : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rcases lt_or_ge M 2 with hM2 | hM2
  · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty_of_lt hM2
    rw [hemp, Finset.sum_empty]
    positivity
  · have hp_rpow : (3 / 2 : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hsq : (27 / 8 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by nlinarith
      have hr := Real.rpow_le_rpow (by positivity) hsq (by positivity : (0 : ℝ) ≤ 1 / 3)
      have hlhs : (27 / 8 : ℝ) ^ ((1 : ℝ) / 3) = 3 / 2 := by
        rw [show (27 / 8 : ℝ) = (3 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hrhs : ((p : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) = (p : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      rwa [hlhs, hrhs] at hr
    have hinv_le : ((p : ℝ) ^ ((2 : ℝ) / 3))⁻¹ ≤ 2 / 3 := by
      have h := inv_anti₀ (by positivity : (0 : ℝ) < 3 / 2) hp_rpow
      norm_num at h ⊢
      exact h
    have hbij : ∑ j ∈ Finset.Icc 2 M, (j : ℝ) ^ 2 / (p : ℝ) ^ (2 * (j : ℝ) / 3) =
        ∑ k ∈ Finset.range (M - 1),
          (((k : ℝ) + 2) ^ 2 * (((p : ℝ) ^ ((2 : ℝ) / 3))⁻¹) ^ k) /
            (p : ℝ) ^ ((4 : ℝ) / 3) := by
      refine Finset.sum_nbij' (· - 2) (· + 2)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun _ _ ↦ by omega)
        (fun j hj ↦ ?_)
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjcast : (j : ℝ) = ((j - 2 : ℕ) : ℝ) + 2 := by
        rw [Nat.cast_sub hj2]; norm_num
      have hexp : (p : ℝ) ^ (2 * (j : ℝ) / 3) =
          (p : ℝ) ^ ((4 : ℝ) / 3) * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ (j - 2) := by
        rw [hjcast,
          show 2 * (((j - 2 : ℕ) : ℝ) + 2) / 3 =
            (4 : ℝ) / 3 + ((2 : ℝ) / 3) * ((j - 2 : ℕ) : ℝ) by ring,
          Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      rw [hexp, ← hjcast, inv_pow, div_eq_mul_inv, mul_inv]
      ring
    rw [hbij, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 2) ^ 2 * (((p : ℝ) ^ ((2 : ℝ) / 3))⁻¹) ^ k
        ≤ ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hinv_le k) (by positivity)
      _ ≤ 66 := sum_range_sq_add_two_mul_two_thirds_pow_le (M - 1)

private lemma injOn_prime_pow (M : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ ↦ x.1 ^ x.2)
      (((Finset.Icc 1 M).filter Nat.Prime ×ˢ Finset.Icc 2 M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨px, jx⟩ hx ⟨py, jy⟩ hy hxy
  dsimp only at hxy
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  obtain ⟨hy1, _⟩ := Finset.mem_product.mp hy
  have hpx : px.Prime := (Finset.mem_filter.mp hx1).2
  have hpy : py.Prime := (Finset.mem_filter.mp hy1).2
  have hjx : 2 ≤ jx := (Finset.mem_Icc.mp hx2).1
  have hfx : (px ^ jx).factorization px = jx := Nat.factorization_pow_self hpx
  have hfy : (py ^ jy).factorization px = jy * py.factorization px := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [hxy, hfy] at hfx
  have hyx_ne : py.factorization px ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfx
    omega
  have hp_eq : py = px := hpy.eq_of_factorization_pos hyx_ne
  subst hp_eq
  rw [hpy.factorization_self, mul_one] at hfx
  subst hfx
  rfl

private lemma sum_prime_pow_first_series_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) (M : ℕ) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, ∑ j ∈ Finset.Icc 2 M,
        (j : ℝ) * ‖f (p ^ j)‖ * Real.log (p : ℝ) / (p : ℝ) ^ j) ≤
      2 * A * Real.sqrt (66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6)) := by
  set P_N : Finset ℕ := (Finset.Icc 1 M).filter Nat.Prime
  set S : Finset (ℕ × ℕ) := P_N ×ˢ Finset.Icc 2 M
  have hA0 : 0 ≤ A := hf.pos.le
  have hsum76 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((7 : ℝ) / 6)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have htsum76_nn : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6) :=
    tsum_nonneg fun _ ↦ by positivity
  let u : ℕ × ℕ → ℝ := fun x ↦ ‖f (x.1 ^ x.2)‖ / ((x.1 ^ x.2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let v : ℕ × ℕ → ℝ := fun x ↦ (x.2 : ℝ) * Real.log (x.1 : ℝ) / (x.1 : ℝ) ^ ((x.2 : ℝ) / 3)
  have hprod_eq : (∑ p ∈ P_N, ∑ j ∈ Finset.Icc 2 M,
        (j : ℝ) * ‖f (p ^ j)‖ * Real.log (p : ℝ) / (p : ℝ) ^ j) =
      ∑ x ∈ S, u x * v x := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hp : x.1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
    have hp_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hp.pos
    have hden : ((x.1 ^ x.2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (x.1 : ℝ) ^ ((x.2 : ℝ) / 3) =
        (x.1 : ℝ) ^ x.2 := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (x.1 : ℝ) x.2, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos,
        show (x.2 : ℝ) * ((2 : ℝ) / 3) + (x.2 : ℝ) / 3 = (x.2 : ℝ) by ring,
        Real.rpow_natCast]
    dsimp [u, v]
    rw [div_mul_div_comm, hden]
    ring
  have hu_sq : ∑ x ∈ S, u x ^ 2 ≤ 4 * A ^ 2 := by
    let g : ℕ → ℝ := fun n ↦ if 1 ≤ n then ‖f n‖ ^ 2 / (n : ℝ) ^ ((4 : ℝ) / 3) else 0
    have hu_rw : ∑ x ∈ S, u x ^ 2 = ∑ x ∈ S, g (x.1 ^ x.2) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hp : x.1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hpj1 : 1 ≤ x.1 ^ x.2 := Nat.one_le_pow _ _ hp.pos
      have hpj_nn : (0 : ℝ) ≤ (x.1 ^ x.2 : ℕ) := Nat.cast_nonneg _
      dsimp [u, g]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpj1).elim, div_pow,
        ← Real.rpow_natCast (_ ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hpj_nn]
      norm_num
    have himg : ∑ n ∈ S.image (fun x : ℕ × ℕ ↦ x.1 ^ x.2), g n = ∑ x ∈ S, g (x.1 ^ x.2) :=
      Finset.sum_image (injOn_prime_pow M)
    rw [hu_rw, ← himg]
    refine (hf.summable_norm_sq_div_rpow.sum_le_tsum _ fun _ _ ↦ ?_).trans
      hf.tsum_norm_sq_div_rpow_le
    split_ifs <;> positivity
  have hv_sq : ∑ x ∈ S, v x ^ 2 ≤ 66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6) := by
    have hv_rw : ∑ x ∈ S, v x ^ 2 =
        ∑ p ∈ P_N, Real.log (p : ℝ) ^ 2 *
          ∑ j ∈ Finset.Icc 2 M, (j : ℝ) ^ 2 / (p : ℝ) ^ (2 * (j : ℝ) / 3) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
      have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [v]
      rw [div_pow, ← Real.rpow_natCast (_ ^ ((j : ℝ) / 3)), ← Real.rpow_mul hp_nn,
        show (j : ℝ) / 3 * ((2 : ℕ) : ℝ) = 2 * (j : ℝ) / 3 by push_cast; ring]
      ring
    rw [hv_rw]
    calc ∑ p ∈ P_N, Real.log (p : ℝ) ^ 2 *
            ∑ j ∈ Finset.Icc 2 M, (j : ℝ) ^ 2 / (p : ℝ) ^ (2 * (j : ℝ) / 3)
        ≤ ∑ p ∈ P_N, Real.log (p : ℝ) ^ 2 * (66 / (p : ℝ) ^ ((4 : ℝ) / 3)) :=
          Finset.sum_le_sum fun p hp_mem ↦ mul_le_mul_of_nonneg_left
            (sum_Icc_sq_div_rpow_two_thirds_le (Finset.mem_filter.mp hp_mem).2 M) (sq_nonneg _)
      _ ≤ ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) ^ 2 * (66 / (n : ℝ) ^ ((4 : ℝ) / 3)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 M, 66 * 144 * (1 / (n : ℝ) ^ ((7 : ℝ) / 6)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          have hlog : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
            have h := Real.log_natCast_le_rpow_div n (by norm_num : (0 : ℝ) < 1 / 12)
            linarith
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
          have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 144 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
            have hsq : Real.log (n : ℝ) ^ 2 ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 :=
              pow_le_pow_left₀ hlog_nn hlog 2
            have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (2 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            calc Real.log (n : ℝ) ^ 2 ≤ 144 * ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (2 : ℕ) := by linarith
              _ = 144 * (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [hrpow]
          have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) =
              (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((7 : ℝ) / 6) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc Real.log (n : ℝ) ^ 2 * (66 / (n : ℝ) ^ ((4 : ℝ) / 3))
              ≤ (144 * (n : ℝ) ^ ((1 : ℝ) / 6)) * (66 / (n : ℝ) ^ ((4 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_right hlog_sq (by positivity)
            _ = 66 * 144 * ((n : ℝ) ^ ((1 : ℝ) / 6) /
                  ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((7 : ℝ) / 6))) := by
                rw [hsplit]; ring
            _ = 66 * 144 * (1 / (n : ℝ) ^ ((7 : ℝ) / 6)) := by
                have hn16 : (n : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
                field_simp [hn16]
      _ = 66 * 144 * ∑ n ∈ Finset.Icc 1 M, 1 / (n : ℝ) ^ ((7 : ℝ) / 6) := by
          rw [Finset.mul_sum]
      _ ≤ 66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (hsum76.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  set K₁ : ℝ := Real.sqrt (66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6))
  have hK₁_nn : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hcs : (∑ x ∈ S, u x * v x) ^ 2 ≤ (2 * A * K₁) ^ 2 := by
    calc (∑ x ∈ S, u x * v x) ^ 2
        ≤ (∑ x ∈ S, u x ^ 2) * ∑ x ∈ S, v x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S u v
      _ ≤ (4 * A ^ 2) * (66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6)) :=
          mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * A * K₁) ^ 2 := by
          have hsq : K₁ ^ 2 = 66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6) :=
            Real.sq_sqrt (by positivity)
          linear_combination -4 * A ^ 2 * hsq
  have hlhs_nn : 0 ≤ ∑ x ∈ S, u x * v x := by
    rw [← hprod_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      have := Real.log_natCast_nonneg
      positivity
  rw [hprod_eq]
  nlinarith [mul_nonneg (mul_nonneg two_pos.le hA0) hK₁_nn]

private lemma sum_prime_log_div_sq_le (M : ℕ) :
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ) ≤
      2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsum32 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  calc ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ)
      ≤ ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ ↦ div_nonneg (Real.log_natCast_nonneg n) (by positivity))
    _ ≤ ∑ n ∈ Finset.Icc 1 M, 2 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        have hlog : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have h := Real.log_natCast_le_rpow_div n (by norm_num : (0 : ℝ) < 1 / 2)
          linarith
        have hsplit : (n : ℝ) ^ (2 : ℕ) =
            (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        calc Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℕ)
            ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) ^ (2 : ℕ) :=
              div_le_div_of_nonneg_right hlog (by positivity)
          _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) /
                ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2))) := by
              rw [hsplit]; ring
          _ = 2 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
              have hn12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              field_simp [hn12]
    _ = 2 * ∑ n ∈ Finset.Icc 1 M, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (hsum32.sum_le_tsum _ fun _ _ ↦ by positivity) two_pos.le

private lemma sum_prime_pow_second_series_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {M : ℕ} (hM : 2 ≤ M) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, ∑ j ∈ Finset.Icc 2 M,
        (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖)) ≤
      A ^ 2 * (2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) +
        (A / 2) * ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, ∑ j ∈ Finset.Icc 2 M,
          (j : ℝ) * ‖f (p ^ j)‖ * Real.log (p : ℝ) / (p : ℝ) ^ j := by
  set P_N : Finset ℕ := (Finset.Icc 1 M).filter Nat.Prime
  have hA0 : 0 ≤ A := hf.pos.le
  have hIcc : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit : (∑ p ∈ P_N, ∑ j ∈ Finset.Icc 2 M,
        (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖)) =
      (∑ p ∈ P_N, (Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ)) * (A * ‖f p‖)) +
        ∑ p ∈ P_N, ∑ j ∈ Finset.Icc 3 M,
          (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hIcc, Finset.sum_insert (by simp)]
    simp [pow_one]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ p ∈ P_N, (Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ)) * (A * ‖f p‖)
        ≤ ∑ p ∈ P_N, (Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ)) * A ^ 2 := by
          refine Finset.sum_le_sum fun p hp_mem ↦ ?_
          have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
          have hfp : A * ‖f p‖ ≤ A ^ 2 := by
            nlinarith [hf.norm_prime_le hp]
          exact mul_le_mul_of_nonneg_left hfp
            (div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      _ = A ^ 2 * ∑ p ∈ P_N, Real.log (p : ℝ) / (p : ℝ) ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ A ^ 2 * (2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_div_sq_le M) (sq_nonneg A)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp_mem ↦ ?_
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      have h := inv_anti₀ two_pos hp2
      norm_num at h ⊢
      exact h
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hreindex : ∑ j ∈ Finset.Icc 3 M,
          (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖) =
        ∑ i ∈ Finset.Icc 2 (M - 1),
          A * (p : ℝ)⁻¹ * (‖f (p ^ i)‖ * Real.log (p : ℝ) / (p : ℝ) ^ i) := by
      refine Finset.sum_nbij' (· - 1) (· + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun _ _ ↦ by omega)
        (fun j hj ↦ ?_)
      have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow : (p : ℝ) ^ j = (p : ℝ) * (p : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        exact pow_succ' (p : ℝ) (j - 1)
      rw [hpow, div_eq_mul_inv, mul_inv]
      ring
    rw [hreindex, Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc 2 (M - 1),
            A * (p : ℝ)⁻¹ * (‖f (p ^ i)‖ * Real.log (p : ℝ) / (p : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.Icc 2 (M - 1),
            (A / 2) * ((i : ℝ) * ‖f (p ^ i)‖ * Real.log (p : ℝ) / (p : ℝ) ^ i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi2 : (1 : ℝ) ≤ i := by
            have := (Finset.mem_Icc.mp hi).1
            exact_mod_cast (by omega : 1 ≤ i)
          have h1 : A * (p : ℝ)⁻¹ ≤ A / 2 := by nlinarith
          have h2 : ‖f (p ^ i)‖ * Real.log (p : ℝ) / (p : ℝ) ^ i ≤
              (i : ℝ) * ‖f (p ^ i)‖ * Real.log (p : ℝ) / (p : ℝ) ^ i := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [mul_assoc]
            exact le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) hlogp_nn) hi2
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ ∑ j ∈ Finset.Icc 2 M,
            (A / 2) * ((j : ℝ) * ‖f (p ^ j)‖ * Real.log (p : ℝ) / (p : ℝ) ^ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.sub_le M 1)) (fun _ _ _ ↦ ?_)
          have := Real.log_natCast_nonneg p
          positivity

/-! ### Public logarithmic identity -/

/-- **Logarithmic identity for multiplicative exponential sums**: uniformly for $f \in
\mathcal{F}_A$ ($A \ge 1$), real $N \ge 3$, and $\alpha \in \mathbb{R}$,
$(\log N) S_f(N, \alpha) = \sum_{p \le N} f(p) S_f(N / p, p \alpha) \log p + O_A(N)$, proved
without inserting any pointwise bound on $f(p^j)$ for $j \ge 2$. -/
theorem exists_log_mul_multExpSum_sub_prime_sum_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N α : ℝ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      ‖(Real.log N : ℂ) * multExpSum f N α -
          ∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime,
            f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
        C * N := by
  let K₁ : ℝ := Real.sqrt (66 * 144 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((7 : ℝ) / 6))
  let K₂ : ℝ := 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hK₁_nn : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg two_pos.le (tsum_nonneg fun _ ↦ by positivity)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A + 2 * K₁ * A ^ 2 + (K₁ + K₂) * A ^ 3, by positivity, fun f N α hf hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hM3 : 3 ≤ ⌊N⌋₊ := (Nat.le_floor_iff hN0).mpr (by exact_mod_cast hN)
  have hM2 : 2 ≤ ⌊N⌋₊ := by omega
  set P_N : Finset ℕ := (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime
  set J_N : Finset ℕ := Finset.Icc 2 ⌊N⌋₊
  let W : ℂ := ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
    f n * (Real.log (n : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)
  let P_sum : ℂ := ∑ p ∈ P_N,
    f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)
  have htri : ‖(Real.log N : ℂ) * multExpSum f N α - P_sum‖ ≤
      ‖(Real.log N : ℂ) * multExpSum f N α - W‖ + ‖W - P_sum‖ := by
    rw [show (Real.log N : ℂ) * multExpSum f N α - P_sum =
      ((Real.log N : ℂ) * multExpSum f N α - W) + (W - P_sum) by ring]
    exact norm_add_le _ _
  have hstep1 : ‖(Real.log N : ℂ) * multExpSum f N α - W‖ ≤ A * N :=
    norm_log_mul_multExpSum_sub_weighted_le hf hN1 α
  have hstep23 := norm_weighted_sub_prime_sum_le hf hN1 α
  have hsplit_sum :
      (∑ p ∈ P_N, ∑ j ∈ J_N, (Real.log (p : ℝ) / (p : ℝ) ^ j) *
          ((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖)) =
      (∑ p ∈ P_N, ∑ j ∈ J_N, (j : ℝ) * ‖f (p ^ j)‖ * Real.log (p : ℝ) / (p : ℝ) ^ j) +
      (∑ p ∈ P_N, ∑ j ∈ J_N, (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hser1 := sum_prime_pow_first_series_le hf ⌊N⌋₊
  have hser2 := sum_prime_pow_second_series_le hf hM2
  have htot_ser :
      (∑ p ∈ P_N, ∑ j ∈ J_N, (Real.log (p : ℝ) / (p : ℝ) ^ j) *
          ((j : ℝ) * ‖f (p ^ j)‖ + A * ‖f (p ^ (j - 1))‖)) ≤
      2 * K₁ * A + (K₁ + K₂) * A ^ 2 := by
    rw [hsplit_sum]
    have hser2' : (∑ p ∈ P_N, ∑ j ∈ J_N,
          (Real.log (p : ℝ) / (p : ℝ) ^ j) * (A * ‖f (p ^ (j - 1))‖)) ≤
        A ^ 2 * K₂ + K₁ * A ^ 2 :=
      hser2.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hser1 (by positivity)) _).trans_eq
        (by ring))
    exact (add_le_add hser1 hser2').trans_eq (by ring)
  have hstep4 : ‖W - P_sum‖ ≤ (2 * K₁ * A ^ 2 + (K₁ + K₂) * A ^ 3) * N :=
    (hstep23.trans (mul_le_mul_of_nonneg_left htot_ser (by positivity))).trans_eq (by ring)
  linarith

/-! ### Dyadic power-of-two cutoff -/

/-- The least power of two not smaller than $X \in \mathbb{R}$, realized as
$2^{\lceil \log_2 \lceil X \rceil_+ \rceil}$. -/
noncomputable def leastDyadicGe (X : ℝ) : ℕ :=
  2 ^ Nat.clog 2 ⌈X⌉₊

/-- Definitional equality for `leastDyadicGe`. -/
theorem leastDyadicGe_def (X : ℝ) :
    leastDyadicGe X = 2 ^ Nat.clog 2 ⌈X⌉₊ := by rfl

/-- Every value `leastDyadicGe X` is a power of two $2^k$. -/
theorem exists_pow_two_eq_leastDyadicGe (X : ℝ) :
    ∃ k : ℕ, leastDyadicGe X = 2 ^ k :=
  ⟨Nat.clog 2 ⌈X⌉₊, leastDyadicGe_def X⟩

/-- Positivity bound $1 \le \mathrm{leastDyadicGe}(X)$ for every $X \in \mathbb{R}$. -/
theorem one_le_leastDyadicGe (X : ℝ) :
    1 ≤ leastDyadicGe X := by
  rw [leastDyadicGe_def]
  exact Nat.one_le_two_pow

/-- Lower bound $X \le \mathrm{leastDyadicGe}(X)$ for every nonnegative real $X \ge 0$. -/
theorem le_leastDyadicGe {X : ℝ} (hX : 0 ≤ X) :
    X ≤ (leastDyadicGe X : ℝ) := by
  rcases eq_or_lt_of_le hX with rfl | hX_pos
  · exact Nat.cast_nonneg _
  · have hc_pos : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr hX_pos
    have hc_le : ⌈X⌉₊ ≤ leastDyadicGe X := by
      rw [leastDyadicGe_def]
      exact Nat.le_pow_clog (by decide) ⌈X⌉₊
    exact (Nat.le_ceil X).trans (Nat.cast_le.mpr (by omega))

/-- Dyadic doubling bound $\mathrm{leastDyadicGe}(X) < 2 X$ for every real $X \ge 1$. -/
theorem leastDyadicGe_lt_two_mul {X : ℝ} (hX : 1 ≤ X) :
    (leastDyadicGe X : ℝ) < 2 * X := by
  rcases le_or_gt X 1 with hX1 | hX1
  · have hc1 : ⌈X⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hX1)
    rw [leastDyadicGe_def, Nat.clog_of_right_le_one hc1 2, pow_zero, Nat.cast_one]
    linarith
  · have hc_gt : 1 < ⌈X⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hX1)
    have hc_pos : 0 < Nat.clog 2 ⌈X⌉₊ := Nat.clog_pos (by decide) hc_gt
    have hpred_lt : 2 ^ (Nat.clog 2 ⌈X⌉₊ - 1) < ⌈X⌉₊ :=
      Nat.pow_pred_clog_lt_self 2 hc_gt
    have hreal_lt : ((2 ^ (Nat.clog 2 ⌈X⌉₊ - 1) : ℕ) : ℝ) < X := Nat.lt_ceil.mp hpred_lt
    have hpow_eq : leastDyadicGe X = 2 * 2 ^ (Nat.clog 2 ⌈X⌉₊ - 1) := by
      rw [leastDyadicGe_def, ← pow_succ', Nat.sub_add_cancel hc_pos]
    rw [hpow_eq, Nat.cast_mul, Nat.cast_ofNat]
    linarith

/-- Minimality of `leastDyadicGe X` among powers of two: if $0 \le X \le 2^k$, then
$\mathrm{leastDyadicGe}(X) \le 2^k$. -/
theorem isLeast_dyadic_leastDyadicGe {X : ℝ} (hX : 0 ≤ X) {k : ℕ}
    (hk : X ≤ ((2 ^ k : ℕ) : ℝ)) :
    leastDyadicGe X ≤ 2 ^ k := by
  rcases eq_or_lt_of_le hX with rfl | hX_pos
  · rw [leastDyadicGe_def, Nat.ceil_zero, Nat.clog_zero_right, pow_zero]
    exact Nat.one_le_two_pow
  · have hc_pos : 1 ≤ ⌈X⌉₊ := Nat.ceil_pos.mpr hX_pos
    have hceil_le : ⌈X⌉₊ ≤ 2 ^ k := Nat.ceil_le.mpr hk
    have hclog_le : Nat.clog 2 ⌈X⌉₊ ≤ k := Nat.clog_le_of_le_pow (by omega)
    rw [leastDyadicGe_def]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hclog_le

end Papers.arxiv_2609_11070
