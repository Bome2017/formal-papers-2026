module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.ConstructiveApproximation
public import Papers.arxiv_2602_18719.ConstructiveRecovery
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic Tail Bounds, Remark 27, and Constructive Recovery Rate (Theorem 21)

This module formalizes the Bessel and dyadic tail bounds, Remark 27 (`\label{rem:uniform-decay}`),
and the sampling recovery error rate of Theorem 21 (`\label{thm:constructive}`) from Section 5.2
of `arXiv:2602.18719v1` (`arXiv:2602.18719`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.18719».bessel_Icc_norm_orthonormalCoeff_sq_le` and
  `Papers.«arxiv-2602.18719».bessel_Icc_tail_norm_orthonormalCoeff_sq_le`: finite and tail Bessel
  inequalities $\sum_{k=a}^b |\hat f(k)|^2 \le \|f - f_M\|_{L_2(\mu)}^2$ ($M < a$).
- `Papers.«arxiv-2602.18719».truncated_rkhsNorm_tail_le` and
  `Papers.«arxiv-2602.18719».dyadic_pointwise_tail_le`: dyadic shell estimates for $\|f_N - f_m\|_H$
  and $|f(x) - f_N(x)|$ (`CDKU.tex`, lines 1474–1505).
- `Papers.«arxiv-2602.18719».truncation_rate_of_uniform_decay`: Remark 27 (`rem:uniform-decay`),
  achieving the optimal rate $O(m^{-\alpha})$ with $N = \lceil m^p \rceil$ ($t > 1/2$, $p > 1$,
  $\alpha > t$) without uniform basis bounds.
- `Papers.«arxiv-2602.18719».constructive_sampling_recovery`: Theorem 21 (`thm:constructive`),
  establishing $\|f - \tilde f\|_{L_2(\mu)} \le C_f C m^{-\alpha} \log_2^\beta(m)$ at
  $N = \lceil m^{\alpha_0 / (\alpha_0 - \theta)} \rceil$ for $\alpha \ge \alpha_0 > \theta \ge 1/2$.

## Source correspondence

- Section 5 (`CDKU.tex`, Theorem 21 (`\label{thm:constructive}`), lines 1223–1243, and
  Section 5.2, lines 1474–1519): `bessel_Icc_norm_orthonormalCoeff_sq_le`,
  `bessel_Icc_tail_norm_orthonormalCoeff_sq_le`, `truncated_rkhsNorm_tail_le`,
  `dyadic_pointwise_tail_le`, `constructive_sampling_recovery`.
- Section 5.2 (`CDKU.tex`, Remark 27 (`\label{rem:uniform-decay}`), lines 1521–1527):
  `truncation_rate_of_uniform_decay`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function MeasureTheory Metric InnerProductSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

/-! ### Bessel Inequality and Dyadic Decomposition Bounds -/

section DyadicBounds

private lemma lpNorm_two_sq_eq_integral {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hlp : lpNorm f 2 μ = ‖hf.toLp f‖ := by
    dsimp only [lpNorm]
    rw [Lp.norm_toLp]
  rw [hlp]
  have hL2 : ‖hf.toLp f‖ ^ 2 = RCLike.re ⟪hf.toLp f, hf.toLp f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hL2, L2.inner_def]
  have hae : (fun x ↦ ⟪(hf.toLp f : D → ℂ) x, (hf.toLp f : D → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  rw [integral_congr_ae hae, integral_complex_ofReal]
  exact Complex.ofReal_re _

private lemma memLp_star_two {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ star (f x)) 2 μ :=
  hf.norm.mono' hf.aestronglyMeasurable.star (Filter.Eventually.of_forall fun x ↦ by simp)

private lemma integrable_star_mul_two {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (f x) * g x) μ :=
  (memLp_star_two hf).integrable_mul hg

private lemma memLp_finset_sum_fun {ι D E : Type*} [NormedAddCommGroup E] [MeasurableSpace D]
    {μ : Measure D} (s : Finset ι) {f : ι → D → E} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite Bessel inequality on `Finset.Icc a b` (`1 ≤ a`) for an $L_2(D, \mu)$-orthonormal
system $(\eta_k)_{k \ge 1}$. -/
theorem bessel_Icc_norm_orthonormalCoeff_sq_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, ‖orthonormalCoeff μ η f k‖ ^ 2 ≤ lpNorm f 2 μ ^ 2 := by
  let S := Finset.Icc a b
  let c : ℕ → ℂ := orthonormalCoeff μ η f
  let s : D → ℂ := fun d ↦ ∑ k ∈ S, c k * η k d
  have hs_mem : MemLp s 2 μ := by
    have hsum_eq : s = ∑ k ∈ S, c k • η k := by ext d; simp [s, smul_eq_mul]
    rw [hsum_eq]
    exact memLp_finset_sum_fun S fun k hk ↦
      (hη.memLp_two k (ha.trans (Finset.mem_Icc.mp hk).1)).const_smul (c k)
  have h1 : ∫ d, star (s d) * f d ∂μ =
      ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : (fun d ↦ star (s d) * f d) =
        fun d ↦ ∑ k ∈ S, star (c k) * (f d * star (η k d)) := by
      ext d; simp only [s, star_sum, star_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hexp, integral_finsetSum _ fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← orthonormalCoeff_def, Complex.star_def, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · have hk1 : 1 ≤ k := ha.trans (Finset.mem_Icc.mp hk).1
      have hint_k : Integrable (fun d ↦ f d * star (η k d)) μ := by
        have hswap : (fun d ↦ f d * star (η k d)) = fun d ↦ star (η k d) * f d := by
          ext d; ring
        rw [hswap]
        exact integrable_star_mul_two (hη.memLp_two k hk1) hf
      exact hint_k.const_mul (star (c k))
  have h2 : ∫ d, star (f d) * s d ∂μ =
      ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : (fun d ↦ star (f d) * s d) = fun d ↦ starRingEnd ℂ (star (s d) * f d) := by
      ext d; simp [mul_comm]
    rw [hconj, integral_conj, h1, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.conj_ofReal]
  have h3 : ∫ d, star (s d) * s d ∂μ =
      ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : (fun d ↦ star (s d) * s d) =
        fun d ↦ ∑ j ∈ S, ∑ k ∈ S, (star (c j) * c k) * (star (η j d) * η k d) := by
      ext d
      simp only [s, star_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul]; ring
    rw [hexp, integral_finsetSum _ fun j hj ↦ ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum _ fun k hk ↦ ?_]
      · rw [Finset.sum_eq_single j]
        · rw [integral_const_mul,
            hη.integral_star_mul j j
              (ha.trans (Finset.mem_Icc.mp hj).1) (ha.trans (Finset.mem_Icc.mp hj).1),
            ite_eq_left (rfl : j = j), mul_one, Complex.star_def, mul_comm,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro k hk hne
          rw [integral_const_mul,
            hη.integral_star_mul j k
              (ha.trans (Finset.mem_Icc.mp hj).1) (ha.trans (Finset.mem_Icc.mp hk).1),
            ite_eq_right (fun h ↦ hne.symm h), mul_zero]
        · intro h; exact (h hj).elim
      · exact (integrable_star_mul_two
          (hη.memLp_two j (ha.trans (Finset.mem_Icc.mp hj).1))
          (hη.memLp_two k (ha.trans (Finset.mem_Icc.mp hk).1))).const_mul _
    · exact integrable_finsetSum S fun k hk ↦
        (integrable_star_mul_two
          (hη.memLp_two j (ha.trans (Finset.mem_Icc.mp hj).1))
          (hη.memLp_two k (ha.trans (Finset.mem_Icc.mp hk).1))).const_mul _
  have hi_ff := integrable_star_mul_two hf hf
  have hi_fs := integrable_star_mul_two hf hs_mem
  have hi_sf := integrable_star_mul_two hs_mem hf
  have hi_ss := integrable_star_mul_two hs_mem hs_mem
  have hi_12 : Integrable (fun d ↦ star (f d) * f d - star (f d) * s d) μ := hi_ff.sub hi_fs
  have hi_123 : Integrable (fun d ↦ star (f d) * f d - star (f d) * s d - star (s d) * f d) μ :=
    hi_12.sub hi_sf
  have h4 : ∫ d, star (f d - s d) * (f d - s d) ∂μ =
      (∫ d, star (f d) * f d ∂μ) - ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ d, star (f d - s d) * (f d - s d) =
        star (f d) * f d - star (f d) * s d - star (s d) * f d + star (s d) * s d := by
      intro d; simp only [star_sub]; ring
    have hlin : ∫ d, (star (f d) * f d - star (f d) * s d - star (s d) * f d +
          star (s d) * s d) ∂μ =
        ((∫ d, star (f d) * f d ∂μ) - (∫ d, star (f d) * s d ∂μ) -
          (∫ d, star (s d) * f d ∂μ)) + ∫ d, star (s d) * s d ∂μ :=
      (integral_add hi_123 hi_ss).trans
        (congrArg (· + ∫ d, star (s d) * s d ∂μ)
          ((integral_sub hi_12 hi_sf).trans
            (congrArg (· - ∫ d, star (s d) * f d ∂μ) (integral_sub hi_ff hi_fs))))
    simp_rw [hexp]
    rw [hlin, h1, h2, h3]
    ring
  have hre_diff : (∫ d, star (f d - s d) * (f d - s d) ∂μ).re =
      ∫ d, ‖f d - s d‖ ^ 2 ∂μ := by
    have heq : (fun d ↦ star (f d - s d) * (f d - s d)) =
        fun d ↦ ((‖f d - s d‖ ^ 2 : ℝ) : ℂ) := by
      ext d; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hre_f : (∫ d, star (f d) * f d ∂μ).re = ∫ d, ‖f d‖ ^ 2 ∂μ := by
    have heq : (fun d ↦ star (f d) * f d) = fun d ↦ ((‖f d‖ ^ 2 : ℝ) : ℂ) := by
      ext d; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hre := congrArg Complex.re h4
  rw [hre_diff, Complex.sub_re, hre_f, Complex.re_sum] at hre
  simp_rw [Complex.ofReal_re] at hre
  have hnn : 0 ≤ ∫ d, ‖f d - s d‖ ^ 2 ∂μ := integral_nonneg fun d ↦ sq_nonneg _
  rw [lpNorm_two_sq_eq_integral hf]
  linarith

/-- Tail Bessel inequality: for $M < a$,
$\sum_{k=a}^b |\hat f(k)|^2 \le \|f - f_M\|_{L_2(\mu)}^2$. -/
theorem bessel_Icc_tail_norm_orthonormalCoeff_sq_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    {M a b : ℕ} (hMa : M < a) :
    ∑ k ∈ Finset.Icc a b, ‖orthonormalCoeff μ η f k‖ ^ 2 ≤
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η M f d) 2 μ ^ 2 := by
  have htail_mem : MemLp (fun d ↦ f d - orthonormalPartialSum μ η M f d) 2 μ := by
    have hps_eq : orthonormalPartialSum μ η M f =
        ∑ k ∈ Finset.Icc 1 M, orthonormalCoeff μ η f k • η k := by
      ext d; simp [orthonormalPartialSum_def, smul_eq_mul]
    refine hf.sub ?_
    rw [hps_eq]
    exact memLp_finset_sum_fun _ fun k hk ↦
      (hη.memLp_two k (Finset.mem_Icc.mp hk).1).const_smul _
  have hcoeff_eq : ∀ k ∈ Finset.Icc a b,
      orthonormalCoeff μ η (fun d ↦ f d - orthonormalPartialSum μ η M f d) k =
        orthonormalCoeff μ η f k := by
    intro k hk
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hne_all : ∀ j ∈ Finset.Icc 1 M, j ≠ k := by
      intro j hj; have := (Finset.mem_Icc.mp hj).2; have := (Finset.mem_Icc.mp hk).1; omega
    simp only [orthonormalCoeff_def, orthonormalPartialSum_def, sub_mul, Finset.sum_mul]
    rw [integral_sub]
    · have hzero : ∫ x, (∑ j ∈ Finset.Icc 1 M,
          orthonormalCoeff μ η f j * η j x * star (η k x)) ∂μ = 0 := by
        rw [integral_finsetSum _ fun j hj ↦ ?_]
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hmul_eq : (fun x ↦ orthonormalCoeff μ η f j * η j x * star (η k x)) =
              fun x ↦ orthonormalCoeff μ η f j * (star (η k x) * η j x) := by
            ext x; ring
          rw [hmul_eq, integral_const_mul,
            hη.integral_star_mul k j hk1 (Finset.mem_Icc.mp hj).1,
            ite_eq_right (fun h ↦ (hne_all j hj).symm h), mul_zero]
        · have hmul_eq : (fun x ↦ orthonormalCoeff μ η f j * η j x * star (η k x)) =
              fun x ↦ orthonormalCoeff μ η f j * (star (η k x) * η j x) := by
            ext x; ring
          rw [hmul_eq]
          exact (integrable_star_mul_two
            (hη.memLp_two k hk1)
            (hη.memLp_two j (Finset.mem_Icc.mp hj).1)).const_mul _
      simp_rw [← orthonormalCoeff_def]
      rw [hzero, sub_zero]
    · have hswap : (fun x ↦ f x * star (η k x)) = fun x ↦ star (η k x) * f x := by ext x; ring
      rw [hswap]
      exact integrable_star_mul_two (hη.memLp_two k hk1) hf
    · refine integrable_finsetSum _ fun j hj ↦ ?_
      simp_rw [← orthonormalCoeff_def]
      have hmul_eq : (fun x ↦ orthonormalCoeff μ η f j * η j x * star (η k x)) =
          fun x ↦ orthonormalCoeff μ η f j * (star (η k x) * η j x) := by
        ext x; ring
      rw [hmul_eq]
      exact (integrable_star_mul_two
        (hη.memLp_two k hk1)
        (hη.memLp_two j (Finset.mem_Icc.mp hj).1)).const_mul _
  calc ∑ k ∈ Finset.Icc a b, ‖orthonormalCoeff μ η f k‖ ^ 2
      = ∑ k ∈ Finset.Icc a b,
          ‖orthonormalCoeff μ η (fun d ↦ f d - orthonormalPartialSum μ η M f d) k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff_eq k hk]
    _ ≤ lpNorm (fun d ↦ f d - orthonormalPartialSum μ η M f d) 2 μ ^ 2 :=
        bessel_Icc_norm_orthonormalCoeff_sq_le hη htail_mem a b (by omega)

/-- Summability of $2^{-\delta (\ell+1)} (\ell+1)^\gamma$ for $\delta > 0$ and $\gamma \ge 0$. -/
theorem summable_two_rpow_neg_mul_rpow {δ γ : ℝ} (hδ : 0 < δ) (_hγ : 0 ≤ γ) :
    Summable (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-δ * ((ℓ + 1 : ℕ) : ℝ)) * ((ℓ + 1 : ℕ) : ℝ) ^ γ) := by
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  let K : ℕ := Nat.ceil γ
  have hsum_full : Summable (fun n : ℕ ↦ (n : ℝ) ^ K * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr_pos.le])
  have hsum_shift : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ K * r ^ (ℓ + 1)) :=
    hsum_full.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  refine Summable.of_nonneg_of_le (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_) hsum_shift
  have hpow_le : ((ℓ + 1 : ℕ) : ℝ) ^ γ ≤ ((ℓ + 1 : ℕ) : ℝ) ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos ℓ) (Nat.le_ceil γ)
  have hr_eq : (2 : ℝ) ^ (-δ * ((ℓ + 1 : ℕ) : ℝ)) = r ^ (ℓ + 1) := by
    dsimp [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) (ℓ + 1), ← Real.rpow_mul two_pos.le]
  rw [hr_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr_pos.le _)

private lemma truncated_rkhsNorm_shell_alg {m ℓ Mℓ Kℓ : ℕ}
    (hMℓ_def : 2 ^ ℓ * m = Mℓ) (hKℓ_def : 2 ^ (ℓ + 1) * m = Kℓ) (hm_pos : (0 : ℝ) < m)
    {t α β C_f : ℝ} :
    C_f ^ 2 * ((Kℓ : ℝ) ^ (2 * t)) *
        ((Mℓ : ℝ) ^ (-2 * α)) *
        (((ℓ + 1 : ℝ) ^ (2 * β)) * (Real.logb 2 (m : ℝ)) ^ (2 * β)) =
      C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
        (Real.logb 2 (m : ℝ)) ^ (2 * β) *
        ((2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ (2 * β))) := by
  have h2Mℓ_eq : (Kℓ : ℝ) =
      (2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ) * (m : ℝ) := by
    rw [← hKℓ_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hMℓ_eq' : (Mℓ : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) * (m : ℝ) := by
    rw [← hMℓ_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [h2Mℓ_eq, hMℓ_eq',
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hm_pos.le,
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hm_pos.le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
  have hregrp : C_f ^ 2 *
        ((2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (2 * t)) * (m : ℝ) ^ (2 * t)) *
        ((2 : ℝ) ^ ((ℓ : ℝ) * (-2 * α)) * (m : ℝ) ^ (-2 * α)) =
      C_f ^ 2 * ((2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (2 * t)) *
        (2 : ℝ) ^ ((ℓ : ℝ) * (-2 * α))) *
        ((m : ℝ) ^ (2 * t) * (m : ℝ) ^ (-2 * α)) := by ring
  rw [hregrp, ← Real.rpow_add two_pos, ← Real.rpow_add hm_pos]
  have h2_exp : (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (2 * t) + (ℓ : ℝ) * (-2 * α)) =
      (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hexp_m : 2 * t + -2 * α = 2 * t - 2 * α := by ring
  rw [h2_exp, hexp_m]; ring

private lemma truncated_rkhsNorm_shell_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    {m : ℕ} (hm : 2 ≤ m) {t α β C_f : ℝ} (ht : 0 < t) (hβ : 0 ≤ β)
    (hL2 : ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
        C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ β)
    (ℓ : ℕ) :
    ∑ k ∈ Finset.Icc (2 ^ ℓ * m + 1) (2 ^ (ℓ + 1) * m),
      (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 ≤
    C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
      (Real.logb 2 (m : ℝ)) ^ (2 * β) *
      ((2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ (2 * β))) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hm_pos).mpr hm_ge2
  generalize hMℓ_def : 2 ^ ℓ * m = Mℓ
  generalize hKℓ_def : 2 ^ (ℓ + 1) * m = Kℓ
  have hMℓ_ge2 : 2 ≤ Mℓ := by
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    rw [← hMℓ_def]; nlinarith
  have hMℓ_pos : (0 : ℝ) < Mℓ := by positivity
  have hKℓ_pos : (0 : ℝ) < Kℓ := by
    have : 0 < Kℓ := by rw [← hKℓ_def]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    exact_mod_cast this
  have hterm_le : ∀ k ∈ Finset.Icc (Mℓ + 1) Kℓ,
      (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 ≤
        ((Kℓ : ℝ) ^ (2 * t)) * ‖orthonormalCoeff μ η f k‖ ^ 2 := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (Kℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < k := by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      exact_mod_cast hk1
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hk_pos.le hk_le (by linarith)) (sq_nonneg _)
  have hlogMℓ_nn : 0 ≤ Real.logb 2 (Mℓ : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ Mℓ))
  have hlogMℓ : Real.logb 2 (Mℓ : ℝ) ≤ ((ℓ + 1 : ℝ)) * Real.logb 2 (m : ℝ) := by
    have hMℓ_eq : (Mℓ : ℝ) = (2 : ℝ) ^ ℓ * (m : ℝ) := by rw [← hMℓ_def]; push_cast; rfl
    rw [hMℓ_eq, Real.logb_mul (pow_ne_zero _ two_ne_zero) hm_pos.ne',
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    nlinarith
  have hlog_pow : (Real.logb 2 (Mℓ : ℝ)) ^ (2 * β) ≤
      ((ℓ + 1 : ℝ) ^ (2 * β)) * (Real.logb 2 (m : ℝ)) ^ (2 * β) := by
    calc (Real.logb 2 (Mℓ : ℝ)) ^ (2 * β)
        ≤ (((ℓ + 1 : ℝ)) * Real.logb 2 (m : ℝ)) ^ (2 * β) :=
          Real.rpow_le_rpow hlogMℓ_nn hlogMℓ (by linarith)
      _ = ((ℓ + 1 : ℝ) ^ (2 * β)) * (Real.logb 2 (m : ℝ)) ^ (2 * β) :=
          Real.mul_rpow (Nat.cast_add_one_pos ℓ).le (by linarith)
  have hL2_sq : lpNorm (fun d ↦ f d - orthonormalPartialSum μ η Mℓ f d) 2 μ ^ 2 ≤
      (C_f * (Mℓ : ℝ) ^ (-α) * (Real.logb 2 (Mℓ : ℝ)) ^ β) ^ 2 :=
    pow_le_pow_left₀ lpNorm_nonneg (hL2 Mℓ hMℓ_ge2) 2
  have hKℓ_rpow_nn : 0 ≤ (Kℓ : ℝ) ^ (2 * t) := Real.rpow_nonneg hKℓ_pos.le _
  have hstep1 : ∑ k ∈ Finset.Icc (Mℓ + 1) Kℓ,
        (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 ≤
      ((Kℓ : ℝ) ^ (2 * t)) *
        (C_f * (Mℓ : ℝ) ^ (-α) * (Real.logb 2 (Mℓ : ℝ)) ^ β) ^ 2 := by
    calc ∑ k ∈ Finset.Icc (Mℓ + 1) Kℓ,
            (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc (Mℓ + 1) Kℓ,
            ((Kℓ : ℝ) ^ (2 * t)) * ‖orthonormalCoeff μ η f k‖ ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ((Kℓ : ℝ) ^ (2 * t)) *
            ∑ k ∈ Finset.Icc (Mℓ + 1) Kℓ, ‖orthonormalCoeff μ η f k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((Kℓ : ℝ) ^ (2 * t)) *
            lpNorm (fun d ↦ f d - orthonormalPartialSum μ η Mℓ f d) 2 μ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (bessel_Icc_tail_norm_orthonormalCoeff_sq_le hη hf (Nat.lt_succ_self Mℓ)) hKℓ_rpow_nn
      _ ≤ ((Kℓ : ℝ) ^ (2 * t)) *
            (C_f * (Mℓ : ℝ) ^ (-α) * (Real.logb 2 (Mℓ : ℝ)) ^ β) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2_sq hKℓ_rpow_nn
  have hstep2 : ((Kℓ : ℝ) ^ (2 * t)) *
        (C_f * (Mℓ : ℝ) ^ (-α) * (Real.logb 2 (Mℓ : ℝ)) ^ β) ^ 2 ≤
      C_f ^ 2 * ((Kℓ : ℝ) ^ (2 * t)) *
        ((Mℓ : ℝ) ^ (-2 * α)) * (((ℓ + 1 : ℝ) ^ (2 * β)) * (Real.logb 2 (m : ℝ)) ^ (2 * β)) := by
    calc ((Kℓ : ℝ) ^ (2 * t)) *
            (C_f * (Mℓ : ℝ) ^ (-α) * (Real.logb 2 (Mℓ : ℝ)) ^ β) ^ 2
        = C_f ^ 2 * ((Kℓ : ℝ) ^ (2 * t)) *
            ((Mℓ : ℝ) ^ (-2 * α)) * (Real.logb 2 (Mℓ : ℝ)) ^ (2 * β) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Mℓ : ℝ) ^ (-α)) 2,
            ← Real.rpow_mul hMℓ_pos.le, ← Real.rpow_natCast ((Real.logb 2 (Mℓ : ℝ)) ^ β) 2,
            ← Real.rpow_mul hlogMℓ_nn]
          have he1 : -α * (2 : ℕ) = -2 * α := by push_cast; ring
          have he2 : β * (2 : ℕ) = 2 * β := by push_cast; ring
          rw [he1, he2]; ring
      _ ≤ C_f ^ 2 * ((Kℓ : ℝ) ^ (2 * t)) *
            ((Mℓ : ℝ) ^ (-2 * α)) * (((ℓ + 1 : ℝ) ^ (2 * β)) * (Real.logb 2 (m : ℝ)) ^ (2 * β)) :=
          mul_le_mul_of_nonneg_left hlog_pow
            (mul_nonneg (mul_nonneg (sq_nonneg _) hKℓ_rpow_nn)
              (Real.rpow_nonneg hMℓ_pos.le _))
  exact (hstep1.trans hstep2).trans_eq (truncated_rkhsNorm_shell_alg hMℓ_def hKℓ_def hm_pos)

private lemma sum_range_two_rpow_mul_rpow_le {c p : ℝ} (hc : c < 0) (hp : 0 ≤ p) (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (2 : ℝ) ^ (c * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ p) ≤
      (2 : ℝ) ^ p * (1 + ∑' j : ℕ, (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p) := by
  have hsum0 := summable_two_rpow_neg_mul_rpow (neg_pos.mpr hc) hp
  have hsum : Summable (fun j : ℕ ↦
      (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p) := by
    simpa only [neg_neg] using hsum0
  have hterm_nn : ∀ j : ℕ,
      0 ≤ (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p :=
    fun j ↦ mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow one_le_two hp
  have htsum_nn : 0 ≤ ∑' j : ℕ, (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p :=
    tsum_nonneg hterm_nn
  cases L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg two_pos.le _) (by linarith)
  | succ L' =>
    rw [Finset.sum_range_succ']
    have h0 : (2 : ℝ) ^ (c * ((0 : ℕ) : ℝ)) * (((0 : ℕ) + 1 : ℝ) ^ p) = 1 := by simp
    rw [h0, add_comm]
    have hshift : ∑ j ∈ Finset.range L',
        (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) + 1 : ℝ) ^ p) ≤
        (2 : ℝ) ^ p * ∑ j ∈ Finset.range L',
          (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have hj1_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
      have hbase_le : (((j + 1 : ℕ) + 1 : ℝ) ^ p) ≤
          (2 : ℝ) ^ p * (((j + 1 : ℕ) : ℝ) ^ p) := by
        calc (((j + 1 : ℕ) + 1 : ℝ) ^ p)
            ≤ ((2 * ((j + 1 : ℕ) : ℝ)) ^ p) :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp
          _ = (2 : ℝ) ^ p * (((j + 1 : ℕ) : ℝ) ^ p) :=
              Real.mul_rpow two_pos.le hj1_pos.le
      calc (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) + 1 : ℝ) ^ p)
          ≤ (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ p * (((j + 1 : ℕ) : ℝ) ^ p)) :=
            mul_le_mul_of_nonneg_left hbase_le (Real.rpow_nonneg two_pos.le _)
        _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p) := by
            ring
    have hsub_tsum := hsum.sum_le_tsum (Finset.range L') (fun j _ ↦ hterm_nn j)
    calc 1 + ∑ j ∈ Finset.range L',
            (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) + 1 : ℝ) ^ p)
        ≤ (2 : ℝ) ^ p * 1 +
            (2 : ℝ) ^ p * ∑' j : ℕ,
              (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p :=
          add_le_add (by linarith)
            (hshift.trans (mul_le_mul_of_nonneg_left hsub_tsum (Real.rpow_nonneg two_pos.le _)))
      _ = (2 : ℝ) ^ p *
            (1 + ∑' j : ℕ, (2 : ℝ) ^ (c * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ p) := by
          ring

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter_nn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

/-- Dyadic bound on the truncated RKHS tail norm $\|f_N - f_m\|_H$ (`CDKU.tex`, lines 1474–1488):
for $m \ge 2$, $t > 0$, $\alpha > t$, $\beta \ge 0$, and
$\|f - f_\ell\|_{L_2(\mu)} \le C_f \ell^{-\alpha} \log_2^\beta(\ell)$ ($\ell \ge 2$), we have
$\|f_N - f_m\|_H \le C_f C_H m^{t - \alpha} \log_2^\beta(m)$ with
$C_H = 2^{t + \beta} (1 + \sum_{\ell \ge 1} 2^{\ell(2t - 2\alpha)} \ell^{2\beta})^{1/2}$. -/
theorem truncated_rkhsNorm_tail_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    {m N : ℕ} (hm : 2 ≤ m) {t α β C_f : ℝ} (ht : 0 < t) (hαt : t < α) (hβ : 0 ≤ β)
    (hCf : 0 ≤ C_f)
    (hL2 : ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
        C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ β) :
    let seriesH := ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)) *
      ((j + 1 : ℕ) : ℝ) ^ (2 * β)
    let C_H := (2 : ℝ) ^ (t + β) * √(1 + seriesH)
    √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) ≤
      C_f * C_H * (m : ℝ) ^ (t - α) * (Real.logb 2 (m : ℝ)) ^ β := by
  dsimp only
  generalize hS_def : (∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)) *
    ((j + 1 : ℕ) : ℝ) ^ (2 * β)) = seriesH
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hm_pos).mpr hm_ge2
  have hseries_nn : 0 ≤ seriesH := by rw [← hS_def]; exact tsum_nonneg fun j ↦ by positivity
  have hrhs_nn : 0 ≤ C_f * ((2 : ℝ) ^ (t + β) * √(1 + seriesH)) * (m : ℝ) ^ (t - α) *
      (Real.logb 2 (m : ℝ)) ^ β :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hCf (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.sqrt_nonneg _)))
        (Real.rpow_nonneg hm_pos.le _))
      (Real.rpow_nonneg (by linarith) _)
  rw [Real.sqrt_le_left hrhs_nn]
  obtain ⟨L, hN_le⟩ : ∃ L : ℕ, N ≤ 2 ^ L * m :=
    ⟨N + 1, by
      have hlt : N < 2 ^ (N + 1) :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_succ N))
      nlinarith⟩
  have hsub_union : Finset.Icc (m + 1) N ⊆
      (Finset.range L).biUnion fun ℓ ↦ Finset.Icc (2 ^ ℓ * m + 1) (2 ^ (ℓ + 1) * m) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨hk_lo, hk_hi⟩ := hk
    have hk_hi' : k ≤ 2 ^ L * m := hk_hi.trans hN_le
    clear hN_le hk_hi
    induction L with
    | zero => simp at hk_hi'; omega
    | succ L' ih =>
      by_cases hk_L' : k ≤ 2 ^ L' * m
      · have hmem := ih hk_L'
        simp only [Finset.mem_biUnion, Finset.mem_range] at hmem ⊢
        obtain ⟨ℓ, hℓ, hℓk⟩ := hmem
        exact ⟨ℓ, Nat.lt_succ_of_lt hℓ, hℓk⟩
      · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
        exact ⟨L', Nat.lt_succ_self L', by omega, hk_hi'⟩
  have hgeom_bound : ∑ ℓ ∈ Finset.range L,
      (2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ (2 * β)) ≤
      (2 : ℝ) ^ (2 * β) * (1 + seriesH) := by
    rw [← hS_def]
    exact sum_range_two_rpow_mul_rpow_le (by linarith) (by linarith) L
  have hpref_nn : 0 ≤ C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
      (Real.logb 2 (m : ℝ)) ^ (2 * β) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg two_pos.le _))
        (Real.rpow_nonneg hm_pos.le _))
      (Real.rpow_nonneg (by linarith) _)
  calc ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2
      ≤ ∑ k ∈ (Finset.range L).biUnion
            (fun ℓ ↦ Finset.Icc (2 ^ ℓ * m + 1) (2 ^ (ℓ + 1) * m)),
          (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun k _ _ ↦
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
    _ ≤ ∑ ℓ ∈ Finset.range L,
          ∑ k ∈ Finset.Icc (2 ^ ℓ * m + 1) (2 ^ (ℓ + 1) * m),
            (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 :=
        sum_biUnion_le_of_nonneg _ _ fun k ↦
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
    _ ≤ ∑ ℓ ∈ Finset.range L,
          C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
            (Real.logb 2 (m : ℝ)) ^ (2 * β) *
            ((2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ (2 * β))) :=
        Finset.sum_le_sum fun ℓ _ ↦
          truncated_rkhsNorm_shell_le hη hf hm ht hβ hL2 ℓ
    _ = C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
          (Real.logb 2 (m : ℝ)) ^ (2 * β) *
          ∑ ℓ ∈ Finset.range L,
            (2 : ℝ) ^ (-2 * (α - t) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ (2 * β)) := by
        rw [← Finset.mul_sum]
    _ ≤ C_f ^ 2 * (2 : ℝ) ^ (2 * t) * (m : ℝ) ^ (2 * t - 2 * α) *
          (Real.logb 2 (m : ℝ)) ^ (2 * β) * ((2 : ℝ) ^ (2 * β) * (1 + seriesH)) :=
        mul_le_mul_of_nonneg_left hgeom_bound hpref_nn
    _ = (C_f * ((2 : ℝ) ^ (t + β) * √(1 + seriesH)) * (m : ℝ) ^ (t - α) *
          (Real.logb 2 (m : ℝ)) ^ β) ^ 2 := by
        symm
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
          ← Real.rpow_natCast ((2 : ℝ) ^ (t + β)) 2, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((m : ℝ) ^ (t - α)) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_natCast ((Real.logb 2 (m : ℝ)) ^ β) 2,
          ← Real.rpow_mul (by linarith)]
        have he1 : (t + β) * (2 : ℕ) = 2 * t + 2 * β := by push_cast; ring
        have he2 : (t - α) * (2 : ℕ) = 2 * t - 2 * α := by push_cast; ring
        have he3 : β * (2 : ℕ) = 2 * β := by push_cast; ring
        rw [he1, he2, he3, Real.rpow_add two_pos]; ring

private lemma dyadic_pointwise_shell_alg {N ℓ Nℓ Kℓ : ℕ}
    (hNℓ_def : 2 ^ ℓ * N = Nℓ) (hKℓ_def : 2 ^ (ℓ + 1) * N = Kℓ) (hN_pos : (0 : ℝ) < N)
    {θ α β C_η C_f : ℝ} :
    (C_f * (Nℓ : ℝ) ^ (-α) * (((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β)) *
        (C_η * (Kℓ : ℝ) ^ θ) =
      C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β *
        ((2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ β)) := by
  have h2Nℓ_eq : (Kℓ : ℝ) =
      (2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ) * (N : ℝ) := by
    rw [← hKℓ_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hNℓ_eq' : (Nℓ : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) * (N : ℝ) := by
    rw [← hNℓ_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [h2Nℓ_eq, hNℓ_eq',
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hN_pos.le,
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hN_pos.le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
  have hregrp : C_f * ((2 : ℝ) ^ ((ℓ : ℝ) * (-α)) * (N : ℝ) ^ (-α)) *
        (((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β) *
        (C_η * ((2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * θ) * (N : ℝ) ^ θ)) =
      C_f * C_η * ((2 : ℝ) ^ ((ℓ : ℝ) * (-α)) * (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * θ)) *
        ((N : ℝ) ^ (-α) * (N : ℝ) ^ θ) *
        ((ℓ + 1 : ℝ) ^ β * (Real.logb 2 (N : ℝ)) ^ β) := by ring
  rw [hregrp, ← Real.rpow_add two_pos, ← Real.rpow_add hN_pos]
  have h2_exp : (2 : ℝ) ^ ((ℓ : ℝ) * (-α) + ((ℓ + 1 : ℕ) : ℝ) * θ) =
      (2 : ℝ) ^ θ * (2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  rw [h2_exp]
  have hexp_N : -α + θ = θ - α := by ring
  rw [hexp_N]; ring

private lemma dyadic_pointwise_shell_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    {N : ℕ} (hN : 2 ≤ N) {θ α β C_η C_f : ℝ} (hβ : 0 ≤ β)
    (hCη : 0 ≤ C_η) (hCf : 0 ≤ C_f)
    (hbasis : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : D,
      ∑ k ∈ Finset.Icc 1 ℓ, ‖η k x‖ ^ 2 ≤ C_η ^ 2 * (ℓ : ℝ) ^ (2 * θ))
    (hL2 : ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
        C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ β)
    (x : D) (ℓ : ℕ) :
    ‖∑ k ∈ Finset.Icc (2 ^ ℓ * N + 1) (2 ^ (ℓ + 1) * N),
        orthonormalCoeff μ η f k * η k x‖ ≤
      C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β *
        ((2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ β)) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hN_pos).mpr hN_ge2
  generalize hNℓ_def : 2 ^ ℓ * N = Nℓ
  generalize hKℓ_def : 2 ^ (ℓ + 1) * N = Kℓ
  have hNℓ_ge2 : 2 ≤ Nℓ := by
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    rw [← hNℓ_def]; nlinarith
  have hNℓ_pos : (0 : ℝ) < Nℓ := by positivity
  have hKℓ_ge1 : 1 ≤ Kℓ := by rw [← hKℓ_def]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hKℓ_pos : (0 : ℝ) < (Kℓ : ℝ) := by exact_mod_cast hKℓ_ge1
  have hcs : ‖∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
          orthonormalCoeff μ η f k * η k x‖ ≤
        √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖orthonormalCoeff μ η f k‖ ^ 2) *
          √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖η k x‖ ^ 2) := by
    calc ‖∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
            orthonormalCoeff μ η f k * η k x‖
        ≤ ∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
            ‖orthonormalCoeff μ η f k‖ * ‖η k x‖ := by
          simpa [norm_mul] using norm_sum_le
            (Finset.Icc (Nℓ + 1) Kℓ)
            (fun k ↦ orthonormalCoeff μ η f k * η k x)
      _ ≤ √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖orthonormalCoeff μ η f k‖ ^ 2) *
            √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖η k x‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hb1 : √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
        ‖orthonormalCoeff μ η f k‖ ^ 2) ≤
      C_f * (Nℓ : ℝ) ^ (-α) * (Real.logb 2 (Nℓ : ℝ)) ^ β :=
    (Real.sqrt_le_sqrt
      (bessel_Icc_tail_norm_orthonormalCoeff_sq_le hη hf (Nat.lt_succ_self Nℓ))).trans
      ((Real.sqrt_sq lpNorm_nonneg).le.trans (hL2 Nℓ hNℓ_ge2))
  have hb2 : √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖η k x‖ ^ 2) ≤
      C_η * (Kℓ : ℝ) ^ θ := by
    have hsub_basis : ∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖η k x‖ ^ 2 ≤
        C_η ^ 2 * (Kℓ : ℝ) ^ (2 * θ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ ↦ sq_nonneg _).trans
        (hbasis Kℓ hKℓ_ge1 x)
    calc √(∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ, ‖η k x‖ ^ 2)
        ≤ √(C_η ^ 2 * (Kℓ : ℝ) ^ (2 * θ)) := Real.sqrt_le_sqrt hsub_basis
      _ = C_η * (Kℓ : ℝ) ^ θ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCη, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hKℓ_pos.le]
          congr 2; ring
  have hlogNℓ_nn : 0 ≤ Real.logb 2 (Nℓ : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ Nℓ))
  have hlogNℓ : Real.logb 2 (Nℓ : ℝ) ≤ (ℓ + 1 : ℝ) * Real.logb 2 (N : ℝ) := by
    have hNℓ_eq : (Nℓ : ℝ) = (2 : ℝ) ^ ℓ * (N : ℝ) := by rw [← hNℓ_def]; push_cast; rfl
    rw [hNℓ_eq, Real.logb_mul (pow_ne_zero _ two_ne_zero) hN_pos.ne',
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    nlinarith
  have hlog_pow : (Real.logb 2 (Nℓ : ℝ)) ^ β ≤
      ((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β := by
    calc (Real.logb 2 (Nℓ : ℝ)) ^ β
        ≤ ((ℓ + 1 : ℝ) * Real.logb 2 (N : ℝ)) ^ β :=
          Real.rpow_le_rpow hlogNℓ_nn hlogNℓ hβ
      _ = ((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β :=
          Real.mul_rpow (Nat.cast_add_one_pos ℓ).le (by linarith)
  have hstep1 : ‖∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
        orthonormalCoeff μ η f k * η k x‖ ≤
      (C_f * (Nℓ : ℝ) ^ (-α) * (((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β)) *
        (C_η * (Kℓ : ℝ) ^ θ) := by
    calc ‖∑ k ∈ Finset.Icc (Nℓ + 1) Kℓ,
            orthonormalCoeff μ η f k * η k x‖
        ≤ (C_f * (Nℓ : ℝ) ^ (-α) * (Real.logb 2 (Nℓ : ℝ)) ^ β) *
            (C_η * (Kℓ : ℝ) ^ θ) :=
          hcs.trans (mul_le_mul hb1 hb2 (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hCf (Real.rpow_nonneg hNℓ_pos.le _))
              (Real.rpow_nonneg hlogNℓ_nn β)))
      _ ≤ (C_f * (Nℓ : ℝ) ^ (-α) * (((ℓ + 1 : ℝ) ^ β) * (Real.logb 2 (N : ℝ)) ^ β)) *
            (C_η * (Kℓ : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_pow
              (mul_nonneg hCf (Real.rpow_nonneg hNℓ_pos.le _)))
            (mul_nonneg hCη (Real.rpow_nonneg hKℓ_pos.le _))
  exact hstep1.trans_eq (dyadic_pointwise_shell_alg hNℓ_def hKℓ_def hN_pos)

/-- Dyadic uniform pointwise tail bound (`CDKU.tex`, lines 1490–1505): under the uniform basis
bound $\sum_{k=1}^\ell |\eta_k(x)|^2 \le C_\eta^2 \ell^{2\theta}$ (`eq:assum-uniform-bound`)
and $\|f - f_\ell\|_{L_2(\mu)} \le C_f \ell^{-\alpha} \log_2^\beta(\ell)$ ($\alpha > \theta$),
at any point $x \in D$ where $f_\ell(x) \to f(x)$ as $\ell \to \infty$,
$|f(x) - f_N(x)| \le C_f C_\infty N^{\theta - \alpha} \log_2^\beta(N)$ with
$C_\infty = C_\eta 2^{\theta + \beta} (1 + \sum_{\ell \ge 1} 2^{\ell(\theta - \alpha)} \ell^\beta)$.
-/
theorem dyadic_pointwise_tail_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η) {f : D → ℂ} (hf : MemLp f 2 μ)
    {N : ℕ} (hN : 2 ≤ N) {θ α β C_η C_f : ℝ} (_hθ_nn : 0 ≤ θ) (hαθ : θ < α) (hβ : 0 ≤ β)
    (hCη : 0 ≤ C_η) (hCf : 0 ≤ C_f)
    (hbasis : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : D,
      ∑ k ∈ Finset.Icc 1 ℓ, ‖η k x‖ ^ 2 ≤ C_η ^ 2 * (ℓ : ℝ) ^ (2 * θ))
    (hL2 : ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
        C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ β)
    {x : D} (htend : Tendsto (fun ℓ ↦ orthonormalPartialSum μ η ℓ f x) atTop (𝓝 (f x))) :
    let seriesInf := ∑' j : ℕ, (2 : ℝ) ^ ((θ - α) * ((j + 1 : ℕ) : ℝ)) *
      ((j + 1 : ℕ) : ℝ) ^ β
    let C_inf := C_η * (2 : ℝ) ^ (θ + β) * (1 + seriesInf)
    ‖f x - orthonormalPartialSum μ η N f x‖ ≤
      C_f * C_inf * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β := by
  dsimp only
  generalize hS_def : (∑' j : ℕ, (2 : ℝ) ^ ((θ - α) * ((j + 1 : ℕ) : ℝ)) *
    ((j + 1 : ℕ) : ℝ) ^ β) = seriesInf
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hN_pos).mpr hN_ge2
  have hseries_nn : 0 ≤ seriesInf := by rw [← hS_def]; exact tsum_nonneg fun j ↦ by positivity
  have hpref_inf_nn : 0 ≤ C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) *
      (Real.logb 2 (N : ℝ)) ^ β :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hCf hCη) (Real.rpow_nonneg two_pos.le _))
        (Real.rpow_nonneg hN_pos.le _))
      (Real.rpow_nonneg (by linarith) _)
  have hL_bound : ∀ L : ℕ,
      ‖orthonormalPartialSum μ η (2 ^ L * N) f x - orthonormalPartialSum μ η N f x‖ ≤
        C_f * (C_η * (2 : ℝ) ^ (θ + β) * (1 + seriesInf)) *
          (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β := by
    intro L
    have htelescope : orthonormalPartialSum μ η (2 ^ L * N) f x -
          orthonormalPartialSum μ η N f x =
        ∑ ℓ ∈ Finset.range L,
          ∑ k ∈ Finset.Icc (2 ^ ℓ * N + 1) (2 ^ (ℓ + 1) * N),
            orthonormalCoeff μ η f k * η k x := by
      induction L with
      | zero => simp
      | succ L' ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsplit : orthonormalPartialSum μ η (2 ^ (L' + 1) * N) f x =
            orthonormalPartialSum μ η (2 ^ L' * N) f x +
              ∑ k ∈ Finset.Icc (2 ^ L' * N + 1) (2 ^ (L' + 1) * N),
                orthonormalCoeff μ η f k * η k x := by
          simp only [orthonormalPartialSum_def]
          have h1 : 1 ≤ 2 ^ L' * N := by have : 1 ≤ 2 ^ L' := Nat.one_le_two_pow; nlinarith
          have h2 : 2 ^ L' * N ≤ 2 ^ (L' + 1) * N := by
            rw [pow_succ]; nlinarith
          have hdisj : Disjoint (Finset.Icc 1 (2 ^ L' * N))
              (Finset.Icc (2 ^ L' * N + 1) (2 ^ (L' + 1) * N)) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
              simp only [Finset.mem_Icc] at hk1 hk2; omega
          have hunion : Finset.Icc 1 (2 ^ L' * N) ∪
              Finset.Icc (2 ^ L' * N + 1) (2 ^ (L' + 1) * N) =
              Finset.Icc 1 (2 ^ (L' + 1) * N) := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsplit]; ring
    rw [htelescope]
    have hgeom_inf : ∑ ℓ ∈ Finset.range L,
        (2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ β) ≤
        (2 : ℝ) ^ β * (1 + seriesInf) := by
      rw [← hS_def]
      exact sum_range_two_rpow_mul_rpow_le (by linarith) hβ L
    calc ‖∑ ℓ ∈ Finset.range L,
            ∑ k ∈ Finset.Icc (2 ^ ℓ * N + 1) (2 ^ (ℓ + 1) * N),
              orthonormalCoeff μ η f k * η k x‖
        ≤ ∑ ℓ ∈ Finset.range L,
            ‖∑ k ∈ Finset.Icc (2 ^ ℓ * N + 1) (2 ^ (ℓ + 1) * N),
              orthonormalCoeff μ η f k * η k x‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ Finset.range L,
            C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β *
              ((2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ β)) :=
          Finset.sum_le_sum fun ℓ _ ↦
            dyadic_pointwise_shell_le hη hf hN hβ hCη hCf hbasis hL2 x ℓ
      _ = C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β *
            ∑ ℓ ∈ Finset.range L,
              (2 : ℝ) ^ ((θ - α) * (ℓ : ℝ)) * ((ℓ + 1 : ℝ) ^ β) := by
          rw [← Finset.mul_sum]
      _ ≤ C_f * C_η * (2 : ℝ) ^ θ * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β *
            ((2 : ℝ) ^ β * (1 + seriesInf)) :=
          mul_le_mul_of_nonneg_left hgeom_inf hpref_inf_nn
      _ = C_f * (C_η * (2 : ℝ) ^ (θ + β) * (1 + seriesInf)) *
            (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β := by
          rw [Real.rpow_add two_pos]; ring
  have hsub_tend : Tendsto (fun L : ℕ ↦
      ‖orthonormalPartialSum μ η (2 ^ L * N) f x - orthonormalPartialSum μ η N f x‖)
      atTop (𝓝 ‖f x - orthonormalPartialSum μ η N f x‖) := by
    have hidx : Tendsto (fun L : ℕ ↦ 2 ^ L * N) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun L hL ↦ ?_⟩
      have h1 : b ≤ 2 ^ L := hL.trans (Nat.le_of_lt Nat.lt_two_pow_self)
      nlinarith
    exact ((htend.comp hidx).sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto hsub_tend tendsto_const_nhds (Filter.Eventually.of_forall hL_bound)

end DyadicBounds

/-! ### Remark 27 and Theorem 21 -/

section MainRates

private lemma lpNorm_two_add_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpNorm (f + g) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ := by
  have := hf.aestronglyMeasurable
  have := hg.aestronglyMeasurable
  simp only [lpNorm]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (p := 2) (μ := μ) one_le_two)).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

/-- Remark 27 (`CDKU.tex`, `\label{rem:uniform-decay}`, lines 1521–1527): fixing $t > 1/2$, $p > 1$,
and truncating at $N = \lceil m^p \rceil$, an $L_2$-decay bound
$\|f - f_\ell\|_2 \le C_f \ell^{-\alpha}$ with $\alpha > t$ together with a uniform truncation
bound $\|f - f_N\|_\infty \le C_\infty N^{-\alpha/p}$ yields $\|f - \tilde f\|_2 \le C m^{-\alpha}$
without requiring the uniform basis assumption `eq:assum-uniform-bound`. -/
theorem truncation_rate_of_uniform_decay {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsProbabilityMeasure μ] {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η)
    {m : ℕ} (hm : 2 ≤ m) {t p α C_f C_inf : ℝ} (ht : 1 / 2 < t) (hp : 1 < p)
    (hαt : t < α) (hCf : 0 ≤ C_f) (hCinf : 0 ≤ C_inf)
    (hconst : ∃ c₀ : Fin m → ℂ, ∀ x : D, ∑ i : Fin m, c₀ i * η (i.1 + 1) x = 1) :
    let N : ℕ := Nat.ceil ((m : ℝ) ^ p)
    let V_fun : Submodule ℂ (D → ℂ) :=
      Submodule.span ℂ (Set.range fun i : Fin m ↦ η (i.1 + 1))
    ∃ (x : Fin (2 * m) → D) (w : Fin (2 * m) → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ f : D → ℂ,
        MemLp f 2 μ →
        Memℓp (fun d ↦ f d - orthonormalPartialSum μ η N f d) ∞ →
        (∀ ℓ : ℕ, 2 ≤ ℓ →
          lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤ C_f * (ℓ : ℝ) ^ (-α)) →
        supNorm (fun d ↦ f d - orthonormalPartialSum μ η N f d) ≤ C_inf * (N : ℝ) ^ (-α / p) →
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
        let seriesH := ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ))
        let C_H := (2 : ℝ) ^ t * √(1 + seriesH)
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          (C_f + 16 * √(2 * t / (t - 1 / 2)) * (2 * C_f * C_H + C_inf)) * (m : ℝ) ^ (-α) := by
  intro N V_fun
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have hmp_gt : (m : ℝ) < (m : ℝ) ^ p := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (m : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt hm1 hp
  have hmN : m < N := by
    have hle : (m : ℝ) ^ p ≤ N := Nat.le_ceil _
    have hlt : (m : ℝ) < N := hmp_gt.trans_le hle
    exact_mod_cast hlt
  have hN_ge2 : 2 ≤ N := by omega
  let α₀ : ℝ := 2 * t - 1 / 2
  have hα₀ : (1 / 2 : ℝ) < α₀ := by dsimp [α₀]; linarith
  have ht_eq : (α₀ + (1 / 2 : ℝ)) / 2 = t := by dsimp [α₀]; ring
  obtain ⟨x, w, hw, hrec⟩ :=
    truncation_noisy_recovery_bound (μ := μ) (η := η) hη (N := N) hm hmN le_rfl hα₀ hconst
  refine ⟨x, w, hw, fun f hf_l2 hfN_bdd hL2 hLinf ↦ ?_⟩
  let fN := orthonormalPartialSum μ η N f
  let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
  have hrec' := hrec f
  dsimp only at hrec'
  rw [ht_eq] at hrec'
  have hratio : 2 * α₀ / (α₀ - 1 / 2) ≤ 2 * t / (t - 1 / 2) := by
    dsimp [α₀]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hL2_beta0 : ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
        C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ (0 : ℝ) := by
    intro ℓ hℓ; simpa using hL2 ℓ hℓ
  have htail_H :=
    truncated_rkhsNorm_tail_le hη hf_l2 (N := N) hm (by linarith) hαt le_rfl hCf hL2_beta0
  dsimp only at htail_H
  simp only [add_zero, mul_zero, Real.rpow_zero, mul_one] at htail_H
  have hN_rpow : (N : ℝ) ^ (-α / p) ≤ (m : ℝ) ^ (-α) := by
    have hN_ge : (m : ℝ) ^ p ≤ N := Nat.le_ceil _
    calc (N : ℝ) ^ (-α / p)
        ≤ ((m : ℝ) ^ p) ^ (-α / p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by
            have : 0 < α := by linarith
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr this.le) (by linarith))
      _ = (m : ℝ) ^ (-α) := by
          rw [← Real.rpow_mul hm_pos.le]; congr 1; field_simp
  have hN_rpow_a : (N : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmN.le) (by linarith)
  have hL2_N : lpNorm (fun d ↦ f d - fN d) 2 μ ≤ C_f * (m : ℝ) ^ (-α) :=
    (hL2 N hN_ge2).trans (mul_le_mul_of_nonneg_left hN_rpow_a hCf)
  have hLinf_m : (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) ≤ C_inf * (m : ℝ) ^ (-α) := by
    have hpt : (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) ≤ supNorm (fun d ↦ f d - fN d) :=
      ciSup_le fun i ↦ norm_apply_le_supNorm hfN_bdd (x i)
    exact hpt.trans (hLinf.trans (mul_le_mul_of_nonneg_left hN_rpow hCinf))
  have hf_sub_mem : MemLp (fun d ↦ f d - fN d) 2 μ := by
    have hps_eq : fN = ∑ k ∈ Finset.Icc 1 N, orthonormalCoeff μ η f k • η k := by
      ext d; simp [fN, orthonormalPartialSum_def, smul_eq_mul]
    refine hf_l2.sub ?_; rw [hps_eq]
    exact memLp_finset_sum_fun _ fun k hk ↦
      (hη.memLp_two k (Finset.mem_Icc.mp hk).1).const_smul _
  have hfN_sub_mem : MemLp (fun d ↦ fN d - fTilde d) 2 μ := by
    have hps_eq : fN = ∑ k ∈ Finset.Icc 1 N, orthonormalCoeff μ η f k • η k := by
      ext d; simp [fN, orthonormalPartialSum_def, smul_eq_mul]
    have hps_mem : MemLp fN 2 μ := by
      rw [hps_eq]; exact memLp_finset_sum_fun _ fun k hk ↦
        (hη.memLp_two k (Finset.mem_Icc.mp hk).1).const_smul _
    have hfTilde_mem : MemLp fTilde 2 μ := by
      have hmemV : fTilde ∈ V_fun := weightedLeastSquares_mem V_fun x w _
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) MemLp.zero
        (fun a b _ _ ha hb ↦ ha.add hb) (fun c a _ ha ↦ ha.const_smul c) hmemV
      subst hi; exact hη.memLp_two (i.1 + 1) (Nat.succ_pos _)
    exact hps_mem.sub hfTilde_mem
  have htri : lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
      lpNorm (fun d ↦ f d - fN d) 2 μ + lpNorm (fun d ↦ fN d - fTilde d) 2 μ := by
    have hsplit : (fun d ↦ f d - fTilde d) = (fun d ↦ f d - fN d) + (fun d ↦ fN d - fTilde d) := by
      ext d; simp
    rw [hsplit]
    exact lpNorm_two_add_le hf_sub_mem hfN_sub_mem
  have hmt_prod : (m : ℝ) ^ (-t) * (m : ℝ) ^ (t - α) = (m : ℝ) ^ (-α) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have h2_bound : 2 * (m : ℝ) ^ (-t) *
      √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) +
      (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) ≤
      (2 * C_f * ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) +
        C_inf) * (m : ℝ) ^ (-α) := by
    calc 2 * (m : ℝ) ^ (-t) *
          √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) +
          (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖)
        ≤ 2 * (m : ℝ) ^ (-t) *
            (C_f * ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) *
              (m : ℝ) ^ (t - α)) + C_inf * (m : ℝ) ^ (-α) :=
          add_le_add (mul_le_mul_of_nonneg_left htail_H (by positivity)) hLinf_m
      _ = 2 * C_f *
            ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) *
            ((m : ℝ) ^ (-t) * (m : ℝ) ^ (t - α)) + C_inf * (m : ℝ) ^ (-α) := by ring
      _ = (2 * C_f *
            ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) +
            C_inf) * (m : ℝ) ^ (-α) := by rw [hmt_prod]; ring
  calc lpNorm (fun d ↦ f d - fTilde d) 2 μ
      ≤ lpNorm (fun d ↦ f d - fN d) 2 μ + lpNorm (fun d ↦ fN d - fTilde d) 2 μ := htri
    _ ≤ C_f * (m : ℝ) ^ (-α) +
          16 * √(2 * t / (t - 1 / 2)) *
            (2 * (m : ℝ) ^ (-t) *
              √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) +
              ⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) :=
        add_le_add hL2_N (hrec'.trans (by
          gcongr
          exact add_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)))
    _ ≤ C_f * (m : ℝ) ^ (-α) +
          16 * √(2 * t / (t - 1 / 2)) *
            ((2 * C_f *
              ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) +
              C_inf) * (m : ℝ) ^ (-α)) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left h2_bound
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.sqrt_nonneg _))) _
    _ = (C_f + 16 * √(2 * t / (t - 1 / 2)) *
          (2 * C_f *
            ((2 : ℝ) ^ t * √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)))) +
            C_inf)) * (m : ℝ) ^ (-α) := by ring

/-- Theorem 21 (`CDKU.tex`, `\label{thm:constructive}`, lines 1223–1243 & 1443–1519):
for $m \ge 2$, $n = 2m$, $\alpha_0 > \theta \ge 1/2$,
$N = \lceil m^{\alpha_0 / (\alpha_0 - \theta)} \rceil$, an $L_2(D, \mu)$-orthonormal system
$(\eta_k)_{k \ge 1}$ with $1 \in \mathrm{span}\{\eta_1, \dots, \eta_m\}$ and
$\sum_{k=1}^\ell |\eta_k(x)|^2 \le C_\eta^2 \ell^{2\theta}$, there exist $2m$ sample points
$x_1, \dots, x_{2m} \in D$ and positive weights $w_1, \dots, w_{2m} > 0$ (which Algorithm 1
produces in expected $O((c + N n) n^2)$ time via `christoffel_two_mul_acceptance_and_budget_bounds`)
such that for every $f \in L_2(D, \mu)$ satisfying
$\|f - f_\ell\|_{L_2(\mu)} \le C_f \ell^{-\alpha} \log_2^\beta(\ell)$ ($\alpha \ge \alpha_0$,
$\beta \ge 0$) and pointwise convergence $f(x_i) = \lim_{\ell \to \infty} f_\ell(x_i)$ for
$1 \le i \le 2m$, the weighted least-squares approximant
$\tilde f \in \mathrm{span}\{\eta_1, \dots, \eta_m\}$ satisfies
$\|f - \tilde f\|_{L_2(\mu)} \le C_f C m^{-\alpha} \log_2^\beta(m)$. -/
theorem constructive_sampling_recovery {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsProbabilityMeasure μ] {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η)
    {m : ℕ} (hm : 2 ≤ m) {α₀ θ C_η : ℝ} (hθ : 1 / 2 ≤ θ) (hα₀ : θ < α₀) (hCη : 0 ≤ C_η)
    (hbasis : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : D,
      ∑ k ∈ Finset.Icc 1 ℓ, ‖η k x‖ ^ 2 ≤ C_η ^ 2 * (ℓ : ℝ) ^ (2 * θ))
    (hconst : ∃ c₀ : Fin m → ℂ, ∀ x : D, ∑ i : Fin m, c₀ i * η (i.1 + 1) x = 1) :
    let V_fun : Submodule ℂ (D → ℂ) :=
      Submodule.span ℂ (Set.range fun i : Fin m ↦ η (i.1 + 1))
    ∃ (x : Fin (2 * m) → D) (w : Fin (2 * m) → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ {f : D → ℂ} {α β C_f : ℝ},
        MemLp f 2 μ →
        α₀ ≤ α →
        0 ≤ β →
        0 ≤ C_f →
        (∀ ℓ : ℕ, 2 ≤ ℓ →
          lpNorm (fun d ↦ f d - orthonormalPartialSum μ η ℓ f d) 2 μ ≤
            C_f * (ℓ : ℝ) ^ (-α) * (Real.logb 2 (ℓ : ℝ)) ^ β) →
        (∀ i : Fin (2 * m),
          Tendsto (fun ℓ ↦ orthonormalPartialSum μ η ℓ f (x i)) atTop (𝓝 (f (x i)))) →
        let t : ℝ := (α₀ + θ) / 2
        let C_H : ℝ := (2 : ℝ) ^ (t + β) *
          √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ^ (2 * β))
        let C_inf : ℝ := C_η * (2 : ℝ) ^ (θ + β) *
          (1 + ∑' j : ℕ, (2 : ℝ) ^ ((θ - α) * ((j + 1 : ℕ) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ^ β)
        let C : ℝ := (1 + 32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2)
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
        lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
          C_f * C * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
  intro V_fun
  let N : ℕ := Nat.ceil ((m : ℝ) ^ (α₀ / (α₀ - θ)))
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have hαθ_pos : 0 < α₀ - θ := sub_pos.mpr hα₀
  have hθ_pos : 0 < θ := by linarith
  have hα₀_pos : 0 < α₀ := by linarith
  let p₀ : ℝ := α₀ / (α₀ - θ)
  have hp₀_gt1 : 1 < p₀ := by dsimp [p₀]; rw [one_lt_div hαθ_pos]; linarith
  have hmp_gt : (m : ℝ) < (m : ℝ) ^ p₀ := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (m : ℝ) ^ p₀ := Real.rpow_lt_rpow_of_exponent_lt hm1 hp₀_gt1
  have hmN : m < N := by
    have hle : (m : ℝ) ^ p₀ ≤ N := Nat.le_ceil _
    exact_mod_cast (hmp_gt.trans_le hle)
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  obtain ⟨x, w, hw, hrec⟩ :=
    truncation_noisy_recovery_bound (μ := μ) (η := η) hη (N := N) hm hmN hθ hα₀ hconst
  refine ⟨x, w, hw, fun {f α β C_f} hf_l2 hα hβ hCf hL2 htend ↦ ?_⟩
  let t : ℝ := (α₀ + θ) / 2
  let fN := orthonormalPartialSum μ η N f
  let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
  let C_H : ℝ := (2 : ℝ) ^ (t + β) *
    √(1 + ∑' j : ℕ, (2 : ℝ) ^ (-2 * (α - t) * ((j + 1 : ℕ) : ℝ)) *
      ((j + 1 : ℕ) : ℝ) ^ (2 * β))
  let C_inf : ℝ := C_η * (2 : ℝ) ^ (θ + β) *
    (1 + ∑' j : ℕ, (2 : ℝ) ^ ((θ - α) * ((j + 1 : ℕ) : ℝ)) *
      ((j + 1 : ℕ) : ℝ) ^ β)
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hαt : t < α := by dsimp [t]; linarith
  have hαθ : θ < α := by linarith
  have hα_pos : 0 < α := by linarith
  have hrec' := hrec f
  dsimp only at hrec'
  have htail_H : √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) ≤
      C_f * C_H * (m : ℝ) ^ (t - α) * (Real.logb 2 (m : ℝ)) ^ β :=
    truncated_rkhsNorm_tail_le hη hf_l2 (N := N) hm ht_pos hαt hβ hCf hL2
  have hpt_sup : (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) ≤
      C_f * C_inf * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β :=
    ciSup_le fun i ↦ dyadic_pointwise_tail_le hη hf_l2 hN_ge2 hθ_pos.le hαθ hβ hCη hCf hbasis hL2
      (htend i)
  have hN_rpow_θa : (N : ℝ) ^ (θ - α) ≤ (m : ℝ) ^ (-α) := by
    have hN_ge : (m : ℝ) ^ p₀ ≤ N := Nat.le_ceil _
    calc (N : ℝ) ^ (θ - α)
        ≤ ((m : ℝ) ^ p₀) ^ (θ - α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith)
      _ = (m : ℝ) ^ (p₀ * (θ - α)) := (Real.rpow_mul hm_pos.le _ _).symm
      _ ≤ (m : ℝ) ^ (-α) := by
          refine Real.rpow_le_rpow_of_exponent_le hm1.le ?_
          dsimp [p₀]
          rw [div_mul_eq_mul_div, div_le_iff₀ hαθ_pos]
          nlinarith
  have hN_rpow_a : (N : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmN.le) (by linarith)
  have hlogm_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hm_pos).mpr hm_ge2
  have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ (2 * p₀) * Real.logb 2 (m : ℝ) := by
    have hN_le_two_mul : (N : ℝ) ≤ (m : ℝ) ^ (2 * p₀) := by
      have hceil_lt : (N : ℝ) < (m : ℝ) ^ p₀ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ p₀ := by linarith
      calc (N : ℝ) ≤ (m : ℝ) ^ p₀ + 1 := hceil_lt.le
        _ ≤ 2 * (m : ℝ) ^ p₀ := by linarith
        _ ≤ (m : ℝ) * (m : ℝ) ^ p₀ := mul_le_mul_of_nonneg_right hm_ge2 (by positivity)
        _ = (m : ℝ) ^ (1 + p₀) := by
            rw [Real.rpow_add hm_pos, Real.rpow_one]
        _ ≤ (m : ℝ) ^ (2 * p₀) :=
            Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith)
    calc Real.logb 2 (N : ℝ)
        ≤ Real.logb 2 ((m : ℝ) ^ (2 * p₀)) :=
          (Real.logb_le_logb one_lt_two hN_pos (by positivity)).mpr hN_le_two_mul
      _ = (2 * p₀) * Real.logb 2 (m : ℝ) := by
          simp only [Real.logb, Real.log_rpow hm_pos]; ring
  have hlogN_pow : (Real.logb 2 (N : ℝ)) ^ β ≤
      (2 * α₀ / (α₀ - θ)) ^ β * (Real.logb 2 (m : ℝ)) ^ β := by
    have h2p₀ : 2 * p₀ = 2 * α₀ / (α₀ - θ) := by dsimp [p₀]; ring
    calc (Real.logb 2 (N : ℝ)) ^ β
        ≤ ((2 * p₀) * Real.logb 2 (m : ℝ)) ^ β := Real.rpow_le_rpow hlogN_nn hlogN_le hβ
      _ = (2 * α₀ / (α₀ - θ)) ^ β * (Real.logb 2 (m : ℝ)) ^ β := by
          rw [h2p₀, Real.mul_rpow (by positivity) (by linarith)]
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  have hCinf_nn : 0 ≤ C_inf := by
    dsimp [C_inf]
    have : 0 ≤ ∑' j : ℕ, (2 : ℝ) ^ ((θ - α) * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ β :=
      tsum_nonneg fun j ↦ by positivity
    positivity
  have hratio_ge2 : 2 ≤ 2 * α₀ / (α₀ - θ) := by
    rw [le_div_iff₀ hαθ_pos]; linarith
  have hratio_ge1 : 1 ≤ (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hratio_split : √(2 * α₀ / (α₀ - θ)) * (2 * α₀ / (α₀ - θ)) ^ β =
      (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hL2_N : lpNorm (fun d ↦ f d - fN d) 2 μ ≤
      C_f * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
    calc lpNorm (fun d ↦ f d - fN d) 2 μ
        ≤ C_f * (N : ℝ) ^ (-α) * (Real.logb 2 (N : ℝ)) ^ β := hL2 N hN_ge2
      _ ≤ C_f * (m : ℝ) ^ (-α) *
            ((2 * α₀ / (α₀ - θ)) ^ β * (Real.logb 2 (m : ℝ)) ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_rpow_a hCf) hlogN_pow
            (Real.rpow_nonneg hlogN_nn β) (by positivity)
      _ = C_f * (2 * α₀ / (α₀ - θ)) ^ β * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by ring
      _ ≤ C_f * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
          have hpow_le : (2 * α₀ / (α₀ - θ)) ^ β ≤ (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          gcongr
  have hmt_prod : (m : ℝ) ^ (-t) * (m : ℝ) ^ (t - α) = (m : ℝ) ^ (-α) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hrec_m : lpNorm (fun d ↦ fN d - fTilde d) 2 μ ≤
      C_f * ((32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2)) *
        (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
    have hterm1 : 2 * (m : ℝ) ^ (-t) *
          √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) ≤
        2 * C_f * C_H * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
      calc 2 * (m : ℝ) ^ (-t) *
            √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2)
          ≤ 2 * (m : ℝ) ^ (-t) * (C_f * C_H * (m : ℝ) ^ (t - α) * (Real.logb 2 (m : ℝ)) ^ β) :=
            mul_le_mul_of_nonneg_left htail_H (by positivity)
        _ = 2 * C_f * C_H * ((m : ℝ) ^ (-t) * (m : ℝ) ^ (t - α)) * (Real.logb 2 (m : ℝ)) ^ β := by
            ring
        _ = 2 * C_f * C_H * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by rw [hmt_prod]
    have hterm2 : (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) ≤
        C_f * C_inf * (2 * α₀ / (α₀ - θ)) ^ β * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
      calc (⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖)
          ≤ C_f * C_inf * (N : ℝ) ^ (θ - α) * (Real.logb 2 (N : ℝ)) ^ β := hpt_sup
        _ ≤ C_f * C_inf * (m : ℝ) ^ (-α) * ((2 * α₀ / (α₀ - θ)) ^ β * (Real.logb 2 (m : ℝ)) ^ β) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_rpow_θa (mul_nonneg hCf hCinf_nn)) hlogN_pow
              (Real.rpow_nonneg hlogN_nn β) (mul_nonneg (mul_nonneg hCf hCinf_nn) (by positivity))
        _ = C_f * C_inf * (2 * α₀ / (α₀ - θ)) ^ β * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
            ring
    have h1_le_beta : 1 ≤ (2 * α₀ / (α₀ - θ)) ^ β :=
      Real.one_le_rpow (by linarith) hβ
    have hterm1' : 2 * C_f * C_H * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β ≤
        2 * C_f * C_H * (2 * α₀ / (α₀ - θ)) ^ β * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
      calc 2 * C_f * C_H * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β
          = 2 * C_f * C_H * 1 * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by ring
        _ ≤ 2 * C_f * C_H * (2 * α₀ / (α₀ - θ)) ^ β * (m : ℝ) ^ (-α) *
              (Real.logb 2 (m : ℝ)) ^ β := by
            gcongr
    calc lpNorm (fun d ↦ fN d - fTilde d) 2 μ
        ≤ 16 * √(2 * α₀ / (α₀ - θ)) *
            (2 * (m : ℝ) ^ (-t) *
              √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2) +
              ⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) := hrec'
      _ ≤ 16 * √(2 * α₀ / (α₀ - θ)) *
            ((2 * C_f * C_H + C_f * C_inf) * (2 * α₀ / (α₀ - θ)) ^ β *
              (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hterm1.trans hterm1', hterm2]
      _ = C_f * ((32 * C_H + 16 * C_inf) * (√(2 * α₀ / (α₀ - θ)) * (2 * α₀ / (α₀ - θ)) ^ β)) *
            (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by ring
      _ = C_f * ((32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2)) *
            (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by rw [hratio_split]
  have hf_sub_mem : MemLp (fun d ↦ f d - fN d) 2 μ := by
    have hps_eq : fN = ∑ k ∈ Finset.Icc 1 N, orthonormalCoeff μ η f k • η k := by
      ext d; simp [fN, orthonormalPartialSum_def, smul_eq_mul]
    refine hf_l2.sub ?_; rw [hps_eq]
    exact memLp_finset_sum_fun _ fun k hk ↦
      (hη.memLp_two k (Finset.mem_Icc.mp hk).1).const_smul _
  have hfN_sub_mem : MemLp (fun d ↦ fN d - fTilde d) 2 μ := by
    have hps_eq : fN = ∑ k ∈ Finset.Icc 1 N, orthonormalCoeff μ η f k • η k := by
      ext d; simp [fN, orthonormalPartialSum_def, smul_eq_mul]
    have hps_mem : MemLp fN 2 μ := by
      rw [hps_eq]; exact memLp_finset_sum_fun _ fun k hk ↦
        (hη.memLp_two k (Finset.mem_Icc.mp hk).1).const_smul _
    have hfTilde_mem : MemLp fTilde 2 μ := by
      have hmemV : fTilde ∈ V_fun := weightedLeastSquares_mem V_fun x w _
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) MemLp.zero
        (fun a b _ _ ha hb ↦ ha.add hb) (fun c a _ ha ↦ ha.const_smul c) hmemV
      subst hi; exact hη.memLp_two (i.1 + 1) (Nat.succ_pos _)
    exact hps_mem.sub hfTilde_mem
  have htri : lpNorm (fun d ↦ f d - fTilde d) 2 μ ≤
      lpNorm (fun d ↦ f d - fN d) 2 μ + lpNorm (fun d ↦ fN d - fTilde d) 2 μ := by
    have hsplit : (fun d ↦ f d - fTilde d) = (fun d ↦ f d - fN d) + (fun d ↦ fN d - fTilde d) := by
      ext d; simp
    rw [hsplit]
    exact lpNorm_two_add_le hf_sub_mem hfN_sub_mem
  calc lpNorm (fun d ↦ f d - fTilde d) 2 μ
      ≤ lpNorm (fun d ↦ f d - fN d) 2 μ + lpNorm (fun d ↦ fN d - fTilde d) 2 μ := htri
    _ ≤ C_f * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2) * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β +
          C_f * ((32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2)) *
            (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := add_le_add hL2_N hrec_m
    _ = C_f * ((1 + 32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - θ)) ^ (β + 1 / 2)) *
          (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by ring

end MainRates

end Papers.arxiv_2602_18719
