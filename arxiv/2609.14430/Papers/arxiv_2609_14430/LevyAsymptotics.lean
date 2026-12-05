module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14430.LevyLaw

/-!
# Characteristic-Function Decomposition and Remainder Asymptotics for Lemma 2.5

This module proves the three-term decomposition $\psi_{\xi_1}(t / (N 2^N)) = I_1 + I_2 + I_3$ at
the cutoff $M_N = \lfloor N / 2 + \sqrt{\log N}\rfloor$ and establishes the little-$o(2^{-N})$
asymptotics of the tail sum $I_1$ and quadratic Taylor remainder $I_2$, together with the
closed-form evaluation of $I_3$, used in the proof of Lemma 2.5 of Adam Osękowski
(`arXiv:2609.14430`).

## Main declarations

* `Papers.arxiv_2609_14430.osekowskiCutoff`, `Papers.arxiv_2609_14430.osekowskiCutoff_le`:
  truncation threshold $M_N = \lfloor N / 2 + \sqrt{\log N}\rfloor \le N$.
* `Papers.arxiv_2609_14430.osekowskiTermI1`, `Papers.arxiv_2609_14430.osekowskiTermI2`,
  `Papers.arxiv_2609_14430.osekowskiTermI3`,
  `Papers.arxiv_2609_14430.osekowskiXiCharFun_eq_add_terms`: three-term decomposition of
  $\psi_{\xi_1}(t / (N 2^N))$.
* `Papers.arxiv_2609_14430.norm_osekowskiTermI1_le`,
  `Papers.arxiv_2609_14430.osekowskiTermI1_isLittleO`: tail bound $I_1 = o(2^{-N})$.
* `Papers.arxiv_2609_14430.norm_exp_ofReal_mul_I_sub_one_sub_le_sq`,
  `Papers.arxiv_2609_14430.norm_osekowskiTermI2_le`,
  `Papers.arxiv_2609_14430.osekowskiTermI2_isLittleO`: quadratic Taylor remainder bound
  $\|e^{ix} - 1 - ix\| \le x^2$ and $I_2 = o(2^{-N})$.
* `Papers.arxiv_2609_14430.osekowskiTermI3_eq`,
  `Papers.arxiv_2609_14430.osekowskiRemainder`,
  `Papers.arxiv_2609_14430.osekowskiXiCharFun_eq_one_add_remainder_div`: closed-form evaluation of
  $I_3$ and normalized remainder decomposition $\psi_{\xi_1}(t/(N 2^N)) = 1 + r_N(t)/2^N$.

## Source correspondence

* `weak_square_example.tex`, Section 2.2, Proof of Lemma 2.5 (lines 403–421):
  `osekowskiCutoff`, `osekowskiTermI1`, `osekowskiTermI2`, `osekowskiTermI3`,
  `osekowskiXiCharFun_eq_add_terms`, `norm_osekowskiTermI1_le`, `osekowskiTermI1_isLittleO`,
  `norm_exp_ofReal_mul_I_sub_one_sub_le_sq`, `norm_osekowskiTermI2_le`,
  `osekowskiTermI2_isLittleO`, `osekowskiTermI3_eq`, `osekowskiRemainder`,
  `osekowskiXiCharFun_eq_one_add_remainder_div`.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2609_14430

/-- Truncation cutoff $M_N = \lfloor N / 2 + \sqrt{\log N}\rfloor$ separating the tail sum $I_1$
from the Taylor-expanded bulk $I_2 + I_3$. -/
noncomputable def osekowskiCutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / 2 + Real.sqrt (Real.log N)⌋₊

lemma osekowskiCutoff_def (N : ℕ) :
    osekowskiCutoff N = ⌊(N : ℝ) / 2 + Real.sqrt (Real.log N)⌋₊ := by
  rfl

/-- For every $N \in \mathbb{N}$, the cutoff `osekowskiCutoff N` satisfies
`osekowskiCutoff N ≤ N`. -/
theorem osekowskiCutoff_le (N : ℕ) : osekowskiCutoff N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [osekowskiCutoff_def]
  · rw [osekowskiCutoff_def]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog : Real.log N ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_pos
    have hsq : Real.log N ≤ ((N : ℝ) / 2) ^ 2 := by
      have hdiff : 0 ≤ ((N : ℝ) - 2) ^ 2 / 4 := by positivity
      linarith
    have hsqrt : Real.sqrt (Real.log N) ≤ (N : ℝ) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    exact Nat.floor_le_of_le (by linarith)

/-- Tail term $I_1(N, t)$ summing over indices $M_N < n \le N$ in $\psi_{\xi_1}(t / (N 2^N))$. -/
noncomputable def osekowskiTermI1 (N : ℕ) (t : ℝ) : ℂ :=
  (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
    ∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N,
      (4 : ℂ)⁻¹ ^ n *
        Complex.exp (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)

lemma osekowskiTermI1_def (N : ℕ) (t : ℝ) :
    osekowskiTermI1 N t =
      (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
        ∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N,
          (4 : ℂ)⁻¹ ^ n *
            Complex.exp
              (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Quadratic Taylor-remainder sum $I_2(N, t)$ over $1 \le n \le M_N$ in
$\psi_{\xi_1}(t / (N 2^N))$. -/
noncomputable def osekowskiTermI2 (N : ℕ) (t : ℝ) : ℂ :=
  (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
    ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
      (4 : ℂ)⁻¹ ^ n *
        (Complex.exp (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) -
          1 - ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)

lemma osekowskiTermI2_def (N : ℕ) (t : ℝ) :
    osekowskiTermI2 N t =
      (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
        ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℂ)⁻¹ ^ n *
            (Complex.exp
                (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) -
              1 - ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Linearized main-term sum $I_3(N, t)$ over $1 \le n \le M_N$ in
$\psi_{\xi_1}(t / (N 2^N))$. -/
noncomputable def osekowskiTermI3 (N : ℕ) (t : ℝ) : ℂ :=
  (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
    ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
      (4 : ℂ)⁻¹ ^ n *
        (1 + ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)

lemma osekowskiTermI3_def (N : ℕ) (t : ℝ) :
    osekowskiTermI3 N t =
      (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
        ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℂ)⁻¹ ^ n *
            (1 + ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma Icc_split_at_cutoff {M N : ℕ} (hMN : M ≤ N) :
    Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N ∧
      Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega

/-- Decomposition $\psi_{\xi_1}(t / (N 2^N)) = I_1 + I_2 + I_3$. -/
theorem osekowskiXiCharFun_eq_add_terms (N : ℕ) (t : ℝ) :
    osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N)) =
      osekowskiTermI1 N t + osekowskiTermI2 N t + osekowskiTermI3 N t := by
  obtain ⟨hunion, hdisj⟩ := Icc_split_at_cutoff (osekowskiCutoff_le N)
  rw [osekowskiXiCharFun_def, osekowskiTermI1_def, osekowskiTermI2_def, osekowskiTermI3_def]
  rw [hunion, Finset.sum_union hdisj, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ x ∈ Finset.Icc 1 (osekowskiCutoff N),
        ((4 : ℂ)⁻¹ ^ x *
            (Complex.exp
                ((4 : ℂ) ^ (x - 1) * ↑(t / ((N : ℝ) * (2 : ℝ) ^ N)) * Complex.I) -
              1 - (4 : ℂ) ^ (x - 1) * ↑(t / ((N : ℝ) * (2 : ℝ) ^ N)) * Complex.I) +
          (4 : ℂ)⁻¹ ^ x *
            (1 + (4 : ℂ) ^ (x - 1) * ↑(t / ((N : ℝ) * (2 : ℝ) ^ N)) * Complex.I))) =
      ∑ x ∈ Finset.Icc 1 (osekowskiCutoff N),
        (4 : ℂ)⁻¹ ^ x *
          Complex.exp ((4 : ℂ) ^ (x - 1) * ↑(t / ((N : ℝ) * (2 : ℝ) ^ N)) * Complex.I) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hcombine, ← mul_add, add_comm (∑ x ∈ Finset.Icc (osekowskiCutoff N + 1) N, _)]

private lemma norm_three_div_one_sub_inv_four_pow {N : ℕ} (hN : 1 ≤ N) :
    ‖(3 / (1 - (4 : ℂ)⁻¹ ^ N) : ℂ)‖ = 3 / (1 - (4 : ℝ)⁻¹ ^ N) := by
  have hcast : ((3 / (1 - (4 : ℝ)⁻¹ ^ N) : ℝ) : ℂ) = 3 / (1 - (4 : ℂ)⁻¹ ^ N) := by
    push_cast
    rfl
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  exact div_pos (by positivity) (one_sub_inv_four_pow_pos hN)

lemma inv_four_pow_cutoff_le (N : ℕ) :
    (4 : ℝ)⁻¹ ^ osekowskiCutoff N ≤
      4 * (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) := by
  have hlt : (N : ℝ) / 2 + Real.sqrt (Real.log N) < (osekowskiCutoff N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow_eq : (4 : ℝ)⁻¹ ^ osekowskiCutoff N = (4 : ℝ) ^ (-(osekowskiCutoff N : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  have hrhs_eq :
      4 * (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) =
        (4 : ℝ) ^ (1 - (N : ℝ) / 2 - Real.sqrt (Real.log N)) := by
    have hsplit : 1 - (N : ℝ) / 2 - Real.sqrt (Real.log N) =
        1 + (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) := by ring
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hpow_eq, hrhs_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Upper bound on the tail sum $I_1$:
$\|I_1(N, t)\| \le \frac{4}{1 - 4^{-N}} \cdot 4^{-N / 2 - \sqrt{\log N}}$ for all $N \ge 1$. -/
theorem norm_osekowskiTermI1_le {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖osekowskiTermI1 N t‖ ≤
      (4 / (1 - (4 : ℝ)⁻¹ ^ N)) * (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) := by
  rw [osekowskiTermI1_def, norm_mul, norm_three_div_one_sub_inv_four_pow hN]
  have hsum_norm :
      ‖∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N,
          (4 : ℂ)⁻¹ ^ n *
            Complex.exp
              (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N, (4 : ℝ)⁻¹ ^ n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    have hexp_real :
        ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I =
          (((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_real, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_inv,
      Complex.norm_ofNat]
  obtain ⟨hunion, hdisj⟩ := Icc_split_at_cutoff (osekowskiCutoff_le N)
  have htail_sum :
      ∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N, (4 : ℝ)⁻¹ ^ n ≤
        (4 : ℝ)⁻¹ ^ osekowskiCutoff N / 3 := by
    have hfull := sum_Icc_inv_four_pow_real N
    rw [hunion, Finset.sum_union hdisj, sum_Icc_inv_four_pow_real] at hfull
    have hpow_nonneg : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
    linarith
  have hden_pos := one_sub_inv_four_pow_pos hN
  calc
    (3 / (1 - (4 : ℝ)⁻¹ ^ N)) *
        ‖∑ n ∈ Finset.Icc (osekowskiCutoff N + 1) N,
            (4 : ℂ)⁻¹ ^ n *
              Complex.exp
                (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)‖
      ≤ (3 / (1 - (4 : ℝ)⁻¹ ^ N)) * ((4 : ℝ)⁻¹ ^ osekowskiCutoff N / 3) := by
        gcongr
        exact hsum_norm.trans htail_sum
    _ = (4 : ℝ)⁻¹ ^ osekowskiCutoff N / (1 - (4 : ℝ)⁻¹ ^ N) := by ring
    _ ≤ (4 * (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N))) / (1 - (4 : ℝ)⁻¹ ^ N) := by
        gcongr
        exact inv_four_pow_cutoff_le N
    _ = (4 / (1 - (4 : ℝ)⁻¹ ^ N)) * (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) := by ring

lemma four_rpow_neg_half_nat (N : ℕ) :
    (4 : ℝ) ^ (-((N : ℝ) / 2)) = (2 : ℝ)⁻¹ ^ N := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by positivity)]
  have hexp : (2 : ℝ) * (-((N : ℝ) / 2)) = -(N : ℝ) := by ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

lemma tendsto_four_rpow_neg_sqrt_log :
    Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ (-Real.sqrt (Real.log N))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun N : ℕ ↦ -Real.sqrt (Real.log (N : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hlog)
  have hmul : Tendsto (fun N : ℕ ↦ Real.log 4 * (-Real.sqrt (Real.log (N : ℝ)))) atTop atBot :=
    Filter.Tendsto.const_mul_atBot (Real.log_pos (by norm_num)) hneg
  refine (Real.tendsto_exp_atBot.comp hmul).congr (fun N ↦ ?_)
  exact (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4) _).symm

/-- Asymptotic tail estimate $I_1(N, t) = o(2^{-N})$ as $N \to \infty$. -/
theorem osekowskiTermI1_isLittleO (t : ℝ) :
    (fun N : ℕ ↦ osekowskiTermI1 N t) =o[atTop] (fun N : ℕ ↦ ((2 : ℂ)⁻¹) ^ N) := by
  rw [isLittleO_iff_tendsto']
  · refine squeeze_zero_norm'
      (a := fun N : ℕ ↦ (4 / (1 - (4 : ℝ)⁻¹ ^ N)) * (4 : ℝ) ^ (-Real.sqrt (Real.log N))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [norm_div, norm_pow, norm_inv, Complex.norm_ofNat]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hbound := norm_osekowskiTermI1_le hN t
      have hrpow :
          (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) =
            (4 : ℝ) ^ (-Real.sqrt (Real.log N)) * (2 : ℝ)⁻¹ ^ N := by
        have hsub : -((N : ℝ) / 2) - Real.sqrt (Real.log N) =
            -Real.sqrt (Real.log N) + (-((N : ℝ) / 2)) := by ring
        rw [hsub, Real.rpow_add (by norm_num), four_rpow_neg_half_nat]
      rw [hrpow, ← mul_assoc] at hbound
      exact hbound
    · have h1 : Tendsto (fun N : ℕ ↦ 4 / (1 - (4 : ℝ)⁻¹ ^ N)) atTop (𝓝 4) := by
        have hpow : Tendsto (fun N : ℕ ↦ (4 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (4 : ℝ)⁻¹ ^ N) atTop (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
        rw [sub_zero] at hsub
        have hdiv : Tendsto (fun N : ℕ ↦ (4 : ℝ) / (1 - (4 : ℝ)⁻¹ ^ N)) atTop (𝓝 (4 / 1)) :=
          Filter.Tendsto.div tendsto_const_nhds hsub one_ne_zero
        rwa [div_one] at hdiv
      simpa using h1.mul tendsto_four_rpow_neg_sqrt_log
  · filter_upwards with N h0
    exact absurd h0 (pow_ne_zero N (inv_ne_zero (by norm_num)))

/-- Elementary quadratic estimate $\|e^{i x} - 1 - i x\| \le x^2$ valid for all
$x \in \mathbb{R}$. -/
theorem norm_exp_ofReal_mul_I_sub_one_sub_le_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 := by
  rcases le_or_gt |x| 2 with hx | hx
  · have hdecomp :
        Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I =
          ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I]
      push_cast
      ring
    have hcos_nonpos : Real.cos x - 1 ≤ 0 := by linarith [Real.cos_le_one x]
    have hcos_bound : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
      rw [abs_of_nonpos hcos_nonpos]
      linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have hsin_bound : |Real.sin x - x| ≤ x ^ 2 / 3 := by
      have hcube : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
        rw [abs_sub_comm]
        exact Real.abs_sub_sin_le x
      have hpow : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
      have hmul : |x| * x ^ 2 ≤ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      linarith
    rw [hdecomp]
    calc
      ‖((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((Real.cos x - 1 : ℝ) : ℂ)‖ + ‖((Real.sin x - x : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |Real.cos x - 1| + |Real.sin x - x| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
      _ ≤ x ^ 2 / 2 + x ^ 2 / 3 := add_le_add hcos_bound hsin_bound
      _ ≤ x ^ 2 := by linarith [sq_nonneg x]
  · calc
      ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ + ‖(x : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * Complex.I‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = 2 + |x| := by
          rw [Complex.norm_exp_ofReal_mul_I, norm_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
          ring
      _ ≤ x ^ 2 := by
          have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
          nlinarith

private lemma sum_Icc_four_pow_pred (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (4 : ℝ) ^ (n - 1) = ((4 : ℝ) ^ M - 1) / 3 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Icc_one_succ, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Upper bound on the quadratic Taylor-remainder sum $I_2$:
$\|I_2(N, t)\| \le \frac{4^{N / 2 + \sqrt{\log N}} - 1}{1 - 4^{-N}} \cdot \frac{t^2}{N^2 4^N}$
for all $N \ge 1$. -/
theorem norm_osekowskiTermI2_le {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖osekowskiTermI2 N t‖ ≤
      (((4 : ℝ) ^ ((N : ℝ) / 2 + Real.sqrt (Real.log N)) - 1) / (1 - (4 : ℝ)⁻¹ ^ N)) *
        (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N)) := by
  rw [osekowskiTermI2_def, norm_mul, norm_three_div_one_sub_inv_four_pow hN]
  have hsum_le :
      ‖∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℂ)⁻¹ ^ n *
            (Complex.exp
                (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) -
              1 - ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
    gcongr
    have harg :
        ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I =
          (((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact norm_exp_ofReal_mul_I_sub_one_sub_le_sq _
  have hterm_simp :
      ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ 2 =
        (1 / 4) * (((4 : ℝ) ^ osekowskiCutoff N - 1) / 3) *
          (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N)) := by
    have hcongr :
        ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
            (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ 2 =
          ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
            (4 : ℝ) ^ (n - 1) * ((1 / 4) * (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N))) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_eq : n = (n - 1) + 1 := by omega
      have hinv : (4 : ℝ)⁻¹ ^ (n - 1) * (4 : ℝ) ^ (n - 1) = 1 := by
        rw [← mul_pow]
        norm_num
      have hcancel : (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1)) ^ 2 = (1 / 4) * (4 : ℝ) ^ (n - 1) := by
        nth_rw 1 [hn_eq]
        rw [pow_succ, sq]
        calc
          (4 : ℝ)⁻¹ ^ (n - 1) * (4 : ℝ)⁻¹ * ((4 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n - 1))
            = ((4 : ℝ)⁻¹ ^ (n - 1) * (4 : ℝ) ^ (n - 1)) *
                ((1 / 4) * (4 : ℝ) ^ (n - 1)) := by ring
          _ = (1 / 4) * (4 : ℝ) ^ (n - 1) := by rw [hinv, one_mul]
      have h4N : ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1) * (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ 2
          = ((4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ (n - 1)) ^ 2) *
              (t ^ 2 / ((N : ℝ) ^ 2 * ((2 : ℝ) ^ N) ^ 2)) := by ring
        _ = (4 : ℝ) ^ (n - 1) * ((1 / 4) * (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N))) := by
            rw [hcancel, h4N]
            ring
    rw [hcongr, ← Finset.sum_mul, sum_Icc_four_pow_pred]
    ring
  have hcutoff_pow :
      (4 : ℝ) ^ osekowskiCutoff N ≤ (4 : ℝ) ^ ((N : ℝ) / 2 + Real.sqrt (Real.log N)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / 2 + Real.sqrt (Real.log N)))
  have hpow_ge_one : (1 : ℝ) ≤ (4 : ℝ) ^ osekowskiCutoff N := one_le_pow₀ (by norm_num)
  have hden_pos := one_sub_inv_four_pow_pos hN
  calc
    (3 / (1 - (4 : ℝ)⁻¹ ^ N)) *
        ‖∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
            (4 : ℂ)⁻¹ ^ n *
              (Complex.exp
                  (((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) -
                1 - ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I)‖
      ≤ (3 / (1 - (4 : ℝ)⁻¹ ^ N)) *
          ((1 / 4) * (((4 : ℝ) ^ osekowskiCutoff N - 1) / 3) *
            (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N))) := by
        gcongr
        exact hsum_le.trans_eq hterm_simp
    _ = ((1 / 4) * ((4 : ℝ) ^ osekowskiCutoff N - 1) / (1 - (4 : ℝ)⁻¹ ^ N)) *
          (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N)) := by ring
    _ ≤ (((4 : ℝ) ^ ((N : ℝ) / 2 + Real.sqrt (Real.log N)) - 1) / (1 - (4 : ℝ)⁻¹ ^ N)) *
          (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N)) := by
        gcongr
        linarith

private lemma four_rpow_sqrt_log_div_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (4 : ℝ) ^ Real.sqrt (Real.log N) / (N : ℝ) ^ 2 ≤
      Real.exp ((Real.log 4) ^ 2 / 4) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hsq_sqrt : (Real.sqrt (Real.log (N : ℝ))) ^ 2 = Real.log (N : ℝ) :=
    Real.sq_sqrt hlog_nonneg
  have hamgm : Real.log 4 * Real.sqrt (Real.log (N : ℝ)) ≤
      Real.log (N : ℝ) + (Real.log 4) ^ 2 / 4 := by
    have hnonneg : 0 ≤ (Real.sqrt (Real.log (N : ℝ)) - Real.log 4 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hrpow : (4 : ℝ) ^ Real.sqrt (Real.log (N : ℝ)) ≤
      (N : ℝ) * Real.exp ((Real.log 4) ^ 2 / 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      Real.exp (Real.log 4 * Real.sqrt (Real.log (N : ℝ)))
        ≤ Real.exp (Real.log (N : ℝ) + (Real.log 4) ^ 2 / 4) := Real.exp_le_exp.mpr hamgm
      _ = (N : ℝ) * Real.exp ((Real.log 4) ^ 2 / 4) := by
          rw [Real.exp_add, Real.exp_log hN_pos]
  calc
    (4 : ℝ) ^ Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) ^ 2
      ≤ ((N : ℝ) * Real.exp ((Real.log 4) ^ 2 / 4)) / (N : ℝ) ^ 2 := by gcongr
    _ = Real.exp ((Real.log 4) ^ 2 / 4) / (N : ℝ) := by
        nth_rw 2 [sq]
        exact mul_div_mul_left _ _ hN_pos.ne'

/-- Asymptotic quadratic-remainder estimate $I_2(N, t) = o(2^{-N})$ as $N \to \infty$. -/
theorem osekowskiTermI2_isLittleO (t : ℝ) :
    (fun N : ℕ ↦ osekowskiTermI2 N t) =o[atTop] (fun N : ℕ ↦ ((2 : ℂ)⁻¹) ^ N) := by
  rw [isLittleO_iff_tendsto']
  · refine squeeze_zero_norm'
      (a := fun N : ℕ ↦
        (t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) * (Real.exp ((Real.log 4) ^ 2 / 4) / (N : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [norm_div, norm_pow, norm_inv, Complex.norm_ofNat]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hbound := norm_osekowskiTermI2_le hN t
      have hhalf : (4 : ℝ) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ N := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_mul (by positivity)]
        have hexp : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
        rw [hexp, Real.rpow_natCast]
      have hrpow_split :
          (4 : ℝ) ^ ((N : ℝ) / 2 + Real.sqrt (Real.log N)) - 1 ≤
            (2 : ℝ) ^ N * (4 : ℝ) ^ Real.sqrt (Real.log N) := by
        rw [Real.rpow_add (by norm_num), hhalf]
        linarith
      have h4N : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
        rw [← mul_pow]
        norm_num
      have h2N_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
      have hden_pos := one_sub_inv_four_pow_pos hN
      calc
        ‖osekowskiTermI2 N t‖
          ≤ (((2 : ℝ) ^ N * (4 : ℝ) ^ Real.sqrt (Real.log N)) / (1 - (4 : ℝ)⁻¹ ^ N)) *
              (t ^ 2 / ((N : ℝ) ^ 2 * (4 : ℝ) ^ N)) := by
            refine hbound.trans ?_
            gcongr
        _ = (t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) *
              ((4 : ℝ) ^ Real.sqrt (Real.log N) / (N : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ N := by
            rw [h4N]
            calc
              ((2 : ℝ) ^ N * (4 : ℝ) ^ Real.sqrt (Real.log N)) / (1 - (4 : ℝ)⁻¹ ^ N) *
                  (t ^ 2 / ((N : ℝ) ^ 2 * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)))
                = (t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) *
                    ((4 : ℝ) ^ Real.sqrt (Real.log N) / (N : ℝ) ^ 2) *
                    ((2 : ℝ) ^ N / ((2 : ℝ) ^ N * (2 : ℝ) ^ N)) := by ring
              _ = (t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) *
                    ((4 : ℝ) ^ Real.sqrt (Real.log N) / (N : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ N := by
                  rw [div_mul_eq_div_div, div_self h2N_ne, one_div, ← inv_pow (2 : ℝ) N]
        _ ≤ (t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) *
              (Real.exp ((Real.log 4) ^ 2 / 4) / (N : ℝ)) * (2 : ℝ)⁻¹ ^ N :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (four_rpow_sqrt_log_div_sq_le hN) (by positivity))
              (by positivity)
    · have h1 : Tendsto (fun N : ℕ ↦ t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) atTop (𝓝 (t ^ 2)) := by
        have hpow : Tendsto (fun N : ℕ ↦ (4 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (4 : ℝ)⁻¹ ^ N) atTop (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
        rw [sub_zero] at hsub
        have hdiv : Tendsto (fun N : ℕ ↦ t ^ 2 / (1 - (4 : ℝ)⁻¹ ^ N)) atTop (𝓝 (t ^ 2 / 1)) :=
          Filter.Tendsto.div tendsto_const_nhds hsub one_ne_zero
        rwa [div_one] at hdiv
      have h2 : Tendsto (fun N : ℕ ↦ Real.exp ((Real.log 4) ^ 2 / 4) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.mul h2
  · filter_upwards with N h0
    exact absurd h0 (pow_ne_zero N (inv_ne_zero (by norm_num)))

/-- Closed-form evaluation and expansion of the linearized sum $I_3(N, t)$ for $N \ge 1$. -/
theorem osekowskiTermI3_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    osekowskiTermI3 N t =
      1 + (3 * Complex.I * (t : ℂ)) / (8 * (1 - (4 : ℂ)⁻¹ ^ N)) * (1 / (2 : ℂ) ^ N) +
        ((4 : ℂ)⁻¹ ^ N - (4 : ℂ)⁻¹ ^ osekowskiCutoff N) / (1 - (4 : ℂ)⁻¹ ^ N) +
        (3 * Complex.I * (t : ℂ)) / (4 * (1 - (4 : ℂ)⁻¹ ^ N)) *
          (((osekowskiCutoff N : ℂ) - (N : ℂ) / 2) / ((N : ℂ) * (2 : ℂ) ^ N)) := by
  rw [osekowskiTermI3_def]
  have hsum :
      ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
          (4 : ℂ)⁻¹ ^ n *
            (1 + ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) =
        (1 - (4 : ℂ)⁻¹ ^ osekowskiCutoff N) / 3 +
          (osekowskiCutoff N : ℂ) *
            ((1 / 4 : ℂ) * ((t : ℂ) / ((N : ℂ) * (2 : ℂ) ^ N)) * Complex.I) := by
    have hsplit :
        ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
            (4 : ℂ)⁻¹ ^ n *
              (1 + ((4 : ℂ) ^ (n - 1)) * ((t / ((N : ℝ) * (2 : ℝ) ^ N) : ℝ) : ℂ) * Complex.I) =
          (∑ n ∈ Finset.Icc 1 (osekowskiCutoff N), (4 : ℂ)⁻¹ ^ n) +
            ∑ n ∈ Finset.Icc 1 (osekowskiCutoff N),
              ((1 / 4 : ℂ) * ((t : ℂ) / ((N : ℂ) * (2 : ℂ) ^ N)) * Complex.I) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_eq : n = (n - 1) + 1 := by omega
      have hcancel : (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ (n - 1) = (1 / 4 : ℂ) := by
        nth_rw 1 [hn_eq]
        rw [pow_succ, mul_right_comm, ← mul_pow]
        norm_num
      push_cast
      calc
        (4 : ℂ)⁻¹ ^ n * (1 + (4 : ℂ) ^ (n - 1) * ((t : ℂ) / ((N : ℂ) * (2 : ℂ) ^ N)) * Complex.I)
          = (4 : ℂ)⁻¹ ^ n +
              ((4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ (n - 1)) *
                ((t : ℂ) / ((N : ℂ) * (2 : ℂ) ^ N)) * Complex.I := by ring
        _ = (4 : ℂ)⁻¹ ^ n +
              (1 / 4 : ℂ) * ((t : ℂ) / ((N : ℂ) * (2 : ℂ) ^ N)) * Complex.I := by rw [hcancel]
    rw [hsplit, sum_Icc_inv_four_pow_complex, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel _ 1, nsmul_eq_mul]
  rw [hsum]
  set d : ℂ := 1 - (4 : ℂ)⁻¹ ^ N
  have hd : d ≠ 0 := one_sub_inv_four_pow_complex_ne_zero hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N_ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have h1_sub :
      1 - (4 : ℂ)⁻¹ ^ osekowskiCutoff N =
        d + ((4 : ℂ)⁻¹ ^ N - (4 : ℂ)⁻¹ ^ osekowskiCutoff N) := by
    simp only [d]
    ring
  rw [h1_sub]
  field_simp [hd, hN_ne, h2N_ne]
  ring

/-- Normalized remainder $r_N(t) = 2^N (\psi_{\xi_1}(t / (N 2^N)) - 1)$ in the expansion
$\psi_{\xi_1}(t / (N 2^N)) = 1 + r_N(t) / 2^N$. -/
noncomputable def osekowskiRemainder (N : ℕ) (t : ℝ) : ℂ :=
  (2 : ℂ) ^ N * (osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N)) - 1)

lemma osekowskiRemainder_def (N : ℕ) (t : ℝ) :
    osekowskiRemainder N t =
      (2 : ℂ) ^ N * (osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N)) - 1) := by
  rfl

/-- Exact representation $\psi_{\xi_1}(t / (N 2^N)) = 1 + r_N(t) / 2^N$. -/
theorem osekowskiXiCharFun_eq_one_add_remainder_div (N : ℕ) (t : ℝ) :
    osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N)) =
      1 + osekowskiRemainder N t / (2 : ℂ) ^ N := by
  rw [osekowskiRemainder_def]
  have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  rw [mul_div_cancel_left₀ _ h2N]
  ring

end Papers.arxiv_2609_14430
