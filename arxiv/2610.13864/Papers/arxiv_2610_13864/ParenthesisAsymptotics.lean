module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2610_13864.DivisorPolyRecurrences
public import Papers.arxiv_2610_13864.DivisorPolySeries
public import Papers.arxiv_2610_13864.ParenthesisAbscissa

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants

/-!
# Wiener–Ikehara Partial-Sum Asymptotics for Parenthesis-Level Divisor Polynomials

This module formalizes the partial-sum asymptotic of $P(n, r) + e(n)$ in Remark 3.6
(`\label{corcom}`, lines 579–585) from Section 3 (`\label{sec:dfp}`) of Martin N. Huxley,
Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and Dirichlet
Series* (`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `tendsto_rpow_inv_mul_sum_divisorPolyP_add_one`, `isEquivalent_sum_divisorPolyP_add_one_re`,
  `isEquivalent_sum_divisorPolyP_add_one`, `isTheta_sum_divisorPolyP_add_one_re`,
  `isEquivalent_sum_divisorPolyP_add_one_nat`, `isTheta_sum_divisorPolyP_add_one_nat`:
  Wiener–Ikehara partial-sum asymptotic
  $\sum_{n=1}^m (P(n, r) + e(n)) \sim \frac{m^{k_r}}{-r^2\,k_r\,\zeta'(k_r)}$ and $\Theta$-order.
* `exists_riemannZeta_eq_one_add_inv_self`, `lt_three_of_riemannZeta_eq_one_add_inv_self`,
  `three_lt_parenthesisAbscissa_eight`,
  `not_isTheta_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`,
  `not_isEquivalent_sum_divisorPolyP_unnegated_re`: counterexamples to the printed equation
  $\zeta(k) = 1 + 1 / k$ at $r = 8$ and to the un-negated derivative sign.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 3
  (`\label{sec:dfp}`), Remark 3.6 (`\label{corcom}`, lines 579–585):
  `divisorPolyP_ofReal_eq_re`, `divisorPolyP_add_one_ofReal_re_nonneg`,
  `tendsto_rpow_inv_mul_sum_divisorPolyP_add_one_real`,
  `tendsto_rpow_inv_mul_sum_divisorPolyP_add_one`, `isEquivalent_sum_divisorPolyP_add_one_re`,
  `isEquivalent_sum_divisorPolyP_add_one`, `isTheta_sum_divisorPolyP_add_one_re`,
  `isEquivalent_sum_divisorPolyP_add_one_nat`, `isTheta_sum_divisorPolyP_add_one_nat`,
  `exists_riemannZeta_eq_one_add_inv_self`, `lt_three_of_riemannZeta_eq_one_add_inv_self`,
  `three_lt_parenthesisAbscissa_eight`,
  `not_isBigO_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`,
  `not_isTheta_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`,
  `not_isEquivalent_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`,
  `not_isEquivalent_sum_divisorPolyP_unnegated_re`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Complex Filter Finset Nat
open scoped Topology Asymptotics

/-! ### 1. Wiener–Ikehara partial-sum asymptotic for $P(n, r) + e(n)$ -/

section WienerIkeharaAsymptotic

/-- For real $r$ and $n \in \mathbb{N}$, $P(n, r)$ is real-valued. -/
theorem divisorPolyP_ofReal_eq_re (r : ℝ) (n : ℕ) :
    divisorPolyP (r : ℂ) n = ((divisorPolyP (r : ℂ) n).re : ℂ) := by
  rw [divisorPolyP_apply, aeval_nonTrivialDivisorPoly]
  have hreal : (∑ j ∈ Finset.Icc 1 (cardFactors n),
      (nonTrivialDivisor j n : ℂ) * (r : ℂ) ^ (j - 1)) =
      ((∑ j ∈ Finset.Icc 1 (cardFactors n),
        (nonTrivialDivisor j n : ℝ) * r ^ (j - 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, ofReal_re]

/-- For real $r \ge 0$ and $n \in \mathbb{N}$, $\mathrm{Re}(P(n, r) + e(n)) \ge 0$. -/
theorem divisorPolyP_add_one_ofReal_re_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ ((divisorPolyP (r : ℂ) + 1) n).re := by
  rw [add_apply, add_re, divisorPolyP_apply, aeval_nonTrivialDivisorPoly]
  have hP : 0 ≤ (∑ j ∈ Finset.Icc 1 (cardFactors n),
      (nonTrivialDivisor j n : ℂ) * (r : ℂ) ^ (j - 1)).re := by
    have hreal : (∑ j ∈ Finset.Icc 1 (cardFactors n),
        (nonTrivialDivisor j n : ℂ) * (r : ℂ) ^ (j - 1)).re =
        ∑ j ∈ Finset.Icc 1 (cardFactors n), (nonTrivialDivisor j n : ℝ) * r ^ (j - 1) := by
      have h : (∑ j ∈ Finset.Icc 1 (cardFactors n),
          (nonTrivialDivisor j n : ℂ) * (r : ℂ) ^ (j - 1)) =
          ((∑ j ∈ Finset.Icc 1 (cardFactors n),
            (nonTrivialDivisor j n : ℝ) * r ^ (j - 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h, ofReal_re]
    rw [hreal]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  have h1 : 0 ≤ ((1 : ArithmeticFunction ℂ) n).re := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]
  linarith

/-- **Wiener–Ikehara partial-sum limit at real cutoffs**: for real $r > 0$ with abscissa
$k_r = \mathrm{parenthesisAbscissa}\,r$,
$$x^{-k_r} \sum_{1 \le n \le x} (P(n, r) + e(n)) \longrightarrow
  \frac{1}{-r^2\,k_r\,\zeta'(k_r)} \qquad (x \to \infty).$$ -/
theorem tendsto_rpow_inv_mul_sum_divisorPolyP_add_one_real {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (x ^ parenthesisAbscissa r)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((divisorPolyP (r : ℂ) + 1) n).re)
      atTop (𝓝 (1 / (-r ^ 2 * parenthesisAbscissa r *
        (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re))) := by
  set σ : ℝ := parenthesisAbscissa r
  have hσ1 : 1 < σ := one_lt_parenthesisAbscissa hr
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ1
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hζσ : riemannZeta (σ : ℂ) = 1 + 1 / (r : ℂ) := riemannZeta_parenthesisAbscissa hr
  have hd_lt : (deriv riemannZeta (σ : ℂ)).re < 0 := deriv_riemannZeta_ofReal_re_lt_zero hσ1
  have hd_eq : deriv riemannZeta (σ : ℂ) = ((deriv riemannZeta (σ : ℂ)).re : ℂ) :=
    deriv_riemannZeta_ofReal_eq_re hσ1
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hσU : U ∈ 𝓝 (σ : ℂ) := hU_open.mem_nhds (by simpa [U] using hσ1)
  let N : ℂ → ℂ := fun s ↦ (r : ℂ) + (1 - (r : ℂ)) * riemannZeta s
  let D : ℂ → ℂ := fun s ↦ 1 + (r : ℂ) - (r : ℂ) * riemannZeta s
  have hNσ : N (σ : ℂ) = 1 / (r : ℂ) := by
    simp only [N, hζσ]; field_simp [hr_ne]; ring
  have hDσ : D (σ : ℂ) = 0 := by
    simp only [D, hζσ]; field_simp [hr_ne]; ring
  have hζ_diff : DifferentiableOn ℂ riemannZeta U := fun s hs ↦
    (differentiableAt_riemannZeta (by
      intro h1
      have hs' : 1 < s.re := hs
      rw [h1, one_re] at hs'
      exact lt_irrefl 1 hs')).differentiableWithinAt
  have hN_diff : DifferentiableOn ℂ N U :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul hζ_diff)
  have hD_diff : DifferentiableOn ℂ D U :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul hζ_diff)
  let ψ : ℂ → ℂ := dslope D (σ : ℂ)
  have hψ_diff : DifferentiableOn ℂ ψ U := (Complex.differentiableOn_dslope hσU).mpr hD_diff
  have hdN_diff : DifferentiableOn ℂ (dslope N (σ : ℂ)) U :=
    (Complex.differentiableOn_dslope hσU).mpr hN_diff
  have hdψ_diff : DifferentiableOn ℂ (dslope ψ (σ : ℂ)) U :=
    (Complex.differentiableOn_dslope hσU).mpr hψ_diff
  have hψσ : ψ (σ : ℂ) = -(r : ℂ) * deriv riemannZeta (σ : ℂ) := by
    simp only [ψ, dslope_same]
    have hζd := (differentiableAt_riemannZeta
      (by exact_mod_cast hσ1.ne' : (σ : ℂ) ≠ 1)).hasDerivAt
    have hd : HasDerivAt D (0 - (r : ℂ) * deriv riemannZeta (σ : ℂ)) (σ : ℂ) :=
      (hasDerivAt_const (σ : ℂ) (1 + (r : ℂ))).fun_sub (hζd.const_mul (r : ℂ))
    rw [hd.deriv]
    ring
  have hψσ_ne : ψ (σ : ℂ) ≠ 0 := by
    rw [hψσ, hd_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hr_ne) (ofReal_ne_zero.mpr hd_lt.ne)
  have hψ_ne : ∀ s : ℂ, σ ≤ s.re → ψ s ≠ 0 := fun s hs ↦ by
    rcases eq_or_ne s (σ : ℂ) with rfl | hne
    · exact hψσ_ne
    · intro h0
      have hDs : D s = 0 := by
        have hmul := sub_smul_dslope_of_zero hDσ s
        rw [smul_eq_mul, show dslope D (σ : ℂ) s = ψ s from rfl, h0, mul_zero] at hmul
        exact hmul.symm
      have hζs : riemannZeta s = riemannZeta (σ : ℂ) := by
        rw [hζσ]
        have hmul_r : riemannZeta s * (r : ℂ) = 1 + (r : ℂ) := by linear_combination -hDs
        rw [(eq_div_iff hr_ne).mpr hmul_r]
        field_simp [hr_ne]
        ring
      exact riemannZeta_ne_of_le_re_of_ne hσ1 hs hne hζs
  let G : ℂ → ℂ := fun s ↦
    (dslope N (σ : ℂ) s * ψ (σ : ℂ) - N (σ : ℂ) * dslope ψ (σ : ℂ) s) / (ψ s * ψ (σ : ℂ))
  have hsubU : {s : ℂ | σ ≤ s.re} ⊆ U := fun s hs ↦ lt_of_lt_of_le hσ1 hs
  have hG_cont : ContinuousOn G {s : ℂ | σ ≤ s.re} := by
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ mul_ne_zero (hψ_ne s hs) hψσ_ne)
    · exact ((hdN_diff.continuousOn.mono hsubU).mul continuousOn_const).sub
        (continuousOn_const.mul (hdψ_diff.continuousOn.mono hsubU))
    · exact (hψ_diff.continuousOn.mono hsubU).mul continuousOn_const
  set κ : ℝ := 1 / (-r ^ 2 * (deriv riemannZeta (σ : ℂ)).re)
  have hκ_cast : (κ : ℂ) = N (σ : ℂ) / ψ (σ : ℂ) := by
    rw [hNσ, hψσ, hd_eq]
    simp only [κ]
    push_cast
    have hd_ne : ((deriv riemannZeta (σ : ℂ)).re : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd_lt.ne
    field_simp [hr_ne, hd_ne]
  have hF_sum : ∀ s : ℂ, σ < s.re →
      LSeriesHasSum (fun n ↦ (((divisorPolyP (r : ℂ) + 1) n).re : ℂ)) s
        (divisorPolyPShiftRat s (r : ℂ)) := fun s hs ↦ by
    have hs1 : 1 < s.re := lt_trans hσ1 hs
    have hζ_lt : (riemannZeta (s.re : ℂ)).re < 1 + 1 / r := by
      rw [← riemannZeta_parenthesisAbscissa_re hr]
      exact strictAntiOn_riemannZeta_re_Ioi hσ1 hs1 hs
    have hζ_pos : 0 < (riemannZeta (s.re : ℂ)).re - 1 := by
      have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1
      have hsum2 : ∑ j ∈ Finset.range 2, ((j : ℝ) + 1) ^ (-s.re) ≤
          (riemannZeta (s.re : ℂ)).re := by
        rw [← hsr.tsum_eq]
        exact hsr.summable.sum_le_tsum (Finset.range 2) fun j _ ↦ by positivity
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, CharP.cast_eq_zero, zero_add,
        Real.one_rpow, Nat.cast_one] at hsum2
      norm_num at hsum2
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-s.re) := by positivity
      linarith
    have hnorm_ζ : ‖riemannZeta (s.re : ℂ) - 1‖ = (riemannZeta (s.re : ℂ)).re - 1 := by
      rw [riemannZeta_ofReal_eq_re hs1]
      exact_mod_cast abs_of_pos hζ_pos
    have hx_bound : ‖(r : ℂ)‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le, hnorm_ζ, lt_inv_comm₀ hr hζ_pos]
      linarith [one_div r]
    rw [divisorPolyPShiftRat_apply]
    refine (LSeriesHasSum_divisorPolyP_add_one hs1 hx_bound).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
      congr 1
      rw [add_apply, add_re, ofReal_add, ← divisorPolyP_ofReal_eq_re r n]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · simp [hn1]
  have hGF : ∀ s : ℂ, σ < s.re →
      G s = divisorPolyPShiftRat s (r : ℂ) - (κ : ℂ) / (s - (σ : ℂ)) := fun s hs ↦ by
    have hsub_ne : s - (σ : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      rw [heq, ofReal_re] at hs; exact lt_irrefl σ hs
    have hψs_ne : ψ s ≠ 0 := hψ_ne s hs.le
    have hN_rel : (s - (σ : ℂ)) * dslope N (σ : ℂ) s = N s - N (σ : ℂ) := by
      simpa using sub_smul_dslope N (σ : ℂ) s
    have hD_rel : (s - (σ : ℂ)) * ψ s = D s := by
      simpa [ψ] using sub_smul_dslope_of_zero hDσ s
    have hψ_rel : (s - (σ : ℂ)) * dslope ψ (σ : ℂ) s = ψ s - ψ (σ : ℂ) := by
      simpa using sub_smul_dslope ψ (σ : ℂ) s
    have hF_eq : divisorPolyPShiftRat s (r : ℂ) = N s / ((s - (σ : ℂ)) * ψ s) := by
      rw [divisorPolyPShiftRat_apply, hD_rel]
    rw [hF_eq, hκ_cast]
    simp only [G]
    field_simp [hsub_ne, hψs_ne, hψσ_ne]
    linear_combination ψ (σ : ℂ) * hN_rel - N (σ : ℂ) * hψ_rel
  have ha_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ ((divisorPolyP (r : ℂ) + 1) n).re :=
    Filter.Eventually.of_forall (divisorPolyP_add_one_ofReal_re_nonneg hr.le)
  have hwi := TauCeti.LSeries.wienerIkehara_rpow hσ0 ha_nonneg hF_sum hG_cont hGF
  have hlim_eq : κ / σ =
      1 / (-r ^ 2 * σ * (deriv riemannZeta (σ : ℂ)).re) := by
    simp only [κ]
    field_simp [hr.ne', hσ0.ne', hd_lt.ne]
  rwa [hlim_eq] at hwi

/-- **Wiener–Ikehara partial-sum limit at integer cutoffs**: for real $r > 0$ with abscissa
$k_r = \mathrm{parenthesisAbscissa}\,r$,
$$m^{-k_r} \sum_{n=1}^m (P(n, r) + e(n)) \longrightarrow
  \frac{1}{-r^2\,k_r\,\zeta'(k_r)} \qquad (m \to \infty).$$ -/
theorem tendsto_rpow_inv_mul_sum_divisorPolyP_add_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ parenthesisAbscissa r)⁻¹ *
        ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re)
      atTop (𝓝 (1 / (-r ^ 2 * parenthesisAbscissa r *
        (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re))) := by
  refine ((tendsto_rpow_inv_mul_sum_divisorPolyP_add_one_real hr).comp
    tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
  simp

/-- Repaired real asymptotic equivalence for the partial sums of $P(n, r) + e(n)$ ($r > 0$):
$$\sum_{n=1}^m \mathrm{Re}(P(n, r) + e(n)) \sim
  \frac{m^{k_r}}{-r^2\,k_r\,\mathrm{Re}\,\zeta'(k_r)} \qquad (m \to \infty).$$ -/
theorem isEquivalent_sum_divisorPolyP_add_one_re {r : ℝ} (hr : 0 < r) :
    (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) ~[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ parenthesisAbscissa r /
        (-r ^ 2 * parenthesisAbscissa r *
          (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re)) := by
  set σ : ℝ := parenthesisAbscissa r
  set D : ℝ := -r ^ 2 * σ * (deriv riemannZeta (σ : ℂ)).re
  have hσ0 : 0 < σ := lt_trans zero_lt_one (one_lt_parenthesisAbscissa hr)
  have hd_lt : (deriv riemannZeta (σ : ℂ)).re < 0 :=
    deriv_riemannZeta_ofReal_re_lt_zero (one_lt_parenthesisAbscissa hr)
  have hD_pos : 0 < D := by
    have hrσ : 0 < r ^ 2 * σ := mul_pos (sq_pos_of_pos hr) hσ0
    simp only [D]
    nlinarith
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hmul := (tendsto_rpow_inv_mul_sum_divisorPolyP_add_one hr).const_mul D
  rw [show D * (1 / D) = 1 from mul_one_div_cancel hD_pos.ne'] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrpow_ne : (m : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hm_pos σ).ne'
  simp only [Pi.div_apply, σ]
  field_simp [hD_pos.ne', hrpow_ne]

/-- Repaired complex asymptotic equivalence for the partial sums of $P(n, r) + e(n)$ ($r > 0$). -/
theorem isEquivalent_sum_divisorPolyP_add_one {r : ℝ} (hr : 0 < r) :
    (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n))
      ~[atTop]
      (fun m : ℕ ↦ ((m : ℂ) ^ (parenthesisAbscissa r : ℂ)) /
        (-(r : ℂ) ^ 2 * (parenthesisAbscissa r : ℂ) *
          deriv riemannZeta (parenthesisAbscissa r : ℂ))) := by
  set σ : ℝ := parenthesisAbscissa r
  have hσ1 : 1 < σ := one_lt_parenthesisAbscissa hr
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ1
  have hd_lt : (deriv riemannZeta (σ : ℂ)).re < 0 := deriv_riemannZeta_ofReal_re_lt_zero hσ1
  have hd_eq : deriv riemannZeta (σ : ℂ) = ((deriv riemannZeta (σ : ℂ)).re : ℂ) :=
    deriv_riemannZeta_ofReal_eq_re hσ1
  set D : ℝ := -r ^ 2 * σ * (deriv riemannZeta (σ : ℂ)).re
  have hD_pos : 0 < D := by
    have hrσ : 0 < r ^ 2 * σ := mul_pos (sq_pos_of_pos hr) hσ0
    simp only [D]; nlinarith
  have hre_one : Tendsto (fun m : ℕ ↦
      (∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) /
        ((m : ℝ) ^ σ / D)) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (isEquivalent_sum_divisorPolyP_add_one_re hr)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    exact div_ne_zero (Real.rpow_pos_of_pos hm_pos σ).ne' hD_pos.ne'
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hc_one : Tendsto (Complex.ofReal ∘ fun m : ℕ ↦
      (∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) /
        ((m : ℝ) ^ σ / D)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hre_one
    rwa [ofReal_one] at h
  refine hc_one.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  simp only [Function.comp_apply, Pi.div_apply]
  have hlhs : (∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n)) =
      ((∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_apply, add_re, ofReal_add, ← divisorPolyP_ofReal_eq_re]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]
  have hrhs : ((m : ℂ) ^ (σ : ℂ)) /
      (-(r : ℂ) ^ 2 * (σ : ℂ) * deriv riemannZeta (σ : ℂ)) =
      (((m : ℝ) ^ σ / D : ℝ) : ℂ) := by
    rw [hd_eq, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg m)]
    simp only [D]
    push_cast
    rfl
  rw [hlhs, hrhs, ofReal_div]

/-- Order-of-growth relation $\Theta$ for the partial sums of $P(n, r) + e(n)$ ($r > 0$), holding
with or without negating $\zeta'(k_r) < 0$. -/
theorem isTheta_sum_divisorPolyP_add_one_re {r : ℝ} (hr : 0 < r) :
    (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) =Θ[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ parenthesisAbscissa r /
        (r ^ 2 * parenthesisAbscissa r *
          (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re)) := by
  have h1 := (isEquivalent_sum_divisorPolyP_add_one_re hr).isTheta
  refine h1.trans ⟨Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun m ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun m ↦ ?_⟩⟩ <;>
  · rw [one_mul]
    have hneg : (m : ℝ) ^ parenthesisAbscissa r /
        (-r ^ 2 * parenthesisAbscissa r * (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re) =
        -((m : ℝ) ^ parenthesisAbscissa r /
          (r ^ 2 * parenthesisAbscissa r *
            (deriv riemannZeta (parenthesisAbscissa r : ℂ)).re)) := by ring
    rw [hneg, norm_neg]

/-- Specialization of the repaired asymptotic equivalence to natural parenthesis levels $r \ge 1$
(including $r \ge 2$ in Remark 3.6), expressed via $k = r_{r + 1}$ (`sumSystemAbscissa (r + 1)`). -/
theorem isEquivalent_sum_divisorPolyP_add_one_nat {r : ℕ} (hr : 1 ≤ r) :
    (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n))
      ~[atTop]
      (fun m : ℕ ↦ ((m : ℂ) ^ (sumSystemAbscissa (r + 1) : ℂ)) /
        (-(r : ℂ) ^ 2 * (sumSystemAbscissa (r + 1) : ℂ) *
          deriv riemannZeta (sumSystemAbscissa (r + 1) : ℂ))) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  simpa [parenthesisAbscissa_natCast hr] using isEquivalent_sum_divisorPolyP_add_one hr_pos

/-- Specialization of the $\Theta$-order asymptotic to natural parenthesis levels $r \ge 1$
(including $r \ge 2$ in Remark 3.6), expressed via $k = r_{r + 1}$ (`sumSystemAbscissa (r + 1)`). -/
theorem isTheta_sum_divisorPolyP_add_one_nat {r : ℕ} (hr : 1 ≤ r) :
    (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n))
      =Θ[atTop]
      (fun m : ℕ ↦ (((m : ℝ) ^ sumSystemAbscissa (r + 1) /
        ((r : ℝ) ^ 2 * sumSystemAbscissa (r + 1) *
          (deriv riemannZeta (sumSystemAbscissa (r + 1) : ℂ)).re) : ℝ) : ℂ)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hre := isTheta_sum_divisorPolyP_add_one_re hr_pos
  rw [parenthesisAbscissa_natCast hr] at hre
  have hlhs_norm : ∀ m : ℕ,
      ‖∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n)‖ =
        ‖∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((r : ℝ) : ℂ) + 1) n).re‖ := fun m ↦ by
    have heq : (∑ n ∈ Finset.Icc 1 m, (divisorPolyP (r : ℂ) n + (1 : ArithmeticFunction ℂ) n)) =
        ((∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((r : ℝ) : ℂ) + 1) n).re : ℝ) : ℂ) := by
      rw [ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hP := divisorPolyP_ofReal_eq_re (r : ℝ) n
      rw [ofReal_natCast] at hP ⊢
      rw [add_apply, add_re, ofReal_add, ← hP]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · simp [hn1]
    rw [heq, Complex.norm_real]
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ :=
    and_congr Asymptotics.isBigO_iff Asymptotics.isBigO_iff |>.mp hre
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₁, hc₁.mono fun m hm ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨c₂, hc₂.mono fun m hm ↦ ?_⟩⟩
  · rw [hlhs_norm m, Complex.norm_real]; exact hm
  · rw [hlhs_norm m, Complex.norm_real]; exact hm

end WienerIkeharaAsymptotic

/-! ### 4. Printed-equation counterexamples at $r = 8$ and un-negated derivative sign -/

section Counterexamples

private lemma riemannZeta_re_lt_one_add_inv_self_of_three_le {k : ℝ} (hk : 3 ≤ k) :
    (riemannZeta (k : ℂ)).re < 1 + 1 / k := by
  have hk1 : 1 < k := by linarith
  have hsr := (hasSum_nat_add_iff' 1).mpr (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hk1)
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_add, Real.one_rpow] at hsr
  have hmaj : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) + 1) ^ (-k) ≤ (2 : ℝ) ^ (1 - k) := fun N ↦ by
    have hstep : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) + 1) ^ (-k) ≤
          (2 : ℝ) ^ (2 - k) *
            (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
      intro n
      set m : ℝ := (n : ℝ) + 2
      have hm_eq : (((n + 1 : ℕ) : ℝ) + 1) = m := by simp [m]; ring
      have hm2 : 2 ≤ m := by simp [m]
      have hm_pos : 0 < m := by linarith
      have hm1_pos : 0 < m - 1 := by linarith
      have hm3_le : m ^ (-3 : ℝ) ≤ 1 / ((m - 1) * m * (m + 1)) := by
        have hc : (m - 1) * m * (m + 1) ≤ m ^ 3 := by nlinarith
        have hpos_prod : 0 < (m - 1) * m * (m + 1) := by positivity
        have hr3 : m ^ (-3 : ℝ) = 1 / m ^ 3 := by
          rw [Real.rpow_neg hm_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div]
        rw [hr3]
        exact one_div_le_one_div_of_le hpos_prod hc
      have hmk_le : m ^ (3 - k) ≤ (2 : ℝ) ^ (3 - k) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hm2 (by linarith)
      have hsplit : m ^ (-k) = m ^ (3 - k) * m ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hprod : m ^ (-k) ≤ (2 : ℝ) ^ (3 - k) * (1 / ((m - 1) * m * (m + 1))) := by
        rw [hsplit]
        exact mul_le_mul hmk_le hm3_le (by positivity) (by positivity)
      have h2pow : (2 : ℝ) ^ (3 - k) = (2 : ℝ) ^ (2 - k) * 2 := by
        rw [show (3 - k : ℝ) = (2 - k) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
      have hfrac : 2 * (1 / ((m - 1) * m * (m + 1))) =
          1 / ((m - 1) * m) - 1 / (m * (m + 1)) := by
        have h1 : m - 1 ≠ 0 := by linarith
        have h2 : m ≠ 0 := by linarith
        have h3 : m + 1 ≠ 0 := by linarith
        field_simp [h1, h2, h3]; ring
      rw [hm_eq]
      calc m ^ (-k)
          ≤ (2 : ℝ) ^ (3 - k) * (1 / ((m - 1) * m * (m + 1))) := hprod
        _ = (2 : ℝ) ^ (2 - k) * (1 / ((m - 1) * m) - 1 / (m * (m + 1))) := by
            rw [h2pow, mul_assoc, hfrac]
        _ = (2 : ℝ) ^ (2 - k) *
              (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
            simp only [m]; ring
    have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hstep n
    rw [← Finset.mul_sum] at hsum_le
    let u : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
    have htel : ∑ n ∈ Finset.range N, (u n - u (n + 1)) = u 0 - u N :=
      Finset.sum_range_sub' u N
    have htel' : ∑ n ∈ Finset.range N,
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) =
        1 / 2 - u N := by
      convert htel using 2
      · simp only [u]; push_cast; ring
      · simp only [u, CharP.cast_eq_zero, zero_add]; norm_num
    have huN : 0 ≤ u N := by simp only [u]; positivity
    have h2_half : (2 : ℝ) ^ (2 - k) * (1 / 2) = (2 : ℝ) ^ (1 - k) := by
      rw [show (1 - k : ℝ) = (2 - k) + (-1) by ring, Real.rpow_add zero_lt_two]
      norm_num
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 - k) := by positivity
    nlinarith
  have htsum : (riemannZeta (k : ℂ)).re - 1 ≤ (2 : ℝ) ^ (1 - k) := by
    linarith [hsr.summable.tsum_le_of_sum_range_le hmaj, hsr.tsum_eq]
  have hk_lt_pow : k < (2 : ℝ) ^ (k - 1) := by
    set x : ℝ := (k - 1) * Real.log 2
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hx_nonneg : 0 ≤ x := by simp only [x]; positivity
    have hexp := Real.sum_le_exp_of_nonneg hx_nonneg 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    have hrpow_eq : (2 : ℝ) ^ (k - 1) = Real.exp x := by
      rw [Real.rpow_def_of_pos zero_lt_two]; simp [x, mul_comm]
    rw [hrpow_eq]
    have hx_lb : 0.69 * (k - 1) < x := by
      simp only [x]; nlinarith
    nlinarith [sq_nonneg (k - 3)]
  have hpow_lt_inv : (2 : ℝ) ^ (1 - k) < 1 / k := by
    have hinv : (2 : ℝ) ^ (1 - k) = ((2 : ℝ) ^ (k - 1))⁻¹ := by
      rw [show (1 - k : ℝ) = -(k - 1) by ring, Real.rpow_neg zero_le_two]
    rw [hinv, one_div]
    exact inv_strictAnti₀ (by linarith) hk_lt_pow
  linarith

/-- Every real solution $k > 1$ of the printed equation $\zeta(k) = 1 + 1 / k$ satisfies
$k < 3$. -/
theorem lt_three_of_riemannZeta_eq_one_add_inv_self {k : ℝ} (_hk : 1 < k)
    (hζ : riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ)) : k < 3 := by
  by_contra hge
  have hlt := riemannZeta_re_lt_one_add_inv_self_of_three_le (not_lt.mp hge)
  have heq : (riemannZeta (k : ℂ)).re = 1 + 1 / k := by
    simpa using congrArg Complex.re hζ
  linarith

/-- The printed equation $\zeta(k) = 1 + 1 / k$ in Remark 3.6 admits a real solution $k \in (2, 3)$
(confirming non-vacuity of universal statements over its solutions). -/
theorem exists_riemannZeta_eq_one_add_inv_self :
    ∃ k : ℝ, 2 < k ∧ k < 3 ∧ riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ) := by
  let f : ℝ → ℝ := fun k ↦ (riemannZeta (k : ℂ)).re - (1 + 1 / k)
  have hf_cont : ContinuousOn f (Set.Icc 2 3) :=
    (continuousOn_riemannZeta_re_Ioi.mono fun x hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])).sub
      (continuousOn_const.add
        (continuousOn_const.div continuousOn_id fun x hx ↦ by linarith [hx.1]))
  have hf2 : 0 < f 2 := by
    simp only [f]
    have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 2) one_lt_two
    have hsum8 : ∑ j ∈ Finset.range 8, ((j : ℝ) + 1) ^ (-2 : ℝ) ≤
        (riemannZeta ((2 : ℝ) : ℂ)).re := by
      rw [← hsr.tsum_eq]
      exact hsr.summable.sum_le_tsum (Finset.range 8) fun j _ ↦ by positivity
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at hsum8
    norm_num at hsum8 ⊢
    linarith
  have hf3 : f 3 < 0 := by
    simp only [f]
    linarith [riemannZeta_re_lt_one_add_inv_self_of_three_le (le_refl 3)]
  obtain ⟨k, hk_Icc, hfk⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hf_cont
    ⟨hf3.le, hf2.le⟩
  have hk2 : 2 < k := lt_of_le_of_ne hk_Icc.1 fun h ↦ by subst h; linarith
  have hk3 : k < 3 := lt_of_le_of_ne hk_Icc.2 fun h ↦ by subst h; linarith
  have hkζ : riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ) := by
    have hre : (riemannZeta (k : ℂ)).re = 1 + 1 / k := by simp only [f] at hfk; linarith
    rw [riemannZeta_ofReal_eq_re (by linarith : 1 < k), hre]
    simp
  exact ⟨k, hk2, hk3, hkζ⟩

/-- At parenthesis level $r = 8$, the true exponent $k_8 = r_9$ satisfies $3 < k_8$. -/
theorem three_lt_parenthesisAbscissa_eight : 3 < parenthesisAbscissa 8 := by
  have hcast : parenthesisAbscissa 8 = sumSystemAbscissa 9 :=
    parenthesisAbscissa_natCast (r := 8) (by decide)
  rw [hcast]
  have hlb := log_sub_one_div_log_two_lt_sumSystemAbscissa (m := 9) (by decide)
  have hlog8 : Real.log ((9 : ℝ) - 1) / Real.log 2 = 3 := by
    have h8 : ((9 : ℝ) - 1) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  linarith

/-- **Counterexample at $r = 8$ (`IsBigO`)**: for every $k > 1$ satisfying the printed equation
$\zeta(k) = 1 + 1 / k$ in Remark 3.6, the partial sums $\sum_{n=1}^m (P(n, 8) + e(n))$ grow faster
than $m^k$ and hence are not $O(m^k / (8^2\,k\,\zeta'(k)))$. -/
theorem not_isBigO_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self {k : ℝ} (hk : 1 < k)
    (hζ : riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ)) :
    ¬ (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP 8 n + (1 : ArithmeticFunction ℂ) n))
      =O[atTop]
      (fun m : ℕ ↦ (((m : ℝ) ^ k /
        ((8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re) : ℝ) : ℂ)) := by
  intro hbigO
  have hk3 : k < 3 := lt_three_of_riemannZeta_eq_one_add_inv_self hk hζ
  set σ : ℝ := parenthesisAbscissa 8
  have h3σ : 3 < σ := three_lt_parenthesisAbscissa_eight
  have hkσ : k < σ := lt_trans hk3 h3σ
  have hlim := tendsto_rpow_inv_mul_sum_divisorPolyP_add_one (r := 8) (by norm_num)
  set L : ℝ := 1 / (-(8 : ℝ) ^ 2 * σ * (deriv riemannZeta (σ : ℂ)).re)
  have hL_pos : 0 < L := by
    have hd : (deriv riemannZeta (σ : ℂ)).re < 0 :=
      deriv_riemannZeta_ofReal_re_lt_zero (by linarith)
    have hden : 0 < -(8 : ℝ) ^ 2 * σ * (deriv riemannZeta (σ : ℂ)).re := by nlinarith
    exact one_div_pos.mpr hden
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hbigO
  set A : ℝ := |C| / |(8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re|
  have hbound : ∀ᶠ m : ℕ in atTop,
      (L / 2) * (m : ℝ) ^ (σ - k) ≤ A := by
    have hlow : ∀ᶠ m : ℕ in atTop,
        L / 2 < ((m : ℝ) ^ σ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((8 : ℝ) : ℂ) + 1) n).re :=
      hlim.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hC_ev, hlow, eventually_ge_atTop 1] with m hm_up hm_lo hm1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlhs_eq : ‖∑ n ∈ Finset.Icc 1 m, (divisorPolyP 8 n + (1 : ArithmeticFunction ℂ) n)‖ =
        ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((8 : ℝ) : ℂ) + 1) n).re := by
      have heq : (∑ n ∈ Finset.Icc 1 m, (divisorPolyP 8 n + (1 : ArithmeticFunction ℂ) n)) =
          ((∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((8 : ℝ) : ℂ) + 1) n).re : ℝ) : ℂ) := by
        rw [ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hP := divisorPolyP_ofReal_eq_re 8 n
        norm_num at hP
        rw [add_apply, add_re, ofReal_add]
        norm_num [← hP]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp
        · simp [hn1]
      have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((8 : ℝ) : ℂ) + 1) n).re :=
        Finset.sum_nonneg fun n _ ↦ divisorPolyP_add_one_ofReal_re_nonneg (by norm_num) n
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hlhs_eq, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hm_pos k)] at hm_up
    have hle_A : ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP ((8 : ℝ) : ℂ) + 1) n).re ≤
        A * (m : ℝ) ^ k := by
      have h1 : C * ((m : ℝ) ^ k / |(8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re|) ≤
          |C| * ((m : ℝ) ^ k / |(8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      have h2 : |C| * ((m : ℝ) ^ k / |(8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re|) =
          A * (m : ℝ) ^ k := by simp only [A]; ring
      linarith
    have hmul_le : (L / 2) * (m : ℝ) ^ σ ≤ A * (m : ℝ) ^ k := by
      have hpos_σ : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm_pos σ
      have h1 := mul_lt_mul_of_pos_left hm_lo hpos_σ
      rw [← mul_assoc, mul_inv_cancel₀ hpos_σ.ne', one_mul] at h1
      linarith
    have hpos_k : 0 < (m : ℝ) ^ (-k) := Real.rpow_pos_of_pos hm_pos (-k)
    have h3 := mul_le_mul_of_nonneg_right hmul_le hpos_k.le
    rw [mul_assoc, ← Real.rpow_add hm_pos, show σ + -k = σ - k by ring,
      mul_assoc, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one] at h3
    exact h3
  have htend_top : Tendsto (fun m : ℕ ↦ (L / 2) * (m : ℝ) ^ (σ - k)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by linarith : 0 < σ - k)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm1, hm2⟩ := (hbound.and (htend_top.eventually_gt_atTop A)).exists
  linarith

/-- **Counterexample at $r = 8$ (`IsTheta`)**: for every $k > 1$ satisfying the printed equation
$\zeta(k) = 1 + 1 / k$ in Remark 3.6, the partial sums $\sum_{n=1}^m (P(n, 8) + e(n))$ do not have
order $\Theta(m^k / (8^2\,k\,\zeta'(k)))$. -/
theorem not_isTheta_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self {k : ℝ} (hk : 1 < k)
    (hζ : riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ)) :
    ¬ (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP 8 n + (1 : ArithmeticFunction ℂ) n))
      =Θ[atTop]
      (fun m : ℕ ↦ (((m : ℝ) ^ k /
        ((8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re) : ℝ) : ℂ)) :=
  fun h ↦ not_isBigO_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self hk hζ h.1

/-- **Counterexample at $r = 8$ (`IsEquivalent`)**: for every $k > 1$ satisfying the printed
equation $\zeta(k) = 1 + 1 / k$ in Remark 3.6, the partial sums $\sum_{n=1}^m (P(n, 8) + e(n))$ are
not asymptotically equivalent to $m^k / (8^2\,k\,\zeta'(k))$. -/
theorem not_isEquivalent_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self {k : ℝ}
    (hk : 1 < k) (hζ : riemannZeta (k : ℂ) = 1 + 1 / (k : ℂ)) :
    ¬ (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, (divisorPolyP 8 n + (1 : ArithmeticFunction ℂ) n))
      ~[atTop]
      (fun m : ℕ ↦ (((m : ℝ) ^ k /
        ((8 : ℝ) ^ 2 * k * (deriv riemannZeta (k : ℂ)).re) : ℝ) : ℂ)) :=
  fun h ↦ not_isBigO_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self hk hζ h.isBigO

/-- **Sign discrepancy for un-negated $\zeta'(k)$**: for every $r > 0$ and every $k > 1$, because
$\mathrm{Re}\,\zeta'(k) < 0$ while $\sum_{n=1}^m \mathrm{Re}(P(n, r) + e(n)) \ge 1 > 0$ for all
$m \ge 1$, the un-negated expression $m^k / (r^2\,k\,\mathrm{Re}\,\zeta'(k))$ is never
asymptotically equivalent (`~[atTop]`) to the partial sums. -/
theorem not_isEquivalent_sum_divisorPolyP_unnegated_re {r k : ℝ} (hr : 0 < r) (hk : 1 < k) :
    ¬ (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) ~[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ k / (r ^ 2 * k * (deriv riemannZeta (k : ℂ)).re)) := by
  intro hequiv
  have hd_lt : (deriv riemannZeta (k : ℂ)).re < 0 := deriv_riemannZeta_ofReal_re_lt_zero hk
  have hden_neg : r ^ 2 * k * (deriv riemannZeta (k : ℂ)).re < 0 := by
    have h1 : 0 < r ^ 2 * k := mul_pos (sq_pos_of_pos hr) (by linarith)
    nlinarith
  have hne : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ k / (r ^ 2 * k * (deriv riemannZeta (k : ℂ)).re) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    exact div_ne_zero (Real.rpow_pos_of_pos hm_pos k).ne' hden_neg.ne
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hequiv
  have hpos_ev := htend.eventually (lt_mem_nhds zero_lt_one)
  have hnonpos_ev : ∀ᶠ m : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re) /
        ((m : ℝ) ^ k / (r ^ 2 * k * (deriv riemannZeta (k : ℂ)).re)) ≤ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hnum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 m, ((divisorPolyP (r : ℂ) + 1) n).re :=
      Finset.sum_nonneg fun n _ ↦ divisorPolyP_add_one_ofReal_re_nonneg hr.le n
    have hden_neg' : (m : ℝ) ^ k / (r ^ 2 * k * (deriv riemannZeta (k : ℂ)).re) < 0 :=
      div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hm_pos k) hden_neg
    exact div_nonpos_of_nonneg_of_nonpos hnum_nonneg hden_neg'.le
  obtain ⟨m, hm1, hm2⟩ := (hpos_ev.and hnonpos_ev).exists
  simp only [Pi.div_apply] at hm1
  linarith

end Counterexamples

end Papers.arxiv_2610_13864
