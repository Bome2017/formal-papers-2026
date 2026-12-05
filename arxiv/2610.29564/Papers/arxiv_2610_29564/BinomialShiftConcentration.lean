module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Binomial.Basic

import PaperLib.Probability.Concentration.KearnsSaul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Binomial Denominator-Shift Concentration

This module proves the shifted-denominator binomial concentration bound
$$\mathbb{P}\!\left(\left|\frac{\mathrm{Bin}(m, p)}{m + 1} - p\right| > \eta\right) \le
2 \exp(-2 m \eta^2)$$
for all $m \ge 1$, $p \in [0, 1]$, and $\eta \ge 0$, combining Hoeffding's inequality for
$p^2 \le 1/2$ with the Kearns–Saul sub-Gaussian constant bound for $p^2 > 1/2$, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29564.binomial_real_abs_div_succ_sub_gt_le_exp`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 6: denominator shift from $n - 1$ to $n$ in Lemma 6.3
  (`\label{lem:uniform_concentration}`, lines 1872–1905).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ProbabilityTheory

namespace Papers.arxiv_2610_29564

private lemma binomial_real_eq_sum_Iic (m : ℕ) (p : unitInterval) (Q : ℕ → Prop)
    [DecidablePred Q] :
    (Bin(m, p)).real {k : ℕ | Q k} =
      ∑ k ∈ Finset.Iic m,
        if Q k then (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) else 0 := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet _)]
  have hind : ({k : ℕ | Q k}).indicator (1 : ℕ → ℝ) =
      fun k ↦ if Q k then (1 : ℝ) else 0 := by
    ext k; by_cases h : Q k <;> simp [h]
  rw [hind, integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : Q k <;> simp [h, smul_eq_mul]

private lemma binomial_one_side_tail_le_of_hasSubgaussianMGF {m : ℕ} (hm : 1 ≤ m)
    {p : unitInterval} {c : ℝ≥0} (hc0 : 0 < (c : ℝ))
    (hBer : HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) c (bernoulliMeasure (1 : ℝ) 0 p))
    (s : ℝ) (hs1 : s = 1 ∨ s = -1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Bin(m, p)).real {k : ℕ | (m : ℝ) * δ ≤ s * (k : ℝ) - s * ((m : ℝ) * (p : ℝ))} ≤
      Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let ν : Fin m → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  let μ : Measure (Fin m → ℕ) := Measure.pi ν
  have hcoord (i : Fin m) : HasLaw (fun ω : Fin m → ℕ ↦ ω i) (ν i) μ :=
    (measurePreserving_eval ν i).hasLaw
  have hsum_law : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p) μ := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (iIndepFun_pi (μ := ν) (fun _ ↦ aemeasurable_id)) hcoord
  let X : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ s * (ω i : ℝ) - s * (p : ℝ)
  have hIndep : iIndepFun X μ :=
    (iIndepFun_pi (μ := ν) (fun _ ↦ aemeasurable_id)).comp
      (fun _ k ↦ s * (k : ℝ) - s * (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hsubG (i : Fin m) : HasSubgaussianMGF (X i) c μ := by
    have hcast :=
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i).map_eq
    have hY : Measurable (fun ω : Fin m → ℕ ↦ (ω i : ℝ)) :=
      Measurable.of_discrete.comp (measurable_pi_apply i)
    have hBer_map :
        HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) c
          (μ.map (fun ω : Fin m → ℕ ↦ (ω i : ℝ))) := by
      rw [hcast]; exact hBer
    have hpos : HasSubgaussianMGF (fun ω : Fin m → ℕ ↦ (ω i : ℝ) - (p : ℝ)) c μ :=
      HasSubgaussianMGF.of_map hY.aemeasurable hBer_map
    rcases hs1 with rfl | rfl
    · exact hpos.congr (ae_of_all _ fun ω ↦ by simp only [X]; ring)
    · exact hpos.neg.congr (ae_of_all _ fun ω ↦ by simp only [X, Pi.neg_apply]; ring)
  have hlaw_eq :
      (Bin(m, p)).real {k : ℕ | (m : ℝ) * δ ≤ s * (k : ℝ) - s * ((m : ℝ) * (p : ℝ))} =
        μ.real {ω : Fin m → ℕ | (m : ℝ) * δ ≤ ∑ i : Fin m, X i ω} := by
    rw [← hsum_law.measureReal_eq
      (p := fun k : ℕ ↦ (m : ℝ) * δ ≤ s * (k : ℝ) - s * ((m : ℝ) * (p : ℝ))) .of_discrete]
    congr 1; ext ω
    simp only [X, Set.mem_ofPred_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlaw_eq]
  calc μ.real {ω : Fin m → ℕ | (m : ℝ) * δ ≤ ∑ i : Fin m, X i ω}
      ≤ Real.exp (-((m : ℝ) * δ) ^ 2 /
          (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin m)), c))) :=
        HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep (s := Finset.univ)
          (fun i _ ↦ hsubG i) (mul_nonneg hm_real.le hδ)
    _ = Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_mul, NNReal.coe_natCast]
        field_simp [hm_real.ne', hc0.ne']

private lemma binomial_upper_tail_le_of_hasSubgaussianMGF {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    {c : ℝ≥0} (hc0 : 0 < (c : ℝ))
    (hBer : HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) c (bernoulliMeasure (1 : ℝ) 0 p))
    {η : ℝ} (hη : 0 ≤ η) :
    (Bin(m, p)).real {k : ℕ | η < (k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)} ≤
      Real.exp (-(m : ℝ) * (η + ((p : ℝ) + η) / (m : ℝ)) ^ 2 / (2 * (c : ℝ))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let dp : ℝ := η + ((p : ℝ) + η) / (m : ℝ)
  have hdp_nonneg : 0 ≤ dp := by dsimp [dp]; have := p.2.1; positivity
  have hsub :
      {k : ℕ | η < (k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)} ⊆
        {k : ℕ | (m : ℝ) * dp ≤ 1 * (k : ℝ) - 1 * ((m : ℝ) * (p : ℝ))} := by
    intro k hk; rw [Set.mem_ofPred_eq] at hk ⊢
    have hk1 : (η + (p : ℝ)) * ((m + 1 : ℕ) : ℝ) < (k : ℝ) :=
      (lt_div_iff₀ hm1_real).mp (by linarith)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hdp_eq : (m : ℝ) * dp = (m : ℝ) * η + (p : ℝ) + η := by
      dsimp [dp]; field_simp [hm_real.ne']; ring
    rw [hcast] at hk1; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (binomial_one_side_tail_le_of_hasSubgaussianMGF hm hc0 hBer 1 (Or.inl rfl) hdp_nonneg)

private lemma binomial_lower_tail_le_of_hasSubgaussianMGF {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    {c : ℝ≥0} (hc0 : 0 < (c : ℝ))
    (hBer : HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) c (bernoulliMeasure (1 : ℝ) 0 p))
    {η : ℝ} (hdm : 0 ≤ η - ((p : ℝ) - η) / (m : ℝ)) :
    (Bin(m, p)).real {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} ≤
      Real.exp (-(m : ℝ) * (η - ((p : ℝ) - η) / (m : ℝ)) ^ 2 / (2 * (c : ℝ))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let dm : ℝ := η - ((p : ℝ) - η) / (m : ℝ)
  have hsub :
      {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} ⊆
        {k : ℕ | (m : ℝ) * dm ≤ (-1) * (k : ℝ) - (-1) * ((m : ℝ) * (p : ℝ))} := by
    intro k hk; rw [Set.mem_ofPred_eq] at hk ⊢
    have hk2 : (k : ℝ) < ((p : ℝ) - η) * ((m + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hm1_real).mp (by linarith)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hdm_eq : (m : ℝ) * dm = (m : ℝ) * η - ((p : ℝ) - η) := by
      dsimp [dm]; field_simp [hm_real.ne']
    rw [hcast] at hk2; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (binomial_one_side_tail_le_of_hasSubgaussianMGF hm hc0 hBer (-1) (Or.inr rfl) hdm)

private lemma exp_sub_add_exp_add_le_two_mul_exp {m : ℕ} (hm : 1 ≤ m) {p η : ℝ}
    (hp_sq : p ^ 2 ≤ 1 / 2) :
    Real.exp (-2 * (m : ℝ) * (η + (p + η) / (m : ℝ)) ^ 2) +
        Real.exp (-2 * (m : ℝ) * (η - (p - η) / (m : ℝ)) ^ 2) ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let z : ℝ := -2 * (m : ℝ) * η ^ 2 - 4 * η ^ 2
  have h1 : -2 * (m : ℝ) * (η + (p + η) / (m : ℝ)) ^ 2 ≤ z - 4 * p * η := by
    have hsq1 : 0 ≤ 2 * (p + η) ^ 2 / (m : ℝ) := by positivity
    have heq1 : -2 * (m : ℝ) * (η + (p + η) / (m : ℝ)) ^ 2 =
        z - 4 * p * η - 2 * (p + η) ^ 2 / (m : ℝ) := by
      dsimp [z]; field_simp [hm_pos.ne']; ring
    linarith
  have h2 : -2 * (m : ℝ) * (η - (p - η) / (m : ℝ)) ^ 2 ≤ z + 4 * p * η := by
    have hsq2 : 0 ≤ 2 * (p - η) ^ 2 / (m : ℝ) := by positivity
    have heq2 : -2 * (m : ℝ) * (η - (p - η) / (m : ℝ)) ^ 2 =
        z + 4 * p * η - 2 * (p - η) ^ 2 / (m : ℝ) := by
      dsimp [z]; field_simp [hm_pos.ne']; ring
    linarith
  have hsum_eq : Real.exp (z - 4 * p * η) + Real.exp (z + 4 * p * η) =
      2 * Real.exp z * Real.cosh (4 * p * η) := by
    rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
  have hexp_le :
      2 * Real.exp z * Real.exp ((4 * p * η) ^ 2 / 2) ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [show z + (4 * p * η) ^ 2 / 2 = -2 * (m : ℝ) * η ^ 2 + 4 * η ^ 2 * (2 * p ^ 2 - 1) by
      dsimp [z]; ring]
    nlinarith [sq_nonneg η]
  calc Real.exp (-2 * (m : ℝ) * (η + (p + η) / (m : ℝ)) ^ 2) +
        Real.exp (-2 * (m : ℝ) * (η - (p - η) / (m : ℝ)) ^ 2)
      ≤ Real.exp (z - 4 * p * η) + Real.exp (z + 4 * p * η) :=
        add_le_add (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2)
    _ = 2 * Real.exp z * Real.cosh (4 * p * η) := hsum_eq
    _ ≤ 2 * Real.exp z * Real.exp ((4 * p * η) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by positivity)
    _ ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := hexp_le

private lemma inv_four_mul_kearnsSaulConst_ge {p : ℝ} (hp12 : 1 / 2 < p) (hp1 : p < 1) :
    2 + (2 / 3) * (2 * p - 1) ^ 2 ≤ 1 / (4 * kearnsSaulConst p) := by
  have hp0 : 0 < p := by linarith
  let u : ℝ := 2 * p - 1
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t - (2 / 3) * t ^ 3
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hxsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 := (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)
    have h2 := (Real.hasDerivAt_log hx2).comp x ((hasDerivAt_id x).const_sub 1)
    have h3 := (hasDerivAt_id x).const_mul 2
    have h4 := (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
    refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
    norm_num; field_simp [hx1, hx2, hxsq]; ring
  have hmono : MonotoneOn φ (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ 2 * x ^ 4 / (1 - x ^ 2))
      (convex_Icc 0 u) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hu1]⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hu1]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact div_nonneg (by positivity) (by nlinarith [hx.1, hx.2, hu1])
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφu : 0 ≤ φ u :=
    hφ0 ▸ hmono (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0.le
  have hlog_eq : Real.log (1 + u) - Real.log (1 - u) = -bernoulliLogOdds p := by
    have h1u : 1 + u ≠ 0 := by linarith
    have h2u : 1 - u ≠ 0 := by linarith
    have hrat : (1 - p) / p = (1 - u) / (1 + u) := by
      dsimp [u]; field_simp [hp0.ne', h1u]; ring
    rw [bernoulliLogOdds_apply, hrat, Real.log_div h2u h1u]; ring
  have hlog_ge : 2 * u + (2 / 3) * u ^ 3 ≤ -bernoulliLogOdds p := by
    dsimp [φ] at hφu; linarith
  have hneg_log_pos : 0 < -bernoulliLogOdds p := by
    have : 0 < 2 * u + (2 / 3) * u ^ 3 := by positivity
    linarith
  have h4ks : 4 * kearnsSaulConst p = u / (-bernoulliLogOdds p) := by
    rw [kearnsSaulConst_of_ne hp12.ne']
    have hne : bernoulliLogOdds p ≠ 0 := by linarith
    field_simp [hne]; dsimp [u]; ring
  rw [h4ks, one_div_div, show 2 + (2 / 3) * (2 * p - 1) ^ 2 = (2 * u + (2 / 3) * u ^ 3) / u by
    have hu_ne : 2 * p - 1 ≠ 0 := by linarith
    dsimp [u]; field_simp [hu_ne]]
  exact div_le_div_of_nonneg_right hlog_ge hu0.le

private lemma two_mul_sq_sub_ks_lower_le {m : ℕ} (hm : 1 ≤ m) {p η : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) :
    2 * (m : ℝ) * η ^ 2 -
        (m : ℝ) * (2 + (2 / 3) * (2 * p - 1) ^ 2) * (η - (p - η) / (m : ℝ)) ^ 2 ≤
      2 / 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := 2 + (2 / 3) * (2 * p - 1) ^ 2
  have ha_ge2 : 2 ≤ a := by dsimp [a]; linarith [sq_nonneg (2 * p - 1)]
  have ha_pos : 0 < a := by linarith
  have hpoly : 0 ≤ (a - 2) * (m : ℝ) ^ 2 + (2 * a - 3 * a * p ^ 2) * (m : ℝ) + a := by
    rcases le_or_gt (3 * p ^ 2) 2 with hp3 | hp3
    · have hmid : 0 ≤ a * (2 - 3 * p ^ 2) := mul_nonneg ha_pos.le (by linarith)
      rw [show (a - 2) * (m : ℝ) ^ 2 + (2 * a - 3 * a * p ^ 2) * (m : ℝ) + a =
          (a - 2) * (m : ℝ) ^ 2 + a * (2 - 3 * p ^ 2) * (m : ℝ) + a by ring]
      positivity
    · have hp_gt_half : 1 / 2 < p := by nlinarith
      have ha_gt2 : 2 < a := by
        dsimp [a]; have : 0 < (2 * p - 1) ^ 2 := sq_pos_of_pos (by linarith); linarith
      have hcomp :
          4 * (a - 2) * ((a - 2) * (m : ℝ) ^ 2 + (2 * a - 3 * a * p ^ 2) * (m : ℝ) + a) =
            (2 * (a - 2) * (m : ℝ) + a * (2 - 3 * p ^ 2)) ^ 2 +
              a * (4 * (a - 2) - a * (2 - 3 * p ^ 2) ^ 2) := by ring
      have hdisc9 : 9 * (4 * (a - 2) - a * (2 - 3 * p ^ 2) ^ 2) =
          72 * (1 - p) * (p ^ 3 * (3 * p ^ 2 - 1) + (3 * p ^ 2 - p - 1)) := by dsimp [a]; ring
      have hrhs : 0 ≤ 72 * (1 - p) * (p ^ 3 * (3 * p ^ 2 - 1) + (3 * p ^ 2 - p - 1)) := by
        have h1 : 0 ≤ 1 - p := by linarith
        have h2 : 0 ≤ p ^ 3 * (3 * p ^ 2 - 1) := by
          have : 0 ≤ p := by linarith
          have : 0 ≤ 3 * p ^ 2 - 1 := by linarith
          positivity
        have h3 : 0 ≤ 3 * p ^ 2 - p - 1 := by linarith
        positivity
      have hdisc : 0 ≤ 4 * (a - 2) - a * (2 - 3 * p ^ 2) ^ 2 := by linarith
      have hprod_pos :
          0 ≤ 4 * (a - 2) * ((a - 2) * (m : ℝ) ^ 2 + (2 * a - 3 * a * p ^ 2) * (m : ℝ) + a) := by
        rw [hcomp]; positivity
      exact nonneg_of_mul_nonneg_right hprod_pos (by linarith)
  let K : ℝ := 3 * a * ((m : ℝ) + 1) ^ 2 - 6 * (m : ℝ) ^ 2
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  have hK_id :
      K * (2 * (m : ℝ) - (6 * (m : ℝ) ^ 2 * η ^ 2 - 3 * a * (((m : ℝ) + 1) * η - p) ^ 2)) =
        (K * η - 3 * a * ((m : ℝ) + 1) * p) ^ 2 +
          6 * (m : ℝ) * ((a - 2) * (m : ℝ) ^ 2 + (2 * a - 3 * a * p ^ 2) * (m : ℝ) + a) := by
    dsimp [K]; ring
  have hK_nonneg :
      0 ≤ K * (2 * (m : ℝ) -
        (6 * (m : ℝ) ^ 2 * η ^ 2 - 3 * a * (((m : ℝ) + 1) * η - p) ^ 2)) := by
    rw [hK_id]; positivity
  have hnum : 6 * (m : ℝ) ^ 2 * η ^ 2 - 3 * a * (((m : ℝ) + 1) * η - p) ^ 2 ≤ 2 * (m : ℝ) := by
    have := nonneg_of_mul_nonneg_right hK_nonneg hK_pos; linarith
  have h_eq :
      2 * (m : ℝ) * η ^ 2 - (m : ℝ) * a * (η - (p - η) / (m : ℝ)) ^ 2 =
        (6 * (m : ℝ) ^ 2 * η ^ 2 - 3 * a * (((m : ℝ) + 1) * η - p) ^ 2) / (3 * (m : ℝ)) := by
    field_simp [hm_pos.ne']; ring
  rw [show 2 + (2 / 3) * (2 * p - 1) ^ 2 = a from rfl, h_eq,
    show (2 : ℝ) / 3 = (2 * (m : ℝ)) / (3 * (m : ℝ)) by field_simp [hm_pos.ne']]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private lemma poly_cubic_box_step {p a plo phi A₀ A₁ A₂ : ℝ} (ha : a ≤ 8 / 3)
    (hplo : 1 / 2 ≤ plo) (hlo : plo ≤ p) (hhi : p ≤ phi) (hphi1 : phi ≤ 1)
    (hA₂ : 0 ≤ A₂) (hA : A₂ * (16 / 3) ≤ A₀)
    (ha_eq : a = 2 + (2 / 3) * (2 * p - 1) ^ 2)
    (hbox : 0 ≤ A₀ * (2 + (2 / 3) * (2 * plo - 1) ^ 2) - A₁ -
      A₂ * (2 + (2 / 3) * (2 * plo - 1) ^ 2) ^ 2 * phi ^ 2) :
    0 ≤ A₀ * a - A₁ - A₂ * a ^ 2 * p ^ 2 := by
  let a₀ : ℝ := 2 + (2 / 3) * (2 * plo - 1) ^ 2
  have ha₀ : a₀ ≤ a := by
    rw [ha_eq]; dsimp [a₀]
    have : 0 ≤ 2 * plo - 1 := by linarith
    have : 2 * plo - 1 ≤ 2 * p - 1 := by linarith
    nlinarith
  have hp_sq : p ^ 2 ≤ phi ^ 2 := by nlinarith
  have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
  have haa0 : A₂ * p ^ 2 * (a + a₀) ≤ A₀ := by
    have h1 : p ^ 2 * (a + a₀) ≤ 16 / 3 := by
      have : a + a₀ ≤ 16 / 3 := by linarith only [ha₀, ha]
      have ha₀_nn : 0 ≤ a₀ := by dsimp [a₀]; positivity
      have ha_nn : 0 ≤ a + a₀ := by linarith only [ha₀, ha₀_nn]
      exact (mul_le_mul hp2_le1 this ha_nn zero_le_one).trans_eq (one_mul _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hA₂]
  have hdiff : (A₀ * a - A₁ - A₂ * a ^ 2 * p ^ 2) -
        (A₀ * a₀ - A₁ - A₂ * a₀ ^ 2 * phi ^ 2) =
      (a - a₀) * (A₀ - A₂ * p ^ 2 * (a + a₀)) + A₂ * a₀ ^ 2 * (phi ^ 2 - p ^ 2) := by ring
  have hp1_nonneg : 0 ≤ (a - a₀) * (A₀ - A₂ * p ^ 2 * (a + a₀)) :=
    mul_nonneg (by linarith only [ha₀]) (by linarith only [haa0])
  have hp2_nonneg : 0 ≤ A₂ * a₀ ^ 2 * (phi ^ 2 - p ^ 2) := by positivity
  change 0 ≤ A₀ * a₀ - A₁ - A₂ * a₀ ^ 2 * phi ^ 2 at hbox
  linarith only [hbox, hdiff, hp1_nonneg, hp2_nonneg]

private lemma poly_cubic_m_ge_20_le {p m a : ℝ} (hp_lo : 12 / 17 < p) (hp_le : p ≤ 20 / 21)
    (hm : 20 ≤ m) (ha_ge2 : 2 ≤ a) (ha_le : a ≤ 8 / 3)
    (ha_eq : a = 2 + (2 / 3) * (2 * p - 1) ^ 2) :
    0 ≤ (a - 2) * m ^ 3 + 2 * a * m ^ 2 + a * m - 2 * a ^ 2 * (m + 1) ^ 2 * p ^ 2 := by
  let t : ℝ := m - 20
  have ht : 0 ≤ t := by dsimp [t]; linarith
  let f20 : ℝ := (a - 2) * 20 ^ 3 + 2 * a * 20 ^ 2 + a * 20 - 2 * a ^ 2 * 21 ^ 2 * p ^ 2
  let fp20 : ℝ := 3 * (a - 2) * 20 ^ 2 + 4 * a * 20 + a - 4 * a ^ 2 * 21 * p ^ 2
  let fpp20 : ℝ := 3 * (a - 2) * 20 + 2 * a - 2 * a ^ 2 * p ^ 2
  have hexp :
      (a - 2) * m ^ 3 + 2 * a * m ^ 2 + a * m - 2 * a ^ 2 * (m + 1) ^ 2 * p ^ 2 =
        f20 + fp20 * t + fpp20 * t ^ 2 + (a - 2) * t ^ 3 := by
    dsimp [f20, fp20, fpp20, t]; ring
  have hbox : ∀ {plo phi : ℝ}, 1 / 2 ≤ plo → plo ≤ p → p ≤ phi → phi ≤ 1 →
      0 ≤ 8820 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) - 16000 -
        882 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) ^ 2 * phi ^ 2 →
      0 ≤ 1281 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) - 2400 -
        84 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) ^ 2 * phi ^ 2 →
      0 ≤ 62 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) - 120 -
        2 * (2 + (2 / 3) * (2 * plo - 1) ^ 2) ^ 2 * phi ^ 2 →
      0 ≤ f20 ∧ 0 ≤ fp20 ∧ 0 ≤ fpp20 := fun hplo hlo hhi hphi1 hf0 hfp0 hfpp0 ↦
    ⟨by rw [show f20 = 8820 * a - 16000 - 882 * a ^ 2 * p ^ 2 by dsimp [f20]; ring]
        exact poly_cubic_box_step ha_le hplo hlo hhi hphi1 (by norm_num) (by norm_num) ha_eq hf0,
     by rw [show fp20 = 1281 * a - 2400 - 84 * a ^ 2 * p ^ 2 by dsimp [fp20]; ring]
        exact poly_cubic_box_step ha_le hplo hlo hhi hphi1 (by norm_num) (by norm_num) ha_eq hfp0,
     by rw [show fpp20 = 62 * a - 120 - 2 * a ^ 2 * p ^ 2 by dsimp [fpp20]; ring]
        exact poly_cubic_box_step ha_le hplo hlo hhi hphi1 (by norm_num) (by norm_num) ha_eq hfpp0⟩
  have hcoeff : 0 ≤ f20 ∧ 0 ≤ fp20 ∧ 0 ≤ fpp20 := by
    rcases le_or_gt p (78 / 100) with hp78 | hp78
    · exact hbox (by norm_num) hp_lo.le hp78 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rcases le_or_gt p (86 / 100) with hp86 | hp86
      · exact hbox (by norm_num) hp78.le hp86 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · exact hbox (by norm_num) hp86.le hp_le (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
  rw [hexp]; have := hcoeff.1; have := hcoeff.2.1; have := hcoeff.2.2; positivity

private lemma poly_cubic_m_ge_20_gt {p m a : ℝ} (hp_gt : 20 / 21 < p) (hp1 : p < 1)
    (hmp : p < m / (m + 1)) (hm1_pos : 0 < m + 1) (ha_ge2 : 2 ≤ a) (ha_le : a ≤ 8 / 3)
    (ha_eq : a = 2 + (2 / 3) * (2 * p - 1) ^ 2) :
    0 ≤ (a - 2) * m ^ 3 + 2 * a * m ^ 2 + a * m - 2 * a ^ 2 * (m + 1) ^ 2 * p ^ 2 := by
  let q : ℝ := 1 - p
  have hq_pos : 0 < q := by dsimp [q]; linarith only [hp1]
  have hq_lt : q < 1 / 21 := by dsimp [q]; linarith only [hp_gt]
  let u : ℝ := q * m - p
  have hu_pos : 0 < u := by
    have h1 : p * (m + 1) < m := (lt_div_iff₀ hm1_pos).mp hmp
    dsimp [u, q]; linarith only [h1]
  let a₀ : ℝ := 2 + (2 / 3) * (2 * (20 / 21 : ℝ) - 1) ^ 2
  have ha₀_le : a₀ ≤ a := by
    rw [ha_eq]; dsimp [a₀]
    have hlo : (0 : ℝ) ≤ 2 * (20 / 21 : ℝ) - 1 := by norm_num
    have hcmp : 2 * (20 / 21 : ℝ) - 1 ≤ 2 * p - 1 := by linarith only [hp_gt]
    nlinarith
  have hp_pos : 0 ≤ p := by linarith only [hp_gt]
  let b0 : ℝ := (a - 2) * p ^ 3 + 2 * a * q * p ^ 2 + a * q ^ 2 * p - 2 * a ^ 2 * p ^ 2 * q
  let b1 : ℝ := 3 * (a - 2) * p ^ 2 + 4 * a * q * p + a * q ^ 2 - 4 * a ^ 2 * p ^ 2 * q
  let b2 : ℝ := 3 * (a - 2) * p + 2 * a * q - 2 * a ^ 2 * p ^ 2 * q
  have hmul_eq :
      q ^ 3 * ((a - 2) * m ^ 3 + 2 * a * m ^ 2 + a * m - 2 * a ^ 2 * (m + 1) ^ 2 * p ^ 2) =
        b0 + b1 * u + b2 * u ^ 2 + (a - 2) * u ^ 3 := by dsimp [b0, b1, b2, u, q]; ring
  have ha_pos : 0 ≤ a := by linarith only [ha_ge2]
  have haq : a * (a - 1) * q ≤ (8 / 3) * (5 / 3) * (1 / 21) := by
    have h1 : a * (a - 1) ≤ (8 / 3) * (5 / 3) :=
      mul_le_mul ha_le (by linarith only [ha_le]) (by linarith only [ha_ge2]) (by norm_num)
    exact mul_le_mul h1 hq_lt.le hq_pos.le (by norm_num)
  have hap : (a₀ - 2) * (20 / 21) ≤ (a - 2) * p :=
    mul_le_mul (by linarith only [ha₀_le]) hp_gt.le (by norm_num) (by linarith only [ha_ge2])
  have hb0_c : (0 : ℝ) ≤ (a₀ - 2) * (20 / 21) - 2 * ((8 / 3) * (5 / 3) * (1 / 21)) := by
    dsimp [a₀]; norm_num
  have hb0_in : 0 ≤ (a - 2) * p - 2 * a * (a - 1) * q := by linarith only [hb0_c, hap, haq]
  have hb0 : 0 ≤ b0 := by
    rw [show b0 = p ^ 2 * ((a - 2) * p - 2 * a * (a - 1) * q) + a * q ^ 2 * p by
      dsimp [b0]; ring]
    exact add_nonneg (mul_nonneg (sq_nonneg p) hb0_in)
      (mul_nonneg (mul_nonneg ha_pos (sq_nonneg q)) hp_pos)
  have ha2q : a ^ 2 * q ≤ (8 / 3) ^ 2 * (1 / 21) :=
    mul_le_mul (pow_le_pow_left₀ ha_pos ha_le 2) hq_lt.le hq_pos.le (by norm_num)
  have hb1_c : (0 : ℝ) ≤ 3 * (a₀ - 2) - 4 * ((8 / 3) ^ 2 * (1 / 21)) := by
    dsimp [a₀]; norm_num
  have hb1_in : 0 ≤ 3 * (a - 2) - 4 * a ^ 2 * q := by
    have h3a : 3 * (a₀ - 2) ≤ 3 * (a - 2) := by linarith only [ha₀_le]
    have h4q : 4 * (a ^ 2 * q) ≤ 4 * ((8 / 3) ^ 2 * (1 / 21)) :=
      mul_le_mul_of_nonneg_left ha2q (by norm_num)
    have h4 : 0 ≤ 3 * (a - 2) - 4 * (a ^ 2 * q) := le_trans hb1_c (sub_le_sub h3a h4q)
    linarith only [h4]
  have hb1 : 0 ≤ b1 := by
    rw [show b1 = p ^ 2 * (3 * (a - 2) - 4 * a ^ 2 * q) + 4 * a * q * p + a * q ^ 2 by
      dsimp [b1]; ring]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg p) hb1_in)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos) hq_pos.le) hp_pos))
      (mul_nonneg ha_pos (sq_nonneg q))
  have ha2pq : a ^ 2 * p ^ 2 * q ≤ (8 / 3) ^ 2 * (1 / 21) := by
    have hp2_le : p ^ 2 ≤ 1 := by nlinarith only [hp_pos, hp1]
    have ha2p2 : a ^ 2 * p ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) hp2_le
    exact (mul_le_mul_of_nonneg_right ha2p2 hq_pos.le).trans ha2q
  have hb2_c : (0 : ℝ) ≤ 3 * (a₀ - 2) * (20 / 21) - 2 * ((8 / 3) ^ 2 * (1 / 21)) := by
    dsimp [a₀]; norm_num
  have hb2_in : 0 ≤ 3 * (a - 2) * p - 2 * a ^ 2 * p ^ 2 * q := by
    have h2 : 0 ≤ 3 * (a - 2) * p - 2 * (a ^ 2 * p ^ 2 * q) := by linarith only [hb2_c, hap, ha2pq]
    linarith only [h2]
  have hb2 : 0 ≤ b2 := by
    rw [show b2 = (3 * (a - 2) * p - 2 * a ^ 2 * p ^ 2 * q) + 2 * a * q by
      dsimp [b2]; ring]
    exact add_nonneg hb2_in (mul_nonneg (mul_nonneg two_pos.le ha_pos) hq_pos.le)
  have hq_rhs : 0 ≤ b0 + b1 * u + b2 * u ^ 2 + (a - 2) * u ^ 3 := by
    have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
    have hu_cu : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
    have ha2_nn : 0 ≤ a - 2 := sub_nonneg.mpr ha_ge2
    nlinarith only [hb0, hb1, hb2, hu_pos, hu_sq, hu_cu, ha2_nn]
  rw [← hmul_eq] at hq_rhs
  exact nonneg_of_mul_nonneg_right hq_rhs (pow_pos hq_pos 3)

private lemma poly_cubic_m_ge_20 {p m : ℝ} (hp_lo : 12 / 17 < p) (hm : 20 ≤ m)
    (hmp : p < m / (m + 1)) :
    0 ≤ ((2 + (2 / 3) * (2 * p - 1) ^ 2) - 2) * m ^ 3 +
        2 * (2 + (2 / 3) * (2 * p - 1) ^ 2) * m ^ 2 +
        (2 + (2 / 3) * (2 * p - 1) ^ 2) * m -
      2 * (2 + (2 / 3) * (2 * p - 1) ^ 2) ^ 2 * (m + 1) ^ 2 * p ^ 2 := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hp1 : p < 1 := hmp.trans ((div_lt_one hm1_pos).mpr (by linarith))
  let a : ℝ := 2 + (2 / 3) * (2 * p - 1) ^ 2
  have ha_ge2 : 2 ≤ a := by dsimp [a]; linarith [sq_nonneg (2 * p - 1)]
  have ha_le : a ≤ 8 / 3 := by
    dsimp [a]; have : 0 ≤ 2 * p - 1 := by linarith
    have : 2 * p - 1 ≤ 1 := by linarith
    nlinarith
  change 0 ≤ (a - 2) * m ^ 3 + 2 * a * m ^ 2 + a * m - 2 * a ^ 2 * (m + 1) ^ 2 * p ^ 2
  rcases le_or_gt p (20 / 21) with hp_le | hp_gt
  · exact poly_cubic_m_ge_20_le hp_lo hp_le hm ha_ge2 ha_le rfl
  · exact poly_cubic_m_ge_20_gt hp_gt hp1 hmp hm1_pos ha_ge2 ha_le rfl

private lemma b_eta_sq_add_c_ge_half_d_sq_le19 {m : ℕ} {p η a : ℝ}
    (hm_lo : (10 : ℝ) ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ 19)
    (hp_lo : (12 / 17 : ℝ) < p) (hη_gt : (27 / 200 : ℝ) < η)
    (hupper : p + η < (m : ℝ) / ((m : ℝ) + 1))
    (ha_eq : a = 2 + (2 / 3) * (2 * p - 1) ^ 2) :
    0 ≤ (((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3) * η ^ 2 +
        (m : ℝ) * a * p ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_lo]
  have hm_div : (m : ℝ) / ((m : ℝ) + 1) ≤ 19 / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hm_hi]
  have hp_lt_hi : p < 163 / 200 := by linarith only [hupper, hm_div, hη_gt]
  have hη_lt_hi : η < 1 / 4 := by linarith only [hupper, hm_div, hp_lo]
  have ha_ge : (211 / 100 : ℝ) ≤ a := by
    rw [ha_eq]
    have h1 : (0 : ℝ) ≤ 2 * (12 / 17 : ℝ) - 1 := by norm_num
    have h2 : 2 * (12 / 17 : ℝ) - 1 ≤ 2 * p - 1 := by linarith only [hp_lo]
    nlinarith
  have ha_le : a ≤ 8 / 3 := by
    rw [ha_eq]
    have h1 : 0 ≤ 2 * p - 1 := by linarith only [hp_lo]
    have h2 : 2 * p - 1 ≤ 1 := by linarith only [hp_lt_hi]
    nlinarith
  have hp_nn : 0 ≤ p := by linarith only [hp_lo]
  have hp2_le : p ^ 2 ≤ (163 / 200) ^ 2 := by nlinarith only [hp_nn, hp_lt_hi]
  have hp2_ge : (12 / 17 : ℝ) ^ 2 ≤ p ^ 2 := by nlinarith only [hp_lo]
  have hmono_a :
      (m : ℝ) * (211 / 100) - 2 * (211 / 100) ^ 2 * p ^ 2 ≤
        (m : ℝ) * a - 2 * a ^ 2 * p ^ 2 := by
    have hdiff : ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) -
          ((m : ℝ) * (211 / 100) - 2 * (211 / 100) ^ 2 * p ^ 2) =
        (a - 211 / 100) * ((m : ℝ) - 2 * p ^ 2 * (a + 211 / 100)) := by ring
    have hprod : p ^ 2 * (a + 211 / 100) ≤ (163 / 200) ^ 2 * (8 / 3 + 211 / 100) :=
      mul_le_mul hp2_le (by linarith only [ha_le]) (by linarith only [ha_ge]) (by norm_num)
    have hfac : 0 ≤ (m : ℝ) - 2 * p ^ 2 * (a + 211 / 100) := by linarith only [hm_lo, hprod]
    have hprod_nn : 0 ≤ (a - 211 / 100) * ((m : ℝ) - 2 * p ^ 2 * (a + 211 / 100)) :=
      mul_nonneg (sub_nonneg.mpr ha_ge) hfac
    linarith only [hdiff, hprod_nn]
  have hmono_ap :
      (m : ℝ) * (211 / 100) - 2 * (211 / 100) ^ 2 * (163 / 200) ^ 2 ≤
        (m : ℝ) * a - 2 * a ^ 2 * p ^ 2 := by
    have hrem : 0 ≤ 2 * (211 / 100 : ℝ) ^ 2 * ((163 / 200) ^ 2 - p ^ 2) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr hp2_le)
    linarith only [hmono_a, hrem]
  let coeff_lo : ℝ :=
    ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * (211 / 100) - 2 * (211 / 100) ^ 2 * (163 / 200) ^ 2) -
      2 * (m : ℝ) ^ 3
  have hcoeff_le : coeff_lo ≤
      ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left hmono_ap (sq_nonneg _)) _
  have hcap : (m : ℝ) * (211 / 100) * (12 / 17) ^ 2 ≤ (m : ℝ) * a * p ^ 2 := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ha_ge hp2_ge (by norm_num) (by linarith only [ha_ge])) hm_pos.le
  rcases le_or_gt 0 coeff_lo with hcl | hcl
  · have hbr_nonneg :
        0 ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3 := by
      linarith only [hcl, hcoeff_le]
    have hm_nn : 0 ≤ (m : ℝ) * a * p ^ 2 :=
      mul_nonneg (mul_nonneg hm_pos.le (by linarith only [ha_ge])) (sq_nonneg p)
    exact add_nonneg (mul_nonneg hbr_nonneg (sq_nonneg η)) hm_nn
  · have hη_nn : 0 ≤ η := by linarith only [hη_gt]
    have hη2_le : η ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith only [hη_nn, hη_lt_hi]
    have hmul_c : coeff_lo * (1 / 4) ^ 2 ≤ coeff_lo * η ^ 2 :=
      mul_le_mul_of_nonpos_left hη2_le hcl.le
    have hmul_η : coeff_lo * η ^ 2 ≤
        (((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3) * η ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg η)
    let t : ℝ := (m : ℝ) - 10
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hm_lo]
    have hP_eq :
        coeff_lo * (1 / 4) ^ 2 + (m : ℝ) * (211 / 100) * (12 / 17) ^ 2 =
          (327983516919 / 924800000000 : ℝ) + (179612410629 / 462400000000 : ℝ) * t +
            (321121551 / 3200000000 : ℝ) * t ^ 2 + (11 / 1600 : ℝ) * t ^ 3 := by
      dsimp [coeff_lo, t]; ring
    have hP_pos : 0 ≤ coeff_lo * (1 / 4) ^ 2 + (m : ℝ) * (211 / 100) * (12 / 17) ^ 2 := by
      rw [hP_eq]; positivity
    linarith only [hcap, hmul_c, hmul_η, hP_pos]

private lemma b_eta_sq_add_c_ge_half_d_sq {m : ℕ} (hm : 1 ≤ m) {p η : ℝ}
    (hp_sq : 1 / 2 < p ^ 2) (hp0 : 0 ≤ p) (hη0 : 0 < η)
    (hlog : Real.log 2 < 2 * (m : ℝ) * η ^ 2)
    (hupper : p + η < (m : ℝ) / ((m : ℝ) + 1)) :
    0 ≤ (((2 + (2 / 3) * (2 * p - 1) ^ 2 - 2) * (m : ℝ) +
          2 * (2 + (2 / 3) * (2 * p - 1) ^ 2) +
          (2 + (2 / 3) * (2 * p - 1) ^ 2) / (m : ℝ)) * η ^ 2 +
          (2 + (2 / 3) * (2 * p - 1) ^ 2) * p ^ 2 / (m : ℝ)) -
        (2 * (2 + (2 / 3) * (2 * p - 1) ^ 2) * (1 + 1 / (m : ℝ)) * p * η) ^ 2 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_lo : (12 / 17 : ℝ) < p := by nlinarith
  have hlog_d9 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rcases le_or_gt m 9 with hm9 | hm10
  · exfalso
    have hm_cast : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    have hdiv_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 9 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hη_lt : η < 9 / 10 - 12 / 17 := by linarith
    have hcontra : 2 * (m : ℝ) * η ^ 2 < 0.6931471803 := by nlinarith [sq_nonneg η]
    linarith
  let a : ℝ := 2 + (2 / 3) * (2 * p - 1) ^ 2
  let BηC : ℝ := ((a - 2) * (m : ℝ) + 2 * a + a / (m : ℝ)) * η ^ 2 + a * p ^ 2 / (m : ℝ)
  let D : ℝ := 2 * a * (1 + 1 / (m : ℝ)) * p * η
  change 0 ≤ BηC - D ^ 2 / 2
  have hm2_eq :
      (m : ℝ) ^ 2 * (BηC - D ^ 2 / 2) =
        (((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3) * η ^ 2 +
          (m : ℝ) * a * p ^ 2 := by dsimp [BηC, D]; field_simp [hm_pos.ne']; ring
  have hm2_nonneg : 0 ≤ (m : ℝ) ^ 2 * (BηC - D ^ 2 / 2) := by
    rw [hm2_eq]
    rcases le_or_gt m 19 with hm19 | hm20
    · have hm_lo : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 10 ≤ m by omega)
      have hm_hi : (m : ℝ) ≤ 19 := by exact_mod_cast hm19
      have hη_gt : (27 / 200 : ℝ) < η := by nlinarith [sq_nonneg η]
      exact b_eta_sq_add_c_ge_half_d_sq_le19 hm_lo hm_hi hp_lo hη_gt hupper rfl
    · have hm20_real : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 20 ≤ m by omega)
      have hcub := poly_cubic_m_ge_20 hp_lo hm20_real (by linarith)
      have hbr_nonneg :
          0 ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3 := by
        rw [show ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * a - 2 * a ^ 2 * p ^ 2) - 2 * (m : ℝ) ^ 3 =
            (a - 2) * (m : ℝ) ^ 3 + 2 * a * (m : ℝ) ^ 2 + a * (m : ℝ) -
              2 * a ^ 2 * ((m : ℝ) + 1) ^ 2 * p ^ 2 by ring]
        exact hcub
      positivity
  exact nonneg_of_mul_nonneg_right hm2_nonneg (sq_pos_of_pos hm_pos)

private lemma binomial_real_abs_div_succ_sub_gt_le_exp_ks {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hp_sq : 1 / 2 < (p : ℝ) ^ 2)
    {η : ℝ} (hη0 : 0 < η) (hlog : Real.log 2 < 2 * (m : ℝ) * η ^ 2)
    (hdm : 0 < η - ((p : ℝ) - η) / (m : ℝ)) :
    (Bin(m, p)).real {k : ℕ | η < |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp12 : 1 / 2 < (p : ℝ) := by nlinarith [p.2.1]
  have hks_pos : 0 < kearnsSaulConst (p : ℝ) := kearnsSaulConst_pos ⟨hp0, hp1⟩
  let c : ℝ≥0 := Real.toNNReal (2 * kearnsSaulConst (p : ℝ))
  have hc_eq : (c : ℝ) = 2 * kearnsSaulConst (p : ℝ) :=
    Real.coe_toNNReal _ (mul_nonneg two_pos.le hks_pos.le)
  have hc0 : 0 < (c : ℝ) := by rw [hc_eq]; positivity
  have hBer : HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) c (bernoulliMeasure (1 : ℝ) 0 p) :=
    hasSubgaussianMGF_sub_bernoulliMeasure hp0 hp1
  let a : ℝ := 2 + (2 / 3) * (2 * (p : ℝ) - 1) ^ 2
  have ha_ge2 : 2 ≤ a := by dsimp [a]; linarith [sq_nonneg (2 * (p : ℝ) - 1)]
  have ha_le_inv : a ≤ 1 / (2 * (c : ℝ)) := by
    rw [hc_eq, show 2 * (2 * kearnsSaulConst (p : ℝ)) = 4 * kearnsSaulConst (p : ℝ) by ring]
    exact inv_four_mul_kearnsSaulConst_ge hp12 hp1
  have hexp_a (d : ℝ) :
      Real.exp (-(m : ℝ) * d ^ 2 / (2 * (c : ℝ))) ≤ Real.exp (-(m : ℝ) * a * d ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (m : ℝ) * d ^ 2 * a ≤ (m : ℝ) * d ^ 2 * (1 / (2 * (c : ℝ))) :=
      mul_le_mul_of_nonneg_left ha_le_inv (by positivity)
    have hdiv : -(m : ℝ) * d ^ 2 / (2 * (c : ℝ)) = -((m : ℝ) * d ^ 2 * (1 / (2 * (c : ℝ)))) := by
      ring
    have ha' : -(m : ℝ) * a * d ^ 2 = -((m : ℝ) * d ^ 2 * a) := by ring
    linarith only [hmul, hdiv, ha']
  let dp : ℝ := η + ((p : ℝ) + η) / (m : ℝ)
  let dm : ℝ := η - ((p : ℝ) - η) / (m : ℝ)
  have hsplit :
      {k : ℕ | η < |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)|} ⊆
        {k : ℕ | η < (k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)} ∪
          {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} := by
    intro k hk; rw [Set.mem_ofPred_eq, lt_abs] at hk
    rcases hk with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  have htwo_side :=
    (measureReal_mono hsplit (measure_ne_top Bin(m, p) _)).trans (measureReal_union_le _ _)
  rcases le_or_gt (p : ℝ) η with hpη | hpη
  · have hlower0 :
        (Bin(m, p)).real {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} = 0 := by
      rw [show {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} = ∅ by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hk0 : 0 ≤ (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith, measureReal_empty]
    have hupper :=
      (binomial_upper_tail_le_of_hasSubgaussianMGF hm hc0 hBer hη0.le).trans (hexp_a dp)
    have hdp_ge : η ≤ dp := by
      dsimp [dp]; have := p.2.1; exact le_add_of_nonneg_right (by positivity)
    have hexp_le : Real.exp (-(m : ℝ) * a * dp ^ 2) ≤ Real.exp (-2 * (m : ℝ) * η ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : η ^ 2 ≤ dp ^ 2 := by nlinarith
      have hma : 2 * (m : ℝ) ≤ (m : ℝ) * a := by nlinarith
      nlinarith [sq_nonneg η]
    linarith [Real.exp_pos (-2 * (m : ℝ) * η ^ 2)]
  · rcases le_or_gt ((m : ℝ) / ((m : ℝ) + 1)) ((p : ℝ) + η) with hup | hup
    · have hupper0 :
          (Bin(m, p)).real {k : ℕ | η < (k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)} = 0 := by
        rw [binomial_real_eq_sum_Iic]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hk)
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hle : (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          rw [hcast]; exact div_le_div_of_nonneg_right hkm (by positivity)
        split_ifs with hlt <;> [linarith; rfl]
      have hlower :=
        (binomial_lower_tail_le_of_hasSubgaussianMGF hm hc0 hBer hdm.le).trans (hexp_a dm)
      have hdiff_le : 2 * (m : ℝ) * η ^ 2 - (m : ℝ) * a * dm ^ 2 ≤ 2 / 3 :=
        two_mul_sq_sub_ks_lower_le hm hp12.le hp1.le
      have hlog_gt : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hexp_le : Real.exp (-(m : ℝ) * a * dm ^ 2) ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
        rw [show 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) =
            Real.exp (Real.log 2 - 2 * (m : ℝ) * η ^ 2) by
          rw [show Real.log 2 - 2 * (m : ℝ) * η ^ 2 = Real.log 2 + (-2 * (m : ℝ) * η ^ 2) by ring,
            Real.exp_add, Real.exp_log two_pos]]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    · have hupper :=
        (binomial_upper_tail_le_of_hasSubgaussianMGF hm hc0 hBer hη0.le).trans (hexp_a dp)
      have hlower :=
        (binomial_lower_tail_le_of_hasSubgaussianMGF hm hc0 hBer hdm.le).trans (hexp_a dm)
      let BηC : ℝ := ((a - 2) * (m : ℝ) + 2 * a + a / (m : ℝ)) * η ^ 2 + a * (p : ℝ) ^ 2 / (m : ℝ)
      let D : ℝ := 2 * a * (1 + 1 / (m : ℝ)) * (p : ℝ) * η
      have h1_eq : -(m : ℝ) * a * dp ^ 2 = -2 * (m : ℝ) * η ^ 2 - BηC - D := by
        dsimp [dp, BηC, D]; field_simp [hm_pos.ne']; ring
      have h2_eq : -(m : ℝ) * a * dm ^ 2 = -2 * (m : ℝ) * η ^ 2 - BηC + D := by
        dsimp [dm, BηC, D]; field_simp [hm_pos.ne']; ring
      have hsum_eq :
          Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC - D) +
              Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC + D) =
            2 * Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC) * Real.cosh D := by
        rw [Real.cosh_eq,
          show -2 * (m : ℝ) * η ^ 2 - BηC - D = (-2 * (m : ℝ) * η ^ 2 - BηC) + (-D) by ring,
          show -2 * (m : ℝ) * η ^ 2 - BηC + D = (-2 * (m : ℝ) * η ^ 2 - BηC) + D by ring,
          Real.exp_add, Real.exp_add]
        ring
      have hmargin : 0 ≤ BηC - D ^ 2 / 2 :=
        b_eta_sq_add_c_ge_half_d_sq hm hp_sq p.2.1 hη0 hlog hup
      have hexp_le :
          2 * Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC) * Real.exp (D ^ 2 / 2) ≤
            2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      calc (Bin(m, p)).real {k : ℕ | η < |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)|}
          ≤ Real.exp (-(m : ℝ) * a * dp ^ 2) + Real.exp (-(m : ℝ) * a * dm ^ 2) := by linarith
        _ = 2 * Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC) * Real.cosh D := by rw [h1_eq, h2_eq, hsum_eq]
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2 - BηC) * Real.exp (D ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq D) (by positivity)
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := hexp_le

/-- Shifted-denominator exponential tail inequality for a binomial random variable
$\mathrm{Bin}(m, p)$: for $m \ge 1$ and $\eta \ge 0$,
$\mathbb{P}(|\mathrm{Bin}(m, p) / (m + 1) - p| > \eta) \le 2 \exp(-2 m \eta^2)$. -/
theorem binomial_real_abs_div_succ_sub_gt_le_exp {m : ℕ} (hm : 1 ≤ m) (p : unitInterval)
    {η : ℝ} (hη : 0 ≤ η) :
    (Bin(m, p)).real {k : ℕ | η < |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  rcases le_or_gt (2 * (m : ℝ) * η ^ 2) (Real.log 2) with hlog_le | hlog_lt
  · have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-2 * (m : ℝ) * η ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h1
    exact measureReal_le_one.trans (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_contra hnot
    have h0 : η = 0 := le_antisymm (not_lt.mp hnot) hη
    rw [h0] at hlog_lt; norm_num at hlog_lt; linarith
  have hlog_d9 : (1 / 2 : ℝ) < 2 * (m : ℝ) * η ^ 2 := by
    have := Real.log_two_gt_d9; linarith
  have hη_mul : 1 < ((m : ℝ) + 1) * η := by
    have h1 : 4 * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have h2 : 2 * (m : ℝ) < 2 * (m : ℝ) * (((m : ℝ) + 1) * η) ^ 2 := by
      have hmul_le : 2 * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * (1 / 2) := by linarith
      have hmul_lt : ((m : ℝ) + 1) ^ 2 * (1 / 2) < ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) * η ^ 2) :=
        mul_lt_mul_of_pos_left hlog_d9 (by positivity)
      have hrhs : ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) * η ^ 2) =
          2 * (m : ℝ) * (((m : ℝ) + 1) * η) ^ 2 := by ring
      linarith
    have hsq : 1 < (((m : ℝ) + 1) * η) ^ 2 := by nlinarith
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) hη_pos]
  rcases le_or_gt 1 η with hη1 | hη1
  · rw [binomial_real_eq_sum_Iic]
    refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans_le (by positivity)
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hk)
    have hdiv_le1 : (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by push_cast; linarith) (by positivity)
    have hdiv_nonneg : 0 ≤ (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    have habs : |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p.2.2], by linarith [p.2.1]⟩
    split_ifs with hlt <;> [linarith; rfl]
  rcases p.2.1.eq_or_lt with hp0_eq | hp0_lt
  · rw [binomial_real_eq_sum_Iic]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans_le (by positivity)
    split_ifs with hk
    · cases k with
      | zero => exfalso; simp only [Nat.cast_zero, zero_div, ← hp0_eq, sub_zero, abs_zero] at hk
                linarith
      | succ k => simp [← hp0_eq, zero_pow (Nat.succ_ne_zero k)]
    · rfl
  rcases p.2.2.eq_or_lt with hp1_eq | hp1_lt
  · rw [binomial_real_eq_sum_Iic]
    refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans_le (by positivity)
    have hkm : k ≤ m := Finset.mem_Iic.mp hk
    split_ifs with hlt
    · rcases eq_or_lt_of_le hkm with hkm_eq | hklt
      · exfalso
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have habs : |(m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1| = 1 / ((m : ℝ) + 1) := by
          rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
            show (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) by
              field_simp [hm1_pos.ne']; ring, abs_neg, abs_of_nonneg (by positivity)]
        rw [hkm_eq, hp1_eq, habs] at hlt
        have : 1 / ((m : ℝ) + 1) < η := (div_lt_iff₀' hm1_pos).mpr hη_mul
        linarith
      · rw [hp1_eq, sub_self, zero_pow (by omega)]; ring
    · rfl
  have hdm_pos : 0 < η - ((p : ℝ) - η) / (m : ℝ) := by
    rw [show η - ((p : ℝ) - η) / (m : ℝ) = (((m : ℝ) + 1) * η - (p : ℝ)) / (m : ℝ) by
      field_simp [hm_pos.ne']; ring]
    exact div_pos (by linarith [p.2.2]) hm_pos
  rcases le_or_gt ((p : ℝ) ^ 2) (1 / 2) with hp_sq | hp_sq
  · have hBer_hoeff :
        HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) ((1 / 2 : ℝ≥0) ^ 2)
          (bernoulliMeasure (1 : ℝ) 0 p) := by
      have hae_01 : ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 p, x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
          (by simp) (by simp)
      have hmean : (bernoulliMeasure (1 : ℝ) 0 p)[id] = (p : ℝ) :=
        TauCeti.Probability.integral_id_bernoulliMeasure p
      have hlen : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by ext; norm_num
      have hsg := hasSubgaussianMGF_of_mem_Icc (X := id) aemeasurable_id hae_01
      rw [hmean, hlen] at hsg; exact hsg
    have hc0 : (0 : ℝ) < (((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := by norm_num
    have hsplit :
        {k : ℕ | η < |(k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)|} ⊆
          {k : ℕ | η < (k : ℝ) / ((m + 1 : ℕ) : ℝ) - (p : ℝ)} ∪
            {k : ℕ | η < (p : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)} := by
      intro k hk; rw [Set.mem_ofPred_eq, lt_abs] at hk
      rcases hk with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
    have h2c : 2 * (((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have hupper := binomial_upper_tail_le_of_hasSubgaussianMGF hm hc0 hBer_hoeff hη
    have hlower := binomial_lower_tail_le_of_hasSubgaussianMGF hm hc0 hBer_hoeff hdm_pos.le
    rw [h2c, show -(m : ℝ) * (η + ((p : ℝ) + η) / (m : ℝ)) ^ 2 / (1 / 2) =
        -2 * (m : ℝ) * (η + ((p : ℝ) + η) / (m : ℝ)) ^ 2 by ring] at hupper
    rw [h2c, show -(m : ℝ) * (η - ((p : ℝ) - η) / (m : ℝ)) ^ 2 / (1 / 2) =
        -2 * (m : ℝ) * (η - ((p : ℝ) - η) / (m : ℝ)) ^ 2 by ring] at hlower
    have htwo :=
      (measureReal_mono hsplit (measure_ne_top Bin(m, p) _)).trans (measureReal_union_le _ _)
    have hcosh := exp_sub_add_exp_add_le_two_mul_exp hm hp_sq (η := η)
    linarith
  · exact binomial_real_abs_div_succ_sub_gt_le_exp_ks hm hp0_lt hp1_lt hp_sq hη_pos hlog_lt
      hdm_pos

end Papers.arxiv_2610_29564
