module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2607_05928.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2607_05928.ReversedELAsymptotics
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Necessary Scaling Condition and Entire-Solution Characterization for Reversed Herbst Systems

This module establishes the Pohozaev-type scaling necessity (`IsReversedELCritical`) — both under
differentiability of `(u, v)` and unconditionally via direct ray differentiability of the integral
representation — and assembles the complete three-part characterization of positive entire
solutions of the reversed Herbst Euler–Lagrange system in the super-dimensional regime
$\beta > n \ge 1$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».reversed_el_necessary_condition`: derivation of
  `IsReversedELCritical n β p₁ p₂` (`1 / (p₁ - 1) + 1 / (p₂ - 1) = 2 * β / n - 1`) for
  differentiable positive entire solutions.
- `Papers.«arxiv-2607.05928».reversed_el_necessary_condition_unconditional`: unconditional
  necessity of `IsReversedELCritical n β p₁ p₂` without assuming differentiability of `u` or `v`.
- `Papers.«arxiv-2607.05928».reversed_el_entire_solution_properties`: combined three-part main
  characterization of positive entire solutions in the regime `β > n`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.4 (`\label{th3}`, `L413-427`): `reversed_el_entire_solution_properties`.
  - Remark following Theorem 1.4 (`L429-434`): `reversed_el_necessary_condition_unconditional`.
  - Proposition 5.3 (`\label{prop3}`, `L1239-1401`): `reversed_el_necessary_condition`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

/-! ### Part 1: Ray Lipschitz bounds and reverse Hölder scaling inequalities -/

private lemma nontrivial_euc {n : ℕ} (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma ae_ne_zero_euc {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have := nontrivial_euc hn; exact (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0

private lemma integrable_of_ball_and_compl {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hb : IntegrableOn f (ball x R) volume)
    (hc : IntegrableOn f (closedBall x R)ᶜ volume) : Integrable f volume := by
  have := nontrivial_euc hn
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall x R)]
  exact (hb.congr_set_ae (Measure.addHaar_closedBall_ae_eq_ball volume x R)).union hc

private lemma rpow_between_upper {a b t : ℝ} (ha : 0 < a) (hab : a ≤ t) (htb : t ≤ b)
    (r : ℝ) : t ^ r ≤ max (a ^ r) (b ^ r) := by
  rcases le_or_gt 0 r with hr | hr
  · exact (Real.rpow_le_rpow (ha.le.trans hab) htb hr).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hab hr.le).trans (le_max_left _ _)

private lemma mul_rpow_neg_eq {a p : ℝ} (ha : 0 < a) : a * a ^ (-p) = a ^ (1 - p) := by
  rw [show a * a ^ (-p) = a ^ (1 : ℝ) * a ^ (-p) by rw [Real.rpow_one],
    ← Real.rpow_add ha, sub_eq_add_neg]

private lemma abs_rpow_sub_rpow_le (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ γ - b ^ γ| ≤ |γ| * max (a ^ (γ - 1)) (b ^ (γ - 1)) * |a - b| := by
  have aux : ∀ {x y : ℝ}, 0 < x → x < y →
      |x ^ γ - y ^ γ| ≤ |γ| * max (x ^ (γ - 1)) (y ^ (γ - 1)) * |x - y| := by
    intro x y hx hxy
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Icc x y) := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (hx.trans_le ht.1).ne')).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
      (fun t : ℝ ↦ γ * t ^ (γ - 1)) hxy hcont
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne'))
    have heq : y ^ γ - x ^ γ = γ * c ^ (γ - 1) * (y - x) :=
      ((eq_div_iff (sub_ne_zero.2 hxy.ne')).1 hslope).symm
    rw [abs_sub_comm x y, abs_sub_comm (x ^ γ) (y ^ γ), heq, abs_mul, abs_mul,
      abs_of_pos (sub_pos.2 hxy), abs_of_pos (Real.rpow_pos_of_pos (hx.trans hc.1) _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_between_upper hx hc.1.le hc.2.le _) (abs_nonneg γ))
      (sub_pos.2 hxy).le
  rcases lt_trichotomy a b with h | rfl | h
  · exact aux ha h
  · simp
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]; exact aux hb h

private lemma eq_of_hasDerivAt_of_rpow_mul_le {F : ℝ → ℝ} {L α I₀ : ℝ}
    (hF : HasDerivAt F L 1) (hF1 : F 1 = I₀) (hle : ∀ μ > 0, μ ^ α * I₀ ≤ F μ) :
    L = α * I₀ := by
  have hg : HasDerivAt (fun μ : ℝ ↦ μ ^ α * I₀) (α * I₀) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)).mul_const I₀
  have hmin : IsLocalMin (fun μ : ℝ ↦ F μ - μ ^ α * I₀) 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun μ hμ ↦ by
      dsimp only; rw [hF1, Real.one_rpow, one_mul, sub_self]; exact sub_nonneg.2 (hle μ hμ)
  exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero (hF.sub hg))

private lemma hasDerivAt_integral_at_one_of_lip {n : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {Φ' B : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ_meas : ∀ μ : ℝ, 0 < μ → AEStronglyMeasurable (Φ μ) volume)
    (hΦ1_int : Integrable (Φ 1) volume) (hB_int : Integrable B volume)
    (h_lip : ∀ᵐ a ∂volume,
      LipschitzOnWith (Real.nnabs (B a)) (fun μ ↦ Φ μ a) (Icc (7 / 8 : ℝ) (9 / 8)))
    (h_deriv : ∀ᵐ a ∂volume, HasDerivAt (fun μ ↦ Φ μ a) (Φ' a) 1) :
    HasDerivAt (fun μ ↦ ∫ a, Φ μ a) (∫ a, Φ' a) 1 := by
  have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
  have hΦ'_meas : AEStronglyMeasurable Φ' volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) a ↦ (((k : ℝ) + 1)⁻¹)⁻¹ • (Φ (1 + ((k : ℝ) + 1)⁻¹) a - Φ 1 a))
      (fun k ↦ ((hΦ_meas (1 + ((k : ℝ) + 1)⁻¹) (by positivity)).sub
        hΦ1_int.aestronglyMeasurable).const_smul (((k : ℝ) + 1)⁻¹)⁻¹) ?_
    filter_upwards [h_deriv] with a ha
    exact (hasDerivAt_iff_tendsto_slope_zero.1 ha).comp hseq
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) hΦ_meas)
    hΦ1_int hΦ'_meas h_lip hB_int h_deriv).2

private lemma ray_potential_lipschitz {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : (n : ℝ) < β)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    {C_P C_B : ℝ} (hC_P : 0 < C_P) (hC_B : 0 < C_B)
    (hg_int : ∀ z, Integrable (fun y ↦ ‖z - y‖ ^ (β - (n : ℝ)) * g y) volume)
    (hg_ub : ∀ z, (∫ y, ‖z - y‖ ^ (β - (n : ℝ)) * g y) ≤ C_P * (1 + ‖z‖) ^ (β - (n : ℝ)))
    (hg_ball : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∀ y ∈ ball x (‖x‖ / 2), ‖x‖ ^ β * g y ≤ C_B * (1 + ‖x‖) ^ (β - (n : ℝ))) :
    ∃ K > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ μ₁ ∈ Icc (7 / 8 : ℝ) (9 / 8), ∀ μ₂ ∈ Icc (7 / 8 : ℝ) (9 / 8),
        |(∫ y, ‖μ₁ • x - y‖ ^ (β - (n : ℝ)) * g y) -
            (∫ y, ‖μ₂ • x - y‖ ^ (β - (n : ℝ)) * g y)| ≤
          K * (1 + ‖x‖) ^ (β - (n : ℝ)) * |μ₁ - μ₂| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ1 : 0 < β - 1 := by linarith
  let γ : ℝ := β - (n : ℝ)
  have hγ : 0 < γ := sub_pos.2 hβ
  have hs_ker : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < γ - 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  let V₁ : ℝ := (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) / (β - 1)
  have hV₁ : 0 ≤ V₁ := div_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hβ1.le
  let K_m : ℝ := max ((3 / 4 : ℝ) ^ (γ - 1)) ((5 / 4 : ℝ) ^ (γ - 1))
  have hK_m : 0 < K_m := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  let K : ℝ := 2 * γ * V₁ * C_B + 2 * γ * K_m * C_P + 1
  refine ⟨K, by positivity, fun x μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [smul_zero, sub_self, abs_zero]; positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxb_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos hx_pos _
  let d : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ |‖μ₁ • x - y‖ ^ γ - ‖μ₂ • x - y‖ ^ γ| * g y
  have hd_int : Integrable d volume := by
    refine ((hg_int (μ₁ • x)).sub (hg_int (μ₂ • x))).norm.congr (Eventually.of_forall fun y ↦ ?_)
    change |‖μ₁ • x - y‖ ^ γ * g y - ‖μ₂ • x - y‖ ^ γ * g y| = d y
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg_nn y)]
  have hdiff_le : |(∫ y, ‖μ₁ • x - y‖ ^ γ * g y) - (∫ y, ‖μ₂ • x - y‖ ^ γ * g y)| ≤
      ∫ y, d y := by
    rw [← integral_sub (hg_int (μ₁ • x)) (hg_int (μ₂ • x)), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
    exact Eventually.of_forall fun y ↦ by
      dsimp only [d]; rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hg_nn y)]
  rw [← integral_add_compl measurableSet_ball hd_int (s := ball x (‖x‖ / 2))] at hdiff_le
  have hball_ker : ∀ {μ : ℝ}, μ ∈ Icc (7 / 8 : ℝ) (9 / 8) →
      IntegrableOn (fun y ↦ ‖μ • x - y‖ ^ (γ - 1)) (ball x (‖x‖ / 2)) volume ∧
        (∫ y in ball x (‖x‖ / 2), ‖μ • x - y‖ ^ (γ - 1)) ≤ V₁ * ‖x‖ ^ (β - 1) := by
    intro μ hμ
    have hsub : ball x (‖x‖ / 2) ⊆ ball (μ • x) ‖x‖ := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have hμ_diff : |μ - 1| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      have h1 : ‖y - μ • x‖ ≤ ‖y - x‖ + |μ - 1| * ‖x‖ := by
        rw [show y - μ • x = (y - x) - (μ - 1) • x by module]
        exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      nlinarith
    have hint_big :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_ker (μ • x) (R := ‖x‖)
    refine ⟨hint_big.mono_set hsub, ?_⟩
    have hmono := setIntegral_mono_set hint_big
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall hsub)
    rw [TauCeti.integral_norm_sub_rpow_ball hs_ker hx_pos.le (μ • x),
      finrank_euclideanSpace_fin, show (n : ℝ) + (γ - 1) = β - 1 by dsimp [γ]; ring] at hmono
    exact hmono.trans_eq (by dsimp [V₁]; ring)
  have hA : (∫ y in ball x (‖x‖ / 2), d y) ≤
      (2 * γ * V₁ * C_B) * (1 + ‖x‖) ^ γ * |μ₁ - μ₂| := by
    let M_x : ℝ := C_B * (1 + ‖x‖) ^ γ * (‖x‖ ^ β)⁻¹
    let c_x : ℝ := γ * (|μ₁ - μ₂| * ‖x‖) * M_x
    obtain ⟨hi1, hb1⟩ := hball_ker hμ₁
    obtain ⟨hi2, hb2⟩ := hball_ker hμ₂
    have hle_ae : ∀ᵐ y ∂(volume.restrict (ball x (‖x‖ / 2))),
        d y ≤ c_x * (‖μ₁ • x - y‖ ^ (γ - 1) + ‖μ₂ • x - y‖ ^ (γ - 1)) := by
      have := nontrivial_euc hn
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae ((volume : Measure _).ae_ne (μ₁ • x)),
        ae_restrict_of_ae ((volume : Measure _).ae_ne (μ₂ • x))] with y hy hy1 hy2
      have hs1 : 0 < ‖μ₁ • x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy1.symm)
      have hs2 : 0 < ‖μ₂ • x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy2.symm)
      have hmvt := abs_rpow_sub_rpow_le γ hs1 hs2
      rw [abs_of_pos hγ] at hmvt
      have hmax : max (‖μ₁ • x - y‖ ^ (γ - 1)) (‖μ₂ • x - y‖ ^ (γ - 1)) ≤
          ‖μ₁ • x - y‖ ^ (γ - 1) + ‖μ₂ • x - y‖ ^ (γ - 1) := by
        rcases max_cases (‖μ₁ • x - y‖ ^ (γ - 1)) (‖μ₂ • x - y‖ ^ (γ - 1)) with
          ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.rpow_nonneg hs2.le (γ - 1)]
        · linarith [Real.rpow_nonneg hs1.le (γ - 1)]
      have hdist : |‖μ₁ • x - y‖ - ‖μ₂ • x - y‖| ≤ |μ₁ - μ₂| * ‖x‖ :=
        (abs_norm_sub_norm_le _ _).trans (by
          rw [show (μ₁ • x - y) - (μ₂ • x - y) = (μ₁ - μ₂) • x by module,
            norm_smul, Real.norm_eq_abs])
      have hg_le : g y ≤ M_x :=
        ((le_div_iff₀' hxb_pos).2 (hg_ball x hx0 y hy)).trans_eq (by dsimp [M_x]; ring)
      exact (mul_le_mul (hmvt.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax hγ.le)
        hdist (abs_nonneg _) (by positivity))) hg_le (hg_nn y) (by positivity)).trans_eq
        (by dsimp [c_x]; ring)
    calc
      (∫ y in ball x (‖x‖ / 2), d y)
        ≤ ∫ y in ball x (‖x‖ / 2), c_x * (‖μ₁ • x - y‖ ^ (γ - 1) + ‖μ₂ • x - y‖ ^ (γ - 1)) :=
          integral_mono_ae hd_int.integrableOn ((hi1.add hi2).const_mul c_x) hle_ae
      _ = c_x * ((∫ y in ball x (‖x‖ / 2), ‖μ₁ • x - y‖ ^ (γ - 1)) +
            ∫ y in ball x (‖x‖ / 2), ‖μ₂ • x - y‖ ^ (γ - 1)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ c_x * (2 * (V₁ * ‖x‖ ^ (β - 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * γ * V₁ * C_B) * (1 + ‖x‖) ^ γ * |μ₁ - μ₂| := by
          dsimp only [c_x, M_x]
          have hpow : ‖x‖ * ‖x‖ ^ (β - 1) * (‖x‖ ^ β)⁻¹ = 1 := by
            rw [← Real.rpow_one_add' hx_pos.le (by linarith),
              show 1 + (β - 1) = β by ring, mul_inv_cancel₀ hxb_pos.ne']
          calc
            γ * (|μ₁ - μ₂| * ‖x‖) * (C_B * (1 + ‖x‖) ^ γ * (‖x‖ ^ β)⁻¹) *
                (2 * (V₁ * ‖x‖ ^ (β - 1)))
              = (2 * γ * V₁ * C_B) * (1 + ‖x‖) ^ γ * |μ₁ - μ₂| *
                  (‖x‖ * ‖x‖ ^ (β - 1) * (‖x‖ ^ β)⁻¹) := by ring
            _ = (2 * γ * V₁ * C_B) * (1 + ‖x‖) ^ γ * |μ₁ - μ₂| := by rw [hpow, mul_one]
  have hAc : (∫ y in (ball x (‖x‖ / 2))ᶜ, d y) ≤
      (2 * γ * K_m * C_P) * (1 + ‖x‖) ^ γ * |μ₁ - μ₂| := by
    let c_out : ℝ := 2 * γ * K_m * |μ₁ - μ₂|
    have hpt : ∀ y ∈ (ball x (‖x‖ / 2))ᶜ, d y ≤ c_out * (‖x - y‖ ^ γ * g y) := by
      intro y hy
      simp only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      have hxy_pos : 0 < ‖x - y‖ := (half_pos hx_pos).trans_le hy
      have hs_bd : ∀ {μ : ℝ}, μ ∈ Icc (7 / 8 : ℝ) (9 / 8) →
          3 / 4 * ‖x - y‖ ≤ ‖μ • x - y‖ ∧ ‖μ • x - y‖ ≤ 5 / 4 * ‖x - y‖ := by
        intro μ hμ
        have hμ_diff : |μ - 1| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
        have h1 : ‖(μ - 1) • x‖ ≤ 1 / 4 * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs]; nlinarith
        refine ⟨?_, ?_⟩
        · have hsub := norm_sub_norm_le (x - y) (-((μ - 1) • x))
          rw [sub_neg_eq_add, norm_neg, show (x - y) + (μ - 1) • x = μ • x - y by module] at hsub
          linarith
        · rw [show μ • x - y = (x - y) + (μ - 1) • x by module]
          linarith [norm_add_le (x - y) ((μ - 1) • x)]
      obtain ⟨h1_lo, h1_hi⟩ := hs_bd hμ₁
      obtain ⟨h2_lo, h2_hi⟩ := hs_bd hμ₂
      have hmvt := abs_rpow_sub_rpow_le γ ((mul_pos (by positivity) hxy_pos).trans_le h1_lo)
        ((mul_pos (by positivity) hxy_pos).trans_le h2_lo)
      rw [abs_of_pos hγ] at hmvt
      have hm_ub : ∀ {s : ℝ}, 3 / 4 * ‖x - y‖ ≤ s → s ≤ 5 / 4 * ‖x - y‖ →
          s ^ (γ - 1) ≤ K_m * ‖x - y‖ ^ (γ - 1) := fun hlo hhi ↦ by
        have := rpow_between_upper (mul_pos (by positivity) hxy_pos) hlo hhi (γ - 1)
        rwa [Real.mul_rpow (by positivity) hxy_pos.le, Real.mul_rpow (by positivity) hxy_pos.le,
          ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hxy_pos.le _)] at this
      have hdist : |‖μ₁ • x - y‖ - ‖μ₂ • x - y‖| ≤ |μ₁ - μ₂| * (2 * ‖x - y‖) :=
        (abs_norm_sub_norm_le _ _).trans (by
          rw [show (μ₁ • x - y) - (μ₂ • x - y) = (μ₁ - μ₂) • x by module,
            norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      have hker_eq : ‖x - y‖ ^ (γ - 1) * ‖x - y‖ = ‖x - y‖ ^ γ := by
        rw [← Real.rpow_add_one hxy_pos.ne', sub_add_cancel]
      exact (mul_le_mul (hmvt.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (max_le (hm_ub h1_lo h1_hi) (hm_ub h2_lo h2_hi)) hγ.le)
        hdist (abs_nonneg _) (by positivity))) (le_refl _) (hg_nn y) (by positivity)).trans_eq
        (by dsimp [c_out]; rw [← hker_eq]; ring)
    have hle1 := setIntegral_mono_on hd_int.integrableOn
      ((hg_int x).integrableOn.const_mul c_out) measurableSet_ball.compl hpt
    rw [integral_const_mul] at hle1
    have hle2 := setIntegral_le_integral (hg_int x)
      (Eventually.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn y))
      (s := (ball x (‖x‖ / 2))ᶜ)
    exact (hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans (hg_ub x)) (by positivity))).trans_eq
      (by dsimp [c_out]; ring)
  have h1x_nn : 0 ≤ (1 + ‖x‖) ^ γ * |μ₁ - μ₂| := by positivity
  exact (hdiff_le.trans (add_le_add hA hAc)).trans (by dsimp [K]; nlinarith)

private lemma u_ray_lipschitz {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    ∃ Ku > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      LipschitzOnWith (Real.nnabs (Ku * u x ^ (1 - p₁)))
        (fun μ : ℝ ↦ u (μ • x) * u x ^ (-p₁)) (Icc (7 / 8 : ℝ) (9 / 8)) := by
  obtain ⟨cu, hcu_pos, Cu, hCu_pos, _, _, _, _, hu_bd, _, _, _⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  have hv_nn := reversed_el_v_nonneg hsol
  have hu_pos : ∀ x, 0 < u x := by rw [isPositiveEntireSolution_def] at hsol; exact hsol.1
  obtain ⟨C_B1, hC_B1, hg₁_ball⟩ := reversed_el_weight_ball_bound hn hβ hsol hp₁
  obtain ⟨Ku₀, hKu₀_pos, hKu₀⟩ := ray_potential_lipschitz hn hβ
    (fun y ↦ mul_nonneg (Real.rpow_nonneg (hv_nn y) _) (Real.rpow_nonneg (norm_nonneg y) _))
    hCu_pos hC_B1 (fun z ↦ (reversed_el_u_bochner_eq hsol z).1)
    (fun z ↦ (reversed_el_u_bochner_eq hsol z).2 ▸ (hu_bd z).2) hg₁_ball
  refine ⟨Ku₀ / cu, div_pos hKu₀_pos hcu_pos, fun x ↦ ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro μ₁ hμ₁ μ₂ hμ₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
    abs_of_pos (mul_pos (div_pos hKu₀_pos hcu_pos) (Real.rpow_pos_of_pos (hu_pos x) _)),
    ← sub_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hu_pos x) _)]
  have hdiff : |u (μ₁ • x) - u (μ₂ • x)| ≤ Ku₀ * (1 + ‖x‖) ^ (β - (n : ℝ)) * |μ₁ - μ₂| := by
    rw [(reversed_el_u_bochner_eq hsol (μ₁ • x)).2, (reversed_el_u_bochner_eq hsol (μ₂ • x)).2]
    exact hKu₀ x μ₁ hμ₁ μ₂ hμ₂
  have h1x : (1 + ‖x‖) ^ (β - (n : ℝ)) ≤ u x / cu := (le_div_iff₀' hcu_pos).2 (hu_bd x).1
  exact (mul_le_mul_of_nonneg_right (hdiff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1x hKu₀_pos.le) (abs_nonneg _)))
    (Real.rpow_nonneg (hu_pos x).le _)).trans_eq
    (by rw [← mul_rpow_neg_eq (hu_pos x)]; ring)

private lemma v_ray_lipschitz {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    ∃ Kv > 0, ∀ y : EuclideanSpace ℝ (Fin n),
      LipschitzOnWith (Real.nnabs (Kv * v y ^ (1 - p₂)))
        (fun lam : ℝ ↦ v (lam • y) * v y ^ (-p₂)) (Icc (7 / 8 : ℝ) (9 / 8)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have hp₁_pos : 0 < p₁ := (div_pos hβ0 hβn).trans hp₁
  obtain ⟨cu, hcu_pos, _, _, cv, hcv_pos, Cv, hCv_pos, hu_bd, hv_bd, _, hCv⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨hu_pos, hv_pos, _, _, _, _, _⟩
  let C_B2 : ℝ := cu ^ (-p₁) * (2 : ℝ) ^ (p₁ * (β - (n : ℝ)))
  have hC_B2 : 0 < C_B2 := by positivity
  have hg₂_ball : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      ∀ y ∈ ball z (‖z‖ / 2), ‖z‖ ^ β * u y ^ (-p₁) ≤ C_B2 * (1 + ‖z‖) ^ (β - (n : ℝ)) := by
    intro z _ y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h1y : (1 + ‖z‖) / 2 ≤ 1 + ‖y‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev y z]
    have hu_lo : cu * ((1 + ‖z‖) / 2) ^ (β - (n : ℝ)) ≤ u y :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1y hβn.le)
        hcu_pos.le).trans (hu_bd y).1
    have hup : u y ^ (-p₁) ≤ C_B2 * (1 + ‖z‖) ^ ((β - (n : ℝ)) * -p₁) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo
        (neg_nonpos.2 hp₁_pos.le)).trans_eq ?_
      rw [Real.mul_rpow hcu_pos.le (by positivity), ← Real.rpow_mul (by positivity),
        div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -((β - (n : ℝ)) * -p₁) = p₁ * (β - (n : ℝ)) by ring]
      dsimp [C_B2]; ring
    have hexp_neg : β + (β - (n : ℝ)) * -p₁ < 0 := by have := (div_lt_iff₀ hβn).1 hp₁; linarith
    calc
      ‖z‖ ^ β * u y ^ (-p₁) ≤ (1 + ‖z‖) ^ β * (C_B2 * (1 + ‖z‖) ^ ((β - (n : ℝ)) * -p₁)) :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg z) (by linarith) hβ0.le) hup
          (Real.rpow_nonneg (hu_pos y).le _) (Real.rpow_nonneg (by positivity) _)
      _ = C_B2 * (1 + ‖z‖) ^ (β + (β - (n : ℝ)) * -p₁) := by
          rw [mul_left_comm, ← Real.rpow_add (by positivity)]
      _ ≤ C_B2 * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [norm_nonneg z]) hexp_neg.le) hC_B2.le
      _ ≤ C_B2 * (1 + ‖z‖) ^ (β - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith [norm_nonneg z]) hβn.le)
            hC_B2.le
  obtain ⟨Kv₀, hKv₀_pos, hKv₀⟩ := ray_potential_lipschitz hn hβ
    (fun y ↦ Real.rpow_nonneg (hu_pos y).le _) hCv_pos hC_B2
    (fun z ↦ (hCv z).1) (fun z ↦ (hCv z).2) hg₂_ball
  let K_pow : ℝ := β * max ((7 / 8 : ℝ) ^ (β - 1)) ((9 / 8 : ℝ) ^ (β - 1))
  let Kv : ℝ := (K_pow * Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) + (9 / 8 : ℝ) ^ β * Kv₀) / cv
  have hKv_pos : 0 < Kv := by positivity
  refine ⟨Kv, hKv_pos, fun y ↦ ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro lam₁ hlam₁ lam₂ hlam₂
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [smul_zero, dist_self]; positivity
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
    abs_of_pos (mul_pos hKv_pos (Real.rpow_pos_of_pos (hv_pos y hy0) _)),
    ← sub_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hv_pos y hy0) _)]
  have hlam1_pos : 0 < lam₁ := by linarith [hlam₁.1]
  have hlam2_pos : 0 < lam₂ := by linarith [hlam₂.1]
  have hv_rep : ∀ {lam : ℝ}, 0 < lam →
      v (lam • y) = (lam ^ β * ∫ z, ‖lam • y - z‖ ^ (β - (n : ℝ)) * u z ^ (-p₁)) * ‖y‖ ^ β :=
    fun {lam} hlam ↦ by
      rw [(reversed_el_v_bochner_eq hsol (lam • y)).2, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam, Real.mul_rpow hlam.le hy_pos.le]; ring
  rw [hv_rep hlam1_pos, hv_rep hlam2_pos, ← sub_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
  let w₁ : ℝ := ∫ z, ‖lam₁ • y - z‖ ^ (β - (n : ℝ)) * u z ^ (-p₁)
  let w₂ : ℝ := ∫ z, ‖lam₂ • y - z‖ ^ (β - (n : ℝ)) * u z ^ (-p₁)
  have hmvt_lam : |lam₁ ^ β - lam₂ ^ β| ≤ K_pow * |lam₁ - lam₂| := by
    have h := abs_rpow_sub_rpow_le β hlam1_pos hlam2_pos
    rw [abs_of_pos hβ0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (max_le (rpow_between_upper (by positivity) hlam₁.1 hlam₁.2 (β - 1))
        (rpow_between_upper (by positivity) hlam₂.1 hlam₂.2 (β - 1))) hβ0.le) (abs_nonneg _))
  have hw₁_nn : 0 ≤ w₁ := integral_nonneg fun z ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hu_pos z).le _)
  have hw₁_ub : w₁ ≤ Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) * (1 + ‖y‖) ^ (β - (n : ℝ)) := by
    refine (hCv (lam₁ • y)).2.trans ?_
    have h1y : 1 + ‖lam₁ • y‖ ≤ 9 / 8 * (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam1_pos]; nlinarith [hlam₁.2, hy_pos]
    calc
      Cv * (1 + ‖lam₁ • y‖) ^ (β - (n : ℝ))
        ≤ Cv * (9 / 8 * (1 + ‖y‖)) ^ (β - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1y hβn.le) hCv_pos.le
      _ = Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) * (1 + ‖y‖) ^ (β - (n : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hsplit : |lam₁ ^ β * w₁ - lam₂ ^ β * w₂| ≤
      (K_pow * Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) + (9 / 8 : ℝ) ^ β * Kv₀) *
        (1 + ‖y‖) ^ (β - (n : ℝ)) * |lam₁ - lam₂| := by
    have ht1 : |lam₁ ^ β - lam₂ ^ β| * w₁ ≤
        K_pow * Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) * (1 + ‖y‖) ^ (β - (n : ℝ)) * |lam₁ - lam₂| :=
      calc
        |lam₁ ^ β - lam₂ ^ β| * w₁
          ≤ (K_pow * |lam₁ - lam₂|) *
              (Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) * (1 + ‖y‖) ^ (β - (n : ℝ))) :=
            mul_le_mul hmvt_lam hw₁_ub hw₁_nn (by positivity)
        _ = _ := by ring
    have ht2 : lam₂ ^ β * |w₁ - w₂| ≤
        (9 / 8 : ℝ) ^ β * Kv₀ * (1 + ‖y‖) ^ (β - (n : ℝ)) * |lam₁ - lam₂| :=
      calc
        lam₂ ^ β * |w₁ - w₂|
          ≤ (9 / 8 : ℝ) ^ β * (Kv₀ * (1 + ‖y‖) ^ (β - (n : ℝ)) * |lam₁ - lam₂|) :=
            mul_le_mul (Real.rpow_le_rpow hlam2_pos.le hlam₂.2 hβ0.le)
              (hKv₀ y lam₁ hlam₁ lam₂ hlam₂) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [show lam₁ ^ β * w₁ - lam₂ ^ β * w₂ = (lam₁ ^ β - lam₂ ^ β) * w₁ + lam₂ ^ β * (w₁ - w₂) by
      ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hw₁_nn, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam2_pos _)]
    linarith
  have hyv : ‖y‖ ^ β * (1 + ‖y‖) ^ (β - (n : ℝ)) ≤ v y / cv := by
    rw [le_div_iff₀' hcv_pos]; linarith [(hv_bd y).1]
  calc
    |lam₁ ^ β * w₁ - lam₂ ^ β * w₂| * ‖y‖ ^ β * v y ^ (-p₂)
      ≤ ((K_pow * Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) + (9 / 8 : ℝ) ^ β * Kv₀) *
          (‖y‖ ^ β * (1 + ‖y‖) ^ (β - (n : ℝ))) * |lam₁ - lam₂|) * v y ^ (-p₂) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hsplit (by positivity)).trans_eq (by ring))
          (Real.rpow_nonneg (hv_pos y hy0).le _)
    _ ≤ ((K_pow * Cv * (9 / 8 : ℝ) ^ (β - (n : ℝ)) + (9 / 8 : ℝ) ^ β * Kv₀) *
          (v y / cv) * |lam₁ - lam₂|) * v y ^ (-p₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hyv (by positivity)) (abs_nonneg _))
          (Real.rpow_nonneg (hv_pos y hy0).le _)
    _ = Kv * v y ^ (1 - p₂) * |lam₁ - lam₂| := by
        dsimp [Kv]; rw [← mul_rpow_neg_eq (hv_pos y hy0)]; ring

private lemma reverse_holder_ray_bound {n : ℕ} {p r : ℝ} (hp : 1 < p) (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hwr_pos : ∀ᵐ x ∂volume, 0 < w (r • x))
    (hw_q : Integrable (fun x ↦ w x ^ (1 - p)) volume)
    (hwr_int : Integrable (fun x ↦ w (r • x) * w x ^ (-p)) volume) :
    r ^ ((n : ℝ) / (p - 1)) * (∫ x, w x ^ (1 - p)) ≤ ∫ x, w (r • x) * w x ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have h1p : (1 - p) ≠ 0 := by linarith
  let θ : ℝ := (p - 1) / p
  let q : ℝ := 1 - p
  have hθ0 : 0 < θ := div_pos hp1 hp0
  have hθ1 : θ < 1 := (div_lt_one hp0).2 (by linarith)
  have hθq : 1 / θ + 1 / q = 1 := by dsimp [θ, q]; field_simp [hp0.ne', hp1.ne', h1p]; ring
  have hqmp : QuasiMeasurePreserving (r • ·)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
    Measure.quasiMeasurePreserving_smul volume hr.ne'
  have hg_m : AEMeasurable (fun x ↦ w (r • x)) volume := hw_meas.comp_quasiMeasurePreserving hqmp
  have hgq : Integrable (fun x ↦ w (r • x) ^ q) volume := by
    refine ⟨(hg_m.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hwr_pos.mono fun x hx ↦ Real.rpow_nonneg hx.le _),
      Measure.lintegral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun x ↦ ENNReal.ofReal (w x ^ q)) hr.ne']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_ofReal
      (hw_pos.mono fun x hx ↦ Real.rpow_nonneg hx.le _)).1 hw_q.2)
  have hrh := MeasureTheory.integral_rpow_mul_integral_rpow_le_integral_mul hθ0 hθ1 hθq
    (hw_meas.pow_const (-p)) hg_m (hw_pos.mono fun x hx ↦ Real.rpow_nonneg hx.le _)
    hwr_pos hgq (hwr_int.congr (Eventually.of_forall fun _ ↦ mul_comm _ _))
  have hint_f : (∫ x, (w x ^ (-p)) ^ θ) = ∫ x, w x ^ (1 - p) :=
    integral_congr_ae (hw_pos.mono fun x hx ↦ by
      dsimp only [θ]
      rw [← Real.rpow_mul hx.le, show -p * ((p - 1) / p) = 1 - p by field_simp [hp0.ne']; ring])
  have hint_g : (∫ x, w (r • x) ^ q) = r ^ (-(n : ℝ)) * ∫ x, w x ^ (1 - p) := by
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (fun x ↦ w x ^ (1 - p)) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg hr.le] at hsmul
    exact hsmul
  set I₀ : ℝ := ∫ x, w x ^ (1 - p)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg_of_ae (hw_pos.mono fun x hx ↦ Real.rpow_nonneg hx.le _)
  rcases hI₀_nn.eq_or_lt with hI0 | hI0
  · rw [← hI0, mul_zero]
    exact integral_nonneg_of_ae ((hw_pos.and hwr_pos).mono fun x ⟨hx1, hx2⟩ ↦
      mul_nonneg hx2.le (Real.rpow_nonneg hx1.le _))
  · rw [hint_f, hint_g] at hrh
    have hlhs :
        I₀ ^ (1 / θ) * (r ^ (-(n : ℝ)) * I₀) ^ (1 / q) = r ^ ((n : ℝ) / (p - 1)) * I₀ := by
      rw [Real.mul_rpow (by positivity) hI₀_nn, ← Real.rpow_mul hr.le,
        show -(n : ℝ) * (1 / q) = (n : ℝ) / (p - 1) by dsimp [q]; field_simp [hp1.ne', h1p]; ring]
      calc
        I₀ ^ (1 / θ) * (r ^ ((n : ℝ) / (p - 1)) * I₀ ^ (1 / q))
          = r ^ ((n : ℝ) / (p - 1)) * (I₀ ^ (1 / θ) * I₀ ^ (1 / q)) := by ring
        _ = r ^ ((n : ℝ) / (p - 1)) * I₀ := by rw [← Real.rpow_add hI0, hθq, Real.rpow_one]
    exact hlhs.symm.trans_le (hrh.trans_eq
      (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)))

private lemma scaling_functional_eq_and_lower_bounds {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    let I₁ : ℝ := ∫ x, u x ^ (1 - p₁)
    let F₁ : ℝ → ℝ := fun μ ↦ μ ^ (-2 * β) * ∫ x, u (μ • x) * u x ^ (-p₁)
    let G₂ : ℝ → ℝ := fun lam ↦ ∫ y, v (lam • y) * v y ^ (-p₂)
    let F₂ : ℝ → ℝ := fun μ ↦ μ ^ (-(n : ℝ)) * G₂ μ⁻¹
    0 < I₁ ∧
      Integrable (fun x ↦ u x ^ (1 - p₁)) volume ∧
      Integrable (fun y ↦ v y ^ (1 - p₂)) volume ∧
      (∀ μ : ℝ, 0 < μ → Integrable (fun x ↦ u (μ • x) * u x ^ (-p₁)) volume) ∧
      (∀ lam : ℝ, 0 < lam → Integrable (fun y ↦ v (lam • y) * v y ^ (-p₂)) volume) ∧
      F₁ 1 = I₁ ∧ G₂ 1 = I₁ ∧ F₂ 1 = I₁ ∧
      (∀ μ : ℝ, 0 < μ → F₁ μ = F₂ μ) ∧
      (∀ μ : ℝ, 0 < μ → μ ^ ((n : ℝ) / (p₁ - 1) - 2 * β) * I₁ ≤ F₁ μ) ∧
      (∀ μ : ℝ, 0 < μ → μ ^ (-(n : ℝ) * p₂ / (p₂ - 1)) * I₁ ≤ F₂ μ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have h2βn : 0 < 2 * β - (n : ℝ) := by linarith
  obtain ⟨hp₂_lo, hp₂_hi⟩ := (reversed_el_exponent_iff hn hβ hsol).1 hp₁
  have hp₁_gt1 : 1 < p₁ := ((one_lt_div hβn).2 (by linarith)).trans hp₁
  have hp₂_gt1 : 1 < p₂ := ((one_lt_div h2βn).2 (by linarith)).trans hp₂_lo
  obtain ⟨cu, hcu_pos, Cu, hCu_pos, cv, hcv_pos, Cv, hCv_pos, hu_bd, hv_bd, _, _⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  have hv_nn := reversed_el_v_nonneg hsol
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨hu_pos, hv_pos, _, hu_loc, hv_loc, hu_eq, hv_eq⟩
  have hu_meas : AEMeasurable u volume := hu_loc.aestronglyMeasurable_univ.aemeasurable
  have hv_meas : AEMeasurable v volume := hv_loc.aestronglyMeasurable_univ.aemeasurable
  have hinv_lp := reversed_el_inv_memLp hn hβ hsol (Or.inl hp₁)
  have hu_q : Integrable (fun x ↦ u x ^ (1 - p₁)) volume := by
    obtain ⟨_, hint⟩ := hinv_lp.1 (p₁ - 1)
      (by have := (div_lt_iff₀ hβn).1 hp₁; rw [div_lt_iff₀ hβn]; linarith)
    exact hint.congr (Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring)
  have hv_q : Integrable (fun y ↦ v y ^ (1 - p₂)) volume := by
    obtain ⟨_, hint⟩ := hinv_lp.2 (p₂ - 1)
      (by have := (div_lt_iff₀ h2βn).1 hp₂_lo; rw [div_lt_iff₀ h2βn]; linarith)
      (by have := (lt_div_iff₀ hβ0).1 hp₂_hi; rw [lt_div_iff₀ hβ0]; linarith)
    exact hint.congr (Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring)
  let I₁ : ℝ := ∫ x, u x ^ (1 - p₁)
  have hI₁_pos : 0 < I₁ := by
    have hsupp : Function.support (fun x ↦ u x ^ (1 - p₁)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (Real.rpow_pos_of_pos (hu_pos x) _).ne'
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hu_pos x).le _) hu_q, hsupp]
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).trans_le
      (measure_mono (subset_univ _))
  have hu_ray_int : ∀ μ : ℝ, 0 < μ → Integrable (fun x ↦ u (μ • x) * u x ^ (-p₁)) volume := by
    intro μ hμ
    let M : ℝ := Cu * (max 1 μ) ^ (β - (n : ℝ)) / cu
    have hqmp : QuasiMeasurePreserving (μ • ·)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
      Measure.quasiMeasurePreserving_smul volume hμ.ne'
    refine (hu_q.const_mul M).mono' ((hu_meas.comp_quasiMeasurePreserving hqmp).mul
      (hu_meas.pow_const (-p₁))).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hu_pos (μ • x)).le (Real.rpow_nonneg (hu_pos x).le _))]
    have h1x : 1 + ‖μ • x‖ ≤ max 1 μ * (1 + ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
      nlinarith [le_max_left 1 μ, le_max_right 1 μ, norm_nonneg x]
    have hu_ub : u (μ • x) ≤ M * u x :=
      ((hu_bd (μ • x)).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h1x hβn.le) hCu_pos.le)).trans
        ((by dsimp [M]; rw [Real.mul_rpow (by positivity) (by positivity)]
             field_simp [hcu_pos.ne'] :
          Cu * (max 1 μ * (1 + ‖x‖)) ^ (β - (n : ℝ)) = M * (cu * (1 + ‖x‖) ^ (β - (n : ℝ)))) ▸
          mul_le_mul_of_nonneg_left (hu_bd x).1 (by positivity))
    exact (mul_le_mul_of_nonneg_right hu_ub (Real.rpow_nonneg (hu_pos x).le _)).trans_eq
      (by rw [mul_assoc, mul_rpow_neg_eq (hu_pos x)])
  have hv_ray_int :
      ∀ lam : ℝ, 0 < lam → Integrable (fun y ↦ v (lam • y) * v y ^ (-p₂)) volume := by
    intro lam hlam
    let M : ℝ := Cv * lam ^ β * (max 1 lam) ^ (β - (n : ℝ)) / cv
    have hqmp : QuasiMeasurePreserving (lam • ·)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
      Measure.quasiMeasurePreserving_smul volume hlam.ne'
    refine (hv_q.const_mul M).mono' ((hv_meas.comp_quasiMeasurePreserving hqmp).mul
      (hv_meas.pow_const (-p₂))).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero_euc hn] with y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    rw [Real.norm_of_nonneg (mul_nonneg (hv_pos _ (smul_ne_zero hlam.ne' hy0)).le
      (Real.rpow_nonneg (hv_pos y hy0).le _))]
    have h1y : 1 + ‖lam • y‖ ≤ max 1 lam * (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      nlinarith [le_max_left 1 lam, le_max_right 1 lam, hy_pos]
    have hv_ub : v (lam • y) ≤ M * v y := by
      refine ((hv_bd (lam • y)).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h1y hβn.le) (by positivity))).trans ?_
      have heq : Cv * ‖lam • y‖ ^ β * (max 1 lam * (1 + ‖y‖)) ^ (β - (n : ℝ)) =
          M * (cv * ‖y‖ ^ β * (1 + ‖y‖) ^ (β - (n : ℝ))) := by
        dsimp [M]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, Real.mul_rpow hlam.le hy_pos.le,
          Real.mul_rpow (by positivity) (by positivity)]
        field_simp [hcv_pos.ne']
      exact heq.le.trans (mul_le_mul_of_nonneg_left (hv_bd y).1 (by positivity))
    exact (mul_le_mul_of_nonneg_right hv_ub (Real.rpow_nonneg (hv_pos y hy0).le _)).trans_eq
      (by rw [mul_assoc, mul_rpow_neg_eq (hv_pos y hy0)])
  let F₁ : ℝ → ℝ := fun μ ↦ μ ^ (-2 * β) * ∫ x, u (μ • x) * u x ^ (-p₁)
  let G₂ : ℝ → ℝ := fun lam ↦ ∫ y, v (lam • y) * v y ^ (-p₂)
  let F₂ : ℝ → ℝ := fun μ ↦ μ ^ (-(n : ℝ)) * G₂ μ⁻¹
  have hF₁_one : F₁ 1 = I₁ := by
    dsimp only [F₁, I₁]; rw [Real.one_rpow, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [one_smul, mul_rpow_neg_eq (hu_pos x)])
  have hF_eq : ∀ μ : ℝ, 0 < μ → F₁ μ = F₂ μ := by
    intro μ hμ
    have hF₁_nn : 0 ≤ F₁ μ := mul_nonneg (Real.rpow_nonneg hμ.le _)
      (integral_nonneg fun x ↦ mul_nonneg (hu_pos (μ • x)).le
        (Real.rpow_nonneg (hu_pos x).le _))
    have hF₂_nn : 0 ≤ F₂ μ := mul_nonneg (Real.rpow_nonneg hμ.le _)
      (integral_nonneg_of_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦
        mul_nonneg (hv_pos _ (smul_ne_zero (inv_ne_zero hμ.ne') hy0)).le
          (Real.rpow_nonneg (hv_pos y hy0).le _)))
    rw [← ENNReal.ofReal_eq_ofReal_iff hF₁_nn hF₂_nn]
    have hof1 : ENNReal.ofReal (F₁ μ) = ENNReal.ofReal (μ ^ (-2 * β)) *
        ∫⁻ x, ENNReal.ofReal (u (μ • x)) * ENNReal.ofReal (u x ^ (-p₁)) := by
      dsimp only [F₁]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _),
        ofReal_integral_eq_lintegral_ofReal (hu_ray_int μ hμ)
          (Eventually.of_forall fun x ↦ mul_nonneg (hu_pos _).le
            (Real.rpow_nonneg (hu_pos x).le _))]
      exact congrArg _ (lintegral_congr fun x ↦ ENNReal.ofReal_mul (hu_pos (μ • x)).le)
    have hscale_u : ∀ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (u (μ • x)) = ENNReal.ofReal (μ ^ (2 * β)) *
          ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (β - (n : ℝ)) * v (μ • z) ^ (-p₂) * ‖z‖ ^ β) := by
      intro x; rw [hu_eq (μ • x)]
      have hcomp := Measure.lintegral_comp_smul
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun y ↦ ENNReal.ofReal (‖μ • x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) hμ.ne'
      rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hμ n),
        ← Real.rpow_natCast, ← Real.rpow_neg hμ.le] at hcomp
      have hinv_c : ENNReal.ofReal (μ ^ (n : ℝ)) * ENNReal.ofReal (μ ^ (-(n : ℝ))) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hμ, add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      have hrew_y : (∫⁻ y, ENNReal.ofReal
            (‖μ • x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) =
          ENNReal.ofReal (μ ^ (n : ℝ)) * ∫⁻ z, ENNReal.ofReal
            (‖μ • x - μ • z‖ ^ (β - (n : ℝ)) * v (μ • z) ^ (-p₂) * ‖μ • z‖ ^ β) := by
        rw [hcomp, ← mul_assoc, hinv_c, one_mul]
      rw [hrew_y]
      have hker : ∀ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖μ • x - μ • z‖ ^ (β - (n : ℝ)) * v (μ • z) ^ (-p₂) * ‖μ • z‖ ^ β) =
            ENNReal.ofReal (μ ^ (2 * β - (n : ℝ))) *
              ENNReal.ofReal (‖x - z‖ ^ (β - (n : ℝ)) * v (μ • z) ^ (-p₂) * ‖z‖ ^ β) := fun z ↦ by
        rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
          Real.mul_rpow hμ.le (norm_nonneg _), Real.mul_rpow hμ.le (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hp : μ ^ (2 * β - (n : ℝ)) = μ ^ (β - (n : ℝ)) * μ ^ β := by
          rw [← Real.rpow_add hμ]; congr 1; ring
        rw [hp]; ring
      simp_rw [hker]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hμ,
        show (n : ℝ) + (2 * β - (n : ℝ)) = 2 * β by ring]
    simp_rw [hscale_u] at hof1
    have hcancel_2b : ENNReal.ofReal (μ ^ (-2 * β)) * ENNReal.ofReal (μ ^ (2 * β)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hμ,
        show -2 * β + 2 * β = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have hof1' : ENNReal.ofReal (F₁ μ) =
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖z - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖z‖ ^ β) *
          ENNReal.ofReal (v (μ • z) ^ (-p₂)) := by
      rw [hof1]
      simp_rw [mul_assoc (ENNReal.ofReal (μ ^ (2 * β)))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hcancel_2b, one_mul]
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.ofReal_mul (by
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (hv_nn (μ • z)) _)) (Real.rpow_nonneg (norm_nonneg _) _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (hu_pos x).le _)) (Real.rpow_nonneg (norm_nonneg _) _)),
        norm_sub_rev x z]
      congr 1; ring
    have hprod_meas : AEMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖z - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖z‖ ^ β) *
            ENNReal.ofReal (v (μ • z) ^ (-p₂))) (volume.prod volume) := by
      have hm1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖p.2 - p.1‖ ^ (β - (n : ℝ)) * u p.1 ^ (-p₁) * ‖p.2‖ ^ β))
          (volume.prod volume) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (((((continuous_snd.sub continuous_fst).norm.measurable.pow_const _).aemeasurable).mul
            ((hu_meas.pow_const (-p₁)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).mul
            ((continuous_snd.norm.measurable.pow_const _).aemeasurable))
      have hqmp : QuasiMeasurePreserving (μ • ·)
          (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
        Measure.quasiMeasurePreserving_smul volume hμ.ne'
      exact hm1.mul (ENNReal.measurable_ofReal.comp_aemeasurable
        (((hv_meas.comp_quasiMeasurePreserving hqmp).pow_const (-p₂)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))
    rw [hof1', lintegral_lintegral_swap hprod_meas]
    have hinner : (∫⁻ z, ∫⁻ x,
          ENNReal.ofReal (‖z - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖z‖ ^ β) *
            ENNReal.ofReal (v (μ • z) ^ (-p₂))) =
        ∫⁻ z, ENNReal.ofReal (v z * v (μ • z) ^ (-p₂)) := by
      refine lintegral_congr fun z ↦ ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← hv_eq z,
        ← ENNReal.ofReal_mul (hv_nn z)]
    rw [hinner]
    have hcomp_v := Measure.lintegral_comp_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun y ↦ ENNReal.ofReal (v (μ⁻¹ • y) * v y ^ (-p₂))) hμ.ne'
    have hsmul_id : (∫⁻ z, ENNReal.ofReal (v (μ⁻¹ • (μ • z)) * v (μ • z) ^ (-p₂))) =
        ∫⁻ z, ENNReal.ofReal (v z * v (μ • z) ^ (-p₂)) :=
      lintegral_congr fun z ↦ by rw [inv_smul_smul₀ hμ.ne']
    rw [hsmul_id, finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hμ n),
      ← Real.rpow_natCast, ← Real.rpow_neg hμ.le] at hcomp_v
    rw [hcomp_v]
    dsimp only [F₂, G₂]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _),
      ofReal_integral_eq_lintegral_ofReal (hv_ray_int μ⁻¹ (inv_pos.2 hμ))]
    filter_upwards [ae_ne_zero_euc hn] with y hy0
    exact mul_nonneg (hv_pos _ (smul_ne_zero (inv_ne_zero hμ.ne') hy0)).le
      (Real.rpow_nonneg (hv_pos y hy0).le _)
  have hF₂_one : F₂ 1 = I₁ := (hF_eq 1 zero_lt_one).symm.trans hF₁_one
  have hG₂_one : G₂ 1 = I₁ := by dsimp only [F₂] at hF₂_one; simpa using hF₂_one
  have hv_int_eq : (∫ y, v y ^ (1 - p₂)) = I₁ := by
    rw [← hG₂_one]
    exact integral_congr_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦ by
      dsimp only; rw [one_smul, mul_rpow_neg_eq (hv_pos y hy0)])
  have hrh_u : ∀ μ : ℝ, 0 < μ → μ ^ ((n : ℝ) / (p₁ - 1) - 2 * β) * I₁ ≤ F₁ μ := fun μ hμ ↦ by
    have hrh := reverse_holder_ray_bound hp₁_gt1 hμ hu_meas
      (Eventually.of_forall hu_pos) (Eventually.of_forall fun x ↦ hu_pos (μ • x))
      hu_q (hu_ray_int μ hμ)
    dsimp only [F₁]
    exact (by rw [← mul_assoc, ← Real.rpow_add hμ]; congr 2; ring :
      μ ^ ((n : ℝ) / (p₁ - 1) - 2 * β) * I₁ =
        μ ^ (-2 * β) * (μ ^ ((n : ℝ) / (p₁ - 1)) * I₁)) ▸
      mul_le_mul_of_nonneg_left hrh (Real.rpow_nonneg hμ.le _)
  have hrh_v : ∀ μ : ℝ, 0 < μ → μ ^ (-(n : ℝ) * p₂ / (p₂ - 1)) * I₁ ≤ F₂ μ := fun μ hμ ↦ by
    have hrh := reverse_holder_ray_bound hp₂_gt1 (inv_pos.2 hμ) hv_meas
      ((ae_ne_zero_euc hn).mono fun y hy ↦ hv_pos y hy)
      ((ae_ne_zero_euc hn).mono fun y hy ↦ hv_pos _ (smul_ne_zero (inv_ne_zero hμ.ne') hy))
      hv_q (hv_ray_int μ⁻¹ (inv_pos.2 hμ))
    rw [hv_int_eq, Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le] at hrh
    have hp2_sub : p₂ - 1 ≠ 0 := by linarith
    dsimp only [F₂]
    exact (by rw [← mul_assoc, ← Real.rpow_add hμ]; congr 2; field_simp [hp2_sub]; ring :
      μ ^ (-(n : ℝ) * p₂ / (p₂ - 1)) * I₁ =
        μ ^ (-(n : ℝ)) * (μ ^ (-((n : ℝ) / (p₂ - 1))) * I₁)) ▸
      mul_le_mul_of_nonneg_left hrh (Real.rpow_nonneg hμ.le _)
  exact ⟨hI₁_pos, hu_q, hv_q, hu_ray_int, hv_ray_int, hF₁_one, hG₂_one, hF₂_one,
    hF_eq, hrh_u, hrh_v⟩

/-! ### Part 2: Necessary Sobolev-type scaling condition and combined main theorem -/

private lemma critical_of_equal_slopes {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ I₁ : ℝ}
    (hβ : (n : ℝ) < β) (hp₁ : β / (β - (n : ℝ)) < p₁)
    (hp₂_lo : 2 * β / (2 * β - (n : ℝ)) < p₂) (hI₁ : 0 < I₁)
    (heq : ((n : ℝ) / (p₁ - 1) - 2 * β) * I₁ = (-(n : ℝ) * p₂ / (p₂ - 1)) * I₁) :
    IsReversedELCritical n β p₁ p₂ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp1_sub : 0 < p₁ - 1 := by
    have := ((one_lt_div (sub_pos.2 hβ)).2 (by linarith)).trans hp₁; linarith
  have hp2_sub : 0 < p₂ - 1 := by
    have := ((one_lt_div (by linarith : 0 < 2 * β - (n : ℝ))).2 (by linarith)).trans hp₂_lo
    linarith
  have hsl := mul_right_cancel₀ hI₁.ne' heq
  rw [isReversedELCritical_iff]
  have hdiv : ((n : ℝ) / (p₁ - 1) - 2 * β - (-(n : ℝ) * p₂ / (p₂ - 1))) / (n : ℝ) =
      1 / (p₁ - 1) + 1 / (p₂ - 1) - (2 * β / (n : ℝ) - 1) := by
    field_simp [hn0.ne', hp1_sub.ne', hp2_sub.ne']; ring
  have hz : ((n : ℝ) / (p₁ - 1) - 2 * β - (-(n : ℝ) * p₂ / (p₂ - 1))) / (n : ℝ) = 0 := by
    rw [sub_eq_zero.2 hsl, zero_div]
  linarith

private lemma differentiableAt_u_ray {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hp₁ : β / (β - (n : ℝ)) < p₁) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ d : ℝ, HasDerivAt (fun μ : ℝ ↦ u (μ • x)) d 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simpa using hasDerivAt_const (1 : ℝ) (u 0)⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let γ : ℝ := β - (n : ℝ)
  have hγ : 0 < γ := sub_pos.2 hβ
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hint_g₁, _⟩ := reversed_el_global_bounds hn hβ hsol hp₁
  obtain ⟨C_B1, hC_B1, hg₁_ball⟩ := reversed_el_weight_ball_bound hn hβ hsol hp₁
  have hv_nn := reversed_el_v_nonneg hsol
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v y ^ (-p₂) * ‖y‖ ^ β
  have hg₁_nn : ∀ y, 0 ≤ g₁ y := fun y ↦
    mul_nonneg (Real.rpow_nonneg (hv_nn y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hint_ker1 : Integrable (fun y ↦ ‖x - y‖ ^ (γ - 1) * g₁ y) volume := by
    have hmeas_k : AEStronglyMeasurable (fun y ↦ ‖x - y‖ ^ (γ - 1) * g₁ y) volume :=
      (((continuous_const.sub continuous_id).norm.measurable.pow_const
        _).aestronglyMeasurable).mul hint_g₁.aestronglyMeasurable
    have hs_ker : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < γ - 1 := by
      rw [finrank_euclideanSpace_fin]; dsimp [γ]; linarith
    have hb : IntegrableOn (fun y ↦ ‖x - y‖ ^ (γ - 1) * g₁ y) (ball x (‖x‖ / 2)) volume := by
      let M_x : ℝ := C_B1 * (1 + ‖x‖) ^ γ * (‖x‖ ^ β)⁻¹
      refine ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_ker x
        (R := ‖x‖ / 2)).const_mul M_x).mono' hmeas_k.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg₁_nn y))]
      have hg_le : g₁ y ≤ M_x :=
        ((le_div_iff₀' (Real.rpow_pos_of_pos hx_pos _)).2 (hg₁_ball x hx0 y hy)).trans_eq
          (by dsimp [M_x]; ring)
      exact (mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
        (mul_comm _ _)
    have hc : IntegrableOn (fun y ↦ ‖x - y‖ ^ (γ - 1) * g₁ y)
        (closedBall x (‖x‖ / 2))ᶜ volume := by
      let r : ℝ := ‖x‖ / 2
      have hr : 0 < r := half_pos hx_pos
      refine (((hint_g₁.const_mul (r ^ (γ - 1))).add
        ((reversed_el_u_bochner_eq hsol x).1.const_mul (r ^ (-1 : ℝ)))).integrableOn).mono'
        hmeas_k.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, norm_sub_rev] at hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg₁_nn y))]
      have hs_pos : 0 < ‖x - y‖ := hr.trans hy
      have hpow_le : ‖x - y‖ ^ (γ - 1) ≤ r ^ (γ - 1) + r ^ (-1 : ℝ) * ‖x - y‖ ^ γ := by
        rcases le_or_gt (γ - 1) 0 with hγ1 | hγ1
        · exact (Real.rpow_le_rpow_of_nonpos hr hy.le hγ1).trans
            (le_add_of_nonneg_right (by positivity))
        · have heq : ‖x - y‖ ^ (γ - 1) = ‖x - y‖ ^ (-1 : ℝ) * ‖x - y‖ ^ γ := by
            rw [← Real.rpow_add hs_pos]; congr 1; ring
          exact (heq ▸ mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hr hy.le (by norm_num : (-1 : ℝ) ≤ 0))
            (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      exact (mul_le_mul_of_nonneg_right hpow_le (hg₁_nn y)).trans_eq
        (by dsimp only [Pi.add_apply, g₁]; ring)
    exact integrable_of_ball_and_compl hn hb hc
  let f' : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ γ * ‖x - y‖ ^ (γ - 2) * ⟪x - y, x⟫ * g₁ y
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun h y ↦ h⁻¹ * (‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ) * g₁ y
  let K_m : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))
  let C₁ : ℝ := γ * K_m * ‖x‖ + 2 * (3 * ‖x‖) ^ γ * (2 * ‖x‖) ^ (1 - γ)
  let C₂ : ℝ := 2 * (3 * ‖x‖) ^ γ
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ C₁ * (‖x - y‖ ^ (γ - 1) * g₁ y) + C₂ * g₁ y
  have hB_int : Integrable B volume := (hint_ker1.const_mul C₁).add (hint_g₁.const_mul C₂)
  have hF_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F h) volume :=
    Filter.Eventually.of_forall fun h ↦
      ((((((continuous_const.sub continuous_id).norm.measurable.pow_const γ).sub
        ((continuous_const.sub continuous_id).norm.measurable.pow_const γ)).const_mul h⁻¹
        ).aestronglyMeasurable).mul hint_g₁.aestronglyMeasurable)
  have h_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ y ∂volume, ‖F h y‖ ≤ B y := by
    have hmem : {h : ℝ | h ≠ 0 ∧ |h| ≤ 1 / 8} ∈ 𝓝[≠] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨closedBall 0 (1 / 8), closedBall_mem_nhds 0 (by positivity), fun h ⟨hh1, hh2⟩ ↦ ?_⟩
      simp only [mem_closedBall, dist_zero_right] at hh1; exact ⟨hh2, hh1⟩
    refine Filter.eventually_of_mem hmem fun h ⟨hh0, hh_le⟩ ↦ ?_
    have := nontrivial_euc hn
    filter_upwards [(volume : Measure _).ae_ne x] with y hyx
    have hh_pos : 0 < |h| := abs_pos.2 hh0
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
    dsimp only [F, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (hg₁_nn y)]
    rcases le_or_gt (2 * |h| * ‖x‖) ‖x - y‖ with hfar | hnear
    · have h1_lo : 1 / 2 * ‖x - y‖ ≤ ‖(1 + h) • x - y‖ := by
        have h2 := norm_sub_norm_le (x - y) (-(h • x))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs,
          show (x - y) + h • x = (1 + h) • x - y by module] at h2
        linarith
      have h1_hi : ‖(1 + h) • x - y‖ ≤ 3 / 2 * ‖x - y‖ := by
        rw [show (1 + h) • x - y = (x - y) + h • x by module]
        have h2 := norm_add_le (x - y) (h • x)
        rw [norm_smul, Real.norm_eq_abs] at h2; linarith
      have hmvt := abs_rpow_sub_rpow_le γ
        ((mul_pos (by positivity) hxy_pos).trans_le h1_lo) hxy_pos
      rw [abs_of_pos hγ] at hmvt
      have hm_ub : ∀ {s : ℝ}, 1 / 2 * ‖x - y‖ ≤ s → s ≤ 3 / 2 * ‖x - y‖ →
          s ^ (γ - 1) ≤ K_m * ‖x - y‖ ^ (γ - 1) := fun hlo hhi ↦ by
        have := rpow_between_upper (mul_pos (by positivity) hxy_pos) hlo hhi (γ - 1)
        rwa [Real.mul_rpow (by positivity) hxy_pos.le, Real.mul_rpow (by positivity) hxy_pos.le,
          ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hxy_pos.le _)] at this
      have hdist : |‖(1 + h) • x - y‖ - ‖x - y‖| ≤ |h| * ‖x‖ :=
        (abs_norm_sub_norm_le _ _).trans (by
          rw [show ((1 + h) • x - y) - (x - y) = h • x by module, norm_smul, Real.norm_eq_abs])
      have hq : |h|⁻¹ * |‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ| ≤
          γ * K_m * ‖x‖ * ‖x - y‖ ^ (γ - 1) := by
        refine (mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (max_le (hm_ub h1_lo h1_hi)
            (hm_ub (by linarith) (by linarith))) hγ.le)
          hdist (abs_nonneg _) (by positivity))) (inv_nonneg.2 hh_pos.le)).trans_eq ?_
        rw [show |h|⁻¹ * (γ * (K_m * ‖x - y‖ ^ (γ - 1)) * (|h| * ‖x‖)) =
          (|h|⁻¹ * |h|) * (γ * K_m * ‖x‖ * ‖x - y‖ ^ (γ - 1)) by ring,
          inv_mul_cancel₀ hh_pos.ne', one_mul]
      refine (mul_le_mul_of_nonneg_right hq (hg₁_nn y)).trans ?_
      have hnn1 : 0 ≤ ‖x - y‖ ^ (γ - 1) * g₁ y :=
        mul_nonneg (Real.rpow_nonneg hxy_pos.le _) (hg₁_nn y)
      have hnn2 : 0 ≤ C₂ * g₁ y := mul_nonneg (by positivity) (hg₁_nn y)
      have hc1 : γ * K_m * ‖x‖ ≤ C₁ := by
        dsimp [C₁]; linarith [show 0 ≤ 2 * (3 * ‖x‖) ^ γ * (2 * ‖x‖) ^ (1 - γ) by positivity]
      nlinarith
    · have hs1_hi : ‖(1 + h) • x - y‖ ≤ 3 * |h| * ‖x‖ := by
        rw [show (1 + h) • x - y = (x - y) + h • x by module]
        have h2 := norm_add_le (x - y) (h • x)
        rw [norm_smul, Real.norm_eq_abs] at h2; linarith
      have hdiff_ub : |‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ| ≤ 2 * (3 * ‖x‖) ^ γ * |h| ^ γ := by
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hs1_hi hγ.le
        have h2 := Real.rpow_le_rpow hxy_pos.le (by linarith : ‖x - y‖ ≤ 3 * |h| * ‖x‖) hγ.le
        have h3 : |‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ| ≤
            ‖(1 + h) • x - y‖ ^ γ + ‖x - y‖ ^ γ :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg hxy_pos.le _)])
        exact (by linarith : |‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ| ≤
            2 * (3 * |h| * ‖x‖) ^ γ).trans_eq (by
          rw [show 3 * |h| * ‖x‖ = (3 * ‖x‖) * |h| by ring,
            Real.mul_rpow (by positivity) hh_pos.le, mul_assoc])
      have hh_ub : |h| ^ (γ - 1) ≤ (2 * ‖x‖) ^ (1 - γ) * ‖x - y‖ ^ (γ - 1) + 1 := by
        rcases le_or_gt (γ - 1) 0 with hγ1 | hγ1
        · have hq : ‖x - y‖ / (2 * ‖x‖) < |h| := (div_lt_iff₀ (by positivity)).2 (by linarith)
          have hle := Real.rpow_le_rpow_of_nonpos
            (div_pos hxy_pos (by positivity)) hq.le hγ1
          rw [Real.div_rpow hxy_pos.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), show -(γ - 1) = 1 - γ by ring, mul_comm] at hle
          exact hle.trans (le_add_of_nonneg_right zero_le_one)
        · exact (Real.rpow_le_one hh_pos.le (hh_le.trans (by norm_num)) hγ1.le).trans
            (le_add_of_nonneg_left (by positivity))
      have hh_pow : |h|⁻¹ * |h| ^ γ = |h| ^ (γ - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hh_pos, show -1 + γ = γ - 1 by ring]
      have hstep : |h|⁻¹ * |‖(1 + h) • x - y‖ ^ γ - ‖x - y‖ ^ γ| * g₁ y ≤
          2 * (3 * ‖x‖) ^ γ * ((2 * ‖x‖) ^ (1 - γ) * ‖x - y‖ ^ (γ - 1) + 1) * g₁ y := by
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_ub (inv_nonneg.2 hh_pos.le)) (hg₁_nn y)).trans ?_
        rw [show |h|⁻¹ * (2 * (3 * ‖x‖) ^ γ * |h| ^ γ) =
          2 * (3 * ‖x‖) ^ γ * (|h|⁻¹ * |h| ^ γ) by ring, hh_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_ub (by positivity))
          (hg₁_nn y)
      refine hstep.trans ?_
      have hnn : 0 ≤ γ * K_m * ‖x‖ * (‖x - y‖ ^ (γ - 1) * g₁ y) :=
        mul_nonneg (mul_nonneg (mul_nonneg hγ.le (lt_max_of_lt_left
          (Real.rpow_pos_of_pos (by positivity) _)).le) hx_pos.le)
          (mul_nonneg (Real.rpow_nonneg hxy_pos.le _) (hg₁_nn y))
      dsimp [C₁, C₂]; linarith
  have h_lim : ∀ᵐ y ∂volume, Tendsto (fun h ↦ F h y) (𝓝[≠] (0 : ℝ)) (𝓝 (f' y)) := by
    have := nontrivial_euc hn
    filter_upwards [(volume : Measure _).ae_ne x] with y hyx
    have hinner : HasDerivAt (fun μ : ℝ ↦ μ • x - y) x (1 : ℝ) := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const x).sub_const y
    have hker : HasDerivAt (fun μ : ℝ ↦ ‖μ • x - y‖ ^ γ)
        (γ * ‖x - y‖ ^ (γ - 2) * ⟪x - y, x⟫) (1 : ℝ) := by
      have hf0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ γ)
          ((γ * ‖x - y‖ ^ (γ - 2)) • innerSL ℝ (x - y)) ((1 : ℝ) • x - y) := by
        rw [one_smul]
        exact TauCeti.hasFDerivAt_norm_rpow_of_ne γ (sub_ne_zero.2 hyx.symm)
      have hf := hf0.comp_hasDerivAt (1 : ℝ) hinner
      change HasDerivAt (fun μ : ℝ ↦ ‖μ • x - y‖ ^ γ) _ (1 : ℝ) at hf
      exact hf.congr_deriv (by rw [smul_apply, innerSL_apply_apply, smul_eq_mul, mul_assoc])
    refine (hasDerivAt_iff_tendsto_slope_zero.1 (hker.mul_const (g₁ y))).congr fun h ↦ ?_
    dsimp only [F, smul_eq_mul]; rw [one_smul]; ring
  have htend := tendsto_integral_filter_of_dominated_convergence B hF_meas h_bound hB_int h_lim
  refine ⟨∫ y, f' y, hasDerivAt_iff_tendsto_slope_zero.2 (htend.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with h _
  dsimp only [F, smul_eq_mul]
  rw [one_smul, (reversed_el_u_bochner_eq hsol ((1 + h) • x)).2,
    (reversed_el_u_bochner_eq hsol x).2, ← integral_sub
      (reversed_el_u_bochner_eq hsol ((1 + h) • x)).1 (reversed_el_u_bochner_eq hsol x).1,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [g₁]; ring)

/-- Every differentiable positive entire solution `(u, v)` of the reversed Herbst Euler–Lagrange
system with `1 ≤ n` and `n < β` satisfying the asymptotic exponent condition must satisfy the
Sobolev-type critical scaling relation `IsReversedELCritical n β p₁ p₂`. -/
theorem reversed_el_necessary_condition {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hu_diff : Differentiable ℝ u) (hv_diff : Differentiable ℝ v)
    (hexp : β / (β - (n : ℝ)) < p₁ ∨
      (2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β)) :
    IsReversedELCritical n β p₁ p₂ := by
  have hp₁ : β / (β - (n : ℝ)) < p₁ := hexp.elim id (reversed_el_exponent_iff hn hβ hsol).2
  obtain ⟨hp₂_lo, _⟩ := (reversed_el_exponent_iff hn hβ hsol).1 hp₁
  obtain ⟨Ku, _, hlip_u⟩ := u_ray_lipschitz hn hβ hsol hp₁
  obtain ⟨Kv, _, hlip_v⟩ := v_ray_lipschitz hn hβ hsol hp₁
  obtain ⟨hI₁_pos, hu_q, hv_q, hu_ray_int, hv_ray_int, hF₁_one, hG₂_one, hF₂_one,
    hF_eq, hrh_u, hrh_v⟩ := scaling_functional_eq_and_lower_bounds hn hβ hsol hp₁
  let I₁ : ℝ := ∫ x, u x ^ (1 - p₁)
  let Φ₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun μ x ↦ u (μ • x) * u x ^ (-p₁)
  let Φ₁' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (fderiv ℝ u x x) * u x ^ (-p₁)
  have hder_int1 : HasDerivAt (fun μ ↦ ∫ x, Φ₁ μ x) (∫ x, Φ₁' x) 1 := by
    refine hasDerivAt_integral_at_one_of_lip
      (fun μ hμ ↦ (hu_ray_int μ hμ).aestronglyMeasurable) (hu_ray_int 1 zero_lt_one)
      (hu_q.const_mul Ku) (Eventually.of_forall hlip_u) (Eventually.of_forall fun x ↦ ?_)
    have hf0 : HasFDerivAt u (fderiv ℝ u x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (hu_diff x).hasFDerivAt
    have hray : HasDerivAt (fun μ : ℝ ↦ u (μ • x)) (fderiv ℝ u x x) (1 : ℝ) := by
      simpa [Function.comp_def] using hf0.comp_hasDerivAt (1 : ℝ)
        (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
    exact hray.mul_const (u x ^ (-p₁))
  let F₁ : ℝ → ℝ := fun μ ↦ μ ^ (-2 * β) * ∫ x, Φ₁ μ x
  let L₁ : ℝ := (-2 * β) * I₁ + ∫ x, Φ₁' x
  have hder_F₁ : HasDerivAt F₁ L₁ 1 := by
    have hp : HasDerivAt (fun μ : ℝ ↦ μ ^ (-2 * β)) (-2 * β) (1 : ℝ) := by
      simpa using Real.hasDerivAt_rpow_const (p := -2 * β) (Or.inl one_ne_zero)
    have h1_int : (∫ x, Φ₁ 1 x) = I₁ := by
      have h := hF₁_one; dsimp only at h; rwa [Real.one_rpow, one_mul] at h
    have hmul := hp.mul hder_int1
    change HasDerivAt F₁ ((-2 * β) * (∫ x, Φ₁ 1 x) + (1 : ℝ) ^ (-2 * β) * ∫ x, Φ₁' x) 1 at hmul
    rwa [h1_int, Real.one_rpow, one_mul] at hmul
  let Φ₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun lam y ↦ v (lam • y) * v y ^ (-p₂)
  let Φ₂' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (fderiv ℝ v y y) * v y ^ (-p₂)
  have hder_G₂ : HasDerivAt (fun lam ↦ ∫ y, Φ₂ lam y) (∫ y, Φ₂' y) 1 := by
    refine hasDerivAt_integral_at_one_of_lip
      (fun lam hlam ↦ (hv_ray_int lam hlam).aestronglyMeasurable) (hv_ray_int 1 zero_lt_one)
      (hv_q.const_mul Kv) (Eventually.of_forall hlip_v) (Eventually.of_forall fun y ↦ ?_)
    have hf0 : HasFDerivAt v (fderiv ℝ v y) ((1 : ℝ) • y) := by
      rw [one_smul]; exact (hv_diff y).hasFDerivAt
    have hray : HasDerivAt (fun lam : ℝ ↦ v (lam • y)) (fderiv ℝ v y y) (1 : ℝ) := by
      simpa [Function.comp_def] using hf0.comp_hasDerivAt (1 : ℝ)
        (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const y)
    exact hray.mul_const (v y ^ (-p₂))
  let G₂ : ℝ → ℝ := fun lam ↦ ∫ y, Φ₂ lam y
  let F₂ : ℝ → ℝ := fun μ ↦ μ ^ (-(n : ℝ)) * G₂ μ⁻¹
  let L₂ : ℝ := (-(n : ℝ)) * I₁ - ∫ y, Φ₂' y
  have hder_F₂ : HasDerivAt F₂ L₂ 1 := by
    have hp : HasDerivAt (fun μ : ℝ ↦ μ ^ (-(n : ℝ))) (-(n : ℝ)) (1 : ℝ) := by
      simpa using Real.hasDerivAt_rpow_const (p := -(n : ℝ)) (Or.inl one_ne_zero)
    have hinv : HasDerivAt (fun μ : ℝ ↦ μ⁻¹) (-1) (1 : ℝ) := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hcomp : HasDerivAt (fun μ : ℝ ↦ G₂ μ⁻¹) (-(∫ y, Φ₂' y)) 1 := by
      have h := HasDerivAt.comp (1 : ℝ) (by simpa only [inv_one] using hder_G₂) hinv
      change HasDerivAt (fun μ : ℝ ↦ G₂ μ⁻¹) ((∫ y, Φ₂' y) * (-1)) 1 at h
      rwa [mul_neg_one] at h
    have hG1 : G₂ (1 : ℝ)⁻¹ = I₁ := by rw [inv_one]; exact hG₂_one
    have hprod := hp.mul hcomp
    change HasDerivAt F₂
      ((-(n : ℝ)) * G₂ (1 : ℝ)⁻¹ + (1 : ℝ) ^ (-(n : ℝ)) * (-(∫ y, Φ₂' y))) 1 at hprod
    rwa [hG1, Real.one_rpow, one_mul, ← sub_eq_add_neg] at hprod
  have hev_eq : F₁ =ᶠ[𝓝 (1 : ℝ)] F₂ :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) hF_eq
  have hL12 : L₁ = L₂ := (hder_F₁.congr_of_eventuallyEq hev_eq.symm).unique hder_F₂
  have hL₁_eq := eq_of_hasDerivAt_of_rpow_mul_le hder_F₁ hF₁_one hrh_u
  have hL₂_eq := eq_of_hasDerivAt_of_rpow_mul_le hder_F₂ hF₂_one hrh_v
  exact critical_of_equal_slopes hn hβ hp₁ hp₂_lo hI₁_pos (hL₁_eq.symm.trans (hL12.trans hL₂_eq))

/-- Unconditional necessity of `IsReversedELCritical n β p₁ p₂` for any positive entire solution
`(u, v)` with `1 ≤ n` and `n < β`, without assuming differentiability of `u` or `v`. -/
theorem reversed_el_necessary_condition_unconditional {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hexp : β / (β - (n : ℝ)) < p₁ ∨
      (2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β)) :
    IsReversedELCritical n β p₁ p₂ := by
  have hp₁ : β / (β - (n : ℝ)) < p₁ := hexp.elim id (reversed_el_exponent_iff hn hβ hsol).2
  obtain ⟨hp₂_lo, _⟩ := (reversed_el_exponent_iff hn hβ hsol).1 hp₁
  obtain ⟨Ku, _, hlip_u⟩ := u_ray_lipschitz hn hβ hsol hp₁
  obtain ⟨hI₁_pos, hu_q, _, hu_ray_int, _, hF₁_one, _, hF₂_one, hF_eq, hrh_u, hrh_v⟩ :=
    scaling_functional_eq_and_lower_bounds hn hβ hsol hp₁
  let I₁ : ℝ := ∫ x, u x ^ (1 - p₁)
  let Du : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (differentiableAt_u_ray hn hβ hsol hp₁ x).choose
  have hDu : ∀ x, HasDerivAt (fun μ : ℝ ↦ u (μ • x)) (Du x) 1 :=
    fun x ↦ (differentiableAt_u_ray hn hβ hsol hp₁ x).choose_spec
  let Φ₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun μ x ↦ u (μ • x) * u x ^ (-p₁)
  let Φ₁' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Du x * u x ^ (-p₁)
  have hder_int1 : HasDerivAt (fun μ ↦ ∫ x, Φ₁ μ x) (∫ x, Φ₁' x) 1 :=
    hasDerivAt_integral_at_one_of_lip
      (fun μ hμ ↦ (hu_ray_int μ hμ).aestronglyMeasurable) (hu_ray_int 1 zero_lt_one)
      (hu_q.const_mul Ku) (Eventually.of_forall hlip_u)
      (Eventually.of_forall fun x ↦ (hDu x).mul_const (u x ^ (-p₁)))
  let F₁ : ℝ → ℝ := fun μ ↦ μ ^ (-2 * β) * ∫ x, Φ₁ μ x
  let F₂ : ℝ → ℝ := fun μ ↦ μ ^ (-(n : ℝ)) * ∫ y, v (μ⁻¹ • y) * v y ^ (-p₂)
  let L₁ : ℝ := (-2 * β) * I₁ + ∫ x, Φ₁' x
  have hder_F₁ : HasDerivAt F₁ L₁ 1 := by
    have hp : HasDerivAt (fun μ : ℝ ↦ μ ^ (-2 * β)) (-2 * β) (1 : ℝ) := by
      simpa using Real.hasDerivAt_rpow_const (p := -2 * β) (Or.inl one_ne_zero)
    have h1_int : (∫ x, Φ₁ 1 x) = I₁ := by
      have h := hF₁_one; dsimp only at h; rwa [Real.one_rpow, one_mul] at h
    have hmul := hp.mul hder_int1
    change HasDerivAt F₁ ((-2 * β) * (∫ x, Φ₁ 1 x) + (1 : ℝ) ^ (-2 * β) * ∫ x, Φ₁' x) 1 at hmul
    rwa [h1_int, Real.one_rpow, one_mul] at hmul
  have hev_eq : F₂ =ᶠ[𝓝 (1 : ℝ)] F₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun μ hμ ↦ (hF_eq μ hμ).symm
  have hder_F₂ : HasDerivAt F₂ L₁ 1 := hder_F₁.congr_of_eventuallyEq hev_eq
  have hL₁_u := eq_of_hasDerivAt_of_rpow_mul_le hder_F₁ hF₁_one hrh_u
  have hL₁_v := eq_of_hasDerivAt_of_rpow_mul_le hder_F₂ hF₂_one hrh_v
  exact critical_of_equal_slopes hn hβ hp₁ hp₂_lo hI₁_pos (hL₁_u.symm.trans hL₁_v)

/-- Asymptotic behavior, inverse-power $L^s$ and $L^t$ integrability, and necessary Sobolev-type
scaling relation for positive entire solutions of the reversed Herbst Euler–Lagrange system in
the regime `1 ≤ n` and `n < β`. -/
theorem reversed_el_entire_solution_properties {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hexp : β / (β - (n : ℝ)) < p₁ ∨
      (2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β)) :
    (∃ R > 0, ∃ δ > 0, ∃ c₁ > 0, ∃ C₁ > 0, ∃ c₂ > 0, ∃ C₂ > 0, ∃ c₃ > 0, ∃ C₃ > 0,
        (∀ x, R ≤ ‖x‖ →
          c₁ * ‖x‖ ^ (β - (n : ℝ)) ≤ u x ∧ u x ≤ C₁ * ‖x‖ ^ (β - (n : ℝ))) ∧
        (∀ x, R ≤ ‖x‖ →
          c₂ * ‖x‖ ^ (2 * β - (n : ℝ)) ≤ v x ∧ v x ≤ C₂ * ‖x‖ ^ (2 * β - (n : ℝ))) ∧
        (∀ x, ‖x‖ ≤ δ → c₃ * ‖x‖ ^ β ≤ v x ∧ v x ≤ C₃ * ‖x‖ ^ β)) ∧
    ((∀ s : ℝ, (n : ℝ) / (β - (n : ℝ)) < s →
        MemLp (fun x ↦ (u x)⁻¹) (ENNReal.ofReal s) volume ∧
          Integrable (fun x ↦ u x ^ (-s)) volume) ∧
      (∀ t : ℝ, (n : ℝ) / (2 * β - (n : ℝ)) < t → t < (n : ℝ) / β →
        MemLp (fun x ↦ (v x)⁻¹) (ENNReal.ofReal t) volume ∧
          Integrable (fun x ↦ v x ^ (-t)) volume)) ∧
    (Differentiable ℝ u → Differentiable ℝ v → IsReversedELCritical n β p₁ p₂) :=
  ⟨(reversed_el_asymptotic_rates hn hβ hsol).2 hexp,
    reversed_el_inv_memLp hn hβ hsol hexp,
    fun hu_diff hv_diff ↦ reversed_el_necessary_condition hn hβ hsol hu_diff hv_diff hexp⟩

end Papers.arxiv_2607_05928

end
