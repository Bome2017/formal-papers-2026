module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2610_36097.StandaloneTuning

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Measurable Learners, Coupled Trajectories, and Oblivious Adversaries

Formalization of Borel continuity/measurability for `supportFun` and `actionOf`, the measurable
`RandomizedCausalLearner` instances `algOneClockLearner` and `zeroLearner`, coupled-game
measurability and integrability (`coupledPrefix_measurable`, `regret_coupled_integrable`), and
oblivious-adversary expectation reductions (`obliviousAdversary`,
`expectedCoupledRegret_oblivious`) for `arXiv:2610.36097v1`, under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Borel Measurability of `actionOf`, `algOneClockLearner`, and `zeroLearner` -/

section MeasurableLearners

/-- Continuity of the dual-norm support function `supportFun p` for `1 < p`. -/
theorem continuous_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (supportFun (d := d) p) := by
  have hr0 : 0 < dualExp p := zero_lt_one.trans (dualExp_holderConjugate hp).symm.lt
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / ((d : ℝ) ^ (1 / dualExp p) + 1), by positivity, fun z hz ↦ ?_⟩
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin d),
      supportFun p a - supportFun p b ≤ supportFun p (a - b) := fun a b ↦ by
    have := supportFun_add_le hp b (a - b)
    rw [add_sub_cancel] at this; linarith
  have h1 : |supportFun p z - supportFun p y| ≤ supportFun p (z - y) :=
    abs_sub_le_iff.2 ⟨hsub z y, by rw [← supportFun_neg p (z - y), neg_sub]; exact hsub y z⟩
  have h2 : supportFun p (z - y) ≤ (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ := by
    rw [supportFun_def, Convex.lpVecNorm_def]
    have hsum : ∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p ≤
        (d : ℝ) * ‖z - y‖ ^ dualExp p := by
      calc ∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p
          ≤ ∑ _i : Fin d, ‖z - y‖ ^ dualExp p := Finset.sum_le_sum fun i _ ↦ by
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr0.le
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - y) i
        _ = (d : ℝ) * ‖z - y‖ ^ dualExp p := by simp
    calc (∑ i : Fin d, |(z - y).ofLp i| ^ dualExp p) ^ (1 / dualExp p)
        ≤ ((d : ℝ) * ‖z - y‖ ^ dualExp p) ^ (1 / dualExp p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum (one_div_nonneg.2 hr0.le)
      _ = (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ := by
          rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hlt : ((d : ℝ) ^ (1 / dualExp p) + 1) * ‖z - y‖ < ε := by
    rw [← dist_eq_norm]
    exact (lt_div_iff₀' (by positivity : 0 < (d : ℝ) ^ (1 / dualExp p) + 1)).1 hz
  have hle : (d : ℝ) ^ (1 / dualExp p) * ‖z - y‖ ≤
      ((d : ℝ) ^ (1 / dualExp p) + 1) * ‖z - y‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [Real.dist_eq]
  exact h1.trans_lt ((h2.trans hle).trans_lt hlt)

private lemma potBQ_lipschitz {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {b₁ b₂ q₁ q₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |potBQ p b₁ q₁ y₁ - potBQ p b₂ q₂ y₂| ≤
      |b₁ - b₂| + ((d : ℝ) ^ (1 - 2 / p) / 2) * |q₁ - q₂| +
        (d : ℝ) ^ (1 / 2 - 1 / p) * ‖y₁ - y₂‖ := by
  have hp1 : 1 < p := by linarith
  have hhalf : ∀ {a₁ a₂ r₁ r₂ : ℝ} (_ha₁ : 0 < a₁) (_ha₂ : 0 < a₂)
      (_hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂) (z₁ z₂ : EuclideanSpace ℝ (Fin d)),
      potBQ p a₁ r₁ z₁ - potBQ p a₂ r₂ z₂ ≤
        |a₁ - a₂| + ((d : ℝ) ^ (1 - 2 / p) / 2) * |r₁ - r₂| +
          (d : ℝ) ^ (1 / 2 - 1 / p) * ‖z₁ - z₂‖ := by
    intro a₁ a₂ r₁ r₂ ha₁ ha₂ hr₁ hr₂ z₁ z₂
    have hΩ₁ : VariationalAnalysis.IsGammaZero
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (a₁ : EReal) * regF1 p z) := by
      have h := isGammaZero_regBQ (d := d) hp1.le ha₁ le_rfl
      rwa [show regBQ (d := d) p a₁ 0 = fun z ↦ (a₁ : EReal) * regF1 p z from
        funext fun z ↦ by rw [regBQ_apply, VariationalAnalysis.quadAugment_zero]] at h
    have hΩ₂ : VariationalAnalysis.IsGammaZero
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (a₂ : EReal) * regF1 p z) := by
      have h := isGammaZero_regBQ (d := d) hp1.le ha₂ le_rfl
      rwa [show regBQ (d := d) p a₂ 0 = fun z ↦ (a₂ : EReal) * regF1 p z from
        funext fun z ↦ by rw [regBQ_apply, VariationalAnalysis.quadAugment_zero]] at h
    have hbot₁ := VariationalAnalysis.fenchelConjugate_quadAugment_ne_bot hΩ₁ r₁ z₁
    have htop₂ := VariationalAnalysis.fenchelConjugate_quadAugment_ne_top hΩ₂
      (fun u ↦ by rw [fenchelConjugate_regF1 hp1 ha₂ u]; exact EReal.coe_ne_top _) hr₂ z₂
    rw [show VariationalAnalysis.quadAugment (fun z ↦ (a₁ : EReal) * regF1 p z) r₁ =
        regBQ p a₁ r₁ from funext fun z ↦ (regBQ_apply p a₁ r₁ z).symm] at hbot₁
    rw [show VariationalAnalysis.quadAugment (fun z ↦ (a₂ : EReal) * regF1 p z) r₂ =
        regBQ p a₂ r₂ from funext fun z ↦ (regBQ_apply p a₂ r₂ z).symm] at htop₂
    have hconj :
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p a₁ r₁) z₁ ≤
          ((potBQ p a₂ r₂ z₂ + (|a₁ - a₂| + ((d : ℝ) ^ (1 - 2 / p) / 2) * |r₁ - r₂| +
            (d : ℝ) ^ (1 / 2 - 1 / p) * ‖z₁ - z₂‖) : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_
      rw [innerₗ_apply_apply]
      by_cases hx : primalNorm p x ≤ 1
      · have hx2 : ‖x‖ ^ 2 ≤ (d : ℝ) ^ (1 - 2 / p) := by
          have hn := norm_le_dim_mul_primalNorm hp x
          have hn1 : ‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) :=
            hn.trans (mul_le_of_le_one_right (by positivity) hx)
          calc ‖x‖ ^ 2 ≤ ((d : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg x) hn1 2
            _ = (d : ℝ) ^ (1 - 2 / p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
        have hx1 : ‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) :=
          (norm_le_dim_mul_primalNorm hp x).trans (mul_le_of_le_one_right (by positivity) hx)
        have hreg1_eq : regBQ p a₁ r₁ x =
            ((a₁ * radialProfile (primalNorm p x) + r₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
          rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply]
          simp [hx, ← EReal.coe_mul, ← EReal.coe_add]
        have hreg2_top : regBQ p a₂ r₂ x ≠ ⊤ := by
          rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply]
          simp [hx, ← EReal.coe_mul, ← EReal.coe_add]
        have hreg2_real : (regBQ p a₂ r₂ x).toReal =
            a₂ * radialProfile (primalNorm p x) + r₂ / 2 * ‖x‖ ^ 2 := by
          rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply]
          simp [hx, ← EReal.coe_mul, ← EReal.coe_add]
        have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin d))) (f := regBQ p a₂ r₂) (x := x) (y := z₂)
          hreg2_top htop₂
        rw [innerₗ_apply_apply, hreg2_real, ← potBQ_apply] at hfy
        have hg_nn := radialProfile_nonneg (primalNorm_nonneg p x)
        have hg_le := radialProfile_le_one (primalNorm_nonneg p x)
        have hdiff_a : (a₂ - a₁) * radialProfile (primalNorm p x) ≤ |a₁ - a₂| := by
          calc (a₂ - a₁) * radialProfile (primalNorm p x)
              ≤ |a₁ - a₂| * radialProfile (primalNorm p x) :=
                mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (a₁ - a₂)]) hg_nn
            _ ≤ |a₁ - a₂| * 1 := mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
            _ = |a₁ - a₂| := mul_one _
        have hdiff_r :
            ((r₂ - r₁) / 2) * ‖x‖ ^ 2 ≤ ((d : ℝ) ^ (1 - 2 / p) / 2) * |r₁ - r₂| := by
          calc ((r₂ - r₁) / 2) * ‖x‖ ^ 2
              ≤ (|r₁ - r₂| / 2) * ‖x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                  (by linarith [neg_le_abs (r₁ - r₂)]) zero_le_two) (sq_nonneg _)
            _ ≤ (|r₁ - r₂| / 2) * (d : ℝ) ^ (1 - 2 / p) :=
                mul_le_mul_of_nonneg_left hx2 (div_nonneg (abs_nonneg _) zero_le_two)
            _ = ((d : ℝ) ^ (1 - 2 / p) / 2) * |r₁ - r₂| := by ring
        have hdiff_z : ⟪x, z₁ - z₂⟫_ℝ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * ‖z₁ - z₂‖ :=
          (abs_le.1 (abs_real_inner_le_norm x (z₁ - z₂))).2.trans
            (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
        rw [hreg1_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hinner : ⟪x, z₁⟫_ℝ = ⟪x, z₂⟫_ℝ + ⟪x, z₁ - z₂⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
        linarith
      · have htop1 : regBQ p a₁ r₁ x = ⊤ := by
          rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply, ite_eq_right hx,
            EReal.coe_mul_top_of_pos ha₁, EReal.top_add_coe]
        rw [htop1, EReal.sub_top]
        exact bot_le
    have hto := EReal.toReal_le_toReal hconj hbot₁ (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, ← potBQ_apply] at hto
    linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · have hrev := hhalf hb₂ hb₁ hq₂ hq₁ y₂ y₁
    rw [abs_sub_comm b₂ b₁, abs_sub_comm q₂ q₁, norm_sub_rev y₂ y₁] at hrev
    linarith
  · exact hhalf hb₁ hb₂ hq₁ hq₂ y₁ y₂

private lemma measurable_beta2 {d : ℕ} (p : ℝ) : Measurable (beta2 d p) := by
  have heq : beta2 d p = fun u ↦
      if dStar d p ≤ u then Real.sqrt (mp p * (u + 2) / capF2 d p) else 0 :=
    funext fun u ↦ beta2_apply d p u
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (((measurable_const.mul (measurable_id.add measurable_const)).div_const _).sqrt)
    measurable_const

private lemma measurable_beta1 {d : ℕ} (p : ℝ) : Measurable (beta1 d p) := by
  have heq : beta1 d p = fun u ↦
      if u < dStar d p then epsP p * (u + 2) ^ (1 / dualExp p) else beta2 d p u :=
    funext fun u ↦ beta1_apply d p u
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.mul ((measurable_id.add measurable_const).pow_const _))
    (measurable_beta2 p)

private lemma measurable_potBQ_clamped {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)) q.2) := by
  have heps := (epsP_bounds hp).1
  have hm1 := (dStar_identities hd hp).1
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  let bmin : ℝ :=
    min (epsP p * (2 : ℝ) ^ (1 / dualExp p)) (Real.sqrt (mp p * 2 / capF2 d p))
  have hbmin_pos : 0 < bmin := lt_min (mul_pos heps (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) zero_lt_two) hF2_pos))
  let F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ potBQ p (max bmin z.1) (max 0 z.2.1) z.2.2
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro z ε hε
    let L : ℝ := 1 + (d : ℝ) ^ (1 - 2 / p) / 2 + (d : ℝ) ^ (1 / 2 - 1 / p)
    have hL_pos : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun w hw ↦ ?_⟩
    have hlip := potBQ_lipschitz (d := d) hp
      (b₁ := max bmin w.1) (b₂ := max bmin z.1) (q₁ := max 0 w.2.1) (q₂ := max 0 z.2.1)
      (lt_of_lt_of_le hbmin_pos (le_max_left bmin w.1))
      (lt_of_lt_of_le hbmin_pos (le_max_left bmin z.1))
      (le_max_left 0 w.2.1) (le_max_left 0 z.2.1) w.2.2 z.2.2
    have hmax_sub : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y ↦ by
      rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
      · rw [max_eq_right hcx, max_eq_right hcy]
      · rw [max_eq_right hcx, max_eq_left hyc, abs_of_nonneg (sub_nonneg.2 hcx),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hxc, max_eq_right hcy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hxc, max_eq_left hyc, sub_self, abs_zero]; exact abs_nonneg _
    have hw123 : |w.1 - z.1| < ε / L ∧ |w.2.1 - z.2.1| < ε / L ∧ ‖w.2.2 - z.2.2‖ < ε / L := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        dist_eq_norm] at hw
      exact hw
    have hb_bd : |max bmin w.1 - max bmin z.1| < ε / L :=
      (hmax_sub bmin w.1 z.1).trans_lt hw123.1
    have hq_bd : |max 0 w.2.1 - max 0 z.2.1| ≤ ε / L :=
      (hmax_sub 0 w.2.1 z.2.1).trans hw123.2.1.le
    have hfin : |F w - F z| < L * (ε / L) := by
      have hsub1 : |max bmin w.1 - max bmin z.1| +
          ((d : ℝ) ^ (1 - 2 / p) / 2) * |max 0 w.2.1 - max 0 z.2.1| +
          (d : ℝ) ^ (1 / 2 - 1 / p) * ‖w.2.2 - z.2.2‖ <
          1 * (ε / L) + ((d : ℝ) ^ (1 - 2 / p) / 2) * (ε / L) +
            (d : ℝ) ^ (1 / 2 - 1 / p) * (ε / L) := by
        have h1 : ((d : ℝ) ^ (1 - 2 / p) / 2) * |max 0 w.2.1 - max 0 z.2.1| ≤
            ((d : ℝ) ^ (1 - 2 / p) / 2) * (ε / L) := by gcongr
        have h2 : (d : ℝ) ^ (1 / 2 - 1 / p) * ‖w.2.2 - z.2.2‖ ≤
            (d : ℝ) ^ (1 / 2 - 1 / p) * (ε / L) := by gcongr; exact hw123.2.2.le
        linarith
      exact hlip.trans_lt (hsub1.trans_eq (by dsimp [L]; ring))
    rw [Real.dist_eq]
    rwa [mul_div_cancel₀ _ hL_pos.ne'] at hfin
  have hcomp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      F (beta1 d p (max 0 q.1), beta2 d p (max 0 q.1), q.2)) :=
    hF_cont.measurable.comp
      (((measurable_beta1 p).comp (measurable_const.max measurable_fst)).prodMk
        (((measurable_beta2 p).comp (measurable_const.max measurable_fst)).prodMk measurable_snd))
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)) q.2) =
      fun q ↦ F (beta1 d p (max 0 q.1), beta2 d p (max 0 q.1), q.2) := funext fun q ↦ by
    dsimp [F]
    have hq0 : 0 ≤ max 0 q.1 := le_max_left 0 q.1
    have hβ1_ge : bmin ≤ beta1 d p (max 0 q.1) := by
      rw [beta1_apply]
      split_ifs with hlt
      · have hr1 := (one_lt_dualExp_le_two hp).1
        have hle :
            epsP p * (2 : ℝ) ^ (1 / dualExp p) ≤ epsP p * (max 0 q.1 + 2) ^ (1 / dualExp p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow zero_le_two (by linarith)
              (one_div_nonneg.2 (zero_lt_one.trans hr1).le)) heps.le
        exact (min_le_left _ _).trans hle
      · rw [beta2_apply, ite_eq_left (not_lt.1 hlt)]
        have hle : mp p * 2 / capF2 d p ≤ mp p * (max 0 q.1 + 2) / capF2 d p := by
          gcongr; linarith
        exact (min_le_right _ _).trans (Real.sqrt_le_sqrt hle)
    have hβ2_ge : 0 ≤ beta2 d p (max 0 q.1) :=
      (beta_pos_and_actionOf_mem hd hp hq0 q.2).2.1
    rw [max_eq_right hβ1_ge, max_eq_right hβ2_ge]
  rw [heq]
  exact hcomp

/-- Joint Borel measurability of `(u, y) ↦ actionOf p (max 0 u) y`. -/
theorem measurable_actionOf_nonneg {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ actionOf p (max 0 q.1) q.2) := by
  have hp1 : 1 < p := by linarith
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hmeas_pot := measurable_potBQ_clamped (d := d) hd hp
  have hcoord : ∀ i : Fin d,
      Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (actionOf p (max 0 q.1) q.2).ofLp i) := fun i ↦ by
    let φ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n q ↦
      ((n : ℝ) + 1) * (potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1))
        (q.2 + (((n : ℝ) + 1)⁻¹) • e i) -
        potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)) q.2)
    have hφ_meas : ∀ n : ℕ, Measurable (φ n) := fun n ↦ by
      have hshift : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (q.1, q.2 + (((n : ℝ) + 1)⁻¹) • e i)) :=
        measurable_fst.prodMk (measurable_snd.add_const _)
      exact measurable_const.mul ((hmeas_pot.comp hshift).sub hmeas_pot)
    have hlim : Tendsto φ atTop
        (𝓝 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (actionOf p (max 0 q.1) q.2).ofLp i)) := by
      rw [tendsto_pi_nhds]
      intro q
      have hq0 : 0 ≤ max 0 q.1 := le_max_left 0 q.1
      obtain ⟨hb1, hb2, _⟩ := beta_pos_and_actionOf_mem hd hp hq0 q.2
      have hdiff := differentiable_potBQ (d := d) hp1 hb1 hb2 q.2
      have hgrad : HasGradientAt (potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)))
          (actionOf p (max 0 q.1) q.2) q.2 := by
        rw [actionOf_apply]
        exact hdiff.hasGradientAt
      have hgrad' : HasFDerivAt (potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (actionOf p (max 0 q.1) q.2))
          (q.2 + (0 : ℝ) • e i) := by
        simpa [zero_smul, add_zero] using hgrad.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ q.2 + t • e i) (e i) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_add q.2
      have hcomp : HasDerivAt
          (fun t : ℝ ↦ potBQ p (beta1 d p (max 0 q.1)) (beta2 d p (max 0 q.1)) (q.2 + t • e i))
          ⟪actionOf p (max 0 q.1) q.2, e i⟫_ℝ 0 := by
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad'.comp_hasDerivAt 0 hline
      have hinner :
          ⟪actionOf p (max 0 q.1) q.2, e i⟫_ℝ = (actionOf p (max 0 q.1) q.2).ofLp i := by
        simp [e, PiLp.inner_apply]
      rw [hinner] at hcomp
      have hslope := hcomp.tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ inv_pos.2 (by positivity)⟩
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      refine (hslope.comp hseq).congr fun n ↦ ?_
      simp [φ]
    exact measurable_of_tendsto_metrizable hφ_meas hlim
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 hcoord)

private def oneClockHistState {d : ℕ} (p : ℝ) :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → OneClockState d
  | 0, _ => ⟨0, 0⟩
  | t + 1, hist =>
      let prev := oneClockHistState p t (fun i : Fin t ↦ hist i.castSucc)
      let x := actionOf p (max 0 prev.shiftedSum) prev.y
      ⟨prev.y - hist (Fin.last t), prev.shiftedSum + shiftedLoss p x (hist (Fin.last t))⟩

private lemma oneClockHistState_eq {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    oneClockHistState p t (fun i : Fin t ↦ θ i.1) = algOneClockState p θ t := by
  induction t with
  | zero => simp [oneClockHistState, algOneClockState_zero]
  | succ k ih =>
    have hprev :
        oneClockHistState p k (fun i : Fin k ↦ θ i.castSucc.1) = algOneClockState p θ k := by
      simpa using ih
    have hS0 : 0 ≤ (algOneClockState p θ k).shiftedSum :=
      ((algOneClock_state_spec hd hp θ).1 k).2.2.1
    rw [oneClockHistState, algOneClockState_succ, oneClockStep_apply, hprev, max_eq_right hS0]
    rfl

private lemma measurable_oneClockHistState {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ) :
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (oneClockHistState p t hist).y) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      (oneClockHistState p t hist).shiftedSum) := by
  have hp1 : 1 < p := by linarith
  have hact := measurable_actionOf_nonneg (d := d) hd hp
  have hsup : Continuous (supportFun (d := d) p) := continuous_supportFun hp1
  induction t with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ k ih =>
    have hproj : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        fun i : Fin k ↦ hist i.castSucc) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc
    have hy_prev : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).y) := ih.1.comp hproj
    have hS_prev : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).shiftedSum) :=
      ih.2.comp hproj
    have hx_meas : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        actionOf p (max 0 (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).shiftedSum)
          (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).y) :=
      hact.comp (hS_prev.prodMk hy_prev)
    have hlast : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        hist (Fin.last k)) := measurable_pi_apply (Fin.last k)
    refine ⟨hy_prev.sub hlast, hS_prev.add ?_⟩
    have hsl : ∀ hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
        shiftedLoss p (actionOf p (max 0 (oneClockHistState p k
          (fun i : Fin k ↦ hist i.castSucc)).shiftedSum)
          (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).y) (hist (Fin.last k)) =
        supportFun p (hist (Fin.last k)) +
          ⟪actionOf p (max 0 (oneClockHistState p k
            (fun i : Fin k ↦ hist i.castSucc)).shiftedSum)
            (oneClockHistState p k (fun i : Fin k ↦ hist i.castSucc)).y,
            hist (Fin.last k)⟫_ℝ := fun _ ↦ shiftedLoss_apply ..
    simp_rw [hsl]
    exact (hsup.measurable.comp hlast).add
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hx_meas.prodMk hlast))

/-- Algorithm 1 (`alg:one-clock`) packaged as a `RandomizedCausalLearner`. -/
def algOneClockLearner (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 2 ≤ p) :
    RandomizedCausalLearner d (lpBall d p) :=
  mkDeterministicLearner
    (fun t hist ↦
      let s := oneClockHistState p t hist
      actionOf p (max 0 s.shiftedSum) s.y)
    (fun _ _ ↦
      (beta_pos_and_actionOf_mem hd hp (le_max_left 0 _) _).2.2)
    (fun t ↦
      have hm := measurable_oneClockHistState (d := d) hd hp t
      (measurable_actionOf_nonneg hd hp).comp (hm.2.prodMk hm.1))

/-- Evaluation of `algOneClockLearner` reproduces `algOneClockAction`. -/
theorem algOneClockLearner_eval {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (ω : (algOneClockLearner d hd p hp).Ω) (t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (algOneClockLearner d hd p hp).eval ω t θ = algOneClockAction p θ t := by
  rw [RandomizedCausalLearner.eval_apply]
  change actionOf p (max 0 (oneClockHistState p t (fun i : Fin t ↦ θ i.1)).shiftedSum)
      (oneClockHistState p t (fun i : Fin t ↦ θ i.1)).y = algOneClockAction p θ t
  rw [oneClockHistState_eq hd hp θ t, max_eq_right ((algOneClock_state_spec hd hp θ).1 t).2.2.1,
    algOneClockAction_apply]

/-- Deterministic zero learner playing `0 ∈ lpBall d p` at every round. -/
def zeroLearner (d : ℕ) {p : ℝ} (hp : p ≠ 0) :
    RandomizedCausalLearner d (lpBall d p) :=
  mkDeterministicLearner
    (fun _ _ ↦ 0)
    (fun _ _ ↦ zero_mem_lpBall hp)
    (fun _ ↦ measurable_const)

/-- Evaluation of `zeroLearner` vanishes at every round. -/
@[simp]
theorem zeroLearner_eval (d : ℕ) {p : ℝ} (hp : p ≠ 0)
    (ω : (zeroLearner d hp).Ω) (t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (zeroLearner d hp).eval ω t θ = 0 := by
  rw [RandomizedCausalLearner.eval_apply]
  rfl

/-- Step rule of `zeroLearner` vanishes at every round. -/
@[simp]
theorem zeroLearner_step (d : ℕ) {p : ℝ} (hp : p ≠ 0)
    (t : ℕ) (ω : (zeroLearner d hp).Ω) (hist : Fin t → EuclideanSpace ℝ (Fin d)) :
    (zeroLearner d hp).step t ω hist = 0 := by rfl

end MeasurableLearners

/-! ### 2. Coupled-Game Measurability, Integrability, and Oblivious Adversaries -/

section CoupledGame

/-- Joint measurability of `coupledPrefix L A` at horizon `n`. -/
theorem coupledPrefix_measurable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (n : ℕ) :
    Measurable (fun q : L.Ω × A.Ω ↦ coupledPrefix L A q.1 q.2 n) := by
  induction n with
  | zero =>
    have heq : (fun q : L.Ω × A.Ω ↦ coupledPrefix L A q.1 q.2 0) = fun _ ↦ Fin.elim0 :=
      funext fun q ↦ coupledPrefix_zero L A q.1 q.2
    rw [heq]
    exact measurable_const
  | succ k ih =>
    rw [measurable_pi_iff]
    intro j
    have hx : Measurable (fun q : L.Ω × A.Ω ↦
        L.step k q.1 (fun i : Fin k ↦ (coupledPrefix L A q.1 q.2 k i).2)) :=
      (L.step_measurable k).comp (measurable_fst.prodMk
        (measurable_pi_iff.2 fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp ih)))
    have hθ : Measurable (fun q : L.Ω × A.Ω ↦ A.step k q.2 (coupledPrefix L A q.1 q.2 k)) :=
      (A.step_measurable k).comp (measurable_snd.prodMk ih)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have heq : (fun q : L.Ω × A.Ω ↦ coupledPrefix L A q.1 q.2 (k + 1) (Fin.last k)) =
          fun q ↦ (L.step k q.1 (fun i : Fin k ↦ (coupledPrefix L A q.1 q.2 k i).2),
            A.step k q.2 (coupledPrefix L A q.1 q.2 k)) := funext fun q ↦ coupledPrefix_last ..
      rw [heq]
      exact hx.prodMk hθ
    · have heq : (fun q : L.Ω × A.Ω ↦ coupledPrefix L A q.1 q.2 (k + 1) i.castSucc) =
          fun q ↦ coupledPrefix L A q.1 q.2 k i := funext fun q ↦ coupledPrefix_castSucc ..
      rw [heq]
      exact (measurable_pi_apply i).comp ih

/-- Joint measurability of `coupledAction L A` at round `t`. -/
theorem coupledAction_measurable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (t : ℕ) :
    Measurable (fun q : L.Ω × A.Ω ↦ coupledAction L A q.1 q.2 t) := by
  have heq : (fun q : L.Ω × A.Ω ↦ coupledAction L A q.1 q.2 t) =
      fun q ↦ (coupledPrefix L A q.1 q.2 (t + 1) (Fin.last t)).1 :=
    funext fun q ↦ coupledAction_apply ..
  rw [heq]
  exact measurable_fst.comp
    ((measurable_pi_apply (Fin.last t)).comp (coupledPrefix_measurable L A (t + 1)))

/-- Joint measurability of `coupledLoss L A` at round `t`. -/
theorem coupledLoss_measurable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (t : ℕ) :
    Measurable (fun q : L.Ω × A.Ω ↦ coupledLoss L A q.1 q.2 t) := by
  have heq : (fun q : L.Ω × A.Ω ↦ coupledLoss L A q.1 q.2 t) =
      fun q ↦ (coupledPrefix L A q.1 q.2 (t + 1) (Fin.last t)).2 :=
    funext fun q ↦ coupledLoss_apply ..
  rw [heq]
  exact measurable_snd.comp
    ((measurable_pi_apply (Fin.last t)).comp (coupledPrefix_measurable L A (t + 1)))

/-- Coupled actions always lie in the feasible set `K`. -/
theorem coupledAction_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω) (t : ℕ) :
    coupledAction L A ωL ωA t ∈ K := by
  rw [coupledAction_apply, coupledPrefix_last]
  exact L.step_mem t ωL _

/-- Integrability of coupled regret when `coupledLoss` has `supportFun ≤ 1` for `t < T`. -/
theorem regret_coupled_integrable {d : ℕ} {p : ℝ} (hp : 1 < p) (T : ℕ)
    (L : RandomizedCausalLearner d (lpBall d p)) (A : Adversary d)
    (hbd : ∀ ωL ωA, ∀ t < T, supportFun p (coupledLoss L A ωL ωA t) ≤ 1) :
    Integrable (fun q : L.Ω × A.Ω ↦
      regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T) (L.prob.prod A.prob) := by
  have hsup_cont := continuous_supportFun (d := d) hp
  have hmeas : Measurable (fun q : L.Ω × A.Ω ↦
      regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T) := by
    have heq : (fun q : L.Ω × A.Ω ↦
        regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T) =
        fun q ↦ (∑ t ∈ Finset.range T, ⟪coupledAction L A q.1 q.2 t,
            coupledLoss L A q.1 q.2 t⟫_ℝ) +
          supportFun p (- ∑ t ∈ Finset.range T, coupledLoss L A q.1 q.2 t) :=
      funext fun q ↦ by rw [regret_apply, negCumLoss_apply]
    rw [heq]
    refine (Finset.measurable_sum _ fun t _ ↦
      (continuous_inner (𝕜 := ℝ)).measurable.comp
        ((coupledAction_measurable L A t).prodMk (coupledLoss_measurable L A t))).add ?_
    exact hsup_cont.measurable.comp
      ((Finset.measurable_sum _ fun t _ ↦ coupledLoss_measurable L A t).neg)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * (T : ℝ))
    (Eventually.of_forall fun q ↦ ?_)
  have hterm : ∀ t ∈ Finset.range T,
      |⟪coupledAction L A q.1 q.2 t, coupledLoss L A q.1 q.2 t⟫_ℝ| ≤ 1 := fun t ht ↦ by
    have hmem : primalNorm p (coupledAction L A q.1 q.2 t) ≤ 1 :=
      mem_lpBall_iff.1 (coupledAction_mem L A q.1 q.2 t)
    have h1 := abs_inner_le_primalNorm_mul_supportFun hp (coupledAction L A q.1 q.2 t)
      (coupledLoss L A q.1 q.2 t)
    exact h1.trans ((mul_le_mul hmem (hbd q.1 q.2 t (Finset.mem_range.1 ht))
      (supportFun_nonneg p _) zero_le_one).trans_eq (mul_one _))
  have hY : supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T) ≤ (T : ℝ) := by
    have htri : ∀ k : ℕ, supportFun p (negCumLoss (coupledLoss L A q.1 q.2) k) ≤
        cumLossNorm p (coupledLoss L A q.1 q.2) k := fun k ↦ by
      induction k with
      | zero => simp [negCumLoss_zero, cumLossNorm_zero, supportFun_zero hp]
      | succ m ih =>
        rw [negCumLoss_succ, sub_eq_add_neg, cumLossNorm_succ]
        exact (supportFun_add_le hp _ _).trans (by rw [supportFun_neg]; linarith)
    refine (htri T).trans ?_
    rw [cumLossNorm_apply]
    calc ∑ t ∈ Finset.range T, supportFun p (coupledLoss L A q.1 q.2 t)
        ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦
          hbd q.1 q.2 t (Finset.mem_range.1 ht)
      _ = (T : ℝ) := by simp
  rw [Real.norm_eq_abs, regret_apply]
  calc |(∑ t ∈ Finset.range T,
          ⟪coupledAction L A q.1 q.2 t, coupledLoss L A q.1 q.2 t⟫_ℝ) +
        supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T)|
      ≤ |∑ t ∈ Finset.range T, ⟪coupledAction L A q.1 q.2 t, coupledLoss L A q.1 q.2 t⟫_ℝ| +
          |supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T)| := abs_add_le _ _
    _ ≤ (∑ _t ∈ Finset.range T, (1 : ℝ)) +
          supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T) := by
        rw [abs_of_nonneg (supportFun_nonneg p _)]
        exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) le_rfl
    _ ≤ (T : ℝ) + (T : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; linarith
    _ = 2 * (T : ℝ) := by ring

/-- Package an oblivious loss generator `loss : ΩA → ℕ → ℝ^d` on a finite PMF into an
`Adversary d`. -/
@[expose]
def obliviousAdversary (d : ℕ) {ΩA : Type} (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d)) : Adversary d :=
  let : MeasurableSpace ΩA := ⊤
  { Ω := ΩA
    instMeas := ⊤
    prob := μ.toMeasure
    instProb := PMF.toMeasure.isProbabilityMeasure μ
    step := fun t ω _ ↦ loss ω t
    step_measurable := fun t ↦
      (measurable_from_top (f := fun ω : ΩA ↦ loss ω t)).comp measurable_fst }

/-- Sample space of `obliviousAdversary`. -/
@[simp]
theorem obliviousAdversary_Ω (d : ℕ) {ΩA : Type} (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d)) :
    (obliviousAdversary d μ loss).Ω = ΩA := by rfl

/-- Step rule of `obliviousAdversary`. -/
@[simp]
theorem obliviousAdversary_step (d : ℕ) {ΩA : Type} (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ΩA)
    (hist : Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (obliviousAdversary d μ loss).step t ω hist = loss ω t := by rfl

/-- Coupled loss of an oblivious adversary equals `loss ωA t`. -/
theorem coupledLoss_oblivious {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) {ΩA : Type} (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d)) (ωL : L.Ω) (ωA : ΩA) (t : ℕ) :
    coupledLoss L (obliviousAdversary d μ loss) ωL ωA t = loss ωA t :=
  (coupledLoss_apply L (obliviousAdversary d μ loss) ωL ωA t).trans
    (congrArg Prod.snd (coupledPrefix_last L (obliviousAdversary d μ loss) ωL ωA t))

/-- Coupled action against an oblivious adversary equals `L.eval ωL t (loss ωA)`. -/
theorem coupledAction_oblivious {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) {ΩA : Type} (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d)) (ωL : L.Ω) (ωA : ΩA) (t : ℕ) :
    coupledAction L (obliviousAdversary d μ loss) ωL ωA t = L.eval ωL t (loss ωA) := by
  refine (coupledAction_apply L (obliviousAdversary d μ loss) ωL ωA t).trans ?_
  refine (congrArg Prod.fst (coupledPrefix_last L (obliviousAdversary d μ loss) ωL ωA t)).trans ?_
  refine (RandomizedCausalLearner.eval_apply L ωL t (loss ωA)).symm ▸ ?_
  have hrec : ∀ (n : ℕ) (k : Fin n),
      (coupledPrefix L (obliviousAdversary d μ loss) ωL ωA n k).2 = loss ωA k.1 := by
    intro n
    induction n with
    | zero => intro k; exact k.elim0
    | succ m ih =>
      intro k
      refine Fin.lastCases ?_ (fun i' ↦ ?_) k
      · exact congrArg Prod.snd (coupledPrefix_last L (obliviousAdversary d μ loss) ωL ωA m)
      · exact (congrArg Prod.snd
          (coupledPrefix_castSucc L (obliviousAdversary d μ loss) ωL ωA m i')).trans (ih i')
  exact congrArg (L.step t ωL) (funext fun i ↦ hrec t i)

/-- Expected coupled regret against a finite-support oblivious adversary simplifies to an
average over `ΩA` of deterministic-stream expected regrets. -/
theorem expectedCoupledRegret_oblivious {d : ℕ} {p : ℝ} (hp : 1 < p) (T : ℕ)
    (L : RandomizedCausalLearner d (lpBall d p)) {ΩA : Type} [Fintype ΩA] (μ : PMF ΩA)
    (loss : ΩA → ℕ → EuclideanSpace ℝ (Fin d))
    (hbd : ∀ ωA, ∀ t < T, supportFun p (loss ωA t) ≤ 1) :
    expectedCoupledRegret p T L (obliviousAdversary d μ loss) =
      ∫ ωL, (∑ ωA : ΩA, (μ ωA).toReal *
        regret p (fun t ↦ L.eval ωL t (loss ωA)) (loss ωA) T) ∂L.prob := by
  have hint := regret_coupled_integrable hp T L (obliviousAdversary d μ loss) fun ωL ωA t ht ↦
    le_of_eq_of_le (congrArg (supportFun p) (coupledLoss_oblivious L μ loss ωL ωA t)) (hbd ωA t ht)
  rw [expectedCoupledRegret_apply, MeasureTheory.integral_prod _ hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ωL ↦ ?_)
  dsimp only
  have : Fintype (obliviousAdversary d μ loss).Ω := ‹Fintype ΩA›
  have : MeasurableSingletonClass (obliviousAdversary d μ loss).Ω :=
    ⟨fun x ↦ by change @MeasurableSet ΩA ⊤ {x}; trivial⟩
  have hint_slice : Integrable (fun ωA : (obliviousAdversary d μ loss).Ω ↦
      regret p (coupledAction L (obliviousAdversary d μ loss) ωL ωA)
        (coupledLoss L (obliviousAdversary d μ loss) ωL ωA) T)
      (obliviousAdversary d μ loss).prob :=
    Integrable.of_finite
  refine (MeasureTheory.integral_fintype hint_slice).trans ?_
  let e : (obliviousAdversary d μ loss).Ω ≃ ΩA :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun ωA ↦ ?_
  have hreal : (obliviousAdversary d μ loss).prob.real {ωA} = (μ (e ωA)).toReal := by
    let ω' : ΩA := e ωA
    have hms : @MeasurableSet ΩA ⊤ ({ω'} : Set ΩA) := trivial
    exact congrArg ENNReal.toReal (@PMF.toMeasure_apply_singleton ΩA ⊤ μ ω' hms)
  rw [smul_eq_mul, hreal]
  congr 1
  rw [regret_apply, regret_apply]
  refine congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ ↦
      congr_arg₂ (⟪·, ·⟫_ℝ) (coupledAction_oblivious L μ loss ωL (e ωA) t)
        (coupledLoss_oblivious L μ loss ωL (e ωA) t))
    (congrArg (supportFun p) (by
      rw [negCumLoss_apply, negCumLoss_apply]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun t _ ↦
        coupledLoss_oblivious L μ loss ωL (e ωA) t)))

end CoupledGame

end Papers.arxiv_2610_36097
