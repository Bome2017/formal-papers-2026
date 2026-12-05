module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08631.Model
public import PaperLib.Probability.StochasticCalculus.Girsanov

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.Novikov
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Upper Bound by Entropy Duality (Section 4 and Theorem 3.1(i))

Formalizes Section 4 ((4.1)–(4.7)) and Theorem 3.1(i) ((3.1)–(3.2)) of Balázs Hoffmann and
Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"* (`arXiv:2610.08631v1`),
under standard Lean axioms:
* `Papers.arxiv_2610_08631.radonNikodymDensity`, `girsanovMeasureQ`, `girsanovBrownian`,
  `relativeEntropyQ`: objects (4.1)–(4.4);
* `Papers.arxiv_2610_08631.martingale_radonNikodymDensity`, `girsanov_riskyPrice_isBrownian`:
  Beneš's criterion and Girsanov change of measure (4.2)–(4.3);
* `Papers.arxiv_2610_08631.weak_duality_inequality`, `entropy_identity_and_upper_bound`:
  weak duality (4.4) and entropy polynomial bound (4.5)–(4.7);
* `Papers.arxiv_2610_08631.upper_bound_certaintyEquivalent`,
  `upper_bound_certaintyEquivalentOrder`: Theorem 3.1(i) ((3.1)–(3.2)).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### Girsanov Density, Measure, Brownian Motion, and Relative Entropy (4.1)–(4.4) -/

/-- Doléans–Dade stochastic exponential $Z_t^T = \mathcal{E}(-\theta \cdot B)_t$ from (4.1). -/
@[expose] def radonNikodymDensity (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := hB.stochasticExp (-θ)

/-- Definitional unfolding lemma for `radonNikodymDensity`. -/
theorem radonNikodymDensity_def (hB : IsFilteredPreBrownianReal ℱ B P) (θ : ℝ≥0 → Ω → ℝ) :
    radonNikodymDensity hB θ = hB.stochasticExp (-θ) := rfl

/-- Girsanov tilted measure $Q^T$ with $dQ^T / d\mathbb{P} = Z_T^T$ from (4.2). -/
@[expose] def girsanovMeasureQ (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Measure Ω := girsanovMeasure P (radonNikodymDensity hB θ) T

/-- Definitional unfolding lemma for `girsanovMeasureQ`. -/
theorem girsanovMeasureQ_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovMeasureQ hB θ T = girsanovMeasure P (radonNikodymDensity hB θ) T := rfl

/-- Girsanov drift-compensated Brownian motion
$\widehat{B}_t^T = B_t + \int_0^{t \wedge T} \theta_s\,ds$ from (4.3). -/
@[expose] def girsanovBrownian (B θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  girsanovDrift B (-θ) T

/-- Definitional unfolding lemma for `girsanovBrownian`. -/
theorem girsanovBrownian_def (B θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    girsanovBrownian B θ T = girsanovDrift B (-θ) T := rfl

/-- Relative entropy $\mathrm{Ent}(Q^T \mid \mathbb{P}) := \mathbb{E}^{Q^T}[\log Z_T^T]$ (4.4). -/
@[expose] def relativeEntropyQ (hB : IsFilteredPreBrownianReal ℱ B P) (θ : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : ℝ := ∫ ω, Real.log (radonNikodymDensity hB θ T ω) ∂(girsanovMeasureQ hB θ T)

/-- Definitional unfolding lemma for `relativeEntropyQ`. -/
theorem relativeEntropyQ_def (hB : IsFilteredPreBrownianReal ℱ B P)
    (θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    relativeEntropyQ hB θ T =
      ∫ ω, Real.log (radonNikodymDensity hB θ T ω) ∂(girsanovMeasureQ hB θ T) := rfl

/-! ### Private Helpers for Beneš's Criterion and Grönwall Bounds -/

section BenesHelpers

private def dyadicGrid (T : ℝ≥0) (k j : ℕ) : ℝ≥0 := ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicGrid_le (T : ℝ≥0) (k j : ℕ) : dyadicGrid T k j ≤ T := by
  dsimp only [dyadicGrid]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private def runningSupAbs (f : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ := sSup ((fun t ↦ |f t|) '' Icc 0 T)

private lemma abs_le_runningSupAbs {f : ℝ≥0 → ℝ} (hf : Continuous f) {T t : ℝ≥0} (ht : t ≤ T) :
    |f t| ≤ runningSupAbs f T :=
  le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩

private lemma runningSupAbs_le_iff_dyadic {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) (r : ℝ) :
    runningSupAbs f T ≤ r ↔ ∀ k j : ℕ, j ≤ 2 ^ k → |f (dyadicGrid T k j)| ≤ r := by
  have hbdd : BddAbove ((fun t ↦ |f t|) '' Icc 0 T) := (isCompact_Icc.image hf.abs).bddAbove
  refine ⟨fun hr k j _ ↦ ?_, fun hdy ↦ ?_⟩
  · exact (le_csSup hbdd ⟨dyadicGrid T k j, ⟨zero_le, dyadicGrid_le T k j⟩, rfl⟩).trans hr
  · refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hTpos
    · have ht0 : t = 0 := le_antisymm ht.2 zero_le
      subst ht0; simpa [dyadicGrid] using hdy 0 0 (by norm_num)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hf.abs.continuousAt (x := t)) ε hε
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((T : ℝ) / δ) one_lt_two
      let j : ℕ := min (2 ^ k) ⌊(t : ℝ) * (2 : ℝ) ^ k / (T : ℝ)⌋₊
      have hj_le : j ≤ 2 ^ k := min_le_left _ _
      have ht_div_nn : 0 ≤ (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) := by positivity
      have ht_div_le : (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) ≤ (2 : ℝ) ^ k := by
        rw [div_le_iff₀ (NNReal.coe_pos.mpr hTpos), mul_comm ((2 : ℝ) ^ k)]
        exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) (by positivity)
      have hj_cast : (j : ℝ) = ⌊(t : ℝ) * (2 : ℝ) ^ k / (T : ℝ)⌋₊ := by
        dsimp only [j]; rw [Nat.cast_min, min_eq_right]
        exact (Nat.floor_le ht_div_nn).trans (by exact_mod_cast ht_div_le)
      have hgrid_coe : (dyadicGrid T k j : ℝ) = (j : ℝ) * (T : ℝ) / (2 : ℝ) ^ k := by
        dsimp only [dyadicGrid]; rw [min_eq_left hj_le]; push_cast; rfl
      have hdist : dist (dyadicGrid T k j) t < δ := by
        rw [NNReal.dist_eq, hgrid_coe, hj_cast, abs_lt]
        have hfl1 := Nat.floor_le ht_div_nn
        have hfl2 := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ k / (T : ℝ))
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hk_gt : (T : ℝ) < (2 : ℝ) ^ k * δ := (div_lt_iff₀ hδ).mp hk
        refine ⟨?_, ?_⟩
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpow_pos]
          have := (div_lt_iff₀ (NNReal.coe_pos.mpr hTpos)).mp hfl2; nlinarith
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpow_pos]
          have := (le_div_iff₀ (NNReal.coe_pos.mpr hTpos)).mp hfl1; nlinarith
      have hlt := hclose (Metric.mem_ball.mpr hdist)
      rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1, hdy k j hj_le]

private lemma measurable_runningSupAbs {Y : ℝ≥0 → Ω → ℝ}
    (hY_meas : ∀ t : ℝ≥0, Measurable (Y t)) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (T : ℝ≥0) : Measurable (fun ω ↦ runningSupAbs (fun t ↦ Y t ω) T) := by
  refine measurable_of_Iic fun r ↦ ?_
  have heq : {ω | runningSupAbs (fun t ↦ Y t ω) T ≤ r} =
      ⋂ (k : ℕ) (j : ℕ) (_ : j ≤ 2 ^ k), {ω | |Y (dyadicGrid T k j) ω| ≤ r} := by
    ext ω; simp only [mem_iInter]; exact runningSupAbs_le_iff_dyadic (hY_cont ω) T r
  change MeasurableSet {ω | runningSupAbs (fun t ↦ Y t ω) T ≤ r}; rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hY_meas (dyadicGrid T k j)).norm measurable_const

private lemma rpow_le_one_add {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 ≤ x) :
    x ^ β ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · exact ((Real.rpow_le_rpow hx hx1 hβ0.le).trans_eq (Real.one_rpow β)).trans
      (le_add_of_nonneg_right hx)
  · exact ((Real.rpow_le_rpow_of_exponent_le hx1 hβ1.le).trans_eq (Real.rpow_one x)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma linear_gronwall_Icc {u : ℝ≥0 → ℝ} (hu : Continuous u)
    {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 < L) {T : ℝ≥0}
    (hineq : ∀ t : ℝ≥0, t ≤ T → u t ≤ a + b * (t : ℝ) + L * ∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal) :
    ∀ t : ℝ≥0, t ≤ T → u t ≤ (1 + L * (T : ℝ) * Real.exp (L * (T : ℝ))) * (a + b * (T : ℝ)) := by
  let M : ℝ := a + b * (T : ℝ); have hM : 0 ≤ M := by positivity
  let v : ℝ → ℝ := fun s ↦ u s.toNNReal
  have hv_cont : Continuous v := hu.comp continuous_real_toNNReal
  let Y : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, v s
  have hY_deriv : ∀ r : ℝ, HasDerivAt Y (v r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 r)
      hv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hv_cont.continuousAt
  let g : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * Y r
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (Real.exp (-L * r) * (v r - L * Y r)) r := fun r ↦ by
    have h := (((hasDerivAt_id r).const_mul (-L)).exp).fun_mul (hY_deriv r)
    have h' : Real.exp (-L * id r) * (-L * 1) * Y r + Real.exp (-L * id r) * v r =
        Real.exp (-L * r) * (v r - L * Y r) := by dsimp only [id]; ring
    exact h' ▸ h
  have hg_cont : Continuous (fun r : ℝ ↦ Real.exp (-L * r) * (v r - L * Y r)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hv_cont.sub
      (continuous_const.mul (intervalIntegral.continuous_primitive
        (fun x y ↦ hv_cont.intervalIntegrable x y) 0)))
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
    (hg_cont.intervalIntegrable 0 (t : ℝ))
  have hint_le : ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-L * r) * (v r - L * Y r) ≤
      ∫ _ in (0 : ℝ)..(t : ℝ), M := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      (hg_cont.intervalIntegrable 0 (t : ℝ)) intervalIntegrable_const fun r hr ↦ ?_
    have hr_le : r.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr ht))
    have h1 : v r - L * Y r ≤ M := by
      have hstep := hineq r.toNNReal hr_le; rw [Real.coe_toNNReal r hr.1] at hstep
      have := mul_le_mul_of_nonneg_left (hr.2.trans (NNReal.coe_le_coe.mpr ht)) hb; linarith
    have hexp_le1 : Real.exp (-L * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hr.1)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right hexp_le1 hM).trans_eq (one_mul M))
  have hgt : g (t : ℝ) ≤ M * (t : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hint_le
    have hg0 : g 0 = 0 := by simp [g, Y]
    linarith [hftc, hg0, hint_le]
  have hYt : Y (t : ℝ) ≤ M * (T : ℝ) * Real.exp (L * (T : ℝ)) := by
    have h1 : Y (t : ℝ) = Real.exp (L * (t : ℝ)) * g (t : ℝ) := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add,
        show L * (t : ℝ) + -L * (t : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    rw [h1]; calc Real.exp (L * (t : ℝ)) * g (t : ℝ)
        ≤ Real.exp (L * t) * (M * t) := mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
      _ ≤ Real.exp (L * (T : ℝ)) * (M * (T : ℝ)) := mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hL.le))
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hM)
          (mul_nonneg hM t.coe_nonneg) (Real.exp_pos _).le
      _ = M * (T : ℝ) * Real.exp (L * (T : ℝ)) := by ring
  have hfinal := hineq t ht; dsimp only [Y, M] at hYt hfinal
  nlinarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hb]

private lemma pathwise_weakMeanRev_gronwall {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : ℝ) {w H : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    (hH_int : ∀ t : ℝ≥0, IntegrableOn H (Ioc 0 t) nnvolume)
    (hH_bdd : ∀ s : ℝ≥0, |H s| ≤ |μ - α * signedPower β (weakMeanRevPath α β w s)|)
    (T : ℝ≥0) :
    runningSupAbs (weakMeanRevPath α β w) T ≤
      (1 + 2 * α * (T : ℝ) * Real.exp (2 * α * (T : ℝ))) *
        (runningSupAbs (fun t ↦ w t - ∫ s in Ioc 0 (min t T), H s ∂nnvolume) T +
          (|μ| + 2 * α) * (T : ℝ)) := by
  let x : ℝ≥0 → ℝ := weakMeanRevPath α β w
  let wh : ℝ≥0 → ℝ := fun t ↦ w t - ∫ s in Ioc 0 (min t T), H s ∂nnvolume
  have hsde := solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 hw
  have hwh_cont : Continuous wh := hw.sub ((continuous_integral_Ioc_of_forall_integrable
    hH_int).comp (continuous_id.min continuous_const))
  refine csSup_le ⟨|x 0|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t₀, ht₀, rfl⟩
  refine linear_gronwall_Icc (u := fun t ↦ |x t|) hsde.continuous.abs
    ((abs_nonneg (wh 0)).trans (abs_le_runningSupAbs hwh_cont zero_le))
    (by positivity) (by positivity) (T := T) (fun t ht ↦ ?_) t₀ ht₀.2
  have heq := hsde.eq_at t
  change x t = 0 + (∫ s in (0 : ℝ)..(t : ℝ), weakMeanRevDrift α β (x s.toNNReal)) +
    (w t - w 0) at heq; rw [hw0, sub_zero, zero_add] at heq
  have hH_on : IntegrableOn (fun s : ℝ ↦ H s.toNNReal) (Ioc 0 (t : ℝ)) volume := by
    dsimp only [IntegrableOn]; rw [← map_coe_timeMeasure t,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    change Integrable (fun s : ℝ≥0 ↦ H ((s : ℝ).toNNReal)) (timeMeasure t)
    rw [timeMeasure_def, ← nnvolume_def, show (fun s : ℝ≥0 ↦ H ((s : ℝ).toNNReal)) = H from
      funext fun _ ↦ congrArg H Real.toNNReal_coe]; exact hH_int t
  have hH_ii : IntervalIntegrable (fun s : ℝ ↦ H s.toNNReal) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr hH_on
  have hH_real : ∫ s in Ioc 0 (min t T), H s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), H s.toNNReal := by
    have hH_map : AEStronglyMeasurable (fun x : ℝ ↦ H x.toNNReal)
        ((timeMeasure t).map NNReal.toReal) := by
      rw [map_coe_timeMeasure t]; exact hH_on.aestronglyMeasurable
    rw [min_eq_left ht, intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
      integral_map NNReal.isClosedEmbedding_coe.measurableEmbedding.measurable.aemeasurable hH_map]
    simp only [Real.toNNReal_coe]; rw [timeMeasure_def, ← nnvolume_def]
  have hb_ii : IntervalIntegrable (fun s : ℝ ↦ weakMeanRevDrift α β (x s.toNNReal))
      volume 0 (t : ℝ) := ((continuous_weakMeanRevDrift α hβ0).comp
    (hsde.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
  have hxt_decomp : x t = wh t +
      ∫ s in (0 : ℝ)..(t : ℝ), (weakMeanRevDrift α β (x s.toNNReal) + H s.toNNReal) := by
    dsimp only [wh]; rw [intervalIntegral.integral_add hb_ii hH_ii, ← hH_real]; linarith
  have hnorm_int :
      |∫ s in (0 : ℝ)..(t : ℝ), (weakMeanRevDrift α β (x s.toNNReal) + H s.toNNReal)| ≤
      (|μ| + 2 * α) * (t : ℝ) + 2 * α * ∫ s in (0 : ℝ)..(t : ℝ), |x s.toNNReal| := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans ?_
    have habs_ii : IntervalIntegrable (fun s : ℝ ↦ 2 * α * |x s.toNNReal|) volume 0 (t : ℝ) :=
      ((hsde.continuous.abs.comp continuous_real_toNNReal).intervalIntegrable 0 _).const_mul _
    calc ∫ s in (0 : ℝ)..(t : ℝ), ‖weakMeanRevDrift α β (x s.toNNReal) + H s.toNNReal‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ), ((|μ| + 2 * α) + 2 * α * |x s.toNNReal|) := by
          refine intervalIntegral.integral_mono_on t.coe_nonneg (hb_ii.add hH_ii).norm
            (intervalIntegrable_const.add habs_ii) fun s _ ↦ ?_
          rw [Real.norm_eq_abs]; let r := s.toNNReal
          have hb_abs : |weakMeanRevDrift α β (x r)| ≤ α * (1 + |x r|) := by
            rw [weakMeanRevDrift_def, abs_mul, abs_neg, abs_of_pos hα, abs_signedPower hβ0]
            exact mul_le_mul_of_nonneg_left (rpow_le_one_add hβ0 hβ1 (abs_nonneg _)) hα.le
          have hH_abs : |H r| ≤ |μ| + α * (1 + |x r|) := by
            refine (hH_bdd r).trans ((abs_sub _ _).trans ?_)
            rw [abs_mul, abs_of_pos hα, abs_signedPower hβ0]
            gcongr; exact rpow_le_one_add hβ0 hβ1 (abs_nonneg _)
          linarith [abs_add_le (weakMeanRevDrift α β (x r)) (H r)]
      _ = (|μ| + 2 * α) * (t : ℝ) + 2 * α * ∫ s in (0 : ℝ)..(t : ℝ), |x s.toNNReal| := by
          rw [intervalIntegral.integral_add intervalIntegrable_const habs_ii,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (t : ℝ),
            intervalIntegral.integral_const_mul]
  have hwh_le := abs_le_runningSupAbs hwh_cont ht
  have habs_x : |x t| ≤ |wh t| +
      |∫ s in (0 : ℝ)..(t : ℝ), (weakMeanRevDrift α β (x s.toNNReal) + H s.toNNReal)| :=
    hxt_decomp ▸ abs_add_le _ _
  linarith

end BenesHelpers

/-! ### True Martingale Property of $Z^T$ and Girsanov's Theorem (4.1)–(4.3) -/

/-- By Beneš's criterion, $Z_{\cdot \wedge T}^T$ is a martingale with unit expectation at $T$. -/
theorem martingale_radonNikodymDensity (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : ℝ) (T : ℝ≥0) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
    Martingale (fun t ↦ radonNikodymDensity hB θ (min t T)) ℱ P ∧
      ∫ ω, radonNikodymDensity hB θ T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ; let X := weakMeanRevFactor α β B
  have hX_adap : StronglyAdapted ℱ X := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ :=
    locallyBrownianIntegrable_marketPriceOfRisk hβ0 μ hX_adap hX_cont
  have hnegθ_loc : LocallyBrownianIntegrable ℱ P (-θ) := hθ_loc.neg
  have hint_eq_one : ∫ ω, hB.stochasticExp (-θ) T ω ∂P = 1 := by
    refine le_antisymm (hB.integral_stochasticExp_le_one (.of_forall hcB) hnegθ_loc T) ?_
    let H : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (-θ s ω))
    have hH_pred (n : ℕ) : IsStronglyPredictable ℱ (H n) :=
      (measurable_const.sup (measurable_const.inf
        hnegθ_loc.isStronglyPredictable.measurable)).stronglyMeasurable
    have hH_bdd (n : ℕ) (s : ℝ≥0) (ω : Ω) : |H n s ω| ≤ (n : ℝ) :=
      abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
    have hH_abs_θ (n : ℕ) (s : ℝ≥0) (ω : Ω) : |H n s ω| ≤ |θ s ω| := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; have hθ0 := abs_nonneg (θ s ω)
      refine abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) ?_), max_le (by linarith) ?_⟩
      · simpa [abs_neg] using neg_abs_le (-θ s ω)
      · exact (min_le_right _ _).trans (by simpa [abs_neg] using le_abs_self (-θ s ω))
    have hH_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (H n) :=
      ⟨hH_pred n, .of_forall fun _ U ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
        exact MemLp.of_bound (((hH_pred n).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (n : ℝ) (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hH_bdd n _ _)⟩
    let Qn (n : ℕ) : Measure Ω := girsanovMeasure P (hB.stochasticExp (H n)) T
    let Wn (n : ℕ) : ℝ≥0 → Ω → ℝ := girsanovDrift B (H n) T
    have hGir (n : ℕ) := hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      (.of_forall hcB) (hH_loc n) (T := T) (K := (n : ℝ)) (fun s _ ω ↦ hH_bdd n s ω)
    have hQn_prob (n : ℕ) := (hGir n).1; have hQn_P (n : ℕ) := (hGir n).2.1
    have hWn_pre (n : ℕ) := (hGir n).2.2.2.1
    let SX : Ω → ℝ := fun ω ↦ runningSupAbs (fun t ↦ X t ω) T
    have hSX_meas : Measurable SX :=
      measurable_runningSupAbs (fun t ↦ ((hX_adap t).mono (ℱ.le t)).measurable) hX_cont T
    let R (n : ℕ) : ℝ := ((n : ℝ) - |μ| - α) / α; let E (n : ℕ) : Set Ω := {ω | SX ω ≤ R n}
    have hE_meas (n : ℕ) : MeasurableSet (E n) := measurableSet_le hSX_meas measurable_const
    have hZ_agree (n : ℕ) :
        ∀ᵐ ω ∂P, ω ∈ E n → hB.stochasticExp (-θ) T ω = hB.stochasticExp (H n) T ω := by
      filter_upwards
        [(hB.localItoIntegral_sub_indist (.of_forall hcB) hnegθ_loc (hH_loc n)).ae_eq_eval T,
         hB.localItoIntegral_eq_zero_on_event_ae (.of_forall hcB) (hnegθ_loc.sub (hH_loc n)) T]
        with ω hsub hzero hωE
      have hH_eq (s : ℝ≥0) (hs : s ∈ Ioc 0 T) : H n s ω = -θ s ω := by
        have hXs : |X s ω| ≤ R n := (abs_le_runningSupAbs (hX_cont ω) hs.2).trans hωE
        have hθs : |-θ s ω| ≤ (n : ℝ) := by
          rw [abs_neg]; have h1 : |θ s ω| ≤ |μ| + α * (1 + |X s ω|) := by
            dsimp only [θ]; rw [marketPriceOfRisk_def]; refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos hα, abs_signedPower hβ0]
            gcongr; exact rpow_le_one_add hβ0 hβ1 (abs_nonneg _)
          have := mul_le_mul_of_nonneg_left hXs hα.le
          have hdiv : α * R n = (n : ℝ) - |μ| - α := mul_div_cancel₀ _ hα.ne'; linarith
        have hbounds := abs_le.mp hθs
        dsimp only [H]; rw [min_eq_right hbounds.2, max_eq_right hbounds.1]
      have hito_eq : hB.localItoIntegral (-θ) T ω = hB.localItoIntegral (H n) T ω := by
        have hz := hzero fun s hs ↦ by simp [Pi.sub_apply, hH_eq s hs]
        dsimp only [Pi.sub_apply] at hsub; linarith
      have hqv_eq : itoQuadVar (-θ) T ω = itoQuadVar (H n) T ω := by
        rw [itoQuadVar_apply, itoQuadVar_apply]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hH_eq s hs]
      rw [hB.stochasticExp_apply, hB.stochasticExp_apply, hito_eq, hqv_eq]
    have hZ_int := (hB.supermartingale_stochasticExp (.of_forall hcB) hnegθ_loc).integrable T
    have hQn_E_le (n : ℕ) : (Qn n (E n)).toReal ≤ ∫ ω, hB.stochasticExp (-θ) T ω ∂P := by
      have hZn_int := (hB.supermartingale_stochasticExp (.of_forall hcB) (hH_loc n)).integrable T
      have hset : ∫ ω in E n, hB.stochasticExp (H n) T ω ∂P = (Qn n (E n)).toReal := by
        have h1 := setIntegral_girsanovMeasure_eq hZn_int.aestronglyMeasurable.aemeasurable
          (.of_forall fun ω ↦ hB.stochasticExp_nonneg (H n) T ω) (hE_meas n) (fun _ : Ω ↦ (1 : ℝ))
        simpa [Qn, smul_eq_mul, mul_one, setIntegral_const, Measure.real_def] using h1.symm
      rw [← hset]; exact (setIntegral_congr_ae (hE_meas n)
        ((hZ_agree n).mono fun ω hω hm ↦ (hω hm).symm)).trans_le
        (setIntegral_le_integral hZ_int (.of_forall fun ω ↦ hB.stochasticExp_nonneg _ _ _))
    let C₁ : ℝ := 1 + 2 * α * (T : ℝ) * Real.exp (2 * α * (T : ℝ))
    have hC₁_pos : 0 < C₁ := by positivity
    let A₀ : ℝ := (|μ| + 2 * α) * (T : ℝ)
    have hEc_lim : Tendsto (fun n ↦ (Qn n (E n)ᶜ).toReal) atTop (𝓝 0) := by
      have hWn_cont (n : ℕ) := hQn_P n (ae_continuous_girsanovDrift (.of_forall hcB) (hH_loc n) T)
      have h1_bi (n : ℕ) : BrownianIntegrable ℱ (Qn n) (1 : ℝ≥0 → Ω → ℝ) :=
        (brownianIntegrable_const_iff (P := Qn n)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
      have hWn_eq (n : ℕ) : Wn n ≡ᵐ[Qn n] (hWn_pre n).itoIntegral 1 :=
        ((hWn_pre n).localItoIntegral_one_indist (hWn_cont n)).symm.trans
          ((hWn_pre n).localItoIntegral_eq_itoIntegral_indist (hWn_cont n) (h1_bi n))
      have hsup_memLp (n : ℕ) : MemLp (fun ω ↦ runningSupAbs (fun t ↦ Wn n t ω) T) 2 (Qn n) := by
        refine ((hWn_pre n).memLp_sSup_abs_itoIntegral (hWn_cont n) (h1_bi n) T).ae_eq ?_
        filter_upwards [hWn_eq n] with ω hω; dsimp only [runningSupAbs]; simp_rw [hω]
      have hWn_int_sq (n : ℕ) :
          ∫ ω, (runningSupAbs (fun t ↦ Wn n t ω) T) ^ 2 ∂(Qn n) ≤ 4 * (T : ℝ) := by
        have hsup_eq : (fun ω ↦ (runningSupAbs (fun t ↦ Wn n t ω) T) ^ 2) =ᵐ[Qn n]
            fun ω ↦ (sSup ((fun t ↦ |(hWn_pre n).itoIntegral 1 t ω|) '' Icc 0 T)) ^ 2 := by
          filter_upwards [hWn_eq n] with ω hω; dsimp only [runningSupAbs]; simp_rw [hω]
        rw [integral_congr_ae hsup_eq]
        refine ((hWn_pre n).integral_sq_sSup_abs_itoIntegral_le
          (hWn_cont n) (h1_bi n) T).trans_eq ?_
        simp only [Pi.one_apply, one_pow]
        rw [integral_const, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
          ENNReal.toReal_mul, timeMeasure_univ, ENNReal.coe_toReal, measure_univ,
          ENNReal.toReal_one, mul_one, smul_eq_mul, mul_one, mul_comm]
      have hR_tend : Tendsto (fun n : ℕ ↦ R n / C₁ - A₀) atTop atTop := by
        simpa only [R, sub_eq_add_neg, add_assoc] using
          tendsto_atTop_add_const_right atTop (-A₀) (Tendsto.atTop_div_const hC₁_pos
            (Tendsto.atTop_div_const hα (tendsto_atTop_add_const_right atTop (-|μ| - α)
              tendsto_natCast_atTop_atTop)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hR_tend.eventually (eventually_gt_atTop 1))
      refine squeeze_zero' (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) ((tendsto_const_nhds (x := 4 * (T : ℝ))).div_atTop
          ((tendsto_pow_atTop two_ne_zero).comp hR_tend))
      have hae_gronwall : ∀ᵐ ω ∂(Qn n), SX ω ≤ C₁ * (runningSupAbs (fun t ↦ Wn n t ω) T + A₀) := by
        filter_upwards [hQn_P n hB.eval_zero_ae_eq_zero, hQn_P n (hH_loc n).ae_integrableOn]
          with ω hB0 hHint
        dsimp only [SX, C₁, A₀, Wn]; simp_rw [girsanovDrift_apply]
        exact pathwise_weakMeanRev_gronwall hα hβ0 hβ1 μ (hcB ω) hB0 hHint
          (fun s ↦ hH_abs_θ n s ω) T
      have hset_le : ∫ ω in (E n)ᶜ, (R n / C₁ - A₀) ^ 2 ∂(Qn n) ≤
          ∫ ω in (E n)ᶜ, (runningSupAbs (fun t ↦ Wn n t ω) T) ^ 2 ∂(Qn n) := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _))
          (hsup_memLp n).integrable_sq.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hae_gronwall, ae_restrict_mem (hE_meas n).compl]
          with ω hgr hnotE
        have hgt : R n < SX ω := lt_of_not_ge hnotE
        have h1 : R n / C₁ - A₀ < runningSupAbs (fun t ↦ Wn n t ω) T := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hC₁_pos]; linarith
        exact pow_le_pow_left₀ (by linarith [hN n hn]) h1.le 2
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hset_le
      exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans (hN n hn)))).mpr
        (hset_le.trans ((setIntegral_le_integral (hsup_memLp n).integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)).trans (hWn_int_sq n)))
    have hE_lim : Tendsto (fun n ↦ (Qn n (E n)).toReal) atTop (𝓝 1) := by
      have hcomp (n : ℕ) : (Qn n (E n)).toReal = 1 - (Qn n (E n)ᶜ).toReal := by
        have hreal := congrArg ENNReal.toReal (prob_add_prob_compl (μ := Qn n) (hE_meas n))
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at hreal; linarith
      simp_rw [hcomp]; simpa using tendsto_const_nhds.sub hEc_lim
    exact le_of_tendsto_of_tendsto hE_lim tendsto_const_nhds (.of_forall hQn_E_le)
  exact ⟨(hB.martingale_stochasticExp_min_iff_integral_eq_one (.of_forall hcB) hnegθ_loc T).mpr
    hint_eq_one, hint_eq_one⟩

/-- Under $Q^T$, $\widehat{B}^T$ is a continuous filtered Brownian motion and $S = \widehat{B}^T$
on $[0, T]$ (4.2)–(4.3). -/
theorem girsanov_riskyPrice_isBrownian (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : ℝ) (T : ℝ≥0) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
    let Q := girsanovMeasureQ hB θ T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovBrownian B θ T) Q ∧
      IsBrownianReal (girsanovBrownian B θ T) Q ∧
      ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, t ≤ T →
        riskyPrice μ (weakMeanRevFactor α β B) t ω = girsanovBrownian B θ T t ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ Q; let X := weakMeanRevFactor α β B
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ := locallyBrownianIntegrable_marketPriceOfRisk
    hβ0 μ (stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1)
    (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  have hmart := (martingale_radonNikodymDensity hB hcB hα hβ0 hβ1 μ T).1
  obtain ⟨hQ_prob, hQP, hPQ, hBhat_pre⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift (.of_forall hcB) hθ_loc.neg hmart
  have hS_ito := isItoProcess_riskyPrice hB hcB hα hβ0 hβ1 μ
  refine ⟨hQ_prob, hQP, hPQ, hBhat_pre,
    hB.isBrownianReal_girsanovDrift (.of_forall hcB) hθ_loc.neg hmart, hQP ?_⟩
  filter_upwards [hS_ito.eq_indist, hB.eval_zero_ae_eq_zero,
    hB.localItoIntegral_one_indist (.of_forall hcB), hθ_loc.ae_integrableOn]
    with ω hSω hB0 h1ω _ t ht
  have hS0 : riskyPrice μ X 0 ω = 0 := riskyPrice_zero μ (weakMeanRevFactor_zero hα hβ0 hβ1 hcB ω)
  have h1t : hB.localItoIntegral 1 t ω = B t ω := by have := h1ω t; simpa [hB0] using this
  have hneg_int : ∫ s in Ioc 0 (min t T), (-θ) s ω ∂nnvolume =
      -(∫ s in Ioc 0 t, θ s ω ∂nnvolume) := by rw [min_eq_left ht, ← integral_neg]; rfl
  have hSt := hSω t; rw [hS0, zero_add, h1t] at hSt
  rw [girsanovBrownian_def, girsanovDrift_apply, hneg_int, sub_neg_eq_add, hSt]; ring

/-! ### Private Helpers for Girsanov Itô-Integral Transformation and Moment Bounds -/

section DualityHelpers

private lemma simpleGains_girsanovBrownian_sub {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ_mono : MonotoneOn τ (Set.Iic n)) (B θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hθ_int : IntegrableOn (fun s ↦ θ s ω) (Ioc 0 T) nnvolume) :
    simpleGains τ n a (girsanovBrownian B θ T) T ω - simpleGains τ n a B T ω =
      ∫ s in Ioc 0 T, simpleHolding τ n a s ω * θ s ω ∂nnvolume := by
  rw [simpleGains_def, simpleGains_def, ← Finset.sum_sub_distrib]; simp only [simpleHolding_def]
  have hsum_fn : (fun s : ℝ≥0 ↦ (∑ j ∈ range n,
      (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) s) * θ s ω) =
      fun s : ℝ≥0 ↦ ∑ j ∈ range n,
        (Ioc (τ j) (τ (j + 1))).indicator (fun r ↦ a j ω * θ r ω) s := by
    ext s; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
  have hint_sum : ∀ k, IntegrableOn (fun s ↦ ∑ j ∈ range k,
      (Ioc (τ j) (τ (j + 1))).indicator (fun r ↦ a j ω * θ r ω) s) (Ioc 0 T) nnvolume :=
    Nat.rec (by simp) fun j ihj ↦ by
      simp_rw [Finset.sum_range_succ]
      exact ihj.add ((hθ_int.const_mul (a j ω)).indicator measurableSet_Ioc)
  have hsum_int : ∀ k, (∫ s in Ioc 0 T, ∑ j ∈ range k,
      (Ioc (τ j) (τ (j + 1))).indicator (fun r ↦ a j ω * θ r ω) s ∂nnvolume) =
      ∑ j ∈ range k, ∫ s in Ioc 0 T,
        (Ioc (τ j) (τ (j + 1))).indicator (fun r ↦ a j ω * θ r ω) s ∂nnvolume :=
    Nat.rec (by simp) fun m ih ↦ by
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (hint_sum m) ((hθ_int.const_mul (a m ω)).indicator measurableSet_Ioc), ih]
  rw [hsum_fn, hsum_int n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmin_le : min (τ j) T ≤ min (τ (j + 1)) T := min_le_min_right T
    (hτ_mono (mem_Iic.mpr (mem_range.mp hj).le)
      (mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj))) (Nat.le_succ j))
  have hdiff_int : (∫ s in Ioc 0 (min (τ (j + 1)) T), θ s ω ∂nnvolume) -
      ∫ s in Ioc 0 (min (τ j) T), θ s ω ∂nnvolume =
      ∫ s in Ioc (min (τ j) T) (min (τ (j + 1)) T), θ s ω ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hmin_le, setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hθ_int.mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
      (hθ_int.mono_set (Ioc_subset_Ioc zero_le (min_le_right _ _))), add_sub_cancel_left]
  have hset_eq : Ioc 0 T ∩ Ioc (τ j) (τ (j + 1)) = Ioc (min (τ j) T) (min (τ (j + 1)) T) := by
    ext s; simp only [mem_inter_iff, Set.mem_Ioc, min_lt_iff, le_min_iff]
    exact ⟨fun ⟨⟨_, hsT⟩, hs1, hs2⟩ ↦ ⟨Or.inl hs1, hs2, hsT⟩, fun ⟨h1, hs2, hsT⟩ ↦
      h1.elim (fun hs1 ↦ ⟨⟨lt_of_le_of_lt zero_le hs1, hsT⟩, hs1, hs2⟩)
        (fun h ↦ absurd h (not_lt_of_ge hsT))⟩
  rw [girsanovBrownian_def, girsanovDrift_apply, girsanovDrift_apply,
    min_eq_left (min_le_right _ _), min_eq_left (min_le_right _ _), ← mul_sub,
    show (B (min (τ (j + 1)) T) ω - ∫ s in Ioc 0 (min (τ (j + 1)) T), (-θ) s ω ∂nnvolume) -
        (B (min (τ j) T) ω - ∫ s in Ioc 0 (min (τ j) T), (-θ) s ω ∂nnvolume) -
        (B (min (τ (j + 1)) T) ω - B (min (τ j) T) ω) =
      (∫ s in Ioc 0 (min (τ (j + 1)) T), θ s ω ∂nnvolume) -
        ∫ s in Ioc 0 (min (τ j) T), θ s ω ∂nnvolume by simp only [Pi.neg_apply, integral_neg]; ring,
    hdiff_int, ← integral_const_mul, ← integral_indicator measurableSet_Ioc, ← hset_eq,
    ← Set.indicator_indicator, integral_indicator measurableSet_Ioc]

private lemma integrableOn_mul_of_bdd {f g : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ s, |f s| ≤ M)
    (hg_int : IntegrableOn g (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s ↦ f s * g s) (Ioc 0 T) nnvolume := by
  refine (hg_int.norm.const_mul M).mono'
    (hf_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf_bdd s) (abs_nonneg (g s))

private lemma itoIntegral_girsanovBrownian_of_bdd
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {θ : ℝ≥0 → Ω → ℝ} (hθ_loc : LocallyBrownianIntegrable ℱ P θ)
    {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hBhat : IsFilteredPreBrownianReal ℱ (girsanovBrownian B θ T) Q)
    (hcBhat : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovBrownian B θ T t ω))
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G) {K : ℝ} (hK0 : 0 ≤ K)
    (hGb : ∀ s ω, |G s ω| ≤ K) :
    ∀ᵐ ω ∂Q, hBhat.itoIntegral G T ω =
      (∫ s in Ioc 0 T, G s ω * θ s ω ∂nnvolume) + hB.itoIntegral G T ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ : Measure Ω := P + Q
  obtain ⟨n, τ, a, _, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := μ) hG_pred hK0 hGb
  let Gm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ m) (n m) (a m)
  have hGm_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |Gm m s ω| ≤ K := by
    by_cases hex : ∃ j ∈ range (n m), s ∈ Ioc (τ m j) (τ m (j + 1))
    · obtain ⟨j, hj, hsj⟩ := hex; dsimp only [Gm]
      rw [simpleHolding_of_mem_Ioc (hτ_mono m) (mem_range.mp hj) hsj ω]
      exact ha_bdd m j (mem_range.mp hj) ω
    · rw [show Gm m s ω = 0 by
            dsimp only [Gm]; rw [simpleHolding_def]
            exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _,
        abs_zero]; exact hK0
  have ha_memLp (m j : ℕ) (hj : j < n m) (R : Measure Ω) [IsProbabilityMeasure R] :
      MemLp (a m j) 2 R :=
    MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
  have hGm_bi (R : Measure Ω) [IsProbabilityMeasure R] (m : ℕ) : BrownianIntegrable ℱ R (Gm m) :=
    ⟨isStronglyPredictable_simpleHolding (ha_sm m), fun _ ↦ MemLp.of_bound
      ((isStronglyPredictable_simpleHolding (ha_sm m)).mono
        ℱ.predictable_le_prod).aestronglyMeasurable
      K (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGm_bdd m p.1 p.2)⟩
  have hG_bi (R : Measure Ω) [IsProbabilityMeasure R] : BrownianIntegrable ℱ R G :=
    ⟨hG_pred, fun _ ↦ MemLp.of_bound (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb p.1 p.2)⟩
  have hdiff_Gm (R : Measure Ω) [IsProbabilityMeasure R] (m : ℕ) :
      BrownianIntegrable ℱ R (fun t ω ↦ Gm m t ω - G t ω) :=
    ⟨(hGm_bi R m).isStronglyPredictable.sub hG_pred,
      fun u ↦ ((hGm_bi R m).memLp u).sub ((hG_bi R).memLp u)⟩
  have herr_P : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ Gm m p.1 p.2 - G p.1 p.2) 2 ((timeMeasure T).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T) (fun _ ↦ bot_le) fun m ↦
      eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))
  have herr_Q : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ Gm m p.1 p.2 - G p.1 p.2) 2 ((timeMeasure T).prod Q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T) (fun _ ↦ bot_le) fun m ↦
      eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))
  have hP_meas :
      TendstoInMeasure P (fun m ↦ hB.itoIntegral (Gm m) T) atTop (hB.itoIntegral G T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero <| herr_P.congr fun m ↦ by
      have h1 := hB.eLpNorm_itoIntegral_eq (.of_forall hcB) (hdiff_Gm P m) T
      rw [show eLpNorm (fun p : ℝ≥0 × Ω ↦ Gm m p.1 p.2 - G p.1 p.2) 2 ((timeMeasure T).prod P) =
        eLpNorm (hB.itoIntegral (fun t ω ↦ Gm m t ω - G t ω) T) 2 P from h1.symm]
      exact eLpNorm_congr_ae
        (((hB.itoIntegral_sub_indist (.of_forall hcB) (hGm_bi P m) (hG_bi P))).ae_eq_eval T)
  obtain ⟨φ₁, hφ₁, hP_ae⟩ := hP_meas.exists_seq_tendsto_ae
  have hQ_meas : TendstoInMeasure Q (fun k ↦ hBhat.itoIntegral (Gm (φ₁ k)) T) atTop
      (hBhat.itoIntegral G T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero <|
      (herr_Q.comp hφ₁.tendsto_atTop).congr fun k ↦ by
        have h1 := hBhat.eLpNorm_itoIntegral_eq hcBhat (hdiff_Gm Q (φ₁ k)) T
        dsimp only [Function.comp_apply]
        rw [show eLpNorm (fun p : ℝ≥0 × Ω ↦ Gm (φ₁ k) p.1 p.2 - G p.1 p.2) 2
          ((timeMeasure T).prod Q) =
          eLpNorm (hBhat.itoIntegral (fun t ω ↦ Gm (φ₁ k) t ω - G t ω) T) 2 Q from h1.symm]
        exact eLpNorm_congr_ae
          (((hBhat.itoIntegral_sub_indist hcBhat (hGm_bi Q (φ₁ k)) (hG_bi Q))).ae_eq_eval T)
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := hQ_meas.exists_seq_tendsto_ae
  let ψ₁ := φ₁ ∘ φ₂; have hψ₁ : StrictMono ψ₁ := hφ₁.comp hφ₂
  let sqDiff (k : ℕ) (ω : Ω) : ℝ := ∫ s in Ioc 0 T, (Gm (ψ₁ k) s ω - G s ω) ^ 2 ∂nnvolume
  have hsqDiff_meas (k : ℕ) : AEStronglyMeasurable (sqDiff k) Q :=
    (((hGm_bi Q (ψ₁ k)).memLp T).sub ((hG_bi Q).memLp T)).integrable_sq.integral_prod_right
      |>.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
        dsimp only [sqDiff, Function.uncurry, Pi.sub_apply]
        rw [NNReal.comap_volume_restrict_Ioc T, nnvolume_def])
  have hint_sq (k : ℕ) (ω : Ω) :
      IntegrableOn (fun s ↦ (Gm (ψ₁ k) s ω - G s ω) ^ 2) (Ioc 0 T) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (((((hGm_bi Q (ψ₁ k)).isStronglyPredictable.sub hG_pred).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.pow 2) ((2 * K) ^ 2)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |Gm (ψ₁ k) s ω - G s ω| ≤ 2 * K := by
          linarith [abs_sub (Gm (ψ₁ k) s ω) (G s ω), hGm_bdd (ψ₁ k) s ω, hGb s ω]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hsqDiff_lim : TendstoInMeasure Q sqDiff atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have hrew (k : ℕ) : eLpNorm (sqDiff k - 0) 1 Q =
        (eLpNorm (Function.uncurry (Gm (ψ₁ k)) - Function.uncurry G) 2
          ((timeMeasure T).prod Q)) ^ (2 : ℝ) := by
      simp only [sub_zero]; rw [eLpNorm_one_eq_lintegral_eNorm (hsqDiff_meas k), timeMeasure_def,
        ← NNReal.comap_volume_restrict_Ioc T, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
          ENNReal.ofNat_ne_top
          (((hGm_bi Q (ψ₁ k)).memLp T).sub ((hG_bi Q).memLp T)).aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num,
        ENNReal.rpow_one, lintegral_prod_symm _ ((((hGm_bi Q (ψ₁ k)).memLp T).sub
          ((hG_bi Q).memLp T)).aestronglyMeasurable.eNorm.pow_const 2)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (hint_sq k ω) (.of_forall fun _ ↦ sq_nonneg _),
        NNReal.comap_volume_restrict_Ioc T, nnvolume_def]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      rfl
    simp_rw [hrew]; have hlim := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp
      (herr_Q.comp hψ₁.tendsto_atTop)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hlim
  obtain ⟨φ₃, hφ₃, hsq_ae⟩ := hsqDiff_lim.exists_seq_tendsto_ae
  let ψ := ψ₁ ∘ φ₃
  filter_upwards [hQP hP_ae, hQ_ae, hsq_ae, hQP hθ_loc.ae_integrableOn,
    hQP hθ_loc.ae_integrableOn_sq,
    hQP (ae_all_iff.mpr fun k ↦ (hB.itoIntegral_simpleHolding_indist (.of_forall hcB)
      (hτ_mono (ψ k)) (ha_sm (ψ k)) (fun j hj ↦ ha_memLp (ψ k) j hj P)).ae_eq_eval T),
    ae_all_iff.mpr fun k ↦ (hBhat.itoIntegral_simpleHolding_indist hcBhat
      (hτ_mono (ψ k)) (ha_sm (ψ k)) (fun j hj ↦ ha_memLp (ψ k) j hj Q)).ae_eq_eval T]
    with ω hPω hQω hsqω hθ1 hθ2 hsgP hsgQ
  have hP_lim := hPω.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hQ_lim := hQω.comp hφ₃.tendsto_atTop
  have hdrift_lim : Tendsto (fun k ↦ ∫ s in Ioc 0 T, Gm (ψ k) s ω * θ s ω ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 T, G s ω * θ s ω ∂nnvolume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let Mθ : ℝ := Real.sqrt (∫ s in Ioc 0 T, (θ s ω) ^ 2 ∂nnvolume)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_mul] using ((Real.continuous_sqrt.tendsto 0).comp hsqω).mul_const Mθ)
    have hGm_int : IntegrableOn (fun s ↦ Gm (ψ k) s ω * θ s ω) (Ioc 0 T) nnvolume :=
      integrableOn_mul_of_bdd (T := T) (((hGm_bi Q (ψ k)).isStronglyPredictable.mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const))
        (fun s ↦ hGm_bdd (ψ k) s ω) (hθ1 T)
    have hG_int : IntegrableOn (fun s ↦ G s ω * θ s ω) (Ioc 0 T) nnvolume :=
      integrableOn_mul_of_bdd (T := T) ((hG_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)) (fun s ↦ hGb s ω) (hθ1 T)
    rw [Real.norm_eq_abs, ← integral_sub hGm_int hG_int]
    have hdiff_int : IntegrableOn (fun s ↦ |Gm (ψ k) s ω - G s ω| * |θ s ω|) (Ioc 0 T) nnvolume :=
      (hGm_int.sub hG_int).norm.congr (.of_forall fun s ↦ by
        dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← sub_mul, abs_mul])
    have hcs : ∫ s in Ioc 0 T, |Gm (ψ k) s ω - G s ω| * |θ s ω| ∂nnvolume ≤
        Real.sqrt (sqDiff (φ₃ k) ω) * Mθ := by
      have hsq_nn : 0 ≤ sqDiff (φ₃ k) ω := integral_nonneg fun _ ↦ sq_nonneg _
      have hθ_nn : 0 ≤ ∫ s in Ioc 0 T, (θ s ω) ^ 2 ∂nnvolume := integral_nonneg fun _ ↦ sq_nonneg _
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))).mp ?_
      have hsq_eq : ENNReal.ofReal (sqDiff (φ₃ k) ω) =
          ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((Gm (ψ k) s ω - G s ω) ^ 2) ∂nnvolume :=
        ofReal_integral_eq_lintegral_ofReal (hint_sq (φ₃ k) ω) (.of_forall fun _ ↦ sq_nonneg _)
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_int
            (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow _, Real.sqrt_eq_rpow _,
          ← ENNReal.ofReal_rpow_of_nonneg hsq_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_rpow_of_nonneg hθ_nn (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq_eq,
          ofReal_integral_eq_lintegral_ofReal (hθ2 T) (.of_forall fun _ ↦ sq_nonneg _)]
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (nnvolume.restrict (Ioc 0 T))
        Real.HolderConjugate.two_two
        ((((hGm_bi Q (ψ k)).isStronglyPredictable.sub hG_pred).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).norm.aestronglyMeasurable.eNorm
        ((hθ_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).norm.aestronglyMeasurable.eNorm
      have hrew_l :
          (∫⁻ s in Ioc 0 T, ENNReal.ofReal (|Gm (ψ k) s ω - G s ω| * |θ s ω|) ∂nnvolume) =
          ∫⁻ s in Ioc 0 T, ‖|Gm (ψ k) s ω - G s ω|‖ₑ * ‖|θ s ω|‖ₑ ∂nnvolume :=
        setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs, abs_abs, abs_abs]
      have hrew_sq (u : ℝ≥0 → ℝ) : (∫⁻ s in Ioc 0 T, ‖|u s|‖ₑ ^ (2 : ℝ) ∂nnvolume) =
          ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((u s) ^ 2) ∂nnvolume :=
        setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_abs, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      rw [hrew_l, ← hrew_sq (fun s ↦ Gm (ψ k) s ω - G s ω), ← hrew_sq (fun s ↦ θ s ω)]
      simpa only [ENNReal.toReal_ofNat, Pi.mul_apply, Function.comp_apply, Function.uncurry,
        Pi.sub_apply, id_eq, Real.norm_eq_abs, eNorm_norm] using hhol
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans hcs)
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  have hstep_eq (k : ℕ) : hBhat.itoIntegral (Gm (ψ k)) T ω =
      (∫ s in Ioc 0 T, Gm (ψ k) s ω * θ s ω ∂nnvolume) + hB.itoIntegral (Gm (ψ k)) T ω := by
    rw [hsgQ k, hsgP k, ← simpleGains_girsanovBrownian_sub (hτ_mono (ψ k)) B θ T ω (hθ1 T)]; ring
  exact tendsto_nhds_unique hQ_lim ((hdrift_lim.add hP_lim).congr fun k ↦ (hstep_eq k).symm)

private lemma itoIntegral_girsanovBrownian_of_itoQuadVar_le
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {θ : ℝ≥0 → Ω → ℝ} (hθ_loc : LocallyBrownianIntegrable ℱ P θ)
    {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hBhat : IsFilteredPreBrownianReal ℱ (girsanovBrownian B θ T) Q)
    (hcBhat : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovBrownian B θ T t ω))
    {G : ℝ≥0 → Ω → ℝ} (hG_loc : LocallyBrownianIntegrable ℱ P G)
    {M : ℝ} (hQM : ∀ u : ℝ≥0, ∀ᵐ ω ∂Q, itoQuadVar G u ω ≤ M)
    (hGθ_int : ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ G s ω * θ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂Q, hBhat.itoIntegral G T ω =
      (∫ s in Ioc 0 T, G s ω * θ s ω ∂nnvolume) + hB.itoIntegral G T ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hG_loc_Q : LocallyBrownianIntegrable ℱ Q G :=
    ⟨hG_loc.isStronglyPredictable, hQP hG_loc.ae_memLp⟩
  obtain ⟨hG_bi_P, hGk_pred, hGk_bi_P, hGk_abs, hGk_conv_P⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (P := P) hG_loc (fun u ↦ hPQ (hQM u))
  obtain ⟨hG_bi_Q, _, hGk_bi_Q, _, hGk_conv_Q⟩ :=
    brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (P := Q) hG_loc_Q hQM
  let Gk (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-(k : ℝ)) (min (k : ℝ) (G s ω))
  have hdiff_P (k : ℕ) : BrownianIntegrable ℱ P (fun t ω ↦ Gk k t ω - G t ω) :=
    ⟨(hGk_pred k).sub hG_loc.isStronglyPredictable,
      fun u ↦ ((hGk_bi_P k).memLp u).sub (hG_bi_P.memLp u)⟩
  have hdiff_Q (k : ℕ) : BrownianIntegrable ℱ Q (fun t ω ↦ Gk k t ω - G t ω) :=
    ⟨(hGk_pred k).sub hG_loc.isStronglyPredictable,
      fun u ↦ ((hGk_bi_Q k).memLp u).sub (hG_bi_Q.memLp u)⟩
  have hP_meas :
      TendstoInMeasure P (fun k ↦ hB.itoIntegral (Gk k) T) atTop (hB.itoIntegral G T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero <| (hGk_conv_P T).congr fun k ↦ by
      have h1 := hB.eLpNorm_itoIntegral_eq (.of_forall hcB) (hdiff_P k) T
      rw [show eLpNorm (Function.uncurry ((fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G t ω))) k) -
          Function.uncurry G) 2 ((timeMeasure T).prod P) =
          eLpNorm (hB.itoIntegral (fun t ω ↦ Gk k t ω - G t ω) T) 2 P from h1.symm]
      exact eLpNorm_congr_ae
        (((hB.itoIntegral_sub_indist (.of_forall hcB) (hGk_bi_P k) hG_bi_P)).ae_eq_eval T)
  obtain ⟨φ₁, hφ₁, hP_ae⟩ := hP_meas.exists_seq_tendsto_ae
  have hQ_meas : TendstoInMeasure Q (fun j ↦ hBhat.itoIntegral (Gk (φ₁ j)) T) atTop
      (hBhat.itoIntegral G T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero <|
      ((hGk_conv_Q T).comp hφ₁.tendsto_atTop).congr fun j ↦ by
        have h1 := hBhat.eLpNorm_itoIntegral_eq hcBhat (hdiff_Q (φ₁ j)) T
        dsimp only [Function.comp_apply]
        rw [show eLpNorm (Function.uncurry ((fun k t ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G t ω)))
              (φ₁ j)) - Function.uncurry G) 2 ((timeMeasure T).prod Q) =
            eLpNorm (hBhat.itoIntegral (fun t ω ↦ Gk (φ₁ j) t ω - G t ω) T) 2 Q from h1.symm]
        exact eLpNorm_congr_ae
          (((hBhat.itoIntegral_sub_indist hcBhat (hGk_bi_Q (φ₁ j)) hG_bi_Q)).ae_eq_eval T)
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := hQ_meas.exists_seq_tendsto_ae
  let ψ := φ₁ ∘ φ₂
  filter_upwards [hQP hP_ae, hQ_ae, hGθ_int,
    ae_all_iff.mpr fun j ↦ itoIntegral_girsanovBrownian_of_bdd hB hcB hθ_loc hQP hBhat hcBhat
      (hGk_pred (ψ j)) (Nat.cast_nonneg _) (fun s ω ↦ (hGk_abs (ψ j) s ω).1)]
    with ω hPω hQω hGθω hstep
  have hP_lim := hPω.comp hφ₂.tendsto_atTop
  have hdrift_lim : Tendsto (fun j ↦ ∫ s in Ioc 0 T, Gk (ψ j) s ω * θ s ω ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 T, G s ω * θ s ω ∂nnvolume)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ |G s ω * θ s ω|)
      (fun j ↦ (((hGk_pred (ψ j)).mul hθ_loc.isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable) hGθω.norm
      (fun j ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hGk_abs (ψ j) s ω).2 (abs_nonneg _))
      (.of_forall fun s ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |G s ω|
    have hpt : Tendsto (fun j ↦ Gk (ψ j) s ω) atTop (𝓝 (G s ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hφ₁.comp hφ₂).tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
      have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hj))
      dsimp only [Gk]; rw [min_eq_right hle.2, max_eq_right hle.1]
    exact hpt.mul_const (θ s ω)
  exact tendsto_nhds_unique hQω ((hdrift_lim.add hP_lim).congr fun j ↦ (hstep j).symm)

private lemma integral_gainsProcess_nonpos_of_isAdmissible
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {θ : ℝ≥0 → Ω → ℝ} (hθ_loc : LocallyBrownianIntegrable ℱ P θ)
    {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hBhat : IsFilteredPreBrownianReal ℱ (girsanovBrownian B θ T) Q)
    (hcBhat : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovBrownian B θ T t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : IsAdmissibleStrategy hB θ T H) :
    Integrable (gainsProcess hB θ T H T) Q ∧ ∫ ω, gainsProcess hB θ T H T ω ∂Q ≤ 0 := by
  classical
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Htr := truncateHorizon T H
  have hHtr_P : LocallyBrownianIntegrable ℱ P Htr :=
    hH.1.locallyBrownianIntegrable_truncateHorizon
  have hHtr_Q : LocallyBrownianIntegrable ℱ Q Htr :=
    ⟨hHtr_P.isStronglyPredictable, hQP hHtr_P.ae_memLp⟩
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hHtr_Q
  let HTn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then Htr s ω else 0
  have hHTn_P (n : ℕ) : LocallyBrownianIntegrable ℱ P (HTn n) :=
    hHtr_P.ite_le (hτ_loc.isStoppingTime n)
  have hHTn_Q (n : ℕ) : LocallyBrownianIntegrable ℱ Q (HTn n) :=
    hHtr_Q.ite_le (hτ_loc.isStoppingTime n)
  have hHTn_bi_Q (n : ℕ) : BrownianIntegrable ℱ Q (HTn n) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (P := Q) (hHTn_Q n)
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u)).1
  have hHTn_bi_P (n : ℕ) : BrownianIntegrable ℱ P (HTn n) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (P := P) (hHTn_P n)
      (fun u ↦ hPQ ((hτ_qv n).mono fun ω hω ↦ hω u))).1
  have hHTn_θ_int (n : ℕ) :
      ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ HTn n s ω * θ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hQP hH.1.2.1] with ω hω
    refine hω.norm.mono' ((((hHTn_Q n).isStronglyPredictable.mul hθ_loc.isStronglyPredictable).mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
      |>.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
    dsimp only [HTn, Htr]; rw [truncateHorizon_def, Real.norm_eq_abs]; dsimp only
    split_ifs <;> simp only [zero_mul, abs_zero, Real.norm_eq_abs, abs_mul, le_refl] <;>
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hMn_eq (n : ℕ) : ∀ᵐ ω ∂Q, hBhat.itoIntegral (HTn n) T ω =
      (∫ s in Ioc 0 T, HTn n s ω * θ s ω ∂nnvolume) +
        stoppedProcess (hB.localItoIntegral Htr) (τ n) T ω := by
    filter_upwards [itoIntegral_girsanovBrownian_of_itoQuadVar_le hB hcB hθ_loc hQP hPQ hBhat
        hcBhat (hHTn_P n) (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u) (hHTn_θ_int n),
      hQP ((hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist (.of_forall hcB) hHtr_P
        (hτ_loc.isStoppingTime n) (hHTn_bi_P n)).ae_eq_eval T)] with ω hgir hstop
    rw [hgir, hstop]
  have hMn_int (n : ℕ) : Integrable (hBhat.itoIntegral (HTn n) T) Q :=
    (hBhat.martingale_itoIntegral hcBhat (hHTn_bi_Q n)).integrable T
  have hMn_mean (n : ℕ) : ∫ ω, hBhat.itoIntegral (HTn n) T ω ∂Q = 0 := by
    have h1 := (hBhat.martingale_itoIntegral hcBhat (hHTn_bi_Q n)).setIntegral_eq
      (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [setIntegral_univ] at h1
    rw [← h1, integral_congr_ae (hBhat.itoIntegral_zero_ae_eq hcBhat (hHTn_bi_Q n))]; simp
  obtain ⟨K, hK⟩ := hH.2
  have hMn_ge (n : ℕ) : ∀ᵐ ω ∂Q, -K ≤ hBhat.itoIntegral (HTn n) T ω := by
    filter_upwards [hMn_eq n, hQP hK, hQP hH.1.2.1] with ω hMn hKω hHθ
    have hHT_le {s : ℝ≥0} (hsT : s ≤ T) (hsτ : (s : WithTop ℝ≥0) ≤ τ n ω) :
        HTn n s ω = H s ω := by
      dsimp only [HTn, Htr]; rw [truncateHorizon_def]; dsimp only
      rw [ite_eq_left hsτ, ite_eq_left hsT]
    have hHT_gt {s : ℝ≥0} (hsτ : ¬ (s : WithTop ℝ≥0) ≤ τ n ω) : HTn n s ω = 0 := ite_eq_right hsτ
    have hV_eq : (∫ s in Ioc 0 T, HTn n s ω * θ s ω ∂nnvolume) +
        stoppedProcess (hB.localItoIntegral Htr) (τ n) T ω =
        gainsProcess hB θ T H (if (T : WithTop ℝ≥0) ≤ τ n ω then T else (τ n ω).untopA) ω := by
      by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
      · rw [ite_eq_left hT, stoppedProcess_eq_of_le hT, gainsProcess_def]
        dsimp only; rw [min_self]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [hHT_le hs.2 ((WithTop.coe_le_coe.mpr hs.2).trans hT)]
      · have hlt := lt_of_not_ge hT
        cases hτ : τ n ω with
        | top => exact absurd (hτ ▸ le_top) hT
        | coe u =>
          rw [hτ] at hT; have huT : u ≤ T := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
          have hnot {s : ℝ≥0} (hs : u < s) : ¬ (s : WithTop ℝ≥0) ≤ τ n ω := by
            rw [hτ]; exact not_le_of_gt (WithTop.coe_lt_coe.mpr hs)
          rw [ite_eq_right hT, stoppedProcess_eq_of_ge hlt.le,
            show (τ n ω).untopA = u by rw [hτ]; rfl,
            show ((u : WithTop ℝ≥0)).untopA = u from rfl, gainsProcess_def]
          dsimp only; rw [min_eq_left huT]; congr 1
          have hzero : ∫ s in Ioc u T, HTn n s ω * θ s ω ∂nnvolume = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hHT_gt (hnot hs.1), zero_mul]
          rw [← Ioc_union_Ioc_eq_Ioc zero_le huT, setIntegral_union
              (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              ((hHθ.mono_set (Ioc_subset_Ioc_right huT)).congr_fun
                (fun s hs ↦ by rw [hHT_le (hs.2.trans huT) (hτ ▸ WithTop.coe_le_coe.mpr hs.2)])
                measurableSet_Ioc)
              ((integrableOn_zero (s := Ioc u T) (μ := nnvolume)).congr_fun
                (fun s hs ↦ by rw [hHT_gt (hnot hs.1), zero_mul]) measurableSet_Ioc),
            hzero, add_zero]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [hHT_le (hs.2.trans huT) (hτ ▸ WithTop.coe_le_coe.mpr hs.2)]
    rw [hMn, hV_eq]; by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
    · rw [ite_eq_left hT]; exact hKω T le_rfl
    · have hlt := lt_of_not_ge hT
      cases hτ : τ n ω with
      | top => exact absurd (hτ ▸ le_top) hT
      | coe u =>
        rw [hτ] at hT; rw [ite_eq_right hT, show ((u : WithTop ℝ≥0)).untopA = u from rfl]
        exact hKω u (WithTop.coe_le_coe.mp (hτ ▸ hlt.le))
  have hMn_lim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ hBhat.itoIntegral (HTn n) T ω) atTop
      (𝓝 (gainsProcess hB θ T H T ω)) := by
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hMn_eq, hQP hH.1.2.1] with ω htop hMn _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))] with n hn
    rw [hMn n, stoppedProcess_eq_of_le hn.le, gainsProcess_def]; dsimp only; rw [min_self]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [HTn, Htr]; rw [truncateHorizon_def]; dsimp only
    rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le), ite_eq_left hs.2]
  have hVT_aem : AEStronglyMeasurable (gainsProcess hB θ T H T) Q :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hMn_int n).aestronglyMeasurable) hMn_lim
  have hVT_ge : ∀ᵐ ω ∂Q, 0 ≤ gainsProcess hB θ T H T ω + K := by
    filter_upwards [hQP hK] with ω hKω; linarith [hKω T le_rfl]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (gainsProcess hB θ T H T ω + K) ∂Q ≤ ENNReal.ofReal K := by
    calc ∫⁻ ω, ENNReal.ofReal (gainsProcess hB θ T H T ω + K) ∂Q
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (hBhat.itoIntegral (HTn n) T ω + K)) atTop ∂Q :=
          lintegral_congr_ae (hMn_lim.mono fun ω hω ↦
            ((ENNReal.continuous_ofReal.tendsto _).comp (hω.add tendsto_const_nhds)).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (hBhat.itoIntegral (HTn n) T ω + K) ∂Q) atTop :=
          lintegral_liminf_le' fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            ((hMn_int n).add (integrable_const K)).aemeasurable
      _ = ENNReal.ofReal K := by
          have heq (n : ℕ) :
              ∫⁻ ω, ENNReal.ofReal (hBhat.itoIntegral (HTn n) T ω + K) ∂Q = ENNReal.ofReal K := by
            rw [← ofReal_integral_eq_lintegral_ofReal
                  (f := fun ω ↦ hBhat.itoIntegral (HTn n) T ω + K)
                  ((hMn_int n).add (integrable_const K))
                  ((hMn_ge n).mono fun ω h ↦ by simp only [Pi.zero_apply]; linarith),
                integral_add (hMn_int n) (integrable_const K), hMn_mean n, zero_add,
                integral_const, probReal_univ, smul_eq_mul, one_mul]
          simp_rw [heq]; exact liminf_const _
  have hYK_int : Integrable (fun ω ↦ gainsProcess hB θ T H T ω + K) Q :=
    ⟨hVT_aem.add aestronglyMeasurable_const,
      (hasFiniteIntegral_iff_ofReal hVT_ge).mpr (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(hYK_int.sub (integrable_const K)).congr
    (.of_forall fun ω ↦ add_sub_cancel_right _ _), ?_⟩
  have hle_K : ∫ ω, (gainsProcess hB θ T H T ω + K) ∂Q ≤ K := by
    have hK_nn : 0 ≤ K := by
      have hKQ : ∀ᵐ ω ∂Q, ∀ t ≤ T, -K ≤ gainsProcess hB θ T H t ω := hQP hK
      have h0Q := hQP (hB.localItoIntegral_zero_time_ae_eq (.of_forall hcB) hHtr_P)
      obtain ⟨ω, hω, h0loc⟩ := Filter.Eventually.exists (hKQ.and h0Q)
      have h0 : gainsProcess hB θ T H 0 ω = 0 := by
        rw [gainsProcess_def]; dsimp only
        rw [min_eq_left zero_le, Set.Ioc_eq_empty (by simp), setIntegral_empty, zero_add]
        exact h0loc
      have hK0 := hω 0 zero_le; rw [h0] at hK0; linarith
    rw [← ENNReal.ofReal_le_ofReal_iff hK_nn, ofReal_integral_eq_lintegral_ofReal hYK_int hVT_ge]
    exact hfatou
  rw [integral_add ((hYK_int.sub (integrable_const K)).congr
      (.of_forall fun ω ↦ add_sub_cancel_right _ _)) (integrable_const K),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hle_K
  linarith

private lemma abs_rpow_two_mul_beta_le_quad {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : |x| ^ (2 * β) ≤ t ^ β + t ^ (β - 1) * x ^ 2 := by
  let u : ℝ := |x| / Real.sqrt t; have hu_nn : 0 ≤ u := by positivity
  have hu_bound : u ^ (2 * β) ≤ 1 + u ^ 2 := by
    rcases le_total u 1 with hu1 | hu1
    · exact ((Real.rpow_le_rpow hu_nn hu1 (by positivity)).trans_eq (Real.one_rpow _)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact ((Real.rpow_le_rpow_of_exponent_le hu1 (show 2 * β ≤ (2 : ℝ) by linarith)).trans_eq
        (by norm_num : u ^ (2 : ℝ) = u ^ 2)).trans (le_add_of_nonneg_left zero_le_one)
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul := mul_le_mul_of_nonneg_left hu_bound (Real.rpow_pos_of_pos hsq_pos (2 * β)).le
  rw [← Real.mul_rpow hsq_pos.le hu_nn, mul_div_cancel₀ _ hsq_pos.ne', Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * (2 * β) = β by ring, mul_add, mul_one] at hmul
  have hquad : t ^ β * u ^ 2 = t ^ (β - 1) * x ^ 2 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt ht.le, sq_abs, ← mul_div_assoc, div_eq_mul_inv,
      ← Real.rpow_neg_one t, mul_comm (t ^ β), mul_assoc, ← Real.rpow_add ht, ← sub_eq_add_neg,
      mul_comm]
  rwa [hquad] at hmul

private lemma brownian_abs_rpow_two_mul_beta_moment
    {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W Q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ≥0) :
    Integrable (fun ω ↦ |W t ω| ^ (2 * β)) Q ∧ ∫ ω, |W t ω| ^ (2 * β) ∂Q ≤ 2 * (t : ℝ) ^ β := by
  have : IsProbabilityMeasure Q := (hW.hasLaw_eval 0).isProbabilityMeasure
  have haesm : AEStronglyMeasurable (fun ω ↦ |W t ω| ^ (2 * β)) Q :=
    ((Measurable.mono (hW.adapted t) (ℱ.le t) le_rfl).norm.pow_const (2 * β)).aestronglyMeasurable
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | htpos
  · have hae0 : (fun ω ↦ |W 0 ω| ^ (2 * β)) =ᵐ[Q] 0 := hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by
      simp [h0, Real.zero_rpow (by positivity : (2 * β) ≠ 0)]
    refine ⟨(integrable_zero Ω ℝ Q).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero]; positivity
  · have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr htpos
    have hlaw := hW.hasLaw_eval t
    have hW_mem2 : MemLp (W t) 2 Q := hlaw.memLp (memLp_id_gaussianReal 2)
    have hW_sq_val : ∫ ω, (W t ω) ^ 2 ∂Q = (t : ℝ) := by
      have hvar := hlaw.variance_eq
      rw [variance_id_gaussianReal, variance_eq_sub hW_mem2, hlaw.integral_eq,
        integral_id_gaussianReal] at hvar
      simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] using hvar
    have hdom_int : Integrable (fun ω ↦ (t : ℝ) ^ β + (t : ℝ) ^ (β - 1) * (W t ω) ^ 2) Q :=
      (integrable_const _).add (hW_mem2.integrable_sq.const_mul _)
    have hint : Integrable (fun ω ↦ |W t ω| ^ (2 * β)) Q :=
      hdom_int.mono' haesm (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_rpow_two_mul_beta_le_quad hβ0 hβ1 htR (W t ω))
    refine ⟨hint, (integral_mono hint hdom_int
      fun ω ↦ abs_rpow_two_mul_beta_le_quad hβ0 hβ1 htR (W t ω)).trans_eq ?_⟩
    rw [integral_add (integrable_const _) (hW_mem2.integrable_sq.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hW_sq_val,
      ← Real.rpow_add_one htR.ne' (β - 1), sub_add_cancel]; ring

private lemma abs_add_rpow_le {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    |x + y| ^ p ≤ 2 ^ p * (|x| ^ p + |y| ^ p) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := by
    linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
  refine (Real.rpow_le_rpow (abs_nonneg _) h1 hp.le).trans ?_
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
  · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)

private lemma integrable_itoQuadVar_marketPriceOfRisk_Q
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) (T : ℝ≥0) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
    let Q := girsanovMeasureQ hB θ T
    Integrable (itoQuadVar θ T) Q ∧
      ∫ ω, itoQuadVar θ T ω ∂Q ≤ 2 * μ ^ 2 * (T : ℝ) + 2 * α ^ 2 * 2 ^ (2 * β) *
        (2 * ((T : ℝ) ^ (β + 1) / (β + 1)) +
          |μ| ^ (2 * β) * ((T : ℝ) ^ (2 * β + 1) / (2 * β + 1))) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ Q
  obtain ⟨_, hQP, _, hBhat_pre, _, hS_eq⟩ := girsanov_riskyPrice_isBrownian hB hcB hα hβ0 hβ1 μ T
  let X := weakMeanRevFactor α β B; let Bhat := girsanovBrownian B θ T
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ := locallyBrownianIntegrable_marketPriceOfRisk
    hβ0 μ (stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1) hX_cont
  have hθ_sq_meas : Measurable (fun p : ℝ≥0 × Ω ↦ (θ p.1 p.2) ^ 2) :=
    ((hθ_loc.isStronglyPredictable.pow 2).mono ℱ.predictable_le_prod).measurable
  let f_ub (t : ℝ≥0) (ω : Ω) : ℝ := 2 * μ ^ 2 + 2 * α ^ 2 * 2 ^ (2 * β) *
    (|Bhat t ω| ^ (2 * β) + |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β))
  have hpt_le : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, t ≤ T → (θ t ω) ^ 2 ≤ f_ub t ω := by
    filter_upwards [hS_eq] with ω hSω t ht
    have hXt : X t ω = Bhat t ω + (-μ * (t : ℝ)) := by
      have h1 := hSω t ht; rw [riskyPrice_def] at h1; dsimp only [Bhat]; linarith
    have hθ_sq : (θ t ω) ^ 2 ≤ 2 * μ ^ 2 + 2 * α ^ 2 * |X t ω| ^ (2 * β) := by
      dsimp only [θ]; rw [marketPriceOfRisk_def]
      have hsq : (μ - α * signedPower β (X t ω)) ^ 2 ≤
          2 * μ ^ 2 + 2 * (α * signedPower β (X t ω)) ^ 2 := by
        nlinarith [sq_nonneg (μ + α * signedPower β (X t ω))]
      rwa [mul_pow, sq_signedPower hβ0, ← mul_assoc] at hsq
    have hX_pow : |X t ω| ^ (2 * β) ≤
        2 ^ (2 * β) * (|Bhat t ω| ^ (2 * β) + |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β)) := by
      rw [hXt]; refine (abs_add_rpow_le (by positivity) _ _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_nonneg t.coe_nonneg, Real.mul_rpow (abs_nonneg _) t.coe_nonneg]
    dsimp only [f_ub]; nlinarith [show 0 ≤ 2 * α ^ 2 by positivity]
  let g_real (r : ℝ) : ℝ :=
    2 * μ ^ 2 + 2 * α ^ 2 * 2 ^ (2 * β) * (2 * r ^ β + |μ| ^ (2 * β) * r ^ (2 * β))
  let g_ub (t : ℝ≥0) : ℝ := g_real (t : ℝ)
  have hslice_int (t : ℝ≥0) : Integrable (f_ub t) Q := (integrable_const _).add
    (((brownian_abs_rpow_two_mul_beta_moment hBhat_pre hβ0 hβ1 t).1.add
      (integrable_const _)).const_mul _)
  have hslice_le (t : ℝ≥0) : ∫ ω, f_ub t ω ∂Q ≤ g_ub t := by
    have hm := brownian_abs_rpow_two_mul_beta_moment hBhat_pre hβ0 hβ1 t
    have hbm : Integrable (fun ω ↦ |Bhat t ω| ^ (2 * β)) Q := hm.1
    have h1 := integral_add (integrable_const (2 * μ ^ 2))
      ((hbm.add (integrable_const (|μ| ^ (2 * β) * (t : ℝ) ^ (2 * β)))).const_mul
        (2 * α ^ 2 * 2 ^ (2 * β)))
    have h2 := integral_add hbm (integrable_const (|μ| ^ (2 * β) * (t : ℝ) ^ (2 * β)))
    dsimp only [f_ub, g_ub, g_real]
    rw [show (∫ ω, 2 * μ ^ 2 + 2 * α ^ 2 * 2 ^ (2 * β) *
        (|Bhat t ω| ^ (2 * β) + |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β)) ∂Q) =
        (∫ ω, (2 * μ ^ 2 : ℝ) ∂Q) + ∫ ω, 2 * α ^ 2 * 2 ^ (2 * β) *
          (|Bhat t ω| ^ (2 * β) + |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β)) ∂Q from h1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      show (∫ ω, |Bhat t ω| ^ (2 * β) + |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β) ∂Q) =
        (∫ ω, |Bhat t ω| ^ (2 * β) ∂Q) + ∫ ω, |μ| ^ (2 * β) * (t : ℝ) ^ (2 * β) ∂Q from h2,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [hm.2, show 0 ≤ 2 * α ^ 2 * 2 ^ (2 * β) by positivity]
  have hc_g : Continuous g_real := continuous_const.add (continuous_const.mul ((continuous_const.mul
    (Real.continuous_rpow_const hβ0.le)).add
    (continuous_const.mul (Real.continuous_rpow_const (by positivity)))))
  have hg_int : Integrable g_ub (timeMeasure T) := by
    change Integrable (g_real ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasure T)
    rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure T]
    exact hc_g.integrableOn_Ioc
  have hg_integral : ∫ t, g_ub t ∂(timeMeasure T) =
      2 * μ ^ 2 * (T : ℝ) + 2 * α ^ 2 * 2 ^ (2 * β) * (2 * ((T : ℝ) ^ (β + 1) / (β + 1)) +
        |μ| ^ (2 * β) * ((T : ℝ) ^ (2 * β + 1) / (2 * β + 1))) := by
    change ∫ t, g_real (t : ℝ) ∂(timeMeasure T) = _
    rw [← integral_map NNReal.isClosedEmbedding_coe.measurableEmbedding.measurable.aemeasurable
      hc_g.aestronglyMeasurable, map_coe_timeMeasure T,
      ← intervalIntegral.integral_of_le T.coe_nonneg]
    dsimp only [g_real]
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ β) volume 0 (T : ℝ) :=
      (Real.continuous_rpow_const hβ0.le).intervalIntegrable 0 (T : ℝ)
    have hi3 : IntervalIntegrable (fun s : ℝ ↦ s ^ (2 * β)) volume 0 (T : ℝ) :=
      (Real.continuous_rpow_const (by positivity)).intervalIntegrable 0 (T : ℝ)
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hi2.const_mul 2).add
          (hi3.const_mul (|μ| ^ (2 * β))) |>.const_mul (2 * α ^ 2 * 2 ^ (2 * β))),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (T : ℝ),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi2.const_mul 2) (hi3.const_mul (|μ| ^ (2 * β))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  have htonelli : ∫⁻ ω, ENNReal.ofReal (itoQuadVar θ T ω) ∂Q ≤
      ENNReal.ofReal (∫ t, g_ub t ∂(timeMeasure T)) := by
    have hae_T : ∀ᵐ t ∂(timeMeasure T), t ≤ T := by
      rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2
    have hprod_ae : (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((θ p.1 p.2) ^ 2)) ≤ᵐ[(timeMeasure T).prod Q]
        fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (f_ub p.1 p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_T,
        Measure.quasiMeasurePreserving_snd.ae hpt_le] with p hp1 hp2
      exact ENNReal.ofReal_le_ofReal (hp2 p.1 hp1)
    have hf_ub_meas : Measurable (fun p : ℝ≥0 × Ω ↦ f_ub p.1 p.2) := by
      have hBhat_cont (ω : Ω) : Continuous (fun t ↦ Bhat t ω) := by
        have heq : (fun t ↦ Bhat t ω) =
            fun t ↦ B t ω - ∫ s in Ioc 0 (min t T), (-θ) s ω ∂nnvolume :=
          funext fun t ↦ by dsimp only [Bhat]; rw [girsanovBrownian_def, girsanovDrift_apply]
        rw [heq]; exact (hcB ω).sub ((continuous_integral_Ioc_of_forall_integrable fun U ↦
          (((continuous_marketPriceOfRisk hβ0 μ hX_cont ω).neg.continuousOn).integrableOn_Icc
            |>.mono_set Ioc_subset_Icc_self)).comp (continuous_id.min continuous_const))
      have hBhat_meas : Measurable (fun p : ℝ≥0 × Ω ↦ Bhat p.1 p.2) :=
        ((StronglyAdapted.isStronglyPredictable_of_continuous
          (fun t ↦ (hBhat_pre.adapted t).stronglyMeasurable) hBhat_cont).mono
          ℱ.predictable_le_prod).measurable
      exact measurable_const.add (measurable_const.mul ((hBhat_meas.norm.pow_const (2 * β)).add
        (measurable_const.mul
          (NNReal.continuous_coe.measurable.comp measurable_fst |>.pow_const (2 * β)))))
    have hq_sq : ∀ᵐ ω ∂Q, ∀ U : ℝ≥0, IntegrableOn (fun s ↦ (θ s ω) ^ 2) (Ioc 0 U) nnvolume :=
      hQP hθ_loc.ae_integrableOn_sq
    calc ∫⁻ ω, ENNReal.ofReal (itoQuadVar θ T ω) ∂Q
        = ∫⁻ ω, (∫⁻ t, ENNReal.ofReal ((θ t ω) ^ 2) ∂(timeMeasure T)) ∂Q := by
          refine lintegral_congr_ae (hq_sq.mono fun ω hsq ↦ ?_)
          dsimp only; rw [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def,
            ofReal_integral_eq_lintegral_ofReal (hsq T) (.of_forall fun _ ↦ sq_nonneg _)]
      _ = ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal ((θ p.1 p.2) ^ 2) ∂((timeMeasure T).prod Q) :=
          (lintegral_prod_symm _ hθ_sq_meas.ennreal_ofReal.aemeasurable).symm
      _ ≤ ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (f_ub p.1 p.2) ∂((timeMeasure T).prod Q) :=
          lintegral_mono_ae hprod_ae
      _ = ∫⁻ t, (∫⁻ ω, ENNReal.ofReal (f_ub t ω) ∂Q) ∂(timeMeasure T) :=
          lintegral_prod _ hf_ub_meas.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ t, ENNReal.ofReal (g_ub t) ∂(timeMeasure T) :=
          lintegral_mono fun t ↦ (ofReal_integral_eq_lintegral_ofReal (hslice_int t)
            (.of_forall fun ω ↦ by dsimp only [f_ub]; positivity)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hslice_le t))
      _ = ENNReal.ofReal (∫ t, g_ub t ∂(timeMeasure T)) := (ofReal_integral_eq_lintegral_ofReal
          hg_int (.of_forall fun t ↦ by dsimp only [g_ub, g_real]; positivity)).symm
  have hqv_int : Integrable (itoQuadVar θ T) Q :=
    ⟨(((isStronglyPredictable_itoQuadVar hθ_loc.isStronglyPredictable).stronglyAdapted T).mono
      (ℱ.le T)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (.of_forall fun _ ↦ itoQuadVar_nonneg θ T _)).mpr (htonelli.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hqv_int, ?_⟩
  rw [← hg_integral, ← ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ by dsimp only [g_ub, g_real]; positivity),
    ofReal_integral_eq_lintegral_ofReal hqv_int (.of_forall fun _ ↦ itoQuadVar_nonneg θ T _)]
  exact htonelli

private lemma log_radonNikodymDensity_ae_eq_Q
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) (T : ℝ≥0) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
    let Q := girsanovMeasureQ hB θ T
    let Bhat := girsanovBrownian B θ T
    ∃ (hBhat : IsFilteredPreBrownianReal ℱ Bhat Q),
      BrownianIntegrable ℱ Q (truncateHorizon T (-θ)) ∧
      (∀ᵐ ω ∂Q, Real.log (radonNikodymDensity hB θ T ω) =
        hBhat.itoIntegral (truncateHorizon T (-θ)) T ω + (1 / 2) * itoQuadVar θ T ω) ∧
      Integrable (fun ω ↦ Real.log (radonNikodymDensity hB θ T ω)) Q ∧
      relativeEntropyQ hB θ T = (1 / 2) * ∫ ω, itoQuadVar θ T ω ∂Q := by
  classical
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ Q Bhat
  obtain ⟨_, hQP, hPQ, hBhat, _, _⟩ := girsanov_riskyPrice_isBrownian hB hcB hα hβ0 hβ1 μ T
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ := locallyBrownianIntegrable_marketPriceOfRisk
    hβ0 μ (stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1)
    (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  have hcBhat : ∀ᵐ ω ∂Q, Continuous (fun t ↦ Bhat t ω) :=
    hQP (ae_continuous_girsanovDrift (.of_forall hcB) hθ_loc.neg T)
  let G := truncateHorizon T (-θ)
  have hG_loc_P : LocallyBrownianIntegrable ℱ P G := by
    have h1 := hθ_loc.neg.ite_le_const T
    rwa [show (fun t ω ↦ if t ≤ T then (-θ) t ω else 0) = G by
      ext t ω; dsimp only [G]; rw [truncateHorizon_def]] at h1
  have hG_loc_Q : LocallyBrownianIntegrable ℱ Q G :=
    ⟨hG_loc_P.isStronglyPredictable, hQP hG_loc_P.ae_memLp⟩
  obtain ⟨hqv_int, _⟩ := integrable_itoQuadVar_marketPriceOfRisk_Q hB hcB hα hβ0 hβ1 μ T
  have hG_bi : BrownianIntegrable ℱ Q G := by
    refine ⟨hG_loc_P.isStronglyPredictable, fun U ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have haesm := (hG_loc_P.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Ioc 0 U)).prod Q)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod_symm _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
    have hle : ∫⁻ ω, (∫⁻ s in Ioc 0 U, ENNReal.ofReal ((G s ω) ^ 2) ∂nnvolume) ∂Q ≤
        ∫⁻ ω, ENNReal.ofReal (itoQuadVar θ T ω) ∂Q := by
      refine lintegral_mono_ae ?_
      filter_upwards [hQP hθ_loc.ae_integrableOn_sq] with ω hsq
      have hG_sq_int : IntegrableOn (fun s ↦ (G s ω) ^ 2) (Ioc 0 U) nnvolume :=
        ((hsq T).integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
          (fun s hs ↦ by dsimp only [G]; rw [truncateHorizon_def]; by_cases hsT : s ≤ T <;>
            simp [hs.1, hsT]) measurableSet_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hG_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [itoQuadVar_apply, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_mono (hG_sq_int.integrable_indicator measurableSet_Ioc)
        ((hsq T).integrable_indicator measurableSet_Ioc) fun s ↦ ?_
      by_cases hsU : s ∈ Ioc 0 U <;> by_cases hsT : s ≤ T
      · dsimp only [G]; rw [truncateHorizon_def]; simp [hsU, Set.mem_Ioc.mpr ⟨hsU.1, hsT⟩, hsT]
      · dsimp only [G]; rw [truncateHorizon_def]; simp [hsU, hsT]
      · simp only [hsU, indicator_of_notMem, not_false_eq_true]
        exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) s
      · simp [hsU, Set.mem_Ioc, hsT]
    exact hle.trans_lt
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ itoQuadVar_nonneg θ T _)).mp hqv_int.2)
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hG_loc_Q
  let Gn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then G s ω else 0
  have hGn_P (n : ℕ) : LocallyBrownianIntegrable ℱ P (Gn n) :=
    hG_loc_P.ite_le (hτ_loc.isStoppingTime n)
  have hGn_Q (n : ℕ) : LocallyBrownianIntegrable ℱ Q (Gn n) :=
    hG_loc_Q.ite_le (hτ_loc.isStoppingTime n)
  have hGn_bi_P (n : ℕ) : BrownianIntegrable ℱ P (Gn n) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (P := P) (hGn_P n)
      (fun u ↦ hPQ ((hτ_qv n).mono fun ω hω ↦ hω u))).1
  have hGn_θ_int (n : ℕ) : ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ Gn n s ω * θ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hQP hθ_loc.ae_integrableOn_sq] with ω hsq
    refine (hsq T).mono' ((((hGn_Q n).isStronglyPredictable.mul hθ_loc.isStronglyPredictable).mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
      |>.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
    dsimp only [Gn, G]; rw [truncateHorizon_def, Real.norm_eq_abs]; dsimp only
    split_ifs <;> simp [← sq, sq_nonneg]
  have hG_eq_PT : ∀ᵐ ω ∂P, hB.localItoIntegral G T ω = hB.localItoIntegral (-θ) T ω := by
    have hind : hB.localItoIntegral G ≡ᵐ[P]
        stoppedProcess (hB.localItoIntegral (-θ)) (fun _ ↦ (T : WithTop ℝ≥0)) :=
      (hB.localItoIntegral_congr_indist (.of_forall hcB) hG_loc_P
        (hθ_loc.neg.ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable fun _ ↦
          .of_forall fun ω ↦ .of_forall fun s ↦ by
            by_cases hs : (s : WithTop ℝ≥0) ≤ T
            · dsimp only [G]; rw [truncateHorizon_def]; dsimp only
              rw [ite_eq_left (WithTop.coe_le_coe.mp hs), ite_eq_left hs]
            · dsimp only [G]; rw [truncateHorizon_def]; dsimp only
              rw [ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mpr h)), ite_eq_right hs]).trans
        (hB.localItoIntegral_ite_le_indist (.of_forall hcB) hθ_loc.neg (isStoppingTime_const ℱ T))
    filter_upwards [hind] with ω hω
    have h1 := hω T; rwa [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) le_rfl] at h1
  have hlog_ae : ∀ᵐ ω ∂Q, Real.log (radonNikodymDensity hB θ T ω) =
      hBhat.itoIntegral G T ω + (1 / 2) * itoQuadVar θ T ω := by
    filter_upwards [hτ_loc.tendsto_top,
      ae_all_iff.mpr fun n ↦ itoIntegral_girsanovBrownian_of_itoQuadVar_le hB hcB hθ_loc hQP hPQ
        hBhat hcBhat (hGn_P n) (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u) (hGn_θ_int n),
      ae_all_iff.mpr fun n ↦ (hBhat.stoppedProcess_itoIntegral_indist hcBhat hG_bi
        (hτ_loc.isStoppingTime n)).ae_eq_eval T,
      hQP (ae_all_iff.mpr fun n ↦ (hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (.of_forall hcB) hG_loc_P (hτ_loc.isStoppingTime n) (hGn_bi_P n)).ae_eq_eval T),
      hQP hG_eq_PT, hQP hθ_loc.ae_integrableOn_sq] with ω htop hstep hstopQ hstopP hGP _
    obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    have h1 := hstopQ n; rw [stoppedProcess_eq_of_le hn.le] at h1
    have h2 := hstopP n; rw [stoppedProcess_eq_of_le hn.le] at h2
    have h3 : ∫ s in Ioc 0 T, Gn n s ω * θ s ω ∂nnvolume = -itoQuadVar θ T ω := by
      rw [itoQuadVar_apply, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [Gn, G]; rw [truncateHorizon_def]; dsimp only
      rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le), ite_eq_left hs.2]; simp [sq]
    have hqv_neg : itoQuadVar (-θ) T ω = itoQuadVar θ T ω := by
      rw [itoQuadVar_apply, itoQuadVar_apply]; simp [sq]
    have hst := hstep n; rw [← h1, ← h2, hGP, h3] at hst
    rw [radonNikodymDensity_def, hB.stochasticExp_apply, Real.log_exp, hqv_neg]; linarith
  have hI_int : Integrable (fun ω ↦ hBhat.itoIntegral G T ω) Q :=
    (hBhat.martingale_itoIntegral hcBhat hG_bi).integrable T
  have hI_mean : ∫ ω, hBhat.itoIntegral G T ω ∂Q = 0 := by
    have h1 := (hBhat.martingale_itoIntegral hcBhat hG_bi).setIntegral_eq
      (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [setIntegral_univ] at h1
    rw [← h1, integral_congr_ae (hBhat.itoIntegral_zero_ae_eq hcBhat hG_bi)]; simp
  have hlog_int : Integrable (fun ω ↦ Real.log (radonNikodymDensity hB θ T ω)) Q :=
    (hI_int.add (hqv_int.const_mul (1 / 2))).congr (EventuallyEq.symm hlog_ae)
  refine ⟨hBhat, hG_bi, hlog_ae, hlog_int, ?_⟩
  rw [relativeEntropyQ_def, integral_congr_ae hlog_ae,
    integral_add hI_int (hqv_int.const_mul (1 / 2)), hI_mean, zero_add, integral_const_mul]

private def entropyUpperConst (α β μ : ℝ) : ℝ :=
  μ ^ 2 + α ^ 2 * 2 ^ (2 * β) * (2 / (β + 1) + |μ| ^ (2 * β) / (2 * β + 1))

private lemma entropyUpperConst_pos {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (μ : ℝ) :
    0 < entropyUpperConst α β μ := by dsimp only [entropyUpperConst]; positivity

private lemma relativeEntropyQ_le_entropyUpperConst
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) {T : ℝ≥0} (hT1 : 1 ≤ (T : ℝ)) :
    relativeEntropyQ hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T ≤
      entropyUpperConst α β μ * (T : ℝ) ^ (2 * β + 1) := by
  have hid := (log_radonNikodymDensity_ae_eq_Q hB hcB hα hβ0 hβ1 μ T).2.2.2.2
  have hqv := (integrable_itoQuadVar_marketPriceOfRisk_Q hB hcB hα hβ0 hβ1 μ T).2
  have hT_pow1 : (T : ℝ) ≤ (T : ℝ) ^ (2 * β + 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (x := (T : ℝ)) (y := 1) (z := 2 * β + 1) hT1 (by linarith)
  have hT_pow2 : (T : ℝ) ^ (β + 1) ≤ (T : ℝ) ^ (2 * β + 1) :=
    Real.rpow_le_rpow_of_exponent_le (x := (T : ℝ)) (y := β + 1) (z := 2 * β + 1) hT1 (by linarith)
  rw [hid]; calc (1 / 2) * ∫ ω, itoQuadVar (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T ω
          ∂(girsanovMeasureQ hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T)
      ≤ (1 / 2) * (2 * μ ^ 2 * (T : ℝ) + 2 * α ^ 2 * 2 ^ (2 * β) *
          (2 * ((T : ℝ) ^ (β + 1) / (β + 1)) +
            |μ| ^ (2 * β) * ((T : ℝ) ^ (2 * β + 1) / (2 * β + 1)))) :=
        mul_le_mul_of_nonneg_left hqv (by norm_num)
    _ ≤ (1 / 2) * (2 * μ ^ 2 * (T : ℝ) ^ (2 * β + 1) + 2 * α ^ 2 * 2 ^ (2 * β) *
          (2 * ((T : ℝ) ^ (2 * β + 1) / (β + 1)) +
            |μ| ^ (2 * β) * ((T : ℝ) ^ (2 * β + 1) / (2 * β + 1)))) := by gcongr
    _ = entropyUpperConst α β μ * (T : ℝ) ^ (2 * β + 1) := by dsimp only [entropyUpperConst]; ring

private lemma integrable_and_pos_exp_neg_gainsProcess
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T H) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B);
    Integrable (fun ω ↦ Real.exp (-gainsProcess hB θ T H T ω)) P ∧
      0 < ∫ ω, Real.exp (-gainsProcess hB θ T H T ω) ∂P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ; obtain ⟨K, hK⟩ := hH.2
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ := locallyBrownianIntegrable_marketPriceOfRisk
    hβ0 μ (stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1)
    (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  have hV_ito := isItoProcess_gainsProcess hB (.of_forall hcB) hθ_loc.isStronglyPredictable hH.1
  have hV_meas : Measurable (gainsProcess hB θ T H T) :=
    ((hV_ito.isStronglyPredictable_X.stronglyAdapted T).mono (ℱ.le T)).measurable
  have hexpV_int : Integrable (fun ω ↦ Real.exp (-gainsProcess hB θ T H T ω)) P :=
    (integrable_const (Real.exp K)).mono' (Real.continuous_exp.measurable.comp
      hV_meas.neg).aestronglyMeasurable (hK.mono fun ω hKω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith [hKω T le_rfl]))
  refine ⟨hexpV_int,
    (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexpV_int).mpr ?_⟩
  rw [Set.eq_univ_iff_forall.mpr fun ω ↦ Function.mem_support.mpr (Real.exp_pos _).ne',
    measure_univ]; exact zero_lt_one

end DualityHelpers

/-! ### Weak Duality Inequality and Entropy Upper Bound (4.4)–(4.7) -/

/-- Weak duality inequality for exponential utility (4.4): for every admissible strategy
$H \in \mathcal{A}_T$,
$$-\log \mathbb{E}^{\mathbb{P}}\!\left[e^{-V_T^H}\right] \le \mathrm{Ent}(Q^T \mid \mathbb{P}).$$ -/
theorem weak_duality_inequality (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ : ℝ) (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T H) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B);
    -Real.log (∫ ω, Real.exp (-gainsProcess hB θ T H T ω) ∂P) ≤ relativeEntropyQ hB θ T := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro θ; let Q := girsanovMeasureQ hB θ T
  obtain ⟨_, hQP, hPQ, hBhat, _, _⟩ := girsanov_riskyPrice_isBrownian hB hcB hα hβ0 hβ1 μ T
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ := locallyBrownianIntegrable_marketPriceOfRisk
    hβ0 μ (stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1)
    (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  have hcBhat : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovBrownian B θ T t ω) :=
    hQP (ae_continuous_girsanovDrift (.of_forall hcB) hθ_loc.neg T)
  obtain ⟨hVT_int_Q, hVT_nonpos⟩ :=
    integral_gainsProcess_nonpos_of_isAdmissible hB hcB hθ_loc hQP hPQ hBhat hcBhat hH
  obtain ⟨_, _, _, hlog_int_Q, _⟩ := log_radonNikodymDensity_ae_eq_Q hB hcB hα hβ0 hβ1 μ T
  obtain ⟨hexpV_int_P, _⟩ := integrable_and_pos_exp_neg_gainsProcess hB hcB hα hβ0 hβ1 μ T hH
  let ZT : Ω → ℝ := radonNikodymDensity hB θ T
  have hZT_pos : ∀ ω, 0 < ZT ω := fun ω ↦ hB.stochasticExp_pos (-θ) T ω
  have hZT_int_P : Integrable ZT P :=
    (hB.supermartingale_stochasticExp (.of_forall hcB) hθ_loc.neg).integrable T
  have hZT_meas : Measurable ZT := ((hB.supermartingale_stochasticExp
    (.of_forall hcB) hθ_loc.neg).stronglyAdapted T).mono (ℱ.le T) |>.measurable
  let Y : Ω → ℝ := fun ω ↦ -gainsProcess hB θ T H T ω - Real.log (ZT ω)
  have hY_int : Integrable Y Q := hVT_int_Q.neg.sub hlog_int_Q
  have hexpY_eq (ω : Ω) : Real.exp (Y ω) = (ZT ω)⁻¹ * Real.exp (-gainsProcess hB θ T H T ω) := by
    dsimp only [Y]; rw [Real.exp_sub, Real.exp_log (hZT_pos ω), div_eq_inv_mul]
  have hexpY_int_Q : Integrable (fun ω ↦ Real.exp (Y ω)) Q := by
    have h1 : Integrable (fun ω ↦ ((ENNReal.ofReal ∘ ZT) ω).toReal •
        ((ZT ω)⁻¹ * Real.exp (-gainsProcess hB θ T H T ω))) P := hexpV_int_P.congr
      (.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (hZT_pos ω).le, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ (hZT_pos ω).ne', one_mul])
    have h2 := (integrable_withDensity_iff_integrable_smul'
      (ENNReal.measurable_ofReal.comp hZT_meas) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr h1
    have hQ_eq : Q = P.withDensity (ENNReal.ofReal ∘ ZT) := by
      dsimp only [Q, ZT]; rw [girsanovMeasureQ_def, girsanovMeasure_def]; rfl
    rw [hQ_eq]; exact h2.congr (.of_forall fun ω ↦ (hexpY_eq ω).symm)
  have hchange : ∫ ω, Real.exp (Y ω) ∂Q = ∫ ω, Real.exp (-gainsProcess hB θ T H T ω) ∂P := by
    have hset := setIntegral_girsanovMeasure_eq hZT_int_P.aestronglyMeasurable.aemeasurable
      (.of_forall fun ω ↦ (hZT_pos ω).le) MeasurableSet.univ
      (fun ω ↦ (ZT ω)⁻¹ * Real.exp (-gainsProcess hB θ T H T ω))
    simp only [setIntegral_univ] at hset
    calc ∫ ω, Real.exp (Y ω) ∂Q = ∫ ω, (ZT ω)⁻¹ * Real.exp (-gainsProcess hB θ T H T ω) ∂Q :=
          integral_congr_ae (.of_forall hexpY_eq)
      _ = ∫ ω, ZT ω • ((ZT ω)⁻¹ * Real.exp (-gainsProcess hB θ T H T ω)) ∂P := hset
      _ = ∫ ω, Real.exp (-gainsProcess hB θ T H T ω) ∂P := integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hZT_pos ω).ne', one_mul])
  have hjensen : Real.exp (∫ ω, Y ω ∂Q) ≤ ∫ ω, Real.exp (Y ω) ∂Q :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _) hY_int hexpY_int_Q
  rw [hchange] at hjensen
  have hlog_le : ∫ ω, Y ω ∂Q ≤ Real.log (∫ ω, Real.exp (-gainsProcess hB θ T H T ω) ∂P) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hjensen; rwa [Real.log_exp] at h1
  have hY_int_val : ∫ ω, Y ω ∂Q =
      -(∫ ω, gainsProcess hB θ T H T ω ∂Q) - relativeEntropyQ hB θ T := by
    have hlog_int_Q' : Integrable (fun ω ↦ Real.log (ZT ω)) Q := hlog_int_Q
    have hsub := integral_sub hVT_int_Q.neg hlog_int_Q'
    dsimp only [Y]
    rw [show (∫ ω, -gainsProcess hB θ T H T ω - Real.log (ZT ω) ∂Q) =
          (∫ ω, -gainsProcess hB θ T H T ω ∂Q) - ∫ ω, Real.log (ZT ω) ∂Q from hsub,
        integral_neg]
    dsimp only [ZT, Q]; rw [relativeEntropyQ_def]
  rw [hY_int_val] at hlog_le; linarith

/-- Relative entropy identity and polynomial upper bound (4.5)–(4.7):
$$\mathrm{Ent}(Q^T \mid \mathbb{P})
  = \frac{1}{2}\mathbb{E}^{Q^T}\!\left[\int_0^T \theta_t^2\,dt\right]
  \le C_{\alpha,\beta,\mu} T^{2\beta+1}, \qquad T \ge 1.$$ -/
theorem entropy_identity_and_upper_bound
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) (T : ℝ≥0) :
    relativeEntropyQ hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T =
      (1 / 2) * ∫ ω, itoQuadVar (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T ω
        ∂(girsanovMeasureQ hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω' : Type*) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ')
      (B' : ℝ≥0 → Ω' → ℝ) (P' : Measure Ω') (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ T' : ℝ≥0, 1 ≤ (T' : ℝ) →
      relativeEntropyQ hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T' ≤
        C * (T' : ℝ) ^ (2 * β + 1) :=
  ⟨(log_radonNikodymDensity_ae_eq_Q hB hcB hα hβ0 hβ1 μ T).2.2.2.2,
    entropyUpperConst α β μ, entropyUpperConst_pos hα hβ0 μ,
    fun _ _ _ _ _ hB' hcB' _ hT1 ↦ relativeEntropyQ_le_entropyUpperConst hB' hcB' hα hβ0 hβ1 μ hT1⟩

/-! ### Theorem 3.1(i): Certainty Equivalent Upper Bound (3.1)–(3.2) -/

/-- Theorem 3.1(i), first claim (3.1) and (4.7): there exists $C_{\alpha,\beta,\mu} > 0$
(depending only on $\alpha, \beta, \mu$) such that $c_T \le C_{\alpha,\beta,\mu} T^{2\beta+1}$
for all $T \ge 1$. -/
theorem upper_bound_certaintyEquivalent
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω' : Type*) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ')
      (B' : ℝ≥0 → Ω' → ℝ) (P' : Measure Ω') (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ T' : ℝ≥0, 1 ≤ (T' : ℝ) →
      certaintyEquivalent hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T' ≤
        C * (T' : ℝ) ^ (2 * β + 1) := by
  refine ⟨entropyUpperConst α β μ, entropyUpperConst_pos hα hβ0 μ,
    fun Ω' mΩ' ℱ' B' P' hB' hcB' T' hT1 ↦ ?_⟩
  have : IsProbabilityMeasure P' := (hB'.hasLaw_eval 0).isProbabilityMeasure
  let θ' := marketPriceOfRisk α β μ (weakMeanRevFactor α β B')
  have hcT_le_ent : certaintyEquivalent hB' θ' T' ≤ relativeEntropyQ hB' θ' T' := by
    let S_u : Set ℝ := {x : ℝ | ∃ H : ℝ≥0 → Ω' → ℝ, IsAdmissibleStrategy hB' θ' T' H ∧
      x = ∫ ω, -Real.exp (-gainsProcess hB' θ' T' H T' ω) ∂P'}
    have hS_ne : S_u.Nonempty := ⟨∫ ω, -Real.exp (-gainsProcess hB' θ' T' 0 T' ω) ∂P',
      0, zero_isAdmissibleStrategy hB' (.of_forall hcB') θ' T', rfl⟩
    have hS_ub : optimalValue hB' θ' T' ≤ -Real.exp (-relativeEntropyQ hB' θ' T') := by
      rw [optimalValue_def]; refine csSup_le hS_ne ?_; rintro _ ⟨H, hH, rfl⟩
      have hweak := weak_duality_inequality hB' hcB' hα hβ0 hβ1 μ T' hH
      have hpos := (integrable_and_pos_exp_neg_gainsProcess hB' hcB' hα hβ0 hβ1 μ T' hH).2
      have hexp : Real.exp (-relativeEntropyQ hB' θ' T') ≤
          ∫ ω, Real.exp (-gainsProcess hB' θ' T' H T' ω) ∂P' :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hpos)
      rw [integral_neg]; linarith
    rw [certaintyEquivalent_def]
    have hlog := Real.log_le_log (Real.exp_pos _)
      (show Real.exp (-relativeEntropyQ hB' θ' T') ≤ -optimalValue hB' θ' T' by linarith)
    rw [Real.log_exp] at hlog; linarith
  exact hcT_le_ent.trans (relativeEntropyQ_le_entropyUpperConst hB' hcB' hα hβ0 hβ1 μ hT1)

/-- Theorem 3.1(i), second claim (3.2): every admissible strategy family
$\mathbb{H} = \{H^T\}_{T \ge 1}$ has certainty-equivalent growth order
$C(\mathbb{H}) \le 2\beta + 1$. -/
theorem upper_bound_certaintyEquivalentOrder
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) {H : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hH : ∀ T : ℝ≥0, 1 ≤ (T : ℝ) →
      IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T (H T)) :
    certaintyEquivalentOrder hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) H ≤
      2 * β + 1 := by
  let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
  let f (T : ℝ≥0) : ℝ := -Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P)
  let S_ord : Set ℝ := {ϑ : ℝ | 0 < ϑ ∧
    (0 : EReal) < Filter.liminf (fun T : ℝ≥0 ↦ ((f T / (T : ℝ) ^ ϑ : ℝ) : EReal)) atTop}
  rw [certaintyEquivalentOrder_def]
  rcases S_ord.eq_empty_or_nonempty with hemp | hne
  · change sSup S_ord ≤ 2 * β + 1; rw [hemp, Real.sSup_empty]; linarith
  · refine csSup_le hne fun ϑ hϑ ↦ ?_
    by_contra hgt; push Not at hgt
    have hL_pos := hϑ.2
    generalize hL :
      Filter.liminf (fun T : ℝ≥0 ↦ ((f T / (T : ℝ) ^ ϑ : ℝ) : EReal)) atTop = L at hL_pos
    obtain ⟨r, hr0, hrL⟩ : ∃ r : ℝ, 0 < r ∧ (r : EReal) < L := by
      cases L with
      | bot => exact absurd hL_pos (not_lt_of_ge bot_le)
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      | coe x => have hx := EReal.coe_pos.mp hL_pos
                 exact ⟨x / 2, half_pos hx, EReal.coe_lt_coe_iff.mpr (half_lt_self hx)⟩
    rw [← hL] at hrL
    let C := entropyUpperConst α β μ
    have h_ratio_tend : Tendsto (fun T : ℝ≥0 ↦ C * (T : ℝ) ^ (2 * β + 1 - ϑ)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = C * 0 by ring]; exact tendsto_const_nhds.mul
        (((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * β + 1 - ϑ))).comp
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun T ↦ by simp [Function.comp_apply])
    obtain ⟨T, hT_gt_r, hT1, hT_small⟩ := ((eventually_lt_of_lt_liminf hrL).and
      (((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ (by exact_mod_cast hT : 1 ≤ (T : ℝ))).and
        (h_ratio_tend.eventually (gt_mem_nhds hr0)))).exists
    have hf_le : f T ≤ C * (T : ℝ) ^ (2 * β + 1) :=
      (weak_duality_inequality hB hcB hα hβ0 hβ1 μ T (hH T hT1)).trans
        (relativeEntropyQ_le_entropyUpperConst hB hcB hα hβ0 hβ1 μ hT1)
    have hratio_le : f T / (T : ℝ) ^ ϑ ≤ C * (T : ℝ) ^ (2 * β + 1 - ϑ) := by
      have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos hT_pos ϑ), mul_assoc, ← Real.rpow_add hT_pos,
        sub_add_cancel]
    have hratio_gt := EReal.coe_lt_coe_iff.mp hT_gt_r; linarith

end Papers.arxiv_2610_08631
