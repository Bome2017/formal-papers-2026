module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.SmallJumpMoments
public import Papers.arxiv_2608_11637.SubexpDensityTransfer
public import PaperLib.Probability.ExtremeValue.LocalSubexponentialPower

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Concentration and Big-Jump Random Walk Asymptotics (Propositions 3.5 and 3.6)

Formalizes Proposition 3.5 (`prop_3041`, `\label{Prop.3041}`, lines 1318–1338) and
Proposition 3.6 (`prop_304_tendsto` and `prop_304_bound`, `\label{Prop.304}`, lines 1340–1394)
of `arXiv:2608.11637` for the normalized big-jump step distribution
$q = \nu(\cdot \cap (1, \infty)) / \nu((1, \infty))$.

## Main declarations

- `Papers.«arxiv-2608.11637».prop_3041`
- `Papers.«arxiv-2608.11637».isLocalSubexponential_bigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».prop_304_tendsto`
- `Papers.«arxiv-2608.11637».prop_304_bound`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3.2 (lines 1318–1394):
  `\label{Prop.3041}` and `\label{Prop.304}` (`\label{eqn.333}`, `\label{eqn.334}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

section BigJumpWalks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}

/-! ### 1. Proposition 3.5 (`Prop.3041`) -/

/-- **Proposition 3.5** (`\label{Prop.3041}`, L1318–1338): uniform large-deviation and
truncated expectation bounds for a Poisson process of rate $r > 0$ at scale $b(t)$. -/
theorem prop_3041 (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ K ≥ (1 : ℝ),
      (⨆ s ∈ Icc (0 : ℝ) t,
        (poissonMeasure (r * s).toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|}) +
      (⨆ s ∈ Ioc (0 : ℝ) t,
        ∫ n : ℕ, (if K * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0)
          ∂(poissonMeasure (r * s).toNNReal)) ≤ C / K := by
  obtain ⟨t₁, ht₁_pos, C₁, hC₁_pos, hprop⟩ := prop_306 hX hα hmom hb
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    ((hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop 1)
  refine ⟨2 * (r * C₁) + 1, by positivity, max t₁ t₂, lt_of_lt_of_le ht₁_pos (le_max_left _ _),
    fun t ht K hK ↦ ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := ht₁_pos.trans_le ht1
  have hbt_ge1 : 1 ≤ b t := ht₂ t ((le_max_right _ _).trans ht)
  have hbt_pos := hb.pos t
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have ht_div_b2 : t / (b t) ^ 2 ≤ C₁ :=
    (le_add_of_nonneg_right (mul_nonneg ht_pos.le (integral_nonneg fun _ ↦
      le_min (sq_nonneg _) (abs_nonneg _)))).trans (hprop t ht1)
  have hprob_le : ∀ s ∈ Icc (0 : ℝ) t,
      (poissonMeasure (r * s).toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|} ≤
        r * C₁ / K ^ 2 := fun s hs ↦ by
    let lam : ℝ≥0 := (r * s).toNNReal
    have hlam : (lam : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs.1)
    have h1 := integrable_natCast_rpow_poissonMeasure lam (p := 1) zero_le_one
    have hsq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure lam) := by
      simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure lam (p := 2) zero_le_two
    simp only [Real.rpow_one] at h1
    have hsub_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) - r * s) ^ 2) (poissonMeasure lam) :=
      ((hsq.sub (h1.const_mul (2 * (r * s)))).add (integrable_const ((r * s) ^ 2))).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hvar : ∫ n : ℕ, ((n : ℝ) - r * s) ^ 2 ∂(poissonMeasure lam) = r * s := by
      have hv := variance_natCast_poissonMeasure lam
      rwa [variance_eq_integral (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).aemeasurable,
        integral_natCast_poissonMeasure, hlam] at hv
    have hmark : (K * b t) ^ 2 *
        (poissonMeasure lam).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|} ≤ r * s := by
      have hset : {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|} ⊆
          {n : ℕ | ENNReal.ofReal ((K * b t) ^ 2) ≤ ENNReal.ofReal (((n : ℝ) - r * s) ^ 2)} :=
        fun n hn ↦ ENNReal.ofReal_le_ofReal (by
          rw [← sq_abs ((n : ℝ) - r * s)]
          exact pow_le_pow_left₀ (by positivity) hn 2)
      have hm := (mul_le_mul_of_nonneg_left (measure_mono hset) zero_le).trans
        ((mul_meas_ge_le_lintegral₀ (by fun_prop : Measurable fun n : ℕ ↦
          ENNReal.ofReal (((n : ℝ) - r * s) ^ 2)).aemeasurable _).trans_eq
          (ofReal_integral_eq_lintegral_ofReal hsub_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm)
      rw [hvar] at hm
      have hrm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def,
        ENNReal.toReal_ofReal (mul_nonneg hr.le hs.1)] at hrm
      exact hrm
    have hdiv := (le_div_iff₀' (sq_pos_of_pos (mul_pos hK_pos hbt_pos))).mpr hmark
    refine hdiv.trans ?_
    rw [mul_pow, show r * s / (K ^ 2 * (b t) ^ 2) = r * (s / (b t) ^ 2) / K ^ 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hs.2 (sq_nonneg _)).trans ht_div_b2) hr.le) (sq_nonneg K)
  have hsup1 : (⨆ s ∈ Icc (0 : ℝ) t,
      (poissonMeasure (r * s).toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|}) ≤
      r * C₁ / K := by
    refine ciSup_le fun s ↦ ?_
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · simp only [ciSup_pos hs]
      exact (hprob_le s hs).trans (div_le_div_of_nonneg_left (by positivity) hK_pos
        (by nlinarith [hK]))
    · simp only [hs, Real.iSup_of_isEmpty]; positivity
  have hsup2 : (⨆ s ∈ Ioc (0 : ℝ) t,
      ∫ n : ℕ, (if K * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0)
        ∂(poissonMeasure (r * s).toNNReal)) ≤ (r * C₁ + 1) / K := by
    refine ciSup_le fun s ↦ ?_
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · simp only [ciSup_pos hs]
      have hrs_pos : 0 < r * s := mul_pos hr hs.1
      let lam : ℝ≥0 := (r * s).toNNReal
      have hlam : (lam : ℝ) = r * s := Real.coe_toNNReal (r * s) hrs_pos.le
      have h1 := integrable_natCast_rpow_poissonMeasure lam (p := 1) zero_le_one
      have hsq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure lam) := by
        simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure lam (p := 2) zero_le_two
      simp only [Real.rpow_one] at h1
      have hsub_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) - r * s) ^ 2) (poissonMeasure lam) :=
        ((hsq.sub (h1.const_mul (2 * (r * s)))).add (integrable_const ((r * s) ^ 2))).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hvar : ∫ n : ℕ, ((n : ℝ) - r * s) ^ 2 ∂(poissonMeasure lam) = r * s := by
        have hv := variance_natCast_poissonMeasure lam
        rwa [variance_eq_integral (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).aemeasurable,
          integral_natCast_poissonMeasure, hlam] at hv
      have hmS : MeasurableSet {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|} := MeasurableSet.of_discrete
      have hint1 : Integrable
          ({n : ℕ | K * b t ≤ |(n : ℝ) - r * s|}.indicator (fun _ : ℕ ↦ (1 : ℝ)))
          (poissonMeasure lam) := (integrable_const (1 : ℝ)).indicator hmS
      have hint2 : Integrable (fun n : ℕ ↦ ((n : ℝ) - r * s) ^ 2 / (r * s * (K * b t)))
          (poissonMeasure lam) := hsub_sq.div_const _
      have hpt : ∀ n : ℕ, (if K * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0) ≤
          {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|}.indicator (fun _ : ℕ ↦ (1 : ℝ)) n +
            ((n : ℝ) - r * s) ^ 2 / (r * s * (K * b t)) := fun n ↦ by
        by_cases hn : K * b t ≤ |(n : ℝ) - r * s|
        · simp only [hn, ↓reduceIte, indicator_of_mem, mem_ofPred_eq]
          have htri : (n : ℝ) ≤ r * s + |(n : ℝ) - r * s| := by
            linarith [le_abs_self ((n : ℝ) - r * s)]
          have hsq_le : |(n : ℝ) - r * s| / (r * s) ≤
              ((n : ℝ) - r * s) ^ 2 / (r * s * (K * b t)) := by
            rw [div_le_div_iff₀ hrs_pos (mul_pos hrs_pos (mul_pos hK_pos hbt_pos)),
              ← sq_abs ((n : ℝ) - r * s)]
            calc |(n : ℝ) - r * s| * (r * s * (K * b t))
                = (r * s) * (|(n : ℝ) - r * s| * (K * b t)) := by ring
              _ ≤ (r * s) * (|(n : ℝ) - r * s| * |(n : ℝ) - r * s|) := by gcongr
              _ = |(n : ℝ) - r * s| ^ 2 * (r * s) := by ring
          calc (n : ℝ) / (r * s) ≤ (r * s + |(n : ℝ) - r * s|) / (r * s) := by gcongr
            _ = 1 + |(n : ℝ) - r * s| / (r * s) := by rw [add_div, div_self hrs_pos.ne']
            _ ≤ 1 + ((n : ℝ) - r * s) ^ 2 / (r * s * (K * b t)) := by linarith
        · simp only [hn, ↓reduceIte, indicator_of_notMem, mem_ofPred_eq, not_false_eq_true,
            zero_add]
          positivity
      have hint_lhs : Integrable (fun n : ℕ ↦
          if K * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0) (poissonMeasure lam) := by
        refine (hint1.add hint2).mono' measurable_from_nat.aestronglyMeasurable
          (ae_of_all _ fun n ↦ ?_)
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        exact hpt n
      have hmono := integral_mono hint_lhs (hint1.add hint2) hpt
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add hint1 hint2, integral_indicator hmS, setIntegral_const, smul_eq_mul,
        mul_one, integral_div, hvar, div_mul_cancel_left₀ hrs_pos.ne'] at hmono
      have hp1 := (hprob_le s ⟨hs.1.le, hs.2⟩).trans
        (div_le_div_of_nonneg_left (by positivity) hK_pos (by nlinarith))
      have hp2 : (K * b t)⁻¹ ≤ 1 / K := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one hK_pos (by nlinarith)
      exact (hmono.trans (add_le_add hp1 hp2)).trans_eq (by ring)
    · simp only [hs, Real.iSup_of_isEmpty]; positivity
  exact (add_le_add hsup1 hsup2).trans_eq (by ring)

/-! ### 2. Local Subexponentiality and Proposition 3.6 (`Prop.304`) -/

/-- Under Condition 1.1(2)–(3), the normalized big-jump probability measure `bigJumpProbMeasure ν`
is locally subexponential for every $\delta > 0$. -/
lemma isLocalSubexponential_bigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b) {δ : ℝ} (hδ : 0 < δ) :
    IsLocalSubexponential (bigJumpProbMeasure ν) δ := by
  let : IsProbabilityMeasure (bigJumpProbMeasure ν) :=
    isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨hllt, had, hclass⟩ := bigJumpProbMeasure_local_conditions hX hα hb hloc hδ
  exact isLocalSubexponential_of_rpow_mul (bigJumpProbMeasure_Iic_zero ν) hllt had
    (zero_lt_one.trans hα.1) hclass

private lemma prop_304_tendsto_zero (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b) {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ ⨆ δ ∈ Icc δ₀ δ₁,
      ‖ν.real (Ioi 1) * ((bigJumpProbMeasure ν).convolutionPower n).real (Ioc x (x + δ)) /
        ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsingle : ∀ d > 0, Tendsto (fun x : ℝ ↦
      ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + d)) /
        ((n : ℝ) * ν.real (Ioc x (x + d)))) atTop (𝓝 1) := fun d hd ↦ by
    have hdiv :=
      ((isLocalSubexponential_bigJumpProbMeasure hX hα hb hloc hd).tendsto_convolutionPower_div
        hn).div_const (n : ℝ)
    rw [div_self hn_pos.ne'] at hdiv
    refine hdiv.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hx]
    dsimp only [q]; field_simp [hr_pos.ne', hn_pos.ne']
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let ε' : ℝ := ε.toReal
  have hε' : 0 < ε' := ENNReal.toReal_pos hε.ne' hε_top
  rw [show ε = ENNReal.ofReal ε' from (ENNReal.ofReal_toReal hε_top).symm]
  rcases eq_or_lt_of_le hδ₀₁ with rfl | hlt
  · filter_upwards [(hsingle δ₀ hδ₀).eventually (Metric.ball_mem_nhds 1 hε')] with x hx
    refine iSup₂_le fun δ hδ ↦ ?_
    rw [le_antisymm hδ.2 hδ.1, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hx.le)
  · let η : ℝ := min (ε' / 8) (1 / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    let N : ℕ := ⌈(δ₁ - δ₀) / (η * δ₀)⌉₊ + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    let s : ℝ := (δ₁ - δ₀) / (N : ℝ)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt) hN_pos
    have hs_lt : s < η * δ₀ := by
      have hceil : (δ₁ - δ₀) / (η * δ₀) < (N : ℝ) :=
        (Nat.le_ceil _).trans_lt (by dsimp only [N]; push_cast; linarith)
      exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀' (mul_pos hη_pos hδ₀)).mp hceil)
    let r : ℕ → ℝ := fun j ↦ δ₀ + (j : ℝ) * s
    have hrp : ∀ j : ℕ, 0 < r j := fun j ↦ by
      dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j) hs_pos.le]
    have hall : ∀ᶠ x : ℝ in atTop, ∀ j : Fin N,
        0 < ν.real (Ioc x (x + r j.1)) ∧
        |ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1))) - 1| < η ∧
        |ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) - 1| < η ∧
        |ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1))) -
          r j.1 / r (j.1 + 1)| < η ∧
        |ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) -
          r (j.1 + 1) / r j.1| < η := by
      refine Filter.eventually_all.mpr fun j : Fin N ↦ ?_
      have h1 := hloc.eventually_measureReal_pos (hrp j.1)
      have h2 := ((hsingle (r j.1) (hrp j.1)).eventually (Metric.ball_mem_nhds 1 hη_pos))
      have h3 := ((hsingle (r (j.1 + 1)) (hrp (j.1 + 1))).eventually
        (Metric.ball_mem_nhds 1 hη_pos))
      have h4 := prop_207_eventually_lt hX.isLevyMeasure hα hb hloc (K := 0) le_rfl
        (hrp j.1) (hrp (j.1 + 1)) hη_pos
      have h5 := prop_207_eventually_lt hX.isLevyMeasure hα hb hloc (K := 0) le_rfl
        (hrp (j.1 + 1)) (hrp j.1) hη_pos
      filter_upwards [h1, h2, h3, h4, h5] with x h1x h2x h3x h4x h5x
      refine ⟨h1x, by simpa [Real.dist_eq] using h2x, by simpa [Real.dist_eq] using h3x, ?_, ?_⟩
      · simpa using h4x 0 (by simp)
      · simpa using h5x 0 (by simp)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hall] with x hx0 hjall
    refine iSup₂_le fun δ hδ ↦ ?_
    have hfin_ν : ν (Ioc x (x + δ₁)) ≠ ∞ := by
      have hsub : Ioc x (x + δ₁) ⊆ {y : ℝ | x ≤ ‖y‖} := fun y hy ↦ by
        change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hy.1)]; exact hy.1.le
      exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne
        (measure_mono hsub)
    let k := min (⌊(δ - δ₀) / s⌋₊) (N - 1)
    have hk_lt : k < N := lt_of_le_of_lt (min_le_right _ _) (Nat.pred_lt (Nat.succ_ne_zero _))
    let j : Fin N := ⟨k, hk_lt⟩
    have hj_lo : r j.1 ≤ δ := by
      dsimp only [r, j]
      have hfl : (k : ℝ) ≤ (δ - δ₀) / s :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr hδ.1) hs_pos.le))
      linarith [(le_div_iff₀ hs_pos).mp hfl]
    have hj_hi : δ ≤ r (j.1 + 1) := by
      dsimp only [r, j, k]
      by_cases hmin : ⌊(δ - δ₀) / s⌋₊ ≤ N - 1
      · rw [min_eq_left hmin]; push_cast
        linarith [(div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one ((δ - δ₀) / s))]
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hN_eq : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.succ_pos _)
        rw [hN_eq]; dsimp only [s]; rw [mul_div_cancel₀ _ hN_pos.ne']; linarith [hδ.2]
    have hj_r1 : r (j.1 + 1) ≤ δ₁ := by
      have hle : j.1 + 1 ≤ N := hk_lt
      have : ((j.1 + 1 : ℕ) : ℝ) * s ≤ (N : ℝ) * s :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hs_pos.le
      dsimp only [r, s] at this ⊢; rw [mul_div_cancel₀ _ hN_pos.ne'] at this; linarith
    obtain ⟨hν_lo_pos, hq_lo, hq_hi, hν_lo, hν_hi⟩ := hjall j
    have hν_δ_pos : 0 < ν.real (Ioc x (x + δ)) := hν_lo_pos.trans_le (measureReal_mono
      (Ioc_subset_Ioc_right (add_le_add_right hj_lo x))
      (ne_top_of_le_ne_top hfin_ν (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.2 x)))))
    have hν_hi_pos : 0 < ν.real (Ioc x (x + r (j.1 + 1))) := hν_δ_pos.trans_le (measureReal_mono
      (Ioc_subset_Ioc_right (add_le_add_right hj_hi x))
      (ne_top_of_le_ne_top hfin_ν (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hj_r1 x)))))
    have hqn_lo : (q.convolutionPower n).real (Ioc x (x + r j.1)) ≤
        (q.convolutionPower n).real (Ioc x (x + δ)) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_lo x)) (by simp)
    have hqn_hi : (q.convolutionPower n).real (Ioc x (x + δ)) ≤
        (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_hi x)) (by simp)
    have hν_m1 : ν.real (Ioc x (x + r j.1)) ≤ ν.real (Ioc x (x + δ)) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_lo x))
        (ne_top_of_le_ne_top hfin_ν (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.2 x))))
    have hν_m2 : ν.real (Ioc x (x + δ)) ≤ ν.real (Ioc x (x + r (j.1 + 1))) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_hi x))
        (ne_top_of_le_ne_top hfin_ν
          (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hj_r1 x))))
    have hr_up : r (j.1 + 1) / r j.1 ≤ 1 + η := by
      have hrs : r (j.1 + 1) = r j.1 + s := by dsimp only [r]; push_cast; ring
      have hsr : s < η * r j.1 := hs_lt.trans_le (mul_le_mul_of_nonneg_left
        (by dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hs_pos.le]) hη_pos.le)
      rw [hrs, add_div, div_self (hrp j.1).ne']
      linarith [(div_lt_iff₀ (hrp j.1)).mpr hsr]
    have hr_dn : 1 - η ≤ r j.1 / r (j.1 + 1) := by
      have hrs : r (j.1 + 1) = r j.1 + s := by dsimp only [r]; push_cast; ring
      have hsr : s < η * r j.1 := hs_lt.trans_le (mul_le_mul_of_nonneg_left
        (by dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hs_pos.le]) hη_pos.le)
      rw [le_div_iff₀ (hrp (j.1 + 1)), hrs]
      nlinarith [hsr.le, hrp j.1]
    have hlo_eq : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
        ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) =
        (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1)))) *
          (ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1)))) := by
      field_simp [hn_pos.ne', hν_lo_pos.ne', hν_hi_pos.ne']
    have hhi_eq : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
        ((n : ℝ) * ν.real (Ioc x (x + r j.1))) =
        (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1))))) *
          (ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1))) := by
      field_simp [hn_pos.ne', hν_lo_pos.ne', hν_hi_pos.ne']
    have hsand_lo : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
        ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) ≤
        ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + δ)) /
          ((n : ℝ) * ν.real (Ioc x (x + δ))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqn_lo hr_pos.le)
        (mul_pos hn_pos hν_δ_pos) (mul_le_mul_of_nonneg_left hν_m2 hn_pos.le)
    have hsand_hi : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + δ)) /
        ((n : ℝ) * ν.real (Ioc x (x + δ))) ≤
        ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqn_hi hr_pos.le)
        (mul_pos hn_pos hν_lo_pos) (mul_le_mul_of_nonneg_left hν_m1 hn_pos.le)
    have h1 := (abs_lt.mp hq_lo).1; have h2 := (abs_lt.mp hν_lo).1
    have h3 := (abs_lt.mp hq_hi).2; have h4 := (abs_lt.mp hν_hi).2
    have hη_le1 : η ≤ 1 / 4 := min_le_right _ _
    have hη_leε : 8 * η ≤ ε' := by linarith [min_le_left (ε' / 8) (1 / 4)]
    have hprod_lo : 1 - ε' ≤
        (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1)))) *
          (ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1)))) := by
      have ha1 : 1 - η ≤ ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1))) := by linarith
      have hb1 : 1 - 2 * η ≤ ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1))) := by
        linarith [h2, hr_dn]
      calc 1 - ε' ≤ 1 - 8 * η := by linarith
        _ ≤ (1 - η) * (1 - 2 * η) := by nlinarith only [hη_pos]
        _ ≤ (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r j.1)) /
              ((n : ℝ) * ν.real (Ioc x (x + r j.1)))) *
              (ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1)))) :=
            mul_le_mul ha1 hb1 (by linarith [hη_le1]) (by linarith [hη_le1])
    have hprod_hi :
        (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1))))) *
          (ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1))) ≤ 1 + ε' := by
      have ha2 : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) ≤ 1 + η := by linarith
      have hb2 : ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) ≤ 1 + 2 * η := by
        linarith [h4, hr_up]
      have hnn2 : 0 ≤ ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) := by
        positivity
      calc (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
              ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1))))) *
              (ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)))
          ≤ (1 + η) * (1 + 2 * η) := mul_le_mul ha2 hb2 hnn2 (by linarith [hη_pos])
        _ ≤ 1 + 8 * η := by nlinarith only [hη_pos, hη_le1]
        _ ≤ 1 + ε' := by linarith
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hsand_lo, hlo_eq, hprod_lo],
      by linarith [hsand_hi, hhi_eq, hprod_hi]⟩)

/-- **Proposition 3.6(1)** (`\label{Prop.304}`, `\label{eqn.333}`, L1340–1344): for fixed
$n \ge 1$, the $n$-fold convolution power of $q$ satisfies uniform local asymptotics over
$|y| \le K b(x)$ and $\delta \in [\delta_0, \delta_1]$ as $x \to \infty$. -/
theorem prop_304_tendsto (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₀ δ₁ : ℝ} (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-K * b x) (K * b x), ⨆ δ ∈ Icc δ₀ δ₁,
      ‖ν.real (Ioi 1) * ((bigJumpProbMeasure ν).convolutionPower n).real
        (Ioc (x - y) (x - y + δ)) / ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1‖ₑ)
      atTop (𝓝 0) := by
  let q := bigJumpProbMeasure ν
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let ε' : ℝ := ε.toReal
  have hε' : 0 < ε' := ENNReal.toReal_pos hε.ne' hε_top
  rw [show ε = ENNReal.ofReal ε' from (ENNReal.ofReal_toReal hε_top).symm]
  let η : ℝ := min (ε' / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h0_lt := (ENNReal.tendsto_nhds_zero.mp (prop_304_tendsto_zero hX hα hb hloc hδ₀ hδ₀₁ hn))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h0_lt
  have hbx_half : ∀ᶠ x : ℝ in atTop, K * b x ≤ x / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hb.tendsto_div_id_zero.const_mul K).eventually (gt_mem_nhds (by norm_num : K * 0 < 1 / 2))]
      with x hx0 hlt
    linarith [(div_lt_iff₀ hx0).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < 1 / 2)]
  filter_upwards [eventually_ge_atTop (max (2 * X₀) 2), hbx_half,
    hloc.eventually_measureReal_pos hδ₀,
    prop_205_insensitivity_eventually_lt hX.isLevyMeasure hα hb hloc hK hδ₀ hδ₀₁ hη]
    with x hx hKb hνx_pos hins
  refine iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ ?_
  have hx_half : X₀ ≤ x / 2 := by linarith [(le_max_left (2 * X₀) 2).trans hx]
  have hxy_half : x / 2 ≤ x - y := by linarith [hy.2]
  have hfin_ν : ν (Ioc x (x + δ)) ≠ ∞ := by
    have hx0 : 0 < x := by linarith [(le_max_right (2 * X₀) 2).trans hx]
    have hsub : Ioc x (x + δ) ⊆ {z : ℝ | x ≤ ‖z‖} := fun z hz ↦ by
      change x ≤ ‖z‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hz.1)]; exact hz.1.le
    exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  have hν_x_pos : 0 < ν.real (Ioc x (x + δ)) :=
    hνx_pos.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.1 x)) hfin_ν)
  have h0_xy := (iSup₂_le_iff.mp (hX₀ (x - y) (hx_half.trans hxy_half))) δ hδ
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at h0_xy
  have h_ins := hins y hy δ hδ
  have hν_xy_pos : 0 < ν.real (Ioc (x - y) (x - y + δ)) := by
    have hlt := (abs_lt.mp h_ins).1
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    have hdiv : 1 / 2 < ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by linarith
    have hmul := (lt_div_iff₀ hν_x_pos).mp hdiv
    linarith
  have hid : ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
      ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1 =
      (ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
        ((n : ℝ) * ν.real (Ioc (x - y) (x - y + δ))) - 1) *
        (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) +
      (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1) := by
    field_simp [(Nat.cast_pos.mpr hn).ne', hν_x_pos.ne', hν_xy_pos.ne']; ring
  have hrat_nn : 0 ≤ ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by positivity
  have hrat_le : ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) ≤ 3 / 2 := by
    have := (abs_lt.mp h_ins).2; linarith [min_le_right (ε' / 4) (1 / 2)]
  have htri : |ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
      ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1| ≤ ε' := by
    rw [hid]
    calc |(ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
          ((n : ℝ) * ν.real (Ioc (x - y) (x - y + δ))) - 1) *
          (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) +
          (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1)|
        ≤ |ν.real (Ioi 1) * (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
            ((n : ℝ) * ν.real (Ioc (x - y) (x - y + δ))) - 1| *
            |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))| +
          |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ η * (3 / 2) + η := by
          rw [abs_of_nonneg hrat_nn]
          exact add_le_add (mul_le_mul h0_xy hrat_le hrat_nn hη.le) h_ins.le
      _ ≤ ε' := by linarith [min_le_left (ε' / 4) (1 / 2)]
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal htri

/-- **Proposition 3.6(2)** (`\label{Prop.304}`, `\label{eqn.334}`, L1345–1348): uniform Kesten
geometric upper bound on all convolution powers $q^{*n}((x - y, x - y + \delta])$ for
$n \ge 1$, large $x \ge x_0$, $|y| \le K b(x)$, and $\delta \in [\delta_0, \delta_1]$. -/
theorem prop_304_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₀ δ₁ ρ : ℝ} (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) (hρ : 0 < ρ) :
    ∃ C > 0, ∃ x₀ > 0, ∀ n ≥ 1, ∀ x ≥ x₀, ∀ δ ∈ Icc δ₀ δ₁, ∀ y ∈ Icc (-K * b x) (K * b x),
      ((bigJumpProbMeasure ν).convolutionPower n).real (Ioc (x - y) (x - y + δ)) ≤
        C * (1 + ρ) ^ n * ν.real (Ioc x (x + δ)) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨_, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hδ₁ : 0 < δ₁ := hδ₀.trans_le hδ₀₁
  have hlsd := isLocalSubexponential_bigJumpProbMeasure hX hα hb hloc hδ₁
  obtain ⟨C₁, hC₁, x₁, hx₁, hkesten⟩ :=
    hlsd.exists_kesten_bound (bigJumpProbMeasure_local_conditions hX hα hb hloc hδ₁).2.1 hρ
  have hbx_half : ∀ᶠ x : ℝ in atTop, K * b x ≤ x / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hb.tendsto_div_id_zero.const_mul K).eventually (gt_mem_nhds (by norm_num : K * 0 < 1 / 2))]
      with x hx0 hlt
    linarith [(div_lt_iff₀ hx0).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < 1 / 2)]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (max (2 * max x₁ 1) 2)).and <|
    hbx_half.and <|
    (hloc.eventually_measureReal_pos hδ₀).and <|
    prop_207_eventually_lt hX.isLevyMeasure hα hb hloc hK hδ₁ hδ₀ zero_lt_one
  refine ⟨C₁ * (ν.real (Ioi 1))⁻¹ * (δ₁ / δ₀ + 1), by positivity, max X₀ 1, by positivity,
    fun n hn x hx δ hδ y hy ↦ ?_⟩
  obtain ⟨hx_lo, hKb, hν_pos, hrat⟩ := hX₀ x ((le_max_left _ _).trans hx)
  have hxy_x1 : x₁ ≤ x - y := by
    have hx_m : 2 * max x₁ 1 ≤ x := (le_max_left _ _).trans hx_lo
    linarith [le_max_left x₁ 1, hy.2, hKb, hx_m]
  have hxy_1 : 1 ≤ x - y := by
    have hx_2 : 2 ≤ x := (le_max_right (2 * max x₁ 1) 2).trans hx_lo
    linarith [hy.2, hKb, hx_2]
  have hqn_mono : (q.convolutionPower n).real (Ioc (x - y) (x - y + δ)) ≤
      (q.convolutionPower n).real (Ioc (x - y) (x - y + δ₁)) :=
    measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.2 (x - y))) (by simp)
  have hk_xy := hkesten n hn (x - y) hxy_x1
  rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hxy_1] at hk_xy
  have hν_rat : ν.real (Ioc (x - y) (x - y + δ₁)) ≤ (δ₁ / δ₀ + 1) * ν.real (Ioc x (x + δ₀)) := by
    have hlt := (abs_lt.mp (hrat y hy)).2
    exact (div_le_iff₀ hν_pos).mp (by linarith)
  have hν_mono : ν.real (Ioc x (x + δ₀)) ≤ ν.real (Ioc x (x + δ)) := by
    have hx0 : 0 < x := by linarith [(le_max_right (2 * max x₁ 1) 2).trans hx_lo]
    have hfin : ν (Ioc x (x + δ)) ≠ ∞ := by
      have hsub : Ioc x (x + δ) ⊆ {z : ℝ | x ≤ ‖z‖} := fun z hz ↦ by
        change x ≤ ‖z‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hz.1)]; exact hz.1.le
      exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne
        (measure_mono hsub)
    exact measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.1 x)) hfin
  calc (q.convolutionPower n).real (Ioc (x - y) (x - y + δ))
      ≤ (q.convolutionPower n).real (Ioc (x - y) (x - y + δ₁)) := hqn_mono
    _ ≤ C₁ * (1 + ρ) ^ n * ((ν.real (Ioi 1))⁻¹ * ν.real (Ioc (x - y) (x - y + δ₁))) := hk_xy
    _ ≤ C₁ * (1 + ρ) ^ n * ((ν.real (Ioi 1))⁻¹ * ((δ₁ / δ₀ + 1) * ν.real (Ioc x (x + δ₀)))) := by
        gcongr
    _ ≤ C₁ * (1 + ρ) ^ n * ((ν.real (Ioi 1))⁻¹ * ((δ₁ / δ₀ + 1) * ν.real (Ioc x (x + δ)))) := by
        gcongr
    _ = (C₁ * (ν.real (Ioi 1))⁻¹ * (δ₁ / δ₀ + 1)) * (1 + ρ) ^ n * ν.real (Ioc x (x + δ)) := by
        ring

end BigJumpWalks

end Papers.arxiv_2608_11637
