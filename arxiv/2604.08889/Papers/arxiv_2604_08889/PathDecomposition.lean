module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.WienerHopfExt
public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.ResolventDensity
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import PaperLib.Probability.LevyProcess.TwoSidedExit
public import Papers.arxiv_2604_08889.BoundedVariation
public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.OrbitRAP
public import Papers.arxiv_2604_08889.UnboundedVariation

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Path Decomposition, Ivanovs's Identity, and Brownian Wiener–Hopf Factorization

This module formalizes the probabilistic and path-decomposition results of Angtuncio Hernández and
Peralta, *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with
Rational Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.prob_exists_jump_hit_eq_zero`,
  `Papers.arxiv_2604_08889.prob_exists_meJump_hit_eq_zero`: almost sure impossibility of hitting
  a fixed level `-x` at any jump epoch when jumps are independent of pre-jump levels and have a
  Lebesgue (in particular, matrix-exponential) density.
* `Papers.arxiv_2604_08889.downCrossingOvershoot`,
  `Papers.arxiv_2604_08889.hitting_factor_overshoot`: overshoot below `-x` at the first strict
  downcrossing and the strong-Markov overshoot factorization (`eq:hitting_factor`).
* `Papers.arxiv_2604_08889.leftResolventDensity`,
  `Papers.arxiv_2604_08889.ivanovs_identity_leftResolvent`,
  `Papers.arxiv_2604_08889.ivanovs_identity_resolvent`,
  `Papers.arxiv_2604_08889.bv_hitting_prob_eq`,
  `Papers.arxiv_2604_08889.uv_hitting_prob_eq`: Ivanovs's identity (`eq:Ivanovs_identity`) and
  the bounded-variation and unbounded-variation hitting-probability formulas
  (`eq:hitting_bv_final`, `eq:hitting_ubv`).
* `Papers.arxiv_2604_08889.whOmega_eq_brownianWienerHopfOmega`,
  `Papers.arxiv_2604_08889.whEta_eq_brownianWienerHopfEta`,
  `Papers.arxiv_2604_08889.theorem_wienerHopf_brownianMotion`: Brownian motion Wiener–Hopf
  factorization at stopping times (Theorem 5.3, `eq:wiener_hopf_factors`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal NNRat ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. No-Exact-Hit-on-Jump Lemma -/

section NoJumpHit

/-- Every matrix-exponential measure is absolutely continuous with respect to Lebesgue measure. -/
theorem matrixExpMeasure_absolutelyContinuous_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpMeasure α T t ≪ volume := by
  rw [matrixExpMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- **No-exact-hit-on-jump lemma**: if each jump size `C n` is independent of the pre-jump
position `preJump n` and has a law absolutely continuous with respect to Lebesgue measure, then
for any fixed level `x : ℝ` the process almost surely never lands at `-x` at any jump epoch. -/
theorem prob_exists_jump_hit_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ℝ) {preJump C : ℕ → Ω → ℝ}
    (hpre : ∀ n, Measurable (preJump n)) (hC : ∀ n, Measurable (C n))
    (hindep : ∀ n, IndepFun (preJump n) (C n) P) (hac : ∀ n, P.map (C n) ≪ volume) :
    P {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} = 0 := by
  have hunion : {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} =
      ⋃ n : ℕ, {ω | preJump n ω - C n ω = -x} := by
    ext ω; simp
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  let S : Set (ℝ × ℝ) := {p | p.1 - p.2 = -x}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  have hpre_eq : {ω | preJump n ω - C n ω = -x} = (fun ω ↦ (preJump n ω, C n ω)) ⁻¹' S := rfl
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hpre n).aemeasurable
    (hC n).aemeasurable).mp (hindep n)
  have : IsProbabilityMeasure (P.map (preJump n)) :=
    (Measure.isProbabilityMeasure_map_iff (hpre n).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (C n)) :=
    (Measure.isProbabilityMeasure_map_iff (hC n).aemeasurable).mpr inferInstance
  rw [hpre_eq, ← Measure.map_apply ((hpre n).prodMk (hC n)) hS, hmap, Measure.prod_apply hS]
  have hslice : ∀ u : ℝ, Prod.mk u ⁻¹' S = {u + x} := fun u ↦ by
    ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [hslice]
  have hzero : ∀ u : ℝ, P.map (C n) {u + x} = 0 := fun u ↦ hac n Real.volume_singleton
  simp [hzero]

/-- Matrix-exponential specialization of `prob_exists_jump_hit_eq_zero`: when each jump size `C n`
is independent of `preJump n` and has law `matrixExpMeasure α T t`, the process almost surely
never hits `-x` upon a jump. -/
theorem prob_exists_meJump_hit_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (x : ℝ) {preJump C : ℕ → Ω → ℝ}
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hpre : ∀ n, Measurable (preJump n)) (hC : ∀ n, Measurable (C n))
    (hindep : ∀ n, IndepFun (preJump n) (C n) P)
    (hlaw : ∀ n, P.map (C n) = matrixExpMeasure α T t) :
    P {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} = 0 :=
  prob_exists_jump_hit_eq_zero x hpre hC hindep fun n ↦
    hlaw n ▸ matrixExpMeasure_absolutelyContinuous_volume α T t

end NoJumpHit

/-! ### 2. Strong-Markov Overshoot Factorization -/

section OvershootFactorization

/-- Overshoot `Z = -x - L_{τ^-_{-x}}` below level `-x` at the first strict downcrossing time. -/
def downCrossingOvershoot {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω

theorem downCrossingOvershoot_def {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) :
    downCrossingOvershoot L x = fun ω ↦ -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω := by
  rfl

@[simp, grind =]
theorem downCrossingOvershoot_apply {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    downCrossingOvershoot L x ω = -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω := by
  rfl

/-- For a càdlàg path whose first strict downcrossing of `-x` is finite, the overshoot is
nonnegative (`0 ≤ Z`). -/
theorem downCrossingOvershoot_nonneg {Ω : Type*} {L : ℝ → Ω → ℝ} {x : ℝ} {ω : Ω}
    (hcad : IsCadlag (fun s : ℝ≥0 ↦ L (s : ℝ) ω))
    (hfin : firstDownCrossing (L · ω) (-x) ≠ ⊤) :
    0 ≤ downCrossingOvershoot L x ω := by
  rw [downCrossingOvershoot_apply]
  linarith [eval_firstDownCrossing_le_of_isCadlag hcad hfin]

/-- Measurability of `downCrossingOvershoot L x` for any càdlàg Lévy process `L`. -/
theorem measurable_downCrossingOvershoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (h : IsLevyProcess P L) (x : ℝ) :
    Measurable (downCrossingOvershoot L x) := by
  rw [downCrossingOvershoot_def]
  have hτ : Measurable (fun ω ↦ (firstDownCrossing (L · ω) (-x)).toReal) :=
    (h.measurable_firstDownCrossing (-x)).ennreal_toReal
  have heval : Measurable (fun ω ↦ L ((firstDownCrossing (L · ω) (-x)).toReal) ω) := by
    have hcomp : (fun ω ↦ L ((firstDownCrossing (L · ω) (-x)).toReal) ω) =
        (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) ∘
          (fun ω ↦ (ω, (firstDownCrossing (L · ω) (-x)).toReal)) := by
      ext ω; simp
    exact hcomp ▸ h.measurable_uncurry.comp (measurable_id.prodMk hτ)
  exact measurable_const.sub heval

private abbrev expNegRealLoc (q : ℝ) (t : ℝ≥0∞) : ℝ :=
  ((ENNReal.expNeg (ENNReal.ofReal q * t) : ℝ≥0) : ℝ)

private lemma continuousWithinAt_Ici_cadlag_loc {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici (Real.toNNReal t)) (Real.toNNReal t) :=
    (Ioi_union_left (a := Real.toNNReal t)).symm ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma isCadlag_shift_sub_loc {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsCadlag (fun s : ℝ≥0 ↦ f (t₀ + (s : ℝ)) - f t₀) := by
  refine IsCadlag.sub ⟨fun a ↦ ((hf.isRightContinuous (⟨t₀, ht₀⟩ + a)).comp
    (continuous_const.add continuous_id).continuousWithinAt
    fun _ hb ↦ add_lt_add_right hb _).congr (fun _ _ ↦ rfl) rfl, fun a ↦ ?_⟩ IsCadlag.const
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (⟨t₀, ht₀⟩ + a)
  exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hb ↦ add_lt_add_right hb _⟩)⟩

private def upCrossingQ (a : ℝ) (g : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℚ≥0) (_ : a < g r), ENNReal.ofReal (r : ℝ)

private lemma upCrossingQ_lt_set (c : ℝ≥0∞) :
    {p : ℝ × (ℚ≥0 → ℝ) | upCrossingQ p.1 p.2 < c} =
      ⋃ r : {r : ℚ≥0 // ENNReal.ofReal (r : ℝ) < c}, {p : ℝ × (ℚ≥0 → ℝ) | p.1 < p.2 r.1} := by
  ext ⟨a, g⟩
  simp only [upCrossingQ, mem_ofPred_eq, iInf_lt_iff, mem_iUnion, exists_prop]
  exact ⟨fun ⟨r, hr, hrc⟩ ↦ ⟨⟨r, hrc⟩, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, hr, r.2⟩⟩

private lemma measurable_upCrossingQ_uncurry :
    Measurable (fun p : ℝ × (ℚ≥0 → ℝ) ↦ upCrossingQ p.1 p.2) :=
  measurable_of_Iio fun c ↦ by
    change MeasurableSet {p : ℝ × (ℚ≥0 → ℝ) | upCrossingQ p.1 p.2 < c}
    rw [upCrossingQ_lt_set]
    exact MeasurableSet.iUnion fun r ↦
      measurableSet_lt measurable_fst ((measurable_pi_apply r.1).comp measurable_snd)

private lemma measurable_upCrossingQ (a : ℝ) : Measurable (upCrossingQ a) :=
  measurable_upCrossingQ_uncurry.comp (measurable_const.prodMk measurable_id)

private lemma upCrossingQ_eq_firstUpCrossing {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (a : ℝ) :
    upCrossingQ a (fun r : ℚ≥0 ↦ f (r : ℝ)) = firstUpCrossing f a := by
  refine le_antisymm (le_sInf fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) (le_iInf₂ fun r hr ↦ ?_)
  · simp only [mem_ofPred_eq] at ht
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_cadlag_loc hf (NNReal.coe_nonneg t)) (f t - a) (sub_pos.mpr ht)
    obtain ⟨q, htq, hqlt⟩ := exists_rat_btwn
      (lt_min (lt_add_of_pos_right (t : ℝ) (NNReal.coe_pos.mpr hε))
        (lt_add_of_pos_right (t : ℝ) hδ))
    let r : ℚ≥0 := ⟨q, by exact_mod_cast (NNReal.coe_nonneg t).trans htq.le⟩
    have hrq : (r : ℝ) = (q : ℝ) := by simp [r]
    have hd := hc (show (t : ℝ) ≤ (r : ℝ) by linarith) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (r : ℝ) - t)]
      linarith [hrq, lt_of_lt_of_le hqlt (min_le_right _ _)])
    rw [Real.dist_eq] at hd
    refine (iInf₂_le r (by linarith [(abs_lt.mp hd).1])).trans ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg r), ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.mp (lt_of_lt_of_le (hrq.symm ▸ hqlt) (min_le_left _ _)).le
  · rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg r), firstUpCrossing_apply]
    exact sInf_le ⟨⟨(r : ℝ), NNRat.cast_nonneg r⟩, hr, rfl⟩

/-- At level `0`, every spectrally negative Lévy process with `ψ(θ) = q > 0` (`θ > 0`) satisfies
`𝔼[exp (-q τ_0^+)] = 1` (regularity of `0` for `(0, ∞)`). -/
theorem integral_exp_neg_firstUpCrossing_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    ∫ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) 0) : ℝ) ∂P = 1 := by
  have := h.isProbabilityMeasure
  have hmeas0 : Measurable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) 0)) :=
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp
        (measurable_const.mul (h.isLevyProcess.measurable_firstUpCrossing 0)))
  have hint0 : Integrable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) 0)) P :=
    Integrable.of_bound hmeas0.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hle1 : ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P ≤ 1 := by
    calc ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hint0 (integrable_const 1) fun ω ↦
            NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have hge1 : 1 ≤ ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-θ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ -θ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-θ)
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n ↦ ?_
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have ha : 0 < a := by positivity
    rw [← h.integral_exp_neg_firstUpCrossing_eq hq hθ hψθ ha]
    have hmeasa : Measurable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) a)) :=
      NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp
          (measurable_const.mul (h.isLevyProcess.measurable_firstUpCrossing a)))
    have hinta : Integrable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) a)) P :=
      Integrable.of_bound hmeasa.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    exact integral_mono hinta hint0 fun ω ↦
      NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
        (mul_le_mul_right (firstUpCrossing_mono_level (L · ω) ha.le) _))
  exact le_antisymm hle1 hge1

/-- Unified first-upward-passage Laplace transform for all `a ≥ 0`:
`𝔼[exp (-q τ_a^+)] = exp (-θ a)` whenever `ψ θ = q` with `q > 0` and `θ > 0`. -/
theorem integral_exp_neg_firstUpCrossing_eq_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    {q θ a : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (ha : 0 ≤ a) :
    ∫ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ) ∂P =
      Real.exp (-θ * a) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [mul_zero, Real.exp_zero]
    exact integral_exp_neg_firstUpCrossing_zero h hq hθ hψθ
  · exact h.integral_exp_neg_firstUpCrossing_eq hq hθ hψθ hpos

private lemma measurable_eval_stopping_pre {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (h : IsLevyProcess P L) {τ : Ω → ℝ≥0∞} (hτ : IsRightStoppingTime L τ)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable[levyFiltration L t]
      (fun ω ↦ if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
  let fn (n : ℕ) (ω : Ω) : ℝ :=
    if τ ω < ENNReal.ofReal t then
      L (min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n)) ω
    else 0
  have hfn_meas (n : ℕ) : Measurable[levyFiltration L t] (fn n) := by
    let E (m : ℕ) : Set Ω :=
      {ω | τ ω < ENNReal.ofReal t} ∩
        ({ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)} \
          {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)})
    have hE_meas (m : ℕ) : MeasurableSet[levyFiltration L t] (E m) := by
      have hsub1 : {ω | τ ω < ENNReal.ofReal t} ∩
          {ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)} =
          {ω | τ ω < ENNReal.ofReal (min t (((m : ℝ) + 1) / (2 : ℝ) ^ n))} := by
        ext ω; simp [ENNReal.ofReal_min]
      have hsub2 : {ω | τ ω < ENNReal.ofReal t} ∩
          {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)} =
          {ω | τ ω < ENNReal.ofReal (min t ((m : ℝ) / (2 : ℝ) ^ n))} := by
        ext ω; simp [ENNReal.ofReal_min]
      have hE_eq : E m =
          ({ω | τ ω < ENNReal.ofReal t} ∩
            {ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)}) \
          ({ω | τ ω < ENNReal.ofReal t} ∩
            {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)}) := by
        ext ω; simp only [E, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [hE_eq, hsub1, hsub2]
      exact (levyFiltration_mono L (min_le_left _ _) _ (hτ (le_min ht (by positivity)))).diff
        (levyFiltration_mono L (min_le_left _ _) _ (hτ (le_min ht (by positivity))))
    have hE_floor (m : ℕ) (ω : Ω) (hω : ω ∈ E m) :
        ⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ = m := by
      have hfin : τ ω ≠ ⊤ := (hω.1.trans ENNReal.ofReal_lt_top).ne
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2 : τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n) := hω.2.1
      have h1 : ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n) ≤ τ ω := not_lt.mp hω.2.2
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity),
        lt_div_iff₀ h2pos, mul_comm] at h2
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        div_le_iff₀ h2pos, mul_comm] at h1
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
    intro U hU
    have hpre : fn n ⁻¹' U =
        ({ω | τ ω < ENNReal.ofReal t}ᶜ ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' U) ∪
          ⋃ m : ℕ, E m ∩ (L (min t (((m : ℝ) + 1) / (2 : ℝ) ^ n)) ⁻¹' U) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
      by_cases hlt : τ ω < ENNReal.ofReal t
      · constructor
        · intro hmem
          right
          let m := ⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊
          have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hm1 : τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity),
              lt_div_iff₀ h2pos, mul_comm]
            exact Nat.lt_floor_add_one _
          have hm2 : ¬ τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n) := by
            rw [not_lt, ← ENNReal.ofReal_toReal hfin,
              ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, div_le_iff₀ h2pos, mul_comm]
            exact Nat.floor_le (by positivity)
          exact ⟨m, ⟨hlt, hm1, hm2⟩, by simpa [fn, hlt, m] using hmem⟩
        · rintro (⟨hnlt, _⟩ | ⟨m, hEm, hLm⟩)
          · exact absurd hlt hnlt
          · simpa [fn, hlt, hE_floor m ω hEm] using hLm
      · constructor
        · intro hmem
          left; exact ⟨hlt, by simpa [fn, hlt] using hmem⟩
        · rintro (⟨_, h0⟩ | ⟨m, hEm, _⟩)
          · simpa [fn, hlt] using h0
          · exact absurd hEm.1 hlt
    rw [hpre]
    refine ((hτ ht).compl.inter (measurable_const hU)).union (MeasurableSet.iUnion fun m ↦ ?_)
    exact (hE_meas m).inter
      (measurable_eval_levyFiltration L ⟨le_min ht (by positivity), min_le_left _ _⟩ hU)
  have hlim : Tendsto fn atTop
      (𝓝 fun ω ↦ if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
    refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    by_cases hlt : τ ω < ENNReal.ofReal t
    · simp only [fn, hlt, ↓reduceIte]
      have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
      have hτt : (τ ω).toReal < t :=
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
          (ENNReal.toReal_ofReal ht)
      have hge (n : ℕ) :
          (τ ω).toReal ≤ min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n) :=
        le_min hτt.le ((le_div_iff₀ (by positivity)).mpr
          (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le))
      have hlim_arg :
          Tendsto (fun n : ℕ ↦ min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n))
            atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hge⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (τ ω).toReal) hge fun n ↦ ?_
        refine (min_le_right _ _).trans ?_
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hfl := div_le_div_of_nonneg_right
          (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * (τ ω).toReal)) h2.le
        rw [mul_div_cancel_left₀ _ h2.ne'] at hfl
        rw [add_div, one_div]; linarith
      exact (continuousWithinAt_Ici_cadlag_loc (f := fun r ↦ L r ω) (h.isCadlag ω)
        ENNReal.toReal_nonneg).tendsto.comp hlim_arg
    · simp only [fn, hlt, ↓reduceIte]
      exact tendsto_const_nhds
  let _ : MeasurableSpace Ω := levyFiltration L t
  exact measurable_of_tendsto_metrizable hfn_meas hlim

private lemma hitting_factor_dyadic_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x : ℝ)
    (n : ℕ) (shift : ℝ) (hshift : 0 ≤ shift) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω in {ω | τ ω ≠ ⊤},
      expNegRealLoc q (τ ω + upCrossingQ
        (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n) (postShiftQ L τ ω)) ∂P =
    ∫ ω in {ω | τ ω ≠ ⊤},
      expNegRealLoc q (τ ω) *
        Real.exp (-Φq * (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)) ∂P := by
  intro τ Z Φq
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ : ψ Φq = q := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  have hτ_stop : IsRightStoppingTime L τ := by
    have hEq : τ = fun ω ↦ firstDownCrossing (fun s ↦ (0 : ℝ) + L s ω) (-x) := by
      ext ω; simp [τ]
    exact hEq ▸ hL.isRightStoppingTime_firstDownCrossing 0 (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have he_meas : Measurable (expNegRealLoc q) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hZ_ad (t : ℝ) (ht : 0 ≤ t) :
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0) := by
    have heq : (fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0) =
        fun ω ↦ (if τ ω < ENNReal.ofReal t then -x else 0) -
          (if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
      ext ω
      by_cases hlt : τ ω < ENNReal.ofReal t
      · simp only [hlt, ↓reduceIte, Z, downCrossingOvershoot_apply, τ]
      · simp only [hlt, ↓reduceIte, sub_self]
    rw [heq]
    exact (measurable_const.ite (hτ_stop ht) measurable_const).sub
      (measurable_eval_stopping_pre hL hτ_stop ht)
  have hτ_ad (t : ℝ) (ht : 0 ≤ t) :
      Measurable[levyFiltration L t] (fun ω ↦ min (τ ω) (ENNReal.ofReal t)) :=
    measurable_of_Iio fun c ↦ by
      change MeasurableSet[levyFiltration L t] {ω | min (τ ω) (ENNReal.ofReal t) < c}
      rcases le_or_gt c (ENNReal.ofReal t) with hct | htc
      · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = {ω | τ ω < c} by
          ext ω; simp only [mem_ofPred_eq, min_lt_iff]
          exact ⟨fun h1 ↦ h1.elim id fun h' ↦ absurd h' (not_lt_of_ge hct), Or.inl⟩,
          ← ENNReal.ofReal_toReal (hct.trans_lt ENNReal.ofReal_lt_top).ne]
        exact levyFiltration_mono L
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq (ENNReal.toReal_ofReal ht)) _
          (hτ_stop ENNReal.toReal_nonneg)
      · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = univ by
          ext ω; simp [(min_le_right _ _).trans_lt htc]]
        exact MeasurableSet.univ
  let E (m : ℕ) : Set Ω := {ω | τ ω ≠ ⊤ ∧ ⌊(2 : ℝ) ^ n * Z ω⌋₊ = m}
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    hfin_meas.inter
      ((measurable_const.mul hZ_meas).nat_floor (measurableSet_singleton m))
  have hE_disj : Pairwise (Disjoint on E) :=
    fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hE_union : {ω | τ ω ≠ ⊤} = ⋃ m : ℕ, E m := by ext ω; simp [E]
  let a (m : ℕ) : ℝ := ((m : ℝ) + shift) / (2 : ℝ) ^ n
  have ha_nn (m : ℕ) : 0 ≤ a m := by positivity
  let lhsF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω + upCrossingQ
      (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n) (postShiftQ L τ ω))
  let rhsF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω) *
      Real.exp (-Φq * (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n))
  have hlhs_int : Integrable lhsF P := by
    have hm : Measurable lhsF := he_meas.comp (hτ_meas.add
      (measurable_upCrossingQ_uncurry.comp
        ((((measurable_from_top.comp ((measurable_const.mul hZ_meas).nat_floor)).add_const
          shift).div_const _).prodMk (hL.measurable_postShiftQ hτ_meas))))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hrhs_int : Integrable rhsF P := by
    have hm : Measurable rhsF := (he_meas.comp hτ_meas).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (((measurable_from_top.comp ((measurable_const.mul hZ_meas).nat_floor)).add_const
          shift).div_const _)))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have hnn : 0 ≤ ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
      exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans
        (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
  rw [hE_union, integral_iUnion hE_meas hE_disj (hE_union ▸ hlhs_int.integrableOn),
    integral_iUnion hE_meas hE_disj (hE_union ▸ hrhs_int.integrableOn)]
  refine tsum_congr fun m ↦ ?_
  let Fm : Ω → ℝ := (E m).indicator (fun ω ↦ expNegRealLoc q (τ ω))
  have hFm_meas : Measurable Fm := (he_meas.comp hτ_meas).indicator (hE_meas m)
  have hFm_nn : ∀ ω, 0 ≤ Fm ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω
  have hFm_bd : ∀ ω, ‖Fm ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (hFm_nn ω)]
    exact indicator_le' (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      (fun _ _ ↦ zero_le_one) ω
  have hFm_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then Fm ω else 0) := by
    intro t ht
    let Zt : Ω → ℝ := fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0
    let Emt : Set Ω := {ω | τ ω < ENNReal.ofReal t} ∩ {ω | ⌊(2 : ℝ) ^ n * Zt ω⌋₊ = m}
    have hEmt_meas : MeasurableSet[levyFiltration L t] Emt := by
      let _ : MeasurableSpace Ω := levyFiltration L t
      exact (hτ_stop ht).inter
        ((measurable_const.mul (hZ_ad t ht)).nat_floor (measurableSet_singleton m))
    have heq : (fun ω ↦ if τ ω < ENNReal.ofReal t then Fm ω else 0) =
        Emt.indicator (fun ω ↦ expNegRealLoc q (min (τ ω) (ENNReal.ofReal t))) := by
      ext ω
      by_cases hlt : τ ω < ENNReal.ofReal t
      · have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
        by_cases hm : ⌊(2 : ℝ) ^ n * Z ω⌋₊ = m
        · have h1 : ω ∈ E m := ⟨hfin, hm⟩
          have h2 : ω ∈ Emt := ⟨hlt, by simpa [Zt, hlt] using hm⟩
          simp [Fm, hlt, indicator_of_mem h1, indicator_of_mem h2, min_eq_left hlt.le]
        · have h1 : ω ∉ E m := fun h' ↦ hm h'.2
          have h2 : ω ∉ Emt := fun h' ↦ hm (by simpa [Zt, hlt] using h'.2)
          simp [Fm, hlt, indicator_of_notMem h1, indicator_of_notMem h2]
      · have h2 : ω ∉ Emt := fun h' ↦ hlt h'.1
        simp [hlt, indicator_of_notMem h2]
    rw [heq]
    exact (he_meas.comp (hτ_ad t ht)).indicator hEmt_meas
  have hsm := hL.strongMarkov_integral_mul hτ_stop hFm_meas hFm_nn hFm_bd hFm_ad
    (H := fun g ↦ expNegRealLoc q (upCrossingQ (a m) g))
    (he_meas.comp (measurable_upCrossingQ (a m)))
  have hpost_val : ∫ ω, expNegRealLoc q (upCrossingQ (a m) (fun r : ℚ≥0 ↦ L (r : ℝ) ω)) ∂P =
      Real.exp (-Φq * a m) := by
    have hcongr : (fun ω ↦ expNegRealLoc q (upCrossingQ (a m) (fun r : ℚ≥0 ↦ L (r : ℝ) ω))) =
        fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) (a m)) := by
      ext ω; rw [upCrossingQ_eq_firstUpCrossing (f := fun r ↦ L r ω) (hL.isCadlag ω) (a m)]
    rw [hcongr]
    exact integral_exp_neg_firstUpCrossing_eq_of_nonneg h hq hΦ_pos hψΦ (ha_nn m)
  rw [hpost_val] at hsm
  have hL_eq : ∫ ω in E m, lhsF ω ∂P =
      ∫ ω in {ω | τ ω ≠ ⊤}, Fm ω * expNegRealLoc q (upCrossingQ (a m) (postShiftQ L τ ω)) ∂P := by
    rw [← integral_indicator (hE_meas m), ← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hEm : ω ∈ E m
    · rw [indicator_of_mem hEm, indicator_of_mem hEm.1]
      simp only [lhsF, Fm, a, indicator_of_mem hEm, hEm.2, expNegRealLoc, mul_add,
        ENNReal.expNeg_add, NNReal.coe_mul]
    · rw [indicator_of_notMem hEm]
      by_cases hfin : τ ω ≠ ⊤
      · rw [indicator_of_mem hfin]; simp [Fm, indicator_of_notMem hEm]
      · rw [indicator_of_notMem hfin]
  have hR_eq : ∫ ω in E m, rhsF ω ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, Fm ω ∂P) * Real.exp (-Φq * a m) := by
    rw [← integral_mul_const, ← integral_indicator (hE_meas m), ← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hEm : ω ∈ E m
    · rw [indicator_of_mem hEm, indicator_of_mem hEm.1]
      simp only [rhsF, Fm, a, indicator_of_mem hEm, hEm.2]
    · rw [indicator_of_notMem hEm]
      by_cases hfin : τ ω ≠ ⊤
      · rw [indicator_of_mem hfin]; simp [Fm, indicator_of_notMem hEm]
      · rw [indicator_of_notMem hfin]
  rw [hL_eq, hR_eq, hsm]

/-- **Strong-Markov overshoot factorization** (`eq:hitting_factor`): for a spectrally negative
Lévy process `L` with Laplace exponent `ψ` diverging to `+∞`, `q > 0`, `Φ_q = laplaceRightInverse
ψ q`, and `x ≥ 0`, the `q`-Laplace transform of the two-stage hitting time `τ^-_{-x} + τ^+_Z`
(first strict downcrossing of `-x` followed by upward return across the overshoot `Z`) factors as
`𝔼[1_{τ^-_{-x} < ∞} exp (-q τ^-_{-x}) exp (-Φ_q Z)]`. -/
theorem hitting_factor_overshoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω, (if τ ω ≠ ⊤ then
      ((ENNReal.expNeg (ENNReal.ofReal q *
        (τ ω + firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω))) :
          ℝ≥0) : ℝ)
      else 0) ∂P =
    ∫ ω, (if τ ω ≠ ⊤ then
      ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)
      else 0) ∂P := by
  intro τ Z Φq
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hτ_stop : IsRightStoppingTime L τ := by
    have hEq : τ = fun ω ↦ firstDownCrossing (fun s ↦ (0 : ℝ) + L s ω) (-x) := by
      ext ω; simp [τ]
    exact hEq ▸ hL.isRightStoppingTime_firstDownCrossing 0 (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have hZ_nn : ∀ ω, τ ω ≠ ⊤ → 0 ≤ Z ω := fun ω hfin ↦
    downCrossingOvershoot_nonneg (hL.isCadlag ω) hfin
  have he_meas : Measurable (expNegRealLoc q) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hup_eq (ω : Ω) (a : ℝ) :
      firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) a =
        upCrossingQ a (postShiftQ L τ ω) :=
    (upCrossingQ_eq_firstUpCrossing
      (isCadlag_shift_sub_loc (f := fun r ↦ L r ω) (hL.isCadlag ω) ENNReal.toReal_nonneg) a).symm
  let Zlo (n : ℕ) (ω : Ω) : ℝ := (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) / (2 : ℝ) ^ n
  let Zhi (n : ℕ) (ω : Ω) : ℝ := ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n
  have hZlo_meas (n : ℕ) : Measurable (Zlo n) :=
    (measurable_from_top.comp ((measurable_const.mul hZ_meas).nat_floor)).div_const _
  have hZhi_meas (n : ℕ) : Measurable (Zhi n) :=
    ((measurable_from_top.comp ((measurable_const.mul hZ_meas).nat_floor)).add_const _).div_const _
  let midF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω + upCrossingQ (Z ω) (postShiftQ L τ ω))
  let targetF : Ω → ℝ := fun ω ↦ expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω)
  have hmid_int : Integrable midF P := by
    have hm : Measurable midF := he_meas.comp (hτ_meas.add
      (measurable_upCrossingQ_uncurry.comp (hZ_meas.prodMk (hL.measurable_postShiftQ hτ_meas))))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hlhs_set : (∫ ω, (if τ ω ≠ ⊤ then
        ((ENNReal.expNeg (ENNReal.ofReal q *
          (τ ω + firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω))) :
            ℝ≥0) : ℝ)
        else 0) ∂P) = ∫ ω in {ω | τ ω ≠ ⊤}, midF ω ∂P := by
    rw [← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    split_ifs with hfin
    · rw [indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hfin)]
      simp only [midF, expNegRealLoc, hup_eq]
    · rw [indicator_of_notMem (show ω ∉ {ω | τ ω ≠ ⊤} from hfin)]
  have hrhs_set : (∫ ω, (if τ ω ≠ ⊤ then
        ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)
        else 0) ∂P) = ∫ ω in {ω | τ ω ≠ ⊤}, targetF ω ∂P := by
    rw [← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    split_ifs with hfin
    · rw [indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hfin)]
    · rw [indicator_of_notMem (show ω ∉ {ω | τ ω ≠ ⊤} from hfin)]
  rw [hlhs_set, hrhs_set]
  have hbound (n : ℕ) :
      (∫ ω in {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zhi n ω) ∂P) ≤
        ∫ ω in {ω | τ ω ≠ ⊤}, midF ω ∂P ∧
      ∫ ω in {ω | τ ω ≠ ⊤}, midF ω ∂P ≤
        ∫ ω in {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zlo n ω) ∂P := by
    have hlo_eq := hitting_factor_dyadic_step h htop hq x n 0 le_rfl
    have hhi_eq := hitting_factor_dyadic_step h htop hq x n 1 zero_le_one
    simp only [add_zero] at hlo_eq
    rw [← hhi_eq, ← hlo_eq]
    have hhi_int : Integrable (fun ω ↦
        expNegRealLoc q (τ ω + upCrossingQ (Zhi n ω) (postShiftQ L τ ω))) P := by
      have hm : Measurable (fun ω ↦
          expNegRealLoc q (τ ω + upCrossingQ (Zhi n ω) (postShiftQ L τ ω))) :=
        he_meas.comp (hτ_meas.add
          (measurable_upCrossingQ_uncurry.comp
            ((hZhi_meas n).prodMk (hL.measurable_postShiftQ hτ_meas))))
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    have hlo_int : Integrable (fun ω ↦
        expNegRealLoc q (τ ω + upCrossingQ (Zlo n ω) (postShiftQ L τ ω))) P := by
      have hm : Measurable (fun ω ↦
          expNegRealLoc q (τ ω + upCrossingQ (Zlo n ω) (postShiftQ L τ ω))) :=
        he_meas.comp (hτ_meas.add
          (measurable_upCrossingQ_uncurry.comp
            ((hZlo_meas n).prodMk (hL.measurable_postShiftQ hτ_meas))))
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    have hmono_up (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
        expNegRealLoc q (τ ω + upCrossingQ b (postShiftQ L τ ω)) ≤
          expNegRealLoc q (τ ω + upCrossingQ a (postShiftQ L τ ω)) := by
      rw [← hup_eq ω a, ← hup_eq ω b]
      exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (mul_le_mul_right
        (add_le_add_right (firstUpCrossing_mono_level _ hab) _) _))
    refine ⟨setIntegral_mono_on hhi_int.integrableOn hmid_int.integrableOn hfin_meas
        fun ω hfin ↦ ?_,
      setIntegral_mono_on hmid_int.integrableOn hlo_int.integrableOn hfin_meas fun ω hfin ↦ ?_⟩
    · refine hmono_up ω ?_
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
        (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)
    · refine hmono_up ω ?_
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
        (by rw [mul_comm]; exact Nat.floor_le (by positivity [hZ_nn ω hfin]))
  have hlim_shift (shift : ℝ) (hshift : 0 ≤ shift) :
      Tendsto (fun n : ℕ ↦ ∫ ω in {ω | τ ω ≠ ⊤},
        expNegRealLoc q (τ ω) *
          Real.exp (-Φq * (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)) ∂P)
        atTop (𝓝 (∫ ω in {ω | τ ω ≠ ⊤}, targetF ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((he_meas.comp hτ_meas).mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (((measurable_from_top.comp
          ((measurable_const.mul hZ_meas).nat_floor)).add_const shift).div_const _))))
        |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        have hnn : 0 ≤ ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans
          (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
      ?_
    filter_upwards [ae_restrict_mem hfin_meas] with ω hfin
    have hZ0 : 0 ≤ Z ω := hZ_nn ω hfin
    have harg : Tendsto (fun n : ℕ ↦ ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)
        atTop (𝓝 (Z ω)) := by
      have hlo_t : Tendsto (fun n : ℕ ↦ Z ω - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (Z ω)) := by
        simpa using (tendsto_const_nhds (x := Z ω)).sub
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      have hhi_t : Tendsto (fun n : ℕ ↦ Z ω + shift * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (Z ω)) := by
        simpa using (tendsto_const_nhds (x := Z ω)).add
          ((tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul shift)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t (fun n ↦ ?_) (fun n ↦ ?_)
      · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : (2 : ℝ) ^ n * Z ω < (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [add_div, sub_le_iff_le_add]
        have hdiv := div_le_div_of_nonneg_right h1.le h2.le
        rw [mul_div_cancel_left₀ _ h2.ne', add_div, one_div] at hdiv
        have hsh : 0 ≤ shift / (2 : ℝ) ^ n := by positivity
        linarith
      · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hfl := div_le_div_of_nonneg_right (Nat.floor_le (by positivity :
          0 ≤ (2 : ℝ) ^ n * Z ω)) h2.le
        rw [mul_div_cancel_left₀ _ h2.ne'] at hfl
        rw [add_div, div_eq_mul_inv (shift)]
        linarith
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (harg.const_mul (-Φq)))
  have hlim_hi := hlim_shift 1 zero_le_one
  have hlim_lo := hlim_shift 0 le_rfl
  simp only [add_zero] at hlim_lo
  exact le_antisymm
    (ge_of_tendsto' hlim_lo fun n ↦ (hbound n).2)
    (le_of_tendsto' hlim_hi fun n ↦ (hbound n).1)

end OvershootFactorization

/-! ### 3. Ivanovs's Identity and Hitting-Probability Representations -/

section IvanovsIdentity

/-- Strict-inequality (left-continuous) `q`-potential density
`u_{<}^{(q)}(x) = (Φ_q / q) e^{-Φ_q x} 𝔼[1_{I_{e_q} < x} e^{Φ_q I_{e_q}}]`.
On `(-∞, 0)` it agrees identically with `resolventDensity P L q Φq x`, while at `x = 0` it equals
the left limit `u^{(q)}(0-) = Φ'(q) - W^{(q)}(0)`. -/
def leftResolventDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (q Φq x : ℝ) : ℝ :=
  (Φq / q) * Real.exp (-Φq * x) *
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P

theorem leftResolventDensity_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (q Φq x : ℝ) :
    leftResolventDensity P L q Φq x =
      (Φq / q) * Real.exp (-Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by rfl

/-- Value of the resolvent density at `0`: `u^{(q)}(0) = (ψ'(Φ_q))⁻¹`. -/
theorem resolventDensity_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    resolventDensity P L q (laplaceRightInverse ψ q) 0 =
      (deriv ψ (laplaceRightInverse ψ q))⁻¹ := by
  set Φq := laplaceRightInverse ψ q
  have h1 := h.resolventDensity_of_pos htop hq zero_lt_one
  obtain ⟨_, hΦ_deriv⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [hΦ_deriv.deriv, mul_one] at h1
  have hrel : resolventDensity P L q Φq 1 =
      Real.exp (-Φq) * resolventDensity P L q Φq 0 := by
    rw [resolventDensity_def, resolventDensity_def]
    simp only [mul_one, mul_zero, Real.exp_zero, min_eq_left zero_le_one, min_self]
    ring
  rw [hrel] at h1
  exact mul_left_cancel₀ (Real.exp_ne_zero (-Φq)) (by linarith)

private lemma integral_exp_sInf_eq_inv_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    (laplaceRightInverse ψ q / q) *
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (laplaceRightInverse ψ q * sInf ((L · ω) '' Icc 0 t)) ∂P =
      (deriv ψ (laplaceRightInverse ψ q))⁻¹ := by
  set Φq := laplaceRightInverse ψ q
  have h0 := resolventDensity_zero h htop hq
  rw [resolventDensity_def, mul_zero, Real.exp_zero, mul_one, min_self] at h0
  rw [← h0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω) hn]

private lemma integrable_sInf_ind_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {Φq : ℝ} (hΦ : 0 ≤ Φq) {t : ℝ} (ht : 0 ≤ t)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    Integrable (fun ω ↦ if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) P := by
  have := hL.isProbabilityMeasure
  have hm := hL.measurable_sInf_Icc ht
  refine Integrable.of_bound
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hm)).ite (hm hAm)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht ω)
  · simp

private lemma integrableOn_outer_sInf_ind_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q Φq : ℝ} (hq : 0 < q) (hΦ : 0 ≤ Φq)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
  have := hL.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul hL.measurable_sInf_uncurry)).ite
      (hL.measurable_sInf_uncurry hAm) measurable_const
  have hint_meas : Measurable (fun t : ℝ ↦ ∫ ω,
      (if sInf ((L · ω) '' Icc 0 (max t 0)) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 (max t 0))) else 0) ∂P) := by
    have hnn : ∀ p : Ω × ℝ, 0 ≤ (if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) := fun _ ↦ by
      split_ifs <;> positivity
    convert ((ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left' (μ := P)).ennreal_toReal
      using 1
    ext t; dsimp only [Function.comp_apply]
    have hint_t := integrable_sInf_ind_loc hL hΦ (le_max_right t 0) hAm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun ω ↦ hnn (ω, t)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hnn (ω, t))]
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
      (volume.restrict (Ioi 0)) := by
    have hm_pre : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    refine (hm_pre.mul hint_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [max_eq_left ht.out.le]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hinner_nn : 0 ≤ ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
    integral_nonneg fun _ ↦ by split_ifs <;> positivity
  have hinner_le : (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
    calc (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono (integrable_sInf_ind_loc hL hΦ ht.out.le hAm)
            (integrable_const 1) fun ω ↦ by
          split_ifs
          · rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht.out.le ω)
          · exact zero_le_one
      _ = 1 := by simp
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hinner_nn)]
  exact mul_le_of_le_one_right (by positivity) hinner_le

/-- **Ivanovs's identity (`eq:Ivanovs_identity`) on `[0, ∞)`** via `leftResolventDensity`:
for every `q > 0`, `x ≥ 0`, and `q`-scale function `W`,
`W x = (ψ'(Φ_q))⁻¹ * (e^{Φ_q x} - ψ'(Φ_q) * leftResolventDensity P L q Φ_q (-x))`. -/
theorem ivanovs_identity_leftResolvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) {x : ℝ} (hx : 0 ≤ x) :
    let Φq := laplaceRightInverse ψ q
    W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) - deriv ψ Φq * leftResolventDensity P L q Φq (-x)) := by
  intro Φq
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW, canonicalScaleFunction_def,
    ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hx)), leftResolventDensity_def]
  have hneg : -Φq * -x = Φq * x := by ring
  rw [hneg]
  have hsum_inner (t : ℝ) (ht : 0 < t) :
      (∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    rw [← integral_add
      (by simpa only [mem_Ici] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Ici (-x)) measurableSet_Ici)
      (by simpa only [mem_Iio] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Iio (-x)) measurableSet_Iio)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hle : -x ≤ sInf ((L · ω) '' Icc 0 t)
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hsum_outer :
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    have hi1 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Ici] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Ici (-x)) measurableSet_Ici
    have hi2 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Iio] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Iio (-x)) measurableSet_Iio
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_add, hsum_inner t ht]
  have htot := integral_exp_sInf_eq_inv_deriv h htop hq
  have hcomb :
      (Φq / q) * Real.exp (Φq * x) *
          (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (Φq / q) * Real.exp (Φq * x) *
          (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    rw [← mul_add, hsum_outer]
    set J := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P
    calc (Φq / q) * Real.exp (Φq * x) * J
        = ((Φq / q) * J) * Real.exp (Φq * x) := by ring
      _ = (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by rw [htot]
  have hne : deriv ψ Φq ≠ 0 := hd_pos.ne'
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  linarith

/-- On `(-∞, 0)` (i.e. at `-x` for `x > 0`), `leftResolventDensity` and `resolventDensity`
coincide identically (continuity of `canonicalScaleFunction` forces `I_{e_q}` to have no atoms on
`(-∞, 0)`). -/
theorem leftResolventDensity_eq_resolventDensity_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    leftResolventDensity P L q (laplaceRightInverse ψ q) (-x) =
      resolventDensity P L q (laplaceRightInverse ψ q) (-x) := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  have hW_scale := isScaleFunction_canonicalScaleFunction h htop hq
  -- Evaluate `W(y_n)` for `y_n = x - x / (n + 2) ↑ x` and take the limit
  let yn (n : ℕ) : ℝ := x - x / ((n : ℝ) + 2)
  have hyn_pos (n : ℕ) : 0 < yn n := by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : x / ((n : ℝ) + 2) < x := div_lt_self hx h2
    dsimp [yn]; linarith
  have hyn_lt (n : ℕ) : yn n < x := by
    have : 0 < x / ((n : ℝ) + 2) := by positivity
    dsimp [yn]; linarith
  have hyn_lim : Tendsto yn atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1' : Tendsto (fun n : ℕ ↦ x * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1.const_mul x
      refine h1'.congr' (Eventually.of_forall fun n ↦ ?_)
      push_cast; ring
    simpa [yn] using tendsto_const_nhds.sub h0
  have hW_lim : Tendsto (fun n ↦ canonicalScaleFunction P L ψ q (yn n)) atTop
      (𝓝 (canonicalScaleFunction P L ψ q x)) := by
    have hcont := hW_scale.continuousOn.continuousWithinAt (show x ∈ Ici 0 from hx.le)
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyn_lim, ?_⟩)
    exact Eventually.of_forall fun n ↦ (hyn_pos n).le
  have hdom_lim : Tendsto (fun n ↦ canonicalScaleFunction P L ψ q (yn n)) atTop
      (𝓝 ((Φq / q) * Real.exp (Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)) := by
    have hrew (n : ℕ) : canonicalScaleFunction P L ψ q (yn n) =
        (Φq / q) * Real.exp (Φq * yn n) *
          ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
      rw [canonicalScaleFunction_def, ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (hyn_pos n).le)]
    simp_rw [hrew]
    refine ((Real.continuous_exp.continuousAt.tendsto.comp
      (hyn_lim.const_mul Φq)).const_mul (Φq / q)).mul ?_
    refine tendsto_integral_of_dominated_convergence (fun t ↦ q * Real.exp (-q * t))
      (fun n ↦ (integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le
        (A := Ici (-yn n)) measurableSet_Ici).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : 0 ≤ ∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
          integral_nonneg fun _ ↦ by split_ifs <;> positivity
        have hle1 : (∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
          calc _ ≤ ∫ _, (1 : ℝ) ∂P :=
                integral_mono (integrable_sInf_ind_loc hL hΦ_pos.le ht.out.le
                  (A := Ici (-yn n)) measurableSet_Ici) (integrable_const 1) fun ω ↦ by
                  split_ifs
                  · rw [Real.exp_le_one_iff]
                    exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
                  · exact zero_le_one
            _ = 1 := by simp
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
        exact mul_le_of_le_one_right (by positivity) hle1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (integrable_sInf_ind_loc hL hΦ_pos.le ht.out.le
        (A := Ici (-yn n)) measurableSet_Ici).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
        · simp)
      (ae_of_all _ fun ω ↦ ?_)
    set I := sInf ((L · ω) '' Icc 0 t)
    by_cases hgt : -x < I
    · have hev : ∀ᶠ n in atTop, -yn n ≤ I := by
        have hneg_lim : Tendsto (fun n ↦ -yn n) atTop (𝓝 (-x)) := hyn_lim.neg
        exact (hneg_lim.eventually (Iio_mem_nhds hgt)).mono fun _ hlt ↦ hlt.le
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [hgt, hn])
    · have hle : I ≤ -x := not_lt.mp hgt
      have hev : ∀ n : ℕ, ¬ (-yn n ≤ I) := fun n ↦ by linarith [hyn_lt n]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [hgt, hev n])
  have hW_strict : canonicalScaleFunction P L ψ q x =
      (Φq / q) * Real.exp (Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
    tendsto_nhds_unique hW_lim hdom_lim
  -- Add `resolventDensity` to `W(x)` and compare with `ivanovs_identity_leftResolvent`.
  have hsum_inner (t : ℝ) (ht : 0 < t) :
      (∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    rw [← integral_add
      (by simpa only [mem_Ioi] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Ioi (-x)) measurableSet_Ioi)
      (by simpa only [mem_Iic] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Iic (-x)) measurableSet_Iic)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hgt : -x < sInf ((L · ω) '' Icc 0 t)
    · simp [hgt, not_le.mpr hgt]
    · simp [hgt, le_of_not_gt hgt]
  have hsum_outer :
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    have hi1 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Ioi] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Ioi (-x)) measurableSet_Ioi
    have hi2 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Iic] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Iic (-x)) measurableSet_Iic
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_add, hsum_inner t ht]
  have htot := integral_exp_sInf_eq_inv_deriv h htop hq
  have hres_sum : canonicalScaleFunction P L ψ q x + resolventDensity P L q Φq (-x) =
      (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    rw [hW_strict, resolventDensity_def, min_eq_right (by linarith : -x ≤ 0),
      show -Φq * -x = Φq * x by ring, ← mul_add, hsum_outer]
    set J := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P
    calc (Φq / q) * Real.exp (Φq * x) * J
        = ((Φq / q) * J) * Real.exp (Φq * x) := by ring
      _ = (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by rw [htot]
  have hivan := ivanovs_identity_leftResolvent h htop hq hW_scale hx.le
  have hleft_sum : canonicalScaleFunction P L ψ q x + leftResolventDensity P L q Φq (-x) =
      (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    have hne : deriv ψ Φq ≠ 0 := hd_pos.ne'
    dsimp only at hivan
    rw [hivan, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    ring
  linarith

/-- **Ivanovs's identity (`eq:Ivanovs_identity`) on `(0, ∞)`**: for every spectrally negative Lévy
process `L` with Laplace exponent `ψ` diverging to `+∞`, `q > 0`, `x > 0`, and `q`-scale function
`W`, `W x = (ψ'(Φ_q))⁻¹ * (e^{Φ_q x} - ψ'(Φ_q) * u^{(q)}(-x))`. -/
theorem ivanovs_identity_resolvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) {x : ℝ} (hx : 0 < x) :
    let Φq := laplaceRightInverse ψ q
    W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) - deriv ψ Φq * resolventDensity P L q Φq (-x)) := by
  intro Φq
  rw [← leftResolventDensity_eq_resolventDensity_of_pos h htop hq hx]
  exact ivanovs_identity_leftResolvent h htop hq hW hx.le

/-- **Bounded-variation hitting-probability identity `(5.5)`** (`eq:hitting_bv_final`) on `[0, ∞)`
via `leftResolventDensity`: `ψ'(Φ_q) u_{<}^{(q)}(-x) = Ψ e^{G x} ν`. -/
theorem bv_hitting_prob_eq_leftResolvent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {L : ℝ → Ω → ℝ} {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 < q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 ≤ x) :
    let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * leftResolventDensity P L q Φq (-x) =
      bvPsiLim d lam q α T ⬝ᵥ
        (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
          bvNu d lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨hd_pos, _⟩ := hL.hasDerivAt_laplaceRightInverse htop hq
  have hW := isScaleFunction_canonicalScaleFunction hL htop hq
  have h1 := ivanovs_identity_leftResolvent hL htop hq hW hx
  have h2 := eq_bvScaleFunction_of_isScaleFunction hd hlam hq.le hME hd_pos hW hx
  rw [bvScaleFunction_of_nonneg d lam q α T hx] at h2
  dsimp only [ψ, Φq] at h1 h2 ⊢
  have heq : (deriv ψ Φq)⁻¹ *
        (Real.exp (Φq * x) - deriv ψ Φq * leftResolventDensity P L q Φq (-x)) =
      (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) -
        bvPsiLim d lam q α T ⬝ᵥ
          (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ bvNu d lam q α T)) :=
    h1.symm.trans h2
  have hcancel := mul_left_cancel₀ (inv_ne_zero hd_pos.ne') heq
  linarith

/-- **Bounded-variation hitting-probability identity `(5.5)`** (`eq:hitting_bv_final`) on `(0, ∞)`:
`ψ'(Φ_q) u^{(q)}(-x) = Ψ e^{G x} ν`. -/
theorem bv_hitting_prob_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 < q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 < x) :
    let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * resolventDensity P L q Φq (-x) =
      bvPsiLim d lam q α T ⬝ᵥ
        (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
          bvNu d lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T (-(T *ᵥ (1 : ι → ℝ)))
  rw [← leftResolventDensity_eq_resolventDensity_of_pos hL htop hq hx]
  exact bv_hitting_prob_eq_leftResolvent hd hlam hq hME hL hx.le

/-- **Unbounded-variation hitting-probability identity `(5.10)`** (`eq:hitting_ubv`) on `[0, ∞)`:
`ψ'(Φ_q) u^{(q)}(-x) = (e_1^-)ᵀ e^{G x} V` for all `x ≥ 0` (including `x = 0`, where both sides
equal `1`). -/
theorem uv_hitting_prob_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 < q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 ≤ x) :
    let ψ := meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * resolventDensity P L q Φq (-x) =
      uvBasisE1 ι ⬝ᵥ
        (NormedSpace.exp (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
          uvVecV d σ lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨hd_pos, _⟩ := hL.hasDerivAt_laplaceRightInverse htop hq
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [neg_zero, resolventDensity_zero hL htop hq, mul_inv_cancel₀ hd_pos.ne',
      zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    simp [uvBasisE1_def, uvVecV_def, dotProduct]
  · have hW := isScaleFunction_canonicalScaleFunction hL htop hq
    have h1 := ivanovs_identity_resolvent hL htop hq hW hx_pos
    have h2 := eq_uvScaleFunction_of_isScaleFunction hσ hlam hq.le hME hd_pos hW x hx
    rw [uvScaleFunction_of_nonneg d σ lam q α T hx] at h2
    dsimp only [ψ, Φq] at h1 h2 ⊢
    have heq : (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) - deriv ψ Φq * resolventDensity P L q Φq (-x)) =
        (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) -
          uvBasisE1 ι ⬝ᵥ
            (NormedSpace.exp
                (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
              uvVecV d σ lam q α T)) :=
      h1.symm.trans h2
    have hcancel := mul_left_cancel₀ (inv_ne_zero hd_pos.ne') heq
    linarith

end IvanovsIdentity

/-! ### 4. Theorem 5.3: Wiener–Hopf Factorization for Brownian Motion -/

section BrownianWienerHopf

/-- Identification of the paper's downward Wiener–Hopf rate `whOmega` with
`ProbabilityTheory.brownianWienerHopfOmega`. -/
theorem whOmega_eq_brownianWienerHopfOmega {σ : ℝ} (hσ : σ ≠ 0) (d lam q : ℝ) :
    whOmega σ d lam q = brownianWienerHopfOmega d σ (lam + q) := by
  have hsub := whOmega_sub_whEta hσ d lam q
  have hadd := whOmega_add_whEta hσ d lam q
  rw [brownianWienerHopfOmega_apply]
  have h2 : 2 * whOmega σ d lam q =
      2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) + d) / σ ^ 2) := by
    calc 2 * whOmega σ d lam q
        = (whOmega σ d lam q + whEta σ d lam q) + (whOmega σ d lam q - whEta σ d lam q) := by ring
      _ = 2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) / σ ^ 2 + 2 * d / σ ^ 2 := by
            rw [hadd, hsub]
      _ = 2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) + d) / σ ^ 2) := by ring
  linarith

/-- Identification of the paper's upward Wiener–Hopf rate `whEta` with
`ProbabilityTheory.brownianWienerHopfEta`. -/
theorem whEta_eq_brownianWienerHopfEta {σ : ℝ} (hσ : σ ≠ 0) (d lam q : ℝ) :
    whEta σ d lam q = brownianWienerHopfEta d σ (lam + q) := by
  have hsub := whOmega_sub_whEta hσ d lam q
  have hadd := whOmega_add_whEta hσ d lam q
  rw [brownianWienerHopfEta_apply]
  have h2 : 2 * whEta σ d lam q =
      2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) - d) / σ ^ 2) := by
    calc 2 * whEta σ d lam q
        = (whOmega σ d lam q + whEta σ d lam q) - (whOmega σ d lam q - whEta σ d lam q) := by ring
      _ = 2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) / σ ^ 2 - 2 * d / σ ^ 2 := by
            rw [hadd, hsub]
      _ = 2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) - d) / σ ^ 2) := by ring
  linarith

/-- **Theorem 5.3 (Wiener–Hopf factorization for Brownian motion, `eq:wiener_hopf_factors`)**:
for a filtered Brownian motion `B` with continuous paths, drift `d`, volatility `σ ≠ 0`, an a.s.
finite stopping time `U`, and an independent `Exp(λ + q)` horizon `E` (`λ + q > 0`), the stage
drop `W_U - min_{[0, E]} W_{U + t}` and stage rise `W_{U + E} - min_{[0, E]} W_{U + t}` are
independent exponential random variables with rates `whOmega σ d lam q` and `whEta σ d lam q`,
and the pair is independent of the stopped `σ`-algebra `hU.measurableSpace`. -/
theorem theorem_wienerHopf_brownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U)
    (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤) (d : ℝ) {σ lam q : ℝ} (hσ : σ ≠ 0) (hlq : 0 < lam + q)
    {E : Ω → ℝ} (hE_meas : Measurable E) (hE : HasLaw E (expMeasure (lam + q)) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) U E) (expMeasure (whOmega σ d lam q)) P ∧
      HasLaw (brownianStageRise (driftedBrownian d σ B) U E) (expMeasure (whEta σ d lam q)) P ∧
      IndepFun (brownianStageDrop (driftedBrownian d σ B) U E)
        (brownianStageRise (driftedBrownian d σ B) U E) P ∧
      Indep
        (MeasurableSpace.comap
          (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                    brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
        hU.measurableSpace P := by
  rw [whOmega_eq_brownianWienerHopfOmega hσ, whEta_eq_brownianWienerHopfEta hσ]
  exact ⟨hB.hasLaw_brownianStageDrop hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    hB.hasLaw_brownianStageRise hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    hB.indepFun_brownianStageDrop_rise hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    (hB.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hlq hE_meas hE hindep).2⟩

/-- Natural-filtration specialization of `theorem_wienerHopf_brownianMotion`. -/
theorem theorem_wienerHopf_brownianMotion_natural {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0}
    (hU : IsStoppingTime (Filtration.natural B fun t ↦ (hmeas t).stronglyMeasurable) U)
    (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤) (d : ℝ) {σ lam q : ℝ} (hσ : σ ≠ 0) (hlq : 0 < lam + q)
    {E : Ω → ℝ} (hE_meas : Measurable E) (hE : HasLaw E (expMeasure (lam + q)) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) U E) (expMeasure (whOmega σ d lam q)) P ∧
      HasLaw (brownianStageRise (driftedBrownian d σ B) U E) (expMeasure (whEta σ d lam q)) P ∧
      IndepFun (brownianStageDrop (driftedBrownian d σ B) U E)
        (brownianStageRise (driftedBrownian d σ B) U E) P ∧
      Indep
        (MeasurableSpace.comap
          (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                    brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
        hU.measurableSpace P := by
  let hsm : ∀ t, StronglyMeasurable (B t) := fun t ↦ (hmeas t).stronglyMeasurable
  have hfilt : TauCeti.Probability.IsFilteredPreBrownianReal (Filtration.natural B hsm) B P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hsm
  have hle : (⨆ t, Filtration.natural B hsm t) ≤
      MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
    refine iSup_le fun t ↦ ?_
    rw [Filtration.natural_eq_comap]
    have hcomp : (fun ω (j : Set.Iic t) ↦ B j ω) =
        (fun (γ : ℝ≥0 → ℝ) (j : Set.Iic t) ↦ γ j) ∘ (fun ω u ↦ B u ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun j : Set.Iic t ↦ measurable_pi_apply j.1).comap_le
  exact theorem_wienerHopf_brownianMotion hfilt hcont hU hU_fin d hσ hlq hE_meas hE
    (indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ _ |>.mp hindep) hle)

end BrownianWienerHopf

end Papers.arxiv_2604_08889
