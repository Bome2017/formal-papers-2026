module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.CardinalityConstrained.Basic
public import PaperLib.Optimization.FirstOrder.FixedPointProximity
public import Papers.arxiv_2604_15416.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Unbiased Stochastic Sign Operator and Sign Conversion Framework

Formalization of `def:stochastic-sign`, `prop:unbiased-sign`, variance/SNR formulas
(`arxiv.tex:636`), `alg:sign-conversion`, `prop:unbiased-sign-conversion`,
`alg:practical-stosignsgd`, and supporting algorithms in §B.4 and §B.6 (`arXiv:2604.15416v2`).

## Source correspondence

- Section 2.2 (`arxiv.tex:90-127`): `\label{def:stochastic-sign}`, `\label{prop:unbiased-sign}`.
- Section 3 (`arxiv.tex:234-247`, `513-528`, `636`): `\label{alg:practical-stosignsgd}`,
  `\label{alg:sign-conversion}`, variance/SNR identities.
- Appendix B.4 & B.6 (`arxiv.tex:1019-1028`, `1074-1194`): `\label{prop:unbiased-sign-conversion}`,
  `alg:practical-signsgd`–`alg:stosignsgdv2`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_15416

/-! ### Product uniform measure on `[-1, 1]^d` -/

section UnifCube

private lemma isProb_unif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Product uniform probability measure on `[-1, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unifCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (WithLp.toLp 2)
    (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1)

scoped instance isProbabilityMeasure_unifCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unifCubeMeasure d) := by
  have := isProb_unif
  rw [unifCubeMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2
    inferInstance

theorem measurePreserving_coord_unifCubeMeasure (d : ℕ) (i : Fin d) :
    MeasurePreserving (fun n : EuclideanSpace ℝ (Fin d) ↦ n i)
      (unifCubeMeasure d) (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have := isProb_unif
  refine ⟨(PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable, ?_⟩
  rw [unifCubeMeasure, Measure.map_map (g := fun n : EuclideanSpace ℝ (Fin d) ↦ n i)
    (f := WithLp.toLp 2) (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
    (WithLp.measurable_toLp 2 _)]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1) i).map_eq

theorem hasLaw_coord_unifCubeMeasure (d : ℕ) (i : Fin d) :
    HasLaw (fun n : EuclideanSpace ℝ (Fin d) ↦ n i)
      (TauCeti.Probability.uniformMeasure (-1) 1) (unifCubeMeasure d) :=
  (measurePreserving_coord_unifCubeMeasure d i).hasLaw

/-- Coordinate marginal expectation under `unifCubeMeasure d`. -/
theorem integral_coord_unifCubeMeasure {d : ℕ} (i : Fin d) (φ : ℝ → ℝ) :
    ∫ n, φ (n i) ∂(unifCubeMeasure d) =
      ∫ u, φ u ∂(TauCeti.Probability.uniformMeasure (-1) 1) := by
  have := isProb_unif
  rcases d with _ | k
  · exact i.elim0
  let μ₀ := TauCeti.Probability.uniformMeasure (-1) 1
  let e₁ := MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
  have he₁ : MeasurePreserving e₁ (Measure.pi fun _ ↦ μ₀) (unifCubeMeasure (k + 1)) :=
    ⟨e₁.measurable, rfl⟩
  have he₂ := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₀) i).symm
  rw [← he₁.integral_comp' (fun n ↦ φ (n i)), ← he₂.integral_comp']
  have hcomp : (fun z : ℝ × (Fin k → ℝ) ↦ φ ((e₁ (e₂.symm z)) i)) =
      fun z : ℝ × (Fin k → ℝ) ↦ φ z.1 * (1 : ℝ) := by ext z; simp [e₁, e₂]
  change ∫ z : ℝ × (Fin k → ℝ), φ ((e₁ (e₂.symm z)) i) ∂(μ₀.prod (Measure.pi fun _ ↦ μ₀)) =
    ∫ u, φ u ∂μ₀
  rw [hcomp, MeasureTheory.integral_prod_mul (μ := μ₀) (ν := Measure.pi fun _ : Fin k ↦ μ₀)
    φ (fun _ : Fin k → ℝ ↦ (1 : ℝ))]
  simp

theorem unifCubeMeasure_ae_mem_Icc (d : ℕ) :
    ∀ᵐ n ∂(unifCubeMeasure d), ∀ i : Fin d, n i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_all_iff]; intro i
  have hmem : ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure (-1) 1), u ∈ Set.Icc (-1 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h
  rw [ae_iff] at hmem ⊢
  rw [show {n : EuclideanSpace ℝ (Fin d) | ¬ n i ∈ Set.Icc (-1 : ℝ) 1} =
      (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
    (measurePreserving_coord_unifCubeMeasure d i).measure_preimage
      measurableSet_Icc.compl.nullMeasurableSet]
  simpa [Set.compl_def] using hmem

end UnifCube

/-! ### Stochastic sign operator (`def:stochastic-sign`) -/

section StochasticSignOp

/-- **Stochastic sign operator (`def:stochastic-sign`)**:
`S_G(x)(n)_i = Real.sign (x_i + G_i * n_i)`. -/
def stochasticSign {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Real.sign (x i + G i * n i)
theorem stochasticSign_def {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) :
    stochasticSign G x n = WithLp.toLp 2 fun i ↦ Real.sign (x i + G i * n i) := by rfl
@[simp] theorem stochasticSign_apply {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stochasticSign G x n i = Real.sign (x i + G i * n i) := by rfl

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 from rfl]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem measurable_stochasticSign {d : ℕ} :
    Measurable fun p :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stochasticSign p.1 p.2.1 p.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [show (fun p : E × E × E ↦ stochasticSign p.1 p.2.1 p.2.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦ Real.sign (p.2.1 i + p.1 i * p.2.2 i) from rfl]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  have hc : Measurable (fun v : E ↦ v i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  exact measurable_real_sign.comp
    ((hc.comp measurable_snd.fst).add ((hc.comp measurable_fst).mul (hc.comp measurable_snd.snd)))

theorem measurable_stochasticSign_right {d : ℕ} (G x : EuclideanSpace ℝ (Fin d)) :
    Measurable (stochasticSign G x) :=
  measurable_stochasticSign.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem abs_stochasticSign_le_one {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |stochasticSign G x n i| ≤ 1 := by
  rw [stochasticSign_apply]
  rcases Real.sign_apply_eq (x i + G i * n i) with h | h | h <;> norm_num [h]

theorem lpNorm_top_stochasticSign_le_one {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm ⊤ (stochasticSign G x n) ≤ 1 :=
  (lpNorm_top_le_iff zero_le_one).2 (abs_stochasticSign_le_one G x n)

theorem stochasticSign_sq_le_one {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (stochasticSign G x n i) ^ 2 ≤ 1 := by
  have h := abs_stochasticSign_le_one G x n i
  nlinarith [abs_nonneg (stochasticSign G x n i), sq_abs (stochasticSign G x n i)]

theorem mul_stochasticSign_sq_le {d : ℕ} (G x n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (G i * stochasticSign G x n i) ^ 2 ≤ (G i) ^ 2 := by
  rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (stochasticSign_sq_le_one G x n i)

theorem integrable_stochasticSign_coord {d : ℕ} (G x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun n ↦ stochasticSign G x n i) (unifCubeMeasure d) := by
  refine Integrable.of_bound ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
    (measurable_stochasticSign_right G x)).aestronglyMeasurable 1 (ae_of_all _ fun n ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_stochasticSign_le_one G x n i

theorem integrable_stochasticSign {d : ℕ} (G x : EuclideanSpace ℝ (Fin d)) :
    Integrable (stochasticSign G x) (unifCubeMeasure d) :=
  (integrable_piLp_iff (q := 2)).2 (integrable_stochasticSign_coord G x)

end StochasticSignOp

/-! ### Coordinate probabilities and unbiasedness (`prop:unbiased-sign`) -/

section Unbiasedness

private lemma sign_eq_one_iff {r : ℝ} : Real.sign r = 1 ↔ 0 < r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · exact ⟨fun h1 ↦ absurd h1 (by rw [Real.sign_of_neg h]; norm_num), fun hr ↦ absurd hr h.not_gt⟩
  · simp
  · simp [Real.sign_of_pos h, h]

private lemma sign_eq_neg_one_iff {r : ℝ} : Real.sign r = -1 ↔ r < 0 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · simp [Real.sign_of_neg h, h]
  · simp
  · exact ⟨fun h1 ↦ absurd h1 (by rw [Real.sign_of_pos h]; norm_num), fun hr ↦ absurd hr h.not_gt⟩

theorem prob_stochasticSign_pos {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 < G i) (hx : |x i| ≤ G i) :
    (unifCubeMeasure d).real {n | stochasticSign G x n i = 1} = (G i + x i) / (2 * G i) := by
  have hbd : -1 ≤ -x i / G i := by rw [le_div_iff₀ hG, neg_one_mul]; linarith [(abs_le.1 hx).2]
  have h1mx : -x i / G i ≤ 1 := by rw [div_le_one hG]; linarith [(abs_le.1 hx).1]
  have hset : {n : EuclideanSpace ℝ (Fin d) | stochasticSign G x n i = 1} =
      (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) ⁻¹' Set.Ioi (-x i / G i) := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, stochasticSign_apply,
      sign_eq_one_iff]
    rw [div_lt_iff₀ hG]; constructor <;> intro h <;> linarith
  have hinter : Set.Ioi (-x i / G i) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-x i / G i) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt hbd h1, h2⟩⟩
  rw [hset, Measure.real, (measurePreserving_coord_unifCubeMeasure d i).measure_preimage
      measurableSet_Ioi.nullMeasurableSet,
    TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  norm_num only
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by linarith [h1mx]),
    show (1 - -x i / G i) = (G i + x i) / G i by field_simp; ring]
  field_simp

theorem prob_stochasticSign_neg {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 < G i) (hx : |x i| ≤ G i) :
    (unifCubeMeasure d).real {n | stochasticSign G x n i = -1} = (G i - x i) / (2 * G i) := by
  have hbd : -x i / G i ≤ 1 := by rw [div_le_one hG]; linarith [(abs_le.1 hx).1]
  have hnn : 0 ≤ (G i - x i) / (2 * G i) :=
    div_nonneg (by linarith [(abs_le.1 hx).2]) (by linarith)
  have hset : {n : EuclideanSpace ℝ (Fin d) | stochasticSign G x n i = -1} =
      (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) ⁻¹' Set.Iio (-x i / G i) := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, stochasticSign_apply,
      sign_eq_neg_one_iff]
    rw [lt_div_iff₀ hG]; constructor <;> intro h <;> linarith
  rw [hset, Measure.real, (measurePreserving_coord_unifCubeMeasure d i).measure_preimage
      measurableSet_Iio.nullMeasurableSet,
    TauCeti.Probability.uniformMeasure_Iio (by norm_num : (-1 : ℝ) < 1) hbd]
  norm_num only
  rw [show (-x i / G i - -1) / 2 = (G i - x i) / (2 * G i) by field_simp; ring,
    ENNReal.toReal_ofReal hnn]

/-- **Unbiasedness of stochastic sign (`prop:unbiased-sign`)**:
for `0 ≤ G_i` and `|x_i| ≤ G_i`, `E[S_G(x)_i] = x_i / G_i`. -/
theorem integral_stochasticSign_coord {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 ≤ G i) (hx : |x i| ≤ G i) :
    ∫ n, stochasticSign G x n i ∂(unifCubeMeasure d) = x i / G i := by
  rcases hG.eq_or_lt with hG0 | hGpos
  · simp [← hG0, abs_nonpos_iff.1 (hx.trans hG0.symm.le)]
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) := {n | stochasticSign G x n i = 1}
  let S₂ : Set (EuclideanSpace ℝ (Fin d)) := {n | stochasticSign G x n i = -1}
  have hc : Measurable fun n : EuclideanSpace ℝ (Fin d) ↦ stochasticSign G x n i :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (measurable_stochasticSign_right G x)
  have hm₁ : MeasurableSet S₁ := measurableSet_eq_fun hc measurable_const
  have hm₂ : MeasurableSet S₂ := measurableSet_eq_fun hc measurable_const
  have hdecomp : (fun n : EuclideanSpace ℝ (Fin d) ↦ stochasticSign G x n i) =
      fun n ↦ S₁.indicator 1 n - S₂.indicator 1 n := by
    ext n; simp only [S₁, S₂, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      stochasticSign_apply]
    rcases Real.sign_apply_eq (x i + G i * n i) with h | h | h <;> simp [h] <;> norm_num
  rw [hdecomp, integral_sub (f := fun n ↦ S₁.indicator 1 n) (g := fun n ↦ S₂.indicator 1 n)
      ((integrable_const (1 : ℝ)).indicator hm₁) ((integrable_const (1 : ℝ)).indicator hm₂),
    integral_indicator_one hm₁, integral_indicator_one hm₂,
    prob_stochasticSign_pos hGpos hx, prob_stochasticSign_neg hGpos hx]
  field_simp; ring

/-- Scaled coordinatewise unbiasedness: for `|x_i| ≤ G_i`, `E[G_i * S_G(x)_i] = x_i`. -/
theorem integral_mul_stochasticSign_coord {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hx : |x i| ≤ G i) : ∫ n, G i * stochasticSign G x n i ∂(unifCubeMeasure d) = x i := by
  have hG : 0 ≤ G i := (abs_nonneg _).trans hx
  rw [integral_const_mul, integral_stochasticSign_coord hG hx]
  rcases hG.eq_or_lt with hG0 | hGpos
  · simp [← hG0, abs_nonpos_iff.1 (hx.trans hG0.symm.le)]
  · field_simp

/-- Vector-valued unbiasedness: for `∀ i, |x_i| ≤ G_i`, `E[G ⊙ S_G(x)] = x`. -/
theorem integral_mul_stochasticSign {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, |x i| ≤ G i) :
    ∫ n, WithLp.toLp 2 (fun i ↦ G i * stochasticSign G x n i) ∂(unifCubeMeasure d) = x := by
  refine PiLp.ext fun i ↦ ?_
  rw [MeasureTheory.eval_integral_piLp
    (fun j ↦ (integrable_stochasticSign_coord G x j).const_mul (G j)) i]
  exact integral_mul_stochasticSign_coord (hx i)

theorem integral_stochasticSign_coord_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {n : Ω → EuclideanSpace ℝ (Fin d)}
    (hn : HasLaw n (unifCubeMeasure d) P) {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 ≤ G i) (hx : |x i| ≤ G i) : ∫ ω, stochasticSign G x (n ω) i ∂P = x i / G i := by
  change P[(fun u ↦ stochasticSign G x u i) ∘ n] = x i / G i
  rw [hn.integral_comp (integrable_stochasticSign_coord G x i).aestronglyMeasurable]
  exact integral_stochasticSign_coord hG hx

theorem integral_mul_stochasticSign_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {n : Ω → EuclideanSpace ℝ (Fin d)}
    (hn : HasLaw n (unifCubeMeasure d) P) {G x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, |x i| ≤ G i) :
    ∫ ω, WithLp.toLp 2 (fun i ↦ G i * stochasticSign G x (n ω) i) ∂P = x := by
  have hmeas : AEStronglyMeasurable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i ↦ G i * stochasticSign G x u i))
      (unifCubeMeasure d) :=
    ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦
      measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (measurable_stochasticSign_right G x)))).aestronglyMeasurable
  change P[(fun u ↦ WithLp.toLp 2 (fun i ↦ G i * stochasticSign G x u i)) ∘ n] = x
  rw [hn.integral_comp hmeas]
  exact integral_mul_stochasticSign hx

end Unbiasedness

/-! ### Variance and signal-to-noise ratio formulas (`arxiv.tex:636`) -/

section VarianceSNR

/-- Squared root-mean-square norm `‖r‖_RMS^2 = (1 / d) ∑_i r_i^2`. -/
def rmsSq {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) : ℝ := (∑ i : Fin d, (r i) ^ 2) / d
theorem rmsSq_def {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    rmsSq r = (∑ i : Fin d, (r i) ^ 2) / d := by rfl
theorem rmsSq_nonneg {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) : 0 ≤ rmsSq r :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg d)

/-- Root-mean-square norm `‖r‖_RMS = √((1 / d) ∑_i r_i^2)`. -/
def rmsNorm {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt (rmsSq r)
theorem rmsNorm_def {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    rmsNorm r = Real.sqrt (rmsSq r) := by rfl
theorem rmsNorm_nonneg {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) : 0 ≤ rmsNorm r := Real.sqrt_nonneg _
theorem sq_rmsNorm {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) : (rmsNorm r) ^ 2 = rmsSq r :=
  Real.sq_sqrt (rmsSq_nonneg r)

private lemma uniformMeasure_singleton_eq_zero (c : ℝ) :
    TauCeti.Probability.uniformMeasure (-1) 1 {c} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hle : volume ({c} ∩ Set.Ioc (-1 : ℝ) 1) ≤ volume ({c} : Set ℝ) :=
    measure_mono Set.inter_subset_left
  rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle; simp [hle]

theorem integral_stochasticSign_sq_coord {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 < G i) : ∫ n, (stochasticSign G x n i) ^ 2 ∂(unifCubeMeasure d) = 1 := by
  have hae_ne : ∀ᵐ n ∂(unifCubeMeasure d), n i ≠ -x i / G i := by
    rw [ae_iff, show {n : EuclideanSpace ℝ (Fin d) | ¬ n i ≠ -x i / G i} =
        (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) ⁻¹' {-x i / G i} from by ext n; simp,
      (measurePreserving_coord_unifCubeMeasure d i).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet, uniformMeasure_singleton_eq_zero]
  have hae : (fun n ↦ (stochasticSign G x n i) ^ 2) =ᵐ[unifCubeMeasure d] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_ne] with n hn
    have hne : x i + G i * n i ≠ 0 := fun h0 ↦ hn (by field_simp [hG.ne']; linarith)
    rcases Real.sign_apply_eq_of_ne_zero _ hne with h | h <;> simp [h]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Coordinatewise variance of the stochastic sign operator (`arxiv.tex:636`). -/
theorem variance_stochasticSign_coord {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hG : 0 < G i) (hx : |x i| ≤ G i) :
    ∫ n, (stochasticSign G x n i - x i / G i) ^ 2 ∂(unifCubeMeasure d) = 1 - (x i / G i) ^ 2 := by
  let r : ℝ := x i / G i
  have hint_sq : Integrable (fun n ↦ (stochasticSign G x n i) ^ 2) (unifCubeMeasure d) :=
    Integrable.of_bound ((integrable_stochasticSign_coord G x i).aestronglyMeasurable.pow 2) 1
      (ae_of_all _ fun n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact stochasticSign_sq_le_one G x n i)
  have hint_lin := (integrable_stochasticSign_coord G x i).const_mul (2 * r)
  have hexp : (fun n ↦ (stochasticSign G x n i - r) ^ 2) =
      fun n ↦ ((stochasticSign G x n i) ^ 2 - 2 * r * stochasticSign G x n i) + r ^ 2 := by
    ext n; ring
  rw [show x i / G i = r from rfl, hexp,
    integral_add (f := fun n ↦ (stochasticSign G x n i) ^ 2 - 2 * r * stochasticSign G x n i)
      (g := fun _ ↦ r ^ 2) (hint_sq.sub hint_lin) (integrable_const (r ^ 2)),
    integral_sub (f := fun n ↦ (stochasticSign G x n i) ^ 2)
      (g := fun n ↦ 2 * r * stochasticSign G x n i) hint_sq hint_lin,
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_stochasticSign_sq_coord hG, integral_stochasticSign_coord hG.le hx]
  ring

theorem integral_scaled_stochasticSign_sub_sq_le {d : ℕ} {G x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, |x i| ≤ G i) (i : Fin d) :
    ∫ n, (G i * stochasticSign G x n i - x i) ^ 2 ∂(unifCubeMeasure d) ≤
      (G i) ^ 2 - (x i) ^ 2 := by
  have hG : 0 ≤ G i := (abs_nonneg _).trans (hx i)
  rcases hG.eq_or_lt with hG0 | hGpos
  · simp [← hG0, abs_nonpos_iff.1 ((hx i).trans hG0.symm.le)]
  have heq : (fun n ↦ (G i * stochasticSign G x n i - x i) ^ 2) =
      fun n ↦ (G i) ^ 2 * (stochasticSign G x n i - x i / G i) ^ 2 := by
    ext n
    rw [← show G i * (stochasticSign G x n i - x i / G i) = G i * stochasticSign G x n i - x i
        by field_simp [hGpos.ne'], mul_pow]
  rw [heq, integral_const_mul, variance_stochasticSign_coord hGpos (hx i)]
  exact le_of_eq (by field_simp [hGpos.ne'])

/-- Total variance formula (`arxiv.tex:636`): `∑_i Var([S_G(x)]_i) = d * (1 - ‖r‖_RMS^2)`. -/
theorem variance_stochasticSign_total {d : ℕ} (hd : 0 < d) {G x : EuclideanSpace ℝ (Fin d)}
    (hG : ∀ i : Fin d, 0 < G i) (hx : ∀ i : Fin d, |x i| ≤ G i) :
    ∑ i : Fin d, ∫ n, (stochasticSign G x n i - x i / G i) ^ 2 ∂(unifCubeMeasure d) =
      (d : ℝ) * (1 - rmsSq (WithLp.toLp 2 fun i ↦ x i / G i)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [fun i ↦ variance_stochasticSign_coord (hG i) (hx i)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, rmsSq_def]
  change (d : ℝ) - ∑ i : Fin d, (x i / G i) ^ 2 =
    (d : ℝ) * (1 - (∑ i : Fin d, (x i / G i) ^ 2) / d)
  field_simp [hd_ne]

end VarianceSNR

/-! ### Unbiased sign conversion framework and practical algorithms -/

section SignConversion

/-- Coordinatewise division `u / v`. -/
def hadamardDiv {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u i / v i
theorem hadamardDiv_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardDiv u v = WithLp.toLp 2 fun i ↦ u i / v i := by rfl
@[simp] theorem hadamardDiv_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardDiv u v i = u i / v i := by rfl

/-- Coordinatewise absolute value `|u|`. -/
def coordAbs {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ |u i|
theorem coordAbs_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    coordAbs u = WithLp.toLp 2 fun i ↦ |u i| := by rfl
@[simp] theorem coordAbs_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordAbs u i = |u i| := by rfl

/-- Choice I in `alg:sign-conversion`: `x - η (m / σ) - η λ x`. -/
def generalOptimizerStep {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - η • hadamardDiv m σ - η • (lam • x)
theorem generalOptimizerStep_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m : EuclideanSpace ℝ (Fin d)) :
    generalOptimizerStep x η lam σ m = x - η • hadamardDiv m σ - η • (lam • x) := by rfl
@[simp] theorem generalOptimizerStep_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    generalOptimizerStep x η lam σ m i = x i - η * (m i / σ i) - η * (lam * x i) := by rfl

/-- Choice II in `alg:sign-conversion`: `x - η S_σ(m)(n) - η λ x`. -/
def signConversionStep {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - η • stochasticSign σ m n - η • (lam • x)
theorem signConversionStep_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m n : EuclideanSpace ℝ (Fin d)) :
    signConversionStep x η lam σ m n = x - η • stochasticSign σ m n - η • (lam • x) := by rfl
@[simp] theorem signConversionStep_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    (σ m n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signConversionStep x η lam σ m n i =
      x i - η * Real.sign (m i + σ i * n i) - η * (lam * x i) := by rfl

/-- Vector expectation identity (`prop:unbiased-sign-conversion`, `arxiv.tex:1019-1024`). -/
theorem integral_stochasticSign {d : ℕ} {σ m : EuclideanSpace ℝ (Fin d)}
    (hm : ∀ i : Fin d, |m i| ≤ σ i) :
    ∫ n, stochasticSign σ m n ∂(unifCubeMeasure d) = hadamardDiv m σ := by
  refine PiLp.ext fun i ↦ ?_
  rw [MeasureTheory.eval_integral_piLp (integrable_stochasticSign_coord σ m) i]
  exact integral_stochasticSign_coord ((abs_nonneg _).trans (hm i)) (hm i)

/-- **Unbiased sign conversion (`prop:unbiased-sign-conversion`)**. -/
theorem prop_unbiased_sign_conversion {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (η lam : ℝ)
    {σ m : EuclideanSpace ℝ (Fin d)} (hm : ∀ i : Fin d, |m i| ≤ σ i) :
    ∫ n, signConversionStep x η lam σ m n ∂(unifCubeMeasure d) =
      generalOptimizerStep x η lam σ m := by
  have hint_ss := (integrable_stochasticSign σ m).smul η
  have hsub : (fun n ↦ signConversionStep x η lam σ m n) =
      fun n ↦ (x - η • stochasticSign σ m n) - η • (lam • x) := rfl
  rw [hsub,
    integral_sub (f := fun n ↦ x - η • stochasticSign σ m n) (g := fun _ ↦ η • (lam • x))
      ((integrable_const x).sub hint_ss) (integrable_const _),
    integral_sub (f := fun _ ↦ x) (g := fun n ↦ η • stochasticSign σ m n)
      (integrable_const x) hint_ss,
    integral_smul, integral_stochasticSign hm, integral_const, integral_const,
    probReal_univ, one_smul, one_smul]
  rfl

/-- Generic `ℕ`-indexed trajectory unrolling from an initial state. -/
def unrollTraj {α : Type*} (step : ℕ → α → α) (init : α) : ℕ → α
  | 0 => init
  | t + 1 => step t (unrollTraj step init t)
@[simp] theorem unrollTraj_zero {α : Type*} (step : ℕ → α → α) (init : α) :
    unrollTraj step init 0 = init := by rfl
@[simp] theorem unrollTraj_succ {α : Type*} (step : ℕ → α → α) (init : α) (t : ℕ) :
    unrollTraj step init (t + 1) = step t (unrollTraj step init t) := by rfl

/-- Bias-corrected first-moment estimate `(β_1 m + (1 - β_1) g) / (1 - β_1^{t+1})`. -/
def momentumBiasCorr {d : ℕ} (m g : EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) := (1 - β₁ ^ (t + 1))⁻¹ • (β₁ • m + (1 - β₁) • g)
theorem momentumBiasCorr_def {d : ℕ} (m g : EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (t : ℕ) :
    momentumBiasCorr m g β₁ t = (1 - β₁ ^ (t + 1))⁻¹ • (β₁ • m + (1 - β₁) • g) := by rfl
@[simp] theorem momentumBiasCorr_apply {d : ℕ} (m g : EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (t : ℕ)
    (i : Fin d) :
    momentumBiasCorr m g β₁ t i = (1 - β₁ ^ (t + 1))⁻¹ * (β₁ * m i + (1 - β₁) * g i) := by rfl

/-- AdamW preconditioner `√(v̂_t) + ε`. -/
def adamWPrecond {d : ℕ} (v g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 - β₂ ^ (t + 1))⁻¹ * (β₂ * v i + (1 - β₂) * (g i * g i))) + eps
theorem adamWPrecond_def {d : ℕ} (v g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ) (t : ℕ) :
    adamWPrecond v g β₂ eps t = WithLp.toLp 2 fun i ↦
      Real.sqrt ((1 - β₂ ^ (t + 1))⁻¹ * (β₂ * v i + (1 - β₂) * (g i * g i))) + eps := by rfl
@[simp] theorem adamWPrecond_apply {d : ℕ} (v g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ) (t : ℕ)
    (i : Fin d) : adamWPrecond v g β₂ eps t i =
      Real.sqrt ((1 - β₂ ^ (t + 1))⁻¹ * (β₂ * v i + (1 - β₂) * (g i * g i))) + eps := by rfl

/-- AdaMax preconditioner `max(β_2 u, |g|) + ε`. -/
def adaMaxPrecond {d : ℕ} (u g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max (β₂ * u i) |g i| + eps
theorem adaMaxPrecond_def {d : ℕ} (u g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ) :
    adaMaxPrecond u g β₂ eps = WithLp.toLp 2 fun i ↦ max (β₂ * u i) |g i| + eps := by rfl
@[simp] theorem adaMaxPrecond_apply {d : ℕ} (u g : EuclideanSpace ℝ (Fin d)) (β₂ eps : ℝ)
    (i : Fin d) : adaMaxPrecond u g β₂ eps i = max (β₂ * u i) |g i| + eps := by rfl

/-- Single-step update of **Practical StoSignSGD** (`alg:practical-stosignsgd`). -/
def practicalStoSignSGDStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ η lam : ℝ) (t : ℕ) (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let m' := if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g
  let G' := if t = 0 then coordAbs m' else Optimization.coordMax st.2.2 (coordAbs m')
  (signConversionStep st.1 η lam G' m' n, m', G')

/-- Single-step update of **Practical SignSGD** (`alg:practical-signsgd`). -/
def practicalSignSGDStep {d : ℕ} (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ η lam : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let m' := if t = 0 then g else β₁ • st.2 + (1 - β₁) • g
  (st.1 - η • (WithLp.toLp 2 fun i ↦ Real.sign (m' i)) - η • (lam • st.1), m')

/-- Single-step update of **AdamW** (`alg:adamw`). -/
def adamWStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (generalOptimizerStep st.1 η lam (adamWPrecond st.2.2 g β₂ eps t)
      (momentumBiasCorr st.2.1 g β₁ t),
    β₁ • st.2.1 + (1 - β₁) • g, β₂ • st.2.2 + (1 - β₂) • Optimization.hadamardProd g g)

/-- Single-step update of **AdaMax** (`alg:adamax`). -/
def adaMaxStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (generalOptimizerStep st.1 η lam (adaMaxPrecond st.2.2 g β₂ eps)
      (momentumBiasCorr st.2.1 g β₁ t),
    β₁ • st.2.1 + (1 - β₁) • g, Optimization.coordMax (β₂ • st.2.2) (coordAbs g))

/-- Single-step update of **SignAdamW** (`alg:signadamw`). -/
def signAdamWStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ)
    (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (signConversionStep st.1 η lam (adamWPrecond st.2.2 g β₂ eps t)
      (momentumBiasCorr st.2.1 g β₁ t) n,
    β₁ • st.2.1 + (1 - β₁) • g, β₂ • st.2.2 + (1 - β₂) • Optimization.hadamardProd g g)

/-- Single-step update of **SignAdaMax** (`alg:signadamax`). -/
def signAdaMaxStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ)
    (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (signConversionStep st.1 η lam (adaMaxPrecond st.2.2 g β₂ eps)
      (momentumBiasCorr st.2.1 g β₁ t) n,
    β₁ • st.2.1 + (1 - β₁) • g, Optimization.coordMax (β₂ • st.2.2) (coordAbs g))

/-- Single-step update of **IE-StoSignSGD** (`alg:iestosignsgd`). -/
def ieStoSignSGDStep {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ η lam : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let m' := if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g
  let G' := if t = 0 then coordAbs m' else Optimization.coordMax (β₂ • st.2.2) (coordAbs m')
  (generalOptimizerStep st.1 η lam G' m', m', G')

/-- Single-step update of **StoSignSGDv2** (`alg:stosignsgdv2`). -/
def stoSignSGDv2Step {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ η lam : ℝ) (t : ℕ) (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let m' := if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g
  let G' := if t = 0 then coordAbs m' else Optimization.coordMax (β₂ • st.2.2) (coordAbs m')
  (signConversionStep st.1 η lam G' m' n, m', G')

/-- Trajectory of Practical StoSignSGD from `(x₁, 0, 0)`. -/
def practicalStoSignSGDTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (η : ℕ → ℝ) (lam : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ practicalStoSignSGDStep st (g t) β₁ (η t) lam t (n t)) (x₁, 0, 0)

/-- Trajectory of Practical SignSGD from `(x₁, 0)`. -/
def practicalSignSGDTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ practicalSignSGDStep st (g t) β₁ (η t) lam t) (x₁, 0)

/-- Trajectory of AdamW from `(x₁, 0, 0)`. -/
def adamWTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ eps : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ adamWStep st (g t) β₁ β₂ eps (η t) lam t) (x₁, 0, 0)

/-- Trajectory of AdaMax from `(x₁, 0, 0)`. -/
def adaMaxTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ eps : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ adaMaxStep st (g t) β₁ β₂ eps (η t) lam t) (x₁, 0, 0)

/-- Trajectory of SignAdamW from `(x₁, 0, 0)`. -/
def signAdamWTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ eps : ℝ) (η : ℕ → ℝ) (lam : ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ signAdamWStep st (g t) β₁ β₂ eps (η t) lam t (n t)) (x₁, 0, 0)

/-- Trajectory of SignAdaMax from `(x₁, 0, 0)`. -/
def signAdaMaxTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ eps : ℝ) (η : ℕ → ℝ) (lam : ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ signAdaMaxStep st (g t) β₁ β₂ eps (η t) lam t (n t)) (x₁, 0, 0)

/-- Trajectory of IE-StoSignSGD from `(x₁, 0, 0)`. -/
def ieStoSignSGDTraj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (η : ℕ → ℝ) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ ieStoSignSGDStep st (g t) β₁ β₂ (η t) lam t) (x₁, 0, 0)

/-- Trajectory of StoSignSGDv2 from `(x₁, 0, 0)`. -/
def stoSignSGDv2Traj {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (η : ℕ → ℝ) (lam : ℝ) (n : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  unrollTraj (fun t st ↦ stoSignSGDv2Step st (g t) β₁ β₂ (η t) lam t (n t)) (x₁, 0, 0)

theorem practicalStoSignSGDStep_coord_le {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ η lam : ℝ) (t : ℕ)
    (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(practicalStoSignSGDStep st g β₁ η lam t n).2.1 i| ≤
      (practicalStoSignSGDStep st g β₁ η lam t n).2.2 i := by
  dsimp only [practicalStoSignSGDStep]; split_ifs <;> simp

/-- Unconditional coordinate bound `|m_t i| ≤ G_t i` along Practical StoSignSGD. -/
theorem practicalStoSignSGD_coord_le {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (η : ℕ → ℝ) (lam : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    |(practicalStoSignSGDTraj x₁ g β₁ η lam n t).2.1 i| ≤
      (practicalStoSignSGDTraj x₁ g β₁ η lam n t).2.2 i := by
  cases t with
  | zero => simp [practicalStoSignSGDTraj]
  | succ k =>
      simpa [practicalStoSignSGDTraj] using
        practicalStoSignSGDStep_coord_le _ (g k) β₁ (η k) lam k (n k) i

theorem stoSignSGDv2Step_coord_le {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ η lam : ℝ) (t : ℕ)
    (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(stoSignSGDv2Step st g β₁ β₂ η lam t n).2.1 i| ≤
      (stoSignSGDv2Step st g β₁ β₂ η lam t n).2.2 i := by
  dsimp only [stoSignSGDv2Step]; split_ifs <;> simp

/-- When `β_2 = 1`, StoSignSGDv2 preserves `|m_t i| ≤ G_t i` and keeps `G_t` monotone in `t`. -/
theorem stoSignSGDv2_coord_le_of_beta2_eq_one {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ) (hβ₂ : β₂ = 1) (η : ℕ → ℝ) (lam : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    |(stoSignSGDv2Traj x₁ g β₁ β₂ η lam n t).2.1 i| ≤
        (stoSignSGDv2Traj x₁ g β₁ β₂ η lam n t).2.2 i ∧
      ∀ t' : ℕ, t ≤ t' →
        (stoSignSGDv2Traj x₁ g β₁ β₂ η lam n t).2.2 i ≤
          (stoSignSGDv2Traj x₁ g β₁ β₂ η lam n t').2.2 i := by
  subst hβ₂
  have hnonneg : ∀ s : ℕ, 0 ≤ (stoSignSGDv2Traj x₁ g β₁ 1 η lam n s).2.2 i := fun s ↦ by
    cases s with
    | zero => simp [stoSignSGDv2Traj]
    | succ k =>
        exact (abs_nonneg _).trans (by
          simpa [stoSignSGDv2Traj] using
            stoSignSGDv2Step_coord_le _ (g k) β₁ 1 (η k) lam k (n k) i)
  have hstep : ∀ s : ℕ, (stoSignSGDv2Traj x₁ g β₁ 1 η lam n s).2.2 i ≤
      (stoSignSGDv2Traj x₁ g β₁ 1 η lam n (s + 1)).2.2 i := fun s ↦ by
    cases s with
    | zero => simpa [stoSignSGDv2Traj] using hnonneg 1
    | succ k => simp [stoSignSGDv2Traj, stoSignSGDv2Step]
  refine ⟨?_, fun t' htt' ↦ ?_⟩
  · cases t with
    | zero => simp [stoSignSGDv2Traj]
    | succ k =>
        simpa [stoSignSGDv2Traj] using
          stoSignSGDv2Step_coord_le _ (g k) β₁ 1 (η k) lam k (n k) i
  · induction htt' with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hstep m)

/-- Unbiasedness of Practical StoSignSGD against IE-StoSignSGD with `β_2 = 1`. -/
theorem practicalStoSignSGDStep_expect_eq {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ η lam : ℝ) (t : ℕ) :
    ∫ n, (practicalStoSignSGDStep st g β₁ η lam t n).1 ∂(unifCubeMeasure d) =
      (ieStoSignSGDStep st g β₁ 1 η lam t).1 := by
  have hm : ∀ i : Fin d,
      |(if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g) i| ≤
        (if t = 0 then coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g)
         else Optimization.coordMax st.2.2
           (coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g))) i := by
    intro i; split_ifs <;> simp
  rw [show (fun n ↦ (practicalStoSignSGDStep st g β₁ η lam t n).1) = fun n ↦
      signConversionStep st.1 η lam
        (if t = 0 then coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g)
         else Optimization.coordMax st.2.2
           (coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g)))
        (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g) n from rfl,
    prop_unbiased_sign_conversion st.1 η lam hm]
  dsimp only [ieStoSignSGDStep]; split_ifs <;> simp

/-- Unbiasedness of SignAdamW against AdamW (`prop:unbiased-sign-conversion`). -/
theorem signAdamWStep_expect_eq {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ)
    (hσ : ∀ i : Fin d, |momentumBiasCorr st.2.1 g β₁ t i| ≤ adamWPrecond st.2.2 g β₂ eps t i) :
    ∫ n, (signAdamWStep st g β₁ β₂ eps η lam t n).1 ∂(unifCubeMeasure d) =
      (adamWStep st g β₁ β₂ eps η lam t).1 :=
  prop_unbiased_sign_conversion st.1 η lam hσ

/-- Unbiasedness of SignAdaMax against AdaMax (`prop:unbiased-sign-conversion`). -/
theorem signAdaMaxStep_expect_eq {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ eps η lam : ℝ) (t : ℕ)
    (hσ : ∀ i : Fin d, |momentumBiasCorr st.2.1 g β₁ t i| ≤ adaMaxPrecond st.2.2 g β₂ eps i) :
    ∫ n, (signAdaMaxStep st g β₁ β₂ eps η lam t n).1 ∂(unifCubeMeasure d) =
      (adaMaxStep st g β₁ β₂ eps η lam t).1 :=
  prop_unbiased_sign_conversion st.1 η lam hσ

/-- Unconditional unbiasedness of StoSignSGDv2 against IE-StoSignSGD (`arxiv.tex:1178-1194`). -/
theorem stoSignSGDv2Step_expect_eq {d : ℕ}
    (st : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (β₁ β₂ η lam : ℝ) (t : ℕ) :
    ∫ n, (stoSignSGDv2Step st g β₁ β₂ η lam t n).1 ∂(unifCubeMeasure d) =
      (ieStoSignSGDStep st g β₁ β₂ η lam t).1 := by
  have hm : ∀ i : Fin d,
      |(if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g) i| ≤
        (if t = 0 then coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g)
         else Optimization.coordMax (β₂ • st.2.2)
           (coordAbs (if t = 0 then g else β₁ • st.2.1 + (1 - β₁) • g))) i := by
    intro i; split_ifs <;> simp
  exact prop_unbiased_sign_conversion st.1 η lam hm

end SignConversion

end Papers.arxiv_2604_15416

end
