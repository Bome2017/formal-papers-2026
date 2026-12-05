module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27178.ClassicalKink
public import Papers.arxiv_2609_27178.EuclideanDet
public import Papers.arxiv_2609_27178.LargeEpsShallow
public import Papers.arxiv_2609_27178.ZeroMode

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Loop Quantum Mass Negativity, Pöschl–Teller Benchmark, and Small-`ε` Cavity Asymptotics

Analytic verification of the imaginary-frequency functional determinant benchmarks and asymptotic
regimes for the one-loop shift `M_K = M_cl + m F(ε)` of the Christ–Lee kink under standard Lean
axioms: (1) Riccati identity and global negativity `oneLoopDetF eps < 0`; (2) exact
Pöschl–Teller benchmark `F_PT = 1 / (4 √3) - 3 / (2 π)` (`eq:PT`) matched to
`ODE.jostDecay (euclidFreq zeta) ptWell`; (3) uniform vacuum density
`ℰ(a) = (a - 1 - a log a) / (8 π)` (`eq:density`), `ℰ(1/4)`, cavity bulk shift (`eq:small`),
and `oneLoopKinkMass < classicalMass`; and (4) Appendix C UV tail `-1 / (32 π T²) ∫ u_ε²`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  Section 5.4.3, Sections 5.4.4–5.4.5 (`\label{eq:density}`,
  `M_K`), and Appendix C (Riccati integral and UV tail).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open Real (exp log sqrt)
open scoped Topology

/-! ### 0. Internal Calculus, Exponential, Hyperbolic, and Logarithmic Helpers -/

private lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ exp (-c * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hc)).congr fun _ ↦ by dsimp; ring)

private lemma one_lt_euclidFreq {zeta : ℝ} (hzeta : zeta ≠ 0) : 1 < euclidFreq zeta := by
  rw [euclidFreq_apply, Real.lt_sqrt (by norm_num), one_pow]
  linarith [sq_pos_of_ne_zero hzeta]

private lemma hasDerivAt_euclidFreq (zeta : ℝ) :
    HasDerivAt euclidFreq (zeta / euclidFreq zeta) zeta := by
  rw [euclidFreq_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * zeta) zeta := by
    convert (hasDerivAt_pow 2 zeta).const_add 1 using 1; norm_num
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have hs : 0 < sqrt (1 + zeta ^ 2) := by positivity
  dsimp only; field_simp [hs.ne']

private lemma hasDerivAt_div_euclidFreq (zeta : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / euclidFreq t) (1 / euclidFreq zeta ^ 3) zeta := by
  have hs := euclidFreq_pos zeta
  refine ((hasDerivAt_id' zeta).div (hasDerivAt_euclidFreq zeta) hs.ne').congr_deriv ?_
  have hsq : euclidFreq zeta ^ 2 = 1 + zeta ^ 2 := euclidFreq_sq zeta
  field_simp [hs.ne']; linear_combination hsq

private lemma hasDerivAt_tanh_half (X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (y / 2)) ((1 - Real.tanh (X / 2) ^ 2) / 2) X := by
  have ht : HasDerivAt Real.tanh (1 - Real.tanh (X / 2) ^ 2) (X / 2) := by
    have hd := (Real.hasDerivAt_sinh (X / 2)).div (Real.hasDerivAt_cosh (X / 2))
      (Real.cosh_pos _).ne'
    rw [show Real.sinh / Real.cosh = Real.tanh from
      funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hd
    refine hd.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (X / 2)).ne']
  refine (ht.comp X ((hasDerivAt_id' X).div_const 2)).congr_deriv ?_
  ring

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfn : Real.tanh =ᶠ[atTop] fun x ↦ (1 - exp (-2 * x)) / (1 + exp (-2 * x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show exp (-2 * x) = (exp x ^ 2)⁻¹ by
        rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg,
          show (2 : ℝ) * x = ((2 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul], Real.exp_neg]
    field_simp [Real.exp_ne_zero x, (by positivity : (exp x + (exp x)⁻¹) / 2 ≠ 0),
      (by positivity : 1 + (exp x ^ 2)⁻¹ ≠ 0)]
  have hex : Tendsto (fun x : ℝ ↦ exp (-2 * x)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul zero_lt_two).congr fun x ↦ by simp only [neg_mul]
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hex).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hex) (by norm_num)).congr' hfn.symm

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  rw [show Real.tanh = fun x ↦ -Real.tanh (-x) from funext fun x ↦ by simp [Real.tanh_neg]]
  exact tendsto_tanh_atTop.neg.comp tendsto_neg_atBot_atTop

private lemma log_one_sub_div_one_add_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    log ((1 - u) / (1 + u)) < -2 * u := by
  let h : ℝ → ℝ := fun t ↦ log (1 - t) - log (1 + t) + 2 * t
  have hcont : ContinuousOn h (Icc 0 u) :=
    ((Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ne_of_gt (by dsimp; linarith [ht.2, hu1])).sub
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun t ht ↦ ne_of_gt (by dsimp; linarith [ht.1]))).add
      (continuous_const.mul continuous_id).continuousOn
  have hderiv : ∀ t ∈ interior (Icc 0 u), deriv h t < 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hm : 0 < 1 - t := by linarith [ht.2, hu1]
    have hp : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ log (1 - s)) (-1 / (1 - t)) t := by
      convert ((by simpa using (hasDerivAt_id' t).const_sub 1 :
        HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t).log hm.ne') using 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ log (1 + s)) (1 / (1 + t)) t := by
      convert ((by simpa using (hasDerivAt_id' t).const_add 1 :
        HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t).log hp.ne') using 1
    rw [((hd1.fun_sub hd2).fun_add ((hasDerivAt_id' t).const_mul (2 : ℝ))).deriv,
      show -1 / (1 - t) - 1 / (1 + t) + 2 * 1 = -(2 * t ^ 2) / ((1 - t) * (1 + t)) by
        field_simp [hm.ne', hp.ne']; ring]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos two_pos (sq_pos_of_ne_zero ht.1.ne')))
      (mul_pos hm hp)
  have hlt := (strictAntiOn_of_deriv_neg (convex_Icc 0 u) hcont hderiv)
    (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0
  dsimp only [h] at hlt
  rw [sub_zero, add_zero, Real.log_one, sub_self, mul_zero, add_zero] at hlt
  rw [Real.log_div (by linarith) (by linarith)]; linarith

private lemma log_one_add_ge_sub_sq {d : ℝ} (hd0 : -(1 / 2 : ℝ) ≤ d) (hd1 : d ≤ 0) :
    d - d ^ 2 ≤ log (1 + d) := by
  let g : ℝ → ℝ := fun t ↦ log (1 + t) - t + t ^ 2
  have hg_cont : ContinuousOn g (Icc d 0) :=
    ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ ne_of_gt (by dsimp; linarith [ht.1, hd0])).sub
      continuousOn_id).add (continuous_id.pow 2).continuousOn
  have hg_anti : AntitoneOn g (Icc d 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc d 0) hg_cont (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht; have h1t : 0 < 1 + t := by linarith [ht.1, hd0]
      exact ((((hasDerivAt_id' t).const_add 1).log h1t.ne' |>.sub (hasDerivAt_id' t)).add
        ((hasDerivAt_id' t).pow 2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; have h1t : 0 < 1 + t := by linarith [ht.1, hd0]
      have hd' : HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := by
        refine ((((hasDerivAt_id' t).const_add 1).log h1t.ne' |>.sub (hasDerivAt_id' t)).add
          ((hasDerivAt_id' t).pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [h1t.ne']; ring
      rw [hd'.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht.2.le
        (by linarith [ht.1, hd0])) h1t.le
  have hge := hg_anti (left_mem_Icc.mpr hd1) (right_mem_Icc.mpr hd1) hd1
  dsimp only [g] at hge
  rw [add_zero, Real.log_one, sub_zero, zero_pow (by norm_num), add_zero] at hge; linarith

private lemma abs_log_one_add_sub_le_of_nonpos {d : ℝ} (hd0 : -(1 / 2 : ℝ) ≤ d) (hd1 : d ≤ 0) :
    |log (1 + d) - d| ≤ d ^ 2 :=
  abs_le.mpr ⟨by linarith [log_one_add_ge_sub_sq hd0 hd1],
    by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d), sq_nonneg d]⟩

private lemma continuousWithinAt_Ici_zero_of_tendsto_nhdsGT {f : ℝ → ℝ} {L : ℝ}
    (hf0 : f 0 = L) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) : ContinuousWithinAt f (Ici 0) 0 := by
  rw [ContinuousWithinAt, hf0,
    show Ici (0 : ℝ) = insert 0 (Ioi 0) from by ext x; simp [le_iff_eq_or_lt, eq_comm],
    nhdsWithin_insert]
  exact tendsto_sup.mpr ⟨by simpa [hf0] using tendsto_pure_nhds f 0, hlim⟩

private lemma integrable_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIoi : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hneg : IntegrableOn f (Iio 0) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
    simp only [neg_preimage, neg_Ioi, neg_zero] at h
    exact h.congr_fun (fun x _ ↦ heven x) measurableSet_Iio
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hneg.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi
  have hsplit : ∫ x : ℝ, f x = (∫ x in Iio (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_Iic_eq_integral_Iio,
      ← setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)
      measurableSet_Ioi (hneg.congr_set_ae Iio_ae_eq_Iic.symm) hIoi,
      Iic_union_Ioi, setIntegral_univ]
  have hneg_eq : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Ioi 0)
    simp only [neg_preimage, neg_Ioi, neg_zero] at h
    rw [← h]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
  exact ⟨hint, by linarith⟩

/-! ### 1. Exact Riccati Identity and Global Negativity (`oneLoopDetF eps < 0`) -/

/-- Strict positivity `0 < riccatiR eps zeta X` for `eps ≠ 0`, `zeta`, `X` (Appendix C). -/
theorem riccatiR_pos {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) : 0 < riccatiR eps zeta X := by
  set s := euclidFreq zeta; have hs : 0 < s := euclidFreq_pos zeta
  let Fexp : ℝ → ℝ := fun t ↦ -exp (-2 * s * t) * riccatiR eps zeta t
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt Fexp (exp (-2 * s * t) * (riccatiR eps zeta t ^ 2 + localizedWell eps t)) t :=
    fun t ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ -exp (-2 * s * r)) (2 * s * exp (-2 * s * t)) t := by
        convert (((hasDerivAt_id' t).const_mul (-2 * s)).exp).neg using 1; ring
      exact (he.mul (hasDerivAt_riccatiR heps zeta t)).congr_deriv (by ring)
  have hF_mono : StrictMono Fexp := strictMono_of_deriv_pos fun t ↦ by
    rw [(hF_deriv t).deriv]
    exact mul_pos (Real.exp_pos _)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (localizedWell_pos eps t))
  have hF_lim : Tendsto Fexp atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul (by linarith : 0 < 2 * s)).neg.mul
      (tendsto_riccatiR_atTop heps zeta)
    rw [neg_zero, zero_mul] at hlim
    exact hlim.congr fun t ↦ by
      dsimp only [Fexp, Pi.mul_apply]; rw [show -(2 * s) * t = -2 * s * t by ring]
  have hX1 : Fexp (X + 1) ≤ 0 :=
    ge_of_tendsto hF_lim ((eventually_ge_atTop (X + 1)).mono fun _ ht ↦ hF_mono.monotone ht)
  have hlt : Fexp X < 0 := (hF_mono (by linarith : X < X + 1)).trans_le hX1
  dsimp only [Fexp] at hlt; nlinarith [Real.exp_pos (-2 * s * X)]

private lemma hasDerivAt_riccatiEnv {eps : ℝ} (heps : eps ≠ 0) (zeta X : ℝ) :
    HasDerivAt (fun t ↦ 2 * euclidFreq zeta * logEnvelopeB eps zeta t - riccatiR eps zeta t)
      (riccatiR eps zeta X ^ 2 + localizedWell eps X) X :=
  (((hasDerivAt_logEnvelopeB heps zeta X).const_mul (2 * euclidFreq zeta)).sub
    (hasDerivAt_riccatiR heps zeta X)).congr_deriv (by ring)

private lemma tendsto_riccatiEnv_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (fun t ↦ 2 * euclidFreq zeta * logEnvelopeB eps zeta t - riccatiR eps zeta t)
      atTop (𝓝 0) := by
  simpa using ((tendsto_logEnvelopeB_atTop heps zeta).const_mul (2 * euclidFreq zeta)).sub
    (tendsto_riccatiR_atTop heps zeta)

/-- Integrability of `riccatiR eps zeta X ^ 2` over `Ioi 0` for all `eps ≠ 0` and `zeta`. -/
theorem integrableOn_riccatiR_sq {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    IntegrableOn (fun X ↦ riccatiR eps zeta X ^ 2) (Ioi (0 : ℝ)) := by
  have hi_sum := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun X _ ↦ hasDerivAt_riccatiEnv heps zeta X)
    (fun X _ ↦ add_nonneg (sq_nonneg _) (localizedWell_nonneg eps X))
    (tendsto_riccatiEnv_atTop heps zeta)
  exact (hi_sum.sub ((integrableOn_localizedWell heps).mono_set Ioi_subset_Ici_self)).congr_fun
    (fun X _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Riccati identity for `oneLoopDetIntegrand eps zeta` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem oneLoopDetIntegrand_eq_riccati {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    oneLoopDetIntegrand eps zeta =
      (log (1 - riccatiR eps zeta 0 / euclidFreq zeta) + riccatiR eps zeta 0 / euclidFreq zeta) -
        (1 / euclidFreq zeta) * ∫ X in Ioi (0 : ℝ), riccatiR eps zeta X ^ 2 := by
  have hs := euclidFreq_pos zeta
  have hi_r := integrableOn_riccatiR_sq heps zeta
  have hi_u : IntegrableOn (localizedWell eps) (Ioi 0) :=
    (integrableOn_localizedWell heps).mono_set Ioi_subset_Ici_self
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun X _ ↦ hasDerivAt_riccatiEnv heps zeta X) (hi_r.add hi_u)
    (tendsto_riccatiEnv_atTop heps zeta)
  rw [integral_add hi_r hi_u] at hftc
  have hI_eq : wellBornIntegral eps = 2 * ∫ X in Ioi (0 : ℝ), localizedWell eps X := by
    rw [wellBornIntegral_eq_two_mul_Ici heps, integral_Ici_eq_integral_Ioi]
  have hb0 : 2 * euclidFreq zeta * logEnvelopeB eps zeta 0 = riccatiR eps zeta 0 -
      ((∫ X in Ioi (0 : ℝ), riccatiR eps zeta X ^ 2) + wellBornIntegral eps / 2) := by linarith
  rw [oneLoopDetIntegrand_apply, log_halfLineDet_eq_riccati heps hzeta,
    show 2 * logEnvelopeB eps zeta 0 = (2 * euclidFreq zeta * logEnvelopeB eps zeta 0) /
      euclidFreq zeta by field_simp [hs.ne'], hb0]
  ring

/-- Global strict negativity `oneLoopDetIntegrand eps zeta < 0` (`eps ≠ 0`, `zeta ≠ 0`). -/
theorem oneLoopDetIntegrand_neg {eps zeta : ℝ} (heps : eps ≠ 0) (hzeta : zeta ≠ 0) :
    oneLoopDetIntegrand eps zeta < 0 := by
  rw [oneLoopDetIntegrand_eq_riccati heps hzeta]
  set x := riccatiR eps zeta 0 / euclidFreq zeta
  have hx0 : 0 < x := div_pos (riccatiR_pos heps zeta 0) (euclidFreq_pos zeta)
  have hx1 : x < 1 := riccatiR_zero_div_lt_one heps hzeta
  have hlog := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - x) (by linarith : 1 - x ≠ 1)
  have hint_nn : 0 ≤ (1 / euclidFreq zeta) * ∫ X in Ioi (0 : ℝ), riccatiR eps zeta X ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (euclidFreq_pos zeta).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Global strict negativity of the one-loop quantum shift `F(ε) < 0` for all `ε ≠ 0`. -/
theorem oneLoopDetF_neg {eps : ℝ} (heps : eps ≠ 0) : oneLoopDetF eps < 0 := by
  rw [oneLoopDetF_def]
  have hcont : ContinuousOn (fun zeta ↦ -oneLoopDetIntegrand eps zeta) (Icc 1 2) := by
    have hlog := Real.continuousOn_log.comp (continuousOn_halfLineDet heps (Icc 1 2))
      fun z hz ↦ (halfLineDet_pos heps (by linarith [hz.1])).ne'
    have hborn : ContinuousOn (fun z ↦ wellBornIntegral eps / (2 * euclidFreq z)) (Icc 1 2) :=
      continuousOn_const.div (continuous_const.mul continuous_euclidFreq).continuousOn
        fun z _ ↦ mul_ne_zero two_ne_zero (euclidFreq_pos z).ne'
    exact (hlog.add hborn).neg.congr fun z _ ↦ by
      dsimp only [Pi.neg_apply, Pi.add_apply, Function.comp_apply]
      rw [oneLoopDetIntegrand_apply]
  have hpos_int : 0 < ∫ zeta in (1 : ℝ)..2, (-oneLoopDetIntegrand eps zeta) :=
    intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz ↦ neg_nonneg.mpr (oneLoopDetIntegrand_neg heps (by linarith [hz.1])).le)
      ⟨3 / 2, by norm_num, neg_pos.mpr (oneLoopDetIntegrand_neg heps (by norm_num))⟩
  have hle : ∫ zeta in (1 : ℝ)..2, (-oneLoopDetIntegrand eps zeta) ≤
      ∫ zeta in Ioi (0 : ℝ), (-oneLoopDetIntegrand eps zeta) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_mono_set (integrableOn_oneLoopDetIntegrand heps).neg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        neg_nonneg.mpr (oneLoopDetIntegrand_neg heps hz.ne').le)
      (Eventually.of_forall fun z hz ↦ lt_trans zero_lt_one hz.1)
  rw [integral_neg] at hle
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-! ### 2. Exact Pöschl–Teller Benchmark `F_PT = 1 / (4 √3) - 3 / (2 π)` (`eq:PT`) -/

/-- Exact Pöschl–Teller half-line Euclidean determinant
`D_∞(ζ) = (2s - 1)(s - 1) / ((s + 1)(2s + 1))` at `s = √(1 + ζ²)`. -/
noncomputable def ptHalfLineDet (zeta : ℝ) : ℝ :=
  let s := euclidFreq zeta
  (2 * s - 1) * (s - 1) / ((s + 1) * (2 * s + 1))

/-- Function-level unfolding of `ptHalfLineDet`. -/
theorem ptHalfLineDet_def : ptHalfLineDet = fun zeta ↦
    (2 * euclidFreq zeta - 1) * (euclidFreq zeta - 1) /
      ((euclidFreq zeta + 1) * (2 * euclidFreq zeta + 1)) := by rfl

/-- Pointwise evaluation of `ptHalfLineDet`. -/
theorem ptHalfLineDet_apply (zeta : ℝ) : ptHalfLineDet zeta =
    (2 * euclidFreq zeta - 1) * (euclidFreq zeta - 1) /
      ((euclidFreq zeta + 1) * (2 * euclidFreq zeta + 1)) := by rfl

/-- Matching of `ptHalfLineDet` with the closed-form decaying Jost solution `ptJostDecayExpr`. -/
theorem ptHalfLineDet_eq_jost (zeta : ℝ) : ptHalfLineDet zeta =
    ptJostDecayExpr (euclidFreq zeta) 0 * (-deriv (ptJostDecayExpr (euclidFreq zeta)) 0) /
      euclidFreq zeta := by
  have hs := euclidFreq_pos zeta
  rw [ptHalfLineDet_apply, ptJostDecay_zero hs, deriv_ptJostDecay_zero hs]
  have h1 : 2 * euclidFreq zeta + 2 ≠ 0 := by positivity
  have h2 : 2 * euclidFreq zeta + 1 ≠ 0 := by positivity
  have h3 : euclidFreq zeta + 1 ≠ 0 := by positivity
  field_simp [hs.ne', h1, h2, h3]; ring

/-- Matching of `ptHalfLineDet` with the abstract ODE Jost solution `ODE.jostDecay _ ptWell`. -/
theorem ptHalfLineDet_eq_jostDecay (zeta : ℝ) : ptHalfLineDet zeta =
    ODE.jostDecay (euclidFreq zeta) ptWell 0 *
      (-deriv (ODE.jostDecay (euclidFreq zeta) ptWell) 0) / euclidFreq zeta := by
  rw [jostDecay_ptWell (euclidFreq_pos zeta), ptHalfLineDet_eq_jost]

/-- Strict positivity `0 < D_∞(ζ)` for `ζ ≠ 0`. -/
theorem ptHalfLineDet_pos {zeta : ℝ} (hzeta : zeta ≠ 0) : 0 < ptHalfLineDet zeta := by
  have hs := one_lt_euclidFreq hzeta
  rw [ptHalfLineDet_apply]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- Strict vacuum bound `D_∞(ζ) < 1` for all `ζ`. -/
theorem ptHalfLineDet_lt_one (zeta : ℝ) : ptHalfLineDet zeta < 1 := by
  rw [ptHalfLineDet_apply, div_lt_one (by have := euclidFreq_pos zeta; positivity)]
  have := euclidFreq_pos zeta; nlinarith

/-- Born integral `I_∞ = ∫_ℝ u_∞(X) dX = 6` of the Pöschl–Teller potential well `ptWell`. -/
def ptBornIntegral : ℝ := 6

/-- Exact evaluation `∫_ℝ ptWell X dX = ptBornIntegral` (`= 6`). -/
theorem integral_ptWell : ∫ X : ℝ, ptWell X = ptBornIntegral := by
  have hd : ∀ X : ℝ, HasDerivAt (fun y : ℝ ↦ 3 * Real.tanh (y / 2)) (ptWell X) X := fun X ↦ by
    convert (hasDerivAt_tanh_half X).const_mul 3 using 1
    rw [ptWell_apply]; ring
  have hint : Integrable ptWell :=
    (integrable_of_even_Ioi ptWell_neg (integrableOn_ptWell_Ici.mono_set Ioi_subset_Ici_self)).1
  have htop : Tendsto (fun X : ℝ ↦ 3 * Real.tanh (X / 2)) atTop (𝓝 3) := by
    simpa using (tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)).const_mul 3
  have hbot : Tendsto (fun X : ℝ ↦ 3 * Real.tanh (X / 2)) atBot (𝓝 (-3)) := by
    simpa using (tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const two_pos)).const_mul 3
  rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop, ptBornIntegral]; norm_num

/-- Born-subtracted Pöschl–Teller Euclidean determinant integrand `log D_∞(ζ) + 3 / √(1 + ζ²)`. -/
noncomputable def ptDetIntegrand (zeta : ℝ) : ℝ :=
  log (ptHalfLineDet zeta) + ptBornIntegral / (2 * euclidFreq zeta)

/-- Function-level unfolding of `ptDetIntegrand`. -/
theorem ptDetIntegrand_def : ptDetIntegrand = fun zeta ↦
    log (ptHalfLineDet zeta) + ptBornIntegral / (2 * euclidFreq zeta) := by rfl

/-- Pointwise evaluation of `ptDetIntegrand`. -/
theorem ptDetIntegrand_apply (zeta : ℝ) : ptDetIntegrand zeta =
    log (ptHalfLineDet zeta) + ptBornIntegral / (2 * euclidFreq zeta) := by rfl

/-- Strict pointwise negativity `ptDetIntegrand zeta < 0` for `zeta ≠ 0`. -/
theorem ptDetIntegrand_lt_zero {zeta : ℝ} (hzeta : zeta ≠ 0) : ptDetIntegrand zeta < 0 := by
  set s := euclidFreq zeta
  have hs1 : 1 < s := one_lt_euclidFreq hzeta
  have hs0 : 0 < s := by linarith
  have hprod : ptHalfLineDet zeta = ((2 * s - 1) / (2 * s + 1)) * ((s - 1) / (s + 1)) := by
    rw [ptHalfLineDet_apply]; dsimp only [s]; rw [div_mul_div_comm]; congr 1; ring
  have h1 : (2 * s - 1) / (2 * s + 1) = (1 - 1 / (2 * s)) / (1 + 1 / (2 * s)) := by
    field_simp [hs0.ne']
  have h2 : (s - 1) / (s + 1) = (1 - 1 / s) / (1 + 1 / s) := by
    field_simp [hs0.ne']
  have hl1 := log_one_sub_div_one_add_lt (by positivity : 0 < 1 / (2 * s))
    (by rw [div_lt_one (by positivity)]; linarith)
  have hl2 := log_one_sub_div_one_add_lt (by positivity : 0 < 1 / s)
    (by rw [div_lt_one hs0]; exact hs1)
  rw [← h1] at hl1; rw [← h2] at hl2
  rw [ptDetIntegrand_apply, hprod, Real.log_mul (div_pos (by linarith) (by linarith)).ne'
    (div_pos (by linarith) (by linarith)).ne', ptBornIntegral]
  have hdiv : (6 : ℝ) / (2 * s) = 2 * (1 / (2 * s)) + 2 * (1 / s) := by ring
  linarith

private lemma ptHalfLineDet_eq_sq_mul (zeta : ℝ) : ptHalfLineDet zeta =
    zeta ^ 2 * ((2 * euclidFreq zeta - 1) /
      ((euclidFreq zeta + 1) ^ 2 * (2 * euclidFreq zeta + 1))) := by
  rw [ptHalfLineDet_apply]
  set s := euclidFreq zeta
  have hs0 : 0 < s := euclidFreq_pos zeta
  have hsq : s ^ 2 - 1 = zeta ^ 2 := by linarith [euclidFreq_sq zeta]
  field_simp [hs0.ne', (by positivity : s + 1 ≠ 0), (by positivity : 2 * s + 1 ≠ 0)]
  linear_combination (2 * s - 1) * hsq

private lemma ptDetIntegrand_tail_bound {zeta : ℝ} (hzeta : 6 ≤ zeta) :
    |ptDetIntegrand zeta| ≤ 15 / zeta ^ 2 := by
  set s := euclidFreq zeta with hs_def
  have hz_pos : 0 < zeta := by linarith
  have hs_ge_z : zeta ≤ s := by
    dsimp only [s]; rw [euclidFreq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hs6 : 6 ≤ s := hzeta.trans hs_ge_z
  have hs0 : 0 < s := by linarith
  set d := ptHalfLineDet zeta - 1
  have hd_eq : d = -6 * s / ((s + 1) * (2 * s + 1)) := by
    dsimp only [d]; rw [ptHalfLineDet_apply, ← hs_def]
    field_simp [(by positivity : (s + 1) * (2 * s + 1) ≠ 0)]; ring
  have hd_le0 : d ≤ 0 := by
    rw [hd_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hd_abs : |d| ≤ 3 / s := by
    rw [hd_eq, abs_div, abs_of_pos (by positivity : 0 < (s + 1) * (2 * s + 1)),
      show |-6 * s| = 6 * s by rw [abs_of_nonpos (by linarith)]; ring]
    exact (div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by nlinarith : 2 * s ^ 2 ≤ (s + 1) * (2 * s + 1))).trans_eq
      (by field_simp [hs0.ne']; ring)
  have hlog_err := abs_log_one_add_sub_le_of_nonpos (by
    linarith [(div_le_iff₀ hs0).mpr (by linarith : 3 ≤ 1 / 2 * s), (abs_le.mp hd_abs).1]) hd_le0
  rw [show 1 + d = ptHalfLineDet zeta by dsimp [d]; ring] at hlog_err
  have hd2_le : d ^ 2 ≤ 9 / s ^ 2 :=
    (sq_abs d ▸ pow_le_pow_left₀ (abs_nonneg _) hd_abs 2).trans_eq (by ring)
  have hrem_eq :
      d + ptBornIntegral / (2 * s) = 3 * (3 * s + 1) / (s * (s + 1) * (2 * s + 1)) := by
    rw [hd_eq, ptBornIntegral]
    field_simp [hs0.ne', (by positivity : s + 1 ≠ 0), (by positivity : 2 * s + 1 ≠ 0)]; ring
  have hrem_le : |d + ptBornIntegral / (2 * s)| ≤ 6 / s ^ 2 := by
    rw [abs_of_nonneg (by rw [hrem_eq]; positivity), hrem_eq]
    exact (div_le_div₀ (by positivity) (by linarith : 3 * (3 * s + 1) ≤ 12 * s) (by positivity)
      (by nlinarith : 2 * s ^ 3 ≤ s * (s + 1) * (2 * s + 1))).trans_eq
      (by field_simp [hs0.ne']; ring)
  rw [ptDetIntegrand_apply, ← hs_def, show log (ptHalfLineDet zeta) + ptBornIntegral / (2 * s) =
    (log (ptHalfLineDet zeta) - d) + (d + ptBornIntegral / (2 * s)) by ring]
  have htri : |log (ptHalfLineDet zeta) - d + (d + ptBornIntegral / (2 * s))| ≤ 15 / s ^ 2 :=
    (abs_add_le _ _).trans ((add_le_add (hlog_err.trans hd2_le) hrem_le).trans_eq (by ring))
  exact htri.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hz_pos)
    (pow_le_pow_left₀ hz_pos.le hs_ge_z 2))

/-- Global integrability of `ptDetIntegrand` on `(0, ∞)`. -/
theorem integrableOn_ptDetIntegrand : IntegrableOn ptDetIntegrand (Ioi (0 : ℝ)) := by
  have hpt_cont : Continuous ptHalfLineDet := by
    rw [show ptHalfLineDet = fun zeta ↦ (2 * euclidFreq zeta - 1) * (euclidFreq zeta - 1) /
      ((euclidFreq zeta + 1) * (2 * euclidFreq zeta + 1)) from funext ptHalfLineDet_apply]
    exact (((continuous_const.mul continuous_euclidFreq).sub continuous_const).mul
      (continuous_euclidFreq.sub continuous_const)).div
      (((continuous_euclidFreq.add continuous_const).mul
        ((continuous_const.mul continuous_euclidFreq).add continuous_const)))
      fun z ↦ by have := euclidFreq_pos z; positivity
  have hcont : ContinuousOn ptDetIntegrand (Ioi 0) :=
    (Real.continuousOn_log.comp (s := Ioi (0 : ℝ)) hpt_cont.continuousOn
      fun z hz ↦ (ptHalfLineDet_pos (ne_of_gt hz)).ne').add
      (continuousOn_const.div (continuous_const.mul continuous_euclidFreq).continuousOn
        fun z _ ↦ mul_ne_zero two_ne_zero (euclidFreq_pos z).ne')
  have hlog_oo : IntegrableOn log (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have h_oo : IntegrableOn ptDetIntegrand (Ioo 0 1) := by
    have hdom : IntegrableOn (fun z : ℝ ↦ (log 45 + 3) + 2 * |log z|) (Ioo 0 1) :=
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
        (hlog_oo.abs.const_mul 2)
    refine hdom.mono' ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    set s := euclidFreq z
    have hs1 : 1 ≤ s := one_le_euclidFreq z
    have hs2 : s ≤ 2 := by
      dsimp only [s]; rw [euclidFreq_apply, Real.sqrt_le_left (by norm_num)]
      nlinarith [hz.1, hz.2]
    set q := (2 * s - 1) / ((s + 1) ^ 2 * (2 * s + 1))
    have hq_lo : (1 / 45 : ℝ) ≤ q :=
      div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
    have hq_hi : q ≤ 1 := by dsimp only [q]; rw [div_le_one (by positivity)]; nlinarith
    have hq_pos : 0 < q := by linarith
    have hlog_eq : log (ptHalfLineDet z) = 2 * log z + log q := by
      rw [ptHalfLineDet_eq_sq_mul z, Real.log_mul (pow_ne_zero 2 hz.1.ne') hq_pos.ne',
        Real.log_pow, Nat.cast_ofNat]
    have hq_log_lo : -log 45 ≤ log q := by
      rw [← Real.log_inv, show (45 : ℝ)⁻¹ = 1 / 45 by norm_num]
      exact Real.log_le_log (by norm_num) hq_lo
    have hq_log_hi : log q ≤ 0 := Real.log_nonpos hq_pos.le hq_hi
    have hb_lo : 0 ≤ ptBornIntegral / (2 * euclidFreq z) := by rw [ptBornIntegral]; positivity
    have hb_hi : ptBornIntegral / (2 * euclidFreq z) ≤ 3 := by
      rw [ptBornIntegral, div_le_iff₀ (by positivity)]; linarith [show 1 ≤ euclidFreq z from hs1]
    have hz_log : log z ≤ 0 := Real.log_nonpos hz.1.le hz.2.le
    rw [Real.norm_eq_abs, ptDetIntegrand_apply, hlog_eq, abs_of_nonpos hz_log]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 45)]⟩
  have h_icc : IntegrableOn ptDetIntegrand (Icc 1 6) :=
    (hcont.mono fun z (hz : z ∈ Icc 1 6) ↦ lt_of_lt_of_le zero_lt_one hz.1).integrableOn_Icc
  have h_tail : IntegrableOn ptDetIntegrand (Ioi 6) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 6)).const_mul 15).mono'
      ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 6 < z)
    rw [Real.norm_eq_abs]
    refine (ptDetIntegrand_tail_bound hz.le).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast, div_eq_mul_inv]
  rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 from (Ioo_union_Ici_eq_Ioi zero_lt_one).symm]
  exact h_oo.union (by rw [show Ici (1 : ℝ) = Icc 1 6 ∪ Ioi 6 from
    (Icc_union_Ioi_eq_Ici (by norm_num)).symm]; exact h_icc.union h_tail)

/-- Large-`ε` Pöschl–Teller one-loop correction benchmark `F_PT` (`eq:PT`). -/
noncomputable def ptOneLoopF : ℝ :=
  1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), ptDetIntegrand zeta

/-- Function-level unfolding of `ptOneLoopF`. -/
theorem ptOneLoopF_def : ptOneLoopF =
    1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), ptDetIntegrand zeta := by rfl

private noncomputable def ptAntideriv (z : ℝ) : ℝ :=
  z * ptDetIntegrand z - 3 * z / euclidFreq z +
    sqrt 3 * Real.arctan (z / (sqrt 3 * euclidFreq z))

private lemma hasDerivAt_ptDetIntegrand {z : ℝ} (hz : 0 < z) :
    HasDerivAt ptDetIntegrand
      ((z / euclidFreq z) * (4 / (4 * z ^ 2 + 3) + 2 / z ^ 2) - 3 * z / euclidFreq z ^ 3) z := by
  have hev : (fun t : ℝ ↦ log (ptHalfLineDet t)) =ᶠ[𝓝 z] fun t ↦
      (log (2 * euclidFreq t - 1) - log (2 * euclidFreq t + 1)) +
        (log (euclidFreq t - 1) - log (euclidFreq t + 1)) := by
    filter_upwards [Ioi_mem_nhds hz] with t (ht : 0 < t)
    have hs1 := one_lt_euclidFreq ht.ne'
    rw [ptHalfLineDet_apply, Real.log_div (mul_pos (by linarith) (by linarith)).ne'
      (mul_pos (by linarith) (by linarith)).ne',
      Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith)]; ring
  have hs := euclidFreq_pos z; have hs1 := one_lt_euclidFreq hz.ne'
  have hds := hasDerivAt_euclidFreq z; have hsq := euclidFreq_sq z; set w := z / euclidFreq z
  have h2m : HasDerivAt (fun t ↦ log (2 * euclidFreq t - 1)) (2 * w / (2 * euclidFreq z - 1)) z :=
    (((hds.const_mul 2).sub_const 1).log (by linarith)).congr_deriv (by ring)
  have h2p : HasDerivAt (fun t ↦ log (2 * euclidFreq t + 1)) (2 * w / (2 * euclidFreq z + 1)) z :=
    (((hds.const_mul 2).add_const 1).log (by linarith)).congr_deriv (by ring)
  have h1m : HasDerivAt (fun t ↦ log (euclidFreq t - 1)) (w / (euclidFreq z - 1)) z :=
    ((hds.sub_const 1).log (by linarith)).congr_deriv (by ring)
  have h1p : HasDerivAt (fun t ↦ log (euclidFreq t + 1)) (w / (euclidFreq z + 1)) z :=
    ((hds.add_const 1).log (by linarith)).congr_deriv (by ring)
  have hpair2 : HasDerivAt (fun t ↦ log (2 * euclidFreq t - 1) - log (2 * euclidFreq t + 1))
      (w * (4 / (4 * z ^ 2 + 3))) z := by
    refine (h2m.fun_sub h2p).congr_deriv ?_
    have h4 : 4 * z ^ 2 + 3 = (2 * euclidFreq z - 1) * (2 * euclidFreq z + 1) := by
      linear_combination -4 * hsq
    rw [h4, div_sub_div _ _ (by linarith : 2 * euclidFreq z - 1 ≠ 0)
      (by linarith : 2 * euclidFreq z + 1 ≠ 0), ← mul_div_assoc]; ring
  have hpair1 : HasDerivAt (fun t ↦ log (euclidFreq t - 1) - log (euclidFreq t + 1))
      (w * (2 / z ^ 2)) z := by
    refine (h1m.fun_sub h1p).congr_deriv ?_
    have h1 : z ^ 2 = (euclidFreq z - 1) * (euclidFreq z + 1) := by linear_combination -hsq
    rw [h1, div_sub_div _ _ (by linarith : euclidFreq z - 1 ≠ 0)
      (by linarith : euclidFreq z + 1 ≠ 0), ← mul_div_assoc]; ring
  have hlog : HasDerivAt (fun t ↦ log (ptHalfLineDet t))
      (w * (4 / (4 * z ^ 2 + 3) + 2 / z ^ 2)) z :=
    ((hpair2.fun_add hpair1).congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hborn : HasDerivAt (fun t ↦ ptBornIntegral / (2 * euclidFreq t))
      (-(3 * z / euclidFreq z ^ 3)) z := by
    rw [show (fun t ↦ ptBornIntegral / (2 * euclidFreq t)) = fun t ↦ 3 / euclidFreq t by
      ext t; rw [ptBornIntegral]; ring]
    refine ((hasDerivAt_const z (3 : ℝ)).div hds hs.ne').congr_deriv ?_
    dsimp only [w]; field_simp [hs.ne']; ring
  rw [show ptDetIntegrand = fun t ↦ log (ptHalfLineDet t) + ptBornIntegral / (2 * euclidFreq t)
    from funext ptDetIntegrand_apply]
  exact (hlog.fun_add hborn).congr_deriv (by dsimp only [w]; ring)

private lemma hasDerivAt_ptAntideriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt ptAntideriv (ptDetIntegrand z) z := by
  set s := euclidFreq z with hs_def
  have hs := euclidFreq_pos z; have hs' : s ≠ 0 := by rw [hs_def]; exact hs.ne'
  have hsq : s ^ 2 = 1 + z ^ 2 := by rw [hs_def, euclidFreq_sq z]
  have hlin : HasDerivAt (fun t ↦ 3 * t / euclidFreq t) (3 / s ^ 3) z := by
    rw [show (fun t ↦ 3 * t / euclidFreq t) = fun t ↦ 3 * (t / euclidFreq t) from
      funext fun t ↦ mul_div_assoc 3 t (euclidFreq t)]
    exact ((hasDerivAt_div_euclidFreq z).const_mul 3).congr_deriv (by rw [← hs_def]; ring)
  have harg : HasDerivAt (fun t ↦ t / (sqrt 3 * euclidFreq t)) (1 / (sqrt 3 * s ^ 3)) z := by
    rw [show (fun t ↦ t / (sqrt 3 * euclidFreq t)) = fun t ↦ (sqrt 3)⁻¹ * (t / euclidFreq t) by
      ext t; ring]
    exact ((hasDerivAt_div_euclidFreq z).const_mul (sqrt 3)⁻¹).congr_deriv
      (by rw [← hs_def]; ring)
  have harc : HasDerivAt (fun t ↦ sqrt 3 * Real.arctan (t / (sqrt 3 * euclidFreq t)))
      (3 / (s * (4 * z ^ 2 + 3))) z := by
    refine (((Real.hasDerivAt_arctan (z / (sqrt 3 * s))).comp z harg).const_mul
      (sqrt 3)).congr_deriv ?_
    rw [show 1 + (z / (sqrt 3 * s)) ^ 2 = (4 * z ^ 2 + 3) / (3 * s ^ 2) by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), one_add_div (by positivity)]
      congr 1; linear_combination 3 * hsq]
    field_simp [hs', (by positivity : sqrt 3 ≠ 0), (by positivity : 4 * z ^ 2 + 3 ≠ 0)]
  refine ((((hasDerivAt_id' z).mul (hasDerivAt_ptDetIntegrand hz)).sub hlin).add
    harc).congr_deriv ?_
  have hp1 : z * ((z / s) * (4 / (4 * z ^ 2 + 3))) + 3 / (s * (4 * z ^ 2 + 3)) = 1 / s := by
    field_simp [hs', (by positivity : 4 * z ^ 2 + 3 ≠ 0)]
  have hp2 : z * ((z / s) * (2 / z ^ 2)) = 2 / s := by field_simp [hs', hz.ne']
  have hp3 : z * (3 * z / s ^ 3) + 3 / s ^ 3 = 3 / s := by
    rw [show z * (3 * z / s ^ 3) + 3 / s ^ 3 = 3 * (1 + z ^ 2) / s ^ 3 by ring, ← hsq]
    field_simp [hs']
  rw [← hs_def]; linear_combination hp1 + hp2 - hp3

private lemma tendsto_ptAntideriv_nhdsGT_zero : Tendsto ptAntideriv (𝓝[>] 0) (𝓝 0) := by
  have hz_log : Tendsto (fun z : ℝ ↦ 2 * (z * log z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.const_mul
      2).mono_left nhdsWithin_le_nhds
  have hq_lim : Tendsto (fun z : ℝ ↦
      z * log ((2 * euclidFreq z - 1) / ((euclidFreq z + 1) ^ 2 * (2 * euclidFreq z + 1))))
      (𝓝[>] 0) (𝓝 0) := by
    have hq_cont : ContinuousAt (fun z : ℝ ↦
        (2 * euclidFreq z - 1) / ((euclidFreq z + 1) ^ 2 * (2 * euclidFreq z + 1))) 0 :=
      (((continuous_const.mul continuous_euclidFreq).sub continuous_const).div
        (((continuous_euclidFreq.add continuous_const).pow 2).mul
          ((continuous_const.mul continuous_euclidFreq).add continuous_const))
        fun z ↦ by dsimp; have := euclidFreq_pos z; positivity).continuousAt
    have hc : ContinuousAt (fun z : ℝ ↦ z * log ((2 * euclidFreq z - 1) /
        ((euclidFreq z + 1) ^ 2 * (2 * euclidFreq z + 1)))) 0 :=
      continuousAt_id.fun_mul ((Real.continuousAt_log
        (by rw [euclidFreq_zero]; norm_num)).comp hq_cont)
    simpa only [zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hborn_lim : Tendsto (fun z : ℝ ↦ z * (ptBornIntegral / (2 * euclidFreq z)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ z * (ptBornIntegral / (2 * euclidFreq z))) :=
      continuous_id.mul (continuous_const.div (continuous_const.mul continuous_euclidFreq)
        fun z ↦ mul_ne_zero two_ne_zero (euclidFreq_pos z).ne')
    simpa only [zero_mul] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlin_lim : Tendsto (fun z : ℝ ↦ 3 * z / euclidFreq z) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ 3 * z / euclidFreq z) :=
      (continuous_const.mul continuous_id).div continuous_euclidFreq
        fun z ↦ (euclidFreq_pos z).ne'
    simpa only [mul_zero, zero_div] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have harc_lim : Tendsto (fun z : ℝ ↦ sqrt 3 * Real.arctan (z / (sqrt 3 * euclidFreq z)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ sqrt 3 * Real.arctan (z / (sqrt 3 * euclidFreq z))) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div
        (continuous_const.mul continuous_euclidFreq) fun z ↦ mul_ne_zero
          (Real.sqrt_pos.mpr (by norm_num)).ne' (euclidFreq_pos z).ne'))
    simpa only [zero_div, Real.arctan_zero, mul_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have heq : ptAntideriv =ᶠ[𝓝[>] 0] fun z ↦
      (2 * (z * log z) + z * log ((2 * euclidFreq z - 1) /
        ((euclidFreq z + 1) ^ 2 * (2 * euclidFreq z + 1)))) +
      z * (ptBornIntegral / (2 * euclidFreq z)) - 3 * z / euclidFreq z +
      sqrt 3 * Real.arctan (z / (sqrt 3 * euclidFreq z)) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    have hs1 := one_lt_euclidFreq hz.ne'
    have hq_pos :
        0 < (2 * euclidFreq z - 1) / ((euclidFreq z + 1) ^ 2 * (2 * euclidFreq z + 1)) :=
      div_pos (by linarith) (mul_pos (pow_pos (by linarith) 2) (by linarith))
    dsimp only [ptAntideriv]
    rw [ptDetIntegrand_apply, ptHalfLineDet_eq_sq_mul z,
      Real.log_mul (pow_ne_zero 2 hz.ne') hq_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
  have hcomb := (((hz_log.add hq_lim).add hborn_lim).sub hlin_lim).add harc_lim
  rw [add_zero, add_zero, sub_zero, add_zero] at hcomb; exact hcomb.congr' heq.symm

private lemma tendsto_ptAntideriv_atTop :
    Tendsto ptAntideriv atTop (𝓝 (sqrt 3 * Real.pi / 6 - 3)) := by
  have hz_int : Tendsto (fun z : ℝ ↦ z * ptDetIntegrand z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 15)
    filter_upwards [Ici_mem_atTop (6 : ℝ)] with z (hz : 6 ≤ z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < z)]
    exact (mul_le_mul_of_nonneg_left (ptDetIntegrand_tail_bound hz) (by linarith)).trans_eq
      (by field_simp [(by linarith : z ≠ 0)])
  have hdiv_s : Tendsto (fun z : ℝ ↦ z / euclidFreq z) atTop (𝓝 1) := by
    have hinv2 : Tendsto (fun z : ℝ ↦ z⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    have hlim : Tendsto (fun z : ℝ ↦ 1 / sqrt (z⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
      simpa [one_div] using (hinv2.add_const 1).sqrt.inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z (hz : 0 < z)
    rw [euclidFreq_apply, show 1 + z ^ 2 = z ^ 2 * (z⁻¹ ^ 2 + 1) by field_simp [hz.ne'],
      Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]; field_simp [hz.ne']
  have hlin : Tendsto (fun z : ℝ ↦ 3 * z / euclidFreq z) atTop (𝓝 3) := by
    simpa using (hdiv_s.const_mul 3).congr fun z ↦ (mul_div_assoc 3 z (euclidFreq z)).symm
  have harc : Tendsto (fun z : ℝ ↦ sqrt 3 * Real.arctan (z / (sqrt 3 * euclidFreq z)))
      atTop (𝓝 (sqrt 3 * (Real.pi / 6))) := by
    have harg : Tendsto (fun z : ℝ ↦ z / (sqrt 3 * euclidFreq z)) atTop (𝓝 (sqrt 3)⁻¹) := by
      simpa using (hdiv_s.const_mul (sqrt 3)⁻¹).congr
        fun z ↦ show (sqrt 3)⁻¹ * (z / euclidFreq z) = z / (sqrt 3 * euclidFreq z) by ring
    simpa [Real.arctan_inv_sqrt_three] using
      (Real.continuous_arctan.continuousAt.tendsto.comp harg).const_mul (sqrt 3)
  have hcomb := (hz_int.sub hlin).add harc
  rw [zero_sub, show -3 + sqrt 3 * (Real.pi / 6) = sqrt 3 * Real.pi / 6 - 3 by ring] at hcomb
  exact hcomb.congr fun _ ↦ rfl

/-- Exact closed-form evaluation `F_PT = 1 / (4 √3) - 3 / (2 π)` (`eq:PT`). -/
theorem ptOneLoopF_eq : ptOneLoopF = 1 / (4 * sqrt 3) - 3 / (2 * Real.pi) := by
  have hcont0 : ContinuousWithinAt ptAntideriv (Ici 0) 0 :=
    continuousWithinAt_Ici_zero_of_tendsto_nhdsGT (by simp [ptAntideriv])
      tendsto_ptAntideriv_nhdsGT_zero
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0
    (fun z (hz : 0 < z) ↦ hasDerivAt_ptAntideriv hz) integrableOn_ptDetIntegrand
    tendsto_ptAntideriv_atTop
  rw [show ptAntideriv 0 = 0 by simp [ptAntideriv], sub_zero] at hftc
  rw [ptOneLoopF_def, hftc]
  have h3sq : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc 1 / (2 * Real.pi) * (sqrt 3 * Real.pi / 6 - 3)
      = sqrt 3 / 12 - 3 / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]; ring
    _ = sqrt 3 ^ 2 / (12 * sqrt 3) - 3 / (2 * Real.pi) := by
        field_simp [(by positivity : sqrt 3 ≠ 0)]
    _ = 1 / (4 * sqrt 3) - 3 / (2 * Real.pi) := by rw [h3sq]; ring

/-- Rigorous numerical enclosure `-0.3332 < F_PT < -0.3331` (`eq:PT`). -/
theorem ptOneLoopF_bounds : -(0.3332 : ℝ) < ptOneLoopF ∧ ptOneLoopF < -(0.3331 : ℝ) := by
  rw [ptOneLoopF_eq]
  have hs1 : (1.73205 : ℝ) < sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : sqrt 3 < (1.73206 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h1 := one_div_lt_one_div_of_lt (by positivity)
    (by linarith : 4 * (1.73205 : ℝ) < 4 * sqrt 3)
  have h2 := one_div_lt_one_div_of_lt (by positivity)
    (by linarith : 4 * sqrt 3 < 4 * (1.73206 : ℝ))
  have h3 : 3 / (2 * (3.141593 : ℝ)) < 3 / (2 * Real.pi) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_d6])
  have h4 : 3 / (2 * Real.pi) < 3 / (2 * (3.141592 : ℝ)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [Real.pi_gt_d6])
  constructor <;> linarith

/-- Strict negativity `ptOneLoopF < 0` of the Pöschl–Teller one-loop benchmark. -/
theorem ptOneLoopF_lt_zero : ptOneLoopF < 0 := by linarith [ptOneLoopF_bounds.2]

/-! ### 3. Small-`ε` Uniform Vacuum Energy Density, Cavity Bulk Shift, and `M_K` -/

/-- Normal-ordered uniform vacuum energy density integrand (`eq:density`):
`(√(p² + a) - √(p² + 1) - (a - 1) / (2 √(p² + 1))) / (4 π)`. -/
noncomputable def uniformVacDensityIntegrand (a p : ℝ) : ℝ :=
  (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1) - (a - 1) / (2 * sqrt (p ^ 2 + 1))) / (4 * Real.pi)

/-- Function-level unfolding of `uniformVacDensityIntegrand`. -/
theorem uniformVacDensityIntegrand_def (a : ℝ) : uniformVacDensityIntegrand a = fun p ↦
    (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1) - (a - 1) / (2 * sqrt (p ^ 2 + 1))) / (4 * Real.pi) := by
  rfl

/-- Pointwise evaluation of `uniformVacDensityIntegrand`. -/
@[simp] theorem uniformVacDensityIntegrand_apply (a p : ℝ) : uniformVacDensityIntegrand a p =
    (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1) - (a - 1) / (2 * sqrt (p ^ 2 + 1))) / (4 * Real.pi) := by
  rfl

/-- Even parity `uniformVacDensityIntegrand a (-p) = uniformVacDensityIntegrand a p`. -/
theorem uniformVacDensityIntegrand_neg (a p : ℝ) :
    uniformVacDensityIntegrand a (-p) = uniformVacDensityIntegrand a p := by
  simp [uniformVacDensityIntegrand_apply]

/-- Normal-ordered uniform vacuum energy density `ℰ(a) = ∫_ℝ uniformVacDensityIntegrand a p dp`
(`eq:density`). -/
noncomputable def uniformVacDensity (a : ℝ) : ℝ := ∫ p : ℝ, uniformVacDensityIntegrand a p

/-- Function-level unfolding of `uniformVacDensity`. -/
theorem uniformVacDensity_def (a : ℝ) :
    uniformVacDensity a = ∫ p : ℝ, uniformVacDensityIntegrand a p := by rfl

/-- Normalization `ℰ(1) = 0` at the outer asymptotic mass squared `a = 1`. -/
@[simp] theorem uniformVacDensity_one : uniformVacDensity 1 = 0 := by
  rw [uniformVacDensity_def]; simp [uniformVacDensityIntegrand_apply]

private lemma uniformVacDensityIntegrand_eq_neg_sq_div {a p : ℝ} (ha : 0 < a) :
    uniformVacDensityIntegrand a p =
      -(a - 1) ^ 2 / (8 * Real.pi * sqrt (p ^ 2 + 1) *
        (sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1)) ^ 2) := by
  set A := sqrt (p ^ 2 + a); set B := sqrt (p ^ 2 + 1)
  have hB : 0 < B := by positivity
  have hdiff : A ^ 2 - B ^ 2 = a - 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hsub : A - B = (a - 1) / (A + B) := by
    rw [eq_div_iff (by positivity)]; linear_combination hdiff
  rw [uniformVacDensityIntegrand_apply, hsub,
    show ((a - 1) / (A + B) - (a - 1) / (2 * B)) / (4 * Real.pi) =
      (a - 1) * ((B - A) * (A + B)) / (8 * Real.pi * B * (A + B) ^ 2) by
      field_simp [Real.pi_ne_zero, hB.ne', (by positivity : A + B ≠ 0)]; ring,
    show (B - A) * (A + B) = -(a - 1) by linear_combination -hdiff]
  ring

private lemma abs_uniformVacDensityIntegrand_le {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    |uniformVacDensityIntegrand a p| ≤ (a - 1) ^ 2 / (8 * Real.pi * p ^ 3) := by
  rw [uniformVacDensityIntegrand_eq_neg_sq_div ha, abs_div, abs_neg, abs_sq,
    abs_of_pos (by positivity)]
  have hp0 : 0 < p := by linarith
  have hB : p ≤ sqrt (p ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
  have hAB : p ^ 2 ≤ (sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1)) ^ 2 :=
    pow_le_pow_left₀ hp0.le (by linarith [Real.sqrt_nonneg (p ^ 2 + a)]) 2
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  calc 8 * Real.pi * p ^ 3 = 8 * Real.pi * (p * p ^ 2) := by ring
    _ ≤ 8 * Real.pi * (sqrt (p ^ 2 + 1) * (sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1)) ^ 2) := by gcongr
    _ = 8 * Real.pi * sqrt (p ^ 2 + 1) * (sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1)) ^ 2 := by ring

private lemma continuous_uniformVacDensityIntegrand (a : ℝ) :
    Continuous (uniformVacDensityIntegrand a) := by
  rw [show uniformVacDensityIntegrand a = fun p ↦
    (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1) - (a - 1) / (2 * sqrt (p ^ 2 + 1))) / (4 * Real.pi)
    from uniformVacDensityIntegrand_def a]
  exact (((Real.continuous_sqrt.comp (by fun_prop)).sub
    (Real.continuous_sqrt.comp (by fun_prop))).sub
    (continuous_const.div (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop)))
      fun p ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')).div_const _

/-- Global integrability of `uniformVacDensityIntegrand a` on `ℝ` for every `0 < a`. -/
theorem integrable_uniformVacDensityIntegrand {a : ℝ} (ha : 0 < a) :
    Integrable (uniformVacDensityIntegrand a) := by
  refine (integrable_of_even_Ioi (uniformVacDensityIntegrand_neg a) ?_).1
  have hcont := continuous_uniformVacDensityIntegrand a
  have h_icc : IntegrableOn (uniformVacDensityIntegrand a) (Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_tail : IntegrableOn (uniformVacDensityIntegrand a) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 1)).const_mul ((a - 1) ^ 2 / (8 * Real.pi))).mono'
      (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 1 < p)
    rw [Real.norm_eq_abs]
    refine (abs_uniformVacDensityIntegrand_le ha hp.le).trans_eq ?_
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast]
    ring
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact h_icc.union h_tail

private noncomputable def vacAntideriv (a p : ℝ) : ℝ :=
  1 / 2 * (p * (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1)) +
    a * (Real.arsinh (p / sqrt a) - Real.arsinh p)) / (4 * Real.pi)

private lemma vacAntideriv_zero (a : ℝ) : vacAntideriv a 0 = 0 := by
  simp [vacAntideriv]

private lemma hasDerivAt_vacAntideriv {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (vacAntideriv a) (uniformVacDensityIntegrand a p) p := by
  set A := sqrt (p ^ 2 + a); set B := sqrt (p ^ 2 + 1)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hA2 : A ^ 2 = p ^ 2 + a := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = p ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hdA : HasDerivAt (fun t : ℝ ↦ sqrt (t ^ 2 + a)) (p / A) p := by
    refine ((by convert (hasDerivAt_pow 2 p).add_const a using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 + a) (2 * p) p).sqrt (by positivity)).congr_deriv ?_
    dsimp only [A]; field_simp [hA.ne']
  have hdB : HasDerivAt (fun t : ℝ ↦ sqrt (t ^ 2 + 1)) (p / B) p := by
    refine ((by convert (hasDerivAt_pow 2 p).add_const 1 using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * p) p).sqrt (by positivity)).congr_deriv ?_
    dsimp only [B]; field_simp [hB.ne']
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (sqrt (t ^ 2 + a) - sqrt (t ^ 2 + 1)))
      ((A - B) + p * (p / A - p / B)) p :=
    ((hasDerivAt_id' p).fun_mul (hdA.fun_sub hdB)).congr_deriv (by ring)
  have harsA : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / sqrt a)) (1 / A) p := by
    have hcomp :=
      (Real.hasDerivAt_arsinh (p / sqrt a)).comp p ((hasDerivAt_id' p).div_const (sqrt a))
    have hscale : sqrt (1 + (p / sqrt a) ^ 2) * sqrt a = A := by
      rw [← Real.sqrt_sq (Real.sqrt_pos.mpr ha).le, ← Real.sqrt_mul (by positivity)]
      congr 1; simp only [div_pow, Real.sq_sqrt ha.le]; field_simp [ha.ne']; ring
    refine hcomp.congr_deriv ?_; rw [one_div, ← mul_inv, hscale, one_div]
  have hars1 : HasDerivAt Real.arsinh (1 / B) p := by
    simpa [B, one_div, add_comm] using Real.hasDerivAt_arsinh p
  refine (((hmul.fun_add ((harsA.fun_sub hars1).const_mul a)).const_mul (1 / 2 : ℝ)).div_const
    (4 * Real.pi)).congr_deriv ?_
  have hpA : p * (p / A) + a * (1 / A) = A := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div, ← sq, ← hA2, sq,
      mul_div_cancel_right₀ _ hA.ne']
  have hpB : p * (p / B) + a * (1 / B) = B + (a - 1) / B := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div, ← sq,
      show p ^ 2 + a = B ^ 2 + (a - 1) by linarith, add_div, sq, mul_div_cancel_right₀ _ hB.ne']
  rw [uniformVacDensityIntegrand_apply]
  linear_combination (1 / 2 / (4 * Real.pi)) * (hpA - hpB)

private lemma tendsto_vacAntideriv_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (vacAntideriv a) atTop (𝓝 ((a - 1 - a * log a) / (16 * Real.pi))) := by
  have hinv2 : Tendsto (fun p : ℝ ↦ p⁻¹ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2; rwa [zero_pow two_ne_zero] at h
  have hp_diff : Tendsto (fun p : ℝ ↦ p * (sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1)))
      atTop (𝓝 ((a - 1) / 2)) := by
    have hden_lim : Tendsto (fun p : ℝ ↦ sqrt (1 + a * p⁻¹ ^ 2) + sqrt (1 + p⁻¹ ^ 2))
        atTop (𝓝 (1 + 1)) := by
      simpa using ((hinv2.const_mul a).const_add 1).sqrt.add (hinv2.const_add 1).sqrt
    have hq_lim := (tendsto_const_nhds (x := a - 1)).div hden_lim (by norm_num)
    rw [one_add_one_eq_two] at hq_lim
    refine hq_lim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with p (hp : 0 < p)
    have hA : sqrt (p ^ 2 + a) = p * sqrt (1 + a * p⁻¹ ^ 2) := by
      rw [show p ^ 2 + a = p ^ 2 * (1 + a * p⁻¹ ^ 2) by field_simp [hp.ne'],
        Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
    have hB : sqrt (p ^ 2 + 1) = p * sqrt (1 + p⁻¹ ^ 2) := by
      rw [show p ^ 2 + 1 = p ^ 2 * (1 + p⁻¹ ^ 2) by field_simp [hp.ne'],
        Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
    have hdiv_sub : sqrt (p ^ 2 + a) - sqrt (p ^ 2 + 1) =
        (a - 1) / (sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1)) := by
      rw [eq_div_iff (by positivity : sqrt (p ^ 2 + a) + sqrt (p ^ 2 + 1) ≠ 0)]
      linear_combination Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + a) -
        Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + 1)
    dsimp only [Pi.div_apply]; rw [hdiv_sub, hA, hB]
    have hsum_pos : 0 < sqrt (1 + a * p⁻¹ ^ 2) + sqrt (1 + p⁻¹ ^ 2) := by positivity
    field_simp [hp.ne', hsum_pos.ne']
  have hars_diff : Tendsto (fun p : ℝ ↦ Real.arsinh (p / sqrt a) - Real.arsinh p)
      atTop (𝓝 (-(1 / 2 * log a))) := by
    have ha_pos : 0 < sqrt a := Real.sqrt_pos.mpr ha
    have hnum_lim : Tendsto (fun p : ℝ ↦ 1 / sqrt a + sqrt (p⁻¹ ^ 2 + 1 / a))
        atTop (𝓝 (1 / sqrt a + 1 / sqrt a)) := by
      have h2 := (hinv2.add_const (1 / a)).sqrt
      rw [zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one] at h2
      exact tendsto_const_nhds.add h2
    have hden_lim : Tendsto (fun p : ℝ ↦ 1 + sqrt (p⁻¹ ^ 2 + 1)) atTop (𝓝 (1 + 1)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv2.add_const 1).sqrt
    have hrat_lim := hnum_lim.div hden_lim (by norm_num)
    rw [show (1 / sqrt a + 1 / sqrt a) / (1 + 1) = (sqrt a)⁻¹ by rw [one_div]; ring] at hrat_lim
    have hlog_lim := (Real.continuousAt_log (inv_ne_zero ha_pos.ne')).tendsto.comp hrat_lim
    have hlog_val : log (sqrt a)⁻¹ = -(1 / 2 * log a) := by
      rw [Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow ha]
    rw [hlog_val] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with p (hp : 0 < p)
    have hA_eq : p / sqrt a + sqrt (1 + (p / sqrt a) ^ 2) =
        p * (1 / sqrt a + sqrt (p⁻¹ ^ 2 + 1 / a)) := by
      have hsq : sqrt (1 + (p / sqrt a) ^ 2) = p * sqrt (p⁻¹ ^ 2 + 1 / a) := by
        rw [show 1 + (p / sqrt a) ^ 2 = p ^ 2 * (p⁻¹ ^ 2 + 1 / a) by
          rw [div_pow, Real.sq_sqrt ha.le]; field_simp [hp.ne', ha.ne'],
          Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
      rw [hsq]; ring
    have hB_eq : p + sqrt (1 + p ^ 2) = p * (1 + sqrt (p⁻¹ ^ 2 + 1)) := by
      have hsq : sqrt (1 + p ^ 2) = p * sqrt (p⁻¹ ^ 2 + 1) := by
        rw [show 1 + p ^ 2 = p ^ 2 * (p⁻¹ ^ 2 + 1) by field_simp [hp.ne'],
          Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
      rw [hsq]; ring
    have hE1 : 0 < p / sqrt a + sqrt (1 + (p / sqrt a) ^ 2) := by
      rw [← Real.exp_arsinh]; exact Real.exp_pos _
    have hE2 : 0 < p + sqrt (1 + p ^ 2) := by rw [← Real.exp_arsinh]; exact Real.exp_pos _
    dsimp only [Function.comp_apply, Pi.div_apply]
    rw [← Real.log_exp (Real.arsinh (p / sqrt a)), ← Real.log_exp (Real.arsinh p),
      Real.exp_arsinh, Real.exp_arsinh, ← Real.log_div hE1.ne' hE2.ne', hA_eq, hB_eq,
      mul_div_mul_left _ _ hp.ne']
  have hcomb :=
    ((hp_diff.add (hars_diff.const_mul a)).const_mul (1 / 2 : ℝ)).div_const (4 * Real.pi)
  rwa [show 1 / 2 * ((a - 1) / 2 + a * -(1 / 2 * log a)) / (4 * Real.pi) =
    (a - 1 - a * log a) / (16 * Real.pi) by ring] at hcomb

/-- Exact closed-form normal-ordered uniform vacuum energy density (`eq:density`):
`ℰ(a) = (a - 1 - a log a) / (8 π)` for all `0 < a`. -/
theorem uniformVacDensity_eq {a : ℝ} (ha : 0 < a) :
    uniformVacDensity a = (a - 1 - a * log a) / (8 * Real.pi) := by
  have hint := integrable_uniformVacDensityIntegrand ha
  have heven := integrable_of_even_Ioi (uniformVacDensityIntegrand_neg a) hint.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun p _ ↦ hasDerivAt_vacAntideriv ha p) hint.integrableOn (tendsto_vacAntideriv_atTop ha)
  rw [vacAntideriv_zero, sub_zero] at hftc
  rw [uniformVacDensity_def, heven.2, hftc]
  ring

/-- Exact derivative `ℰ'(a) = -log a / (8 π)` of the uniform vacuum energy density for `0 < a`. -/
theorem hasDerivAt_uniformVacDensity {a : ℝ} (ha : 0 < a) :
    HasDerivAt uniformVacDensity (-log a / (8 * Real.pi)) a := by
  have hev : uniformVacDensity =ᶠ[𝓝 a] fun b ↦ (b - 1 - b * log b) / (8 * Real.pi) :=
    Eventually.mono (Ioi_mem_nhds ha) fun b hb ↦ uniformVacDensity_eq hb
  have hd : HasDerivAt (fun b : ℝ ↦ (b - 1 - b * log b) / (8 * Real.pi))
      (-log a / (8 * Real.pi)) a := by
    have h1 : HasDerivAt (fun b : ℝ ↦ b - 1) 1 a :=
      by simpa using (hasDerivAt_id' a).sub_const 1
    have h2 : HasDerivAt (fun b : ℝ ↦ b * log b) (1 * log a + a * a⁻¹) a :=
      (hasDerivAt_id' a).mul (Real.hasDerivAt_log ha.ne')
    refine ((h1.sub h2).div_const (8 * Real.pi)).congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ ha.ne']; ring
  exact hd.congr_of_eventuallyEq hev

/-- Exact central-plateau vacuum energy density `ℰ(1/4) = (log 4 - 3) / (32 π)`. -/
theorem uniformVacDensity_quarter :
    uniformVacDensity (1 / 4) = (log 4 - 3) / (32 * Real.pi) := by
  rw [uniformVacDensity_eq (by norm_num), show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- Strict negativity `ℰ(1/4) < 0` of the central-plateau vacuum energy density. -/
theorem uniformVacDensity_quarter_lt_zero : uniformVacDensity (1 / 4) < 0 := by
  rw [uniformVacDensity_quarter]
  have hexp3 : (4 : ℝ) < exp 3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) 3
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  exact div_neg_of_neg_of_pos
    (by linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3]) (by positivity)

/-- Leading small-`ε` cavity bulk shift `-(3 - log 4) / (8 π) * log(2 / ε)` (`eq:small`). -/
noncomputable def cavityBulkOneLoopShift (eps : ℝ) : ℝ :=
  -((3 - log 4) / (8 * Real.pi)) * log (2 / eps)

/-- Function-level unfolding of `cavityBulkOneLoopShift`. -/
theorem cavityBulkOneLoopShift_def : cavityBulkOneLoopShift = fun eps ↦
    -((3 - log 4) / (8 * Real.pi)) * log (2 / eps) := by rfl

/-- Pointwise evaluation of `cavityBulkOneLoopShift`. -/
@[simp] theorem cavityBulkOneLoopShift_apply (eps : ℝ) : cavityBulkOneLoopShift eps =
    -((3 - log 4) / (8 * Real.pi)) * log (2 / eps) := by rfl

/-- Exact equality `(4 log(2 / ε)) ℰ(1/4) = cavityBulkOneLoopShift ε`. -/
theorem four_mul_log_mul_uniformVacDensity_quarter (eps : ℝ) :
    (4 * log (2 / eps)) * uniformVacDensity (1 / 4) = cavityBulkOneLoopShift eps := by
  rw [uniformVacDensity_quarter, cavityBulkOneLoopShift_apply]; ring

/-- Exact equality `subkinkSep ε * ℰ(1/4) = cavityBulkOneLoopShift ε`. -/
theorem subkinkSep_mul_uniformVacDensity_quarter (eps : ℝ) :
    subkinkSep eps * uniformVacDensity (1 / 4) = cavityBulkOneLoopShift eps := by
  rw [subkinkSep_eq, four_mul_log_mul_uniformVacDensity_quarter]

/-- Exact equality `(2 * subkinkCenter ε) * ℰ(1/4) = cavityBulkOneLoopShift ε`. -/
theorem two_mul_subkinkCenter_mul_uniformVacDensity_quarter (eps : ℝ) :
    (2 * subkinkCenter eps) * uniformVacDensity (1 / 4) = cavityBulkOneLoopShift eps := by
  rw [← subkinkSep_def, subkinkSep_mul_uniformVacDensity_quarter]

/-- Quantitative `O(ε²)` error bound between the exact subkink-crossing separation
`4 arsinh(1 / ε)` (where `ε sinh(X / 2) = 1`) multiplied by `ℰ(1/4)` and the logarithmic bulk
prediction `cavityBulkOneLoopShift eps` for all `0 < ε`. -/
theorem abs_exactSubkinkSep_mul_uniformVacDensity_sub_le {eps : ℝ} (heps0 : 0 < eps) :
    |(4 * Real.arsinh (1 / eps)) * uniformVacDensity (1 / 4) - cavityBulkOneLoopShift eps| ≤
      |uniformVacDensity (1 / 4)| * eps ^ 2 := by
  rw [← four_mul_log_mul_uniformVacDensity_quarter eps, ← sub_mul, abs_mul]
  have hars_eq : Real.arsinh (1 / eps) - log (2 / eps) =
      log ((1 + sqrt (1 + eps ^ 2)) / 2) := by
    rw [← Real.log_exp (Real.arsinh (1 / eps)), Real.exp_arsinh]
    have hsq : sqrt (1 + (1 / eps) ^ 2) = sqrt (1 + eps ^ 2) / eps := by
      rw [show 1 + (1 / eps) ^ 2 = (1 + eps ^ 2) / eps ^ 2 by field_simp [heps0.ne']; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq heps0.le]
    rw [show 1 / eps + sqrt (1 + (1 / eps) ^ 2) =
        (2 / eps) * ((1 + sqrt (1 + eps ^ 2)) / 2) by rw [hsq]; field_simp [heps0.ne'],
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hsqrt_le : sqrt (1 + eps ^ 2) ≤ 1 + eps ^ 2 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (eps ^ 2)]⟩
  have hlog_nn : 0 ≤ log ((1 + sqrt (1 + eps ^ 2)) / 2) := Real.log_nonneg (by
    linarith [Real.one_le_sqrt.mpr (by linarith [sq_nonneg eps] : 1 ≤ 1 + eps ^ 2)])
  have hlog_le : log ((1 + sqrt (1 + eps ^ 2)) / 2) ≤ eps ^ 2 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + sqrt (1 + eps ^ 2)) / 2)]
  have hdiff : |4 * Real.arsinh (1 / eps) - 4 * log (2 / eps)| ≤ eps ^ 2 := by
    rw [show 4 * Real.arsinh (1 / eps) - 4 * log (2 / eps) =
      4 * (Real.arsinh (1 / eps) - log (2 / eps)) by ring, hars_eq, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hlog_nn]
    linarith
  exact (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Vacuum-subtracted one-loop Christ–Lee kink rest mass `M_K(ε)` (`Sec. 5.4.5`). -/
noncomputable def oneLoopKinkMass (lam v eps : ℝ) : ℝ :=
  classicalMass lam v eps + vacuumMass lam v * oneLoopDetF eps

/-- Function-level unfolding of `oneLoopKinkMass`. -/
theorem oneLoopKinkMass_def (lam v eps : ℝ) : oneLoopKinkMass lam v eps =
    classicalMass lam v eps + vacuumMass lam v * oneLoopDetF eps := by rfl

/-- Pointwise evaluation of `oneLoopKinkMass`. -/
theorem oneLoopKinkMass_apply (lam v eps : ℝ) : oneLoopKinkMass lam v eps =
    classicalMass lam v eps + vacuumMass lam v * oneLoopDetF eps := by rfl

/-- Strict negative mass shift `M_K(ε) < M_cl(ε)` for `0 < lam`, `0 < v`, `eps ≠ 0`. -/
theorem oneLoopKinkMass_lt_classicalMass {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) : oneLoopKinkMass lam v eps < classicalMass lam v eps := by
  rw [oneLoopKinkMass_apply]
  nlinarith [vacuumMass_pos hlam hv, oneLoopDetF_neg heps]

/-! ### 4. Appendix C Large-`ζ` UV Asymptotic and Cutoff Tail (`-1 / (32 π T²) ∫ u_ε²`) -/

private lemma localizedWell_le_exp_abs {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    localizedWell eps X ≤ 6 * (3 + eps ^ 2) / eps ^ 2 * exp (-|X|) := by
  have heq : localizedWell eps X = localizedWell |eps| X := by
    simp only [localizedWell_def, dimlessKink_sq, sq_abs]
  simpa only [heq, sq_abs] using localizedWell_le_exp (abs_pos.mpr heps) X

private lemma abs_deriv_localizedWell_le {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    |deriv (localizedWell eps) X| ≤ 3 * (14 + 2 * eps ^ 2) / eps ^ 2 * exp (-|X|) := by
  set χ := dimlessKink eps; set D := 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2
  have hDpos : 0 < D := by positivity
  have hχ2 : HasDerivAt (fun t ↦ χ t ^ 2) (2 * χ X * deriv χ X) X := by
    convert (by rw [deriv_dimlessKink]; exact hasDerivAt_dimlessKink eps X :
      HasDerivAt χ (deriv χ X) X).pow 2 using 1
    norm_num
  have hd_u : HasDerivAt (localizedWell eps)
      (3 * (4 - 2 * eps ^ 2 - 10 * χ X ^ 2) / (2 * (1 + eps ^ 2)) * (χ X * deriv χ X)) X := by
    have heq : (fun t ↦ 3 * ((1 - χ t ^ 2) * (1 + 2 * eps ^ 2 + 5 * χ t ^ 2)) /
        (4 * (1 + eps ^ 2))) = localizedWell eps := by ext t; rw [localizedWell_def]; ring
    have h2 := ((((hasDerivAt_const X (1 : ℝ)).fun_sub hχ2).fun_mul
      ((hχ2.const_mul 5).const_add (1 + 2 * eps ^ 2))).const_mul 3).div_const (4 * (1 + eps ^ 2))
    rw [heq] at h2; refine h2.congr_deriv ?_
    field_simp [(by positivity : (4 * (1 + eps ^ 2) : ℝ) ≠ 0)]; ring
  have hχ_sq : χ X ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one (a := χ X)).mpr (abs_dimlessKink_lt_one eps X)
  have hpre : |3 * (4 - 2 * eps ^ 2 - 10 * χ X ^ 2) / (2 * (1 + eps ^ 2))| ≤
      3 * (14 + 2 * eps ^ 2) / (2 * (1 + eps ^ 2)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + eps ^ 2))]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [sq_nonneg eps, sq_nonneg (χ X)],
       by linarith [sq_nonneg eps, sq_nonneg (χ X)]⟩) (by positivity)
  have hsinh : |Real.sinh (X / 2)| ≤ Real.cosh (X / 2) := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    exact ⟨by linarith [Real.exp_pos (X / 2), Real.exp_pos (-(X / 2))],
      by linarith [Real.exp_pos (X / 2), Real.exp_pos (-(X / 2))]⟩
  have hprod_eq : χ X * deriv χ X =
      eps ^ 2 * (1 + eps ^ 2) * Real.sinh (X / 2) * Real.cosh (X / 2) / (2 * D ^ 2) := by
    dsimp only [χ, D]; rw [dimlessKink_def, deriv_dimlessKink, div_mul_div_comm]
    set S := sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)
    have hS : S ^ 2 = 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := Real.sq_sqrt hDpos.le
    rw [show S * (2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) * S) =
      2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) * S ^ 2 by ring, hS]; ring
  have hprod_le : |χ X * deriv χ X| ≤ 2 * (1 + eps ^ 2) / eps ^ 2 * exp (-|X|) := by
    rw [hprod_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * D ^ 2), abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg eps), abs_of_pos (by positivity : 0 < 1 + eps ^ 2),
      abs_of_pos (Real.cosh_pos _)]
    have hnum : eps ^ 2 * (1 + eps ^ 2) * |Real.sinh (X / 2)| * Real.cosh (X / 2) ≤
        (1 + eps ^ 2) * D := by
      calc eps ^ 2 * (1 + eps ^ 2) * |Real.sinh (X / 2)| * Real.cosh (X / 2)
          ≤ eps ^ 2 * (1 + eps ^ 2) * Real.cosh (X / 2) * Real.cosh (X / 2) := by gcongr
        _ = (1 + eps ^ 2) * (eps ^ 2 * Real.cosh (X / 2) ^ 2) := by ring
        _ ≤ (1 + eps ^ 2) * D := by dsimp [D]; gcongr; linarith
    have h1 : eps ^ 2 * (1 + eps ^ 2) * |Real.sinh (X / 2)| * Real.cosh (X / 2) / (2 * D ^ 2) ≤
        (1 - χ X ^ 2) / 2 := by
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
      dsimp only [χ, D]; rw [one_sub_dimlessKink_sq]; field_simp [hDpos.ne']
    have h1_sub : 1 - χ X ^ 2 ≤ 4 * (1 + eps ^ 2) / eps ^ 2 * exp (-|X|) := by
      simpa only [χ, dimlessKink_sq, sq_abs] using
        one_sub_dimlessKink_sq_le_exp (abs_pos.mpr heps) X
    exact h1.trans ((div_le_div_of_nonneg_right h1_sub two_pos.le).trans_eq (by ring))
  rw [hd_u.deriv, abs_mul]
  exact (mul_le_mul hpre hprod_le (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp [(by positivity : 1 + eps ^ 2 ≠ 0), sq_pos_of_ne_zero heps |>.ne'])

private lemma riccatiR_le_div_euclidFreq {eps zeta : ℝ} (heps : eps ≠ 0)
    (hsM : 6 * (3 + eps ^ 2) / eps ^ 2 < euclidFreq zeta ^ 2) (X : ℝ) :
    riccatiR eps zeta X ≤ (6 * (3 + eps ^ 2) / eps ^ 2) / euclidFreq zeta := by
  set M := 6 * (3 + eps ^ 2) / eps ^ 2; set s := euclidFreq zeta; set r := riccatiR eps zeta
  have hs0 : 0 < s := euclidFreq_pos zeta; have hM0 : 0 < M := by positivity
  have hu_le : ∀ t, localizedWell eps t ≤ M := fun t ↦ (localizedWell_le_exp_abs heps t).trans
    (mul_le_of_le_one_right hM0.le (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])))
  have hr_lt_s : ∀ t, r t < s := fun t ↦ by
    have hmono : StrictMono (deriv (jostDetSol eps zeta)) := strictMono_of_deriv_pos fun y ↦ by
      rw [deriv_deriv_jostDetSol heps zeta y]
      exact mul_pos (by linarith [hu_le y]) (jostDetSol_pos heps zeta y)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      ((tendsto_exp_mul_deriv_jostDetSol heps zeta).eventually
        (gt_mem_nhds (by linarith : -s < 0)))
    have hlt : deriv (jostDetSol eps zeta) (max (t + 1) R₀) < 0 := by
      by_contra hle; push Not at hle
      linarith [hR₀ _ (le_max_right (t + 1) R₀),
        mul_nonneg (Real.exp_pos (s * max (t + 1) R₀)).le hle]
    dsimp only [r]; rw [riccatiR_apply]
    linarith [div_neg_of_neg_of_pos ((hmono (by linarith [le_max_left (t + 1) R₀] :
      t < max (t + 1) R₀)).trans hlt) (jostDetSol_pos heps zeta t)]
  by_contra hgt; push Not at hgt
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_riccatiR_atTop heps zeta).eventually (gt_mem_nhds (div_pos hM0 hs0)))
  set R := max (X + 1) R₀
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_riccatiR heps zeta t).continuousAt
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := ((isCompact_Icc (a := X) (b := R)).inter_right
    (isClosed_le hr_cont continuous_const)).exists_isLeast
    ⟨R, right_mem_Icc.mpr (by linarith [le_max_left (X + 1) R₀]), (hR₀ R (le_max_right _ _)).le⟩
  have hXt₁ : X < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦
    absurd (by have := ht₁_mem.2; rwa [← heq] at this : r X ≤ M / s) (not_le_of_gt hgt)
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope r _ hXt₁ hr_cont.continuousOn
    fun t _ ↦ hasDerivAt_riccatiR heps zeta t
  have hrc1 : M / s < r c := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (ht₁_min ⟨⟨hc.1.le, hc.2.le.trans ht₁_mem.1.2⟩, hle⟩) hc.2
  have h1 : M < r c * (2 * s - r c) := by
    have := (div_lt_iff₀ hs0).mp hrc1; nlinarith [hr_lt_s c, riccatiR_pos heps zeta c]
  have hderiv_pos : 0 < 2 * s * r c - r c ^ 2 - localizedWell eps c := by
    have hu_c := hu_le c; nlinarith
  have hrt1 : r t₁ ≤ M / s := ht₁_mem.2
  have hslope_neg : (r t₁ - r X) / (t₁ - X) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith [hce]

private lemma integrable_localizedWell_sq {eps : ℝ} (heps : eps ≠ 0) :
    Integrable (fun X : ℝ ↦ localizedWell eps X ^ 2) ∧
      ∫ X : ℝ, localizedWell eps X ^ 2 = 2 * ∫ X in Ioi (0 : ℝ), localizedWell eps X ^ 2 := by
  set M := 6 * (3 + eps ^ 2) / eps ^ 2
  have hi : IntegrableOn (fun X : ℝ ↦ localizedWell eps X ^ 2) (Ioi 0) :=
    (((integrableOn_localizedWell heps).mono_set Ioi_subset_Ici_self).const_mul M).mono'
      ((contDiff_localizedWell eps).continuous.pow 2).aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with X _
          rw [Real.norm_eq_abs, abs_sq, sq]
          have hle := (localizedWell_le_exp_abs heps X).trans
            (mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg X])))
          exact mul_le_mul_of_nonneg_right hle (localizedWell_nonneg eps X))
  exact integrable_of_even_Ioi (fun X ↦ by rw [localizedWell_neg]) hi

private lemma integrableOn_Ioi0_of_abs_le {f g : ℝ → ℝ} (C : ℝ) (hf : Continuous f)
    (hg : IntegrableOn g (Ioi 0)) (hbd : ∀ X > (0 : ℝ), |f X| ≤ C * g X) :
    IntegrableOn f (Ioi 0) :=
  (hg.const_mul C).mono' hf.aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        rw [Real.norm_eq_abs]; exact hbd X hX)

private lemma one_div_euclidFreq_sq_asymptotic {eps : ℝ} (heps : eps ≠ 0) :
    ∃ C > (0 : ℝ), ∀ zeta : ℝ,
      max 1 (sqrt (2 * (6 * (3 + eps ^ 2) / eps ^ 2))) ≤ euclidFreq zeta →
      |(1 / euclidFreq zeta) * (∫ X in Ioi (0 : ℝ), riccatiR eps zeta X ^ 2) -
          (1 / (8 * euclidFreq zeta ^ 3)) * ∫ X : ℝ, localizedWell eps X ^ 2| ≤
        C / euclidFreq zeta ^ 4 := by
  set M := 6 * (3 + eps ^ 2) / eps ^ 2; set M1 := 3 * (14 + 2 * eps ^ 2) / eps ^ 2
  set Ipos := ∫ X in Ioi (0 : ℝ), localizedWell eps X
  set C := (3 * M ^ 2 * Ipos + M * M1 + 2 * M ^ 2) / 4
  have hM0 : 0 < M := by positivity
  have hIpos : 0 < Ipos := by
    have h2 := wellBornIntegral_eq_two_mul_Ici heps
    rw [integral_Ici_eq_integral_Ioi] at h2; linarith [wellBornIntegral_pos heps]
  refine ⟨C, by positivity, fun zeta hzeta ↦ ?_⟩
  set s := euclidFreq zeta; set r := riccatiR eps zeta; set u := localizedWell eps
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hzeta; have hs0 : 0 < s := by positivity
  have hs2M : 2 * M ≤ s ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * M)]
    exact pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hzeta) 2
  have hr_pos : ∀ X, 0 < r X := riccatiR_pos heps zeta
  have hr_bd : ∀ X, r X ≤ M / s := riccatiR_le_div_euclidFreq heps (by linarith)
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_riccatiR heps zeta t).continuousAt
  have hu_cont : Continuous u := (contDiff_localizedWell eps).continuous
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_riccatiR_atTop heps zeta
  have hu_le : ∀ X, u X ≤ M := fun X ↦ (localizedWell_le_exp_abs heps X).trans
    (mul_le_of_le_one_right hM0.le (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg X])))
  have hu_lim : Tendsto u atTop (𝓝 0) := squeeze_zero (localizedWell_nonneg eps)
    (fun X ↦ (localizedWell_le_exp_abs heps X).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self X))) hM0.le))
    (by simpa using (tendsto_exp_neg_mul one_pos).const_mul M)
  have hi_u : IntegrableOn u (Ioi 0) :=
    (integrableOn_localizedWell heps).mono_set Ioi_subset_Ici_self
  have hi_r2 : IntegrableOn (fun X ↦ r X ^ 2) (Ioi 0) := integrableOn_riccatiR_sq heps zeta
  have hi_r3 : IntegrableOn (fun X ↦ r X ^ 3) (Ioi 0) :=
    integrableOn_Ioi0_of_abs_le (M / s) (hr_cont.pow 3) hi_r2 fun X _ ↦ by
      rw [abs_of_pos (pow_pos (hr_pos X) 3), pow_succ']
      exact mul_le_mul_of_nonneg_right (hr_bd X) (sq_nonneg _)
  have hi_ru : IntegrableOn (fun X ↦ r X * u X) (Ioi 0) :=
    integrableOn_Ioi0_of_abs_le (M / s) (hr_cont.mul hu_cont) hi_u fun X _ ↦ by
      rw [abs_of_pos (mul_pos (hr_pos X) (localizedWell_pos eps X))]
      exact mul_le_mul_of_nonneg_right (hr_bd X) (localizedWell_nonneg eps X)
  have hi_r2u : IntegrableOn (fun X ↦ r X ^ 2 * u X) (Ioi 0) :=
    integrableOn_Ioi0_of_abs_le ((M / s) ^ 2) ((hr_cont.pow 2).mul hu_cont) hi_u fun X _ ↦ by
      rw [abs_of_pos (mul_pos (sq_pos_of_pos (hr_pos X)) (localizedWell_pos eps X))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr_pos X).le (hr_bd X) 2)
        (localizedWell_nonneg eps X)
  have hi_u2 : IntegrableOn (fun X ↦ u X ^ 2) (Ioi 0) :=
    (integrable_localizedWell_sq heps).1.integrableOn
  have hi_ru' : IntegrableOn (fun X ↦ r X * deriv u X) (Ioi 0) :=
    integrableOn_Ioi0_of_abs_le (M / s * M1) (hr_cont.mul
      (contDiff_one_iff_deriv.mp ((contDiff_localizedWell eps).of_le (by norm_num))).2)
      (integrableOn_exp_neg_Ioi 0) fun X hX ↦ by
        rw [abs_mul, abs_of_pos (hr_pos X)]
        exact (mul_le_mul (hr_bd X) (abs_deriv_localizedWell_le heps X) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [abs_of_pos hX]; ring)
  have hid1 : 2 * s * (∫ X in Ioi (0 : ℝ), r X ^ 2) - (∫ X in Ioi (0 : ℝ), r X ^ 3) -
      (∫ X in Ioi (0 : ℝ), r X * u X) = -r 0 ^ 2 / 2 := by
    have hi1a : IntegrableOn (fun X ↦ 2 * s * r X ^ 2) (Ioi 0) := hi_r2.const_mul (2 * s)
    have hi1b : IntegrableOn (fun X ↦ 2 * s * r X ^ 2 - r X ^ 3) (Ioi 0) := hi1a.sub hi_r3
    have hi1 : IntegrableOn (fun X ↦ 2 * s * r X ^ 2 - r X ^ 3 - r X * u X) (Ioi 0) :=
      hi1b.sub hi_ru
    have hlim : Tendsto (fun t ↦ r t ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (hr_lim.pow 2).div_const 2
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦
      (((hasDerivAt_riccatiR heps zeta X).pow 2).div_const 2).congr_deriv (by dsimp [r, s]; ring))
      hi1 hlim
    rw [integral_sub hi1b hi_ru, integral_sub hi1a hi_r3, integral_const_mul] at h
    simpa [zero_sub, neg_div] using h
  have hid2 : 2 * s * (∫ X in Ioi (0 : ℝ), r X * u X) - (∫ X in Ioi (0 : ℝ), r X ^ 2 * u X) -
      (∫ X in Ioi (0 : ℝ), u X ^ 2) + (∫ X in Ioi (0 : ℝ), r X * deriv u X) = -(r 0 * u 0) := by
    have hi2a : IntegrableOn (fun X ↦ 2 * s * (r X * u X)) (Ioi 0) := hi_ru.const_mul (2 * s)
    have hi2b : IntegrableOn (fun X ↦ 2 * s * (r X * u X) - r X ^ 2 * u X) (Ioi 0) :=
      hi2a.sub hi_r2u
    have hi2c : IntegrableOn (fun X ↦ 2 * s * (r X * u X) - r X ^ 2 * u X - u X ^ 2) (Ioi 0) :=
      hi2b.sub hi_u2
    have hi2 : IntegrableOn (fun X ↦ 2 * s * (r X * u X) - r X ^ 2 * u X - u X ^ 2 +
        r X * deriv u X) (Ioi 0) := hi2c.add hi_ru'
    have hlim : Tendsto (fun t ↦ r t * u t) atTop (𝓝 0) := by simpa using hr_lim.mul hu_lim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦
      ((hasDerivAt_riccatiR heps zeta X).mul
        ((contDiff_localizedWell eps).differentiable (by simp) X).hasDerivAt).congr_deriv
        (by dsimp [r, s, u]; ring)) hi2 hlim
    rw [integral_add hi2c hi_ru', integral_sub hi2b hi_u2, integral_sub hi2a hi_r2u,
      integral_const_mul] at h
    simpa [zero_sub] using h
  have hru_bd : ∫ X in Ioi (0 : ℝ), r X * u X ≤ (M / s) * Ipos := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi_ru (hi_u.const_mul (M / s)) measurableSet_Ioi fun X _ ↦
      mul_le_mul_of_nonneg_right (hr_bd X) (localizedWell_nonneg eps X)
  have hr2_bd : ∫ X in Ioi (0 : ℝ), r X ^ 2 ≤ M * Ipos / s ^ 2 := by
    have hmono : s * (∫ X in Ioi (0 : ℝ), r X ^ 2) ≤
        2 * s * (∫ X in Ioi (0 : ℝ), r X ^ 2) - ∫ X in Ioi (0 : ℝ), r X ^ 3 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hi_r2.const_mul (2 * s)) hi_r3]
      refine setIntegral_mono_on (hi_r2.const_mul s) ((hi_r2.const_mul (2 * s)).sub hi_r3)
        measurableSet_Ioi fun X _ ↦ ?_
      have hhalf : r X ≤ s / 2 :=
        (hr_bd X).trans ((div_le_div_iff₀ hs0 two_pos).mpr (by linarith))
      nlinarith [hr_pos X, sq_nonneg (r X)]
    have hle : s * ∫ X in Ioi (0 : ℝ), r X ^ 2 ≤ (M / s) * Ipos := by
      linarith [show 0 ≤ r 0 ^ 2 / 2 by positivity]
    exact (le_div_iff₀' (sq_pos_of_pos hs0)).mpr ((show s ^ 2 * ∫ X in Ioi (0 : ℝ), r X ^ 2 =
      s * (s * ∫ X in Ioi (0 : ℝ), r X ^ 2) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hle hs0.le).trans_eq (by field_simp [hs0.ne'])))
  have h1 : |2 * s * ∫ X in Ioi (0 : ℝ), r X ^ 3| ≤ 2 * M ^ 2 * Ipos / s := by
    rw [abs_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun X _ ↦ pow_nonneg (hr_pos X).le 3))]
    have hr3 : ∫ X in Ioi (0 : ℝ), r X ^ 3 ≤ (M / s) * (M * Ipos / s ^ 2) :=
      ((setIntegral_mono_on hi_r3 (hi_r2.const_mul (M / s)) measurableSet_Ioi fun X _ ↦
        (pow_succ' (r X) 2).symm ▸ mul_le_mul_of_nonneg_right (hr_bd X) (sq_nonneg _)).trans_eq
        (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hr2_bd (by positivity))
    exact (mul_le_mul_of_nonneg_left hr3 (by positivity)).trans
      ((by field_simp [hs0.ne'] :
        2 * s * ((M / s) * (M * Ipos / s ^ 2)) = 2 * M ^ 2 * Ipos / s ^ 2).trans_le
        (div_le_div_of_nonneg_left (by positivity) hs0 (by nlinarith)))
  have h2 : |∫ X in Ioi (0 : ℝ), r X ^ 2 * u X| ≤ M ^ 2 * Ipos / s := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun X _ ↦ mul_nonneg (sq_nonneg _) (localizedWell_nonneg eps X))]
    refine ((setIntegral_mono_on hi_r2u (hi_u.const_mul ((M / s) ^ 2)) measurableSet_Ioi fun X _ ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr_pos X).le (hr_bd X) 2)
        (localizedWell_nonneg eps X)).trans_eq (integral_const_mul _ _)).trans ?_
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hs0 (by nlinarith)
  have h3 : |∫ X in Ioi (0 : ℝ), r X * deriv u X| ≤ M * M1 / s := by
    refine abs_integral_le_integral_abs.trans ?_
    have hle := setIntegral_mono_on hi_ru'.abs
      ((integrableOn_exp_neg_Ioi 0).const_mul (M / s * M1)) measurableSet_Ioi
      fun X (hX : 0 < X) ↦ by
        rw [abs_mul, abs_of_pos (hr_pos X)]
        exact (mul_le_mul (hr_bd X) (abs_deriv_localizedWell_le heps X) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [abs_of_pos hX]; ring)
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hle
    exact hle.trans_eq (by ring)
  have h4 : |r 0 * u 0| ≤ M ^ 2 / s :=
    (abs_of_pos (mul_pos (hr_pos 0) (localizedWell_pos eps 0))).trans_le
      ((mul_le_mul (hr_bd 0) (hu_le 0) (localizedWell_nonneg eps 0) (by positivity)).trans_eq
        (by ring))
  have h5 : |s * r 0 ^ 2| ≤ M ^ 2 / s :=
    (abs_of_pos (mul_pos hs0 (sq_pos_of_pos (hr_pos 0)))).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr_pos 0).le (hr_bd 0) 2) hs0.le).trans_eq
        (by field_simp [hs0.ne']))
  have htot : |4 * s ^ 2 * (∫ X in Ioi (0 : ℝ), r X ^ 2) - ∫ X in Ioi (0 : ℝ), u X ^ 2| ≤
      (3 * M ^ 2 * Ipos + M * M1 + 2 * M ^ 2) / s := by
    rw [show 4 * s ^ 2 * (∫ X in Ioi (0 : ℝ), r X ^ 2) - ∫ X in Ioi (0 : ℝ), u X ^ 2 =
      2 * s * (∫ X in Ioi (0 : ℝ), r X ^ 3) + (∫ X in Ioi (0 : ℝ), r X ^ 2 * u X) -
        (∫ X in Ioi (0 : ℝ), r X * deriv u X) - r 0 * u 0 - s * r 0 ^ 2 by
      linear_combination 2 * s * hid1 + hid2]
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)).trans_eq (by ring)
  rw [show (1 / s) * (∫ X in Ioi (0 : ℝ), r X ^ 2) - (1 / (8 * s ^ 3)) * ∫ X : ℝ, u X ^ 2 =
      (4 * s ^ 2 * (∫ X in Ioi (0 : ℝ), r X ^ 2) - ∫ X in Ioi (0 : ℝ), u X ^ 2) / (4 * s ^ 3)
      by rw [(integrable_localizedWell_sq heps).2]; field_simp [hs0.ne']; ring,
    abs_div, abs_of_pos (by positivity : 0 < 4 * s ^ 3)]
  exact (div_le_div_of_nonneg_right htot (by positivity)).trans_eq
    (by dsimp only [C]; field_simp [hs0.ne'])

/-- Large-`ζ` Appendix C asymptotic of the Born-subtracted integrand:
`oneLoopDetIntegrand eps zeta = -1 / (8 s³) ∫_ℝ u_ε(X)² dX + O(ζ⁻⁴)` (`s = √(1 + ζ²)`). -/
theorem oneLoopDetIntegrand_tail_asymptotic {eps : ℝ} (heps : eps ≠ 0) :
    ∃ C > (0 : ℝ), ∃ ζ₀ ≥ (1 : ℝ), ∀ zeta ≥ ζ₀,
      |oneLoopDetIntegrand eps zeta -
        (-1 / (8 * euclidFreq zeta ^ 3) * (∫ X : ℝ, localizedWell eps X ^ 2))| ≤
        C / zeta ^ 4 := by
  set M := 6 * (3 + eps ^ 2) / eps ^ 2
  obtain ⟨C₁, hC₁, hbd⟩ := one_div_euclidFreq_sq_asymptotic heps
  refine ⟨C₁ + M ^ 2, by positivity, max 1 (sqrt (2 * M)), le_max_left _ _, fun zeta hzeta ↦ ?_⟩
  have hζ_pos : 0 < zeta := by linarith [le_max_left (1 : ℝ) (sqrt (2 * M))]
  have hs_ge_z : zeta ≤ euclidFreq zeta := by
    rw [euclidFreq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hs_ge : max 1 (sqrt (2 * M)) ≤ euclidFreq zeta := hzeta.trans hs_ge_z
  have hs2M : 2 * M ≤ euclidFreq zeta ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * M)]
    exact pow_le_pow_left₀ (by positivity) ((le_max_right (1 : ℝ) _).trans hs_ge) 2
  have hs_pos : 0 < euclidFreq zeta := euclidFreq_pos zeta
  set x := riccatiR eps zeta 0 / euclidFreq zeta
  have hx0 : 0 < x := div_pos (riccatiR_pos heps zeta 0) hs_pos
  have hx_le : x ≤ M / euclidFreq zeta ^ 2 :=
    (div_le_div_of_nonneg_right (riccatiR_le_div_euclidFreq heps
      (by linarith [show 0 < M by positivity]) 0) hs_pos.le).trans_eq (by ring)
  have hlog : |log (1 - x) + x| ≤ M ^ 2 / euclidFreq zeta ^ 4 := by
    have hx_half : x ≤ 1 / 2 :=
      hx_le.trans ((div_le_iff₀ (sq_pos_of_pos hs_pos)).mpr (by linarith))
    have h1 := abs_log_one_add_sub_le_of_nonpos (d := -x) (by linarith) (by linarith)
    rw [sub_neg_eq_add, show 1 + (-x) = 1 - x by ring] at h1
    exact h1.trans (by rw [neg_sq]; exact (pow_le_pow_left₀ hx0.le hx_le 2).trans_eq (by ring))
  rw [oneLoopDetIntegrand_eq_riccati heps hζ_pos.ne']
  set Ir2 := ∫ X in Ioi (0 : ℝ), riccatiR eps zeta X ^ 2
  set Iu2 := ∫ X : ℝ, localizedWell eps X ^ 2; set s := euclidFreq zeta
  rw [show log (1 - x) + x - 1 / s * Ir2 - -1 / (8 * s ^ 3) * Iu2 =
    (log (1 - x) + x) - (1 / s * Ir2 - 1 / (8 * s ^ 3) * Iu2) by ring]
  have htri : |log (1 - x) + x - (1 / s * Ir2 - 1 / (8 * s ^ 3) * Iu2)| ≤
      (C₁ + M ^ 2) / s ^ 4 :=
    ((abs_sub _ _).trans (add_le_add hlog (hbd zeta hs_ge))).trans_eq (by ring)
  exact htri.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hζ_pos 4)
    (pow_le_pow_left₀ hζ_pos.le hs_ge_z 4))

private lemma integral_Ioi_inv_pow {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℝ ↦ 1 / z ^ n) (Ioi T) ∧
      ∫ z in Ioi T, (1 / z ^ n) = 1 / (((n : ℝ) - 1) * T ^ (n - 1)) := by
  have ha : (-(n : ℝ)) < -1 := by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
  have hcongr : ∀ z ∈ Ioi T, (z : ℝ) ^ (-(n : ℝ)) = 1 / z ^ n := fun z hz ↦ by
    rw [Real.rpow_neg (hT.trans hz).le, Real.rpow_natCast, one_div]
  have hval := (setIntegral_congr_fun measurableSet_Ioi hcongr).symm.trans
    (integral_Ioi_rpow_of_lt ha hT)
  rw [show -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring,
    Real.rpow_neg hT.le, Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hval
  refine ⟨(integrableOn_Ioi_rpow_of_lt ha hT).congr_fun hcongr measurableSet_Ioi, hval.trans ?_⟩
  have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  field_simp [(sub_pos.mpr this).ne', pow_ne_zero _ hT.ne']

/-- Leading Appendix C UV tail of the one-loop integral beyond cutoff `T`:
`1 / (2 π) ∫_{T}^∞ (log D_ε(ζ) + I_ε / (2 s)) dζ = -1 / (32 π T²) ∫_ℝ u_ε(X)² dX + O(T⁻³)`. -/
theorem oneLoopDetF_tail_bound {eps : ℝ} (heps : eps ≠ 0) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ T ≥ T₀,
      |1 / (2 * Real.pi) * (∫ zeta in Ioi T, oneLoopDetIntegrand eps zeta) -
        (-1 / (32 * Real.pi * T ^ 2) * (∫ X : ℝ, localizedWell eps X ^ 2))| ≤
        C / T ^ 3 := by
  obtain ⟨C₀, hC₀, ζ₀, hζ₀, hpt⟩ := oneLoopDetIntegrand_tail_asymptotic heps
  set Iu2 := ∫ X : ℝ, localizedWell eps X ^ 2
  have hIu2_nn : 0 ≤ Iu2 := integral_nonneg fun _ ↦ sq_nonneg _
  set C₁ := C₀ + 3 / 16 * Iu2
  refine ⟨C₁ / (6 * Real.pi), by positivity, ζ₀, hζ₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := hζ₀.trans hT; have hT0 : 0 < T := by linarith
  have hi_det : IntegrableOn (oneLoopDetIntegrand eps) (Ioi T) :=
    (integrableOn_oneLoopDetIntegrand heps).mono_set (Ioi_subset_Ioi hT0.le)
  have hi_lead : IntegrableOn (fun zeta : ℝ ↦ -1 / (8 * zeta ^ 3) * Iu2) (Ioi T) :=
    IntegrableOn.congr_fun
      ((integral_Ioi_inv_pow (by norm_num : 2 ≤ 3) hT0).1.const_mul (-Iu2 / 8))
      (fun z _ ↦ by ring) measurableSet_Ioi
  have hrem_bd : ∀ zeta ∈ Ioi T,
      |oneLoopDetIntegrand eps zeta - (-1 / (8 * zeta ^ 3) * Iu2)| ≤ C₁ / zeta ^ 4 := by
    intro zeta (hzeta : T < zeta)
    have hz1 : 1 ≤ zeta := hT1.trans hzeta.le; have hz0 : 0 < zeta := by linarith
    set s := euclidFreq zeta; have hs0 : 0 < s := euclidFreq_pos zeta
    have hs_ge : zeta ≤ s := by
      dsimp only [s]; rw [euclidFreq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hs_sub : s - zeta ≤ 1 / (2 * zeta) := by
      rw [show s - zeta = 1 / (s + zeta) from
        (eq_div_iff (by positivity)).mpr (by linear_combination euclidFreq_sq zeta)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hinv3 : |1 / (8 * zeta ^ 3) - 1 / (8 * s ^ 3)| ≤ 3 / 16 / zeta ^ 4 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hs_ge 3) (by norm_num))))]
      have hnum : (s - zeta) * (s ^ 2 + s * zeta + zeta ^ 2) ≤ (1 / (2 * zeta)) * (3 * s ^ 2) :=
        mul_le_mul hs_sub (by nlinarith) (by positivity) (by positivity)
      calc 1 / (8 * zeta ^ 3) - 1 / (8 * s ^ 3)
          = (s - zeta) * (s ^ 2 + s * zeta + zeta ^ 2) / (8 * s ^ 3 * zeta ^ 3) := by
            field_simp [hs0.ne', hz0.ne']; ring
        _ ≤ (1 / (2 * zeta) * (3 * s ^ 2)) / (8 * s ^ 3 * zeta ^ 3) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 3 / 16 / (s * zeta ^ 4) := by field_simp [hs0.ne', hz0.ne']; ring
        _ ≤ 3 / 16 / zeta ^ 4 := div_le_div_of_nonneg_left (by positivity) (pow_pos hz0 4)
            (by nlinarith [hz1.trans hs_ge, pow_pos hz0 4])
    have h2 : |-1 / (8 * s ^ 3) * Iu2 - (-1 / (8 * zeta ^ 3) * Iu2)| ≤
        3 / 16 * Iu2 / zeta ^ 4 := by
      rw [show -1 / (8 * s ^ 3) * Iu2 - -1 / (8 * zeta ^ 3) * Iu2 =
        (1 / (8 * zeta ^ 3) - 1 / (8 * s ^ 3)) * Iu2 by ring, abs_mul, abs_of_nonneg hIu2_nn]
      exact (mul_le_mul_of_nonneg_right hinv3 hIu2_nn).trans_eq (by ring)
    exact ((abs_sub_le _ (-1 / (8 * s ^ 3) * Iu2) _).trans
      (add_le_add (hpt zeta (hT.trans hzeta.le)) h2)).trans_eq (by dsimp only [C₁]; ring)
  have hInt_bd :
      |∫ zeta in Ioi T, (oneLoopDetIntegrand eps zeta - (-1 / (8 * zeta ^ 3) * Iu2))| ≤
        C₁ / (3 * T ^ 3) := by
    have hle := setIntegral_mono_on (hi_det.sub hi_lead).abs
      ((integral_Ioi_inv_pow (by norm_num : 2 ≤ 4) hT0).1.const_mul C₁) measurableSet_Ioi
      fun z hz ↦ (hrem_bd z hz).trans_eq (by ring)
    rw [integral_const_mul, (integral_Ioi_inv_pow (by norm_num : 2 ≤ 4) hT0).2] at hle
    exact abs_integral_le_integral_abs.trans (hle.trans_eq (by norm_num; ring))
  have hlead_val : 1 / (2 * Real.pi) * (∫ zeta in Ioi T, (-1 / (8 * zeta ^ 3) * Iu2)) =
      -1 / (32 * Real.pi * T ^ 2) * Iu2 := by
    rw [show (fun zeta : ℝ ↦ -1 / (8 * zeta ^ 3) * Iu2) =
        fun zeta : ℝ ↦ (-Iu2 / 8) * (1 / zeta ^ 3) by ext z; ring,
      integral_const_mul, (integral_Ioi_inv_pow (by norm_num : 2 ≤ 3) hT0).2]
    norm_num; field_simp [Real.pi_ne_zero, hT0.ne']; ring
  rw [← hlead_val, ← mul_sub (1 / (2 * Real.pi)), ← integral_sub hi_det hi_lead, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  exact (mul_le_mul_of_nonneg_left hInt_bd (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hT0.ne']; ring)

end Papers.arxiv_2609_27178
