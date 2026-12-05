/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06868.FirstChar

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Associated-Function, Counting-Function, and Space Characterizations (Sections 3.2–3.6)

This module formalizes Sections 3.2–3.6 of Gerhard Schindl, *On equivalent reformulations of
condition derivation closedness* (`arXiv:2610.06868`):

* Theorem 3.2 (`secondcharprop`): equivalence of `(dc)` (`IsDiffStable`) with the weighted `L^p`
  associated-function integrability condition (`HasAssocIntegralBound`) and with logarithm
  absorption (`HasAssocLogAbsorb`) for proper log-convex sequences.
* Proposition 3.3 (`thirdcharprop`) and `q`-Gevrey / `ω_2` relations: equivalences between
  quadratic-logarithmic growth of `ω_M` (`HasAssocQuadLower`, `HasAssocQuadUpper`), logarithmic
  growth of the quotient counting function `Σ_M` (`HasQuotCountLogLower`, `HasQuotCountLogUpper`),
  and `(dc)`, together with properties of `q`-Gevrey sequences `M^{(ℓ)}` and `ω_2`.
* Theorem 3.4 (`fourthcharprop`): weight-matrix proof of equivalence between Mandelbrojt
  quadratic-exponential growth (`IsMandelbrojtDiffClosed`) and `HasAssocQuadLower`.
* Theorem 3.5 (`spacedc`): equivalence of Roumieu and Beurling derivation closedness on nonempty
  open sets `U ⊆ Fin d → ℝ` (`d ≥ 1`) with `(dc)` and `WeightEquiv (shiftSeq M) M`.
* Theorem 3.6 (`maindcthm`): the full 11-way TFAE characterization of derivation closedness,
  invariance under equivalence of log-convex sequences, and joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2610_06868.hasAssocIntegralBound_iff_hasQuotSeriesBound`,
  `Papers.arxiv_2610_06868.isDiffStable_iff_hasAssocIntegralBound`,
  `Papers.arxiv_2610_06868.isDiffStable_iff_hasAssocLogAbsorb`,
  `Papers.arxiv_2610_06868.secondcharprop`: Theorem 3.2.
* `Papers.arxiv_2610_06868.hasAssocQuadLower_iff_hasQuotCountLogLower`,
  `Papers.arxiv_2610_06868.hasAssocQuadUpper_iff_hasQuotCountLogUpper`,
  `Papers.arxiv_2610_06868.isDiffStable_iff_hasQuotCountLogLower`,
  `Papers.arxiv_2610_06868.thirdcharprop`,
  `Papers.arxiv_2610_06868.weightQuot_qGevreySeq`,
  `Papers.arxiv_2610_06868.isMandelbrojtDiffClosed_iff_exists_qGevreySeq`,
  `Papers.arxiv_2610_06868.funcEquiv_omegaTwoNorm_logSq`,
  `Papers.arxiv_2610_06868.funcEquiv_omegaTwoNorm_logOnePlusSq`,
  `Papers.arxiv_2610_06868.qGevreySeq_eq_bmtMatrixSeq`,
  `Papers.arxiv_2610_06868.funcEquiv_normAssocWeight_bmtMatrixSeq_omegaTwoNorm`: Section 3.3.
* `Papers.arxiv_2610_06868.fourthcharprop`: Theorem 3.4.
* `Papers.arxiv_2610_06868.isDiffStable_iff_weightEquiv_shiftSeq`,
  `Papers.arxiv_2610_06868.spacedc_roumieu`,
  `Papers.arxiv_2610_06868.spacedc_beurling`,
  `Papers.arxiv_2610_06868.spacedc`: Theorem 3.5.
* `Papers.arxiv_2610_06868.maindcthm`,
  `Papers.arxiv_2610_06868.maindcthm_congr_weightEquiv`: Theorem 3.6 and joint non-vacuity.

## Source correspondence

* Sections 3.2–3.6 (`Characterizationdifferencegrowth.tex`, lines 317–571): Theorems
  `secondcharprop`, `fourthcharprop`, `spacedc`, `maindcthm`, and Proposition `thirdcharprop`.

## Formalization Notes

* Section 3.3 (`Characterizationdifferencegrowth.tex`, lines 442 and 451) defines
  `ω_2(t) := max{0, (log t)^2}`, which is positive on `(0, 1)`; `omegaTwoNorm` formalizes the
  intended normalized weight `(max{0, log t})^2`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2610_06868

open Filter MeasureTheory Set Topology Ultradifferentiable
open scoped Nat Real

public section

/-! ### Private analytic helpers for associated and counting functions -/

private lemma inv_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b := by
  refine (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_).intervalIntegrable
  rw [uIcc_of_le hab] at hu
  exact (lt_of_lt_of_le ha hu.1).ne'

private lemma quotCount_div_intervalIntegrable {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ ↦ (quotCount M u : ℝ) / u) volume a b := by
  have hint_q : IntervalIntegrable (fun u : ℝ ↦ (quotCount M u : ℝ)) volume a b :=
    (Nat.mono_cast.comp (hM.quotCount_mono hp)).intervalIntegrable
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc a b) := by
    refine ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  simpa only [div_eq_mul_inv, mul_comm] using hint_q.continuousOn_mul hcont_inv

private lemma normAssocWeight_sub_bounds {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {h h' t : ℝ} (hh0 : 0 < h) (hhh' : h < h') (ht : 0 < t) :
    (quotCount M (h * t) : ℝ) * Real.log (h' / h) ≤
      normAssocWeight M (h' * t) - normAssocWeight M (h * t) ∧
    normAssocWeight M (h' * t) - normAssocWeight M (h * t) ≤
      (quotCount M (h' * t) : ℝ) * Real.log (h' / h) := by
  have hh'0 : 0 < h' := hh0.trans hhh'
  have ha : 0 < h * t := mul_pos hh0 ht
  have hb : 0 < h' * t := mul_pos hh'0 ht
  have hab : h * t ≤ h' * t := mul_le_mul_of_nonneg_right hhh'.le ht.le
  have hsub : normAssocWeight M (h' * t) - normAssocWeight M (h * t) =
      ∫ u in (h * t)..(h' * t), (quotCount M u : ℝ) / u := by
    rw [hM.normAssocWeight_eq_intervalIntegral_quot hp hb.le,
      hM.normAssocWeight_eq_intervalIntegral_quot hp ha.le, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (quotCount_div_intervalIntegrable hM hp (hM.weightQuot_pos 1) ha)
      (quotCount_div_intervalIntegrable hM hp ha hb)).symm
  rw [hsub]
  have hlog_eq : ∫ u in (h * t)..(h' * t), u⁻¹ = Real.log (h' / h) := by
    rw [integral_inv_of_pos ha hb, mul_div_mul_right _ _ ht.ne']
  refine ⟨?_, ?_⟩
  · rw [← hlog_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((inv_intervalIntegrable ha hab).const_mul _)
      (quotCount_div_intervalIntegrable hM hp ha hb) fun u hu ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hu.1))
      (inv_nonneg.mpr (lt_of_lt_of_le ha hu.1).le)
  · rw [← hlog_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (quotCount_div_intervalIntegrable hM hp ha hb)
      ((inv_intervalIntegrable ha hab).const_mul _) fun u hu ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hu.2))
      (inv_nonneg.mpr (lt_of_lt_of_le ha hu.1).le)

private lemma rpow_quotCount_eq_exp {h h' p n : ℝ} (hh0 : 0 < h) (hh'0 : 0 < h') :
    (h / h') ^ (p * n) = Real.exp (-p * n * Real.log (h' / h)) := by
  rw [Real.rpow_def_of_pos (div_pos hh0 hh'0), ← inv_div h' h, Real.log_inv]
  ring_nf

private lemma exp_assoc_diff_bounds {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {h h' p t : ℝ} (hh0 : 0 < h) (hhh' : h < h') (hp0 : 0 < p)
    (ht : 0 < t) :
    (h / h') ^ (p * (quotCount M (h' * t) : ℝ)) ≤
      Real.exp (p * normAssocWeight M (h * t) - p * normAssocWeight M (h' * t)) ∧
    Real.exp (p * normAssocWeight M (h * t) - p * normAssocWeight M (h' * t)) ≤
      (h / h') ^ (p * (quotCount M (h * t) : ℝ)) := by
  have hh'0 : 0 < h' := hh0.trans hhh'
  obtain ⟨hlo, hhi⟩ := normAssocWeight_sub_bounds hM hp hh0 hhh' ht
  rw [rpow_quotCount_eq_exp hh0 hh'0, rpow_quotCount_eq_exp hh0 hh'0]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hhi hp0.le]
  · linarith [mul_le_mul_of_nonneg_left hlo hp0.le]

private lemma integrableOn_rpow_quotCount_iff {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {h h' p c : ℝ} (hh0 : 0 < h) (hhh' : h < h') (hp0 : 0 < p)
    (hc0 : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (h / h') ^ (p * (quotCount M (c * t) : ℝ))) (Ioi 0) ↔
      Summable fun j : ℕ ↦
        (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) := by
  have hh'0 : 0 < h' := hh0.trans hhh'
  have hratio0 : 0 < h / h' := div_pos hh0 hh'0
  have hratio1 : h / h' ≤ 1 := (div_le_one hh'0).mpr hhh'.le
  let f : ℝ → ℝ := fun t ↦ (h / h') ^ (p * (quotCount M (c * t) : ℝ))
  have hf_anti : Antitone f := fun s t hst ↦
    Real.rpow_le_rpow_of_exponent_ge hratio0 hratio1
      (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hM.quotCount_mono hp (mul_le_mul_of_nonneg_left hst hc0.le))) hp0.le)
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else weightQuot M n / c
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | n
    · exact div_nonneg (hM.weightQuot_pos 1).le hc0.le
    · exact div_le_div_of_nonneg_right (hM.weightQuot_mono (Nat.succ_pos n) (Nat.le_succ _)) hc0.le
  have ha_top : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    rcases tendsto_atTop_atTop.mp (hM.isProperWeight_iff_tendsto_weightQuot.mp hp) (b * c) with
      ⟨K, hK⟩
    refine ⟨K + 1, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    simp only [a, hn0, ↓reduceIte]
    exact (le_div_iff₀ hc0).mpr (hK n (by omega))
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (a n) (a (n + 1)) := by
    refine Subset.antisymm (fun t ht ↦ ?_) (iUnion_subset fun n _ hx ↦
      lt_of_le_of_lt (ha_mono (Nat.zero_le n)) hx.1)
    have hex : ∃ n : ℕ, t ≤ a (n + 1) := by
      rcases tendsto_atTop_atTop.mp ha_top t with ⟨K, hK⟩
      exact ⟨K, hK (K + 1) (Nat.le_succ K)⟩
    classical
    refine mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases hfind : Nat.find hex with _ | k
    · exact ht
    · by_contra hle; push Not at hle
      exact Nat.find_min hex (hfind ▸ Nat.lt_succ_self k) hle
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc (a n) (a (n + 1))) := by
    intro m n hmn
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
    · refine disjoint_left.mpr fun x hxm hxn ↦ ?_
      linarith [hxm.2, hxn.1, ha_mono (Nat.succ_le_of_lt hlt)]
    · refine disjoint_left.mpr fun x hxm hxn ↦ ?_
      linarith [hxn.2, hxm.1, ha_mono (Nat.succ_le_of_lt hlt)]
  have hpiece : ∀ n : ℕ,
      ∫⁻ t in Ioc (a n) (a (n + 1)), ENNReal.ofReal (f t) =
        ENNReal.ofReal ((h / h') ^ (p * (n : ℝ)) * (a (n + 1) - a n)) := by
    intro n
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    have heq : EqOn (fun t ↦ ENNReal.ofReal (f t))
        (fun _ ↦ ENNReal.ofReal ((h / h') ^ (p * (n : ℝ)))) (Ioo (a n) (a (n + 1))) := by
      intro t ht
      have hq_eq : quotCount M (c * t) = n := by
        rcases n with _ | j
        · exact hM.quotCount_eq_zero_of_lt hp (by linarith [(lt_div_iff₀ hc0).mp ht.2])
        · have hj1 : j + 1 ≤ quotCount M (c * t) :=
            (hM.le_quotCount_iff hp (c * t) (Nat.succ_pos j)).mpr
              (by linarith [(div_lt_iff₀ hc0).mp ht.1])
          have hj2 : ¬ (j + 2 ≤ quotCount M (c * t)) := fun h ↦ by
            linarith [(hM.le_quotCount_iff hp (c * t) (by omega)).mp h, (lt_div_iff₀ hc0).mp ht.2]
          omega
      dsimp only [f]; rw [hq_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq, setLIntegral_const,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (Real.rpow_nonneg hratio0.le _)]
  let u : ℕ → ℝ := fun n ↦ (h / h') ^ (p * (n : ℝ)) * (a (n + 1) - a n)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    mul_nonneg (Real.rpow_nonneg hratio0.le _) (sub_nonneg.mpr (ha_mono (Nat.le_succ n)))
  have hlint_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) = ∑' n : ℕ, ENNReal.ofReal (u n) := by
    rw [hunion, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
    exact tsum_congr hpiece
  have htsum_iff : (∑' n : ℕ, ENNReal.ofReal (u n)) < ⊤ ↔ Summable u := by
    refine ⟨fun hlt ↦ ?_, fun hsum ↦ hsum.tsum_ofReal_lt_top⟩
    have hsum_nn : Summable fun n : ℕ ↦ Real.toNNReal (u n) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne
    simpa [Real.coe_toNNReal _ (hu_nn _)] using NNReal.summable_coe.mpr hsum_nn
  have hint_iff : IntegrableOn f (Ioi 0) ↔ Summable u := by
    rw [IntegrableOn]
    refine ⟨fun h ↦ htsum_iff.mp ?_, fun hsum ↦ ⟨hf_anti.measurable.aestronglyMeasurable, ?_⟩⟩
    · rw [← hlint_eq, ← hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg hratio0.le _)]
      exact h.hasFiniteIntegral
    · rw [hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg hratio0.le _), hlint_eq]
      exact htsum_iff.mpr hsum
  rw [hint_iff, ← summable_nat_add_iff 1]
  have hshift : (fun j : ℕ ↦ u (j + 1)) = fun j : ℕ ↦
      c⁻¹ * ((h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) *
        (weightQuot M (j + 2) - weightQuot M (j + 1))) := by
    ext j; dsimp only [u, a]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring
  rw [hshift, summable_mul_left_iff (inv_ne_zero hc0.ne')]

/-! ### Section 3.2: Theorem 3.2 (`secondcharprop`) -/

/-- Equivalence between `HasAssocIntegralBound M p` and `HasQuotSeriesBound M p` for proper
log-convex `M` and `1 ≤ p` (Theorem 3.2 `(i) ⇔ (ii)`). -/
theorem hasAssocIntegralBound_iff_hasQuotSeriesBound {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {p : ℝ} (hp1 : 1 ≤ p) :
    HasAssocIntegralBound M p ↔ HasQuotSeriesBound M p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [hasAssocIntegralBound_iff, hasQuotSeriesBound_iff]
  refine exists_congr fun h ↦ exists_congr fun h' ↦
    and_congr_right fun hh0 ↦ and_congr_right fun hhh' ↦ ?_
  have hh'0 : 0 < h' := hh0.trans hhh'
  let ω_pos : ℝ → ℝ := fun t ↦ normAssocWeight M (max t 0)
  have hmeas_ω : Measurable ω_pos :=
    Monotone.measurable fun s t (hst : s ≤ t) ↦
      hM.monotoneOn_normAssocWeight hp (mem_Ici.mpr (le_max_right s 0))
        (mem_Ici.mpr (le_max_right t 0)) (max_le_max hst le_rfl)
  let g_pos : ℝ → ℝ := fun t ↦ Real.exp (p * ω_pos (h * t) - p * ω_pos (h' * t))
  have hmeas_g : Measurable g_pos :=
    Real.measurable_exp.comp
      ((measurable_const.mul (hmeas_ω.comp (measurable_const.mul measurable_id))).sub
        (measurable_const.mul (hmeas_ω.comp (measurable_const.mul measurable_id))))
  have hint_congr :
      IntegrableOn (fun t : ℝ ↦ Real.exp (p * normAssocWeight M (h * t) -
        p * normAssocWeight M (h' * t))) (Ioi 0) ↔ IntegrableOn g_pos (Ioi 0) := by
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [g_pos, ω_pos]
    rw [max_eq_left (mul_pos hh0 ht).le, max_eq_left (mul_pos hh'0 ht).le]
  rw [hint_congr]
  constructor
  · intro hint
    rw [← integrableOn_rpow_quotCount_iff hM hp hh0 hhh' hp0 hh'0]
    refine hint.mono' (Antitone.measurable fun s t hst ↦
      Real.rpow_le_rpow_of_exponent_ge (div_pos hh0 hh'0) ((div_le_one hh'0).mpr hhh'.le)
        (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hM.quotCount_mono hp (mul_le_mul_of_nonneg_left hst hh'0.le)))
          hp0.le)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [g_pos, ω_pos]
    rw [max_eq_left (mul_pos hh0 ht).le, max_eq_left (mul_pos hh'0 ht).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hh0.le hh'0.le) _)]
    exact (exp_assoc_diff_bounds hM hp hh0 hhh' hp0 ht).1
  · intro hsum
    refine ((integrableOn_rpow_quotCount_iff hM hp hh0 hhh' hp0 hh0).mpr hsum).mono'
      hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [g_pos, ω_pos]
    rw [max_eq_left (mul_pos hh0 ht).le, max_eq_left (mul_pos hh'0 ht).le,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (exp_assoc_diff_bounds hM hp hh0 hhh' hp0 ht).2

/-- Theorem 3.2 `(i) ⇔ (ii)`: `IsDiffStable M ↔ HasAssocIntegralBound M p`. -/
theorem isDiffStable_iff_hasAssocIntegralBound {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {p : ℝ} (hp1 : 1 ≤ p) :
    IsDiffStable M ↔ HasAssocIntegralBound M p :=
  (isDiffStable_iff_isQuotDiffClosed hM.pos).trans
    ((isQuotDiffClosed_iff_isQuotDiffBound hM.pos).trans
      ((firstcharprop_of_isLogConvexWeight hM hp1).2.2.1.trans
        (hasAssocIntegralBound_iff_hasQuotSeriesBound hM hp hp1).symm))

/-- Theorem 3.2 `(i) ⇔ (iii)`: `IsDiffStable M ↔ HasAssocLogAbsorb M`. -/
theorem isDiffStable_iff_hasAssocLogAbsorb {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    IsDiffStable M ↔ HasAssocLogAbsorb M := by
  rw [isDiffStable_iff, hasAssocLogAbsorb_iff]
  constructor
  · rintro ⟨D, hD1, hD⟩
    refine ⟨D, hD1, 1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [normAssocWeight_def, assocWeight_def, ← sub_le_iff_le_add]
    have hsup : (⨆ k : ℕ, Real.log (t ^ k / (M k / M 0))) ≤
        normAssocWeight M (D * t) + 1 - Real.log t := by
      refine ciSup_le fun k ↦ ?_
      rw [le_sub_iff_add_le]
      have hquot : t ^ k / (M k / M 0) * t ≤ (D * t) ^ (k + 1) / (M (k + 1) / M 0) := by
        rw [div_mul_eq_mul_div,
          div_le_div_iff₀ (div_pos (hM.pos k) (hM.pos 0)) (div_pos (hM.pos (k + 1)) (hM.pos 0))]
        calc t ^ k * t * (M (k + 1) / M 0)
            = t ^ (k + 1) * M (k + 1) / M 0 := by rw [← pow_succ]; ring
          _ ≤ t ^ (k + 1) * (D ^ (k + 1) * M k) / M 0 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hD k) (pow_nonneg ht.le _)) (hM.pos 0).le
          _ = (D * t) ^ (k + 1) * (M k / M 0) := by rw [mul_pow]; ring
      have hlog : Real.log (t ^ k / (M k / M 0)) + Real.log t ≤
          Real.log ((D * t) ^ (k + 1) / (M (k + 1) / M 0)) := by
        rw [← Real.log_mul (div_pos (pow_pos ht k) (div_pos (hM.pos k) (hM.pos 0))).ne' ht.ne']
        exact Real.log_le_log
          (mul_pos (div_pos (pow_pos ht k) (div_pos (hM.pos k) (hM.pos 0))) ht) hquot
      exact hlog.trans (le_add_of_le_of_nonneg
        (hM.le_normAssocWeight hp (mul_pos (zero_lt_one.trans_le hD1) ht) (k + 1)) zero_le_one)
    linarith
  · rintro ⟨A, hA1, B, hB0, hAB⟩
    have hA0 : 0 < A := zero_lt_one.trans_le hA1
    have hB1 : 1 ≤ Real.exp B := Real.one_le_exp hB0.le
    refine ⟨A * Real.exp B, one_le_mul_of_one_le_of_one_le hA1 hB1, fun j ↦ ?_⟩
    have hne : {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (j + 1) / Real.exp (normAssocWeight M s)}.Nonempty :=
      ⟨1 ^ (j + 1) / Real.exp (normAssocWeight M 1), ⟨1, zero_lt_one, rfl⟩⟩
    have hsup_le :
        sSup {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (j + 1) / Real.exp (normAssocWeight M s)} ≤
          (A ^ (j + 1) * (Real.exp B) ^ (j + 1)) * (M j / M 0) := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      let t := s / A
      have ht : 0 < t := div_pos hs hA0
      have hAt : A * t = s := mul_div_cancel₀ s hA0.ne'
      have hexp_le : Real.exp (normAssocWeight M t) * t ≤
          Real.exp (normAssocWeight M s) * Real.exp B := by
        have h1 := hAB t ht
        rw [hAt] at h1
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_add, Real.exp_log ht, Real.exp_add] at this
      have hdual_j := hM.pow_mul_exp_neg_normAssocWeight_le hp ht j
      rw [Real.exp_neg, ← div_eq_mul_inv] at hdual_j
      have ht_le : t ^ j / Real.exp (normAssocWeight M t) ≤ M j / M 0 := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (hM.pos 0)]
        have h1 := (div_le_iff₀ (Real.exp_pos _)).mp hdual_j
        linarith
      have hB_pow : Real.exp B ≤ (Real.exp B) ^ (j + 1) := by
        simpa using pow_le_pow_right₀ hB1 (Nat.succ_pos j)
      calc s ^ (j + 1) / Real.exp (normAssocWeight M s)
          = A ^ (j + 1) * (t ^ j * t) / Real.exp (normAssocWeight M s) := by
              congr 1; rw [← hAt, mul_pow, pow_succ]; ring
        _ ≤ A ^ (j + 1) * Real.exp B * (t ^ j / Real.exp (normAssocWeight M t)) := by
            conv_rhs => rw [mul_div_assoc']
            rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
            calc A ^ (j + 1) * (t ^ j * t) * Real.exp (normAssocWeight M t)
                = A ^ (j + 1) * t ^ j * (Real.exp (normAssocWeight M t) * t) := by ring
              _ ≤ A ^ (j + 1) * t ^ j * (Real.exp (normAssocWeight M s) * Real.exp B) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = A ^ (j + 1) * Real.exp B * t ^ j * Real.exp (normAssocWeight M s) := by ring
        _ ≤ (A ^ (j + 1) * (Real.exp B) ^ (j + 1)) * (M j / M 0) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB_pow (by positivity)) ht_le
              (div_nonneg (pow_nonneg ht.le j) (Real.exp_pos _).le) (by positivity)
    calc M (j + 1) = M 0 *
          sSup {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (j + 1) / Real.exp (normAssocWeight M s)} :=
            komatsu_weight_duality hM hp (j + 1)
      _ ≤ M 0 * ((A ^ (j + 1) * (Real.exp B) ^ (j + 1)) * (M j / M 0)) :=
          mul_le_mul_of_nonneg_left hsup_le (hM.pos 0).le
      _ = (A * Real.exp B) ^ (j + 1) * M j := by
          rw [mul_pow]; field_simp [(hM.ne_zero 0)]

/-- **Theorem 3.2 (`secondcharprop`)**: for proper log-convex `M` and `1 ≤ p`, `(dc)` is
equivalent to `HasAssocIntegralBound M p ∧ HasAssocLogAbsorb M`. -/
theorem secondcharprop {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    {p : ℝ} (hp1 : 1 ≤ p) :
    IsDiffStable M ↔ HasAssocIntegralBound M p ∧ HasAssocLogAbsorb M :=
  ⟨fun hdc ↦ ⟨(isDiffStable_iff_hasAssocIntegralBound hM hp hp1).mp hdc,
      (isDiffStable_iff_hasAssocLogAbsorb hM hp).mp hdc⟩,
    fun h ↦ (isDiffStable_iff_hasAssocIntegralBound hM hp hp1).mpr h.1⟩

/-! ### Section 3.3: Proposition 3.3 (`thirdcharprop`) and `q`-Gevrey / `ω_2` relations -/

private lemma zero_lt_liminf_coe_iff {f : ℝ → ℝ} :
    (0 : EReal) < Filter.liminf (fun t : ℝ ↦ (f t : EReal)) atTop ↔
      ∃ c > (0 : ℝ), ∀ᶠ t : ℝ in atTop, c ≤ f t := by
  constructor
  · intro h0
    obtain ⟨c, hc0, hclt⟩ := EReal.exists_between_coe_real h0
    refine ⟨c, EReal.coe_pos.mp hc0, ?_⟩
    filter_upwards [Filter.eventually_lt_of_lt_liminf hclt] with t ht
    exact (EReal.coe_lt_coe_iff.mp ht).le
  · rintro ⟨c, hc0, hle⟩
    refine lt_of_lt_of_le (EReal.coe_pos.mpr hc0) (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hle] with t ht
    exact EReal.coe_le_coe_iff.mpr ht

private lemma limsup_coe_lt_top_iff {f : ℝ → ℝ} :
    Filter.limsup (fun t : ℝ ↦ (f t : EReal)) atTop < ⊤ ↔
      ∃ C > (0 : ℝ), ∀ᶠ t : ℝ in atTop, f t ≤ C := by
  constructor
  · intro htop
    obtain ⟨B, hBlt, _⟩ := EReal.exists_between_coe_real htop
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), ?_⟩
    filter_upwards [Filter.eventually_lt_of_limsup_lt hBlt] with t ht
    exact (EReal.coe_lt_coe_iff.mp ht).le.trans (le_max_left B 1)
  · rintro ⟨C, _, hle⟩
    refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) ?_) (EReal.coe_lt_top C)
    filter_upwards [hle] with t ht
    exact EReal.coe_le_coe_iff.mpr ht

private lemma quotCount_normAssocWeight_sq_bounds {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {u : ℝ} (hu : max (weightQuot M 1)⁻¹ (weightQuot M 1) < u) :
    (quotCount M u : ℝ) / Real.log u ≤ normAssocWeight M (u ^ 2) / (Real.log u) ^ 2 ∧
      normAssocWeight M (u ^ 2) / (Real.log u) ^ 2 ≤
        8 * ((quotCount M (u ^ 2) : ℝ) / Real.log (u ^ 2)) := by
  let μ₁ := weightQuot M 1
  have hμ₁ : 0 < μ₁ := hM.weightQuot_pos 1
  have hμ₁_lt_u : μ₁ < u := lt_of_le_of_lt (le_max_right _ _) hu
  have hinv_lt_u : μ₁⁻¹ < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hu1 : 1 < u := by
    by_contra hle; push Not at hle
    have hu0 : 0 < u := hμ₁.trans hμ₁_lt_u
    have hprod : μ₁ * μ₁⁻¹ < u * u := mul_lt_mul'' hμ₁_lt_u hinv_lt_u hμ₁.le (inv_nonneg.mpr hμ₁.le)
    rw [mul_inv_cancel₀ hμ₁.ne'] at hprod
    nlinarith
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hlog_u : 0 < Real.log u := Real.log_pos hu1
  have hu_le_sq : u ≤ u ^ 2 := by nlinarith
  have hμ₁_le_sq : μ₁ ≤ u ^ 2 := hμ₁_lt_u.le.trans hu_le_sq
  have hlog_sq : Real.log (u ^ 2) = 2 * Real.log u := by rw [Real.log_pow]; ring
  have hupper : normAssocWeight M (u ^ 2) ≤
      (quotCount M (u ^ 2) : ℝ) * (2 * Real.log (u ^ 2)) := by
    rw [hM.normAssocWeight_eq_intervalIntegral_quot hp (sq_nonneg u)]
    have hint_le : ∫ x in μ₁..(u ^ 2), (quotCount M x : ℝ) / x ≤
        ∫ x in μ₁..(u ^ 2), (quotCount M (u ^ 2) : ℝ) * x⁻¹ := by
      refine intervalIntegral.integral_mono_on hμ₁_le_sq
        (quotCount_div_intervalIntegrable hM hp hμ₁ (sq_pos_of_pos hu0))
        ((inv_intervalIntegrable hμ₁ hμ₁_le_sq).const_mul _) fun x hx ↦ ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hx.2))
        (inv_nonneg.mpr (lt_of_lt_of_le hμ₁ hx.1).le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hμ₁ (sq_pos_of_pos hu0)] at hint_le
    have hdiv_le : u ^ 2 / μ₁ ≤ u ^ 4 := by
      calc u ^ 2 / μ₁ = u ^ 2 * μ₁⁻¹ := div_eq_mul_inv _ _
        _ ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left hinv_lt_u.le (sq_nonneg u)
        _ ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hu_le_sq (sq_nonneg u)
        _ = u ^ 4 := by ring
    have hlog_div : Real.log (u ^ 2 / μ₁) ≤ 2 * Real.log (u ^ 2) := by
      calc Real.log (u ^ 2 / μ₁) ≤ Real.log (u ^ 4) :=
            Real.log_le_log (div_pos (sq_pos_of_pos hu0) hμ₁) hdiv_le
        _ = 4 * Real.log u := by rw [Real.log_pow]; ring
        _ = 2 * Real.log (u ^ 2) := by rw [hlog_sq]; ring
    exact hint_le.trans (mul_le_mul_of_nonneg_left hlog_div (Nat.cast_nonneg _))
  have hlower : (quotCount M u : ℝ) * Real.log u ≤ normAssocWeight M (u ^ 2) := by
    rw [hM.normAssocWeight_eq_intervalIntegral_quot hp (sq_nonneg u),
      ← intervalIntegral.integral_add_adjacent_intervals
        (quotCount_div_intervalIntegrable hM hp hμ₁ hu0)
        (quotCount_div_intervalIntegrable hM hp hu0 (sq_pos_of_pos hu0))]
    have hnonneg : 0 ≤ ∫ x in μ₁..u, (quotCount M x : ℝ) / x :=
      intervalIntegral.integral_nonneg hμ₁_lt_u.le fun x hx ↦
        div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le hμ₁ hx.1).le
    have hseg : (quotCount M u : ℝ) * Real.log u ≤
        ∫ x in u..(u ^ 2), (quotCount M x : ℝ) / x := by
      have hlog_u_eq : ∫ x in u..(u ^ 2), x⁻¹ = Real.log u := by
        rw [integral_inv_of_pos hu0 (sq_pos_of_pos hu0), sq, mul_div_cancel_left₀ _ hu0.ne']
      rw [← hlog_u_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hu_le_sq
        ((inv_intervalIntegrable hu0 hu_le_sq).const_mul _)
        (quotCount_div_intervalIntegrable hM hp hu0 (sq_pos_of_pos hu0)) fun x hx ↦ ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hx.1))
        (inv_nonneg.mpr (lt_of_lt_of_le hu0 hx.1).le)
    linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hlog_u (sq_pos_of_pos hlog_u), sq]
    linarith [mul_le_mul_of_nonneg_right hlower hlog_u.le]
  · rw [div_le_iff₀ (sq_pos_of_pos hlog_u)]
    have hmul : (quotCount M (u ^ 2) : ℝ) * (2 * Real.log (u ^ 2)) =
        8 * ((quotCount M (u ^ 2) : ℝ) / Real.log (u ^ 2)) * (Real.log u) ^ 2 := by
      have hlog_sq_ne : Real.log (u ^ 2) ≠ 0 := by linarith
      rw [hlog_sq]; field_simp [hlog_u.ne', hlog_sq_ne]; ring
    linarith

private lemma sq_regime_setup {M : ℕ → ℝ} (v b : ℝ)
    (hb : max (max (max (weightQuot M 1)⁻¹ (weightQuot M 1) + 1) 2) b ^ 2 ≤ v) :
    max (weightQuot M 1)⁻¹ (weightQuot M 1) < Real.sqrt v ∧
      b ≤ Real.sqrt v ∧ 2 ≤ Real.sqrt v ∧ 2 ≤ v ∧
      Real.sqrt v ^ 2 = v ∧ 0 < Real.log (Real.sqrt v) ∧
      Real.log v = 2 * Real.log (Real.sqrt v) := by
  let u₀ := max (max (weightQuot M 1)⁻¹ (weightQuot M 1) + 1) 2
  let u₁ := max u₀ b
  have hu₁_ge : u₁ ≤ Real.sqrt v := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u₁)]
    exact Real.sqrt_le_sqrt hb
  have hu₀_le : u₀ ≤ Real.sqrt v := (le_max_left _ _).trans hu₁_ge
  have hb_le : b ≤ Real.sqrt v := (le_max_right _ _).trans hu₁_ge
  have h2_le : 2 ≤ Real.sqrt v := (le_max_right _ _).trans hu₀_le
  have hgt : max (weightQuot M 1)⁻¹ (weightQuot M 1) < Real.sqrt v :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one _) (le_max_left _ 2)) hu₀_le
  have hv2 : 2 ≤ v := by
    have h2_u₁ : 2 ≤ u₁ := (le_max_right _ _).trans (le_max_left _ _)
    have : 4 ≤ u₁ ^ 2 := by nlinarith
    linarith
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (by linarith)
  have hlog_eq : Real.log v = 2 * Real.log (Real.sqrt v) := by
    calc Real.log v = Real.log (Real.sqrt v ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; ring
  exact ⟨hgt, hb_le, h2_le, hv2, hsq, Real.log_pos (by linarith), hlog_eq⟩

/-- Equivalence `(i) ⇔ (iii)` in Proposition 3.3 (`thirdcharprop`). -/
theorem hasAssocQuadLower_iff_hasQuotCountLogLower {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    HasAssocQuadLower M ↔ HasQuotCountLogLower M := by
  rw [hasAssocQuadLower_iff, hasQuotCountLogLower_iff,
    zero_lt_liminf_coe_iff, zero_lt_liminf_coe_iff]
  let u₀ := max (max (weightQuot M 1)⁻¹ (weightQuot M 1) + 1) 2
  constructor
  · rintro ⟨c, hc0, hle⟩
    obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp hle
    refine ⟨c / 2, half_pos hc0, eventually_atTop.mpr ⟨max u₀ v₀ ^ 2, fun v hv ↦ ?_⟩⟩
    obtain ⟨hgt, hv₀_u, _, hv2, hsq, hlog_u, hlog_sq⟩ := sq_regime_setup v v₀ hv
    have hv₀_v : v₀ ≤ v := hv₀_u.trans (by nlinarith [Real.sqrt_nonneg v])
    have hcomp := (quotCount_normAssocWeight_sq_bounds hM hp hgt).2
    rw [hsq] at hcomp
    have hv_est := (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log v))).mp (hv₀ v hv₀_v)
    have hquad : 4 * c ≤ normAssocWeight M v / (Real.log (Real.sqrt v)) ^ 2 := by
      rw [hlog_sq] at hv_est
      rw [le_div_iff₀ (sq_pos_of_pos hlog_u)]
      linarith
    linarith
  · rintro ⟨c, hc0, hle⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hle
    refine ⟨c / 4, by positivity, eventually_atTop.mpr ⟨max u₀ t₀ ^ 2, fun v hv ↦ ?_⟩⟩
    obtain ⟨hgt, ht₀_u, _, hv2, hsq, hlog_u, hlog_sq⟩ := sq_regime_setup v t₀ hv
    have hcomp := (quotCount_normAssocWeight_sq_bounds hM hp hgt).1
    rw [hsq] at hcomp
    have hstep := (le_div_iff₀ (sq_pos_of_pos hlog_u)).mp ((ht₀ (Real.sqrt v) ht₀_u).trans hcomp)
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log v)), hlog_sq]
    linarith

/-- Equivalence `(ii) ⇔ (iv)` in Proposition 3.3 (`thirdcharprop`). -/
theorem hasAssocQuadUpper_iff_hasQuotCountLogUpper {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    HasAssocQuadUpper M ↔ HasQuotCountLogUpper M := by
  rw [hasAssocQuadUpper_iff, hasQuotCountLogUpper_iff,
    limsup_coe_lt_top_iff, limsup_coe_lt_top_iff]
  let u₀ := max (max (weightQuot M 1)⁻¹ (weightQuot M 1) + 1) 2
  constructor
  · rintro ⟨C, hC0, hle⟩
    obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp hle
    refine ⟨4 * C, by positivity, eventually_atTop.mpr ⟨max u₀ (max v₀ 1), fun u hu ↦ ?_⟩⟩
    have hu₀ : u₀ ≤ u := (le_max_left _ _).trans hu
    have hv₀_u : max v₀ 1 ≤ u := (le_max_right _ _).trans hu
    have h2 : 2 ≤ u := (le_max_right _ _).trans hu₀
    have hgt : max (weightQuot M 1)⁻¹ (weightQuot M 1) < u :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one _) (le_max_left _ 2)) hu₀
    have hlog_u : 0 < Real.log u := Real.log_pos (by linarith)
    have hlog_sq : Real.log (u ^ 2) = 2 * Real.log u := by rw [Real.log_pow]; ring
    have hv₀_sq : v₀ ≤ u ^ 2 := by
      have : 1 ≤ u := by linarith
      nlinarith [le_max_left v₀ 1, le_max_right v₀ 1]
    have hv_est := (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log (u ^ 2)))).mp
      (hv₀ (u ^ 2) hv₀_sq)
    rw [hlog_sq] at hv_est
    have hquot_le : normAssocWeight M (u ^ 2) / (Real.log u) ^ 2 ≤ 4 * C := by
      rw [div_le_iff₀ (sq_pos_of_pos hlog_u)]
      linarith
    exact (quotCount_normAssocWeight_sq_bounds hM hp hgt).1.trans hquot_le
  · rintro ⟨C, hC0, hle⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hle
    refine ⟨2 * C, by positivity, eventually_atTop.mpr ⟨max u₀ t₀ ^ 2, fun v hv ↦ ?_⟩⟩
    obtain ⟨hgt, ht₀_u, _, hv2, hsq, hlog_u, hlog_sq⟩ := sq_regime_setup v t₀ hv
    have ht₀_v : t₀ ≤ v := ht₀_u.trans (by nlinarith [Real.sqrt_nonneg v])
    have hcomp := (quotCount_normAssocWeight_sq_bounds hM hp hgt).2
    rw [hsq] at hcomp
    have hcomp' := (div_le_iff₀ (sq_pos_of_pos hlog_u)).mp
      (hcomp.trans (mul_le_mul_of_nonneg_left (ht₀ v ht₀_v) (by norm_num)))
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log v)), hlog_sq]
    linarith

/-- Equivalence `(v) ⇔ (iii)` in Proposition 3.3 (`thirdcharprop`): `(dc)` is equivalent to
logarithmic lower growth of `Σ_M`. -/
theorem isDiffStable_iff_hasQuotCountLogLower {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    IsDiffStable M ↔ HasQuotCountLogLower M := by
  rw [hasQuotCountLogLower_iff, zero_lt_liminf_coe_iff]
  have hqt := hM.isProperWeight_iff_tendsto_weightQuot.mp hp
  constructor
  · intro hdc
    obtain ⟨D, hD1, hD⟩ :=
      (isQuotDiffClosed_iff M).mp ((isDiffStable_iff_isQuotDiffClosed hM.pos).mp hdc)
    have hD_gt1 : 1 < D := by
      by_contra hle; push Not at hle
      rcases tendsto_atTop_atTop.mp hqt 2 with ⟨K, hK⟩
      have h1 : weightQuot M (K + 1) ≤ 1 := (hD K).trans (pow_le_one₀ (zero_le_one.trans hD1) hle)
      linarith [hK (K + 1) (Nat.le_succ K)]
    have hlogD : 0 < Real.log D := Real.log_pos hD_gt1
    refine ⟨(2 * Real.log D)⁻¹, inv_pos.mpr (by positivity),
      eventually_atTop.mpr ⟨D ^ 3, fun t ht ↦ ?_⟩⟩
    have ht1 : 1 < t := lt_of_lt_of_le (one_lt_pow₀ hD_gt1 (by decide)) ht
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hratio_ge3 : 3 ≤ Real.log t / Real.log D := by
      rw [le_div_iff₀ hlogD]
      have hlog_pow : 3 * Real.log D ≤ Real.log t := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < D ^ 3) ht
      linarith
    let k : ℕ := Nat.floor (Real.log t / Real.log D)
    have hk3 : 3 ≤ k := Nat.le_floor hratio_ge3
    let j : ℕ := k - 1
    have hj_succ : j + 1 = k := by omega
    have hq_le_t : weightQuot M (j + 1) ≤ t := by
      have hk_le : (k : ℝ) ≤ Real.log t / Real.log D := Nat.floor_le (by positivity)
      have hexp : ((j + 1 : ℕ) : ℝ) * Real.log D ≤ Real.log t := by
        rw [hj_succ]; exact (le_div_iff₀ hlogD).mp hk_le
      calc weightQuot M (j + 1) ≤ D ^ (j + 1) := hD j
        _ = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log D) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hD_gt1), mul_comm]
        _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hexp
        _ = t := Real.exp_log (zero_lt_one.trans ht1)
    have hj1_le_q : ((j + 1 : ℕ) : ℝ) ≤ (quotCount M t : ℝ) :=
      Nat.cast_le.mpr ((hM.le_quotCount_iff hp t (by omega)).mpr hq_le_t)
    have hlt_k1 : Real.log t / Real.log D < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2k : Real.log t ≤ 2 * Real.log D * (k : ℝ) := by
      have h1 : Real.log t < ((k : ℝ) + 1) * Real.log D := (div_lt_iff₀ hlogD).mp hlt_k1
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hlogt, hj_succ] at *
    nlinarith
  · rintro ⟨ε, hε0, hle⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hle
    let t₁ := max t₀ 2
    obtain ⟨j₀, hj₀⟩ := tendsto_atTop_atTop.mp hqt t₁
    let j₁ := max j₀ 1
    let B := Real.exp ε⁻¹
    have hB1 : 1 ≤ B := Real.one_le_exp (inv_nonneg.mpr hε0.le)
    have hjump_left : ∀ s : ℕ, j₁ + 1 ≤ s → weightQuot M (s - 1) < weightQuot M s →
        weightQuot M s ≤ B ^ (s - 1) := by
      intro s hs hlt_s
      by_contra hgt; push Not at hgt
      let a := max (weightQuot M (s - 1)) (B ^ (s - 1))
      have ha_lt : a < weightQuot M s := max_lt hlt_s hgt
      let t := (a + weightQuot M s) / 2
      have hlo_t : weightQuot M (s - 1) ≤ t := by
        have h1 : weightQuot M (s - 1) ≤ a := le_max_left _ _
        dsimp [t]; linarith
      have hB_lt_t : B ^ (s - 1) < t := by
        have h1 : B ^ (s - 1) ≤ a := le_max_right _ _
        dsimp [t]; linarith
      have ht_lt_s : t < weightQuot M s := by dsimp [t]; linarith
      have ht_ge : t₁ ≤ t := (hj₀ (s - 1) (by omega)).trans hlo_t
      have ht1 : 1 < t :=
        lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right t₀ 2).trans ht_ge)
      have hlogt : 0 < Real.log t := Real.log_pos ht1
      have hq_eq : quotCount M t = s - 1 := by
        have h1 : s - 1 ≤ quotCount M t := (hM.le_quotCount_iff hp t (by omega)).mpr hlo_t
        have h2 : ¬ (s ≤ quotCount M t) := fun h ↦ by
          linarith [(hM.le_quotCount_iff hp t (by omega)).mp h]
        omega
      have heps := ht₀ t ((le_max_left t₀ 2).trans ht_ge)
      rw [hq_eq, le_div_iff₀ hlogt] at heps
      have hlog_le : Real.log t ≤ ((s - 1 : ℕ) : ℝ) * ε⁻¹ := by
        calc Real.log t = (ε * Real.log t) * ε⁻¹ := by field_simp [hε0.ne']
          _ ≤ ((s - 1 : ℕ) : ℝ) * ε⁻¹ := mul_le_mul_of_nonneg_right heps (inv_nonneg.mpr hε0.le)
      have ht_le_B : t ≤ B ^ (s - 1) := by
        calc t = Real.exp (Real.log t) := (Real.exp_log (zero_lt_one.trans ht1)).symm
          _ ≤ Real.exp (((s - 1 : ℕ) : ℝ) * ε⁻¹) := Real.exp_le_exp.mpr hlog_le
          _ = B ^ (s - 1) := by
              rw [← Real.rpow_natCast B (s - 1), Real.rpow_def_of_pos (Real.exp_pos _),
                Real.log_exp, mul_comm]
      linarith
    let C₀ := max B (weightQuot M j₁)
    have hC₀1 : 1 ≤ C₀ := hB1.trans (le_max_left _ _)
    have hge_j₁ : ∀ j : ℕ, j₁ ≤ j → weightQuot M j ≤ C₀ ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        calc weightQuot M j₁ ≤ C₀ := le_max_right _ _
          _ = C₀ ^ 1 := (pow_one _).symm
          _ ≤ C₀ ^ j₁ := pow_le_pow_right₀ hC₀1 (le_max_right j₀ 1)
      | succ m hm ih =>
        by_cases heq : weightQuot M m = weightQuot M (m + 1)
        · rw [← heq]; exact ih.trans (pow_le_pow_right₀ hC₀1 (Nat.le_succ m))
        · have hlt_m : weightQuot M m < weightQuot M (m + 1) :=
            lt_of_le_of_ne (hM.weightQuot_mono (by omega) (Nat.le_succ m)) heq
          have hstep := hjump_left (m + 1) (by omega) hlt_m
          simp only [Nat.add_sub_cancel] at hstep
          calc weightQuot M (m + 1) ≤ B ^ m := hstep
            _ ≤ C₀ ^ m := pow_le_pow_left₀ (zero_le_one.trans hB1) (le_max_left _ _) m
            _ ≤ C₀ ^ (m + 1) := pow_le_pow_right₀ hC₀1 (Nat.le_succ m)
    let S := Finset.Icc 1 (j₁ + 1)
    have hS : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let D := max C₀ (S.sup' hS fun j ↦ weightQuot M j)
    have hD1 : 1 ≤ D := hC₀1.trans (le_max_left _ _)
    refine (isDiffStable_iff_isQuotDiffClosed hM.pos).mpr
      ((isQuotDiffClosed_iff M).mpr ⟨D, hD1, fun j ↦ ?_⟩)
    by_cases hj : j₁ ≤ j + 1
    · exact (hge_j₁ (j + 1) hj).trans
        (pow_le_pow_left₀ (zero_le_one.trans hC₀1) (le_max_left _ _) _)
    · calc weightQuot M (j + 1) ≤ S.sup' hS fun i ↦ weightQuot M i :=
            Finset.le_sup' (fun i ↦ weightQuot M i)
              (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩)
        _ ≤ D := le_max_right _ _
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ (j + 1) := pow_le_pow_right₀ hD1 (Nat.succ_pos j)

/-- **Proposition 3.3 (`thirdcharprop`)**: equivalences between quadratic-logarithmic growth of
`ω_M`, logarithmic growth of `Σ_M`, and `(dc)` for proper log-convex `M`. -/
theorem thirdcharprop {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M) :
    (HasAssocQuadLower M ↔ HasQuotCountLogLower M) ∧
      (HasAssocQuadUpper M ↔ HasQuotCountLogUpper M) ∧
      (HasQuotCountLogLower M ↔ IsDiffStable M) :=
  ⟨hasAssocQuadLower_iff_hasQuotCountLogLower hM hp,
    hasAssocQuadUpper_iff_hasQuotCountLogUpper hM hp,
    (isDiffStable_iff_hasQuotCountLogLower hM hp).symm⟩

/-- Quotient formula `\mu^{(\ell)}_j = \ell^{2j-1}` for `q`-Gevrey sequences (`\eqref{qGevrey}`). -/
theorem weightQuot_qGevreySeq {l : ℝ} (hl : 0 < l) {j : ℕ} (hj : 1 ≤ j) :
    weightQuot (qGevreySeq l) j = l ^ (2 * j - 1) := by
  rw [weightQuot_def, qGevreySeq_def, qGevreySeq_def]
  rcases j with _ | k
  · omega
  · have hexp : (k + 1) ^ 2 = k ^ 2 + (2 * (k + 1) - 1) := by
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; ring
    simp only [Nat.add_sub_cancel]
    rw [hexp, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne')]

/-- Equivalence `\eqref{dcMandelbrojtqGevrey}`: `IsMandelbrojtDiffClosed M` holds iff
`M ⪯ M^{(\ell)}` for some `ℓ > 1`. -/
theorem isMandelbrojtDiffClosed_iff_exists_qGevreySeq {M : ℕ → ℝ} :
    IsMandelbrojtDiffClosed M ↔ ∃ l > (1 : ℝ), WeightDom M (qGevreySeq l) := by
  rw [isMandelbrojtDiffClosed_iff]
  simp only [weightDom_iff]
  constructor
  · rintro ⟨C, hC1, hC⟩
    let l := max C 2
    have hl1 : 1 < l := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right C 2)
    refine ⟨l, hl1, l, hl1.le, fun j ↦ ?_⟩
    rw [qGevreySeq_def, ← pow_add]
    refine (hC j).trans ((pow_le_pow_left₀ (zero_le_one.trans hC1) (le_max_left C 2) _).trans ?_)
    exact pow_le_pow_right₀ hl1.le (by omega)
  · rintro ⟨l, hl1, C, hC1, hC⟩
    let K := max C l
    have hK1 : 1 ≤ K := hC1.trans (le_max_left C l)
    refine ⟨K ^ 2, one_le_pow₀ hK1, fun j ↦ ?_⟩
    have h1 : M j ≤ K ^ (j + 1 + j ^ 2) := by
      have := hC j
      rw [qGevreySeq_def] at this
      calc M j ≤ C ^ (j + 1) * l ^ (j ^ 2) := this
        _ ≤ K ^ (j + 1) * K ^ (j ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hC1) (le_max_left C l) _)
              (pow_le_pow_left₀ (zero_le_one.trans hl1.le) (le_max_right C l) _)
              (by positivity) (by positivity)
        _ = K ^ (j + 1 + j ^ 2) := (pow_add K _ _).symm
    have hexp : j + 1 + j ^ 2 ≤ 2 * (j ^ 2 + 1) := by
      rcases j with _ | j
      · norm_num
      · nlinarith
    exact h1.trans ((pow_le_pow_right₀ hK1 hexp).trans_eq (pow_mul K 2 _))

/-- Asymptotic equivalence `ω_2 ∼ (log t)^2` (Section 3.3, line 442). -/
theorem funcEquiv_omegaTwoNorm_logSq :
    FuncEquiv omegaTwoNorm (fun t : ℝ ↦ (Real.log t) ^ 2) := by
  rw [funcEquiv_iff, funcDom_iff, funcDom_iff]
  refine ⟨⟨1, le_rfl, 1, zero_lt_one, fun t ht ↦ ?_⟩, ⟨1, le_rfl, 1, zero_lt_one, fun t ht ↦ ?_⟩⟩
  · rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht, Real.rpow_two, one_mul]
  · rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht, Real.rpow_two, one_mul]

/-- Asymptotic equivalence `ω_2 ∼ (log(1 + t))^2` (Section 3.3, line 442). -/
theorem funcEquiv_omegaTwoNorm_logOnePlusSq :
    FuncEquiv omegaTwoNorm (fun t : ℝ ↦ (Real.log (1 + t)) ^ 2) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [funcEquiv_iff, funcDom_iff, funcDom_iff]
  refine ⟨⟨4, by norm_num, Real.exp 1, Real.exp_pos 1, fun t ht ↦ ?_⟩,
    ⟨1, le_rfl, Real.exp 1, Real.exp_pos 1, fun t ht ↦ ?_⟩⟩
  · have ht1 : 1 ≤ t := he1.le.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log (1 + t) ≤ 2 * Real.log t := by
      calc Real.log (1 + t) ≤ Real.log (t ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith [he2.trans ht])
        _ = 2 * Real.log t := by rw [Real.log_pow]; ring
    rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht1, Real.rpow_two]
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + t)]
  · have ht1 : 1 ≤ t := he1.le.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ Real.log (1 + t) := Real.log_le_log (by linarith) (by linarith)
    rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht1, Real.rpow_two, one_mul]
    nlinarith

/-- Associated weight matrix identity `W^{(ℓ)} = M^{(exp(ℓ/4))}` for `ω_2`
(`\eqref{qGevreytransform}`). -/
theorem qGevreySeq_eq_bmtMatrixSeq {l : ℝ} (hl : 0 < l) :
    bmtMatrixSeq omegaTwoNorm l = qGevreySeq (Real.exp (l / 4)) := by
  have hω : omegaTwoNorm = bmtLogPowerWeight 2 := funext omegaTwoNorm_def
  ext j; rw [hω, qGevreySeq_def]; exact bmtMatrixSeq_bmtLogPowerWeight_two hl j

/-- Asymptotic equivalence `ω_2 ∼ ω_{W^{(ℓ)}}` for every `ℓ > 0`
(`\eqref{goodequivalenceclassic}`). -/
theorem funcEquiv_normAssocWeight_bmtMatrixSeq_omegaTwoNorm {l : ℝ} (hl : 0 < l) :
    FuncEquiv omegaTwoNorm (normAssocWeight (bmtMatrixSeq omegaTwoNorm l)) := by
  have hω : omegaTwoNorm = bmtLogPowerWeight 2 := funext omegaTwoNorm_def
  rw [hω]
  obtain ⟨D, _, hD⟩ := normAssocWeight_bmtLogPowerWeight_two_equiv hl
  let t₀ := Real.exp (Real.sqrt (2 * D))
  have ht₀1 : 1 ≤ t₀ := Real.one_le_exp (Real.sqrt_nonneg _)
  have hω_ge : 2 * D ≤ bmtLogPowerWeight 2 t₀ := by
    rw [bmtLogPowerWeight_eq_rpow_of_one_le ht₀1, Real.rpow_two, Real.log_exp,
      Real.sq_sqrt (by positivity)]
  rw [funcEquiv_iff, funcDom_iff, funcDom_iff]
  refine ⟨⟨max l⁻¹ 1, le_max_right _ _, 1, zero_lt_one, fun t ht ↦ ?_⟩,
    ⟨max (4 * l) 1, le_max_right _ _, t₀, Real.exp_pos _, fun t ht ↦ ?_⟩⟩
  · have h2 : normAssocWeight (bmtMatrixSeq (bmtLogPowerWeight 2) l) t ≤
        l⁻¹ * bmtLogPowerWeight 2 t := by
      rw [inv_mul_eq_div, le_div_iff₀' hl]
      exact (hD t (zero_le_one.trans ht)).1
    have hω_nn : 0 ≤ bmtLogPowerWeight 2 t := by
      rw [bmtLogPowerWeight_eq_rpow_of_one_le ht, Real.rpow_two]
      exact sq_nonneg _
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hω_nn)
  · have ht1 : 1 ≤ t := ht₀1.trans ht
    have hω_mono : bmtLogPowerWeight 2 t₀ ≤ bmtLogPowerWeight 2 t := by
      rw [bmtLogPowerWeight_eq_rpow_of_one_le ht₀1,
        bmtLogPowerWeight_eq_rpow_of_one_le ht1, Real.rpow_two, Real.rpow_two]
      exact pow_le_pow_left₀ (Real.log_nonneg ht₀1) (Real.log_le_log (by positivity) ht) 2
    have h_half : bmtLogPowerWeight 2 t ≤
        4 * l * normAssocWeight (bmtMatrixSeq (bmtLogPowerWeight 2) l) t := by
      linarith [(hD t (zero_le_one.trans ht1)).2]
    have hw_nn : 0 ≤ normAssocWeight (bmtMatrixSeq (bmtLogPowerWeight 2) l) t :=
      (bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq (by norm_num : (1 : ℝ) < 2)
        hl).toIsLogConvexWeight.normAssocWeight_nonneg
        (bmtMatrixSeq_bmtLogPowerWeight_isProperWeight (by norm_num : (1 : ℝ) < 2) hl)
        (zero_le_one.trans ht1)
    exact h_half.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_nn)

/-! ### Section 3.4: Theorem 3.4 (`fourthcharprop`) -/

private lemma omegaTwoNorm_le_four_mul_div {C t : ℝ} (hC1 : 1 ≤ C) (ht_C2 : C ^ 2 ≤ t)
    (ht4 : 4 ≤ t) :
    omegaTwoNorm t ≤ 4 * omegaTwoNorm (t / C) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  let s := t / C
  have hs_C : C ≤ s := (le_div_iff₀ hC0).mpr (by nlinarith)
  have hs1 : 1 ≤ s := hC1.trans hs_C
  have hlog_s : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlog_t0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog_t : Real.log t ≤ 2 * Real.log s := by
    have ht_eq : t = C * s := (mul_div_cancel₀ t hC0.ne').symm
    have hlog_le : Real.log C ≤ Real.log s := Real.log_le_log hC0 hs_C
    calc Real.log t = Real.log C + Real.log s := by
          rw [ht_eq, Real.log_mul hC0.ne' (by positivity)]
      _ ≤ Real.log s + Real.log s := by linarith
      _ = 2 * Real.log s := by ring
  rw [omegaTwoNorm_def, omegaTwoNorm_def,
    bmtLogPowerWeight_eq_rpow_of_one_le (by linarith : (1 : ℝ) ≤ t),
    bmtLogPowerWeight_eq_rpow_of_one_le hs1, Real.rpow_two, Real.rpow_two]
  nlinarith

private lemma weightEquiv_isMandelbrojtDiffClosed_iff {M N : ℕ → ℝ} (hMpos : ∀ j, 0 < M j)
    (hNpos : ∀ j, 0 < N j) (hMN : WeightEquiv M N) :
    IsMandelbrojtDiffClosed M ↔ IsMandelbrojtDiffClosed N := by
  rw [weightEquiv_iff] at hMN
  suffices h : ∀ A B : ℕ → ℝ, WeightDom A B → (∀ j, 0 < A j) → (∀ j, 0 < B j) →
      IsMandelbrojtDiffClosed B → IsMandelbrojtDiffClosed A from
    ⟨h N M hMN.2 hNpos hMpos, h M N hMN.1 hMpos hNpos⟩
  intro A B hdom _ hBpos hMB
  obtain ⟨K, hK1, hB⟩ := (isMandelbrojtDiffClosed_iff B).mp hMB
  obtain ⟨C, hC1, hAB⟩ := (weightDom_iff A B).mp hdom
  let L := max C K
  have hL1 : 1 ≤ L := hC1.trans (le_max_left C K)
  refine (isMandelbrojtDiffClosed_iff A).mpr ⟨L ^ 2, one_le_pow₀ hL1, fun j ↦ ?_⟩
  have h1 : A j ≤ L ^ (j + 1 + (j ^ 2 + 1)) := by
    calc A j ≤ C ^ (j + 1) * B j := hAB j
      _ ≤ L ^ (j + 1) * L ^ (j ^ 2 + 1) :=
          mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hC1) (le_max_left C K) _)
            ((hB j).trans (pow_le_pow_left₀ (zero_le_one.trans hK1) (le_max_right C K) _))
            (hBpos j).le (by positivity)
      _ = L ^ (j + 1 + (j ^ 2 + 1)) := (pow_add L _ _).symm
  have hexp : j + 1 + (j ^ 2 + 1) ≤ 2 * (j ^ 2 + 1) := by
    rcases j with _ | j <;> nlinarith
  exact h1.trans ((pow_le_pow_right₀ hL1 hexp).trans_eq (pow_mul L 2 _))

private lemma weightDom_normAssocWeight_shift_le {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hpM : IsProperWeight M) (hN : IsLogConvexWeight N) (hdom : WeightDom M N) :
    ∃ A ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ t > (0 : ℝ),
      normAssocWeight N t ≤ normAssocWeight M (A * t) + B := by
  obtain ⟨C, hC1, hMN⟩ := (weightDom_iff M N).mp hdom
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  let K := max (C * N 0 / M 0) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨C, hC1, Real.log K, Real.log_nonneg hK1, fun t ht ↦ ?_⟩
  have hCt : 0 < C * t := mul_pos hC0 ht
  rw [normAssocWeight_def, assocWeight_def]
  refine ciSup_le (α := ℝ) fun (k : ℕ) ↦ ?_
  have hquot : t ^ k / (N k / N 0) ≤ K * ((C * t) ^ k / (M k / M 0)) := by
    rw [div_le_iff₀ (div_pos (hN.pos k) (hN.pos 0))]
    calc t ^ k = (M k / M 0) * (t ^ k / (M k / M 0)) := by
          rw [mul_div_cancel₀ _ (div_pos (hM.pos k) (hM.pos 0)).ne']
      _ ≤ (C ^ (k + 1) * N k / M 0) * (t ^ k / (M k / M 0)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hMN k) (hM.pos 0).le)
            (div_nonneg (pow_nonneg ht.le k) (div_pos (hM.pos k) (hM.pos 0)).le)
      _ = (C * N 0 / M 0) * ((C * t) ^ k / (M k / M 0)) * (N k / N 0) := by
          rw [mul_pow, pow_succ]; field_simp [(hM.ne_zero 0), (hN.ne_zero 0)]
      _ ≤ K * ((C * t) ^ k / (M k / M 0)) * (N k / N 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (div_nonneg (pow_nonneg hCt.le k) (div_pos (hM.pos k) (hM.pos 0)).le))
            (div_pos (hN.pos k) (hN.pos 0)).le
  have hlog : Real.log (t ^ k / (N k / N 0)) ≤
      Real.log ((C * t) ^ k / (M k / M 0)) + Real.log K := by
    rw [add_comm, ← Real.log_mul (zero_lt_one.trans_le hK1).ne'
      (div_pos (pow_pos hCt k) (div_pos (hM.pos k) (hM.pos 0))).ne']
    exact Real.log_le_log (div_pos (pow_pos ht k) (div_pos (hN.pos k) (hN.pos 0))) hquot
  exact hlog.trans (add_le_add_left (hM.le_normAssocWeight hpM hCt k) _)

private lemma hasAssocQuadLower_iff_funcDom_omegaTwoNorm {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    HasAssocQuadLower M ↔ FuncDom (normAssocWeight M) omegaTwoNorm := by
  rw [hasAssocQuadLower_iff, zero_lt_liminf_coe_iff, funcDom_iff]
  constructor
  · rintro ⟨c, hc0, hle⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hle
    refine ⟨max c⁻¹ 1, le_max_right _ _, max (max t₀ 2) 1, by positivity, fun t ht ↦ ?_⟩
    have ht_t₀ : t₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
    have ht2 : 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    have ht1 : 1 ≤ t := by linarith
    have h1 := (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by linarith)))).mp (ht₀ t ht_t₀)
    have h2 : (Real.log t) ^ 2 ≤ c⁻¹ * normAssocWeight M t := by
      rw [inv_mul_eq_div, le_div_iff₀' hc0]; exact h1
    rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht1, Real.rpow_two]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hM.normAssocWeight_nonneg hp (zero_le_one.trans ht1)))
  · rintro ⟨C, hC1, t₀, _, hle⟩
    refine ⟨C⁻¹, inv_pos.mpr (zero_lt_one.trans_le hC1),
      eventually_atTop.mpr ⟨max t₀ 2, fun t ht ↦ ?_⟩⟩
    have ht1 : 1 ≤ t := by linarith [le_max_right t₀ 2]
    have hlog : 0 < Real.log t := Real.log_pos (by linarith [le_max_right t₀ 2])
    have h1 := hle t ((le_max_left t₀ 2).trans ht)
    rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le ht1, Real.rpow_two] at h1
    rw [inv_eq_one_div, div_le_div_iff₀ (zero_lt_one.trans_le hC1) (sq_pos_of_pos hlog)]
    nlinarith

private lemma weightEquiv_hasAssocQuadLower_iff {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hpM : IsProperWeight M) (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    (hMN : WeightEquiv M N) :
    HasAssocQuadLower M ↔ HasAssocQuadLower N := by
  rw [weightEquiv_iff] at hMN
  suffices h : ∀ A B : ℕ → ℝ, IsLogConvexWeight A → IsProperWeight A →
      IsLogConvexWeight B → IsProperWeight B → WeightDom B A →
      HasAssocQuadLower A → HasAssocQuadLower B from
    ⟨h M N hM hpM hN hpN hMN.2, h N M hN hpN hM hpM hMN.1⟩
  intro A B hA hpA hB hpB hdom hqA
  rw [hasAssocQuadLower_iff_funcDom_omegaTwoNorm hA hpA] at hqA
  rw [hasAssocQuadLower_iff_funcDom_omegaTwoNorm hB hpB]
  obtain ⟨C, hC1, t₀, _, hle⟩ := (funcDom_iff _ _).mp hqA
  obtain ⟨K, hK1, L, hL0, hshift⟩ := weightDom_normAssocWeight_shift_le hB hpB hA hdom
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  let t₁ := max (max (K * t₀) (K ^ 2)) (max (Real.exp (Real.sqrt (8 * C * L))) 4)
  refine (funcDom_iff _ _).mpr ⟨8 * C, by linarith, t₁, by positivity, fun t ht ↦ ?_⟩
  have ht_Kt₀ : K * t₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_K2 : K ^ 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_exp : Real.exp (Real.sqrt (8 * C * L)) ≤ t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht4 : 4 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hω_sq : omegaTwoNorm t ≤ 4 * omegaTwoNorm (t / K) :=
    omegaTwoNorm_le_four_mul_div hK1 ht_K2 ht4
  have hs_ω : omegaTwoNorm (t / K) ≤ C * (normAssocWeight B t + L) := by
    have h1 := hle (t / K) ((le_div_iff₀ hK0).mpr (by linarith))
    have h2 := hshift (t / K) (by positivity)
    rw [mul_div_cancel₀ t hK0.ne'] at h2
    nlinarith
  have hCL : 8 * C * L ≤ omegaTwoNorm t := by
    rw [omegaTwoNorm_def, bmtLogPowerWeight_eq_rpow_of_one_le (by linarith : (1 : ℝ) ≤ t),
      Real.rpow_two]
    have hlog_ge : Real.sqrt (8 * C * L) ≤ Real.log t := by
      simpa using Real.log_le_log (Real.exp_pos _) ht_exp
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 8 * C * L)
    nlinarith [Real.sqrt_nonneg (8 * C * L)]
  linarith

/-- **Theorem 3.4 (`fourthcharprop`)**: for proper log-convex `M`, Mandelbrojt growth
`IsMandelbrojtDiffClosed M` is equivalent to `HasAssocQuadLower M`. -/
theorem fourthcharprop {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M) :
    IsMandelbrojtDiffClosed M ↔ HasAssocQuadLower M := by
  obtain ⟨N, hN_ws, hN_prop, _, _, hMN⟩ := exists_lc_tail_eq hM hp
  have hN_lc : IsLogConvexWeight N := hN_ws.toIsLogConvexWeight
  rw [weightEquiv_isMandelbrojtDiffClosed_iff hM.pos hN_ws.pos hMN,
    weightEquiv_hasAssocQuadLower_iff hM hp hN_lc hN_prop hMN]
  constructor
  · intro hmand
    obtain ⟨l₀, hl₀1, hdom⟩ := isMandelbrojtDiffClosed_iff_exists_qGevreySeq.mp hmand
    let l := 4 * Real.log l₀
    have hl0 : 0 < l := mul_pos (by norm_num) (Real.log_pos hl₀1)
    have hω : omegaTwoNorm = bmtLogPowerWeight 2 := funext omegaTwoNorm_def
    have hW_eq : bmtMatrixSeq omegaTwoNorm l = qGevreySeq l₀ := by
      rw [qGevreySeq_eq_bmtMatrixSeq hl0]
      have : Real.exp (l / 4) = l₀ := by
        dsimp [l]; rw [mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (zero_lt_one.trans hl₀1)]
      rw [this]
    have hW_ws : IsWeightSeq (bmtMatrixSeq omegaTwoNorm l) := by
      rw [hω]
      exact bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq (by norm_num : (1 : ℝ) < 2) hl0
    rw [← hW_eq] at hdom
    obtain ⟨C, hC1, B, _, hshift⟩ :=
      weightDom_normAssocWeight_shift_le hN_lc hN_prop hW_ws.toIsLogConvexWeight hdom
    obtain ⟨D, _, hD⟩ := normAssocWeight_bmtLogPowerWeight_two_equiv hl0
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    let M₀ := 2 * l * B + D
    let t₁ := max (max (C * Real.exp 1) (C ^ 2)) (max (Real.exp (2 * Real.sqrt (2 * M₀))) 4)
    rw [hasAssocQuadLower_iff_funcDom_omegaTwoNorm hN_lc hN_prop, funcDom_iff]
    refine ⟨max (16 * l) 1, le_max_right _ _, t₁, by positivity, fun t ht ↦ ?_⟩
    have ht_Ce : C * Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
    have ht_C2 : C ^ 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    have ht_exp : Real.exp (2 * Real.sqrt (2 * M₀)) ≤ t :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have ht4 : 4 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    have hs1 : 1 ≤ t / C :=
      (Real.one_le_exp zero_le_one).trans ((le_div_iff₀ hC0).mpr (by linarith))
    have hω_sq : omegaTwoNorm t ≤ 4 * omegaTwoNorm (t / C) :=
      omegaTwoNorm_le_four_mul_div hC1 ht_C2 ht4
    have h1 := (hD (t / C) (zero_le_one.trans hs1)).2
    have h2 := hshift (t / C) (by positivity)
    rw [mul_div_cancel₀ t hC0.ne'] at h2
    rw [hω] at hω_sq h2 ⊢
    have hM₀ : 8 * M₀ ≤ bmtLogPowerWeight 2 t := by
      rw [bmtLogPowerWeight_eq_rpow_of_one_le (by linarith : (1 : ℝ) ≤ t), Real.rpow_two]
      have hlog_ge : 2 * Real.sqrt (2 * M₀) ≤ Real.log t := by
        simpa using Real.log_le_log (Real.exp_pos _) ht_exp
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * M₀)
      nlinarith [Real.sqrt_nonneg (2 * M₀)]
    have h16 : bmtLogPowerWeight 2 t ≤ 16 * l * normAssocWeight N t := by
      nlinarith
    exact h16.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hN_lc.normAssocWeight_nonneg hN_prop (by linarith)))
  · intro hquad
    obtain ⟨B, hB1, t₀, _, hle⟩ :=
      (funcDom_iff _ _).mp ((hasAssocQuadLower_iff_funcDom_omegaTwoNorm hN_lc hN_prop).mp hquad)
    have hB0 : 0 < B := zero_lt_one.trans_le hB1
    let K₀ := (max 0 (Real.log t₀)) ^ 2
    have hall : ∀ y ≥ (0 : ℝ),
        omegaTwoNorm (Real.exp y) ≤ B * normAssocWeight N (Real.exp y) + K₀ := by
      intro y hy
      by_cases hexp : t₀ ≤ Real.exp y
      · linarith [hle (Real.exp y) hexp, sq_nonneg (max 0 (Real.log t₀))]
      · push Not at hexp
        have hy_le : y ≤ max 0 (Real.log t₀) := by
          by_cases ht₀0 : 0 < t₀
          · exact (le_max_right _ _).trans' ((Real.lt_log_iff_exp_lt ht₀0).mpr hexp).le
          · linarith [Real.exp_pos y]
        have hω_le : omegaTwoNorm (Real.exp y) ≤ K₀ := by
          rw [omegaTwoNorm_def, bmtLogPowerWeight_apply, Real.log_exp, max_eq_right hy,
            Real.rpow_two]
          exact pow_le_pow_left₀ hy hy_le 2
        linarith [mul_nonneg hB0.le (hN_lc.normAssocWeight_nonneg hN_prop (Real.exp_pos y).le)]
    have hconj : ∀ j : ℕ, bmtYoungConj (normAssocWeight N) (1 * (j : ℝ)) ≤
        B⁻¹ * bmtYoungConj omegaTwoNorm (B * (j : ℝ)) + B⁻¹ * K₀ := by
      intro j
      rw [bmtYoungConj_def, bmtYoungConj_def]
      refine csSup_le ⟨0 - normAssocWeight N (Real.exp 0), ⟨0, le_rfl, by ring⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hterm : 1 * (j : ℝ) * y - normAssocWeight N (Real.exp y) ≤
          B⁻¹ * ((B * (j : ℝ)) * y - omegaTwoNorm (Real.exp y)) + B⁻¹ * K₀ := by
        have h1 := hall y hy
        have h2 : B * (1 * (j : ℝ) * y - normAssocWeight N (Real.exp y)) ≤
            (B * (j : ℝ)) * y - omegaTwoNorm (Real.exp y) + K₀ := by linarith
        calc 1 * (j : ℝ) * y - normAssocWeight N (Real.exp y)
            = B⁻¹ * (B * (1 * (j : ℝ) * y - normAssocWeight N (Real.exp y))) := by
                field_simp [hB0.ne']
          _ ≤ B⁻¹ * ((B * (j : ℝ)) * y - omegaTwoNorm (Real.exp y) + K₀) :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hB0.le)
          _ = B⁻¹ * ((B * (j : ℝ)) * y - omegaTwoNorm (Real.exp y)) + B⁻¹ * K₀ := by ring
      have hbdd :
          BddAbove {v : ℝ | ∃ y ≥ (0 : ℝ), v = B * (j : ℝ) * y - omegaTwoNorm (Real.exp y)} := by
        refine ⟨(B * (j : ℝ)) ^ 2 / 4, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [omegaTwoNorm_def, bmtLogPowerWeight_apply, Real.log_exp, max_eq_right hz,
          Real.rpow_two]
        nlinarith [sq_nonneg (z - B * (j : ℝ) / 2)]
      have hle_sup := le_csSup hbdd ⟨y, hy, rfl⟩
      have := mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr hB0.le)
      linarith
    have hW_dom : WeightDom N (bmtMatrixSeq omegaTwoNorm B) := by
      rw [weightDom_iff]
      let C := max (Real.exp (B⁻¹ * K₀)) 1
      have hC1 : 1 ≤ C := le_max_right _ _
      refine ⟨C, hC1, fun j ↦ ?_⟩
      have hN_eq : N j = bmtMatrixSeq (normAssocWeight N) 1 j :=
        (bmtMatrixSeq_one_eq_self hN_ws hN_prop j).symm
      rw [hN_eq, bmtMatrixSeq_def, bmtMatrixSeq_def, inv_one, one_mul]
      have hexp := Real.exp_le_exp.mpr (hconj j)
      rw [Real.exp_add] at hexp
      have hC_pow : Real.exp (B⁻¹ * K₀) ≤ C ^ (j + 1) := by
        calc Real.exp (B⁻¹ * K₀) ≤ C := le_max_left _ _
          _ = C ^ 1 := (pow_one C).symm
          _ ≤ C ^ (j + 1) := pow_le_pow_right₀ hC1 (Nat.succ_pos j)
      calc Real.exp (bmtYoungConj (normAssocWeight N) (1 * (j : ℝ)))
          ≤ Real.exp (B⁻¹ * bmtYoungConj omegaTwoNorm (B * (j : ℝ))) * Real.exp (B⁻¹ * K₀) := hexp
        _ = Real.exp (B⁻¹ * K₀) * Real.exp (B⁻¹ * bmtYoungConj omegaTwoNorm (B * (j : ℝ))) :=
            mul_comm _ _
        _ ≤ C ^ (j + 1) * Real.exp (B⁻¹ * bmtYoungConj omegaTwoNorm (B * (j : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_pow (Real.exp_pos _).le
    rw [qGevreySeq_eq_bmtMatrixSeq hB0] at hW_dom
    exact isMandelbrojtDiffClosed_iff_exists_qGevreySeq.mpr
      ⟨Real.exp (B / 4), Real.one_lt_exp_iff.mpr (by positivity), hW_dom⟩

/-! ### Section 3.5: Theorem 3.5 (`spacedc`) -/

/-- Equivalence between `(dc)` and `M^{+1} ≈ M` (`WeightEquiv (shiftSeq M) M`) for proper
log-convex `M`. -/
theorem isDiffStable_iff_weightEquiv_shiftSeq {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) :
    IsDiffStable M ↔ WeightEquiv (shiftSeq M) M := by
  rw [weightEquiv_iff, weightDom_iff, weightDom_iff]
  constructor
  · rintro ⟨D, hD1, hD⟩
    refine ⟨⟨D, hD1, fun j ↦ by simpa only [shiftSeq_def] using hD j⟩, ?_⟩
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp (hM.isProperWeight_iff_tendsto_weightQuot.mp hp) 1
    let S := Finset.range (K + 1)
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    let C := max 1 (S.sup' hS fun j ↦ M j / M (j + 1))
    have hC1 : 1 ≤ C := le_max_left _ _
    refine ⟨C, hC1, fun j ↦ ?_⟩
    rw [shiftSeq_def]
    by_cases hj : K ≤ j
    · have hq : 1 ≤ weightQuot M (j + 1) := hK (j + 1) (by omega)
      rw [weightQuot_succ, one_le_div (hM.pos j)] at hq
      exact hq.trans (le_mul_of_one_le_left (hM.pos (j + 1)).le (one_le_pow₀ hC1))
    · have hle : M j / M (j + 1) ≤ C :=
        (Finset.le_sup' (fun i ↦ M i / M (i + 1)) (Finset.mem_range.mpr (by omega))).trans
          (le_max_right _ _)
      exact ((div_le_iff₀ (hM.pos (j + 1))).mp hle).trans (mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ hC1 (Nat.succ_pos j)) (hM.pos (j + 1)).le)
  · rintro ⟨⟨D, hD1, hD⟩, _⟩
    exact ⟨D, hD1, fun j ↦ by simpa only [shiftSeq_def] using hD j⟩

/-- Theorem 3.5 (`spacedc`), Roumieu case: `IsRoumieuDiffClosed M U ↔ IsDiffStable M`. -/
theorem spacedc_roumieu {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsRoumieuDiffClosed M U ↔ IsDiffStable M :=
  isRoumieuDiffClosed_iff_isDiffStable hM hU hUne

/-- Theorem 3.5 (`spacedc`), Beurling case: `IsBeurlingDiffClosed M U ↔ IsDiffStable M`. -/
theorem spacedc_beurling {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsBeurlingDiffClosed M U ↔ IsDiffStable M :=
  isBeurlingDiffClosed_iff_isDiffStable hM hp hU hUne

/-- **Theorem 3.5 (`spacedc`)**: Roumieu and Beurling derivation closedness on nonempty open
`U ⊆ Fin d → ℝ` (`d ≥ 1`) are both equivalent to `(dc)` for proper log-convex `M`. -/
theorem spacedc {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    (IsRoumieuDiffClosed M U ↔ IsDiffStable M) ∧
      (IsBeurlingDiffClosed M U ↔ IsDiffStable M) :=
  ⟨spacedc_roumieu hM hU hUne, spacedc_beurling hM hp hU hUne⟩

/-! ### Section 3.6: Theorem 3.6 (`maindcthm`), equivalence invariance, and joint non-vacuity -/

/-- **Theorem 3.6 (`maindcthm`)**: full 11-way TFAE characterization of derivation closedness `(dc)`
for proper log-convex `M`, `1 ≤ p`, and nonempty open `U ⊆ Fin d → ℝ` (`d ≥ 1`). -/
theorem maindcthm {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    {p : ℝ} (hp1 : 1 ≤ p) {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) :
    List.TFAE
      [ IsRoumieuDiffClosed M U ∧ IsBeurlingDiffClosed M U,
        IsDiffStable M,
        IsMandelbrojtDiffClosed M,
        IsRootSeqDiffClosed M,
        IsQuotDiffClosed M,
        IsQuotDiffBound M,
        HasQuotSeriesBound M p,
        HasQuotCountLogLower M,
        HasAssocQuadLower M,
        HasAssocIntegralBound M p,
        HasAssocLogAbsorb M ] := by
  have h5 : IsQuotDiffClosed M ↔ IsDiffStable M := (isDiffStable_iff_isQuotDiffClosed hM.pos).symm
  have h6 : IsQuotDiffBound M ↔ IsDiffStable M :=
    (isQuotDiffClosed_iff_isQuotDiffBound hM.pos).symm.trans h5
  have h8 : HasQuotCountLogLower M ↔ IsDiffStable M :=
    (isDiffStable_iff_hasQuotCountLogLower hM hp).symm
  tfae_have 1 ↔ 2 := ⟨fun h ↦ (spacedc_roumieu hM hU hUne).mp h.1,
    fun hdc ↦ ⟨(spacedc_roumieu hM hU hUne).mpr hdc, (spacedc_beurling hM hp hU hUne).mpr hdc⟩⟩
  tfae_have 3 ↔ 2 := (fourthcharprop hM hp).trans
    ((hasAssocQuadLower_iff_hasQuotCountLogLower hM hp).trans h8)
  tfae_have 4 ↔ 2 := ⟨isDiffStable_of_isRootSeqDiffClosed hM.pos,
    isRootSeqDiffClosed_of_isDiffStable_of_isLogConvexWeight hM⟩
  tfae_have 5 ↔ 2 := h5
  tfae_have 6 ↔ 2 := h6
  tfae_have 7 ↔ 2 := (firstcharprop_of_isLogConvexWeight hM hp1).2.2.1.symm.trans h6
  tfae_have 8 ↔ 2 := h8
  tfae_have 9 ↔ 2 := (hasAssocQuadLower_iff_hasQuotCountLogLower hM hp).trans h8
  tfae_have 10 ↔ 2 := (isDiffStable_iff_hasAssocIntegralBound hM hp hp1).symm
  tfae_have 11 ↔ 2 := (isDiffStable_iff_hasAssocLogAbsorb hM hp).symm
  tfae_finish

/-- Equivalence invariance in Theorem 3.6 (`maindcthm`, line 570): all 11 conditions `(i)`–`(xi)`
are preserved under `WeightEquiv M N` for proper log-convex `M, N`. -/
theorem maindcthm_congr_weightEquiv {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hpM : IsProperWeight M) (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    (hMN : WeightEquiv M N) {p : ℝ} (hp1 : 1 ≤ p) {d : ℕ} [NeZero d]
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ((IsRoumieuDiffClosed M U ∧ IsBeurlingDiffClosed M U) ↔
        (IsRoumieuDiffClosed N U ∧ IsBeurlingDiffClosed N U)) ∧
      (IsDiffStable M ↔ IsDiffStable N) ∧
      (IsMandelbrojtDiffClosed M ↔ IsMandelbrojtDiffClosed N) ∧
      (IsRootSeqDiffClosed M ↔ IsRootSeqDiffClosed N) ∧
      (IsQuotDiffClosed M ↔ IsQuotDiffClosed N) ∧
      (IsQuotDiffBound M ↔ IsQuotDiffBound N) ∧
      (HasQuotSeriesBound M p ↔ HasQuotSeriesBound N p) ∧
      (HasQuotCountLogLower M ↔ HasQuotCountLogLower N) ∧
      (HasAssocQuadLower M ↔ HasAssocQuadLower N) ∧
      (HasAssocIntegralBound M p ↔ HasAssocIntegralBound N p) ∧
      (HasAssocLogAbsorb M ↔ HasAssocLogAbsorb N) := by
  have hdc : IsDiffStable M ↔ IsDiffStable N :=
    hMN.isDiffStable_iff (fun j ↦ (hM.pos j).le) (fun j ↦ (hN.pos j).le)
  have tM := maindcthm hM hpM hp1 hU hUne
  have tN := maindcthm hN hpN hp1 hU hUne
  exact ⟨(tM.out 1 2).trans (hdc.trans (tN.out 2 1)),
    hdc,
    (tM.out 3 2).trans (hdc.trans (tN.out 2 3)),
    (tM.out 4 2).trans (hdc.trans (tN.out 2 4)),
    (tM.out 5 2).trans (hdc.trans (tN.out 2 5)),
    (tM.out 6 2).trans (hdc.trans (tN.out 2 6)),
    (tM.out 7 2).trans (hdc.trans (tN.out 2 7)),
    (tM.out 8 2).trans (hdc.trans (tN.out 2 8)),
    (tM.out 9 2).trans (hdc.trans (tN.out 2 9)),
    (tM.out 10 2).trans (hdc.trans (tN.out 2 10)),
    (tM.out 11 2).trans (hdc.trans (tN.out 2 11))⟩

/-- Joint non-vacuity witness for `maindcthm`: `facWeight (fun _ ↦ 1)` (`M_j = j!`) satisfies
all hypotheses of `maindcthm` and `(dc)` (along with all 11 TFAE conditions) on `U = univ`. -/
theorem maindcthm_nonvacuity_factorial :
    IsLogConvexWeight (facWeight fun _ ↦ (1 : ℝ)) ∧
      IsProperWeight (facWeight fun _ ↦ (1 : ℝ)) ∧
      IsDiffStable (facWeight fun _ ↦ (1 : ℝ)) ∧
      IsRoumieuDiffClosed (facWeight fun _ ↦ (1 : ℝ)) (Set.univ : Set (Fin 1 → ℝ)) ∧
      IsBeurlingDiffClosed (facWeight fun _ ↦ (1 : ℝ)) (Set.univ : Set (Fin 1 → ℝ)) ∧
      HasAssocIntegralBound (facWeight fun _ ↦ (1 : ℝ)) 1 ∧
      HasAssocLogAbsorb (facWeight fun _ ↦ (1 : ℝ)) := by
  have h1_ws : IsWeightSeq (fun _ : ℕ ↦ (1 : ℝ)) := ⟨rfl, monotone_const, fun _ _ ↦ by norm_num⟩
  have hlc : IsLogConvexWeight (facWeight fun _ ↦ (1 : ℝ)) :=
    (isWeightSeq_facWeight h1_ws).toIsLogConvexWeight
  have hp : IsProperWeight (facWeight fun _ ↦ (1 : ℝ)) := isProperWeight_facWeight h1_ws
  have hdc : IsDiffStable (facWeight fun _ ↦ (1 : ℝ)) :=
    (isDiffStable_facWeight_iff fun _ ↦ zero_le_one).mpr ⟨1, le_rfl, fun _ ↦ by norm_num⟩
  have hT := maindcthm (d := 1) hlc hp le_rfl isOpen_univ Set.univ_nonempty
  have h1 : IsRoumieuDiffClosed (facWeight fun _ ↦ (1 : ℝ)) (Set.univ : Set (Fin 1 → ℝ)) ∧
      IsBeurlingDiffClosed (facWeight fun _ ↦ (1 : ℝ)) (Set.univ : Set (Fin 1 → ℝ)) :=
    (hT.out 2 1).mp hdc
  exact ⟨hlc, hp, hdc, h1.1, h1.2, (hT.out 2 10).mp hdc, (hT.out 2 11).mp hdc⟩

/-- Joint non-vacuity witness for `maindcthm`: `qGevreySeq 2` (`M_j = 2^{j^2}`) satisfies all
hypotheses of `maindcthm` and `(dc)` (along with all 11 TFAE conditions) on `U = univ`. -/
theorem maindcthm_nonvacuity_qGevreySeq_two :
    IsLogConvexWeight (qGevreySeq 2) ∧
      IsProperWeight (qGevreySeq 2) ∧
      IsDiffStable (qGevreySeq 2) ∧
      IsRoumieuDiffClosed (qGevreySeq 2) (Set.univ : Set (Fin 1 → ℝ)) ∧
      IsBeurlingDiffClosed (qGevreySeq 2) (Set.univ : Set (Fin 1 → ℝ)) ∧
      HasAssocIntegralBound (qGevreySeq 2) 1 ∧
      HasAssocLogAbsorb (qGevreySeq 2) := by
  obtain ⟨hln, hdc, _, _⟩ := qGevreySeq_two_mgcharrem_witness
  obtain ⟨_, hlc, hp⟩ := (inLCClass_iff _).mp hln
  have hT := maindcthm (d := 1) hlc hp le_rfl isOpen_univ Set.univ_nonempty
  have h1 : IsRoumieuDiffClosed (qGevreySeq 2) (Set.univ : Set (Fin 1 → ℝ)) ∧
      IsBeurlingDiffClosed (qGevreySeq 2) (Set.univ : Set (Fin 1 → ℝ)) :=
    (hT.out 2 1).mp hdc
  exact ⟨hlc, hp, hdc, h1.1, h1.2, (hT.out 2 10).mp hdc, (hT.out 2 11).mp hdc⟩

/-- Negative joint non-vacuity witness for `maindcthm`: `M_j = 2^{j^3}` satisfies all hypotheses
of `maindcthm` (`IsLogConvexWeight` and `IsProperWeight`) while `(dc)` fails. -/
theorem maindcthm_nonvacuity_cube_exp_not_diffStable :
    IsLogConvexWeight (fun j : ℕ ↦ (2 : ℝ) ^ (j ^ 3)) ∧
      IsProperWeight (fun j : ℕ ↦ (2 : ℝ) ^ (j ^ 3)) ∧
      ¬ IsDiffStable (fun j : ℕ ↦ (2 : ℝ) ^ (j ^ 3)) := by
  let M : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j ^ 3)
  have hlc : IsLogConvexWeight M := by
    rw [isLogConvexWeight_iff]
    refine ⟨fun j ↦ by dsimp [M]; positivity, fun j hj ↦ ?_⟩
    dsimp [M]; rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    zify [hj]; nlinarith [sq_nonneg (j : ℤ)]
  have hp : IsProperWeight M := by
    rw [isProperWeight_iff]
    have hpow2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hpow2
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    refine h1.trans_eq ?_
    dsimp [M]
    rw [← Real.rpow_natCast (2 : ℝ) (k ^ 3), ← Real.rpow_mul (by norm_num),
      Nat.cast_pow, show (k : ℝ) ^ 3 * (k : ℝ)⁻¹ = (k : ℝ) ^ 2 by field_simp [hk0],
      ← Nat.cast_pow, Real.rpow_natCast]
  have hnot_dc : ¬ IsDiffStable M := by
    rintro ⟨D, hD1, hD⟩
    have hD0 : 0 < D := zero_lt_one.trans_le hD1
    have hbound : ∀ k : ℕ, (2 : ℝ) ^ (3 * k) ≤ D := by
      intro k
      have hk := hD k
      dsimp [M] at hk
      have hexp : (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
      rw [hexp, pow_add] at hk
      have hcancel : (2 : ℝ) ^ (3 * k ^ 2 + 3 * k + 1) ≤ D ^ (k + 1) :=
        le_of_mul_le_mul_left (hk.trans_eq (mul_comm _ _)) (by positivity)
      have hpow_le : ((2 : ℝ) ^ (3 * k)) ^ (k + 1) ≤ D ^ (k + 1) := by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ (by norm_num) (by nlinarith)).trans hcancel
      exact (pow_le_pow_iff_left₀ (by positivity) hD0.le (Nat.succ_ne_zero k)).mp hpow_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
    have h1 := hbound n
    have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  exact ⟨hlc, hp, hnot_dc⟩

end

end Papers.arxiv_2610_06868
