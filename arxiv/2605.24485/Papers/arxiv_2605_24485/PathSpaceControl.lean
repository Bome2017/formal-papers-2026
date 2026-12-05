/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2605_24485.CanonBrownian
public import Papers.arxiv_2605_24485.HJBAndVerification
public import Papers.arxiv_2605_24485.LowTempConcentration

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Path-Space Wiener Measure, Gibbs Variational Principle, and Process-Level Corollaries

Formalization of the canonical path-space Wiener measure `W_{t,x}` on
`C(Set.Icc t T, EuclideanSpace ℝ (Fin d))`, the exponentially reweighted trajectory law
`Q^*_{λ,t,x}`, the path-space Gibbs variational principle (`Remark \ref{path_space_remark}`),
the Doob marginal law (`Lemma \ref{kernel_lemma}`), and process-level corollaries
(`Corollaries \ref{conditional_cor}, \ref{exact_init}, \ref{terminal_process_concentration},
\ref{objective_exact_init}` and narrow-convergence `Lemma \ref{uniform_test}`) from Qin Li, Sixu
Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex optimization*
(`arXiv:2605.24485`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open BoundedContinuousFunction Filter InformationTheory MeasureTheory Metric ProbabilityTheory
open Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Private Gaussian Pushforward, Measurability, and Bind-Integral Helpers -/

section Helpers

variable {d : ℕ}

private lemma continuous_hLambdaClosed_space {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hsT : s ≤ T) : Continuous (hLambdaClosed f T β lam s) :=
  (hLambdaClosed_continuousOn_Iic hf hT hβ hlam).comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨Set.mem_Iic.2 hsT, Set.mem_univ y⟩

private lemma continuous_hLambda_space {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hs : s < T) : Continuous (hLambda f T β lam s) :=
  (continuous_hLambdaClosed_space hf hT hβ hlam hs.le).congr fun y ↦ hLambdaClosed_eq_of_lt f hs y

private lemma measurable_affine_toLp (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) :=
  measurable_const.add
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.const_smul (√(2 * β)))

private lemma measurable_ofReal_diffHeatKernel_sub (β r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (diffHeatKernel β r (y - x))) :=
  ENNReal.measurable_ofReal.comp
    ((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
      (continuous_id.sub continuous_const)).measurable

private lemma pi_gaussianReal_eq_withDensity_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity fun w ↦ ∏ i : Fin d, gaussianPDF 0 v (w i) := by
  have hsf : ∀ _ : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    intro _; rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  rw [show (fun _ : Fin d ↦ gaussianReal 0 v) =
      fun _ ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 v) from
    funext fun _ ↦ gaussianReal_of_var_ne_zero 0 hv]
  exact @TauCeti.pi_withDensity (Fin d) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _
    (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v) hsf

private lemma prod_gaussianPDF_eq_ofReal {v : ℝ≥0} (hv : v ≠ 0) (w : Fin d → ℝ) :
    ∏ i : Fin d, gaussianPDF 0 v (w i) =
      ENNReal.ofReal ((2 * π * (v : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, w i ^ 2) / (2 * (v : ℝ)))) := by
  rw [show (∏ i : Fin d, gaussianPDF 0 v (w i)) =
        ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 v (w i)) by
      simp_rw [gaussianPDF]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 v (w i)).symm]
  congr 1
  have hterm : ∀ i : Fin d, gaussianPDFReal 0 v (w i) =
      (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(w i) ^ 2 / (2 * (v : ℝ))) := fun i ↦ by
    rw [gaussianPDFReal_def]; simp
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.inv_sqrt_pow_eq_rpow (by positivity : (0 : ℝ) ≤ 2 * π * (v : ℝ)) d]
  congr 2; rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Pushforward of `N(0, r I_d)` by `w ↦ x + √(2β) • toLp 2 w` is `diffHeatKernel β r (· - x)`. -/
private lemma gaussianPi_map_affine_eq_diffHeatKernel {β : ℝ} {r : ℝ≥0}
    (hβ : 0 < β) (hr : 0 < (r : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 r).map
        (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) =
      volume.withDensity fun y ↦ ENNReal.ofReal (diffHeatKernel β (r : ℝ) (y - x)) := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hsqrt_pos : 0 < √(2 * β) := Real.sqrt_pos.2 (by positivity)
  have hφ_meas := measurable_affine_toLp β x
  ext A hA
  rw [Measure.map_apply hφ_meas hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    pi_gaussianReal_eq_withDensity_of_ne_zero hr_ne, withDensity_apply _ (hφ_meas hA),
    ← lintegral_indicator (hφ_meas hA)]
  set F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    A.indicator (fun y ↦ ENNReal.ofReal (diffHeatKernel β (r : ℝ) (y - x)))
  have hrewrite : ∀ w : Fin d → ℝ,
      ((fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A).indicator
        (fun w ↦ ∏ i : Fin d, gaussianPDF 0 r (w i)) w =
      ENNReal.ofReal ((√(2 * β)) ^ d) * F (x + √(2 * β) • WithLp.toLp 2 w) := fun w ↦ by
    dsimp only [F]; by_cases hw : x + √(2 * β) • WithLp.toLp 2 w ∈ A
    · have hmem : w ∈ (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A := hw
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw, prod_gaussianPDF_eq_ofReal hr_ne w,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [add_sub_cancel_left, diffHeatKernel_apply, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
        mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 w) i‖ ^ 2) = ∑ i : Fin d, w i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have hpref : (√(2 * β)) ^ d * (4 * π * (β * (r : ℝ))) ^ (-(d : ℝ) / 2) =
          (2 * π * (r : ℝ)) ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
          show (4 * π * (β * (r : ℝ))) ^ (-(d : ℝ) / 2) =
            (2 * β) ^ (-(d : ℝ) / 2) * (2 * π * (r : ℝ)) ^ (-(d : ℝ) / 2) by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring,
          ← mul_assoc, ← Real.rpow_add (by positivity),
          show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      rw [hsum, show -(2 * β * ∑ i : Fin d, w i ^ 2) / (4 * (β * (r : ℝ))) =
        -(∑ i : Fin d, w i ^ 2) / (2 * (r : ℝ)) by field_simp [hβ.ne', hr.ne']; ring,
        ← mul_assoc, hpref]
    · have hnot : w ∉ (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A := hw
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw, mul_zero]
  have hFu : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ F (x + u) :=
    ((measurable_ofReal_diffHeatKernel_sub β (r : ℝ) x).indicator hA).comp
      (measurable_const.add measurable_id)
  have hFm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ F (x + √(2 * β) • z) :=
    hFu.comp (measurable_id.const_smul (√(2 * β)))
  have hFtoLp : Measurable fun w : Fin d → ℝ ↦ F (x + √(2 * β) • WithLp.toLp 2 w) :=
    hFm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hsmul_map : Measure.map (fun z : EuclideanSpace ℝ (Fin d) ↦ √(2 * β) • z) volume =
      ENNReal.ofReal ((√(2 * β) ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul _).measurable hs,
      Measure.addHaar_preimage_smul volume hsqrt_pos.ne' s, finrank_euclideanSpace_fin,
      smul_apply, smul_eq_mul, abs_of_pos (by positivity)]
  rw [lintegral_congr hrewrite, lintegral_const_mul _ hFtoLp,
    show ∫⁻ w : Fin d → ℝ, F (x + √(2 * β) • WithLp.toLp 2 w) ∂volume =
      ∫⁻ z : EuclideanSpace ℝ (Fin d), F (x + √(2 * β) • z) ∂volume from
      (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hFm,
    show ∫⁻ z : EuclideanSpace ℝ (Fin d), F (x + √(2 * β) • z) ∂volume =
      ENNReal.ofReal ((√(2 * β) ^ d)⁻¹) * ∫⁻ u : EuclideanSpace ℝ (Fin d), F (x + u) ∂volume by
      rw [← lintegral_map hFu (continuous_const_smul (√(2 * β))).measurable, hsmul_map,
        lintegral_smul_measure, smul_eq_mul],
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos hsqrt_pos d).ne', ENNReal.ofReal_one, one_mul,
    lintegral_add_left_eq_self F x]

private lemma hasLaw_canonBrownian_sub {r₁ r₂ : ℝ≥0} (h : r₁ ≤ r₂) :
    HasLaw (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦
        canonBrownian k r₂ ω - canonBrownian k r₁ ω)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (r₂ - r₁)) (canonWienerMeasure d) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  refine ⟨(Measurable.of_eval fun k ↦
    (measurable_canonBrownian k r₂).sub (measurable_canonBrownian k r₁)).aemeasurable, ?_⟩
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k ↦ ((measurable_canonBrownian k r₂).sub (measurable_canonBrownian k r₁)).aemeasurable)).1
      ((isIndepFilteredBrownian_canonBrownian d).iIndep_sub h)
  change Measure.map (fun ω k ↦ (canonBrownian k r₂ - canonBrownian k r₁) ω)
    (canonWienerMeasure d) = _
  rw [hpi]; congr 1; funext k
  exact (((isIndepFilteredBrownian_canonBrownian d).coord k).toIsPreBrownianReal.hasLaw_sub_of_le
    h).map_eq

private lemma indepFun_canonBrownian_increment {r₁ r₂ : ℝ≥0} (h : r₁ ≤ r₂) :
    IndepFun (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦ canonBrownian k r₁ ω)
      (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦ canonBrownian k r₂ ω - canonBrownian k r₁ ω)
      (canonWienerMeasure d) := by
  have h_adapt : Measurable[canonWienerFiltration d r₁]
      (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦ canonBrownian k r₁ ω) :=
    @Measurable.of_eval _ _ _ (canonWienerFiltration d r₁) _ _ fun k ↦
      ((isIndepFilteredBrownian_canonBrownian d).coord k).adapted r₁
  exact (indep_of_indep_of_le_right ((isIndepFilteredBrownian_canonBrownian d).indep_sub_past h)
    h_adapt.comap_le).symm

private lemma integral_bind_of_nonneg_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} [IsProbabilityMeasure m] {κ : α → Measure β}
    (hκ_meas : Measurable κ) (hκ_prob : ∀ a, IsProbabilityMeasure (κ a))
    {ψ : β → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ b, 0 ≤ ψ b) {M : ℝ} (hM0 : 0 ≤ M)
    (hψ_le : ∀ b, ψ b ≤ M) :
    Integrable (fun a ↦ ∫ b, ψ b ∂(κ a)) m ∧
      ∫ b, ψ b ∂(m.bind κ) = ∫ a, (∫ b, ψ b ∂(κ a)) ∂m := by
  have hψe : Measurable (fun b ↦ ENNReal.ofReal (ψ b)) := ENNReal.measurable_ofReal.comp hψ_meas
  have hle : ∀ a, ∫⁻ b, ENNReal.ofReal (ψ b) ∂(κ a) ≤ ENNReal.ofReal M := fun a ↦
    (lintegral_mono fun b ↦ ENNReal.ofReal_le_ofReal (hψ_le b)).trans_eq
      (by rw [lintegral_const, (hκ_prob a).measure_univ, mul_one])
  have h_eq : (fun a ↦ ∫ b, ψ b ∂(κ a)) = fun a ↦ (∫⁻ b, ENNReal.ofReal (ψ b) ∂(κ a)).toReal :=
    funext fun a ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ_nn) hψ_meas.aestronglyMeasurable
  have hint_m : Integrable (fun a ↦ (∫⁻ b, ENNReal.ofReal (ψ b) ∂(κ a)).toReal) m :=
    Integrable.of_bound
      ((Measure.measurable_lintegral hψe).comp hκ_meas).ennreal_toReal.aestronglyMeasurable M
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle a)).trans_eq
          (ENNReal.toReal_ofReal hM0))
  refine ⟨h_eq ▸ hint_m, ?_⟩
  rw [h_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ_nn) hψ_meas.aestronglyMeasurable,
    Measure.lintegral_bind hκ_meas.aemeasurable hψe.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hint_m.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle a))).symm

private lemma integral_bind_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} [IsProbabilityMeasure m] {κ : α → Measure β}
    (hκ_meas : Measurable κ) (hκ_prob : ∀ a, IsProbabilityMeasure (κ a))
    {φ : β → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ b, ‖φ b‖ ≤ M) :
    ∫ b, φ b ∂(m.bind κ) = ∫ a, (∫ b, φ b ∂(κ a)) ∂m := by
  have _ : IsProbabilityMeasure (m.bind κ) :=
    isProbabilityMeasure_bind hκ_meas.aemeasurable (ae_of_all _ hκ_prob)
  have _ : Nonempty α := nonempty_of_isProbabilityMeasure m
  have _ : Nonempty β := nonempty_of_isProbabilityMeasure (κ (Classical.arbitrary α))
  have hM0 : 0 ≤ M := (norm_nonneg (φ (Classical.arbitrary β))).trans (hφ_bd _)
  let φp : β → ℝ := fun b ↦ max (φ b) 0; let φm : β → ℝ := fun b ↦ max (-φ b) 0
  have hsplit : φ = fun b ↦ φp b - φm b := funext fun b ↦ by
    dsimp only [φp, φm]; rcases le_total 0 (φ b) with hb | hb
    · rw [max_eq_left hb, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hb, max_eq_left (by linarith), zero_sub, neg_neg]
  have hp_meas : Measurable φp := hφ_meas.max measurable_const
  have hm_meas : Measurable φm := hφ_meas.neg.max measurable_const
  have hp_le : ∀ b, φp b ≤ M := fun b ↦
    max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hφ_bd b)) hM0
  have hm_le : ∀ b, φm b ≤ M := fun b ↦
    max_le ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hφ_bd b)) hM0
  have hint_of : ∀ (ψ : β → ℝ), Measurable ψ → (∀ b, 0 ≤ ψ b) → (∀ b, ψ b ≤ M) →
      ∀ μ : Measure β, IsProbabilityMeasure μ → Integrable ψ μ := fun ψ hψ hnn hle μ _ ↦
    Integrable.of_bound hψ.aestronglyMeasurable M
      (ae_of_all _ fun b ↦ by rw [Real.norm_of_nonneg (hnn b)]; exact hle b)
  obtain ⟨hp_int_m, hp_eq⟩ := integral_bind_of_nonneg_bounded (m := m) hκ_meas hκ_prob hp_meas
    (fun _ ↦ le_max_right _ _) hM0 hp_le
  obtain ⟨hm_int_m, hm_eq⟩ := integral_bind_of_nonneg_bounded (m := m) hκ_meas hκ_prob hm_meas
    (fun _ ↦ le_max_right _ _) hM0 hm_le
  rw [hsplit, integral_sub (hint_of φp hp_meas (fun _ ↦ le_max_right _ _) hp_le _ inferInstance)
    (hint_of φm hm_meas (fun _ ↦ le_max_right _ _) hm_le _ inferInstance), hp_eq, hm_eq,
    ← integral_sub hp_int_m hm_int_m]
  exact integral_congr_ae (ae_of_all _ fun a ↦
    (integral_sub (hint_of φp hp_meas (fun _ ↦ le_max_right _ _) hp_le (κ a) (hκ_prob a))
      (hint_of φm hm_meas (fun _ ↦ le_max_right _ _) hm_le (κ a) (hκ_prob a))).symm)

end Helpers

/-! ### 2. Path-Space Wiener Measure `W_{t,x}` (`Remark \ref{path_space_remark}`) -/

section PathWiener

variable {d : ℕ}

/-- Driftless diffusion path map `ω ↦ (s ↦ x + √(2β) • B_{s - t}(ω))` into
`C(Set.Icc t T, EuclideanSpace ℝ (Fin d))`. -/
def wienerPathMap (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ω : CanonWienerSpace d) : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s ↦ x + √(2 * β) •
      WithLp.toLp 2 (fun k : Fin d ↦ canonBrownian k ⟨s.1 - t, sub_nonneg.2 s.2.1⟩ ω),
    continuous_const.add (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦ (continuous_canonBrownian k ω).comp
        (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _))).const_smul
      (√(2 * β)))⟩

/-- Pointwise evaluation of `wienerPathMap`. -/
@[simp]
theorem wienerPathMap_apply (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ω : CanonWienerSpace d) (s : Set.Icc t T) :
    wienerPathMap T β t x ω s =
      x + √(2 * β) •
        WithLp.toLp 2 (fun k : Fin d ↦ canonBrownian k ⟨s.1 - t, sub_nonneg.2 s.2.1⟩ ω) := by
  delta wienerPathMap; rfl

private lemma measurable_uncurry_wienerPathMap (T β t : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × CanonWienerSpace d ↦
      wienerPathMap T β t p.1 p.2) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × CanonWienerSpace d ↦
      fun k : Fin d ↦ canonBrownian k ⟨s.1 - t, sub_nonneg.2 s.2.1⟩ p.2) :=
    Measurable.of_eval fun k ↦ (measurable_canonBrownian k _).comp measurable_snd
  exact measurable_fst.add
    (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp h1).const_smul (√(2 * β)))

/-- Measurability of `wienerPathMap T β t x` into the Borel σ-algebra on
`C(Set.Icc t T, EuclideanSpace ℝ (Fin d))`. -/
theorem measurable_wienerPathMap (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (wienerPathMap T β t x) :=
  (measurable_uncurry_wienerPathMap T β t).comp (measurable_const.prodMk measurable_id)

/-- Canonical path-space Wiener measure `W_{t,x}` on `C(Set.Icc t T, EuclideanSpace ℝ (Fin d))`. -/
def pathWienerMeasure (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) :=
  (canonWienerMeasure d).map (wienerPathMap T β t x)

/-- Defining equation for `pathWienerMeasure`. -/
theorem pathWienerMeasure_def (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pathWienerMeasure T β t x = (canonWienerMeasure d).map (wienerPathMap T β t x) := by
  delta pathWienerMeasure; rfl

/-- `pathWienerMeasure T β t x` is a probability measure. -/
theorem isProbabilityMeasure_pathWienerMeasure (T β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (pathWienerMeasure T β t x) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  rw [pathWienerMeasure_def]; infer_instance

/-- Coordinate evaluation `γ ↦ γ s` on the continuous trajectory space. -/
def evalPath {t T : ℝ} (s : Set.Icc t T) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := γ s

/-- Pointwise evaluation of `evalPath`. -/
@[simp] theorem evalPath_apply {t T : ℝ} (s : Set.Icc t T)
    (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) : evalPath s γ = γ s := by delta evalPath; rfl

/-- Continuity of `evalPath s`. -/
theorem continuous_evalPath {t T : ℝ} (s : Set.Icc t T) :
    Continuous (evalPath (d := d) (t := t) (T := T) s) :=
  (continuous_eval_const s).congr fun γ ↦ (evalPath_apply s γ).symm

/-- Measurability of `evalPath s`. -/
theorem measurable_evalPath {t T : ℝ} (s : Set.Icc t T) :
    Measurable (evalPath (d := d) (t := t) (T := T) s) := (continuous_evalPath s).measurable

/-- Terminal evaluation `γ ↦ γ T` on `C(Set.Icc t T, EuclideanSpace ℝ (Fin d))`. -/
def evalTerminal {t T : ℝ} (htT : t ≤ T) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := evalPath ⟨T, htT, le_rfl⟩ γ

/-- Pointwise evaluation of `evalTerminal`. -/
@[simp] theorem evalTerminal_apply {t T : ℝ} (htT : t ≤ T)
    (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    evalTerminal htT γ = γ ⟨T, htT, le_rfl⟩ := by delta evalTerminal evalPath; rfl

/-- Continuity of `evalTerminal htT`. -/
theorem continuous_evalTerminal {t T : ℝ} (htT : t ≤ T) :
    Continuous (evalTerminal (d := d) htT) :=
  (continuous_evalPath ⟨T, htT, le_rfl⟩).congr fun γ ↦ (evalTerminal_apply htT γ).symm

/-- Measurability of `evalTerminal htT`. -/
theorem measurable_evalTerminal {t T : ℝ} (htT : t ≤ T) :
    Measurable (evalTerminal (d := d) htT) := (continuous_evalTerminal htT).measurable

/-- Marginal law of `evalPath s` under `pathWienerMeasure T β t x`: for `0 < β` and `t < s.1`,
the pushforward is `diffHeatKernel β (s.1 - t) (y - x) dy`. -/
theorem map_evalPath_pathWienerMeasure {T β t : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d))
    (s : Set.Icc t T) (hts : t < s.1) :
    (pathWienerMeasure T β t x).map (evalPath s) =
      volume.withDensity fun y ↦ ENNReal.ofReal (diffHeatKernel β (s.1 - t) (y - x)) := by
  let r : ℝ≥0 := ⟨s.1 - t, sub_nonneg.2 s.2.1⟩
  have hlaw : HasLaw (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦ canonBrownian k r ω)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 r) (canonWienerMeasure d) := by
    simpa using hasLaw_canonBrownian_sub (d := d) (r₁ := 0) (r₂ := r) zero_le
  have hcomp : evalPath s ∘ wienerPathMap T β t x =
      (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ∘
        (fun ω : CanonWienerSpace d ↦ fun k : Fin d ↦ canonBrownian k r ω) := by
    ext ω k; simp [r]
  rw [pathWienerMeasure_def,
    Measure.map_map (measurable_evalPath s) (measurable_wienerPathMap T β t x), hcomp,
    ← Measure.map_map (measurable_affine_toLp β x)
      (Measurable.of_eval fun k ↦ measurable_canonBrownian k r), hlaw.map_eq]
  exact gaussianPi_map_affine_eq_diffHeatKernel hβ (r := r) (sub_pos.2 hts) x

/-- Terminal marginal law of `evalTerminal ht.le` under `pathWienerMeasure T β t x`. -/
theorem map_evalTerminal_pathWienerMeasure {T β t : ℝ} (hβ : 0 < β) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (pathWienerMeasure T β t x).map (evalTerminal ht.le) =
      volume.withDensity fun y ↦ ENNReal.ofReal (diffHeatKernel β (T - t) (y - x)) := by
  rw [show evalTerminal (d := d) ht.le = evalPath ⟨T, ht.le, le_rfl⟩ from funext fun _ ↦ by simp]
  exact map_evalPath_pathWienerMeasure hβ x ⟨T, ht.le, le_rfl⟩ ht

/-- Integrability of `γ ↦ exp (-α_λ f(γ(T)))` under `pathWienerMeasure T β t x`. -/
theorem integrable_exp_neg_invTemp_f_pathWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun γ ↦ Real.exp (-invTemp T β lam * f (evalTerminal htT γ)))
      (pathWienerMeasure T β t x) := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  refine Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul
    (hf.contDiff.continuous.comp (continuous_evalTerminal htT)))).aestronglyMeasurable
    (Real.exp (-invTemp T β lam * minVal f)) (ae_of_all _ fun γ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by nlinarith [hf.minVal_le (evalTerminal htT γ)])

/-- Path-space Feynman–Kac expectation identity:
`E_{W_{t,x}}[exp (-α_λ f(X_T))] = M_λ h_λ(t, x)`. -/
theorem integral_exp_neg_invTemp_f_pathWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ γ, Real.exp (-invTemp T β lam * f (evalTerminal ht.le γ)) ∂(pathWienerMeasure T β t x) =
      partitionFunc f T β lam * hLambda f T β lam t x := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hcont_g : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-invTemp T β lam * f y))
    :=
    Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)
  rw [← integral_map (measurable_evalTerminal ht.le).aemeasurable hcont_g.aestronglyMeasurable,
    map_evalTerminal_pathWienerMeasure hβ ht x,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_diffHeatKernel_sub β (T - t) x)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hLambda_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (diffHeatKernel_pos hβ hsub _).le, smul_eq_mul,
    ← neg_sub x y, diffHeatKernel_neg, gibbsDensity_def]
  field_simp [(partitionFunc_pos hf hT hβ hlam).ne']

/-- Value function expressed as the exponential tilt log-partition function under `W_{t,x}`:
`V_λ(t, x) = -(2λβ/T) log E_{W_{t,x}}[exp (-α_λ f(X_T))]`. -/
theorem valueFun_eq_neg_log_integral_pathWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    valueFun f T β lam t x =
      -(2 * lam * β / T) *
        Real.log (∫ γ, Real.exp (-invTemp T β lam * f (evalTerminal ht.le γ))
          ∂(pathWienerMeasure T β t x)) := by
  rw [integral_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht x,
    Real.log_mul (partitionFunc_pos hf hT hβ hlam).ne' (hLambda_pos hf hT hβ hlam ht x).ne',
    valueFun_def, phiLambda_def]; ring

end PathWiener

/-! ### 3. Exponentially Reweighted Path Law `Q^*_{λ,t,x}` & Gibbs Variational Principle -/

section PathGibbsVariational

variable {d : ℕ}

/-- Radon–Nikodym density of `Q^*_{λ,t,x}` w.r.t. `W_{t,x}` (`Remark \ref{path_space_remark}`). -/
def optPathDensity (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.exp (-invTemp T β lam * f (evalTerminal htT γ)) /
    ∫ γ', Real.exp (-invTemp T β lam * f (evalTerminal htT γ')) ∂(pathWienerMeasure T β t x)

/-- Defining equation for `optPathDensity`. -/
theorem optPathDensity_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    optPathDensity f T β lam t htT x γ = Real.exp (-invTemp T β lam * f (evalTerminal htT γ)) /
      ∫ γ', Real.exp (-invTemp T β lam * f (evalTerminal htT γ'))
        ∂(pathWienerMeasure T β t x) := by delta optPathDensity; rfl

private lemma measurable_ofReal_optPathDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam t : ℝ) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (optPathDensity f T β lam t htT x γ)) := by
  rw [show (fun γ ↦ ENNReal.ofReal (optPathDensity f T β lam t htT x γ)) =
      fun γ ↦ ENNReal.ofReal (Real.exp (-invTemp T β lam * f (evalTerminal htT γ)) /
        ∫ γ', Real.exp (-invTemp T β lam * f (evalTerminal htT γ')) ∂(pathWienerMeasure T β t x))
      from funext fun γ ↦ congrArg ENNReal.ofReal (optPathDensity_def f T β lam t htT x γ)]
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    (continuous_const.mul (hf.contDiff.continuous.comp (continuous_evalTerminal htT)))).div_const
    _).measurable

/-- Closed-form expression for `optPathDensity` in terms of `M_λ h_λ(t, x)`. -/
theorem optPathDensity_eq_exp_div_mul_hLambda {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    optPathDensity f T β lam t ht.le x γ =
      Real.exp (-invTemp T β lam * f (evalTerminal ht.le γ)) /
        (partitionFunc f T β lam * hLambda f T β lam t x) := by
  rw [optPathDensity_def, integral_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht x]

/-- Positivity of `optPathDensity`. -/
theorem optPathDensity_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) (γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    0 < optPathDensity f T β lam t ht.le x γ := by
  rw [optPathDensity_eq_exp_div_mul_hLambda hf hT hβ hlam ht x γ]
  exact div_pos (Real.exp_pos _)
    (mul_pos (partitionFunc_pos hf hT hβ hlam) (hLambda_pos hf hT hβ hlam ht x))

/-- Exponentially reweighted trajectory law `Q^*_{λ,t,x}` (`Remark \ref{path_space_remark}`). -/
def optPathLaw (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) :=
  (pathWienerMeasure T β t x).withDensity fun γ ↦
    ENNReal.ofReal (optPathDensity f T β lam t htT x γ)

/-- Defining equation for `optPathLaw`. -/
theorem optPathLaw_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optPathLaw f T β lam t htT x = (pathWienerMeasure T β t x).withDensity fun γ ↦
      ENNReal.ofReal (optPathDensity f T β lam t htT x γ) := by delta optPathLaw; rfl

/-- `optPathLaw` coincides with Mathlib's exponential tilt `Measure.tilted` of `W_{t,x}`. -/
theorem optPathLaw_eq_tilted (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optPathLaw f T β lam t htT x =
      (pathWienerMeasure T β t x).tilted (fun γ ↦ -invTemp T β lam * f (evalTerminal htT γ)) := by
  rw [optPathLaw_def, Measure.tilted]; rfl

/-- `optPathLaw f T β lam t htT x` is a probability measure. -/
theorem isProbabilityMeasure_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (optPathLaw f T β lam t htT x) := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x; rw [optPathLaw_eq_tilted]
  exact isProbabilityMeasure_tilted
    (integrable_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam htT x)

/-- Radon–Nikodym derivative of `Q^*_{λ,t,x}` w.r.t. `W_{t,x}`. -/
theorem rnDeriv_optPathLaw_ae {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam t : ℝ) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    (optPathLaw f T β lam t htT x).rnDeriv (pathWienerMeasure T β t x) =ᵐ[pathWienerMeasure T β t x]
      fun γ ↦ ENNReal.ofReal (optPathDensity f T β lam t htT x γ) := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x; rw [optPathLaw_def]
  exact Measure.rnDeriv_withDensity (pathWienerMeasure T β t x)
    (measurable_ofReal_optPathDensity hf T β lam t htT x)

/-- Path-space Gibbs free energy `E_Q[f(X_T)] + (2λβ / T) KL(Q ‖ W_{t,x})`. -/
def pathFreeEnergy (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) (Q : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ γ, f (evalTerminal htT γ) ∂Q) +
    (2 * lam * β / T) * (InformationTheory.klDiv Q (pathWienerMeasure T β t x)).toReal

/-- Defining equation for `pathFreeEnergy`. -/
theorem pathFreeEnergy_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) (Q : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d))) :
    pathFreeEnergy f T β lam t htT x Q = (∫ γ, f (evalTerminal htT γ) ∂Q) +
      (2 * lam * β / T) * (InformationTheory.klDiv Q (pathWienerMeasure T β t x)).toReal := by
  delta pathFreeEnergy; rfl

/-- Exact relative-entropy decomposition of the path-space free energy:
`E_Q[f(X_T)] + (2λβ / T) KL(Q ‖ W_{t,x}) = V_λ(t, x) + (2λβ / T) KL(Q ‖ Q^*_{λ,t,x})`. -/
theorem pathFreeEnergy_eq_valueFun_add_klDiv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d))
    {Q : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv Q (pathWienerMeasure T β t x) ≠ ⊤)
    (hfQ : Integrable (fun γ ↦ f (evalTerminal ht.le γ)) Q) :
    pathFreeEnergy f T β lam t ht.le x Q = valueFun f T β lam t x +
      (2 * lam * β / T) * (InformationTheory.klDiv Q (optPathLaw f T β lam t ht.le x)).toReal := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x
  have _ := isProbabilityMeasure_optPathLaw hf hT hβ hlam ht.le x
  obtain ⟨hQ_ac, hQ_llr⟩ := InformationTheory.klDiv_ne_top_iff.1 hkl
  let g : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun γ ↦ -invTemp T β lam * f (evalTerminal ht.le γ)
  have hg_intW := integrable_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht.le x
  have hQ_ac_opt : Q ≪ optPathLaw f T β lam t ht.le x := by
    rw [optPathLaw_eq_tilted]; exact hQ_ac.trans (absolutelyContinuous_tilted hg_intW)
  have hint_llr : ∫ γ, llr Q (optPathLaw f T β lam t ht.le x) γ ∂Q =
      ∫ γ, llr Q (pathWienerMeasure T β t x) γ ∂Q - ∫ γ, g γ ∂Q +
        Real.log (∫ γ, Real.exp (g γ) ∂(pathWienerMeasure T β t x)) := by
    rw [optPathLaw_eq_tilted]
    exact integral_llr_tilted_right hQ_ac (hfQ.const_mul (-invTemp T β lam)) hg_intW hQ_llr
  rw [pathFreeEnergy_def, InformationTheory.toReal_klDiv_of_measure_eq hQ_ac (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hQ_ac_opt (by simp), hint_llr,
    show ∫ γ, g γ ∂Q = -invTemp T β lam * ∫ γ, f (evalTerminal ht.le γ) ∂Q from
      integral_const_mul (-invTemp T β lam) _,
    valueFun_eq_neg_log_integral_pathWienerMeasure hf hT hβ hlam ht x]
  simp only [g, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']; ring

/-- Path-space Gibbs variational lower bound:
`V_λ(t, x) ≤ E_Q[f(X_T)] + (2λβ / T) KL(Q ‖ W_{t,x})`. -/
theorem valueFun_le_pathFreeEnergy {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d))
    {Q : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv Q (pathWienerMeasure T β t x) ≠ ⊤)
    (hfQ : Integrable (fun γ ↦ f (evalTerminal ht.le γ)) Q) :
    valueFun f T β lam t x ≤ pathFreeEnergy f T β lam t ht.le x Q := by
  rw [pathFreeEnergy_eq_valueFun_add_klDiv hf hT hβ hlam ht x hkl hfQ]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam * β / T)
    (ENNReal.toReal_nonneg (a := InformationTheory.klDiv Q (optPathLaw f T β lam t ht.le x)))]

/-- Terminal objective `γ ↦ f(γ(T))` is integrable under the optimal path law `Q^*_{λ,t,x}`. -/
theorem integrable_evalTerminal_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun γ ↦ f (evalTerminal ht.le γ)) (optPathLaw f T β lam t ht.le x) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  rw [optPathLaw_eq_tilted,
    integrable_tilted_iff (integrable_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht.le x)]
  simp_rw [smul_eq_mul]
  have hcont_y : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-invTemp T β lam * f y) * f y) :=
    (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).mul
      hf.contDiff.continuous
  rw [show (fun γ : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) ↦
      Real.exp (-invTemp T β lam * f (evalTerminal ht.le γ)) * f (evalTerminal ht.le γ)) =
      (fun y ↦ Real.exp (-invTemp T β lam * f y) * f y) ∘ evalTerminal ht.le from rfl,
    ← integrable_map_measure hcont_y.aestronglyMeasurable
      (measurable_evalTerminal ht.le).aemeasurable,
    map_evalTerminal_pathWienerMeasure hβ ht x, integrable_withDensity_iff_integrable_smul₀'
      (measurable_ofReal_diffHeatKernel_sub β (T - t) x).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((hf.integrable_abs_mul_exp (invTemp_pos hT hβ hlam)).const_mul
    ((4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2))).mono'
    (((measurable_ofReal_diffHeatKernel_sub β (T - t) x).ennreal_toReal.smul
      hcont_y.measurable).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [ENNReal.toReal_ofReal (diffHeatKernel_pos hβ hsub _).le, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hsub _), abs_of_pos (Real.exp_pos _),
    mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub (y - x)) (by positivity)

/-- `Q^*_{λ,t,x}` has finite KL divergence relative to `W_{t,x}`. -/
theorem klDiv_optPathLaw_ne_top {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (optPathLaw f T β lam t ht.le x) (pathWienerMeasure T β t x) ≠ ⊤ := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x
  have _ := isProbabilityMeasure_optPathLaw hf hT hβ hlam ht.le x
  rw [InformationTheory.klDiv_ne_top_iff, optPathLaw_eq_tilted]
  refine ⟨tilted_absolutelyContinuous _ _, ?_⟩
  let g : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun γ ↦ -invTemp T β lam * f (evalTerminal ht.le γ)
  rw [llr_def, integrable_congr ((tilted_absolutelyContinuous _ _).ae_le
    (log_rnDeriv_tilted_left_self (f := g)
      (integrable_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht.le x)))]
  have hf_opt : Integrable (fun γ ↦ f (evalTerminal ht.le γ))
      ((pathWienerMeasure T β t x).tilted g) := by
    rw [← optPathLaw_eq_tilted]; exact integrable_evalTerminal_optPathLaw hf hT hβ hlam ht x
  exact (hf_opt.const_mul (-invTemp T β lam)).sub (integrable_const _)

/-- `Q^*_{λ,t,x}` achieves `V_λ(t, x)` in the path-space Gibbs variational principle. -/
theorem pathFreeEnergy_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    pathFreeEnergy f T β lam t ht.le x (optPathLaw f T β lam t ht.le x) =
      valueFun f T β lam t x := by
  have _ := isProbabilityMeasure_optPathLaw hf hT hβ hlam ht.le x
  rw [pathFreeEnergy_eq_valueFun_add_klDiv hf hT hβ hlam ht x
    (klDiv_optPathLaw_ne_top hf hT hβ hlam ht x)
    (integrable_evalTerminal_optPathLaw hf hT hβ hlam ht x),
    InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero]

/-- Strict uniqueness of the path-space variational minimizer `Q^*_{λ,t,x}`
(`Remark \ref{path_space_remark}`). -/
theorem pathFreeEnergy_eq_valueFun_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d))
    {Q : Measure C(Set.Icc t T, EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv Q (pathWienerMeasure T β t x) ≠ ⊤)
    (hfQ : Integrable (fun γ ↦ f (evalTerminal ht.le γ)) Q) :
    pathFreeEnergy f T β lam t ht.le x Q = valueFun f T β lam t x ↔
      Q = optPathLaw f T β lam t ht.le x := by
  have _ := isProbabilityMeasure_pathWienerMeasure T β t x
  have _ := isProbabilityMeasure_optPathLaw hf hT hβ hlam ht.le x
  obtain ⟨hQ_ac, hQ_llr⟩ := InformationTheory.klDiv_ne_top_iff.1 hkl
  have hg_intW := integrable_exp_neg_invTemp_f_pathWienerMeasure hf hT hβ hlam ht.le x
  have hQ_ac_opt : Q ≪ optPathLaw f T β lam t ht.le x := by
    rw [optPathLaw_eq_tilted]; exact hQ_ac.trans (absolutelyContinuous_tilted hg_intW)
  have hkl_opt_ne_top : InformationTheory.klDiv Q (optPathLaw f T β lam t ht.le x) ≠ ⊤ := by
    rw [InformationTheory.klDiv_ne_top_iff]; refine ⟨hQ_ac_opt, ?_⟩
    rw [optPathLaw_eq_tilted]
    exact integrable_llr_tilted_right hQ_ac (hfQ.const_mul (-invTemp T β lam)) hQ_llr hg_intW
  rw [pathFreeEnergy_eq_valueFun_add_klDiv hf hT hβ hlam ht x hkl hfQ, add_eq_left, mul_eq_zero]
  have hcoef : (2 * lam * β / T) ≠ 0 := by positivity
  simp only [hcoef, false_or, ENNReal.toReal_eq_zero_iff, hkl_opt_ne_top, or_false,
    InformationTheory.klDiv_eq_zero_iff]

/-- Exact infimum representation of `V_λ(t, x)` over finite-entropy probability measures on
`C(Set.Icc t T, EuclideanSpace ℝ (Fin d))` (`Remark \ref{path_space_remark}`). -/
theorem valueFun_eq_iInf_pathFreeEnergy {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    valueFun f T β lam t x =
      ⨅ Q : { Q : ProbabilityMeasure C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) //
          InformationTheory.klDiv (Q : Measure _) (pathWienerMeasure T β t x) ≠ ⊤ ∧
          Integrable (fun γ ↦ f (evalTerminal ht.le γ)) (Q : Measure _) },
        pathFreeEnergy f T β lam t ht.le x (Q.1 : Measure _) := by
  let Adm := { Q : ProbabilityMeasure C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) //
      InformationTheory.klDiv (Q : Measure _) (pathWienerMeasure T β t x) ≠ ⊤ ∧
      Integrable (fun γ ↦ f (evalTerminal ht.le γ)) (Q : Measure _) }
  let Qstar : Adm :=
    ⟨⟨optPathLaw f T β lam t ht.le x, isProbabilityMeasure_optPathLaw hf hT hβ hlam ht.le x⟩,
      klDiv_optPathLaw_ne_top hf hT hβ hlam ht x,
      integrable_evalTerminal_optPathLaw hf hT hβ hlam ht x⟩
  have _ : Nonempty Adm := ⟨Qstar⟩
  have hlb : ∀ Q : Adm, valueFun f T β lam t x ≤
    pathFreeEnergy f T β lam t ht.le x (Q.1 : Measure _) :=
    fun Q ↦ valueFun_le_pathFreeEnergy hf hT hβ hlam ht x Q.2.1 Q.2.2
  refine le_antisymm (le_ciInf hlb) ?_
  calc _ ≤ pathFreeEnergy f T β lam t ht.le x (Qstar.1 : Measure _) :=
        ciInf_le ⟨valueFun f T β lam t x, Set.forall_mem_range.2 hlb⟩ Qstar
    _ = valueFun f T β lam t x := pathFreeEnergy_optPathLaw hf hT hβ hlam ht x

end PathGibbsVariational

/-! ### 4. Process-Level Marginals and Corollaries -/

section ProcessCorollaries

variable {d : ℕ}

/-- Initial marginal law of `Q^*_{λ,t,x}` at `s = t` is the Dirac mass `δ_x`. -/
theorem map_evalPath_optPathLaw_left {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    (optPathLaw f T β lam t htT x).map (evalPath ⟨t, le_rfl, htT⟩) = Measure.dirac x := by
  have _ := isProbabilityMeasure_optPathLaw hf hT hβ hlam htT x
  have _ := isProbabilityMeasure_canonWienerMeasure d
  have h_ae : ∀ᵐ γ ∂(optPathLaw f T β lam t htT x), evalPath ⟨t, le_rfl, htT⟩ γ = x := by
    have hW : ∀ᵐ γ ∂(pathWienerMeasure T β t x), evalPath ⟨t, le_rfl, htT⟩ γ = x := by
      rw [pathWienerMeasure_def, ae_map_iff (measurable_wienerPathMap T β t x).aemeasurable
        (measurableSet_eq_fun (measurable_evalPath _) measurable_const)]
      refine ae_of_all _ fun ω ↦ ?_
      have hcb : ∀ k : Fin d, canonBrownian k ⟨t - t, sub_nonneg.2 le_rfl⟩ ω = 0 := fun k ↦ by
        exact (show (⟨t - t, sub_nonneg.2 le_rfl⟩ : ℝ≥0) = 0 from by ext; simp) ▸
          canonBrownian_zero k ω
      simp only [evalPath_apply, wienerPathMap_apply, hcb]
      have hz : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by ext k; simp
      rw [hz, smul_zero, add_zero]
    rw [optPathLaw_eq_tilted]
    exact (tilted_absolutelyContinuous _ _).ae_le hW
  rw [Measure.map_congr h_ae, Measure.map_const, measure_univ, one_smul]

/-- Terminal marginal law of `Q^*_{λ,t,x}` equals the conditional terminal Gibbs law `η_{λ,t,x}`. -/
theorem map_evalTerminal_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    (optPathLaw f T β lam t ht.le x).map (evalTerminal ht.le) = doobMeasure f T β lam t x T := by
  have hsub : 0 < T - t := sub_pos.2 ht
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (Real.exp (-invTemp T β lam * f y) / (partitionFunc f T β lam * hLambda f T β lam t x))
  have hψ_meas : Measurable ψ := ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    (continuous_const.mul hf.contDiff.continuous)).div_const _).measurable
  ext A hA
  rw [Measure.map_apply (measurable_evalTerminal ht.le) hA, optPathLaw_def,
    withDensity_apply _ ((measurable_evalTerminal ht.le) hA),
    ← lintegral_indicator ((measurable_evalTerminal ht.le) hA)]
  have h_ind : ∀ γ, (evalTerminal ht.le ⁻¹' A).indicator
      (fun γ ↦ ENNReal.ofReal (optPathDensity f T β lam t ht.le x γ)) γ =
      A.indicator ψ (evalTerminal ht.le γ) := fun γ ↦ by
    by_cases hγ : evalTerminal ht.le γ ∈ A
    · have hγ' : γ ∈ evalTerminal ht.le ⁻¹' A := hγ
      rw [Set.indicator_of_mem hγ', Set.indicator_of_mem hγ,
        optPathDensity_eq_exp_div_mul_hLambda hf hT hβ hlam ht x γ]
    · have hγ' : γ ∉ evalTerminal ht.le ⁻¹' A := hγ
      rw [Set.indicator_of_notMem hγ', Set.indicator_of_notMem hγ]
  rw [lintegral_congr h_ind, ← lintegral_map (hψ_meas.indicator hA) (measurable_evalTerminal ht.le),
    map_evalTerminal_pathWienerMeasure hβ ht x, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_ofReal_diffHeatKernel_sub β (T - t) x) (hψ_meas.indicator hA),
    doobMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun y ↦ ?_; simp only [Pi.mul_apply]; by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← ENNReal.ofReal_mul (diffHeatKernel_pos hβ hsub _).le]
    congr 1; rw [doobKernel_def, hLambdaClosed_T, gibbsDensity_def]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

private lemma lintegral_gaussianPi_exp_div {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t s : ℝ} {r : ℝ≥0}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) (hsT : s < T)
    (hr : (r : ℝ) = T - s) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (Real.exp (-invTemp T β lam *
        f (y + √(2 * β) • WithLp.toLp 2 v)) / (partitionFunc f T β lam * hLambda f T β lam t x))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 r) =
      ENNReal.ofReal (hLambda f T β lam s y / hLambda f T β lam t x) := by
  have hTs_sub : 0 < T - s := sub_pos.2 hsT
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (Real.exp (-invTemp T β lam * f z) / (partitionFunc f T β lam * hLambda f T β lam t x))
  have hψ_meas : Measurable ψ := ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    (continuous_const.mul hf.contDiff.continuous)).div_const _).measurable
  rw [← lintegral_map hψ_meas (measurable_affine_toLp β y),
    gaussianPi_map_affine_eq_diffHeatKernel hβ (hr.symm ▸ hTs_sub) y, hr,
    lintegral_withDensity_eq_lintegral_mul volume
      (measurable_ofReal_diffHeatKernel_sub β (T - s) y) hψ_meas]
  simp only [Pi.mul_apply]
  have hcomb : ∀ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (diffHeatKernel β (T - s) (z - y)) * ψ z = ENNReal.ofReal
        (diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z / hLambda f T β lam t x) :=
    fun z ↦ by
    dsimp only [ψ]; rw [← ENNReal.ofReal_mul (diffHeatKernel_pos hβ hTs_sub _).le]
    congr 1; rw [← neg_sub y z, diffHeatKernel_neg, gibbsDensity_def]
    field_simp [(partitionFunc_pos hf hT hβ hlam).ne', (hLambda_pos hf hT hβ hlam ht x).ne']
  rw [lintegral_congr hcomb]
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β (T - s) (y -
        z) * gibbsDensity f T β lam z / hLambda f T β lam t x) volume := by
    have hcont_z : Continuous fun z ↦ diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z :=
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - s)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        ((Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _)
    refine (((integrable_gibbsDensity hf hT hβ hlam).const_mul
      ((4 * π * (β * (T - s))) ^ (-(d : ℝ) / 2))).mono' hcont_z.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)).div_const _
    rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hTs_sub _).le
      (gibbsDensity_pos hf hT hβ hlam z).le)]
    exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hTs_sub (y - z))
      (gibbsDensity_pos hf hT hβ hlam z).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun z ↦
    div_nonneg (mul_nonneg (diffHeatKernel_pos hβ hTs_sub _).le
      (gibbsDensity_pos hf hT hβ hlam z).le) (hLambda_pos hf hT hβ hlam ht x).le),
    integral_div, ← hLambda_eq_integral]

/-- **Lemma 2.2 (Process-level Doob marginal law, `Lemma \ref{kernel_lemma}`).**
For `s : Set.Icc t T` with `t < s.1`, the time-`s` marginal of `Q^*_{λ,t,x}` is
`doobMeasure f T β lam t x s.1`. -/
theorem map_evalPath_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) (s : Set.Icc t T) (hts : t < s.1) :
    (optPathLaw f T β lam t ht.le x).map (evalPath s) = doobMeasure f T β lam t x s.1 := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  rcases eq_or_lt_of_le s.2.2 with hsT | hs_lt_T
  · rw [show s = ⟨T, ht.le, le_rfl⟩ from Subtype.ext hsT,
      show evalPath (d := d) ⟨T, ht.le, le_rfl⟩ = evalTerminal ht.le from funext fun _ ↦ by simp]
    exact map_evalTerminal_optPathLaw hf hT hβ hlam ht x
  have hs_sub : 0 < s.1 - t := sub_pos.2 hts
  let r₁ : ℝ≥0 := ⟨s.1 - t, sub_nonneg.2 s.2.1⟩; let r₂ : ℝ≥0 := ⟨T - t, sub_nonneg.2 ht.le⟩
  have hr₁_le : r₁ ≤ r₂ := by rw [← NNReal.coe_le_coe]; change s.1 - t ≤ T - t; linarith [s.2.2]
  have hr₂₁_eq : ((r₂ - r₁ : ℝ≥0) : ℝ) = T - s.1 := by
    rw [NNReal.coe_sub hr₁_le]; change (T - t) - (s.1 - t) = T - s.1; ring
  let U : CanonWienerSpace d → (Fin d → ℝ) := fun ω k ↦ canonBrownian k r₁ ω
  let V : CanonWienerSpace d → (Fin d → ℝ) := fun ω k ↦ canonBrownian k r₂ ω - canonBrownian k r₁ ω
  have hU_meas : Measurable U := Measurable.of_eval fun k ↦ measurable_canonBrownian k r₁
  have hV_meas : Measurable V :=
    Measurable.of_eval fun k ↦ (measurable_canonBrownian k r₂).sub (measurable_canonBrownian k r₁)
  have hU_law : HasLaw U (Measure.pi fun _ : Fin d ↦ gaussianReal 0 r₁) (canonWienerMeasure d) := by
    simpa [U] using hasLaw_canonBrownian_sub (d := d) (r₁ := 0) (r₂ := r₁) zero_le
  have hUV_map : (canonWienerMeasure d).map (fun ω ↦ (U ω, V ω)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 r₁).prod
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (r₂ - r₁)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).1
      (indepFun_canonBrownian_increment hr₁_le), hU_law.map_eq,
      (hasLaw_canonBrownian_sub (d := d) hr₁_le).map_eq]
  ext A hA
  rw [Measure.map_apply (measurable_evalPath s) hA, optPathLaw_def,
    withDensity_apply _ ((measurable_evalPath s) hA),
    ← lintegral_indicator ((measurable_evalPath s) hA), pathWienerMeasure_def,
    lintegral_map ((measurable_ofReal_optPathDensity hf T β lam t ht.le x).indicator
      ((measurable_evalPath s) hA)) (measurable_wienerPathMap T β t x)]
  let G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ := fun p ↦
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + √(2 * β) • WithLp.toLp 2 p.1) *
      ENNReal.ofReal (Real.exp (-invTemp T β lam *
          f ((x + √(2 * β) • WithLp.toLp 2 p.1) + √(2 * β) • WithLp.toLp 2 p.2)) /
        (partitionFunc f T β lam * hLambda f T β lam t x))
  have hG_meas : Measurable G :=
    ((measurable_const.indicator hA).comp ((measurable_affine_toLp β x).comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp
        (((Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const
          _).measurable.comp (((measurable_affine_toLp β x).comp measurable_fst).add
            (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
              measurable_snd).const_smul (√(2 * β))))))
  have hpull : ∀ ω : CanonWienerSpace d, (evalPath s ⁻¹' A).indicator
      (fun γ ↦ ENNReal.ofReal (optPathDensity f T β lam t ht.le x γ))
      (wienerPathMap T β t x ω) = G (U ω, V ω) := fun ω ↦ by
    have hX_s : evalPath s (wienerPathMap T β t x ω) = x + √(2 * β) • WithLp.toLp 2 (U ω) := by
      simp [U, r₁]
    have hX_T : evalTerminal ht.le (wienerPathMap T β t x ω) =
        (x + √(2 * β) • WithLp.toLp 2 (U ω)) + √(2 * β) • WithLp.toLp 2 (V ω) := by
      ext k; simp only [evalTerminal_apply, wienerPathMap_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, U, V, r₁, r₂]; ring
    dsimp only [G]
    by_cases hmem : evalPath s (wienerPathMap T β t x ω) ∈ A
    · have h1 : wienerPathMap T β t x ω ∈ evalPath s ⁻¹' A := hmem
      have h2 : x + √(2 * β) • WithLp.toLp 2 (U ω) ∈ A := hX_s ▸ hmem
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul,
        optPathDensity_eq_exp_div_mul_hLambda hf hT hβ hlam ht x, hX_T]
    · have h1 : wienerPathMap T β t x ω ∉ evalPath s ⁻¹' A := hmem
      have h2 : x + √(2 * β) • WithLp.toLp 2 (U ω) ∉ A := hX_s ▸ hmem
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
  rw [lintegral_congr hpull, ← lintegral_map hG_meas (hU_meas.prodMk hV_meas), hUV_map,
    lintegral_prod _ hG_meas.aemeasurable]
  let χ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (hLambda f T β lam s.1 y / hLambda f T β lam t x)
  have houter_eq : ∀ u : Fin d → ℝ,
      ∫⁻ v, G (u, v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (r₂ - r₁)) =
      A.indicator χ (x + √(2 * β) • WithLp.toLp 2 u) := fun u ↦ by
    dsimp only [G, χ]; by_cases hu : x + √(2 * β) • WithLp.toLp 2 u ∈ A
    · simp_rw [Set.indicator_of_mem hu, one_mul]
      exact lintegral_gaussianPi_exp_div hf hT hβ hlam ht hs_lt_T hr₂₁_eq x _
    · simp_rw [Set.indicator_of_notMem hu, zero_mul, lintegral_zero]
  have hχ_meas : Measurable χ := ENNReal.measurable_ofReal.comp
    ((continuous_hLambda_space hf hT hβ hlam hs_lt_T).div_const _).measurable
  rw [lintegral_congr houter_eq,
    ← lintegral_map (hχ_meas.indicator hA) (measurable_affine_toLp β x),
    gaussianPi_map_affine_eq_diffHeatKernel hβ (show 0 < (r₁ : ℝ) from hs_sub) x,
    show (r₁ : ℝ) = s.1 - t from rfl, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_ofReal_diffHeatKernel_sub β (s.1 - t) x) (hχ_meas.indicator hA),
    doobMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun y ↦ ?_; simp only [Pi.mul_apply, χ]
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← ENNReal.ofReal_mul (diffHeatKernel_pos hβ hs_sub _).le]
    congr 1; rw [doobKernel_def, hLambdaClosed_eq_of_lt f hs_lt_T y]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

/-- **Corollary 2.8(a) (Path-space barycenter expectation, `Corollary \ref{conditional_cor}`).**
`a_λ(t, x) = E_{Q^*_{λ,t,x}}[X_T]`. -/
theorem barycenter_eq_integral_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    barycenter f T β lam t x =
      ∫ γ, evalTerminal ht.le γ ∂(optPathLaw f T β lam t ht.le x) := by
  rw [barycenter_eq_integral_doobMeasure, ← map_evalTerminal_optPathLaw hf hT hβ hlam ht x]
  change ∫ y, id y ∂((optPathLaw f T β lam t ht.le x).map (evalTerminal ht.le)) = _
  rw [integral_map (measurable_evalTerminal ht.le).aemeasurable continuous_id.aestronglyMeasurable]
  rfl

/-- **Corollary 2.8(b)–(c) (Path-space drift formulas, `Corollary \ref{conditional_cor}`).**
Under `Q^*_{λ,t,x}`, the optimal Markov feedback equals both
`-(T / λ) • E_{Q^*_{λ,t,x}}[∇f(X_T)]` and `-(1 / (T - t)) • (x - E_{Q^*_{λ,t,x}}[X_T])`. -/
theorem optimalDrift_eq_optPathLaw_expectations {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
        -(T / lam) • ∫ γ, gradient f (evalTerminal ht.le γ) ∂(optPathLaw f T β lam t ht.le x) ∧
      optimalDrift f T β lam t x =
        -((1 / (T - t)) • (x - ∫ γ, evalTerminal ht.le γ ∂(optPathLaw f T β lam t ht.le x))) := by
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf.contDiff.fderiv_right (m := 1) (by norm_num)).continuous
  refine ⟨?_, ?_⟩
  · rw [optimalDrift_eq_averaged_gradient_doobMeasure hf hT hβ hlam ht x,
      ← map_evalTerminal_optPathLaw hf hT hβ hlam ht x,
      integral_map (measurable_evalTerminal ht.le).aemeasurable hgrad_cont.aestronglyMeasurable]
  · rw [optimalDrift_eq_barycentric hf hT hβ hlam ht x,
      barycenter_eq_integral_optPathLaw hf hT hβ hlam ht x]

/-- Measurability of the Markov kernel `x ↦ optPathLaw f T β lam t ht.le x`. -/
theorem measurable_optPathLaw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ optPathLaw f T β lam t ht.le x) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let Φ : EuclideanSpace ℝ (Fin d) × CanonWienerSpace d →
      C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) := fun p ↦ wienerPathMap T β t p.1 p.2
  have hΦ : Measurable Φ := measurable_uncurry_wienerPathMap T β t
  have hrewrite : (fun x : EuclideanSpace ℝ (Fin d) ↦ optPathLaw f T β lam t ht.le x E) =
      fun x ↦ ∫⁻ ω, (Φ ⁻¹' E).indicator (fun p ↦ ENNReal.ofReal
        (Real.exp (-invTemp T β lam * f (evalTerminal ht.le (Φ p))) /
          (partitionFunc f T β lam * hLambda f T β lam t p.1))) (x, ω)
        ∂(canonWienerMeasure d) := funext fun x ↦ by
    rw [optPathLaw_def, withDensity_apply _ hE, ← lintegral_indicator hE, pathWienerMeasure_def,
      lintegral_map ((measurable_ofReal_optPathDensity hf T β lam t ht.le x).indicator hE)
        (measurable_wienerPathMap T β t x)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : wienerPathMap T β t x ω ∈ E
    · have hω' : (x, ω) ∈ Φ ⁻¹' E := hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω',
        optPathDensity_eq_exp_div_mul_hLambda hf hT hβ hlam ht x]
    · have hω' : (x, ω) ∉ Φ ⁻¹' E := hω
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  rw [hrewrite]
  have hnum : Measurable (fun p : EuclideanSpace ℝ (Fin d) × CanonWienerSpace d ↦
      Real.exp (-invTemp T β lam * f (evalTerminal ht.le (Φ p)))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        (hf.contDiff.continuous.comp (continuous_evalTerminal ht.le)))).measurable.comp hΦ
  have hden : Measurable (fun p : EuclideanSpace ℝ (Fin d) × CanonWienerSpace d ↦
      partitionFunc f T β lam * hLambda f T β lam t p.1) :=
    measurable_const.mul
      ((continuous_hLambda_space hf hT hβ hlam ht).measurable.comp measurable_fst)
  have hF_meas : Measurable (Function.uncurry fun x ω ↦ (Φ ⁻¹' E).indicator (fun p ↦
      ENNReal.ofReal (Real.exp (-invTemp T β lam * f (evalTerminal ht.le (Φ p))) /
        (partitionFunc f T β lam * hLambda f T β lam t p.1))) (x, ω)) :=
    (ENNReal.measurable_ofReal.comp (hnum.div hden)).indicator (hΦ hE)
  exact hF_meas.lintegral_prod_right

/-- Optimal trajectory law on `C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d))` started from initial
distribution `ρ₀`: `ρ₀.bind (fun x ↦ optPathLaw f T β lam 0 hT x)`. -/
def optPathLawInit (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) (hT : 0 ≤ T)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d)) :=
  ρ₀.bind (fun x ↦ optPathLaw f T β lam 0 hT x)

/-- Defining equation for `optPathLawInit`. -/
theorem optPathLawInit_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam : ℝ) (hT : 0 ≤ T)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    optPathLawInit f T β lam hT ρ₀ = ρ₀.bind (fun x ↦ optPathLaw f T β lam 0 hT x) := by
  delta optPathLawInit; rfl

/-- `optPathLawInit` is a probability measure whenever `ρ₀` is a probability measure. -/
theorem isProbabilityMeasure_optPathLawInit {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ₀] :
    IsProbabilityMeasure (optPathLawInit f T β lam hT.le ρ₀) := by
  rw [optPathLawInit_def]
  exact isProbabilityMeasure_bind (measurable_optPathLaw hf hT hβ hlam hT).aemeasurable
    (ae_of_all _ fun x ↦ isProbabilityMeasure_optPathLaw hf hT hβ hlam hT.le x)

/-- **Corollary 2.9 (Exact optimal initialization on path space, `Corollary \ref{exact_init}`).**
When initialized from `h_λ(0, ·)`, the time-`s` marginal of `optPathLawInit` has density
`hLambdaClosed f T β lam s.1` for every `s ∈ [0, T]`. -/
theorem map_evalPath_optPathLawInit_exact {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (s : Set.Icc 0 T) :
    (optPathLawInit f T β lam hT.le
        (volume.withDensity fun x ↦ ENNReal.ofReal (hLambda f T β lam 0 x))).map (evalPath s) =
      volume.withDensity fun y ↦ ENNReal.ofReal (hLambdaClosed f T β lam s.1 y) := by
  have hopt_meas := measurable_optPathLaw hf hT hβ hlam hT
  rw [optPathLawInit_def,
    Measure.map_bind hopt_meas.aemeasurable (measurable_evalPath s).aemeasurable]
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · rw [show s = ⟨0, le_rfl, hT.le⟩ from Subtype.ext hs0.symm,
      show (fun x ↦ (optPathLaw f T β lam 0 hT.le x).map (evalPath ⟨0, le_rfl, hT.le⟩)) =
        Measure.dirac from funext fun x ↦ map_evalPath_optPathLaw_left hf hT hβ hlam hT.le x,
      Measure.bind_dirac]
    exact withDensity_congr_ae (ae_of_all _ fun _ ↦ by simp only [hLambdaClosed_eq_of_lt f hT])
  · have hmar : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (optPathLaw f T β lam 0 hT.le x).map (evalPath s)) =
        fun x ↦ doobMeasure f T β lam 0 x s.1 :=
      funext fun x ↦ map_evalPath_optPathLaw hf hT hβ hlam hT x s hs_pos
    have hdoob_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        doobMeasure f T β lam 0 x s.1) := by
      rw [← hmar]; exact (Measure.measurable_map _ (measurable_evalPath s)).comp hopt_meas
    have hh0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (hLambda f T β lam 0 x)) :=
      ENNReal.measurable_ofReal.comp (continuous_hLambda_space hf hT hβ hlam hT).measurable
    rw [hmar]; ext A hA
    have hdoobA : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        doobMeasure f T β lam 0 x s.1 A) := (Measure.measurable_coe hA).comp hdoob_meas
    rw [Measure.bind_apply hA hdoob_meas.aemeasurable, withDensity_apply _ hA,
      ← lintegral_indicator hA, lintegral_withDensity_eq_lintegral_mul volume hh0_meas hdoobA]
    have hprod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
          ENNReal.ofReal (diffHeatKernel β s.1 (p.2 - p.1) * hLambdaClosed f T β lam s.1 p.2)) :=
      ((measurable_const.indicator hA).comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp
          (((contDiff_diffHeatKernel (d := d) (k := 0) β s.1).continuous.comp
            (continuous_snd.sub continuous_fst)).mul
            ((continuous_hLambdaClosed_space hf hT hβ hlam s.2.2).comp continuous_snd)).measurable)
    have hstep1 : ∀ x : EuclideanSpace ℝ (Fin d),
        ((fun x ↦ ENNReal.ofReal (hLambda f T β lam 0 x)) *
          fun x ↦ doobMeasure f T β lam 0 x s.1 A) x =
        ∫⁻ y, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
          ENNReal.ofReal (diffHeatKernel β s.1 (y - x) * hLambdaClosed f T β lam s.1 y) ∂volume :=
      fun x ↦ by
      simp only [Pi.mul_apply]
      rw [doobMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul,
          ← ENNReal.ofReal_mul (hLambda_pos hf hT hβ hlam hT x).le]
        congr 1; rw [doobKernel_def, sub_zero]; field_simp [(hLambda_pos hf hT hβ hlam hT x).ne']
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]
    rw [lintegral_congr hstep1, lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ A
    · simp_rw [Set.indicator_of_mem hy, one_mul]
      have hker_y : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (diffHeatKernel β s.1 (y - x))) :=
        ENNReal.measurable_ofReal.comp
          ((contDiff_diffHeatKernel (d := d) (k := 0) β s.1).continuous.comp
            (continuous_const.sub continuous_id)).measurable
      rw [lintegral_congr fun _ ↦ ENNReal.ofReal_mul (diffHeatKernel_pos hβ hs_pos _).le,
        lintegral_mul_const _ hker_y,
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrable_diffHeatKernel hβ hs_pos).comp_sub_left y)
          (ae_of_all _ fun _ ↦ (diffHeatKernel_pos hβ hs_pos _).le),
        integral_sub_left_eq_self (diffHeatKernel β s.1) volume y,
        integral_diffHeatKernel hβ hs_pos, ENNReal.ofReal_one, one_mul]
    · simp_rw [Set.indicator_of_notMem hy, zero_mul, lintegral_zero]

/-- Terminal marginal of `optPathLawInit` under exact initialization `h_λ(0, ·)` equals
`gibbsMeasure f T β lam` (`Corollary \ref{exact_init}`). -/
theorem map_evalTerminal_optPathLawInit_exact {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    (optPathLawInit f T β lam hT.le
        (volume.withDensity fun x ↦ ENNReal.ofReal (hLambda f T β lam 0 x))).map
        (evalTerminal hT.le) = gibbsMeasure f T β lam := by
  rw [show evalTerminal (d := d) hT.le = evalPath ⟨T, hT.le, le_rfl⟩ from funext fun _ ↦ by simp]
  simpa only [hLambdaClosed_T, gibbsMeasure_def] using
    map_evalPath_optPathLawInit_exact hf hT hβ hlam ⟨T, hT.le, le_rfl⟩

/-- **Corollary 3.10(a) (Path-space terminal concentration,
`Corollary \ref{terminal_process_concentration}`).** -/
theorem tendsto_optPathLawInit_terminal {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : UniqueMinAssumptions f xStar)
    {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hK₀ : IsCompact K₀) (hρ₀_supp : ρ₀ K₀ᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun lam ↦ ∫ γ, φ (evalTerminal hT.le γ) ∂(optPathLawInit f T β lam hT.le ρ₀))
      (𝓝[>] 0) (𝓝 (φ xStar)) := by
  refine (tendsto_integral_doobKernel_T_mixture hf hT hβ hK₀ hρ₀_supp hφ_cont hφ_bd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam_pos : 0 < lam)
  have hopt_meas := measurable_optPathLaw hf.basic hT hβ hlam_pos hT
  have hmar : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (optPathLaw f T β lam 0 hT.le x).map (evalTerminal hT.le)) =
      fun x ↦ doobMeasure f T β lam 0 x T :=
    funext fun x ↦ map_evalTerminal_optPathLaw hf.basic hT hβ hlam_pos hT x
  have hdoob_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      doobMeasure f T β lam 0 x T) := by
    rw [← hmar]; exact (Measure.measurable_map _ (measurable_evalTerminal hT.le)).comp hopt_meas
  rw [← integral_map (measurable_evalTerminal hT.le).aemeasurable hφ_cont.aestronglyMeasurable,
    optPathLawInit_def,
    Measure.map_bind hopt_meas.aemeasurable (measurable_evalTerminal hT.le).aemeasurable, hmar,
    integral_bind_of_bounded hdoob_meas
      (fun x ↦ isProbabilityMeasure_doobMeasure hf.basic hT hβ hlam_pos hT le_rfl x)
      hφ_cont.measurable hφ_bd]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [← doobSemigroup_def, doobSemigroup_eq_integral_doobMeasure hf.basic hT hβ hlam_pos hT le_rfl]

/-- **Corollary 3.10(b) (Canonical narrow convergence of terminal law,
`Corollary \ref{terminal_process_concentration}`).** -/
theorem tendsto_optPathLawInit_terminal_narrow {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : UniqueMinAssumptions f xStar)
    {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hK₀ : IsCompact K₀) (hρ₀_supp : ρ₀ K₀ᶜ = 0) :
    Tendsto
      (fun lam : { lam : ℝ // 0 < lam } ↦
        have _ := isProbabilityMeasure_optPathLawInit hf.basic hT hβ lam.2 ρ₀
        ((optPathLawInit f T β lam.1 hT.le ρ₀).map (evalTerminal hT.le)).toProbabilityMeasure)
      (comap Subtype.val (𝓝[>] 0))
      (𝓝 (Measure.dirac xStar).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  rw [Measure.coe_toProbabilityMeasure, integral_dirac' φ xStar φ.continuous.stronglyMeasurable]
  refine ((tendsto_optPathLawInit_terminal hf hT hβ hK₀ hρ₀_supp φ.continuous
    (fun y ↦ φ.norm_coe_le_norm y)).comp tendsto_comap).congr fun lam ↦ ?_
  dsimp only [Function.comp_def, Measure.coe_toProbabilityMeasure]
  exact (integral_map (measurable_evalTerminal hT.le).aemeasurable
    φ.continuous.aestronglyMeasurable).symm

/-- **Corollary 3.11 (Path-space expected objective convergence under exact initialization,
`Corollary \ref{objective_exact_init}`).** -/
theorem tendsto_integral_f_optPathLawInit_exact {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : UniqueMinAssumptions f xStar)
    {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    Tendsto
      (fun lam ↦ ∫ γ, f (evalTerminal hT.le γ)
        ∂(optPathLawInit f T β lam hT.le
          (volume.withDensity fun x ↦ ENNReal.ofReal (hLambda f T β lam 0 x))))
      (𝓝[>] 0) (𝓝 (minVal f)) := by
  refine (tendsto_integral_f_gibbsDensity hf hT hβ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam_pos : 0 < lam)
  have hpi_cont : Continuous (gibbsDensity f T β lam) :=
    (Real.continuous_exp.comp
      (continuous_const.mul hf.basic.contDiff.continuous)).div_const _
  rw [← integral_map (measurable_evalTerminal hT.le).aemeasurable
      hf.basic.contDiff.continuous.aestronglyMeasurable,
    map_evalTerminal_optPathLawInit_exact hf.basic hT hβ hlam_pos, gibbsMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hpi_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le, smul_eq_mul, mul_comm]

/-- **Lemma 3.5 (Uniform testing under canonical `ProbabilityMeasure` narrow convergence,
`Lemma \ref{uniform_test}`).** -/
theorem tendsto_uniform_test_of_narrow {α ι : Type*} {l : Filter α}
    {xStar : EuclideanSpace ℝ (Fin d)}
    {μ : α → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μ l (𝓝 ⟨Measure.dirac xStar, inferInstance⟩))
    {ℱ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ i, Measurable (ℱ i))
    (hbdd : ∃ M ≥ 0, ∀ i y, |ℱ i y| ≤ M)
    (heq : ∀ ε > 0, ∃ r > 0, ∀ i y, ‖y - xStar‖ ≤ r → |ℱ i y - ℱ i xStar| ≤ ε) :
    Tendsto (fun a ↦ ⨆ i, |∫ y, ℱ i y ∂(μ a : Measure _) - ℱ i xStar|) l (𝓝 0) := by
  refine tendsto_uniform_test (μ := fun a ↦ (μ a : Measure _))
    (fun a ↦ (μ a).prop) (fun r hr ↦ ?_) hmeas hbdd heq
  have hg_range : ∀ y : EuclideanSpace ℝ (Fin d),
      0 ≤ min 1 (‖y - xStar‖ / r) ∧ min 1 (‖y - xStar‖ / r) ≤ 1 := fun y ↦
    ⟨le_min zero_le_one (div_nonneg (norm_nonneg _) hr.le), min_le_left _ _⟩
  let g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ min 1 (‖y - xStar‖ / r), continuous_const.min
      ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const r)⟩
    1 (fun y₁ y₂ ↦ by
      change |min 1 (‖y₁ - xStar‖ / r) - min 1 (‖y₂ - xStar‖ / r)| ≤ 1
      exact abs_sub_le_iff.2 ⟨by linarith [(hg_range y₁).2, (hg_range y₂).1],
        by linarith [(hg_range y₂).2, (hg_range y₁).1]⟩)
  have hg_tend : Tendsto (fun a ↦ ∫ y, g y ∂(μ a : Measure _)) l (𝓝 0) := by
    have h0 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) g
    rw [ProbabilityMeasure.coe_mk, integral_dirac' g xStar g.continuous.stronglyMeasurable] at h0
    simpa [g] using h0
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun a ↦ ?_) hg_tend
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | r < ‖y - xStar‖}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const
    (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  rw [show ((μ a : Measure _) S).toReal =
      ∫ y, S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y ∂(μ a : Measure _) by
    rw [integral_indicator_one hS_meas, Measure.real]]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hS_meas)
    (Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (ae_of_all _ g.norm_coe_le_norm))
    fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    exact le_min le_rfl ((one_le_div hr).2 (le_of_lt hy))
  · rw [Set.indicator_of_notMem hy]; exact (hg_range y).1

end ProcessCorollaries

end Papers.arxiv_2605_24485

end
