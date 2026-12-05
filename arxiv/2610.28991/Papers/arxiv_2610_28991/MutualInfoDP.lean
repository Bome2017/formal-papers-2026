module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2610_28991.MutualInfoChannel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Binary Gaussian I–MMSE Identity and Exact Mutual-Information DP Calibration

This module formalizes Section 6.2 (`\label{eq:immse}`, `\label{eq:exactbinary}`) of
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`), using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Binary Gaussian I–MMSE identity and properties of $\psi$ (`eq:immse`)**:
   - Symmetric binary Gaussian observation model `binaryJointMeasure`, `binarySign`, and
     `binaryObs`, conditional expectation formula `condExp_binarySign_eq`, and exact conditional
     MMSE `mmseGiven_binaryObs_eq`.
   - Real Gaussian I–MMSE derivative identity `hasDerivAt_binaryCapacityReal_eq_mmse`:
     $\psi'(q) = \frac{1}{8}\mathrm{mmse}(B \mid \sqrt{q}\,B/2 + Z) > 0$ for $q > 0$.
   - Continuity `continuousOn_binaryCapacityReal`, strict monotonicity
     `strictMonoOn_binaryCapacityReal`, boundary values $\psi(0) = 0$ and
     $\lim_{q \to \infty} \psi(q) = \log 2$ (`tendsto_binaryCapacityReal_atTop`), and inverse
     capacity `binaryCapacityInv` ($\psi^{-1}(\kappa)$ for $0 < \kappa < \log 2$).
2. **Exact binary record calibration and add/remove sufficiency (`eq:exactbinary`)**:
   - Gaussian denoiser mechanisms `denoiserMechanismKernel`, `binaryDenoiserKernel`, and
     `binaryTupleDenoiserKernel`.
   - Fixed-$N$ exact characterization `isMIDP_binaryTupleDenoiserKernel_iff` and
     `isMIDP_binaryDenoiserKernel_iff`.
   - Universal $N \ge 2$ exact equivalences `forall_isMIDP_binaryDenoiserKernel_twoPoint_iff`,
     `forall_isMIDP_binaryTupleDenoiserKernel_iff` (singular covariance via extended Mahalanobis
     form $q_\Sigma$), and `forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff` ($\Sigma \succ 0$).
   - Add/remove sufficiency $4 \rho_{\mathrm{ar}} \le \psi^{-1}(\kappa)$ for all $N \ge 1$
     (`isMIDP_binaryDenoiserKernel_of_addRemove_le` and
     `isMIDP_binaryTupleDenoiserKernel_of_addRemove_le`).

## Main declarations

* `Papers.«arxiv-2610.28991».binaryJointMeasure`, `Papers.«arxiv-2610.28991».binarySign`,
  `Papers.«arxiv-2610.28991».binaryObs`, `Papers.«arxiv-2610.28991».condExp_binarySign_eq`,
  `Papers.«arxiv-2610.28991».mmseGiven_binaryObs_eq`.
* `Papers.«arxiv-2610.28991».hasDerivAt_binaryCapacityReal_eq_mmse`,
  `Papers.«arxiv-2610.28991».deriv_binaryCapacityReal_pos`,
  `Papers.«arxiv-2610.28991».binaryCapacityReal_zero`,
  `Papers.«arxiv-2610.28991».continuousOn_binaryCapacityReal`,
  `Papers.«arxiv-2610.28991».strictMonoOn_binaryCapacityReal`,
  `Papers.«arxiv-2610.28991».tendsto_binaryCapacityReal_atTop`,
  `Papers.«arxiv-2610.28991».binaryCapacityInv`,
  `Papers.«arxiv-2610.28991».psiExt_le_iff_le_binaryCapacityInv`.
* `Papers.«arxiv-2610.28991».denoiserMechanismKernel`,
  `Papers.«arxiv-2610.28991».binaryDenoiserKernel`,
  `Papers.«arxiv-2610.28991».binaryTupleDenoiserKernel`,
  `Papers.«arxiv-2610.28991».isMIDP_binaryTupleDenoiserKernel_iff`,
  `Papers.«arxiv-2610.28991».isMIDP_binaryDenoiserKernel_iff`,
  `Papers.«arxiv-2610.28991».forall_isMIDP_binaryDenoiserKernel_twoPoint_iff`,
  `Papers.«arxiv-2610.28991».forall_isMIDP_binaryTupleDenoiserKernel_iff`,
  `Papers.«arxiv-2610.28991».forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff`,
  `Papers.«arxiv-2610.28991».isMIDP_binaryDenoiserKernel_of_addRemove_le`,
  `Papers.«arxiv-2610.28991».isMIDP_binaryTupleDenoiserKernel_of_addRemove_le`.

## Source correspondence

* Section 6.2 (`\label{eq:immse}`): `binaryJointMeasure`, `binarySign`, `binaryObs`,
  `mmseGiven_binaryObs_eq`, `hasDerivAt_binaryCapacityReal_eq_mmse`,
  `deriv_binaryCapacityReal_pos`, `binaryCapacityReal_zero`, `continuousOn_binaryCapacityReal`,
  `strictMonoOn_binaryCapacityReal`, `tendsto_binaryCapacityReal_atTop`, `binaryCapacityInv`.
* Section 6.2 (`\label{eq:exactbinary}`, singular covariance & $4\rho_{\mathrm{ar}}$ bound):
  `denoiserMechanismKernel`, `binaryDenoiserKernel`, `binaryTupleDenoiserKernel`,
  `isMIDP_binaryTupleDenoiserKernel_iff`, `isMIDP_binaryDenoiserKernel_iff`,
  `forall_isMIDP_binaryDenoiserKernel_twoPoint_iff`,
  `forall_isMIDP_binaryTupleDenoiserKernel_iff`,
  `forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff`,
  `isMIDP_binaryDenoiserKernel_of_addRemove_le`,
  `isMIDP_binaryTupleDenoiserKernel_of_addRemove_le`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_28991

/-! ### 1. Binary Gaussian I–MMSE identity and analytic properties of `ψ` -/

section BinaryIMMSE

/-- Joint law of a uniform Rademacher sign $B \in \{-1, +1\}$ and independent standard Gaussian
noise $Z \sim \mathcal{N}(0, 1)$. -/
@[expose] noncomputable def binaryJointMeasure : Measure (Bool × ℝ) :=
  uniformBoolMeasure.prod (gaussianReal 0 1)

lemma binaryJointMeasure_def :
    binaryJointMeasure = uniformBoolMeasure.prod (gaussianReal 0 1) := rfl

instance instIsProbabilityMeasure_binaryJointMeasure :
    IsProbabilityMeasure binaryJointMeasure := by
  rw [binaryJointMeasure_def]; infer_instance

/-- Rademacher sign vector $B \in \{-1, +1\} \subset \mathbb{R}^1$. -/
@[expose] def binarySign (p : Bool × ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if p.1 then 1 else -1

lemma binarySign_def (p : Bool × ℝ) :
    binarySign p = WithLp.toLp 2 fun _ ↦ if p.1 then 1 else -1 := rfl

@[simp, grind =] lemma binarySign_apply (p : Bool × ℝ) (i : Fin 1) :
    binarySign p i = if p.1 then 1 else -1 := rfl

/-- Scalar Gaussian channel observation $Y_q = \frac{\sqrt{q}}{2} B + Z$. -/
@[expose] noncomputable def binaryObs (q : ℝ) (p : Bool × ℝ) : ℝ :=
  (Real.sqrt q / 2) * (if p.1 then 1 else -1) + p.2

lemma binaryObs_def (q : ℝ) (p : Bool × ℝ) :
    binaryObs q p = (Real.sqrt q / 2) * (if p.1 then 1 else -1) + p.2 := rfl

@[simp, grind =] lemma binaryObs_apply (q : ℝ) (b : Bool) (z : ℝ) :
    binaryObs q (b, z) = (Real.sqrt q / 2) * (if b then 1 else -1) + z := rfl

private lemma measurable_binarySign : Measurable binarySign :=
  (continuous_of_discreteTopology
    (f := fun b : Bool ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if b then (1 : ℝ) else -1)).measurable.comp
    measurable_fst

private lemma measurable_binaryObs (q : ℝ) : Measurable (binaryObs q) := by
  have hb : Measurable fun b : Bool ↦ (Real.sqrt q / 2) * (if b then (1 : ℝ) else -1) :=
    fun _ _ ↦ trivial
  exact (hb.comp measurable_fst).add measurable_snd

private lemma map_binaryObs_binaryJointMeasure (q : ℝ) :
    binaryJointMeasure.map (binaryObs q) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (2⁻¹ * gaussianPDFReal (-Real.sqrt q / 2) 1 y +
          2⁻¹ * gaussianPDFReal (Real.sqrt q / 2) 1 y)) := by
  set s := Real.sqrt q
  have hwd : ∀ m : ℝ,
      gaussianReal m 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal m 1 y)) :=
    fun m ↦ gaussianReal_of_var_ne_zero m one_ne_zero
  have hmap_eq : binaryJointMeasure.map (binaryObs q) =
      ((2⁻¹ : ℝ≥0∞) • gaussianReal (-s / 2) 1) + ((2⁻¹ : ℝ≥0∞) • gaussianReal (s / 2) 1) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_binaryObs q) hE, binaryJointMeasure_def,
      Measure.prod_apply ((measurable_binaryObs q) hE), lintegral_fintype, Fintype.sum_bool]
    have hpre_t : Prod.mk true ⁻¹' (binaryObs q ⁻¹' E) = (fun z : ℝ ↦ s / 2 + z) ⁻¹' E := by
      ext z; simp [binaryObs, s]
    have hpre_f : Prod.mk false ⁻¹' (binaryObs q ⁻¹' E) = (fun z : ℝ ↦ -s / 2 + z) ⁻¹' E := by
      ext z; simp [binaryObs, s]; ring
    have ht_law : (gaussianReal 0 1).map (fun z : ℝ ↦ s / 2 + z) = gaussianReal (s / 2) 1 := by
      simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (s / 2) 1
    have hf_law : (gaussianReal 0 1).map (fun z : ℝ ↦ -s / 2 + z) = gaussianReal (-s / 2) 1 := by
      simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (-s / 2) 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton, hpre_t, hpre_f,
      ← Measure.map_apply (by fun_prop) hE, ht_law,
      ← Measure.map_apply (by fun_prop) hE, hf_law, add_comm]
    ring
  rw [hmap_eq, hwd (-s / 2), hwd (s / 2), ← withDensity_smul (2⁻¹ : ℝ≥0∞) (by fun_prop),
    ← withDensity_smul (2⁻¹ : ℝ≥0∞) (by fun_prop), ← withDensity_add_left (by fun_prop)]
  congr 1; ext y
  have hp0 := gaussianPDFReal_nonneg (-s / 2) 1 y
  have hp1 := gaussianPDFReal_nonneg (s / 2) 1 y
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hp0) (mul_nonneg (by norm_num) hp1)]

/-- Posterior mean of the binary sign $B \in \{-1, +1\}$ given $Y_q = \frac{\sqrt{q}}{2} B + Z$:
$\mathbb{E}[B \mid Y_q] = 2\,\mathrm{sigmoid}(\sqrt{q}\,Y_q) - 1$. -/
theorem condExp_binarySign_eq (q : ℝ) :
    binaryJointMeasure[binarySign | MeasurableSpace.comap (binaryObs q) inferInstance]
      =ᵐ[binaryJointMeasure]
      fun p ↦ WithLp.toLp 2 fun _ ↦ 2 * Real.sigmoid (Real.sqrt q * binaryObs q p) - 1 := by
  set s := Real.sqrt q
  let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ (2 * Real.sigmoid (s * y) - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap (binaryObs q) inferInstance]
      (g ∘ binaryObs q) :=
    hg_cont.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hX_int : Integrable binarySign binaryJointMeasure :=
    Integrable.of_bound measurable_binarySign.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, binarySign_apply, Real.norm_eq_abs, sq_abs]
        split_ifs <;> norm_num)
  have hg_int : Integrable (g ∘ binaryObs q) binaryJointMeasure :=
    Integrable.of_bound (hg_meas.mono (measurable_binaryObs q).comap_le).aestronglyMeasurable 3
      (ae_of_all _ fun p ↦ by
        rw [EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Function.comp_apply, g, Real.norm_eq_abs, sq_abs]
        have h00 :
            ((2 * Real.sigmoid (s * binaryObs q p) - 1) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 =
              2 * Real.sigmoid (s * binaryObs q p) - 1 := by simp
        rw [h00, Real.sqrt_sq_eq_abs, abs_le]
        have h0 := Real.sigmoid_nonneg (s * binaryObs q p)
        have h1 := Real.sigmoid_le_one (s * binaryObs q p)
        constructor <;> linarith)
  suffices hsingle :
      binaryJointMeasure[binarySign | MeasurableSpace.comap (binaryObs q) inferInstance]
        =ᵐ[binaryJointMeasure] g ∘ binaryObs q by
    filter_upwards [hsingle] with p hp
    rw [hp]
    ext i; fin_cases i
    simp [g, s]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_binaryObs q).comap_le hX_int
    (fun S _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  obtain ⟨E, hE, rfl⟩ := hS
  let ev0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have heq_vec : ∀ u v : EuclideanSpace ℝ (Fin 1), ev0 u = ev0 v → u = v := fun u v h ↦ by
    ext i; fin_cases i; exact h
  refine heq_vec _ _ ?_
  rw [← ev0.integral_comp_comm hg_int.integrableOn, ← ev0.integral_comp_comm hX_int.integrableOn]
  have hwd_ofReal : ∀ (f : ℝ → ℝ), Measurable f → (∀ y, 0 ≤ f y) →
      ∀ (φ : ℝ → ℝ), (∫ y in E, φ y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (f y))) =
        ∫ y in E, f y * φ y := by
    intro f hf_m hf_nn φ
    have hcoe : (fun y ↦ ENNReal.ofReal (f y)) =
        fun y ↦ ENNReal.ofNNReal ⟨f y, hf_nn y⟩ := by
      ext y; exact ENNReal.ofReal_eq_coe_nnreal (hf_nn y)
    rw [hcoe, setIntegral_withDensity_eq_setIntegral_smul (hf_m.subtype_mk) φ hE]
    rfl
  have hlhs : (∫ p in binaryObs q ⁻¹' E, ev0 ((g ∘ binaryObs q) p) ∂binaryJointMeasure) =
      ∫ y in E, (2 * Real.sigmoid (s * y) - 1) ∂(binaryJointMeasure.map (binaryObs q)) := by
    have hev_g : (fun p ↦ ev0 ((g ∘ binaryObs q) p)) =
        fun p ↦ 2 * Real.sigmoid (s * binaryObs q p) - 1 := by
      ext p; simp [g, ev0]
    rw [hev_g, setIntegral_map hE (by fun_prop) (measurable_binaryObs q).aemeasurable]
  let p_mix : ℝ → ℝ := fun y ↦
    2⁻¹ * gaussianPDFReal (-s / 2) 1 y + 2⁻¹ * gaussianPDFReal (s / 2) 1 y
  have hlhs_vol :
      (∫ y in E, (2 * Real.sigmoid (s * y) - 1) ∂(binaryJointMeasure.map (binaryObs q))) =
      ∫ y in E, p_mix y * (2 * Real.sigmoid (s * y) - 1) := by
    rw [map_binaryObs_binaryJointMeasure q]
    change ∫ y in E, (2 * Real.sigmoid (s * y) - 1) ∂(volume.withDensity fun y ↦
      ENNReal.ofReal (p_mix y)) = _
    exact hwd_ofReal p_mix (by fun_prop)
      (fun y ↦ add_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ y))
        (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ y))) _
  have hrhs : (∫ p in binaryObs q ⁻¹' E, ev0 (binarySign p) ∂binaryJointMeasure) =
      ∫ y in E, (2⁻¹ * gaussianPDFReal (s / 2) 1 y - 2⁻¹ * gaussianPDFReal (-s / 2) 1 y) := by
    rw [← integral_indicator (measurable_binaryObs q hE), binaryJointMeasure_def]
    have hint_prod :
        Integrable ((binaryObs q ⁻¹' E).indicator (fun p : Bool × ℝ ↦ ev0 (binarySign p)))
          (uniformBoolMeasure.prod (gaussianReal 0 1)) :=
      (ev0.integrable_comp hX_int).indicator (measurable_binaryObs q hE)
    have : IsFiniteMeasure uniformBoolMeasure := ⟨by
      have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
      rw [huniv]
      exact (measure_union_le {true} {false}).trans_lt
        (by simp [uniformBoolMeasure_singleton, ENNReal.add_lt_top])⟩
    rw [integral_prod _ hint_prod, integral_fintype, Fintype.sum_bool]
    swap
    · exact Integrable.of_finite
    simp only [smul_eq_mul]
    have h_true : (∫ z : ℝ, (binaryObs q ⁻¹' E).indicator
        (fun p : Bool × ℝ ↦ ev0 (binarySign p)) (true, z) ∂gaussianReal 0 1) =
        ∫ y in E, gaussianPDFReal (s / 2) 1 y := by
      have hind : (fun z : ℝ ↦ (binaryObs q ⁻¹' E).indicator
          (fun p : Bool × ℝ ↦ ev0 (binarySign p)) (true, z)) =
          ((fun z : ℝ ↦ s / 2 + z) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; by_cases hz : s / 2 + z ∈ E <;> simp [binaryObs, s, ev0, hz]
      have ht_law : (gaussianReal 0 1).map (fun z : ℝ ↦ s / 2 + z) = gaussianReal (s / 2) 1 := by
        simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (s / 2) 1
      have hm_t : Measurable fun z : ℝ ↦ s / 2 + z := by fun_prop
      rw [hind, integral_indicator (hm_t hE),
        ← setIntegral_map hE aestronglyMeasurable_const hm_t.aemeasurable, ht_law,
        gaussianReal_of_var_ne_zero (s / 2) one_ne_zero, gaussianPDF_def,
        hwd_ofReal _ (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _) _]
      simp only [mul_one]
    have h_false : (∫ z : ℝ, (binaryObs q ⁻¹' E).indicator
        (fun p : Bool × ℝ ↦ ev0 (binarySign p)) (false, z) ∂gaussianReal 0 1) =
        ∫ y in E, -gaussianPDFReal (-s / 2) 1 y := by
      have hind : (fun z : ℝ ↦ (binaryObs q ⁻¹' E).indicator
          (fun p : Bool × ℝ ↦ ev0 (binarySign p)) (false, z)) =
          ((fun z : ℝ ↦ -s / 2 + z) ⁻¹' E).indicator (fun _ ↦ (-1 : ℝ)) := by
        ext z
        have hmem_iff : (false, z) ∈ binaryObs q ⁻¹' E ↔ -s / 2 + z ∈ E := by
          simp only [Set.mem_preimage, binaryObs_apply, Bool.false_eq_true, ↓reduceIte, s]
          ring_nf
        by_cases hz : -s / 2 + z ∈ E
        · rw [Set.indicator_of_mem (hmem_iff.mpr hz),
            Set.indicator_of_mem (Set.mem_preimage.mpr hz)]
          simp [binarySign, ev0]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hz),
            Set.indicator_of_notMem (Set.mem_preimage.not.mpr hz)]
      have hf_law : (gaussianReal 0 1).map (fun z : ℝ ↦ -s / 2 + z) = gaussianReal (-s / 2) 1 := by
        simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (-s / 2) 1
      have hm_f : Measurable fun z : ℝ ↦ -s / 2 + z := by fun_prop
      rw [hind, integral_indicator (hm_f hE),
        ← setIntegral_map hE aestronglyMeasurable_const hm_f.aemeasurable, hf_law,
        gaussianReal_of_var_ne_zero (-s / 2) one_ne_zero, gaussianPDF_def,
        hwd_ofReal _ (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _) _]
      simp only [mul_neg, mul_one]
    have hint_p1 : IntegrableOn (fun y ↦ (2⁻¹ : ℝ) * gaussianPDFReal (s / 2) 1 y) E volume :=
      (integrable_gaussianPDFReal (s / 2) 1).integrableOn.const_mul (2⁻¹ : ℝ)
    have hint_p0 : IntegrableOn (fun y ↦ (2⁻¹ : ℝ) * -gaussianPDFReal (-s / 2) 1 y) E volume :=
      (integrable_gaussianPDFReal (-s / 2) 1).integrableOn.neg.const_mul (2⁻¹ : ℝ)
    rw [h_true, h_false, Measure.real, Measure.real,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hint_p1 hint_p0]
    refine setIntegral_congr_fun hE fun y _ ↦ by ring
  rw [hlhs, hlhs_vol, hrhs]
  refine setIntegral_congr_fun hE fun y _ ↦ ?_
  have hpdf_ratio : gaussianPDFReal (-s / 2) 1 y =
      gaussianPDFReal (s / 2) 1 y * Real.exp (-s * y) := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    rw [mul_assoc (Real.sqrt (2 * Real.pi * ↑(1 : NNReal)))⁻¹, ← Real.exp_add]
    congr 2; simp only [NNReal.coe_one, mul_one]; ring
  dsimp only [p_mix]
  rw [hpdf_ratio, Real.sigmoid_def]
  have hden : 1 + Real.exp (-s * y) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Exact conditional MMSE of the Rademacher sign $B$ given $Y_q = \frac{\sqrt{q}}{2} B + Z$:
$\mathrm{mmse}(B \mid Y_q) = 4\,\mathbb{E}_Z[\mathrm{sigmoid}(-q/2 - \sqrt{q}\,Z)^2]$. -/
theorem mmseGiven_binaryObs_eq {q : ℝ} (hq : 0 ≤ q) :
    mmseGiven binaryJointMeasure binarySign (binaryObs q) =
      4 * ∫ z : ℝ, Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2 ∂gaussianReal 0 1 := by
  set s := Real.sqrt q
  have hs_sq : s ^ 2 = q := Real.sq_sqrt hq
  rw [mmseGiven_def, mmse_def]
  simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul]
  have hae : (fun p : Bool × ℝ ↦
      ‖binarySign p -
        (binaryJointMeasure[binarySign | MeasurableSpace.comap (binaryObs q) inferInstance]) p‖ ^ 2)
      =ᵐ[binaryJointMeasure]
      fun p : Bool × ℝ ↦
        ((if p.1 then (1 : ℝ) else -1) - (2 * Real.sigmoid (s * binaryObs q p) - 1)) ^ 2 := by
    filter_upwards [condExp_binarySign_eq q] with p hp
    rw [hp, EuclideanSpace.norm_eq]
    dsimp only [s]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      binarySign_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
  rw [integral_congr_ae hae, binaryJointMeasure_def]
  have hint_prod : Integrable (fun p : Bool × ℝ ↦
      ((if p.1 then (1 : ℝ) else -1) - (2 * Real.sigmoid (s * binaryObs q p) - 1)) ^ 2)
      (uniformBoolMeasure.prod (gaussianReal 0 1)) := by
    have hm : Measurable (fun p : Bool × ℝ ↦
        ((if p.1 then (1 : ℝ) else -1) - (2 * Real.sigmoid (s * binaryObs q p) - 1)) ^ 2) := by
      have hb : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1 := fun _ _ ↦ trivial
      exact ((hb.comp measurable_fst).sub ((continuous_sigmoid.measurable.comp
        ((measurable_binaryObs q).const_mul s)).const_mul 2 |>.sub measurable_const)).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable 16 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 := Real.sigmoid_nonneg (s * binaryObs q p)
    have h1 := Real.sigmoid_le_one (s * binaryObs q p)
    split_ifs <;> nlinarith
  have : IsFiniteMeasure uniformBoolMeasure := ⟨by
    have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    rw [huniv]
    exact (measure_union_le {true} {false}).trans_lt
      (by simp [uniformBoolMeasure_singleton, ENNReal.add_lt_top])⟩
  rw [integral_prod _ hint_prod, integral_fintype, Fintype.sum_bool]
  swap
  · exact Integrable.of_finite
  simp only [smul_eq_mul]
  have h_true : (∫ z : ℝ, ((1 : ℝ) - (2 * Real.sigmoid (s * binaryObs q (true, z)) - 1)) ^ 2
      ∂gaussianReal 0 1) =
      4 * ∫ z : ℝ, Real.sigmoid (-q / 2 - s * z) ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have harg : s * binaryObs q (true, z) = -(-q / 2 - s * z) := by
      simp only [binaryObs_apply, ↓reduceIte]
      have hmul : s * (Real.sqrt q / 2 * 1 + z) = s ^ 2 / 2 + s * z := by dsimp only [s]; ring
      rw [hmul, hs_sq]; ring
    rw [harg, Real.sigmoid_neg]; ring
  have h_false : (∫ z : ℝ, ((-1 : ℝ) - (2 * Real.sigmoid (s * binaryObs q (false, z)) - 1)) ^ 2
      ∂gaussianReal 0 1) =
      4 * ∫ z : ℝ, Real.sigmoid (-q / 2 - s * z) ^ 2 ∂gaussianReal 0 1 := by
    have hstep : (∫ z : ℝ, ((-1 : ℝ) - (2 * Real.sigmoid (s * binaryObs q (false, z)) - 1)) ^ 2
        ∂gaussianReal 0 1) =
        4 * ∫ z : ℝ, Real.sigmoid (-q / 2 - s * (-z)) ^ 2 ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have harg : s * binaryObs q (false, z) = -q / 2 - s * (-z) := by
        simp only [binaryObs_apply, Bool.false_eq_true, ↓reduceIte]
        have hmul : s * (Real.sqrt q / 2 * -1 + z) = -(s ^ 2) / 2 + s * z := by
          dsimp only [s]; ring
        rw [hmul, hs_sq]; ring
      rw [harg]; ring
    have hneg_int : (∫ z : ℝ, Real.sigmoid (-q / 2 - s * (-z)) ^ 2 ∂gaussianReal 0 1) =
        ∫ z : ℝ, Real.sigmoid (-q / 2 - s * z) ^ 2 ∂gaussianReal 0 1 := by
      have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      conv_rhs => rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    rw [hstep, hneg_int]
  simp only [↓reduceIte, Bool.false_eq_true, Measure.real, uniformBoolMeasure_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [h_true, h_false]; ring

private lemma integrable_log_one_add_exp_linear (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (1 + Real.exp (a + b * z))) (gaussianReal 0 1) := by
  have hint : Integrable (fun z : ℝ ↦ Real.log 2 + |a| + |b| * |z|) (gaussianReal 0 1) :=
    (integrable_const (Real.log 2 + |a|)).add ((integrable_abs_gaussianReal 0 1).const_mul |b|)
  have hm_log : Measurable (fun z : ℝ ↦ Real.log (1 + Real.exp (a + b * z))) := by fun_prop
  refine hint.mono' hm_log.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (a + b * z)]))]
  have hsum : 1 + Real.exp (a + b * z) ≤ 2 * Real.exp (max 0 (a + b * z)) := by
    linarith [Real.one_le_exp (le_max_left 0 (a + b * z)),
      Real.exp_le_exp.mpr (le_max_right 0 (a + b * z))]
  calc Real.log (1 + Real.exp (a + b * z))
      ≤ Real.log (2 * Real.exp (max 0 (a + b * z))) := Real.log_le_log (by positivity) hsum
    _ = Real.log 2 + max 0 (a + b * z) := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ Real.log 2 + |a + b * z| := by gcongr; exact max_le (abs_nonneg _) (le_abs_self _)
    _ ≤ Real.log 2 + (|a| + |b * z|) := by gcongr; exact abs_add_le a (b * z)
    _ = Real.log 2 + |a| + |b| * |z| := by rw [abs_mul]; ring

/-- **Real Gaussian I–MMSE identity (`\label{eq:immse}`)**: for every $q > 0$,
$\psi'(q) = \frac{1}{8}\,\mathrm{mmse}(B \mid \sqrt{q}\,B/2 + Z)$. -/
theorem hasDerivAt_binaryCapacityReal_eq_mmse {q : ℝ} (hq : 0 < q) :
    HasDerivAt binaryCapacityReal
      ((1 / 8 : ℝ) * mmseGiven binaryJointMeasure binarySign (binaryObs q)) q := by
  let F : ℝ → ℝ → ℝ := fun x z ↦ Real.log (1 + Real.exp (-x / 2 - Real.sqrt x * z))
  let F' : ℝ → ℝ → ℝ :=
    fun x z ↦ Real.sigmoid (-x / 2 - Real.sqrt x * z) * (-1 / 2 - z / (2 * Real.sqrt x))
  let bound : ℝ → ℝ := fun z ↦ 1 / 2 + |z| / (2 * Real.sqrt (q / 2))
  have hball_nhds : Metric.ball q (q / 2) ∈ 𝓝 q := Metric.ball_mem_nhds q (half_pos hq)
  have hx_pos : ∀ x ∈ Metric.ball q (q / 2), q / 2 < x ∧ 0 < x := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    constructor <;> linarith
  have hF_meas : ∀ᶠ x in 𝓝 q, AEStronglyMeasurable (F x) (gaussianReal 0 1) := by
    filter_upwards [hball_nhds] with x _
    have hm : Measurable (F x) := by dsimp only [F]; fun_prop
    exact hm.aestronglyMeasurable
  have hF_int : Integrable (F q) (gaussianReal 0 1) := by
    simpa only [F, sub_eq_add_neg, neg_mul] using
      integrable_log_one_add_exp_linear (-q / 2) (-Real.sqrt q)
  have hF'_meas : AEStronglyMeasurable (F' q) (gaussianReal 0 1) := by
    have hc : Continuous (F' q) := by dsimp only [F']; fun_prop
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_abs_gaussianReal 0 1).div_const _)
  have hdiff : ∀ z : ℝ, ∀ x ∈ Metric.ball q (q / 2), HasDerivAt (F · z) (F' x z) x := by
    intro z x hx
    obtain ⟨_, hx0⟩ := hx_pos x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := by
      simpa using ((hasDerivAt_id x).neg.div_const (2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt t * z) (1 / (2 * Real.sqrt x) * z) x :=
      (Real.hasDerivAt_sqrt hx0.ne').mul_const z
    have harg : HasDerivAt (fun t : ℝ ↦ -t / 2 - Real.sqrt t * z)
        (-1 / 2 - z / (2 * Real.sqrt x)) x := by
      convert h1.sub h2 using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u)
        (Real.exp (-x / 2 - Real.sqrt x * z)) (-x / 2 - Real.sqrt x * z) := by
      simpa using (Real.hasDerivAt_exp (-x / 2 - Real.sqrt x * z)).const_add 1
    have hlog :=
      (Real.hasDerivAt_log (by positivity : 1 + Real.exp (-x / 2 - Real.sqrt x * z) ≠ 0)).comp
        x (hexp.comp x harg)
    refine hlog.congr_deriv ?_
    dsimp only [F']
    have hsig : (1 + Real.exp (-x / 2 - Real.sqrt x * z))⁻¹ * Real.exp (-x / 2 - Real.sqrt x * z) =
        Real.sigmoid (-x / 2 - Real.sqrt x * z) := by
      rw [Real.sigmoid_def]
      have hne : 1 + Real.exp (-x / 2 - Real.sqrt x * z) ≠ 0 := by positivity
      have hne2 : 1 + Real.exp (-(-x / 2 - Real.sqrt x * z)) ≠ 0 := by positivity
      rw [Real.exp_neg]; field_simp [hne, hne2]; ring
    rw [← mul_assoc, hsig]
  have hbound : ∀ z : ℝ, ∀ x ∈ Metric.ball q (q / 2), ‖F' x z‖ ≤ bound z := by
    intro z x hx
    obtain ⟨hx_half, hx0⟩ := hx_pos x hx
    have hsqrt_le : Real.sqrt (q / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_half.le
    have hsqrt_pos : 0 < Real.sqrt (q / 2) := Real.sqrt_pos.mpr (half_pos hq)
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
    calc Real.sigmoid (-x / 2 - Real.sqrt x * z) * |-1 / 2 - z / (2 * Real.sqrt x)|
        ≤ 1 * |-1 / 2 - z / (2 * Real.sqrt x)| :=
          mul_le_mul_of_nonneg_right (Real.sigmoid_le_one _) (abs_nonneg _)
      _ = |(-1 / 2 : ℝ) + (-(z / (2 * Real.sqrt x)))| := by rw [one_mul, sub_eq_add_neg]
      _ ≤ |-1 / 2| + |-(z / (2 * Real.sqrt x))| := abs_add_le _ _
      _ = 1 / 2 + |z| / (2 * Real.sqrt x) := by
          rw [abs_neg, abs_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt x)]
          congr 1; norm_num
      _ ≤ 1 / 2 + |z| / (2 * Real.sqrt (q / 2)) := by gcongr
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
    hF'_meas (ae_of_all _ hbound) hbound_int (ae_of_all _ hdiff)).2
  have hsig_ibp : (∫ z : ℝ, z * Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) ∂gaussianReal 0 1) =
      (-Real.sqrt q) *
        ∫ z : ℝ, deriv Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) ∂gaussianReal 0 1 :=
    TauCeti.Probability.integral_mul_comp_affine_gaussianReal (contDiff_sigmoid.of_le le_top)
      (fun u : ℝ ↦ show ‖Real.sigmoid u‖ ≤ 1 by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg u)]
        exact Real.sigmoid_le_one u)
      (fun u : ℝ ↦ show ‖deriv Real.sigmoid u‖ ≤ 1 by
        rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.sigmoid_nonneg u) (sub_nonneg.mpr (Real.sigmoid_le_one u)))]
        nlinarith [Real.sigmoid_nonneg u, Real.sigmoid_le_one u])
      (-q / 2) (-Real.sqrt q)
  have hint_sig : Integrable (fun z : ℝ ↦ Real.sigmoid (-q / 2 - Real.sqrt q * z))
      (gaussianReal 0 1) :=
    Integrable.of_bound (continuous_sigmoid.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)
  have hint_dsig : Integrable (fun z : ℝ ↦ deriv Real.sigmoid (-q / 2 - Real.sqrt q * z))
      (gaussianReal 0 1) :=
    Integrable.of_bound ((contDiff_sigmoid.continuous_deriv (by norm_num)).comp
      (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))]
        nlinarith [Real.sigmoid_nonneg (-q / 2 - Real.sqrt q * z),
          Real.sigmoid_le_one (-q / 2 - Real.sqrt q * z)])
  have hF'_eval : (∫ z : ℝ, F' q z ∂gaussianReal 0 1) =
      -(1 / 2 : ℝ) * ∫ z : ℝ, Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2 ∂gaussianReal 0 1 := by
    have hsplit : F' q = fun z ↦
        (-1 / 2 : ℝ) * Real.sigmoid (-q / 2 - Real.sqrt q * z) -
          (1 / (2 * Real.sqrt q)) * (Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) * z) := by
      ext z; dsimp only [F']; ring
    have hint_z : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hprod_int : Integrable
        (fun z : ℝ ↦ Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) * z) (gaussianReal 0 1) :=
      hint_z.bdd_mul (continuous_sigmoid.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)
    rw [hsplit, integral_sub (hint_sig.const_mul _) (hprod_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hsig_ibp' :
        (∫ z : ℝ, Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) * z ∂gaussianReal 0 1) =
        (-Real.sqrt q) *
          ∫ z : ℝ, deriv Real.sigmoid (-q / 2 - Real.sqrt q * z) ∂gaussianReal 0 1 := by
      rw [show (fun z : ℝ ↦ Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) * z) =
          fun z ↦ z * Real.sigmoid (-q / 2 + (-Real.sqrt q) * z) by ext z; ring, hsig_ibp]
      simp only [sub_eq_add_neg, neg_mul]
    rw [hsig_ibp', ← mul_assoc,
      show 1 / (2 * Real.sqrt q) * -Real.sqrt q = -(1 / 2 : ℝ) by
        field_simp [Real.sqrt_ne_zero'.mpr hq],
      neg_mul, sub_neg_eq_add, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_sig.const_mul _) (hint_dsig.const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    rw [Real.deriv_sigmoid]; ring
  have hsub_deriv := (hasDerivAt_const q (Real.log 2)).sub hderiv_int
  refine hsub_deriv.congr_deriv ?_
  rw [hF'_eval, mmseGiven_binaryObs_eq hq.le]; ring

/-- Strictly positive derivative $\psi'(q) > 0$ for every $q > 0$. -/
theorem deriv_binaryCapacityReal_pos {q : ℝ} (hq : 0 < q) :
    0 < (1 / 8 : ℝ) * mmseGiven binaryJointMeasure binarySign (binaryObs q) := by
  rw [mmseGiven_binaryObs_eq hq.le]
  have hpos_int : 0 < ∫ z : ℝ, Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2 ∂gaussianReal 0 1 := by
    have hcont : Continuous (fun z : ℝ ↦ Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2) := by
      fun_prop
    have hint : Integrable (fun z : ℝ ↦ Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2)
        (gaussianReal 0 1) :=
      Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [Real.sigmoid_nonneg (-q / 2 - Real.sqrt q * z),
          Real.sigmoid_le_one (-q / 2 - Real.sqrt q * z)])
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint]
    have hsupp : Function.support (fun z : ℝ ↦ Real.sigmoid (-q / 2 - Real.sqrt q * z) ^ 2) =
        Set.univ := by
      ext z; simp [(Real.sigmoid_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  linarith

/-- Boundary value $\psi(0) = 0$. -/
@[simp, grind =]
theorem binaryCapacityReal_zero : binaryCapacityReal 0 = 0 := by
  simp [binaryCapacityReal_def]
  norm_num

/-- Continuity of $\psi$ on $[0, \infty)$. -/
theorem continuousOn_binaryCapacityReal : ContinuousOn binaryCapacityReal (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  rintro u ⟨q, hq⟩ hu
  have hu_val : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 q) :=
    (continuous_subtype_val.tendsto ⟨q, hq⟩).comp hu
  have hball : ∃ N₀ : ℕ, ∀ n ≥ N₀, dist (u n : ℝ) q < 1 :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hu_val 1 zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := hball
  let R : ℝ := max (|q| + 1) ((Finset.range (N₀ + 1)).sup' (by simp) fun n ↦ (u n : ℝ))
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ |q| + 1 := by positivity
    exact this.trans (le_max_left _ _)
  have hu_le_R : ∀ n : ℕ, (u n : ℝ) ≤ R := fun n ↦ by
    by_cases hn : n ≤ N₀
    · exact (Finset.le_sup' (fun k ↦ (u k : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · push Not at hn
      have hd := hN₀ n hn.le
      rw [Real.dist_eq, abs_lt] at hd
      have h1 : (u n : ℝ) ≤ |q| + 1 := by linarith [le_abs_self q]
      exact h1.trans (le_max_left _ _)
  let F : ℕ → ℝ → ℝ := fun n z ↦
    Real.log (1 + Real.exp (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z))
  let bound : ℝ → ℝ := fun z ↦ Real.log 2 + R / 2 + Real.sqrt R * |z|
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (gaussianReal 0 1) := fun n ↦ by
    have hm : Measurable (F n) := by dsimp only [F]; fun_prop
    exact hm.aestronglyMeasurable
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_abs_gaussianReal 0 1).const_mul _)
  have hF_bound : ∀ n, ∀ᵐ z ∂gaussianReal 0 1, ‖F n z‖ ≤ bound z := fun n ↦ by
    refine ae_of_all _ fun z ↦ ?_
    have hun_nonneg : 0 ≤ (u n : ℝ) := (u n).2
    have hsqrt_le : Real.sqrt (u n : ℝ) ≤ Real.sqrt R := Real.sqrt_le_sqrt (hu_le_R n)
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (Real.log_nonneg (by
      linarith [Real.exp_pos (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z)]))]
    have hsum : 1 + Real.exp (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z) ≤
        2 * Real.exp (max 0 (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z)) := by
      linarith [Real.one_le_exp (le_max_left 0 (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z)),
        Real.exp_le_exp.mpr (le_max_right 0 (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z))]
    calc Real.log (1 + Real.exp (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z))
        ≤ Real.log (2 * Real.exp (max 0 (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z))) :=
          Real.log_le_log (by positivity) hsum
      _ = Real.log 2 + max 0 (-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z) := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log 2 + |-((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z| := by
          gcongr; exact max_le (abs_nonneg _) (le_abs_self _)
      _ ≤ Real.log 2 + ((u n : ℝ) / 2 + Real.sqrt (u n : ℝ) * |z|) := by
          gcongr
          rw [sub_eq_add_neg]
          calc |-((u n : ℝ)) / 2 + -(Real.sqrt (u n : ℝ) * z)|
              ≤ |-((u n : ℝ)) / 2| + |-(Real.sqrt (u n : ℝ) * z)| := abs_add_le _ _
            _ = (u n : ℝ) / 2 + Real.sqrt (u n : ℝ) * |z| := by
                rw [neg_div, abs_neg, abs_neg, abs_div, abs_of_nonneg hun_nonneg,
                  abs_of_pos two_pos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.log 2 + R / 2 + Real.sqrt R * |z| := by
          have := hu_le_R n
          nlinarith [abs_nonneg z]
  have hF_lim : ∀ᵐ z ∂gaussianReal 0 1,
      Tendsto (fun n ↦ F n z) atTop
        (𝓝 (Real.log (1 + Real.exp (-q / 2 - Real.sqrt q * z)))) := by
    refine ae_of_all _ fun z ↦ ?_
    have harg : Tendsto (fun n ↦ -((u n : ℝ)) / 2 - Real.sqrt (u n : ℝ) * z) atTop
        (𝓝 (-q / 2 - Real.sqrt q * z)) :=
      ((hu_val.neg.div_const 2).sub ((Real.continuous_sqrt.tendsto q).comp hu_val |>.mul_const z))
    exact (Real.continuousAt_log
      (by positivity : 1 + Real.exp (-q / 2 - Real.sqrt q * z) ≠ 0)).tendsto.comp
      ((Real.continuous_exp.tendsto _).comp harg |>.const_add 1)
  have hint_lim :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  change Tendsto (fun n ↦ binaryCapacityReal (u n)) atTop (𝓝 (binaryCapacityReal q))
  simpa only [binaryCapacityReal_def, F] using (tendsto_const_nhds (x := Real.log 2)).sub hint_lim

/-- Strict monotonicity of $\psi$ on $[0, \infty)$. -/
theorem strictMonoOn_binaryCapacityReal : StrictMonoOn binaryCapacityReal (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_binaryCapacityReal fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_binaryCapacityReal_eq_mmse hx).deriv]
  exact deriv_binaryCapacityReal_pos hx

/-- Nonnegativity $\psi(q) \ge 0$ for $q \ge 0$. -/
lemma binaryCapacityReal_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ binaryCapacityReal q := by
  rw [← binaryCapacityReal_zero]
  exact strictMonoOn_binaryCapacityReal.monotoneOn le_rfl hq hq

/-- Asymptotic saturation $\lim_{q \to \infty} \psi(q) = \log 2$. -/
theorem tendsto_binaryCapacityReal_atTop :
    Tendsto binaryCapacityReal atTop (𝓝 (Real.log 2)) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  let v : ℕ → ℝ := fun n ↦ max 0 (u n)
  have hv_nonneg : ∀ n, 0 ≤ v n := fun n ↦ le_max_left 0 (u n)
  have hev : (binaryCapacityReal ∘ u) =ᶠ[atTop] (fun n ↦ binaryCapacityReal (v n)) := by
    filter_upwards [hu.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    simp only [Function.comp_apply, v, max_eq_right hn]
  rw [tendsto_congr' hev]
  have hv_top : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 0 (u n)) hu
  let F : ℕ → ℝ → ℝ := fun n z ↦ Real.log (1 + Real.exp (-v n / 2 - Real.sqrt (v n) * z))
  let bound : ℝ → ℝ := fun z ↦ Real.log 2 + z ^ 2 / 2
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (gaussianReal 0 1) := fun n ↦ by
    have hm : Measurable (F n) := by dsimp only [F]; fun_prop
    exact hm.aestronglyMeasurable
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_norm_pow
      two_ne_zero
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h2
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (integrable_const (Real.log 2)).add (hsq_int.div_const 2)
  have hF_bound : ∀ n, ∀ᵐ z ∂gaussianReal 0 1, ‖F n z‖ ≤ bound z := fun n ↦ by
    refine ae_of_all _ fun z ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (Real.log_nonneg (by
      linarith [Real.exp_pos (-v n / 2 - Real.sqrt (v n) * z)]))]
    have hcomp_sq : -v n / 2 - Real.sqrt (v n) * z ≤ z ^ 2 / 2 := by
      have hsq : Real.sqrt (v n) ^ 2 = v n := Real.sq_sqrt (hv_nonneg n)
      nlinarith [sq_nonneg (Real.sqrt (v n) + z)]
    have hsum : 1 + Real.exp (-v n / 2 - Real.sqrt (v n) * z) ≤
        2 * Real.exp (max 0 (z ^ 2 / 2)) := by
      linarith [Real.one_le_exp (le_max_left 0 (z ^ 2 / 2)),
        Real.exp_le_exp.mpr (hcomp_sq.trans (le_max_right 0 (z ^ 2 / 2)))]
    have hmax : max 0 (z ^ 2 / 2) = z ^ 2 / 2 := max_eq_right (by positivity)
    rw [hmax] at hsum
    calc Real.log (1 + Real.exp (-v n / 2 - Real.sqrt (v n) * z))
        ≤ Real.log (2 * Real.exp (z ^ 2 / 2)) := Real.log_le_log (by positivity) hsum
      _ = Real.log 2 + z ^ 2 / 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  have hF_lim : ∀ᵐ z ∂gaussianReal 0 1, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := by
    refine ae_of_all _ fun z ↦ ?_
    have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (v n)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hv_top).congr fun n ↦ by
        simp [Real.sqrt_eq_rpow]
    have hlin_top : Tendsto (fun n ↦ Real.sqrt (v n) / 2 + z) atTop atTop :=
      tendsto_atTop_add_const_right atTop z (hsqrt_top.atTop_div_const two_pos)
    have hprod_top : Tendsto (fun n ↦ Real.sqrt (v n) * (Real.sqrt (v n) / 2 + z)) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ hsqrt_top hlin_top
    have harg_bot : Tendsto (fun n ↦ -v n / 2 - Real.sqrt (v n) * z) atTop atBot := by
      have heq : (fun n ↦ -v n / 2 - Real.sqrt (v n) * z) =
          fun n ↦ -(Real.sqrt (v n) * (Real.sqrt (v n) / 2 + z)) := by
        ext n
        have hsq : Real.sqrt (v n) ^ 2 = v n := Real.sq_sqrt (hv_nonneg n)
        nlinarith
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hprod_top
    have hexp_zero : Tendsto (fun n ↦ Real.exp (-v n / 2 - Real.sqrt (v n) * z)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg_bot
    have hlim_z : Tendsto (fun n ↦ Real.log (1 + Real.exp (-v n / 2 - Real.sqrt (v n) * z)))
        atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa only [add_zero] using hexp_zero.const_add (1 : ℝ))
    simpa only [F, Real.log_one] using hlim_z
  have hint_zero :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simpa only [binaryCapacityReal_def, F, integral_zero, sub_zero] using
    (tendsto_const_nhds (x := Real.log 2)).sub hint_zero

/-- Strict upper bound $\psi(q) < \log 2$ for every $q \ge 0$. -/
lemma binaryCapacityReal_lt_log_two {q : ℝ} (hq : 0 ≤ q) : binaryCapacityReal q < Real.log 2 := by
  have hle : binaryCapacityReal (q + 1) ≤ Real.log 2 :=
    ge_of_tendsto tendsto_binaryCapacityReal_atTop
      ((eventually_ge_atTop (q + 1)).mono fun x hx ↦
        strictMonoOn_binaryCapacityReal.monotoneOn
          (show (0 : ℝ) ≤ q + 1 by linarith) (show (0 : ℝ) ≤ x by linarith) hx)
  exact (strictMonoOn_binaryCapacityReal (Set.mem_Ici.mpr hq)
    (Set.mem_Ici.mpr (by linarith)) (lt_add_one q)).trans_le hle

private lemma exists_binaryCapacityReal_eq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    ∃ q : ℝ, 0 < q ∧ binaryCapacityReal q = κ := by
  obtain ⟨R, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_binaryCapacityReal_atTop.eventually (eventually_gt_nhds hκ1))).exists
  obtain ⟨hR_pos, hR_gt⟩ := hR
  have hmem_iv : κ ∈ Icc (binaryCapacityReal 0) (binaryCapacityReal R) := by
    rw [binaryCapacityReal_zero]
    exact ⟨hκ0.le, hR_gt.le⟩
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc hR_pos.le
    (continuousOn_binaryCapacityReal.mono Icc_subset_Ici_self) hmem_iv
  refine ⟨q, ?_, hq_eq⟩
  rcases hq_mem.1.eq_or_lt with rfl | hq_pos
  · rw [binaryCapacityReal_zero] at hq_eq; linarith
  · exact hq_pos

/-- Inverse binary Gaussian capacity $\psi^{-1}(\kappa)$ for $\kappa \in (0, \log 2)$. -/
@[expose] noncomputable def binaryCapacityInv (κ : ℝ) : ℝ :=
  sSup {q : ℝ | 0 ≤ q ∧ binaryCapacityReal q ≤ κ}

lemma binaryCapacityInv_def (κ : ℝ) :
    binaryCapacityInv κ = sSup {q : ℝ | 0 ≤ q ∧ binaryCapacityReal q ≤ κ} := rfl

private lemma binaryCapacityInv_eq_of_eq {κ q : ℝ} (hq : 0 ≤ q) (heq : binaryCapacityReal q = κ) :
    binaryCapacityInv κ = q := by
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ binaryCapacityReal x ≤ κ}
  have hq_mem : q ∈ S := ⟨hq, heq.le⟩
  have hub : ∀ x ∈ S, x ≤ q := by
    rintro x ⟨hx0, hxle⟩
    by_contra hlt
    push Not at hlt
    have hgt := strictMonoOn_binaryCapacityReal hq hx0 hlt
    linarith
  exact le_antisymm (csSup_le ⟨q, hq_mem⟩ hub) (le_csSup ⟨q, hub⟩ hq_mem)

/-- Positivity $\psi^{-1}(\kappa) > 0$ for $0 < \kappa < \log 2$. -/
lemma binaryCapacityInv_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    0 < binaryCapacityInv κ := by
  obtain ⟨q, hq_pos, hq_eq⟩ := exists_binaryCapacityReal_eq hκ0 hκ1
  rwa [binaryCapacityInv_eq_of_eq hq_pos.le hq_eq]

/-- Right-inverse identity $\psi(\psi^{-1}(\kappa)) = \kappa$ for $0 < \kappa < \log 2$. -/
lemma binaryCapacityReal_binaryCapacityInv {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    binaryCapacityReal (binaryCapacityInv κ) = κ := by
  obtain ⟨q, hq_pos, hq_eq⟩ := exists_binaryCapacityReal_eq hκ0 hκ1
  rwa [binaryCapacityInv_eq_of_eq hq_pos.le hq_eq]

/-- Monotone equivalence $\psi(q) \le \kappa \iff q \le \psi^{-1}(\kappa)$ for $q \ge 0$ and
$0 < \kappa < \log 2$. -/
lemma binaryCapacityReal_le_iff_le_binaryCapacityInv {κ q : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) (hq : 0 ≤ q) :
    binaryCapacityReal q ≤ κ ↔ q ≤ binaryCapacityInv κ := by
  have hinv_nonneg : 0 ≤ binaryCapacityInv κ := (binaryCapacityInv_pos hκ0 hκ1).le
  conv_lhs => rw [← binaryCapacityReal_binaryCapacityInv hκ0 hκ1]
  exact strictMonoOn_binaryCapacityReal.le_iff_le hq hinv_nonneg

/-- Extended monotone equivalence $\psi_{\mathrm{ext}}(q) \le \kappa \iff q \le \psi^{-1}(\kappa)$
on $[0, \infty]$ for $0 < \kappa < \log 2$. -/
lemma psiExt_le_iff_le_binaryCapacityInv {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) (q : ℝ≥0∞) :
    psiExt q ≤ ENNReal.ofReal κ ↔ q ≤ ENNReal.ofReal (binaryCapacityInv κ) := by
  rcases eq_top_or_lt_top q with rfl | hq_lt
  · rw [psiExt_top, ENNReal.ofReal_le_ofReal_iff hκ0.le, top_le_iff]
    exact ⟨fun h ↦ absurd h (not_le_of_gt hκ1), fun h ↦ absurd h ENNReal.ofReal_ne_top⟩
  · have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_lt.ne
    rw [← hq_eq, psiExt_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff hκ0.le,
      ENNReal.ofReal_le_ofReal_iff (binaryCapacityInv_pos hκ0 hκ1).le,
      binaryCapacityReal_le_iff_le_binaryCapacityInv hκ0 hκ1 ENNReal.toReal_nonneg]

end BinaryIMMSE

/-! ### 2. Exact binary record calibration and add/remove sufficiency -/

section ExactBinaryMIDP

variable {d : ℕ}

lemma measurable_posteriorMeanVec {N : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    Measurable (posteriorMeanVec σ g : (Fin N → EuclideanSpace ℝ (Fin d)) → _) := by
  have hw : ∀ i : Fin N, Measurable fun D : Fin N → EuclideanSpace ℝ (Fin d) ↦
      gaussianWeight σ g (D i) := fun i ↦
    (continuous_gaussianWeight_right σ g).measurable.comp (measurable_pi_apply i)
  have hden : Measurable fun D : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin N, gaussianWeight σ g (D i))⁻¹ :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hw i).inv
  have hnum : Measurable fun D : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin N, responsibility σ g D i • D i :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hw i).mul hden).smul (measurable_pi_apply i)
  have heq : (fun D : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin N, responsibility σ g D i • D i) = posteriorMeanVec σ g := by
    ext D; rw [posteriorMeanVec_def]
  rwa [heq] at hnum

lemma measurable_boolSelect {N : ℕ}
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun c : Fin N → Bool ↦ fun j ↦ if c j then b j else a j) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hset : MeasurableSet {c : Fin N → Bool | c j = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply j)
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_denoiserMechanism {N : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun D : Fin N → EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussian (posteriorMeanVec σ g D) S) :=
  measurable_multivariateGaussian.comp
    ((measurable_posteriorMeanVec σ g).prodMk measurable_const)

lemma measurable_binaryTupleDenoiser {N : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun c : Fin N → Bool ↦
      multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if c j then b j else a j)) S) :=
  (measurable_denoiserMechanism σ g S).comp (measurable_boolSelect a b)

/-- Ideal diffusion denoiser Gaussian mechanism mapping an `N`-record dataset
$D \in (\mathbb{R}^d)^N$ to $\mathcal{N}(m_g(D), S)$. -/
@[expose] noncomputable def denoiserMechanismKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (Fin N → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun D := multivariateGaussian (posteriorMeanVec σ g D) S
  measurable' := measurable_denoiserMechanism σ g S

lemma denoiserMechanismKernel_def (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    denoiserMechanismKernel N σ g S =
      { toFun := fun D ↦ multivariateGaussian (posteriorMeanVec σ g D) S
        measurable' := measurable_denoiserMechanism σ g S } := rfl

@[simp, grind =] lemma denoiserMechanismKernel_apply (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (D : Fin N → EuclideanSpace ℝ (Fin d)) :
    denoiserMechanismKernel N σ g S D = multivariateGaussian (posteriorMeanVec σ g D) S := rfl

instance instIsMarkovKernel_denoiserMechanismKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (denoiserMechanismKernel N σ g S) where
  isProbabilityMeasure D := by rw [denoiserMechanismKernel_apply]; infer_instance

/-- Binary-domain Gaussian denoiser mechanism on `Fin N → Bool` with binary record values
`x₀, x₁ ∈ ℝ^d`. -/
@[expose] noncomputable def binaryDenoiserKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    Kernel (Fin N → Bool) (EuclideanSpace ℝ (Fin d)) where
  toFun b := multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if b j then x₁ else x₀)) S
  measurable' := measurable_binaryTupleDenoiser σ g S (fun _ ↦ x₀) (fun _ ↦ x₁)

lemma binaryDenoiserKernel_def (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    binaryDenoiserKernel N σ g S x₀ x₁ =
      { toFun := fun b ↦
          multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if b j then x₁ else x₀)) S
        measurable' := measurable_binaryTupleDenoiser σ g S (fun _ ↦ x₀) (fun _ ↦ x₁) } := rfl

@[simp, grind =] lemma binaryDenoiserKernel_apply (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (b : Fin N → Bool) :
    binaryDenoiserKernel N σ g S x₀ x₁ b =
      multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if b j then x₁ else x₀)) S := rfl

instance instIsMarkovKernel_binaryDenoiserKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (binaryDenoiserKernel N σ g S x₀ x₁) where
  isProbabilityMeasure b := by rw [binaryDenoiserKernel_apply]; infer_instance

/-- Coordinate-wise binary Gaussian denoiser mechanism on $\prod_{j=1}^N \{a_j, b_j\}$. -/
@[expose] noncomputable def binaryTupleDenoiserKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) :
    Kernel (Fin N → Bool) (EuclideanSpace ℝ (Fin d)) where
  toFun c := multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if c j then b j else a j)) S
  measurable' := measurable_binaryTupleDenoiser σ g S a b

lemma binaryTupleDenoiserKernel_def (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) :
    binaryTupleDenoiserKernel N σ g S a b =
      { toFun := fun c ↦
          multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if c j then b j else a j)) S
        measurable' := measurable_binaryTupleDenoiser σ g S a b } := rfl

@[simp, grind =] lemma binaryTupleDenoiserKernel_apply (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → Bool) :
    binaryTupleDenoiserKernel N σ g S a b c =
      multivariateGaussian (posteriorMeanVec σ g (fun j ↦ if c j then b j else a j)) S := rfl

instance instIsMarkovKernel_binaryTupleDenoiserKernel (N : ℕ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (binaryTupleDenoiserKernel N σ g S a b) where
  isProbabilityMeasure c := by rw [binaryTupleDenoiserKernel_apply]; infer_instance

private lemma recordChannel_binaryTupleDenoiserKernel_eq {N : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (u : {k : Fin N // k ≠ i} → Bool) :
    recordChannel (binaryTupleDenoiserKernel N σ g S a b) i u =
      gaussianBinaryChannel
        (posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, false) j then b j else a j))
        (posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, true) j then b j else a j))
        S := by
  ext c : 1
  cases c
  · rw [recordChannel_apply, binaryTupleDenoiserKernel_apply, gaussianBinaryChannel_false]
  · rw [recordChannel_apply, binaryTupleDenoiserKernel_apply, gaussianBinaryChannel_true]

/-- **Fixed-$N$ exact binary tuple MI-DP characterization**: for $0 < \kappa < \log 2$ and
$S \succeq 0$, the coordinate-wise binary Gaussian denoiser mechanism on
$\prod_{j=1}^N \{a_j, b_j\}$ is $\kappa$-MI-DP if and only if every single-record replacement
shift has extended Mahalanobis distance $q_S(s) \le \psi^{-1}(\kappa)$. -/
theorem isMIDP_binaryTupleDenoiserKernel_iff {N : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (a b : Fin N → EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    IsMIDP (binaryTupleDenoiserKernel N σ g S a b) κ ↔
      ∀ (i : Fin N) (u : {k : Fin N // k ≠ i} → Bool),
        extendedMahalanobis S
          (posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, true) j then b j else a j) -
            posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, false) j then b j else a j)) ≤
          ENNReal.ofReal (binaryCapacityInv κ) := by
  rw [isMIDP_iff_forall_channelCapacity_le]
  refine forall₂_congr fun i u ↦ ?_
  rw [recordChannel_binaryTupleDenoiserKernel_eq, channelCapacity_gaussianBinaryChannel _ _ hS,
    psiExt_le_iff_le_binaryCapacityInv hκ0 hκ1]

/-- **Fixed-$N$ exact two-value MI-DP characterization**: for $0 < \kappa < \log 2$ and
$S \succeq 0$, the binary Gaussian denoiser mechanism on $\{x_0, x_1\}^N$ is $\kappa$-MI-DP if and
only if every single-record flip shift satisfies $q_S(s) \le \psi^{-1}(\kappa)$. -/
theorem isMIDP_binaryDenoiserKernel_iff {N : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    IsMIDP (binaryDenoiserKernel N σ g S x₀ x₁) κ ↔
      ∀ (i : Fin N) (u : {k : Fin N // k ≠ i} → Bool),
        extendedMahalanobis S
          (posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, true) j then x₁ else x₀) -
            posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, false) j then x₁ else x₀)) ≤
          ENNReal.ofReal (binaryCapacityInv κ) := by
  have heq : binaryDenoiserKernel N σ g S x₀ x₁ =
      binaryTupleDenoiserKernel N σ g S (fun _ ↦ x₀) (fun _ ↦ x₁) := by
    ext c : 1
    rw [binaryDenoiserKernel_apply, binaryTupleDenoiserKernel_apply]
  rw [heq]
  exact isMIDP_binaryTupleDenoiserKernel_iff σ g hS _ _ hκ0 hκ1

private lemma binaryTupleShift_mem_replacementSensitivitySet {N : ℕ} (hN : 2 ≤ N) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin N → EuclideanSpace ℝ (Fin d)} (ha : ∀ j, a j ∈ K) (hb : ∀ j, b j ∈ K)
    (i : Fin N) (u : {k : Fin N // k ≠ i} → Bool) :
    (posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, true) j then b j else a j) -
      posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, false) j then b j else a j)) ∈
      replacementSensitivitySet σ g K := by
  let rest : Multiset (Fin N) := (Finset.univ.erase i).val
  let f_rest : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if hj : j = i then a i else if u ⟨j, hj⟩ then b j else a j
  let D₀ : Multiset (EuclideanSpace ℝ (Fin d)) := rest.map f_rest
  have hD₀K : ∀ y ∈ D₀, y ∈ K := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hy
    dsimp only [f_rest]
    split_ifs <;> [exact ha i; exact hb j; exact ha j]
  have hD₀card : 1 ≤ D₀.card := by
    have hc : D₀.card = N - 1 := by
      dsimp only [D₀, rest]
      rw [Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    omega
  have huniv_eq : (Finset.univ : Finset (Fin N)).val = i ::ₘ rest := by
    dsimp only [rest]
    rw [Finset.erase_val]
    exact (Multiset.cons_erase (Finset.mem_univ i)).symm
  have hmean_eq : ∀ c : Bool,
      posteriorMeanVec σ g (fun j ↦ if (splitCoord i).symm (u, c) j then b j else a j) =
        posteriorMean σ g ((if c then b i else a i) ::ₘ D₀) := fun c ↦ by
    rw [← posteriorMean_map_univ, huniv_eq, Multiset.map_cons, splitCoord_symm_apply_self]
    congr 2
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)
    simp [splitCoord_symm_apply_ne i u c hne, f_rest, hne]
  rw [hmean_eq true, hmean_eq false]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← deletionShift_sub_deletionShift_eq σ g D₀ (b i) (a i)]
  exact (mem_replacementSensitivitySet_iff σ g K _).mpr
    ⟨D₀, hD₀K, hD₀card, b i, hb i, a i, ha i, rfl⟩

/-- **Exact binary record calibration on a two-point domain $\{x_0, x_1\}$**: for
$0 < \kappa < \log 2$ and $S \succeq 0$, the binary denoiser mechanism on $\{x_0, x_1\}^N$ is
$\kappa$-MI-DP for all $N \ge 2$ if and only if
$\forall s \in \mathcal{S}_g^{\mathrm{rep}}(\{x_0, x_1\}),\ q_S(s) \le \psi^{-1}(\kappa)$. -/
theorem forall_isMIDP_binaryDenoiserKernel_twoPoint_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    (∀ N : ℕ, 2 ≤ N → IsMIDP (binaryDenoiserKernel N σ g S x₀ x₁) κ) ↔
      ∀ s ∈ replacementSensitivitySet σ g ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin d))),
        extendedMahalanobis S s ≤ ENNReal.ofReal (binaryCapacityInv κ) := by
  constructor
  · intro hall s hs
    obtain ⟨D₀, hD₀, hD₀card, y, hy, y', hy', rfl⟩ :=
      (mem_replacementSensitivitySet_iff σ g _ s).mp hs
    rw [deletionShift_sub_deletionShift_eq]
    have hpair_eval :
        extendedMahalanobis S (posteriorMean σ g (x₁ ::ₘ D₀) - posteriorMean σ g (x₀ ::ₘ D₀)) ≤
          ENNReal.ofReal (binaryCapacityInv κ) := by
      let xs := D₀.toList
      have hxs : (xs : Multiset (EuclideanSpace ℝ (Fin d))) = D₀ := Multiset.coe_toList D₀
      let N := xs.length + 1
      have hN : 2 ≤ N := by
        have : xs.length = D₀.card := by rw [← hxs, Multiset.coe_card]
        omega
      let u : {k : Fin N // k ≠ 0} → Bool := fun k ↦ decide (xs[k.1.pred k.2] = x₁)
      have hmid := (isMIDP_binaryDenoiserKernel_iff σ g hS x₀ x₁ hκ0 hκ1).mp (hall N hN) 0 u
      have hrest : (Finset.univ.erase (0 : Fin N)).val.map
          (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, false) j then x₁ else x₀) = D₀ := by
        have hmap_fin : (Finset.univ.erase (0 : Fin N)) =
            (Finset.univ : Finset (Fin xs.length)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j; cases j using Fin.cases <;> simp
        rw [hmap_fin, Finset.map_val, Multiset.map_map]
        have helem : ∀ k : Fin xs.length,
            (if (splitCoord (0 : Fin N)).symm (u, false) k.succ then x₁ else x₀) = xs[k] := by
          intro k
          have hne : k.succ ≠ (0 : Fin N) := Fin.succ_ne_zero k
          rw [splitCoord_symm_apply_ne (0 : Fin N) u false hne]
          have hmem : xs[k] ∈ ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin d))) :=
            hD₀ xs[k] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))
          simp only [u, Fin.pred_succ, decide_eq_true_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          by_cases h1 : xs[k] = x₁
          · rw [h1, ite_eq_left rfl]
          · rcases hmem with h0 | h1'
            · rw [ite_eq_right fun h ↦ absurd h h1, h0]
            · exact absurd h1' h1
        have hcoe : (Finset.univ : Finset (Fin xs.length)).val.map (fun k : Fin xs.length ↦ xs[k]) =
            (xs : Multiset (EuclideanSpace ℝ (Fin d))) := by
          change Multiset.map (fun k : Fin xs.length ↦ xs[k]) ↑(List.finRange xs.length) = ↑xs
          simp [← List.ofFn_eq_map, List.ofFn_getElem]
        exact (Multiset.map_congr rfl fun k _ ↦ helem k).trans (hcoe.trans hxs)
      have huniv : (Finset.univ : Finset (Fin N)).val =
          (0 : Fin N) ::ₘ (Finset.univ.erase (0 : Fin N)).val := by
        rw [Finset.erase_val]
        exact (Multiset.cons_erase (Finset.mem_univ _)).symm
      have hm1 : posteriorMeanVec σ g
          (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, true) j then x₁ else x₀) =
          posteriorMean σ g (x₁ ::ₘ D₀) := by
        rw [← posteriorMean_map_univ, huniv, Multiset.map_cons, splitCoord_symm_apply_self]
        simp only [↓reduceIte]
        congr 2
        refine (Multiset.map_congr rfl fun j hj ↦ ?_).trans hrest
        have hne : j ≠ (0 : Fin N) := Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)
        simp [splitCoord_symm_apply_ne (0 : Fin N) u _ hne]
      have hm0 : posteriorMeanVec σ g
          (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, false) j then x₁ else x₀) =
          posteriorMean σ g (x₀ ::ₘ D₀) := by
        rw [← posteriorMean_map_univ, huniv, Multiset.map_cons, splitCoord_symm_apply_self]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2
      rwa [hm1, hm0] at hmid
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
    rcases hy with hy0 | hy1 <;> rcases hy' with hy'0 | hy'1
    · rw [hy0, hy'0, sub_self, extendedMahalanobis_zero]; exact bot_le
    · rw [hy0, hy'1, ← extendedMahalanobis_neg, neg_sub]; exact hpair_eval
    · rw [hy1, hy'0]; exact hpair_eval
    · rw [hy1, hy'1, sub_self, extendedMahalanobis_zero]; exact bot_le
  · intro hrep N hN
    rw [isMIDP_binaryDenoiserKernel_iff σ g hS x₀ x₁ hκ0 hκ1]
    intro i u
    exact hrep _ (binaryTupleShift_mem_replacementSensitivitySet hN σ g
      (fun _ ↦ by simp) (fun _ ↦ by simp) i u)

/-- **Exact binary record calibration on general domains (Eq. `eq:exactbinary`, singular
covariance)**: for $0 < \kappa < \log 2$ and $S \succeq 0$, every binary-valued product mechanism
on $\prod_{j=1}^N \{a_j, b_j\} \subseteq K^N$ ($N \ge 2$) satisfies $\kappa$-MI-DP if and only if
$\forall s \in \mathcal{S}_g^{\mathrm{rep}}(K),\ q_S(s) \le \psi^{-1}(\kappa)$. -/
theorem forall_isMIDP_binaryTupleDenoiserKernel_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (K : Set (EuclideanSpace ℝ (Fin d))) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    (∀ (N : ℕ), 2 ≤ N → ∀ (a b : Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ j, a j ∈ K) → (∀ j, b j ∈ K) →
        IsMIDP (binaryTupleDenoiserKernel N σ g S a b) κ) ↔
      ∀ s ∈ replacementSensitivitySet σ g K,
        extendedMahalanobis S s ≤ ENNReal.ofReal (binaryCapacityInv κ) := by
  constructor
  · intro hall s hs
    obtain ⟨D₀, hD₀, hD₀card, x₁, hx₁, x₀, hx₀, rfl⟩ :=
      (mem_replacementSensitivitySet_iff σ g K s).mp hs
    rw [deletionShift_sub_deletionShift_eq]
    let xs := D₀.toList
    have hxs : (xs : Multiset (EuclideanSpace ℝ (Fin d))) = D₀ := Multiset.coe_toList D₀
    let N := xs.length + 1
    have hN : 2 ≤ N := by
      have : xs.length = D₀.card := by rw [← hxs, Multiset.coe_card]
      omega
    let a : Fin N → EuclideanSpace ℝ (Fin d) := Fin.cases x₀ (fun k ↦ xs[k])
    let b : Fin N → EuclideanSpace ℝ (Fin d) := Fin.cases x₁ (fun k ↦ xs[k])
    have ha : ∀ j, a j ∈ K := fun j ↦ by
      cases j using Fin.cases with
      | zero => exact hx₀
      | succ k => exact hD₀ xs[k] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))
    have hb : ∀ j, b j ∈ K := fun j ↦ by
      cases j using Fin.cases with
      | zero => exact hx₁
      | succ k => exact hD₀ xs[k] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))
    let u : {k : Fin N // k ≠ 0} → Bool := fun _ ↦ false
    have hmid := (isMIDP_binaryTupleDenoiserKernel_iff σ g hS a b hκ0 hκ1).mp
      (hall N hN a b ha hb) 0 u
    have hrest : (Finset.univ.erase (0 : Fin N)).val.map
        (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, false) j then b j else a j) = D₀ := by
      have hmap_fin : (Finset.univ.erase (0 : Fin N)) =
          (Finset.univ : Finset (Fin xs.length)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j; cases j using Fin.cases <;> simp
      rw [hmap_fin, Finset.map_val, Multiset.map_map]
      have helem : ∀ k : Fin xs.length,
          (if (splitCoord (0 : Fin N)).symm (u, false) k.succ then b k.succ else a k.succ) =
            xs[k] := fun k ↦ by
        rw [splitCoord_symm_apply_ne (0 : Fin N) u false (Fin.succ_ne_zero k)]
        simp [u, a]
      have hcoe : (Finset.univ : Finset (Fin xs.length)).val.map (fun k : Fin xs.length ↦ xs[k]) =
          (xs : Multiset (EuclideanSpace ℝ (Fin d))) := by
        change Multiset.map (fun k : Fin xs.length ↦ xs[k]) ↑(List.finRange xs.length) = ↑xs
        simp [← List.ofFn_eq_map, List.ofFn_getElem]
      exact (Multiset.map_congr rfl fun k _ ↦ helem k).trans (hcoe.trans hxs)
    have huniv : (Finset.univ : Finset (Fin N)).val =
        (0 : Fin N) ::ₘ (Finset.univ.erase (0 : Fin N)).val := by
      rw [Finset.erase_val]
      exact (Multiset.cons_erase (Finset.mem_univ _)).symm
    have hm1 : posteriorMeanVec σ g
        (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, true) j then b j else a j) =
        posteriorMean σ g (x₁ ::ₘ D₀) := by
      rw [← posteriorMean_map_univ, huniv, Multiset.map_cons, splitCoord_symm_apply_self]
      simp only [↓reduceIte, b, Fin.cases_zero]
      congr 2
      refine (Multiset.map_congr rfl fun j hj ↦ ?_).trans hrest
      have hne : j ≠ (0 : Fin N) := Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)
      simp [splitCoord_symm_apply_ne (0 : Fin N) u _ hne]
    have hm0 : posteriorMeanVec σ g
        (fun j ↦ if (splitCoord (0 : Fin N)).symm (u, false) j then b j else a j) =
        posteriorMean σ g (x₀ ::ₘ D₀) := by
      rw [← posteriorMean_map_univ, huniv, Multiset.map_cons, splitCoord_symm_apply_self]
      simp only [Bool.false_eq_true, ↓reduceIte, a, Fin.cases_zero]
      congr 2
    rwa [hm1, hm0] at hmid
  · intro hrep N hN a b ha hb
    rw [isMIDP_binaryTupleDenoiserKernel_iff σ g hS a b hκ0 hκ1]
    intro i u
    exact hrep _ (binaryTupleShift_mem_replacementSensitivitySet hN σ g ha hb i u)

/-- **Exact binary record calibration for positive-definite covariance (Eq. `eq:exactbinary`)**:
for $S \succ 0$ and $0 < \kappa < \log 2$, all binary-valued product denoiser mechanisms on $K^N$
($N \ge 2$) satisfy $\kappa$-MI-DP if and only if
$\forall s \in \mathcal{S}_g^{\mathrm{rep}}(K),\ s^{\mathsf{T}} S^{-1} s \le \psi^{-1}(\kappa)$. -/
theorem forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (K : Set (EuclideanSpace ℝ (Fin d))) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2) :
    (∀ (N : ℕ), 2 ≤ N → ∀ (a b : Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ j, a j ∈ K) → (∀ j, b j ∈ K) →
        IsMIDP (binaryTupleDenoiserKernel N σ g S a b) κ) ↔
      ∀ s ∈ replacementSensitivitySet σ g K,
        ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ binaryCapacityInv κ := by
  rw [forall_isMIDP_binaryTupleDenoiserKernel_iff σ g hS.posSemidef K hκ0 hκ1]
  refine forall₂_congr fun s _ ↦ ?_
  rw [extendedMahalanobis_of_posDef hS,
    ENNReal.ofReal_le_ofReal_iff (binaryCapacityInv_pos hκ0 hκ1).le]

/-- **Add/remove sensitivity calibration $4 \rho_{\mathrm{ar}} \le \psi^{-1}(\kappa)$ for all
$N \ge 1$**: if $S \succ 0$ and every add/remove shift $s \in \mathcal{S}_g^{\mathrm{ar}}(K)$
satisfies $s^{\mathsf{T}} S^{-1} s \le \rho_{\mathrm{ar}}$ with
$4 \rho_{\mathrm{ar}} \le \psi^{-1}(\kappa)$, then for EVERY $N \ge 1$ and every binary product
alphabet $\prod_{j=1}^N \{a_j, b_j\} \subseteq K^N$, the binary Gaussian denoiser mechanism is
$\kappa$-MI-DP. -/
theorem isMIDP_binaryTupleDenoiserKernel_of_addRemove_le {N : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin d))} {ρ_ar κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2)
    (har : ∀ s ∈ addRemoveSensitivitySet σ g K, ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ ρ_ar)
    (hcal : 4 * ρ_ar ≤ binaryCapacityInv κ)
    {a b : Fin N → EuclideanSpace ℝ (Fin d)} (ha : ∀ j, a j ∈ K) (hb : ∀ j, b j ∈ K) :
    IsMIDP (binaryTupleDenoiserKernel N σ g S a b) κ := by
  rcases lt_or_eq_of_le hN with hN2 | rfl
  · have hrep := replacementSensitivitySet_mahalanobis_le σ g K hS.posSemidef har
    exact (forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff σ g hS K hκ0 hκ1).mpr
      (fun s hs ↦ (hrep s hs).trans hcal) N hN2 a b ha hb
  · rw [isMIDP_binaryTupleDenoiserKernel_iff σ g hS.posSemidef a b hκ0 hκ1]
    intro i u
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [extendedMahalanobis_of_posDef hS,
      ENNReal.ofReal_le_ofReal_iff (binaryCapacityInv_pos hκ0 hκ1).le]
    have hm1 : posteriorMeanVec σ g
        (fun j : Fin 1 ↦ if (splitCoord (0 : Fin 1)).symm (u, true) j then b j else a j) = b 0 := by
      rw [← posteriorMean_map_univ]
      have huniv : (Finset.univ : Finset (Fin 1)).val = {(0 : Fin 1)} := rfl
      rw [huniv, Multiset.map_singleton, splitCoord_symm_apply_self]
      simp [posteriorMean_singleton]
    have hm0 : posteriorMeanVec σ g
        (fun j : Fin 1 ↦ if (splitCoord (0 : Fin 1)).symm (u, false) j then b j else a j) =
        a 0 := by
      rw [← posteriorMean_map_univ]
      have huniv : (Finset.univ : Finset (Fin 1)).val = {(0 : Fin 1)} := rfl
      rw [huniv, Multiset.map_singleton, splitCoord_symm_apply_self]
      simp [posteriorMean_singleton]
    rw [hm1, hm0]
    let V : Multiset (EuclideanSpace ℝ (Fin d)) := b 0 ::ₘ a 0 ::ₘ 0
    have hVK : ∀ y ∈ V, y ∈ K := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact hb 0
      · rcases Multiset.mem_cons.mp hy' with rfl | hy''
        · exact ha 0
        · simp at hy''
    have hVcard : 2 ≤ V.card := by simp [V]
    have hs1 : deletionShift σ g V (b 0) ∈ addRemoveSensitivitySet σ g K :=
      (mem_addRemoveSensitivitySet_iff σ g K _).mpr
        ⟨V, hVK, hVcard, b 0, Multiset.mem_cons_self _ _, Or.inl rfl⟩
    have hs2 : -deletionShift σ g V (a 0) ∈ addRemoveSensitivitySet σ g K :=
      (mem_addRemoveSensitivitySet_iff σ g K _).mpr
        ⟨V, hVK, hVcard, a 0, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr rfl⟩
    have hdiff : b 0 - a 0 = deletionShift σ g V (b 0) + (-deletionShift σ g V (a 0)) := by
      have hVb : V.erase (b 0) = {a 0} := Multiset.erase_cons_head (b 0) (a 0 ::ₘ 0)
      have hVa : V.erase (a 0) = {b 0} := by
        rw [show V = a 0 ::ₘ b 0 ::ₘ 0 from (Multiset.cons_swap _ _ _).symm,
          Multiset.erase_cons_head]
        rfl
      rw [deletionShift_def, deletionShift_def, hVb, hVa, posteriorMean_singleton,
        posteriorMean_singleton]
      abel
    rw [hdiff]
    have hquad := inner_toEuclideanLin_add_le hS.inv.posSemidef
      (deletionShift σ g V (b 0)) (-deletionShift σ g V (a 0))
    linarith [har _ hs1, har _ hs2]

/-- Two-value specialization of `isMIDP_binaryTupleDenoiserKernel_of_addRemove_le` for all
$N \ge 1$. -/
theorem isMIDP_binaryDenoiserKernel_of_addRemove_le {N : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin d))} {ρ_ar κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < Real.log 2)
    (har : ∀ s ∈ addRemoveSensitivitySet σ g K, ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ ρ_ar)
    (hcal : 4 * ρ_ar ≤ binaryCapacityInv κ)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) :
    IsMIDP (binaryDenoiserKernel N σ g S x₀ x₁) κ := by
  have heq : binaryDenoiserKernel N σ g S x₀ x₁ =
      binaryTupleDenoiserKernel N σ g S (fun _ ↦ x₀) (fun _ ↦ x₁) := by
    ext c : 1
    rw [binaryDenoiserKernel_apply, binaryTupleDenoiserKernel_apply]
  rw [heq]
  exact isMIDP_binaryTupleDenoiserKernel_of_addRemove_le hN σ g hS hκ0 hκ1 har hcal
    (fun _ ↦ hx₀) (fun _ ↦ hx₁)

end ExactBinaryMIDP

end Papers.arxiv_2610_28991
