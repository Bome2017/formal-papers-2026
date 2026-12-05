module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.Example2MSE
public import Papers.arxiv_2610_13142.SGDConvergence
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Example 2 (Part III): Projected SGD Convergence, Algorithm 1, and Concrete Witness

This module completes the formalization of Example 2 (tagged-stream
$M(\lambda) + M(\lambda_{\mathrm{bg}})/GI/1$ queue with unknown background Poisson arrival rate
$\lambda_{\mathrm{bg}}$) under standard Lean axioms:

* **End-to-end `RegularityAssumptions` verification (`regularityAssumptions_bg`)**:
  combines `thm_FB_convex_region`, `lem_g_lip_bg`, and `bg_condExp_theta_MSE_of_le` on the
  compact parameter space $\Theta_\epsilon = [0, 1/\mathbb{E}[H] - \epsilon - \lambda_{\max}]$.
* **Minimizer existence/uniqueness and convergence (Proposition 9)**:
  `existsUnique_minimizer_bg`, `prop_BG_convergence` (interior $\lambda_*$), and
  `prop_BG_convergence_region` (boundary-inclusive strict-convexity convergence).
* **Closed-loop Algorithm 1 recursion (`alg_background_convergence`)**:
  adaptedness, recovery-delay invariance $d_0^{\langle k \rangle} \in [0, w]$, almost-sure finite
  recovery burn-in termination whenever recovery triggers, and almost-sure convergence
  $\lambda^{\langle k \rangle} \to \lambda_*$ under the coupled tagged-stream burn-in rule.
* **Concrete intended-domain non-vacuity witness (`exists_bg_convergence_witness`)**:
  infinite-product $M(\lambda) + M(\lambda_{\mathrm{bg}})/GI/1$ witness with $\mu_H =
  \mathrm{Exp}(2)$ and $\lambda_{\mathrm{bg}} = 1$.

## Source correspondence

* `arXiv:2610.13142v1`, Section IV-B
  and Appendix C.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal Subcriticality, Stationary-Point, and Measurability Helpers -/

private lemma bg_subcrit_data_of_le {μH : Measure ℝ}
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax lamBg ε : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg) (hε : 0 < ε)
    (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) :
    0 < ∫ h, h ∂μH ∧ (lamMax + lamBg) * ∫ h, h ∂μH < 1 ∧
      0 ≤ (∫ h, h ∂μH)⁻¹ - ε - lamMax := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := by
    refine integral_nonneg_of_ae ?_
    change ∀ᵐ u ∂μH, (0 : ℝ) ≤ u
    rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext; simp]
  have hm1_pos : 0 < ∫ h, h ∂μH := by
    refine hm1_nn.lt_of_ne' fun hz ↦ ?_
    have hinv : (∫ h, h ∂μH)⁻¹ = 0 := by rw [hz, inv_zero]
    linarith
  have hsum_lt : lamMax + lamBg < (∫ h, h ∂μH)⁻¹ := by linarith
  have hrhoMax : (lamMax + lamBg) * ∫ h, h ∂μH < 1 := by
    rwa [← lt_div_iff₀ hm1_pos, one_div]
  exact ⟨hm1_pos, hrhoMax, by linarith⟩

private lemma bg_allowableInterval_subset_subcrit {μH : Measure ℝ} {lamMin lamMax lamBg : ℝ}
    (hsupp : μH (Set.Iio 0) = 0) (hlamMin : 0 < lamMin)
    (hrhoMax : (lamMax + lamBg) * ∫ h, h ∂μH < 1) :
    allowableInterval lamMin lamMax ⊆ {lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1} := by
  intro lam hlam
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := by
    refine integral_nonneg_of_ae ?_
    change ∀ᵐ u ∂μH, (0 : ℝ) ≤ u
    rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext; simp]
  exact ⟨hlamMin.trans_le hl, (mul_le_mul_of_nonneg_right (by linarith) hm1_nn).trans_lt hrhoMax⟩

private lemma bg_regularity_stationary_interior {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg lamStar : ℝ} {κ κ' : ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlamBg : 0 ≤ lamBg)
    (hrhoMax : (lamMax + lamBg) * ∫ h, h ∂μH < 1)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval lamMin lamMax) lamStar) :
    bgGradReduced μH lamStar (bgTrueParam1 lamBg) + κ' lamStar = 0 ∧
      ∀ lam ∈ allowableInterval lamMin lamMax,
        bgGradReduced μH lam (bgTrueParam1 lamBg) + κ' lam = 0 → lam = lamStar := by
  have hSubRegion := bg_allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  have hAoI_sconv : StrictConvexOn ℝ (allowableInterval lamMin lamMax) (bgMeanAoI μH lamBg) :=
    (thm_FB_convex_region hsupp hH2 hlamBg).subset hSubRegion (convex_allowableInterval _ _)
  have hF_sconv : StrictConvexOn ℝ (allowableInterval lamMin lamMax)
      (stationaryObjective (bgMeanAoI μH lamBg) κ) := by
    rw [stationaryObjective_def]; exact hAoI_sconv.add_convexOn hκ_conv
  have hF_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt (stationaryObjective (bgMeanAoI μH lamBg) κ)
        (bgGradReduced μH lam (bgTrueParam1 lamBg) + κ' lam)
        (allowableInterval lamMin lamMax) lam := fun lam hlam ↦ by
    rw [stationaryObjective_def, bgGradReduced_trueParam1]
    exact (hasDerivAt_bgMeanAoI hsupp hH2 (hSubRegion hlam).1 hlamBg
      (hSubRegion hlam).2).hasDerivWithinAt.add (hκ_deriv lam hlam)
  have hIcc_nhds : allowableInterval lamMin lamMax ∈ 𝓝 lamStar := by
    rw [allowableInterval_eq_Icc]; exact Icc_mem_nhds hlamStar_gt hlamStar_lt
  have hZero : bgGradReduced μH lamStar (bgTrueParam1 lamBg) + κ' lamStar = 0 :=
    (hMin.isLocalMin hIcc_nhds).hasDerivAt_eq_zero
      ((hF_deriv lamStar (mem_allowableInterval_iff.mpr
        ⟨hlamStar_gt.le, hlamStar_lt.le⟩)).hasDerivAt hIcc_nhds)
  refine ⟨hZero, fun lam hlam hzero ↦ ?_⟩
  have hcoerc : ∀ x ∈ Set.Icc lamMin lamMax, x ≠ lamStar →
      0 < (x - lamStar) * (bgGradReduced μH x (bgTrueParam1 lamBg) + κ' x) := by
    refine ProbabilityTheory.pos_mul_deriv_of_strictConvexOn_isMinOn_Icc
      (allowableInterval_eq_Icc lamMin lamMax ▸ hF_sconv) ?_
      ⟨hlamStar_gt.le, hlamStar_lt.le⟩ (allowableInterval_eq_Icc lamMin lamMax ▸ hMin)
    intro x hx; rw [← allowableInterval_eq_Icc] at hx ⊢; exact hF_deriv x hx
  by_contra hne
  have hpos := hcoerc lam (allowableInterval_eq_Icc lamMin lamMax ▸ hlam) hne
  rw [hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

private lemma stronglyMeasurable_bgTruncEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μH : Measure ℝ) (lamMax ε lamBg : ℝ)
    {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ} {U : ℕ → Ω → mmg1EpochStepSpace}
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ bgTruncEstimator μH lamMax ε (lamStep k ω)
        (fun i : Fin (nStep k) ↦
          mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1)) := by
  have hlam : Measurable[ℱ (k + 1)] (lamStep k) :=
    ((hlamStep_meas k).mono (ℱ.mono k.le_succ)).measurable
  have hd : Measurable[ℱ (k + 1)] (dStep k) :=
    ((hdStep_meas k).mono (ℱ.mono k.le_succ)).measurable
  have hD : Measurable[ℱ (k + 1)]
      (fun ω (i : Fin (nStep k)) ↦
        mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1) :=
    (@measurable_pi_iff Ω _ _ (ℱ (k + 1)) _).mpr fun i ↦
      (measurable_mmg1TaggedSojournFromDelay_tuple lamBg i.1).comp
        (hd.prodMk (hlam.prodMk (hU_meas k)))
  exact ((measurable_bgTruncEstimator_prod μH lamMax ε (nStep k)).comp
    (hlam.prodMk hD)).stronglyMeasurable

private lemma continuousOn_comp_stronglyMeasurable_bg {Ω E F : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] [TopologicalSpace F]
    {K : Set E} {H : E → F} (hH : ContinuousOn H K) {f : Ω → E} (hf : StronglyMeasurable[m] f)
    (hmem : ∀ ω, f ω ∈ K) :
    StronglyMeasurable[m] (fun ω ↦ H (f ω)) := by
  let fK : Ω → ↥K := fun ω ↦ ⟨f ω, hmem ω⟩
  have hfK : StronglyMeasurable[m] fK :=
    (Embedding.comp_stronglyMeasurable_iff (m := m) Topology.IsEmbedding.subtypeVal).mp hf
  exact (continuousOn_iff_continuous_domRestrict.mp hH).comp_stronglyMeasurable hfK

private lemma continuousOn_bgSgdStep {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) (hm1 : 0 < ∫ h, h ∂μH)
    {lamMin lamMax ε : ℝ} {κ κ' : ℝ → ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam) (γ : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      sgdStep lamMin lamMax (bgGradReduced μH) κ' γ p.1 p.2)
      (allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε) := by
  have hconv : ConvexOn ℝ (Set.Icc lamMin lamMax) κ :=
    allowableInterval_eq_Icc lamMin lamMax ▸ hκ_conv
  have hderiv : ∀ x ∈ Set.Icc lamMin lamMax,
      HasDerivWithinAt κ (κ' x) (Set.Icc lamMin lamMax) x :=
    allowableInterval_eq_Icc lamMin lamMax ▸ hκ_deriv
  have hκ' : ContinuousOn κ' (allowableInterval lamMin lamMax) := by
    rw [allowableInterval_eq_Icc]
    exact (ProbabilityTheory.monotoneOn_and_continuousOn_deriv_of_convexOn_Icc hconv hderiv).2
  have hg := continuousOn_uncurry_bgGradReduced hsupp hH2 hm1 (lamMax := lamMax) hlamMin hε
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      sgdStep lamMin lamMax (bgGradReduced μH) κ' γ p.1 p.2) =
      fun p ↦ ProbabilityTheory.projIcc lamMin lamMax
        (p.1 - γ * (Function.uncurry (bgGradReduced μH) p + κ' p.1)) := by
    ext p; rw [sgdStep_apply, sgdEstGrad_apply, projAllowable_eq_projIcc]; rfl
  rw [heq]
  exact (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous.comp_continuousOn
    (continuous_fst.continuousOn.sub
      (continuousOn_const.mul (hg.add (hκ'.comp continuous_fst.continuousOn fun _ h ↦ h.1))))

/-! ### Verification of Regularity Assumptions and Proposition 9 -/

/-- Complete verification of `RegularityAssumptions` for Example 2 under
$\lambda_{\mathrm{bg}} + \lambda_{\max} \le 1/\mathbb{E}[H] - \epsilon$,
$\mathbb{E}[H^2] < \infty$, and an interior minimizer $\lambda_* \in (\lambda_{\min},
\lambda_{\max})$. -/
theorem regularityAssumptions_bg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w ε lamStar : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U : ℕ → Ω → mmg1EpochStepSpace}
    (hlamMin : 0 < lamMin) (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w) (hε : 0 < ε)
    (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε)
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hdStep_mem : ∀ k ω, dStep k ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P)
    (hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P) :
    RegularityAssumptions 1 P lamMin lamMax (bgMeanAoI μH lamBg) κ κ' (bgGradReduced μH)
      (bgParamSpace μH lamMax ε) (fun _ ↦ bgTrueParam1 lamBg) lamStar ℱ lamStep
      (fun k ω ↦ bgTruncEstimator μH lamMax ε (lamStep k ω)
        (fun i : Fin (nStep k) ↦
          mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1))
      nStep := by
  have hlam_lt : lamMin < lamMax := hlamStar_gt.trans hlamStar_lt
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn⟩ :=
    bg_subcrit_data_of_le hsupp hlamMin hlam_lt.le hlamBg hε hle
  have hSubRegion := bg_allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  obtain ⟨hZero, hUnique⟩ := bg_regularity_stationary_interior hsupp hH2 hlamMin hlamBg
    hrhoMax hκ_conv hκ_deriv hlamStar_gt hlamStar_lt hMin
  obtain ⟨C₂, hC₂_pos, hCondMSE⟩ := bg_condExp_theta_MSE_of_le hsupp hH2 hlamMin hlam_lt.le
    hlamBg hw hε hle hnStep_pos hlamStep_meas hlamStep_mem hdStep_meas hdStep_mem
    hU_meas hU_law hU_indep
  have hθHat_meas := stronglyMeasurable_bgTruncEstimator ℱ μH lamMax ε lamBg
    (nStep := nStep) hlamStep_meas hdStep_meas hU_meas
  exact
    { hlam_pos := hlamMin, hlam_lt := hlam_lt, hκ_mono := hκ_mono, hκ_conv := hκ_conv,
      hκ_deriv := hκ_deriv,
      hAoI_contDiff := (contDiffOn_bgMeanAoI hsupp hH2 hlamBg).mono hSubRegion,
      hθ_mem := fun _ _ ↦ bgTrueParam1_mem_bgParamSpace hlamBg (by linarith),
      hAoI_grad := fun lam hlam ↦ by
        rw [bgGradReduced_trueParam1]
        exact (hasDerivAt_bgMeanAoI hsupp hH2 (hSubRegion hlam).1 hlamBg
          (hSubRegion hlam).2).hasDerivWithinAt,
      hlamStar_mem := mem_allowableInterval_iff.mpr ⟨hlamStar_gt.le, hlamStar_lt.le⟩,
      hlamStar_zero := hZero, hlamStar_unique := hUnique,
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_uncurry_bgGradReduced hsupp hH2 hm1_pos hlamMin hε)).measurable,
      hLips := lem_g_lip_bg hsupp hH2 hm1_pos hlamMin hε,
      hlamStep_meas := hlamStep_meas, hlamStep_mem := hlamStep_mem,
      hθHat_meas := hθHat_meas,
      hθHat_mem := fun _ _ ↦ bgTruncEstimator_mem_bgParamSpace hBgMax_nn _ _,
      hnStep_pos := hnStep_pos,
      hMSE_int := fun k ↦ (hCondMSE k).1,
      hMSE := ⟨C₂, hC₂_pos, fun k ↦ (hCondMSE k).2⟩ }

/-- Existence and uniqueness of the optimal generation rate
$\lambda_* \in [\lambda_{\min}, \lambda_{\max}]$ in Example 2. -/
theorem existsUnique_minimizer_bg {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg : ℝ} {κ κ' : ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hlam_le : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg)
    (hrhoMax : (lamMax + lamBg) * ∫ h, h ∂μH < 1)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam) :
    ∃! lamStar, lamStar ∈ allowableInterval lamMin lamMax ∧
      IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
        (allowableInterval lamMin lamMax) lamStar := by
  have hSubRegion := bg_allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  exact existsUnique_isMinOn_stationaryObjective_of_strictConvexOn hlam_le
    ((contDiffOn_bgMeanAoI hsupp hH2 hlamBg).mono hSubRegion).continuousOn
    ((thm_FB_convex_region hsupp hH2 hlamBg).subset hSubRegion (convex_allowableInterval _ _))
    hκ_conv hκ_deriv

/-- **Proposition 9**: under $\lambda_{\min} < \lambda_* <
\lambda_{\max}$, $\lambda_{\mathrm{bg}} + \lambda_{\max} < 1/\mathbb{E}[H] - \epsilon$, and
$\mathbb{E}[H^2] < \infty$, the projected SGD iterates for Example 2 converge almost surely to
$\lambda_*$. -/
theorem prop_BG_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U : ℕ → Ω → mmg1EpochStepSpace}
    (hlamMin : 0 < lamMin) (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w) (hε : 0 < ε)
    (hlt : lamBg + lamMax < (∫ h, h ∂μH)⁻¹ - ε)
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hdStep_mem : ∀ k ω, dStep k ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P)
    (hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax (bgGradReduced μH) κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (bgTruncEstimator μH lamMax ε (lamStep k ω)
          (fun i : Fin (nStep k) ↦
            mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  have hReg := regularityAssumptions_bg hsupp hH2 hlamMin hlamStar_gt hlamStar_lt hlamBg hw hε
    hlt.le hκ_mono hκ_conv hκ_deriv hMin hnStep_pos hlamStep_meas hlamStep_mem hdStep_meas
    hdStep_mem hU_meas hU_law hU_indep
  exact thm_SGD_convergence_2 hReg hMin hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

/-- Boundary-inclusive strict-convexity convergence theorem for Example 2: almost-sure
convergence $\lambda^{\langle k \rangle} \to \lambda_*$ for any constrained minimizer
$\lambda_* \in [\lambda_{\min}, \lambda_{\max}]$ under $\lambda_{\mathrm{bg}} +
\lambda_{\max} \le 1/\mathbb{E}[H] - \epsilon$. -/
theorem prop_BG_convergence_region {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U : ℕ → Ω → mmg1EpochStepSpace}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w)
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hdStep_mem : ∀ k ω, dStep k ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P)
    (hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax (bgGradReduced μH) κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (bgTruncEstimator μH lamMax ε (lamStep k ω)
          (fun i : Fin (nStep k) ↦
            mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn⟩ :=
    bg_subcrit_data_of_le hsupp hlamMin hlam_lt.le hlamBg hε hle
  have hSubRegion := bg_allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  obtain ⟨C₂, hC₂_pos, hCondMSE⟩ := bg_condExp_theta_MSE_of_le hsupp hH2 hlamMin hlam_lt.le
    hlamBg hw hε hle hnStep_pos hlamStep_meas hlamStep_mem hdStep_meas hdStep_mem
    hU_meas hU_law hU_indep
  have hθHat_meas := stronglyMeasurable_bgTruncEstimator ℱ μH lamMax ε lamBg
    (nStep := nStep) hlamStep_meas hdStep_meas hU_meas
  exact thm_SGD_convergence_of_strictConvexOn hlam_lt hκ_conv hκ_deriv
    ((contDiffOn_bgMeanAoI hsupp hH2 hlamBg).mono hSubRegion)
    ((thm_FB_convex_region hsupp hH2 hlamBg).subset hSubRegion (convex_allowableInterval _ _))
    (fun _ _ ↦ bgTrueParam1_mem_bgParamSpace hlamBg (by linarith))
    (fun lam hlam ↦ by
      rw [bgGradReduced_trueParam1]
      exact (hasDerivAt_bgMeanAoI hsupp hH2 (hSubRegion hlam).1 hlamBg
        (hSubRegion hlam).2).hasDerivWithinAt)
    hlamStar_mem hMin
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_uncurry_bgGradReduced hsupp hH2 hm1_pos hlamMin hε)).measurable
    (lem_g_lip_bg hsupp hH2 hm1_pos hlamMin hε) hlamStep_meas hlamStep_mem hθHat_meas
    (fun _ _ ↦ bgTruncEstimator_mem_bgParamSpace hBgMax_nn _ _)
    (fun k ↦ (hCondMSE k).1) ⟨C₂, hC₂_pos, fun k ↦ (hCondMSE k).2⟩
    hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

/-! ### Closed-Loop Algorithm 1 Convergence -/

private lemma indep_sup_comap_of_hasLaw_prod_indep {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α}
    [IsProbabilityMeasure ν] {mF : MeasurableSpace Ω} (hmF : mF ≤ mΩ)
    {U V : Ω → α} (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (hUV_law : HasLaw (fun ω ↦ (U ω, V ω)) (ν.prod ν) P)
    (hUV_indep : ProbabilityTheory.Indep mF
      (MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance) P) :
    HasLaw U ν P ∧ HasLaw V ν P ∧
      ProbabilityTheory.Indep mF (MeasurableSpace.comap U inferInstance) P ∧
      ProbabilityTheory.Indep mF (MeasurableSpace.comap V inferInstance) P ∧
      IndepFun U V P ∧
      ProbabilityTheory.Indep (mF ⊔ MeasurableSpace.comap U inferInstance)
        (MeasurableSpace.comap V inferInstance) P := by
  let _ : MeasurableSpace Ω := mΩ
  let mU := MeasurableSpace.comap U inferInstance
  let mV := MeasurableSpace.comap V inferInstance
  have hU_law : HasLaw U ν P := ⟨hU.aemeasurable, by
    rw [show U = Prod.fst ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      ← Measure.map_map measurable_fst (hU.prodMk hV), hUV_law.map_eq, Measure.map_fst_prod]
    simp⟩
  have hV_law : HasLaw V ν P := ⟨hV.aemeasurable, by
    rw [show V = Prod.snd ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      ← Measure.map_map measurable_snd (hU.prodMk hV), hUV_law.map_eq, Measure.map_snd_prod]
    simp⟩
  have hU_indep : ProbabilityTheory.Indep mF mU P :=
    ProbabilityTheory.indep_of_indep_of_le_right hUV_indep
      fun _ ⟨B, hB, h⟩ ↦ ⟨Prod.fst ⁻¹' B, measurable_fst hB, h⟩
  have hV_indep : ProbabilityTheory.Indep mF mV P :=
    ProbabilityTheory.indep_of_indep_of_le_right hUV_indep
      fun _ ⟨C, hC, h⟩ ↦ ⟨Prod.snd ⁻¹' C, measurable_snd hC, h⟩
  have hUV_indepFun : IndepFun U V P :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr
      (by rw [hUV_law.map_eq, hU_law.map_eq, hV_law.map_eq])
  let p₁ : Set (Set Ω) :=
    {s | ∃ A : Set Ω, MeasurableSet[mF] A ∧ ∃ B : Set α, MeasurableSet B ∧ A ∩ U ⁻¹' B = s}
  let p₂ : Set (Set Ω) := {s | MeasurableSet[mV] s}
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hp₂_pi : IsPiSystem p₂ := fun _ hs₁ _ hs₂ _ ↦ @MeasurableSet.inter Ω mV _ _ hs₁ hs₂
  have hgen₁ : mF ⊔ mU = MeasurableSpace.generateFrom p₁ := le_antisymm
    (sup_le
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨A, hA, Set.univ, MeasurableSet.univ, by simp⟩)
      (fun _ ⟨B, hB, h⟩ ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, MeasurableSet.univ, B, hB, by simpa⟩))
    (MeasurableSpace.generateFrom_le fun _ ⟨A, hA, B, hB, h⟩ ↦
      h ▸ @MeasurableSet.inter Ω (mF ⊔ mU) _ _ ((le_sup_left : mF ≤ mF ⊔ mU) A hA)
        ((le_sup_right : mU ≤ mF ⊔ mU) _ ⟨B, hB, rfl⟩))
  have hgen₂ : mV = MeasurableSpace.generateFrom p₂ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω mV).symm
  have hIndSets : IndepSets p₁ p₂ P := by
    rw [IndepSets_iff]
    rintro _ _ ⟨A, hA, B, hB, rfl⟩ ⟨C, hC, rfl⟩
    have hE1 : MeasurableSet[mU] (U ⁻¹' B) := ⟨B, hB, rfl⟩
    have hE2 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, V ω)) inferInstance]
        ((fun ω ↦ (U ω, V ω)) ⁻¹' (B ×ˢ C)) := ⟨B ×ˢ C, hB.prod hC, rfl⟩
    have hinter_eq : (A ∩ U ⁻¹' B) ∩ V ⁻¹' C =
        A ∩ (fun ω ↦ (U ω, V ω)) ⁻¹' (B ×ˢ C) := by
      ext ω; simp [and_assoc]
    rw [hinter_eq, (hUV_indep.indepSet_of_measurableSet hA hE2).measure_inter_eq_mul,
      (hU_indep.indepSet_of_measurableSet hA hE1).measure_inter_eq_mul]
    have hP_BC : P ((fun ω ↦ (U ω, V ω)) ⁻¹' (B ×ˢ C)) = ν B * ν C := by
      rw [← Measure.map_apply (hU.prodMk hV) (hB.prod hC), hUV_law.map_eq, Measure.prod_prod]
    have hP_B : P (U ⁻¹' B) = ν B := by rw [← Measure.map_apply hU hB, hU_law.map_eq]
    have hP_C : P (V ⁻¹' C) = ν C := by rw [← Measure.map_apply hV hC, hV_law.map_eq]
    rw [hP_BC, hP_B, hP_C, mul_assoc]
  have hSup_indep : ProbabilityTheory.Indep (mF ⊔ mU) mV P :=
    IndepSets.indep (sup_le hmF hU.comap_le) hV.comap_le hp₁_pi hp₂_pi hgen₁ hgen₂ hIndSets
  exact ⟨hU_law, hV_law, hU_indep, hV_indep, hUV_indepFun, hSup_indep⟩

private lemma ae_exists_recovery_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {w lamMin lamBg : ℝ}
    (hw_pos : 0 < μH (Set.Iic w)) (hlamMin : 0 < lamMin) (hlamBg : 0 ≤ lamBg)
    (hrho : mg1TrafficIntensity (lamMin + lamBg) μH < 1) {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[m] X)
    {V : Ω → mmg1EpochStepSpace} (hV : Measurable[mΩ] V)
    (hV_law : HasLaw V (mmg1BaseLaw μH) P)
    (hIndep : ProbabilityTheory.Indep m (MeasurableSpace.comap V inferInstance) P) :
    ∀ᵐ ω ∂P, w < X ω →
      ∃ j : ℕ, mmg1TaggedSojournFromDelay (X ω) lamMin lamBg (V ω) j ≤ w := by
  let _ : MeasurableSpace Ω := mΩ
  have _ : IsProbabilityMeasure (mmg1BaseLaw μH) := isProbabilityMeasure_mmg1BaseLaw μH
  have hXmΩ : Measurable[mΩ] X := hX.mono hm le_rfl
  have hIndXV : IndepFun X V P := (ProbabilityTheory.IndepFun_iff_Indep X V P).mpr
    (ProbabilityTheory.indep_of_indep_of_le_left hIndep hX.comap_le)
  have hmap_prod : P.map (fun ω ↦ (X ω, V ω)) = (P.map X).prod (mmg1BaseLaw μH) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXmΩ.aemeasurable hV.aemeasurable).mp hIndXV,
      hV_law.map_eq]
  let Bad : Set (ℝ × mmg1EpochStepSpace) :=
    {p | ∀ j : ℕ, w < mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 j}
  have hBad_meas : MeasurableSet Bad := by
    rw [show Bad = ⋂ j : ℕ, {p : ℝ × mmg1EpochStepSpace |
        w < mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 j} by ext; simp [Bad]]
    exact MeasurableSet.iInter fun j ↦ ((measurable_mmg1TaggedSojournFromDelay_prod j).comp
      (measurable_fst.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_snd)))) measurableSet_Ioi
  have hP_bad : P ((fun ω ↦ (X ω, V ω)) ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply (hXmΩ.prodMk hV) hBad_meas, hmap_prod, Measure.prod_apply hBad_meas]
    have hzero (d₀ : ℝ) : (mmg1BaseLaw μH) (Prod.mk d₀ ⁻¹' Bad) = 0 := by
      have hae := ae_exists_mmg1TaggedSojournFromDelay_le hsupp hH1 hw_pos hlamMin hlamBg hrho d₀
      rw [ae_iff] at hae; convert hae using 2; ext v; simp [Bad]
    simp [hzero]
  have hae : ∀ᵐ ω ∂P, ∃ j : ℕ, mmg1TaggedSojournFromDelay (X ω) lamMin lamBg (V ω) j ≤ w := by
    rw [ae_iff]; convert hP_bad using 2; ext ω; simp [Bad]
  exact hae.mono fun _ h _ ↦ h

/-- **Algorithm 1 closed-loop convergence**: given $\mathcal{F}_0$-
measurable initial rate $\lambda^{\langle 0 \rangle} \in \mathcal{L}$ and initial delay
$d_0^{\langle 0 \rangle} \in [0, w]$ ($w > 0$ with $\mu_H([0, w]) > 0$), together with
independent epoch driving pairs $(U^{\langle k \rangle}, V^{\langle k \rangle})$ of product
law `mmg1BaseLaw μH × mmg1BaseLaw μH` updating both the projected SGD iterate
$\lambda^{\langle k + 1 \rangle}$ (using tagged sojourn times) and the post-recovery initial
delay `bgNextInitDelay w lamMin lamBg`, all iterates remain adapted and feasible
($d_0^{\langle k \rangle} \in [0, w]$, $\lambda^{\langle k \rangle} \in \mathcal{L}$),
recovery terminates almost surely in finitely many packets whenever triggered, and
$\lambda^{\langle k \rangle} \to \lambda_*$ almost surely. -/
theorem alg_background_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U V : ℕ → Ω → mmg1EpochStepSpace}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 < w)
    (hw_pos : 0 < μH (Set.Iic w))
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep0_meas : StronglyMeasurable[ℱ 0] (lamStep 0))
    (hlamStep0_mem : ∀ ω, lamStep 0 ω ∈ allowableInterval lamMin lamMax)
    (hdStep0_meas : StronglyMeasurable[ℱ 0] (dStep 0))
    (hdStep0_mem : ∀ ω, dStep 0 ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hV_meas : ∀ k, Measurable[ℱ (k + 1)] (V k))
    (hUV_law : ∀ k, HasLaw (fun ω ↦ (U k ω, V k ω))
      ((mmg1BaseLaw μH).prod (mmg1BaseLaw μH)) P)
    (hUV_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω ↦ (U k ω, V k ω)) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hLamIter : ∀ k ω, lamStep (k + 1) ω =
      sgdStep lamMin lamMax (bgGradReduced μH) κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (bgTruncEstimator μH lamMax ε (lamStep k ω)
          (fun i : Fin (nStep k) ↦
            mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1)))
    (hDelayIter : ∀ k ω, dStep (k + 1) ω =
      bgNextInitDelay w lamMin lamBg
        (mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) (nStep k - 1))
        (V k ω)) :
    (∀ k, StronglyMeasurable[ℱ k] (lamStep k)) ∧
      (∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax) ∧
      (∀ k, StronglyMeasurable[ℱ k] (dStep k)) ∧
      (∀ k ω, dStep k ω ∈ Set.Icc 0 w) ∧
      (∀ k, ∀ᵐ ω ∂P,
        w < mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) (nStep k - 1) →
          ∃ m : ℕ, mmg1TaggedSojournFromDelay
            (mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) (nStep k - 1))
            lamMin lamBg (V k ω) m ≤ w) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar)) := by
  have _ : IsProbabilityMeasure (mmg1BaseLaw μH) := isProbabilityMeasure_mmg1BaseLaw μH
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn⟩ :=
    bg_subcrit_data_of_le hsupp hlamMin hlam_lt.le hlamBg hε hle
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  have hUV_unpack (k : ℕ) :=
    indep_sup_comap_of_hasLaw_prod_indep (ℱ.le k) ((hU_meas k).mono (ℱ.le (k + 1)) le_rfl)
      ((hV_meas k).mono (ℱ.le (k + 1)) le_rfl) (hUV_law k) (hUV_indep k)
  have hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P := fun k ↦ (hUV_unpack k).1
  have hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P := fun k ↦ (hUV_unpack k).2.2.1
  have hInv : ∀ k,
      StronglyMeasurable[ℱ k] (lamStep k) ∧
        (∀ ω, lamStep k ω ∈ allowableInterval lamMin lamMax) ∧
        StronglyMeasurable[ℱ k] (dStep k) ∧
        (∀ ω, dStep k ω ∈ Set.Icc 0 w) := by
    intro k
    induction k with
    | zero => exact ⟨hlamStep0_meas, hlamStep0_mem, hdStep0_meas, hdStep0_mem⟩
    | succ m ih =>
      obtain ⟨ih_lam_meas, ih_lam_mem, ih_d_meas, _⟩ := ih
      have hlam_m1 : Measurable[ℱ (m + 1)] (lamStep m) :=
        ((ih_lam_meas).mono (ℱ.mono m.le_succ)).measurable
      have hd_m1 : Measurable[ℱ (m + 1)] (dStep m) :=
        ((ih_d_meas).mono (ℱ.mono m.le_succ)).measurable
      have hD_meas : Measurable[ℱ (m + 1)]
          (fun ω (i : Fin (nStep m)) ↦
            mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) i.1) :=
        (@measurable_pi_iff Ω _ _ (ℱ (m + 1)) _).mpr fun i ↦
          (measurable_mmg1TaggedSojournFromDelay_tuple lamBg i.1).comp
            (hd_m1.prodMk (hlam_m1.prodMk (hU_meas m)))
      have hθHat_m : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ bgTruncEstimator μH lamMax ε (lamStep m ω)
            (fun i : Fin (nStep m) ↦
              mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) i.1)) :=
        ((measurable_bgTruncEstimator_prod μH lamMax ε (nStep m)).comp
          (hlam_m1.prodMk hD_meas)).stronglyMeasurable
      have hPair_sm : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ (lamStep m ω, bgTruncEstimator μH lamMax ε (lamStep m ω)
            (fun i : Fin (nStep m) ↦
              mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) i.1))) :=
        (ih_lam_meas.mono (ℱ.mono m.le_succ)).prodMk hθHat_m
      have hLam_succ_meas : StronglyMeasurable[ℱ (m + 1)] (lamStep (m + 1)) := by
        have hstep_sm := continuousOn_comp_stronglyMeasurable_bg
          (continuousOn_bgSgdStep hsupp hH2 hm1_pos hlamMin hε hκ_conv hκ_deriv
            (sgdStepSize c₁ α m))
          hPair_sm fun ω ↦
            ⟨ih_lam_mem ω, bgTruncEstimator_mem_bgParamSpace hBgMax_nn _ _⟩
        rwa [show (fun ω ↦ sgdStep lamMin lamMax (bgGradReduced μH) κ' (sgdStepSize c₁ α m)
            (lamStep m ω) (bgTruncEstimator μH lamMax ε (lamStep m ω)
              (fun i : Fin (nStep m) ↦
                mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) i.1))) =
            lamStep (m + 1) from funext fun ω ↦ (hLamIter m ω).symm] at hstep_sm
      have hLam_succ_mem : ∀ ω, lamStep (m + 1) ω ∈ allowableInterval lamMin lamMax := fun ω ↦ by
        rw [hLamIter m ω]
        exact sgdStep_mem_allowableInterval hlam_lt.le _ _ _ _ _
      have hLast_meas : Measurable[ℱ (m + 1)]
          (fun ω ↦ mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω)
            (nStep m - 1)) :=
        (measurable_mmg1TaggedSojournFromDelay_tuple lamBg (nStep m - 1)).comp
          (hd_m1.prodMk (hlam_m1.prodMk (hU_meas m)))
      have hd_succ_meas : StronglyMeasurable[ℱ (m + 1)] (dStep (m + 1)) := by
        have hrec := ((measurable_bgNextInitDelay_prod w lamMin lamBg).comp
          (hLast_meas.prodMk (hV_meas m))).stronglyMeasurable
        change StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ bgNextInitDelay w lamMin lamBg
          (mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) (nStep m - 1))
          (V m ω)) at hrec
        rwa [show (fun ω ↦ bgNextInitDelay w lamMin lamBg
            (mmg1TaggedSojournFromDelay (dStep m ω) (lamStep m ω) lamBg (U m ω) (nStep m - 1))
            (V m ω)) = dStep (m + 1) from funext fun ω ↦ (hDelayIter m ω).symm] at hrec
      have hd_succ_mem : ∀ ω, dStep (m + 1) ω ∈ Set.Icc 0 w := fun ω ↦ by
        rw [hDelayIter m ω]
        exact bgNextInitDelay_mem_Icc (mmg1TaggedSojournFromDelay_nonneg _ _ _ _ _) hw.le _
      exact ⟨hLam_succ_meas, hLam_succ_mem, hd_succ_meas, hd_succ_mem⟩
  have hrho_min : mg1TrafficIntensity (lamMin + lamBg) μH < 1 := by
    rw [mg1TrafficIntensity_def]
    exact (mul_le_mul_of_nonneg_right (by linarith) hm1_pos.le).trans_lt hrhoMax
  have hRecTerm : ∀ k, ∀ᵐ ω ∂P,
      w < mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) (nStep k - 1) →
        ∃ m : ℕ, mmg1TaggedSojournFromDelay
          (mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) (nStep k - 1))
          lamMin lamBg (V k ω) m ≤ w := fun k ↦ by
    let mFkU := ℱ k ⊔ MeasurableSpace.comap (U k) inferInstance
    have hmFkU : mFkU ≤ mΩ :=
      sup_le (ℱ.le k) ((hU_meas k).mono (ℱ.le (k + 1)) le_rfl).comap_le
    have hd_sup : Measurable[mFkU] (dStep k) :=
      (hInv k).2.2.1.measurable.mono (le_sup_left : ℱ k ≤ mFkU) le_rfl
    have hlam_sup : Measurable[mFkU] (lamStep k) :=
      (hInv k).1.measurable.mono (le_sup_left : ℱ k ≤ mFkU) le_rfl
    have hU_sup : Measurable[mFkU] (U k) :=
      (comap_measurable (U k)).mono
        (le_sup_right : MeasurableSpace.comap (U k) inferInstance ≤ mFkU) le_rfl
    have hDlast_meas : Measurable[mFkU]
        (fun ω ↦ mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω)
          (nStep k - 1)) :=
      (measurable_mmg1TaggedSojournFromDelay_tuple lamBg (nStep k - 1)).comp
        (hd_sup.prodMk (hlam_sup.prodMk hU_sup))
    exact ae_exists_recovery_of_indep hsupp hH1 hw_pos hlamMin hlamBg hrho_min hmFkU hDlast_meas
      ((hV_meas k).mono (ℱ.le (k + 1)) le_rfl) (hUV_unpack k).2.1 (hUV_unpack k).2.2.2.2.2
  have hConv := prop_BG_convergence_region hsupp hH2 hlamMin hlam_lt hlamBg hw.le hε hle
    hκ_conv hκ_deriv hlamStar_mem hMin (fun k ↦ (hInv k).1) (fun k ↦ (hInv k).2.1)
    (fun k ↦ (hInv k).2.2.1) (fun k ↦ (hInv k).2.2.2) hU_meas hU_law hU_indep
    hc₁ hα_gt hα_le hc₂ hβ hnStep fun k ↦ Filter.Eventually.of_forall (hLamIter k)
  exact ⟨fun k ↦ (hInv k).1, fun k ↦ (hInv k).2.1, fun k ↦ (hInv k).2.2.1,
    fun k ↦ (hInv k).2.2.2, hRecTerm, hConv⟩

/-! ### Concrete Intended-Domain Tagged-Stream $M+M/GI/1$ Non-Vacuity Witness -/

private def bgWitnessBlock : ℕ → Type
  | 0 => Unit
  | _ + 1 => mmg1EpochStepSpace × mmg1EpochStepSpace

private local instance instMeasurableSpaceBgWitnessBlock :
    (m : ℕ) → MeasurableSpace (bgWitnessBlock m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | _ + 1 => inferInstanceAs (MeasurableSpace (mmg1EpochStepSpace × mmg1EpochStepSpace))

private noncomputable def bgWitnessBlockMeasure : (m : ℕ) → Measure (bgWitnessBlock m)
  | 0 => Measure.dirac ()
  | _ + 1 => (mmg1BaseLaw (expMeasure 2)).prod (mmg1BaseLaw (expMeasure 2))

private local instance instIsProbBgWitnessBlock (m : ℕ) :
    IsProbabilityMeasure (bgWitnessBlockMeasure m) := by
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure zero_lt_two
  have _ : IsProbabilityMeasure (mmg1BaseLaw (expMeasure 2)) :=
    isProbabilityMeasure_mmg1BaseLaw (expMeasure 2)
  cases m with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k => exact Measure.prod.instIsProbabilityMeasure _ _

private noncomputable def bgWitnessState (c : ℝ) :
    ℕ → ((m : ℕ) → bgWitnessBlock m) → ℝ × ℝ
  | 0, _ => (2 / 3, 0)
  | k + 1, ω =>
    let lam := (bgWitnessState c k ω).1
    let d := (bgWitnessState c k ω).2
    let D : Fin (sgdSampleCount 1 2 k) → ℝ :=
      fun i ↦ mmg1TaggedSojournFromDelay d lam 1 (ω (k + 1)).1 i.1
    (sgdStep (1 / 5) (3 / 4) (bgGradReduced (expMeasure 2)) (fun _ ↦ c) (sgdStepSize 1 1 k) lam
        (bgTruncEstimator (expMeasure 2) (3 / 4) (1 / 8) lam D),
      bgNextInitDelay 1 (1 / 5) 1
        (mmg1TaggedSojournFromDelay d lam 1 (ω (k + 1)).1 (sgdSampleCount 1 2 k - 1))
        (ω (k + 1)).2)

/-- Concrete intended-domain non-vacuity witness for `prop_BG_convergence` and
`alg_background_convergence`: on an infinite product probability space of coupled tagged-stream
epoch driving pairs `(U k, V k)` of law `(mmg1BaseLaw μH).prod (mmg1BaseLaw μH)` under
service-time law $\mu_H = \mathrm{Exp}(2)$ and background arrival rate $\lambda_{\mathrm{bg}} = 1$,
allowable rate interval $\mathcal{L} = [1/5, 3/4]$, $\epsilon = 1/8$, recovery threshold $w = 1$
(with $\mu_H([0, 1]) > 0$), positive linear generation cost $\kappa(\lambda) = c\,\lambda$ matching
$-g^\circ(3/10; 1) > 0$, unique interior minimizer $\lambda_* = 3/10 \in (1/5, 3/4)$, natural block
filtration `Filtration.piLE`, initial rate $\lambda^{\langle 0 \rangle} = 2/3 \ne 3/10$, and
initial delay $d_0^{\langle 0 \rangle} = 0$, all hypotheses of `prop_BG_convergence` and
`alg_background_convergence` hold jointly, recovery terminates almost surely whenever triggered, and
$\lambda^{\langle k \rangle} \to 3/10$ almost surely. -/
theorem exists_bg_convergence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (lamStep dStep : ℕ → Ω → ℝ) (U V : ℕ → Ω → mmg1EpochStepSpace),
      let μH : Measure ℝ := ProbabilityTheory.expMeasure 2
      let lamBg : ℝ := 1
      let c : ℝ := -bgGradScalar μH (3 / 10) lamBg
      let κ : ℝ → ℝ := fun lam ↦ c * lam
      let κ' : ℝ → ℝ := fun _ ↦ c
      let ε : ℝ := 1 / 8
      let w : ℝ := 1
      μH (Set.Iio 0) = 0 ∧
      0 < μH (Set.Iic w) ∧
      MemLp id 2 μH ∧
      lamBg + 3 / 4 < (∫ h, h ∂μH)⁻¹ - ε ∧
      0 < c ∧
      StrictConvexOn ℝ (allowableInterval (1 / 5) (3 / 4)) (bgMeanAoI μH lamBg) ∧
      bgGradReduced μH (3 / 10) (bgTrueParam1 lamBg) + κ' (3 / 10) = 0 ∧
      (∀ lam ∈ allowableInterval (1 / 5) (3 / 4),
        bgGradReduced μH lam (bgTrueParam1 lamBg) + κ' lam = 0 → lam = 3 / 10) ∧
      IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
        (allowableInterval (1 / 5) (3 / 4)) (3 / 10) ∧
      (∀ k, StronglyMeasurable[ℱ k] (lamStep k)) ∧
      (∀ k ω, lamStep k ω ∈ allowableInterval (1 / 5) (3 / 4)) ∧
      (∀ ω, lamStep 0 ω = 2 / 3) ∧
      (∀ k, StronglyMeasurable[ℱ k] (dStep k)) ∧
      (∀ k ω, dStep k ω ∈ Set.Icc 0 w) ∧
      (∀ ω, dStep 0 ω = 0) ∧
      (∀ k, Measurable[ℱ (k + 1)] (U k)) ∧
      (∀ k, HasLaw (U k) (mmg1BaseLaw μH) P) ∧
      (∀ k, ProbabilityTheory.Indep (ℱ k) (MeasurableSpace.comap (U k) inferInstance) P) ∧
      (∀ k, Measurable[ℱ (k + 1)] (V k)) ∧
      (∀ k, HasLaw (V k) (mmg1BaseLaw μH) P) ∧
      (∀ k, IndepFun (U k) (V k) P) ∧
      (∀ k, HasLaw (fun ω ↦ (U k ω, V k ω))
        ((mmg1BaseLaw μH).prod (mmg1BaseLaw μH)) P) ∧
      (∀ k, ProbabilityTheory.Indep (ℱ k)
        (MeasurableSpace.comap (fun ω ↦ (U k ω, V k ω)) inferInstance) P) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep (1 / 5) (3 / 4) (bgGradReduced μH) κ' (sgdStepSize 1 1 k) (lamStep k ω)
          (bgTruncEstimator μH (3 / 4) ε (lamStep k ω)
            (fun i : Fin (sgdSampleCount 1 2 k) ↦
              mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1))) ∧
      (∀ k ω, dStep (k + 1) ω =
        bgNextInitDelay w (1 / 5) lamBg
          (mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω)
            (sgdSampleCount 1 2 k - 1))
          (V k ω)) ∧
      (∀ k, ∀ᵐ ω ∂P,
        w < mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω)
          (sgdSampleCount 1 2 k - 1) →
          ∃ m : ℕ, mmg1TaggedSojournFromDelay
            (mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω)
              (sgdSampleCount 1 2 k - 1))
            (1 / 5) lamBg (V k ω) m ≤ w) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 (3 / 10))) := by
  let Ω := (m : ℕ) → bgWitnessBlock m
  let P : Measure Ω := Measure.infinitePi bgWitnessBlockMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    Filtration.piLE (X := bgWitnessBlock)
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 2
  have : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure zero_lt_two
  have : IsProbabilityMeasure (mmg1BaseLaw μH) := isProbabilityMeasure_mmg1BaseLaw μH
  let lamBg : ℝ := 1
  let c : ℝ := -bgGradScalar μH (3 / 10) lamBg
  let κ : ℝ → ℝ := fun lam ↦ c * lam
  let κ' : ℝ → ℝ := fun _ ↦ c
  let ε : ℝ := 1 / 8
  let w : ℝ := 1
  let U : ℕ → Ω → mmg1EpochStepSpace := fun k ω ↦ (ω (k + 1)).1
  let V : ℕ → Ω → mmg1EpochStepSpace := fun k ω ↦ (ω (k + 1)).2
  let lamStep : ℕ → Ω → ℝ := fun k ω ↦ (bgWitnessState c k ω).1
  let dStep : ℕ → Ω → ℝ := fun k ω ↦ (bgWitnessState c k ω).2
  have hsupp : μH (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt_of_ge hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 2))
  have hw_pos : 0 < μH (Set.Iic w) := by
    rw [show Set.Iic w = (Set.Ioi w)ᶜ from Set.compl_Ioi.symm,
      prob_compl_eq_one_sub measurableSet_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_two w]
    dsimp only [w]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd zero_le_one h), tsub_pos_iff_lt,
      ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hH2 : MemLp id 2 μH := memLp_id_expMeasure zero_lt_two
  have hm1 : ∫ h, h ∂μH = 1 / 2 := (integral_id_expMeasure zero_lt_two).trans (by norm_num)
  have hm2 : ∫ h, h ^ 2 ∂μH = 1 / 2 := (integral_sq_expMeasure zero_lt_two).trans (by norm_num)
  have hlt : lamBg + 3 / 4 < (∫ h, h ∂μH)⁻¹ - ε := by
    rw [hm1]; dsimp [lamBg, ε]; norm_num
  have hζ_val : mg1BusyLaplace 1 μH (3 / 10) = 4 / 5 := by
    have hfp : (4 / 5 : ℝ) = serviceLaplace μH (3 / 10 + 1 * (1 - 4 / 5)) := by
      dsimp only [μH]; rw [serviceLaplace_expMeasure zero_lt_two (by norm_num)]; norm_num
    exact (eq_mg1BusyLaplace_of_fixedPoint hsupp zero_le_one (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩ hfp).symm
  have hd1_val : serviceLaplaceDeriv1 μH (1 / 2) = -8 / 25 := by
    have hev : serviceLaplace μH =ᶠ[𝓝 (1 / 2 : ℝ)] fun θ ↦ 2 / (2 + θ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθ
      exact serviceLaplace_expMeasure zero_lt_two hθ.le
    have hd_closed : HasDerivAt (fun θ : ℝ ↦ 2 / (2 + θ)) (-8 / 25) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).div ((hasDerivAt_id (1 / 2 : ℝ)).const_add 2)
        (by norm_num)).congr_deriv (by norm_num)
    exact ((hasDerivAt_serviceLaplace hsupp (by norm_num)).congr_of_eventuallyEq
      hev.symm).unique hd_closed
  have hζ'_val : mg1BusyLaplaceDeriv1 1 μH (3 / 10) = -8 / 17 := by
    rw [zeta_lambda_prime, hζ_val]; simp only [one_mul]
    rw [show (3 / 10 : ℝ) + 1 - 4 / 5 = 1 / 2 by norm_num, hd1_val]; norm_num
  have hc_pos : 0 < c := by
    dsimp only [c, lamBg]
    rw [bgGradScalar_apply, hm1, hm2]; dsimp only [μH] at *; rw [hζ_val, hζ'_val]; norm_num
  have hrhoMax : (3 / 4 + lamBg) * ∫ h, h ∂μH < 1 := by
    rw [hm1]; dsimp [lamBg]; norm_num
  have hSubRegion :=
    bg_allowableInterval_subset_subcrit (lamMin := 1 / 5) hsupp (by norm_num) hrhoMax
  have hSConv : StrictConvexOn ℝ (allowableInterval (1 / 5) (3 / 4)) (bgMeanAoI μH lamBg) :=
    (thm_FB_convex_region hsupp hH2 zero_le_one).subset hSubRegion
      (convex_allowableInterval _ _)
  have hκ_mono : MonotoneOn κ (allowableInterval (1 / 5) (3 / 4)) := fun _ _ _ _ hab ↦ by
    dsimp only [κ]; exact mul_le_mul_of_nonneg_left hab hc_pos.le
  have hκ_conv : ConvexOn ℝ (allowableInterval (1 / 5) (3 / 4)) κ :=
    (convexOn_id (convex_allowableInterval (1 / 5) (3 / 4))).smul hc_pos.le
  have hκ_deriv : ∀ lam ∈ allowableInterval (1 / 5) (3 / 4),
      HasDerivWithinAt κ (κ' lam) (allowableInterval (1 / 5) (3 / 4)) lam := fun lam _ ↦ by
    simpa only [κ, κ', mul_one] using ((hasDerivAt_id' lam).const_mul c).hasDerivWithinAt
  have hstar_mem : (3 / 10 : ℝ) ∈ allowableInterval (1 / 5) (3 / 4) := by
    rw [mem_allowableInterval_iff]; norm_num
  have hMin : IsMinOn (stationaryObjective (bgMeanAoI μH lamBg) κ)
      (allowableInterval (1 / 5) (3 / 4)) (3 / 10) := by
    have hConvF : ConvexOn ℝ (allowableInterval (1 / 5) (3 / 4))
        (stationaryObjective (bgMeanAoI μH lamBg) κ) :=
      stationaryObjective_def (bgMeanAoI μH lamBg) κ ▸ hSConv.convexOn.add hκ_conv
    have hD0 : HasDerivWithinAt (stationaryObjective (bgMeanAoI μH lamBg) κ) 0
        (allowableInterval (1 / 5) (3 / 4)) (3 / 10) := by
      have hgrad0 : bgGradScalar μH (3 / 10) lamBg + κ' (3 / 10) = 0 := by
        dsimp only [κ', c]; ring
      rw [stationaryObjective_def, ← hgrad0]
      exact (hasDerivAt_bgMeanAoI hsupp hH2 (by norm_num) zero_le_one
        (by rw [hm1]; norm_num)).hasDerivWithinAt.add
        (hκ_deriv (3 / 10) hstar_mem)
    intro lam hlam
    change stationaryObjective (bgMeanAoI μH lamBg) κ (3 / 10) ≤
      stationaryObjective (bgMeanAoI μH lamBg) κ lam
    rcases lt_trichotomy lam (3 / 10) with hlt_l | heq | hgt_l
    · have hs := hConvF.slope_le_of_hasDerivWithinAt hlam hstar_mem hlt_l hD0
      rw [slope_def_field] at hs
      linarith [((div_nonpos_iff.mp hs).resolve_left (not_and_of_not_right _ (by linarith))).1]
    · subst heq; exact le_rfl
    · have hs := hConvF.le_slope_of_hasDerivWithinAt hstar_mem hlam hgt_l hD0
      rw [slope_def_field] at hs
      linarith [((div_nonneg_iff.mp hs).resolve_right (not_and_of_not_right _ (by linarith))).1]
  obtain ⟨hZero, hUnique⟩ := bg_regularity_stationary_interior hsupp hH2 (by norm_num)
    zero_le_one hrhoMax hκ_conv hκ_deriv (by norm_num) (by norm_num) hMin
  have hBlockMeas : ∀ k, Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω (k + 1)) := fun k ↦ by
    have hRestr : Measurable[ℱ (k + 1)] (Preorder.frestrictLe (π := bgWitnessBlock) (k + 1)) := by
      change Measurable[Filtration.piLE (X := bgWitnessBlock) (k + 1)] _
      rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
    exact Measurable.comp (mα := ℱ (k + 1))
      (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))) hRestr
  have hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k) := fun k ↦
    measurable_fst.comp (hBlockMeas k)
  have hV_meas : ∀ k, Measurable[ℱ (k + 1)] (V k) := fun k ↦
    measurable_snd.comp (hBlockMeas k)
  have hmp_block : ∀ k, MeasurePreserving (fun ω : Ω ↦ ω (k + 1)) P
      ((mmg1BaseLaw μH).prod (mmg1BaseLaw μH)) := fun k ↦
    measurePreserving_eval_infinitePi (μ := bgWitnessBlockMeasure) (k + 1)
  have hUV_law : ∀ k, HasLaw (fun ω ↦ (U k ω, V k ω))
      ((mmg1BaseLaw μH).prod (mmg1BaseLaw μH)) P := fun k ↦
    ⟨(hmp_block k).measurable.aemeasurable, (hmp_block k).map_eq⟩
  have hUV_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω ↦ (U k ω, V k ω)) inferInstance) P := fun k ↦ by
    change ProbabilityTheory.Indep (Filtration.piLE (X := bgWitnessBlock) k)
      (MeasurableSpace.comap (fun ω : Ω ↦ ω (k + 1)) inferInstance) P
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hFinInd := (ProbabilityTheory.iIndepFun_infinitePi (P := bgWitnessBlockMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun_finset (Finset.Iic k) {k + 1}
      (by simp) (fun m ↦ measurable_pi_apply m)
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ P).mp (hFinInd.comp measurable_id
      (measurable_pi_apply (⟨k + 1, Finset.mem_singleton_self (k + 1)⟩ : ({k + 1} : Finset ℕ))))
  have hUV_unpack (k : ℕ) :=
    indep_sup_comap_of_hasLaw_prod_indep (ℱ.le k) ((hU_meas k).mono (ℱ.le (k + 1)) le_rfl)
      ((hV_meas k).mono (ℱ.le (k + 1)) le_rfl) (hUV_law k) (hUV_indep k)
  have hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P := fun k ↦ (hUV_unpack k).1
  have hV_law : ∀ k, HasLaw (V k) (mmg1BaseLaw μH) P := fun k ↦ (hUV_unpack k).2.1
  have hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P := fun k ↦ (hUV_unpack k).2.2.1
  have hUV_indepFun : ∀ k, IndepFun (U k) (V k) P := fun k ↦ (hUV_unpack k).2.2.2.2.1
  have hlam0_meas : StronglyMeasurable[ℱ 0] (lamStep 0) := stronglyMeasurable_const
  have hlam0_mem : ∀ ω, lamStep 0 ω ∈ allowableInterval (1 / 5) (3 / 4) := fun _ ↦ by
    rw [mem_allowableInterval_iff]
    change (1 / 5 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 3 / 4; norm_num
  have hd0_meas : StronglyMeasurable[ℱ 0] (dStep 0) := stronglyMeasurable_const
  have hd0_mem : ∀ ω, dStep 0 ω ∈ Set.Icc 0 w := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hnStep : ∀ k, sgdSampleScale 1 2 k ≤ (sgdSampleCount 1 2 k : ℝ) :=
    sgdSampleScale_le_sgdSampleCount 1 2
  obtain ⟨hLamMeas, hLamMem, hdMeas, hdMem, hRecTerm, hConv⟩ := alg_background_convergence hsupp hH2
    (by norm_num) (by norm_num) zero_le_one zero_lt_one hw_pos (by dsimp [ε]; norm_num) hlt.le
    hκ_conv hκ_deriv hstar_mem hMin hlam0_meas hlam0_mem hd0_meas hd0_mem hU_meas hV_meas
    hUV_law hUV_indep one_pos (by norm_num) le_rfl one_pos (by norm_num) hnStep
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, lamStep, dStep, U, V,
    hsupp, hw_pos, hH2, hlt, hc_pos, hSConv, hZero, hUnique, hMin,
    hLamMeas, hLamMem, fun _ ↦ rfl, hdMeas, hdMem, fun _ ↦ rfl,
    hU_meas, hU_law, hU_indep, hV_meas, hV_law, hUV_indepFun, hUV_law, hUV_indep,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hRecTerm, hConv⟩

end Papers.arxiv_2610_13142
