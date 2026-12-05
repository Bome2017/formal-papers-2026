module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.GeometricProposal
public import Papers.arxiv_2607_13243.GeometricKernel
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MonteCarlo.MetropolisHastings

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-!
# Uniform Geometric Ergodicity of Geometric MCMC

Formalizes Section 3.1 uniform geometric ergodicity of the source
preprint via Doeblin minorization (`IsDoeblinMinorized`) for the compactly restricted geometric
Metropolis--Hastings kernel (`restrictedGeoMCMCKernel`), both for a general regular proposal
density (`thm_geoergodic`) and specialized to the `\Theta`-conditioned anisotropic Gaussian
transition proposal (`thm_geoergodic_gaussian`).

## Main declarations
- `Papers.arxiv_2607_13243.restrictedDensity`,
  `Papers.arxiv_2607_13243.restrictedTargetMeasure`,
  `Papers.arxiv_2607_13243.uniformCompactMeasure`,
  `Papers.arxiv_2607_13243.restrictedProposalDensity`,
  `Papers.arxiv_2607_13243.restrictedGeoMCMCKernel`
- `Papers.arxiv_2607_13243.isDoeblinMinorized_restrictedGeoMCMCKernel`,
  `Papers.arxiv_2607_13243.thm_geoergodic`
- `Papers.arxiv_2607_13243.restrictedTransProposalDensity`,
  `Papers.arxiv_2607_13243.thm_geoergodic_gaussian`

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.1.

## Formalization Notes
- Theorem `\label{thm:geoergodic}` tacitly requires compact `\Theta` with `0 < \lambda(\Theta) <
  \infty`, normalized `\pi`, and continuous strictly positive normalized `q_P` on `\Theta \times
  \Theta`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2607_13243

/-! ### 5. Uniform Geometric Ergodicity -/

section UniformGeometricErgodicity

section RestrictedDefs

/-- Target density restricted to `\Theta` (`\mathbf{1}_\Theta(\theta)\,\pi(\theta)` in
`ℝ≥0∞`). -/
def restrictedDensity {E : Type*} (π : E → ℝ) (Θ : Set E) (θ : E) : ℝ≥0∞ :=
  Θ.indicator (fun x ↦ ENNReal.ofReal (π x)) θ

/-- Definitional unfolding of `restrictedDensity`. -/
theorem restrictedDensity_def {E : Type*} (π : E → ℝ) (Θ : Set E) (θ : E) :
    restrictedDensity π Θ θ = Θ.indicator (fun x ↦ ENNReal.ofReal (π x)) θ := by rfl

/-- Pointwise evaluation of `restrictedDensity`. -/
@[simp, grind =]
theorem restrictedDensity_apply {E : Type*} (π : E → ℝ) (Θ : Set E) (θ : E) :
    restrictedDensity π Θ θ = Θ.indicator (fun x ↦ ENNReal.ofReal (π x)) θ := by rfl

section MeasureDefs

variable {E : Type*} [MeasureSpace E]

/-- Target probability measure `\pi(d\theta) = \mathbf{1}_\Theta(\theta)\,\pi(\theta)\,d\theta`.
-/
def restrictedTargetMeasure (π : E → ℝ) (Θ : Set E) : Measure E :=
  (volume.restrict Θ).withDensity (restrictedDensity π Θ)

/-- Definitional unfolding of `restrictedTargetMeasure`. -/
theorem restrictedTargetMeasure_def (π : E → ℝ) (Θ : Set E) :
    restrictedTargetMeasure π Θ =
      (volume.restrict Θ).withDensity (restrictedDensity π Θ) := by rfl

/-- Uniform probability measure `\nu(A) = \lambda(A \cap \Theta) / \lambda(\Theta)` on `\Theta`.
-/
def uniformCompactMeasure (Θ : Set E) : Measure E := (volume Θ)⁻¹ • volume.restrict Θ

/-- Definitional unfolding of `uniformCompactMeasure`. -/
theorem uniformCompactMeasure_def (Θ : Set E) :
    uniformCompactMeasure Θ = (volume Θ)⁻¹ • volume.restrict Θ := by rfl

/-- Teleported proposal density restricted to `\Theta` (uniform fallback outside `\Theta`). -/
def restrictedProposalDensity (q_P : E → E → ℝ) (T_inv : E → E) (Θ : Set E) (θ θ' : E) :
    ℝ≥0∞ :=
  @ite _ (θ ∈ Θ) (Classical.propDecidable _)
    (@ite _ (θ' ∈ Θ) (Classical.propDecidable _) (ENNReal.ofReal (q_P θ (T_inv θ'))) 0)
    (@ite _ (θ' ∈ Θ) (Classical.propDecidable _) (volume Θ)⁻¹ 0)

/-- Definitional unfolding of `restrictedProposalDensity`. -/
theorem restrictedProposalDensity_def (q_P : E → E → ℝ) (T_inv : E → E) (Θ : Set E)
    (θ θ' : E) :
    restrictedProposalDensity q_P T_inv Θ θ θ' =
      @ite _ (θ ∈ Θ) (Classical.propDecidable _)
        (@ite _ (θ' ∈ Θ) (Classical.propDecidable _) (ENNReal.ofReal (q_P θ (T_inv θ'))) 0)
        (@ite _ (θ' ∈ Θ) (Classical.propDecidable _) (volume Θ)⁻¹ 0) := by rfl

/-- Evaluation of `restrictedProposalDensity` on `\Theta \times \Theta`. -/
@[simp, grind =]
theorem restrictedProposalDensity_of_mem {q_P : E → E → ℝ} {T_inv : E → E} {Θ : Set E}
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    restrictedProposalDensity q_P T_inv Θ θ θ' = ENNReal.ofReal (q_P θ (T_inv θ')) := by
  simp [restrictedProposalDensity_def, hθ, hθ']

/-- Restricted Metropolis--Hastings kernel on `\Theta` with reference measure
`volume.restrict Θ`. -/
def restrictedGeoMCMCKernel [SFinite (volume : Measure E)] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_inv : E → E) (Θ : Set E) : Kernel E E :=
  mhKernel (volume.restrict Θ) (restrictedDensity π Θ) (restrictedProposalDensity q_P T_inv Θ)

/-- Definitional unfolding of `restrictedGeoMCMCKernel`. -/
theorem restrictedGeoMCMCKernel_def [SFinite (volume : Measure E)] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_inv : E → E) (Θ : Set E) :
    restrictedGeoMCMCKernel π q_P T_inv Θ =
      mhKernel (volume.restrict Θ) (restrictedDensity π Θ)
        (restrictedProposalDensity q_P T_inv Θ) := by rfl

/-- When `\pi \ge 0` on `\Theta` and `\int_\Theta \pi = 1`, `restrictedTargetMeasure π Θ` is a
probability measure. -/
theorem isProbabilityMeasure_restrictedTargetMeasure {π : E → ℝ} {Θ : Set E}
    (hΘ : MeasurableSet Θ) (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int : ∫ θ in Θ, π θ ∂volume = 1) :
    IsProbabilityMeasure (restrictedTargetMeasure π Θ) := by
  refine ⟨?_⟩
  rw [restrictedTargetMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ θ in Θ, restrictedDensity π Θ θ ∂volume =
      ∫⁻ θ in Θ, ENNReal.ofReal (π θ) ∂volume :=
    setLIntegral_congr_fun hΘ fun θ hθ ↦ by simp [hθ]
  have hint_on : IntegrableOn π Θ volume := by
    by_contra hnot; have h0 := integral_undef hnot; linarith
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem hΘ hπ_nn),
    hπ_int, ENNReal.ofReal_one]

/-- `uniformCompactMeasure Θ` is a probability measure when `0 < volume Θ < \infty`. -/
theorem isProbabilityMeasure_uniformCompactMeasure {Θ : Set E} (hΘ_pos : 0 < volume Θ)
    (hΘ_top : volume Θ ≠ ⊤) :
    IsProbabilityMeasure (uniformCompactMeasure Θ) :=
  ⟨by rw [uniformCompactMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.inv_mul_cancel hΘ_pos.ne' hΘ_top]⟩

private lemma comp_dirac_eq (κ : Kernel E E) (x : E) : κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' x (κ.measurable_coe hs)]

end MeasureDefs

end RestrictedDefs

section GeneralErgodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Global Doeblin minorization for `restrictedGeoMCMCKernel`. -/
theorem isDoeblinMinorized_restrictedGeoMCMCKernel {Θ : Set E} (hΘ_compact : IsCompact Θ)
    (hΘ_pos : 0 < volume Θ) {π : E → ℝ} (hπ_cont : ContinuousOn π Θ)
    (hπ_pos : ∀ θ ∈ Θ, 0 < π θ) (hπ_meas : Measurable π)
    {q_P : E → E → ℝ} (hq_cont : ContinuousOn (Function.uncurry q_P) (Θ ×ˢ Θ))
    (hq_pos : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, 0 < q_P θ θ') (hq_meas : Measurable (Function.uncurry q_P))
    (hq_norm : ∀ θ ∈ Θ, ∫⁻ t in Θ, ENNReal.ofReal (q_P θ t) ∂volume = 1)
    {T_M T_inv : E → E} {DT : E → E →L[ℝ] E} (hT_meas : Measurable T_M)
    (hT_inv_meas : Measurable T_inv) (hT_bij : Set.BijOn T_M Θ Θ)
    (hT_invL : ∀ x ∈ Θ, T_inv (T_M x) = x) (hT_invR : ∀ x ∈ Θ, T_M (T_inv x) = x)
    (hT_diff : ∀ x ∈ Θ, HasFDerivWithinAt T_M (DT x) Θ x)
    (hT_det : ∀ x ∈ Θ, |LinearMap.det (DT x).toLinearMap| = 1) :
    ∃ π_min π_max q_min q_max : ℝ,
      0 < π_min ∧ 0 < q_min ∧
      (∀ θ ∈ Θ, π_min ≤ π θ ∧ π θ ≤ π_max) ∧
      (∀ θ ∈ Θ, ∀ θ' ∈ Θ, q_min ≤ q_P θ θ' ∧ q_P θ θ' ≤ q_max) ∧
      let a₀ := min 1 ((π_min * q_min) / (π_max * q_max))
      let δ := a₀ * q_min * volume.real Θ
      0 < a₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsMarkovKernel (restrictedGeoMCMCKernel π q_P T_inv Θ) ∧
      (restrictedGeoMCMCKernel π q_P T_inv Θ).IsReversible (restrictedTargetMeasure π Θ) ∧
      (restrictedGeoMCMCKernel π q_P T_inv Θ).Invariant (restrictedTargetMeasure π Θ) ∧
      IsDoeblinMinorized (restrictedGeoMCMCKernel π q_P T_inv Θ) δ (uniformCompactMeasure Θ) := by
  classical
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  have hΘ_top : volume Θ ≠ ⊤ := hΘ_compact.measure_lt_top.ne
  have hΘ_ne : Θ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hΘ_pos
  have hvol_pos : 0 < volume.real Θ := ENNReal.toReal_pos_iff.mpr ⟨hΘ_pos, hΘ_top.lt_top⟩
  obtain ⟨θ_min, hθm, hθ_min⟩ := hΘ_compact.exists_isMinOn hΘ_ne hπ_cont
  obtain ⟨θ_max, _, hθ_max⟩ := hΘ_compact.exists_isMaxOn hΘ_ne hπ_cont
  obtain ⟨⟨p1_min, p2_min⟩, hpm, hp_min⟩ :=
    (hΘ_compact.prod hΘ_compact).exists_isMinOn (hΘ_ne.prod hΘ_ne) hq_cont
  obtain ⟨⟨p1_max, p2_max⟩, _, hp_max⟩ :=
    (hΘ_compact.prod hΘ_compact).exists_isMaxOn (hΘ_ne.prod hΘ_ne) hq_cont
  let π_min := π θ_min; let π_max := π θ_max
  let q_min := q_P p1_min p2_min; let q_max := q_P p1_max p2_max
  have hπ_min_pos := hπ_pos θ_min hθm
  have hq_min_pos := hq_pos p1_min hpm.1 p2_min hpm.2
  have hπ_b : ∀ θ ∈ Θ, π_min ≤ π θ ∧ π θ ≤ π_max := fun θ hθ ↦ ⟨hθ_min hθ, hθ_max hθ⟩
  have hq_b : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, q_min ≤ q_P θ θ' ∧ q_P θ θ' ≤ q_max :=
    fun θ hθ θ' hθ' ↦ ⟨hp_min (a := (θ, θ')) ⟨hθ, hθ'⟩, hp_max (a := (θ, θ')) ⟨hθ, hθ'⟩⟩
  have hπ_max_pos := hπ_min_pos.trans_le (hπ_b θ_min hθm).2
  have hq_max_pos := hq_min_pos.trans_le (hq_b p1_min hpm.1 p2_min hpm.2).2
  let a₀ := min 1 ((π_min * q_min) / (π_max * q_max))
  let δ := a₀ * q_min * volume.real Θ
  have ha₀_pos : 0 < a₀ :=
    lt_min one_pos (div_pos (mul_pos hπ_min_pos hq_min_pos) (mul_pos hπ_max_pos hq_max_pos))
  have hq_min_vol : q_min * volume.real Θ ≤ 1 := by
    obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
    have hle : ENNReal.ofReal (q_min * volume.real Θ) ≤ 1 := by
      rw [ENNReal.ofReal_mul hq_min_pos.le, Measure.real, ENNReal.ofReal_toReal hΘ_top,
        ← setLIntegral_const, ← hq_norm θ₀ hθ₀]
      exact setLIntegral_mono' hΘ_meas fun t ht ↦ ENNReal.ofReal_le_ofReal (hq_b θ₀ hθ₀ t ht).1
    have hle' := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hq_min_pos.le hvol_pos.le), ENNReal.toReal_one] at hle'
  have hδ_pos : 0 < δ := mul_pos (mul_pos ha₀_pos hq_min_pos) hvol_pos
  have hδ_le_one : δ ≤ 1 := by
    calc δ = a₀ * (q_min * volume.real Θ) := mul_assoc _ _ _
      _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hq_min_vol (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hT_inv_mem : ∀ θ' ∈ Θ, T_inv θ' ∈ Θ := fun θ' hθ' ↦ by
    obtain ⟨x, hx, hxy⟩ := hT_bij.surjOn hθ'; simpa [← hxy, hT_invL x hx] using hx
  have hq_Q_norm : ∀ θ, ∫⁻ θ', restrictedProposalDensity q_P T_inv Θ θ θ'
      ∂(volume.restrict Θ) = 1 := fun θ ↦ by
    by_cases hθ : θ ∈ Θ
    · have huniv := congrArg (fun μ : Measure E ↦ μ Set.univ)
        (map_withDensity_of_bijOn_abs_det_eq_one hΘ_meas (fun t ↦ ENNReal.ofReal (q_P θ t))
          hT_meas hT_bij hT_invL hT_invR hT_diff hT_det)
      rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      have hlhs : ∫⁻ θ' in Θ, restrictedProposalDensity q_P T_inv Θ θ θ' ∂volume =
          ∫⁻ θ' in Θ, ENNReal.ofReal (q_P θ (T_inv θ')) ∂volume :=
        setLIntegral_congr_fun hΘ_meas fun θ' hθ' ↦ restrictedProposalDensity_of_mem hθ hθ'
      rw [hlhs, ← huniv, hq_norm θ hθ]
    · have hlhs : ∫⁻ θ' in Θ, restrictedProposalDensity q_P T_inv Θ θ θ' ∂volume =
          ∫⁻ _ in Θ, (volume Θ)⁻¹ ∂volume :=
        setLIntegral_congr_fun hΘ_meas fun θ' hθ' ↦ by
          simp [restrictedProposalDensity_def, hθ, hθ']
      rw [hlhs, setLIntegral_const, ENNReal.inv_mul_cancel hΘ_pos.ne' hΘ_top]
  have hm_π : Measurable (restrictedDensity π Θ) :=
    (ENNReal.measurable_ofReal.comp hπ_meas).indicator hΘ_meas
  have hm_q : Measurable (Function.uncurry (restrictedProposalDensity q_P T_inv Θ)) :=
    Measurable.ite (hΘ_meas.preimage measurable_fst)
      (Measurable.ite (hΘ_meas.preimage measurable_snd)
        (ENNReal.measurable_ofReal.comp
          (hq_meas.comp (measurable_fst.prodMk (hT_inv_meas.comp measurable_snd))))
        measurable_const)
      (Measurable.ite (hΘ_meas.preimage measurable_snd) measurable_const measurable_const)
  have hq_ntop : ∀ x y, restrictedProposalDensity q_P T_inv Θ x y ≠ ⊤ := fun x y ↦ by
    by_cases hx : x ∈ Θ <;> by_cases hy : y ∈ Θ <;>
      simp [restrictedProposalDensity_def, hx, hy, hΘ_pos.ne']
  have hπ_ntop : ∀ x, restrictedDensity π Θ x ≠ ⊤ := fun x ↦ by by_cases hx : x ∈ Θ <;> simp [hx]
  have : IsFiniteMeasure (volume.restrict Θ) := ⟨by simp [hΘ_top.lt_top]⟩
  have hmarkov := isMarkovKernel_mhKernel (volume.restrict Θ) hm_π hm_q hq_Q_norm
  have hrev := isReversible_mhKernel (volume.restrict Θ) hm_π hm_q hπ_ntop hq_ntop
  have hinv := invariant_mhKernel (volume.restrict Θ) hm_π hm_q hπ_ntop hq_ntop hq_Q_norm
  have hdoeb : IsDoeblinMinorized (restrictedGeoMCMCKernel π q_P T_inv Θ) δ
      (uniformCompactMeasure Θ) := by
    refine isDoeblinMinorized_iff.mpr
      ⟨hδ_pos.le, isProbabilityMeasure_uniformCompactMeasure hΘ_pos hΘ_top, fun θ B hB ↦ ?_⟩
    rw [restrictedGeoMCMCKernel_def]
    have := isSFiniteKernel_proposalDensityKernel (volume.restrict Θ) hq_ntop
    have hm_acc := measurable_uncurry_mhAcceptProb hm_π hm_q
    rw [mhKernel_def, acceptRejectKernel_apply' _ hm_acc θ hB,
      proposalDensityKernel_apply (volume.restrict Θ) hm_q θ,
      setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict Θ)
        hm_q.of_uncurry_left hm_acc.of_uncurry_left hB]
    refine le_trans ?_ le_self_add
    rw [Measure.restrict_restrict hB]
    by_cases hθ : θ ∈ Θ
    · have hpt : ∀ θ' ∈ B ∩ Θ, ENNReal.ofReal (a₀ * q_min) ≤
          (restrictedProposalDensity q_P T_inv Θ θ *
            mhAcceptProb (restrictedDensity π Θ)
              (restrictedProposalDensity q_P T_inv Θ) θ) θ' := fun θ' ⟨_, hθ'⟩ ↦ by
        have hTθ := hT_inv_mem θ hθ; have hTθ' := hT_inv_mem θ' hθ'
        have hq_fwd := hq_pos θ hθ (T_inv θ') hTθ'
        have hratio_lb : (π_min * q_min) / (π_max * q_max) ≤
            (π θ' * q_P θ' (T_inv θ)) / (π θ * q_P θ (T_inv θ')) :=
          div_le_div₀ (mul_pos (hπ_pos θ' hθ') (hq_pos θ' hθ' (T_inv θ) hTθ)).le
            (mul_le_mul (hπ_b θ' hθ').1 (hq_b θ' hθ' (T_inv θ) hTθ).1 hq_min_pos.le
              (hπ_pos θ' hθ').le)
            (mul_pos (hπ_pos θ hθ) hq_fwd)
            (mul_le_mul (hπ_b θ hθ).2 (hq_b θ hθ (T_inv θ') hTθ').2 hq_fwd.le hπ_max_pos.le)
        have hacc_eq : mhAcceptProb (restrictedDensity π Θ)
            (restrictedProposalDensity q_P T_inv Θ) θ θ' = geoAcceptProb π q_P T_inv θ θ' := by
          simp [mhAcceptProb_def, hθ, hθ']
        have htoReal : (mhAcceptProb (restrictedDensity π Θ)
            (restrictedProposalDensity q_P T_inv Θ) θ θ').toReal =
            min 1 ((π θ' * q_P θ' (T_inv θ)) / (π θ * q_P θ (T_inv θ'))) := by
          rw [hacc_eq]; exact geoAcceptProb_toReal_eq (hπ_pos θ hθ) (hπ_pos θ' hθ').le hq_fwd
            (hq_pos θ' hθ' (T_inv θ) hTθ).le
        have ha₀_le : ENNReal.ofReal a₀ ≤ mhAcceptProb (restrictedDensity π Θ)
            (restrictedProposalDensity q_P T_inv Θ) θ θ' := by
          rw [← ENNReal.ofReal_toReal (mhAcceptProb_ne_top _ _ _ _), htoReal]
          exact ENNReal.ofReal_le_ofReal (min_le_min_left 1 hratio_lb)
        have hq_le : ENNReal.ofReal q_min ≤ restrictedProposalDensity q_P T_inv Θ θ θ' := by
          rw [restrictedProposalDensity_of_mem hθ hθ']
          exact ENNReal.ofReal_le_ofReal (hq_b θ hθ (T_inv θ') hTθ').1
        rw [mul_comm a₀, ENNReal.ofReal_mul hq_min_pos.le]
        exact mul_le_mul' hq_le ha₀_le
      calc
        ENNReal.ofReal δ * uniformCompactMeasure Θ B
          = ENNReal.ofReal (a₀ * q_min) * (volume Θ * (volume Θ)⁻¹) * volume (B ∩ Θ) := by
            rw [uniformCompactMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB,
              ENNReal.ofReal_mul (mul_nonneg ha₀_pos.le hq_min_pos.le), Measure.real,
              ENNReal.ofReal_toReal hΘ_top]; ring
        _ = ∫⁻ _ in B ∩ Θ, ENNReal.ofReal (a₀ * q_min) ∂volume := by
            rw [ENNReal.mul_inv_cancel hΘ_pos.ne' hΘ_top, mul_one, setLIntegral_const]
        _ ≤ ∫⁻ θ' in B ∩ Θ, (restrictedProposalDensity q_P T_inv Θ θ *
              mhAcceptProb (restrictedDensity π Θ)
                (restrictedProposalDensity q_P T_inv Θ) θ) θ' ∂volume :=
            setLIntegral_mono' (hB.inter hΘ_meas) hpt
    · have hpt : ∀ θ' ∈ B ∩ Θ, (volume Θ)⁻¹ =
          (restrictedProposalDensity q_P T_inv Θ θ *
            mhAcceptProb (restrictedDensity π Θ)
              (restrictedProposalDensity q_P T_inv Θ) θ) θ' := fun θ' ⟨_, hθ'⟩ ↦ by
        simp [restrictedProposalDensity_def, hθ, hθ', mhAcceptProb_of_mul_eq_zero]
      calc
        ENNReal.ofReal δ * uniformCompactMeasure Θ B
          ≤ 1 * uniformCompactMeasure Θ B :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hδ_le_one) le_rfl
        _ = ∫⁻ _ in B ∩ Θ, (volume Θ)⁻¹ ∂volume := by
            rw [one_mul, uniformCompactMeasure_def, smul_apply, smul_eq_mul,
              Measure.restrict_apply hB, setLIntegral_const, mul_comm]
        _ = ∫⁻ θ' in B ∩ Θ, (restrictedProposalDensity q_P T_inv Θ θ *
              mhAcceptProb (restrictedDensity π Θ)
                (restrictedProposalDensity q_P T_inv Θ) θ) θ' ∂volume :=
            setLIntegral_congr_fun (hB.inter hΘ_meas) hpt
  exact ⟨π_min, π_max, q_min, q_max, hπ_min_pos, hq_min_pos, hπ_b, hq_b,
    ha₀_pos, hδ_pos, hδ_le_one, hmarkov, hrev, hinv, hdoeb⟩

/-- **Theorem 3.1**: uniqueness of invariant measure and uniform
geometric total-variation ergodicity on compact `\Theta`. -/
theorem thm_geoergodic {Θ : Set E} (hΘ_compact : IsCompact Θ) (hΘ_pos : 0 < volume Θ)
    {π : E → ℝ} (hπ_cont : ContinuousOn π Θ) (hπ_pos : ∀ θ ∈ Θ, 0 < π θ)
    (hπ_meas : Measurable π) (hπ_int : ∫ θ in Θ, π θ ∂volume = 1)
    {q_P : E → E → ℝ} (hq_cont : ContinuousOn (Function.uncurry q_P) (Θ ×ˢ Θ))
    (hq_pos : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, 0 < q_P θ θ') (hq_meas : Measurable (Function.uncurry q_P))
    (hq_norm : ∀ θ ∈ Θ, ∫⁻ t in Θ, ENNReal.ofReal (q_P θ t) ∂volume = 1)
    {T_M T_inv : E → E} {DT : E → E →L[ℝ] E} (hT_meas : Measurable T_M)
    (hT_inv_meas : Measurable T_inv) (hT_bij : Set.BijOn T_M Θ Θ)
    (hT_invL : ∀ x ∈ Θ, T_inv (T_M x) = x) (hT_invR : ∀ x ∈ Θ, T_M (T_inv x) = x)
    (hT_diff : ∀ x ∈ Θ, HasFDerivWithinAt T_M (DT x) Θ x)
    (hT_det : ∀ x ∈ Θ, |LinearMap.det (DT x).toLinearMap| = 1) :
    (∀ μ : Measure E, IsProbabilityMeasure μ →
        (restrictedGeoMCMCKernel π q_P T_inv Θ).Invariant μ →
        μ = restrictedTargetMeasure π Θ) ∧
      ∃ C : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ θ ∈ Θ, ∀ n : ℕ, 1 ≤ n →
          tvDist (((restrictedGeoMCMCKernel π q_P T_inv Θ) ^ n) θ)
            (restrictedTargetMeasure π Θ) ≤ C * ρ ^ n := by
  obtain ⟨π_min, π_max, q_min, q_max, _, _, _, _, _, hδ_pos, hδ_le_one, hmarkov, _, hinv,
    hdoeb⟩ := isDoeblinMinorized_restrictedGeoMCMCKernel hΘ_compact hΘ_pos hπ_cont hπ_pos
    hπ_meas hq_cont hq_pos hq_meas hq_norm hT_meas hT_inv_meas hT_bij hT_invL hT_invR hT_diff
    hT_det
  have hprob_π := isProbabilityMeasure_restrictedTargetMeasure hΘ_compact.isClosed.measurableSet
    (fun θ hθ ↦ (hπ_pos θ hθ).le) hπ_int
  let a₀ := min 1 ((π_min * q_min) / (π_max * q_max))
  let δ := a₀ * q_min * volume.real Θ
  let ρ := max ((1 : ℝ) / 2) (1 - δ)
  refine ⟨fun μ _ hμ_inv ↦ hdoeb.eq_of_invariant hδ_pos hμ_inv hinv, 2, ρ,
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (sub_lt_self 1 hδ_pos)⟩, fun θ _ n _ ↦ ?_⟩
  have hbound := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac θ) hinv n
  rw [comp_dirac_eq] at hbound
  have htv2 : tvDist (Measure.dirac θ) (restrictedTargetMeasure π Θ) ≤ 2 :=
    tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  calc
    tvDist (((restrictedGeoMCMCKernel π q_P T_inv Θ) ^ n) θ) (restrictedTargetMeasure π Θ)
      ≤ (1 - δ) ^ n * tvDist (Measure.dirac θ) (restrictedTargetMeasure π Θ) := hbound
    _ ≤ (1 - δ) ^ n * 2 :=
        mul_le_mul_of_nonneg_left htv2 (pow_nonneg (sub_nonneg.mpr hδ_le_one) n)
    _ = 2 * (1 - δ) ^ n := mul_comm _ _
    _ ≤ 2 * ρ ^ n := by gcongr; exact le_max_right _ _

end GeneralErgodic

section GaussianErgodicity

variable {d q : ℕ}

/-- Anisotropic Gaussian transition density conditioned onto compact `\Theta`. -/
def restrictedTransProposalDensity (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  transProposalDensity ξ σN σT θ θ' /
    (∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume).toReal

/-- Definitional unfolding of `restrictedTransProposalDensity`. -/
theorem restrictedTransProposalDensity_def
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    restrictedTransProposalDensity ξ σN σT Θ θ θ' =
      transProposalDensity ξ σN σT θ θ' /
        (∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume).toReal := by rfl

/-- Pointwise evaluation of `restrictedTransProposalDensity`. -/
@[simp, grind =]
theorem restrictedTransProposalDensity_apply
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    restrictedTransProposalDensity ξ σN σT Θ θ θ' =
      transProposalDensity ξ σN σT θ θ' /
        (∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume).toReal := by rfl

/-- Uniform geometric ergodicity specialized to the `\Theta`-normalized
anisotropic Gaussian transition proposal (`\eqref{eq:qnormal}`). -/
theorem thm_geoergodic_gaussian {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {U Θ : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΘ_sub : Θ ⊆ U)
    (hΘ_compact : IsCompact Θ) (hΘ_pos : 0 < volume Θ)
    (hξ : ContDiffOn ℝ 1 ξ U) (hsurj : ∀ θ ∈ U, Function.Surjective (fderiv ℝ ξ θ))
    {σN σT : ℝ} (hσT : 0 < σT) (hσN : 0 < σN)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cont : ContinuousOn π Θ)
    (hπ_pos : ∀ θ ∈ Θ, 0 < π θ) (hπ_meas : Measurable π)
    (hπ_int : ∫ θ in Θ, π θ ∂volume = 1)
    {T_M T_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DT : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT_meas : Measurable T_M) (hT_inv_meas : Measurable T_inv) (hT_bij : Set.BijOn T_M Θ Θ)
    (hT_invL : ∀ x ∈ Θ, T_inv (T_M x) = x) (hT_invR : ∀ x ∈ Θ, T_M (T_inv x) = x)
    (hT_diff : ∀ x ∈ Θ, HasFDerivWithinAt T_M (DT x) Θ x)
    (hT_det : ∀ x ∈ Θ, |LinearMap.det (DT x).toLinearMap| = 1) :
    (∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
        (restrictedGeoMCMCKernel π
          (restrictedTransProposalDensity ξ σN σT Θ) T_inv Θ).Invariant μ →
        μ = restrictedTargetMeasure π Θ) ∧
      ∃ C : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ θ ∈ Θ, ∀ n : ℕ, 1 ≤ n →
          tvDist (((restrictedGeoMCMCKernel π
            (restrictedTransProposalDensity ξ σN σT Θ) T_inv Θ) ^ n) θ)
            (restrictedTargetMeasure π Θ) ≤ C * ρ ^ n := by
  have hΘ_meas : MeasurableSet Θ := hΘ_compact.isClosed.measurableSet
  have hΘ_top : volume Θ ≠ ⊤ := hΘ_compact.measure_lt_top.ne
  have hΘ_ne : Θ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hΘ_pos
  have hcont_raw : ContinuousOn (Function.uncurry (transProposalDensity ξ σN σT)) (Θ ×ˢ Θ) :=
    (continuousOn_uncurry_transProposalDensity hU hξ hsurj hσT hσN).mono
      (Set.prod_mono hΘ_sub (Set.subset_univ _))
  obtain ⟨⟨p1_min, p2_min⟩, hpm, hp_min⟩ :=
    (hΘ_compact.prod hΘ_compact).exists_isMinOn (hΘ_ne.prod hΘ_ne) hcont_raw
  obtain ⟨⟨p1_max, p2_max⟩, _, hp_max⟩ :=
    (hΘ_compact.prod hΘ_compact).exists_isMaxOn (hΘ_ne.prod hΘ_ne) hcont_raw
  let cmin := transProposalDensity ξ σN σT p1_min p2_min
  let cmax := transProposalDensity ξ σN σT p1_max p2_max
  have hcmin_pos := transProposalDensity_pos (hsurj p1_min (hΘ_sub hpm.1)) hσT hσN p2_min
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    (∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume).toReal
  have hm_raw := measurable_uncurry_transProposalDensity ξ σN σT
  have hq_meas : Measurable (Function.uncurry (restrictedTransProposalDensity ξ σN σT Θ)) :=
    hm_raw.div (((ENNReal.measurable_ofReal.comp hm_raw).lintegral_prod_right'
      (ν := volume.restrict Θ)).ennreal_toReal.comp measurable_fst)
  have hZ_lt : ∀ θ ∈ Θ,
      (∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume) < ⊤ := fun θ hθ ↦ by
    refine (setLIntegral_mono' hΘ_meas
      fun t ht ↦ ENNReal.ofReal_le_ofReal (hp_max (a := (θ, t)) ⟨hθ, ht⟩)).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΘ_top.lt_top
  have hZ_pos : ∀ θ ∈ Θ, 0 < Z θ := fun θ hθ ↦ by
    have hge : ENNReal.ofReal cmin * volume Θ ≤
        ∫⁻ t in Θ, ENNReal.ofReal (transProposalDensity ξ σN σT θ t) ∂volume := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hΘ_meas
        fun t ht ↦ ENNReal.ofReal_le_ofReal (hp_min (a := (θ, t)) ⟨hθ, ht⟩)
    exact ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcmin_pos).ne' hΘ_pos.ne') hge, hZ_lt θ hθ⟩
  have hZ_eq_int : ∀ θ ∈ Θ, Z θ = ∫ t in Θ, transProposalDensity ξ σN σT θ t ∂volume := by
    intro θ hθ
    have hint_t : IntegrableOn (fun t ↦ transProposalDensity ξ σN σT θ t) Θ volume :=
      (hcont_raw.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ ht ↦ ⟨hθ, ht⟩).integrableOn_compact (μ := volume) hΘ_compact
    dsimp only [Z]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun t ↦
        transProposalDensity_nonneg ξ σN σT θ t),
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ transProposalDensity_nonneg ξ σN σT θ t)]
  have hZ_cont : ContinuousOn Z Θ := by
    refine ContinuousOn.congr (fun θ₀ hθ₀ ↦ ?_) hZ_eq_int
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ cmax)
      (Eventually.of_forall fun θ ↦ (hm_raw.of_uncurry_left).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun θ hθ ↦ ae_restrict_of_forall_mem hΘ_meas fun t ht ↦ by
        rw [Real.norm_of_nonneg (transProposalDensity_nonneg ξ σN σT θ t)]
        exact hp_max (a := (θ, t)) ⟨hθ, ht⟩)
      (integrableOn_const hΘ_top) ?_
    filter_upwards [ae_restrict_mem hΘ_meas] with t ht
    exact (hcont_raw.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hθ ↦ ⟨hθ, ht⟩) θ₀ hθ₀
  have hq_cont : ContinuousOn (Function.uncurry (restrictedTransProposalDensity ξ σN σT Θ))
      (Θ ×ˢ Θ) := by
    have heq : Function.uncurry (restrictedTransProposalDensity ξ σN σT Θ) =
        fun p ↦ transProposalDensity ξ σN σT p.1 p.2 / Z p.1 := by ext ⟨θ, θ'⟩; rfl
    rw [heq]
    exact hcont_raw.div (hZ_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
      fun p hp ↦ (hZ_pos p.1 hp.1).ne'
  have hq_pos : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, 0 < restrictedTransProposalDensity ξ σN σT Θ θ θ' :=
    fun θ hθ θ' _ ↦
      div_pos (transProposalDensity_pos (hsurj θ (hΘ_sub hθ)) hσT hσN θ') (hZ_pos θ hθ)
  have hq_norm : ∀ θ ∈ Θ,
      ∫⁻ t in Θ, ENNReal.ofReal (restrictedTransProposalDensity ξ σN σT Θ θ t) ∂volume = 1 := by
    intro θ hθ
    have hZ_ne := (hZ_lt θ hθ).ne
    have hdiv : (fun t ↦ ENNReal.ofReal (restrictedTransProposalDensity ξ σN σT Θ θ t)) =
        fun t ↦ ENNReal.ofReal (Z θ)⁻¹ * ENNReal.ofReal (transProposalDensity ξ σN σT θ t) := by
      ext t; rw [restrictedTransProposalDensity_apply, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (hZ_pos θ hθ).le)]
    simp_rw [hdiv]
    rw [lintegral_const_mul' (ENNReal.ofReal (Z θ)⁻¹) _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_inv_of_pos (hZ_pos θ hθ), ENNReal.ofReal_toReal hZ_ne,
      ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp (hZ_pos θ hθ)).1.ne' hZ_ne]
  exact thm_geoergodic hΘ_compact hΘ_pos hπ_cont hπ_pos hπ_meas hπ_int hq_cont hq_pos hq_meas
    hq_norm hT_meas hT_inv_meas hT_bij hT_invL hT_invR hT_diff hT_det

end GaussianErgodicity

end UniformGeometricErgodicity

end Papers.arxiv_2607_13243
