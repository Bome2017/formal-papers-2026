module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.EulerClosureWitness

import PaperLib.Dynamics.Ergodic.PoissonChaos
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical

/-!
# Monatomic Ideal-Gas (`Φ = 0`, `γ = 5 / 3`) Gibbs Measure and Free Flow

Canonical Poisson–Maxwellian Gibbs equilibrium phase measure `idealGasGibbsMeasure` (`(1.9)`),
1-body and 2-body Mecke expectations, free-streaming flow `idealGasFreeFlow`, and measure
preservation under flow and spatial translations.

## Main declarations

* `Papers.«arxiv-2608.10612».idealGasDomain`, `Papers.«arxiv-2608.10612».idealGasPressure`,
  `Papers.«arxiv-2608.10612».idealGasTempInv`, `Papers.«arxiv-2608.10612».idealGasGibbsMeasure`:
  canonical Poisson–Maxwellian Gibbs equilibrium phase measure for `Φ = 0`.
* `Papers.«arxiv-2608.10612».idealGas_isGibbsPhaseMeasure`:
  verification of `IsGibbsPhaseMeasure` (`(1.9)`) under standard Lean axioms.
* `Papers.«arxiv-2608.10612».idealGasFreeFlow`,
  `Papers.«arxiv-2608.10612».measurePreserving_idealGasFreeFlow`,
  `Papers.«arxiv-2608.10612».measurePreserving_phaseConfigShift`:
  free-streaming microscopic dynamics `(q, v) ↦ (q + τ • v, v)` and measure preservation.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 237–378).
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Zero Pair Potential and Ideal-Gas Gibbs Measure -/

/-- The zero pair potential `Φ = 0`, `Φ' = 0` with range `R₀ = 1` satisfies
`IsFiniteRangeSmoothPotential`. -/
theorem isFiniteRangeSmoothPotential_zero :
    IsFiniteRangeSmoothPotential (fun _ ↦ 0) (fun _ ↦ 0) 1 := by
  rw [isFiniteRangeSmoothPotential_iff]
  exact ⟨zero_lt_one, rfl, fun r _ ↦ hasDerivAt_const r 0, fun _ _ ↦ ⟨rfl, rfl⟩,
    contDiff_const⟩

/-- Admissible thermodynamic domain `Ω_dom` (`ρ₀ > 0` and positive internal energy) for the
monatomic ideal gas (`Φ = 0`). -/
def idealGasDomain (p : ℝ × Space3 × ℝ) : Prop :=
  0 < p.1 ∧ (1 / 2 : ℝ) * p.1 * ‖p.2.1‖ ^ 2 < p.2.2

theorem idealGasDomain_iff (p : ℝ × Space3 × ℝ) :
    idealGasDomain p ↔ 0 < p.1 ∧ (1 / 2 : ℝ) * p.1 * ‖p.2.1‖ ^ 2 < p.2.2 := by rfl

/-- Monatomic ideal-gas pressure `P_eq(ρ₀, u₀, e₀) = (2 / 3) (e₀ - (1 / 2) ρ₀ ‖u₀‖²)`. -/
def idealGasPressure (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2)

theorem idealGasPressure_def (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) :
    idealGasPressure ρ₀ u₀ e₀ = (2 / 3 : ℝ) * (e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2) := by rfl

/-- Maxwellian inverse temperature parameter `A = 3 ρ₀ / (4 (e₀ - (1 / 2) ρ₀ ‖u₀‖²))` solving
`(8.4)` when `Φ = 0`. -/
def idealGasTempInv (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) : ℝ :=
  3 * ρ₀ / (4 * (e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2))

theorem idealGasTempInv_def (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) :
    idealGasTempInv ρ₀ u₀ e₀ = 3 * ρ₀ / (4 * (e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2)) := by rfl

theorem idealGasTempInv_pos {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ} (h : idealGasDomain (ρ₀, u₀, e₀)) :
    0 < idealGasTempInv ρ₀ u₀ e₀ := by
  have hρ : 0 < ρ₀ := h.1
  have hint : 0 < e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2 := sub_pos.mpr h.2
  dsimp [idealGasTempInv]
  positivity

/-- Maxwellian probability measure on `Space3` with inverse temperature `A` and drift `u₀`. -/
def idealGasVelMeasure (A : ℝ) (u₀ : Space3) : Measure Space3 :=
  (volume : Measure Space3).withDensity fun v ↦ ↑(maxwellianVelDensity A u₀ v).toNNReal

/-- Product reference measure `dq ⊗ M(v) dv` on `Space3 × Space3`. -/
def idealGasRefMeasure (A : ℝ) (u₀ : Space3) : Measure (Space3 × Space3) :=
  (volume : Measure Space3).prod (idealGasVelMeasure A u₀)

private lemma sigmaFinite_idealGasVelMeasure (A : ℝ) (u₀ : Space3) :
    SigmaFinite (idealGasVelMeasure A u₀) :=
  SigmaFinite.withDensity _

theorem sigmaFinite_idealGasRefMeasure (A : ℝ) (u₀ : Space3) :
    SigmaFinite (idealGasRefMeasure A u₀) := by
  have : SigmaFinite (idealGasVelMeasure A u₀) := sigmaFinite_idealGasVelMeasure A u₀
  dsimp [idealGasRefMeasure]
  infer_instance

scoped instance instSigmaFiniteIdealGasRef (A : ℝ) (u₀ : Space3) :
    SigmaFinite (idealGasRefMeasure A u₀) :=
  sigmaFinite_idealGasRefMeasure A u₀

/-- Ideal-gas Gibbs equilibrium phase measure `ν_eq(ρ₀, u₀, e₀)` realized as a Poisson point
process on `Space3 × Space3` with intensity `ρ₀ dq ⊗ M_{A, u₀}(v) dv`. -/
def idealGasGibbsMeasure (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) : Measure PhaseConfig :=
  poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure (idealGasTempInv ρ₀ u₀ e₀) u₀)

theorem idealGasGibbsMeasure_def (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) :
    idealGasGibbsMeasure ρ₀ u₀ e₀ =
      poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure (idealGasTempInv ρ₀ u₀ e₀) u₀) := by
  rfl

theorem isProbabilityMeasure_idealGasGibbsMeasure (ρ₀ : ℝ) (u₀ : Space3) (e₀ : ℝ) :
    IsProbabilityMeasure (idealGasGibbsMeasure ρ₀ u₀ e₀) := by
  dsimp [idealGasGibbsMeasure]
  infer_instance

private lemma idealGasVelMeasure_eq_ofReal (A : ℝ) (u₀ : Space3) :
    idealGasVelMeasure A u₀ =
      (volume : Measure Space3).withDensity
        fun v ↦ ENNReal.ofReal (maxwellianVelDensity A u₀ v) := rfl

private lemma isProbabilityMeasure_idealGasVelMeasure {A : ℝ} (hA : 0 < A) (u₀ : Space3) :
    IsProbabilityMeasure (idealGasVelMeasure A u₀) := by
  refine ⟨?_⟩
  rw [idealGasVelMeasure_eq_ofReal, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_maxwellianVelDensity hA u₀)
    (ae_of_all _ (maxwellianVelDensity_nonneg hA.le u₀))]
  rw [integral_maxwellianVelDensity hA u₀, ENNReal.ofReal_one]

private lemma isLocallyFiniteMeasure_idealGasRefMeasure {A : ℝ} (hA : 0 < A) (u₀ : Space3) :
    IsLocallyFiniteMeasure (idealGasRefMeasure A u₀) := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  dsimp [idealGasRefMeasure]
  infer_instance

private lemma lintegral_idealGasVelMeasure {A : ℝ} (_hA : 0 < A) (u₀ : Space3)
    {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂idealGasVelMeasure A u₀ =
      ∫⁻ v, f v * ENNReal.ofReal (maxwellianVelDensity A u₀ v) := by
  rw [idealGasVelMeasure_eq_ofReal, lintegral_withDensity_eq_lintegral_mul _
    ((continuous_maxwellianVelDensity A u₀).measurable.ennreal_ofReal) hf]
  exact lintegral_congr fun v ↦ mul_comm _ _

private lemma lintegral_idealGasRefMeasure {A : ℝ} (hA : 0 < A) (u₀ : Space3)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂idealGasRefMeasure A u₀ =
      ∫⁻ q, ∫⁻ v, f (q, v) * ENNReal.ofReal (maxwellianVelDensity A u₀ v) := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  rw [idealGasRefMeasure, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun q ↦ lintegral_idealGasVelMeasure hA u₀ (hf.comp measurable_prodMk_left)

private lemma lintegral_oneBody_tsum {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0)
    {h : Space3 × Space3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' p : ω.pts, h p.1) ∂poissonConfigMeasure z (idealGasRefMeasure A u₀) =
      (z : ℝ≥0∞) * ∫⁻ q, ∫⁻ v, h (q, v) * ENNReal.ofReal (maxwellianVelDensity A u₀ v) := by
  have : IsLocallyFiniteMeasure (idealGasRefMeasure A u₀) :=
    isLocallyFiniteMeasure_idealGasRefMeasure hA u₀
  have : NullSingletonClass (idealGasRefMeasure A u₀) :=
    ⟨fun ⟨q, v⟩ ↦ by
      have : SigmaFinite (idealGasVelMeasure A u₀) := sigmaFinite_idealGasVelMeasure A u₀
      rw [← Set.singleton_prod_singleton, idealGasRefMeasure, Measure.prod_prod,
        measure_singleton, zero_mul]⟩
  have h1 : ∫⁻ ω, (∑' p : ω.pts, h p.1) ∂poissonConfigMeasure z (idealGasRefMeasure A u₀) =
      (z : ℝ≥0∞) * ∫⁻ p, ∫⁻ _, h p ∂poissonConfigMeasure z (idealGasRefMeasure A u₀)
        ∂idealGasRefMeasure A u₀ := by
    simpa using lintegral_tsum_poissonConfigMeasure
      (z := z) (ν := idealGasRefMeasure A u₀) (F := fun qω ↦ h qω.1) (hh.comp measurable_fst)
  rw [h1]
  simp_rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_idealGasRefMeasure hA u₀ hh]

private lemma measurable_tsum_pts_ennreal {h : Space3 × Space3 → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1 := by
  have heq : (fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1) =
      (fun μ : Measure (Space3 × Space3) ↦ ∫⁻ p, h p ∂μ) ∘ PointConfig.toMeasure := by
    ext ω; exact (PointConfig.lintegral_toMeasure ω hh).symm
  rw [heq]
  exact (Measure.measurable_lintegral hh).comp PointConfig.measurable_toMeasure

private lemma measurable_pairTuple {α : Type*} [MeasurableSpace α]
    {f g : α → Space3 × Space3} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ pairTuple (f x) (g x) := by
  have heq : (fun x ↦ pairTuple (f x) (g x)) =
      fun x ↦ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Space3 × Space3)).symm (f x, g x) := by
    funext x i; fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
  rw [heq]
  exact (MeasurableEquiv.piFinTwo _).symm.measurable.comp (hf.prodMk hg)

private lemma lintegral_twoBody_tsum {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0)
    {h : (Fin 2 → Space3 × Space3) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' t : distinctTuples 2 ω.pts, h t.1)
        ∂poissonConfigMeasure z (idealGasRefMeasure A u₀) =
      (z : ℝ≥0∞) ^ 2 * ∫⁻ q₀, ∫⁻ q₁, ∫⁻ v₀, ∫⁻ v₁,
        h (pairTuple (q₀, v₀) (q₁, v₁)) *
          ENNReal.ofReal (maxwellianVelDensity A u₀ v₀) *
          ENNReal.ofReal (maxwellianVelDensity A u₀ v₁) := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  have : IsLocallyFiniteMeasure (idealGasRefMeasure A u₀) :=
    isLocallyFiniteMeasure_idealGasRefMeasure hA u₀
  have : NullSingletonClass (idealGasRefMeasure A u₀) :=
    ⟨fun ⟨q, v⟩ ↦ by
      rw [← Set.singleton_prod_singleton, idealGasRefMeasure, Measure.prod_prod,
        measure_singleton, zero_mul]⟩
  have h1 : ∫⁻ ω, (∑' t : distinctTuples 2 ω.pts, h t.1)
        ∂poissonConfigMeasure z (idealGasRefMeasure A u₀) =
      (z : ℝ≥0∞) ^ 2 * ∫⁻ t : Fin 2 → Space3 × Space3,
        ∫⁻ _, h t ∂poissonConfigMeasure z (idealGasRefMeasure A u₀)
          ∂Measure.pi (fun _ ↦ idealGasRefMeasure A u₀) := by
    simpa using lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure
      (z := z) (ν := idealGasRefMeasure A u₀) 2 (F := fun tω ↦ h tω.1) (hh.comp measurable_fst)
  rw [h1]
  simp_rw [lintegral_const, measure_univ, mul_one]
  congr 1
  have hmp := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ idealGasRefMeasure A u₀)).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinTwo _).symm.measurableEmbedding]
  have hpair_eq : (fun x : (Space3 × Space3) × (Space3 × Space3) ↦
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Space3 × Space3)).symm x) =
      fun x ↦ pairTuple x.1 x.2 := by
    funext ⟨p₀, p₁⟩; funext i; fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
  simp_rw [hpair_eq]
  have hmeas_pair : Measurable fun x : (Space3 × Space3) × (Space3 × Space3) ↦
      h (pairTuple x.1 x.2) := hh.comp (measurable_pairTuple measurable_fst measurable_snd)
  rw [lintegral_prod _ hmeas_pair.aemeasurable]
  have hmeas_inner : Measurable fun p₀ : Space3 × Space3 ↦
      ∫⁻ p₁, h (pairTuple p₀ p₁) ∂idealGasRefMeasure A u₀ :=
    hmeas_pair.lintegral_prod_right'
  rw [lintegral_idealGasRefMeasure hA u₀ hmeas_inner]
  refine lintegral_congr fun q₀ ↦ ?_
  have hmax : ∀ v₀ : Space3, Measurable fun p₁ : Space3 × Space3 ↦
      h (pairTuple (q₀, v₀) p₁) := fun v₀ ↦ hmeas_pair.comp (measurable_const.prodMk measurable_id)
  have heval : ∀ v₀ : Space3,
      (∫⁻ p₁, h (pairTuple (q₀, v₀) p₁) ∂idealGasRefMeasure A u₀) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ v₀) =
      ∫⁻ q₁, ∫⁻ v₁, h (pairTuple (q₀, v₀) (q₁, v₁)) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ v₀) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ v₁) := fun v₀ ↦ by
    have hm_inner : Measurable fun p₁ : Space3 × Space3 ↦
        h (pairTuple (q₀, v₀) p₁) * ENNReal.ofReal (maxwellianVelDensity A u₀ p₁.2) :=
      (hmax v₀).mul ((continuous_maxwellianVelDensity A u₀).measurable.ennreal_ofReal.comp
        measurable_snd)
    rw [lintegral_idealGasRefMeasure hA u₀ (hmax v₀),
      ← lintegral_mul_const _ hm_inner.lintegral_prod_right']
    refine lintegral_congr fun q₁ ↦ ?_
    have hm1 : Measurable fun v₁ : Space3 ↦
        h (pairTuple (q₀, v₀) (q₁, v₁)) * ENNReal.ofReal (maxwellianVelDensity A u₀ v₁) :=
      ((hmax v₀).comp measurable_prodMk_left).mul
        (continuous_maxwellianVelDensity A u₀).measurable.ennreal_ofReal
    rw [← lintegral_mul_const _ hm1]
    exact lintegral_congr fun v₁ ↦ by ring
  simp_rw [heval]
  have hmeas_swap : Measurable fun p : Space3 × Space3 ↦
      ∫⁻ v₁, h (pairTuple (q₀, p.1) (p.2, v₁)) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ p.1) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ v₁) := by
    refine Measurable.lintegral_prod_right' (f := fun x : (Space3 × Space3) × Space3 ↦
      h (pairTuple (q₀, x.1.1) (x.1.2, x.2)) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ x.1.1) *
        ENNReal.ofReal (maxwellianVelDensity A u₀ x.2)) ?_
    have hp : Measurable fun x : (Space3 × Space3) × Space3 ↦
        pairTuple (q₀, x.1.1) (x.1.2, x.2) :=
      measurable_pairTuple (measurable_const.prodMk (measurable_fst.comp measurable_fst))
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((hh.comp hp).mul ((continuous_maxwellianVelDensity A u₀).measurable.ennreal_ofReal.comp
      (measurable_fst.comp measurable_fst))).mul
      ((continuous_maxwellianVelDensity A u₀).measurable.ennreal_ofReal.comp measurable_snd)
  exact lintegral_lintegral_swap hmeas_swap.aemeasurable

/-! ### 2. Spatial Local Finiteness and Ideal-Gas Mecke Expectations -/

theorem ae_isSpatiallyLocallyFinite_poisson {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0) :
    ∀ᵐ ω ∂poissonConfigMeasure z (idealGasRefMeasure A u₀), IsSpatiallyLocallyFinite ω := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  have h_ball : ∀ n : ℕ,
      ∀ᵐ ω ∂poissonConfigMeasure z (idealGasRefMeasure A u₀),
        (ω.pts ∩ (Metric.closedBall (0 : Space3) n ×ˢ Set.univ)).Finite := fun n ↦ by
    let B : Set (Space3 × Space3) := Metric.closedBall (0 : Space3) n ×ˢ Set.univ
    have hBm : MeasurableSet B := measurableSet_closedBall.prod MeasurableSet.univ
    let F : PhaseConfig → ℝ≥0∞ := fun ω ↦ ∑' p : ω.pts, B.indicator (fun _ ↦ 1) p.1
    have hFm : Measurable F := measurable_tsum_pts_ennreal (measurable_const.indicator hBm)
    have hlint : ∫⁻ ω, F ω ∂poissonConfigMeasure z (idealGasRefMeasure A u₀) < ⊤ := by
      rw [lintegral_oneBody_tsum hA u₀ z (measurable_const.indicator hBm)]
      have h_eq : (∫⁻ q, ∫⁻ v, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, v) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v)) =
          volume (Metric.closedBall (0 : Space3) n) := by
        have h_in : ∀ q : Space3,
            (∫⁻ v, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, v) *
              ENNReal.ofReal (maxwellianVelDensity A u₀ v)) =
            (Metric.closedBall (0 : Space3) n).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := fun q ↦ by
          by_cases hq : q ∈ Metric.closedBall (0 : Space3) n
          · simp only [B, Set.mem_prod, hq, Set.mem_univ, and_self, Set.indicator_of_mem, one_mul]
            have h1 := measure_univ (μ := idealGasVelMeasure A u₀)
            rwa [idealGasVelMeasure_eq_ofReal, withDensity_apply _ MeasurableSet.univ,
              setLIntegral_univ] at h1
          · simp only [B, Set.mem_prod, hq, false_and, not_false_eq_true, Set.indicator_of_notMem,
              zero_mul, lintegral_zero]
        simp_rw [h_in]
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
      rw [h_eq]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top
    filter_upwards [ae_lt_top hFm hlint.ne] with ω hω
    have hω_enc : ((ω.pts ∩ B).encard : ℝ≥0∞) < ⊤ := by
      have h_eq_enc : ((ω.pts ∩ B).encard : ℝ≥0∞) = F ω := by
        rw [← PointConfig.toMeasure_apply ω hBm, ← setLIntegral_one (μ := ω.toMeasure) B,
          ← lintegral_indicator hBm,
          PointConfig.lintegral_toMeasure ω (measurable_const.indicator hBm)]
      rwa [h_eq_enc]
    rw [← Set.encard_ne_top_iff]
    intro htop
    rw [htop, ENat.toENNReal_top] at hω_enc
    exact lt_irrefl ⊤ hω_enc
  filter_upwards [ae_all_iff.mpr h_ball] with ω hω
  rw [isSpatiallyLocallyFinite_iff]
  intro Λ hΛ
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : Space3)
  obtain ⟨n, hn⟩ := exists_nat_ge (max R 0)
  refine (hω n).subset (Set.inter_subset_inter_right ω.pts (Set.prod_mono ?_ subset_rfl))
  exact hR.trans (Metric.closedBall_subset_closedBall ((le_max_left R 0).trans hn))

private lemma finite_pts_ball {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω) (R : ℝ) :
    {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) R}.Finite := by
  have hfin : (ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ)).Finite :=
    isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
  let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ))
  have : Finite Bω := hfin.to_subtype
  refine Finite.of_injective (fun p ↦ (⟨p.1.1, p.1.2, p.2, trivial⟩ : Bω)) ?_
  intro a b hab; exact Subtype.ext (Subtype.ext (congrArg (fun x : Bω ↦ x.1) hab))

private lemma finite_distinctTuples_ball {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (R : ℝ) :
    {t : distinctTuples 2 ω.pts |
      (t.1 0).1 ∈ Metric.ball (0 : Space3) R ∧
      (t.1 1).1 ∈ Metric.ball (0 : Space3) R}.Finite := by
  have hfin : (ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ)).Finite :=
    isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
  let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ))
  have : Finite Bω := hfin.to_subtype
  refine Finite.of_injective (fun t ↦ (fun i : Fin 2 ↦
    (⟨t.1.1 i, (mem_distinctTuples_iff.mp t.1.2).2 ⟨i, rfl⟩,
      by fin_cases i <;> [exact t.2.1; exact t.2.2], trivial⟩ : Bω))) ?_
  intro a b hab
  exact Subtype.ext (Subtype.ext
    (funext fun i ↦ Subtype.ext_iff.mp (congrArg (fun f ↦ f i) hab)))

theorem idealGas_oneBody_expectation_poly {A : ℝ} (hA : 0 < A) (u₀ : Space3) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (k : ℕ) {f₁ : Space3 × Space3 → ℝ} {R C : ℝ} (_hR : 0 < R) (hC : 0 ≤ C)
    (hf₁_meas : Measurable f₁) (hf₁_supp : ∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0)
    (hf₁_bd : ∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ k)) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    Integrable (oneBodyObs f₁) P ∧
      ∫ ω, oneBodyObs f₁ ω ∂P =
        ρ₀ * ∫ q : Space3, ∫ v : Space3, f₁ (q, v) * maxwellianVelDensity A u₀ v := by
  intro P
  have hdom : Integrable fun p : Space3 × Space3 ↦
      (Metric.ball (0 : Space3) R).indicator (fun _ ↦ C) p.1 *
        ((1 + ‖p.2‖ ^ k) * maxwellianVelDensity A u₀ p.2) := by
    have hq : Integrable (fun q : Space3 ↦
        (Metric.ball (0 : Space3) R).indicator (fun _ ↦ C) q) :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (C := C) measure_ball_lt_top.ne) measurableSet_ball
    have hv : Integrable fun v : Space3 ↦ (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v := by
      have h0 := integrable_maxwellianVelDensity hA u₀
      have hk := integrable_norm_pow_mul_maxwellianVelDensity hA u₀ k
      exact (h0.add hk).congr (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
    simpa only [← Measure.volume_eq_prod] using hq.mul_prod hv
  have aux_nonneg : ∀ (h : Space3 × Space3 → ℝ), Measurable h → (∀ p, 0 ≤ h p) →
      (∀ q v, R ≤ ‖q‖ → h (q, v) = 0) → (∀ q v, h (q, v) ≤ C * (1 + ‖v‖ ^ k)) →
      Integrable (fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1) P ∧
      ∫ ω : PhaseConfig, (∑' p : ω.pts, h p.1) ∂P =
        ρ₀ * ∫ q : Space3, ∫ v : Space3, h (q, v) * maxwellianVelDensity A u₀ v := by
    intro h hh_meas hh_nn hh_supp hh_bd
    let he : PhaseConfig → ℝ≥0∞ := fun ω ↦ ∑' p : ω.pts, ENNReal.ofReal (h p.1)
    have hhe_meas : Measurable he := measurable_tsum_pts_ennreal hh_meas.ennreal_ofReal
    have h_int_h : Integrable fun p : Space3 × Space3 ↦ h p * maxwellianVelDensity A u₀ p.2 := by
      refine hdom.mono
        ((hh_meas.mul ((continuous_maxwellianVelDensity A u₀).measurable.comp
          measurable_snd)).aestronglyMeasurable) (ae_of_all _ fun ⟨q, v⟩ ↦ ?_)
      have hMv := maxwellianVelDensity_nonneg hA.le u₀ v
      have hdom_nn : 0 ≤ (Metric.ball (0 : Space3) R).indicator (fun _ ↦ C) q *
          ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC) _) (mul_nonneg (by positivity) hMv)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nn _) hMv),
        Real.norm_eq_abs, abs_of_nonneg hdom_nn]
      by_cases hq : q ∈ Metric.ball (0 : Space3) R
      · rw [Set.indicator_of_mem hq]
        calc h (q, v) * maxwellianVelDensity A u₀ v
            ≤ C * (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v :=
              mul_le_mul_of_nonneg_right (hh_bd q v) hMv
          _ = C * ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) := mul_assoc _ _ _
      · have hqR : R ≤ ‖q‖ := by
          simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq
        simp only [hh_supp q v hqR, zero_mul, Set.indicator_of_notMem hq, le_refl]
    have hlint_eq : ∫⁻ ω, he ω ∂P =
        ENNReal.ofReal (ρ₀ *
          ∫ q : Space3, ∫ v : Space3, h (q, v) * maxwellianVelDensity A u₀ v) := by
      rw [lintegral_oneBody_tsum hA u₀ ρ₀.toNNReal hh_meas.ennreal_ofReal]
      have h_mul : (∫⁻ q, ∫⁻ v, ENNReal.ofReal (h (q, v)) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v)) =
          ENNReal.ofReal (∫ q : Space3, ∫ v : Space3, h (q, v) * maxwellianVelDensity A u₀ v) := by
        have h1 : ∀ q v, ENNReal.ofReal (h (q, v)) * ENNReal.ofReal (maxwellianVelDensity A u₀ v) =
            ENNReal.ofReal (h (q, v) * maxwellianVelDensity A u₀ v) := fun q v ↦
          (ENNReal.ofReal_mul (hh_nn (q, v))).symm
        simp_rw [h1]
        have hmeas_prod : Measurable fun p : Space3 × Space3 ↦
            ENNReal.ofReal (h p * maxwellianVelDensity A u₀ p.2) :=
          (hh_meas.mul ((continuous_maxwellianVelDensity A u₀).measurable.comp
            measurable_snd)).ennreal_ofReal
        rw [← lintegral_prod _ hmeas_prod.aemeasurable, ← Measure.volume_eq_prod]
        rw [← ofReal_integral_eq_lintegral_ofReal h_int_h (ae_of_all _ fun p ↦
          mul_nonneg (hh_nn p) (maxwellianVelDensity_nonneg hA.le u₀ p.2))]
        rw [Measure.volume_eq_prod, integral_prod _ h_int_h]
      have hcoe : (ρ₀.toNNReal : ℝ≥0∞) = ENNReal.ofReal ρ₀ := rfl
      rw [h_mul, hcoe, ← ENNReal.ofReal_mul hρ]
    have hae_fin : ∀ᵐ ω ∂P, ENNReal.ofReal (∑' p : ω.pts, h p.1) = he ω ∧
        (he ω).toReal = ∑' p : ω.pts, h p.1 := by
      filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
      have hfin : (ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ)).Finite :=
        isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
      let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ))
      have : Finite Bω := hfin.to_subtype
      have hsub : {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) R}.Finite := by
        refine Finite.of_injective (fun p ↦ (⟨p.1.1, p.1.2, p.2, trivial⟩ : Bω)) ?_
        intro a b hab; exact Subtype.ext (Subtype.ext (congrArg (fun x : Bω ↦ x.1) hab))
      let S : Finset ω.pts := hsub.toFinset
      have hts1 : ∑' p : ω.pts, h p.1 = ∑ p ∈ S, h p.1 := by
        refine tsum_eq_sum fun p hp ↦ ?_
        have hp' : R ≤ ‖p.1.1‖ := by
          simpa [S, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt] using hp
        exact hh_supp p.1.1 p.1.2 hp'
      have hts2 : he ω = ∑ p ∈ S, ENNReal.ofReal (h p.1) := by
        refine tsum_eq_sum fun p hp ↦ ?_
        have hp' : R ≤ ‖p.1.1‖ := by
          simpa [S, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt] using hp
        simp [hh_supp p.1.1 p.1.2 hp']
      rw [hts1, hts2, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hh_nn p.1), ENNReal.toReal_sum
        (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact ⟨rfl, Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hh_nn p.1)⟩
    have hae_eq : (fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1) =ᵐ[P] fun ω ↦ (he ω).toReal :=
      hae_fin.mono fun _ h ↦ h.2.symm
    have h_meas_ae : AEStronglyMeasurable (fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1) P :=
      hhe_meas.ennreal_toReal.aestronglyMeasurable.congr hae_eq.symm
    have h_hasFin : HasFiniteIntegral (fun ω : PhaseConfig ↦ ∑' p : ω.pts, h p.1) P := by
      rw [hasFiniteIntegral_iff_eNorm]
      have h_en : (fun ω : PhaseConfig ↦ ‖∑' p : ω.pts, h p.1‖ₑ) =ᵐ[P] he := by
        filter_upwards [hae_fin] with ω hω
        have hnn : 0 ≤ ∑' p : ω.pts, h p.1 := tsum_nonneg fun (p : ω.pts) ↦ hh_nn p.1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, hω.1]
      rw [lintegral_congr_ae h_en, hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨h_meas_ae, h_hasFin⟩, ?_⟩
    have h_ae_nn : ∀ᵐ ω : PhaseConfig ∂P, 0 ≤ ∑' p : ω.pts, h p.1 :=
      ae_of_all _ fun ω ↦ tsum_nonneg fun (p : ω.pts) ↦ hh_nn p.1
    rw [integral_eq_lintegral_of_nonneg_ae h_ae_nn h_meas_ae]
    have h_en : (fun ω : PhaseConfig ↦ ENNReal.ofReal (∑' p : ω.pts, h p.1)) =ᵐ[P] he :=
      hae_fin.mono fun _ h ↦ h.1
    rw [lintegral_congr_ae h_en, hlint_eq, ENNReal.toReal_ofReal]
    refine mul_nonneg hρ (integral_nonneg fun q ↦ integral_nonneg fun v ↦
      mul_nonneg (hh_nn (q, v)) (maxwellianVelDensity_nonneg hA.le u₀ v))
  let f₁p : Space3 × Space3 → ℝ := fun p ↦ max (f₁ p) 0
  let f₁m : Space3 × Space3 → ℝ := fun p ↦ max (-f₁ p) 0
  have hp_aux := aux_nonneg f₁p (hf₁_meas.max measurable_const)
    (fun p ↦ le_max_right _ _)
    (fun q v hq ↦ by simp [f₁p, hf₁_supp q v hq])
    (fun q v ↦ max_le ((le_abs_self _).trans (hf₁_bd q v)) (by positivity))
  have hm_aux := aux_nonneg f₁m (hf₁_meas.neg.max measurable_const)
    (fun p ↦ le_max_right _ _)
    (fun q v hq ↦ by simp [f₁m, hf₁_supp q v hq])
    (fun q v ↦ max_le ((neg_le_abs _).trans (hf₁_bd q v)) (by positivity))
  have hae_diff : oneBodyObs f₁ =ᵐ[P]
      fun ω ↦ (∑' p : ω.pts, f₁p p.1) - (∑' p : ω.pts, f₁m p.1) := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hfin : (ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ)).Finite :=
      isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
    let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) R ×ˢ Set.univ))
    have : Finite Bω := hfin.to_subtype
    have hsub : {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) R}.Finite := by
      refine Finite.of_injective (fun p ↦ (⟨p.1.1, p.1.2, p.2, trivial⟩ : Bω)) ?_
      intro a b hab; exact Subtype.ext (Subtype.ext (congrArg (fun x : Bω ↦ x.1) hab))
    have hs1 : Summable fun p : ω.pts ↦ f₁p p.1 := summable_of_ne_finset_zero (s := hsub.toFinset)
      fun p hp ↦ by
        have hp' : R ≤ ‖p.1.1‖ := by
          simpa [Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt] using hp
        simp [f₁p, hf₁_supp p.1.1 p.1.2 hp']
    have hs2 : Summable fun p : ω.pts ↦ f₁m p.1 := summable_of_ne_finset_zero (s := hsub.toFinset)
      fun p hp ↦ by
        have hp' : R ≤ ‖p.1.1‖ := by
          simpa [Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt] using hp
        simp [f₁m, hf₁_supp p.1.1 p.1.2 hp']
    rw [oneBodyObs_def, ← hs1.tsum_sub hs2]
    exact tsum_congr fun p ↦ (max_zero_sub_max_neg_zero_eq_self (f₁ p.1)).symm
  refine ⟨(hp_aux.1.sub hm_aux.1).congr hae_diff.symm, ?_⟩
  rw [integral_congr_ae hae_diff, integral_sub hp_aux.1 hm_aux.1, hp_aux.2, hm_aux.2, ← mul_sub]
  congr 1
  have h_int_p : Integrable fun p : Space3 × Space3 ↦ f₁p p * maxwellianVelDensity A u₀ p.2 := by
    refine hdom.mono ((hf₁_meas.max measurable_const).mul
      ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun ⟨q, v⟩ ↦ ?_)
    have hMv := maxwellianVelDensity_nonneg hA.le u₀ v
    have hdom_nn : 0 ≤ (Metric.ball (0 : Space3) R).indicator (fun _ ↦ C) q *
        ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC) _) (mul_nonneg (by positivity) hMv)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hMv),
      Real.norm_eq_abs, abs_of_nonneg hdom_nn]
    by_cases hq : q ∈ Metric.ball (0 : Space3) R
    · rw [Set.indicator_of_mem hq]
      calc f₁p (q, v) * maxwellianVelDensity A u₀ v
          ≤ C * (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v :=
            mul_le_mul_of_nonneg_right (max_le ((le_abs_self _).trans (hf₁_bd q v))
              (by positivity)) hMv
        _ = C * ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) := mul_assoc _ _ _
    · have hqR : R ≤ ‖q‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq
      simp only [hf₁_supp q v hqR, max_self, zero_mul, Set.indicator_of_notMem hq, le_refl]
  have h_int_m : Integrable fun p : Space3 × Space3 ↦ f₁m p * maxwellianVelDensity A u₀ p.2 := by
    refine hdom.mono ((hf₁_meas.neg.max measurable_const).mul
      ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun ⟨q, v⟩ ↦ ?_)
    have hMv := maxwellianVelDensity_nonneg hA.le u₀ v
    have hdom_nn : 0 ≤ (Metric.ball (0 : Space3) R).indicator (fun _ ↦ C) q *
        ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC) _) (mul_nonneg (by positivity) hMv)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hMv),
      Real.norm_eq_abs, abs_of_nonneg hdom_nn]
    by_cases hq : q ∈ Metric.ball (0 : Space3) R
    · rw [Set.indicator_of_mem hq]
      calc f₁m (q, v) * maxwellianVelDensity A u₀ v
          ≤ C * (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v :=
            mul_le_mul_of_nonneg_right (max_le ((neg_le_abs _).trans (hf₁_bd q v))
              (by positivity)) hMv
        _ = C * ((1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v) := mul_assoc _ _ _
    · have hqR : R ≤ ‖q‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq
      simp only [hf₁_supp q v hqR, neg_zero, max_self, zero_mul,
        Set.indicator_of_notMem hq, le_refl]
  have h_sub_int : Integrable fun p : Space3 × Space3 ↦ f₁ p * maxwellianVelDensity A u₀ p.2 :=
    (h_int_p.sub h_int_m).congr (ae_of_all _ fun p ↦ by
      dsimp only [Pi.sub_apply, f₁p, f₁m]
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self])
  have h_sub_eq : (fun p : Space3 × Space3 ↦
        f₁p p * maxwellianVelDensity A u₀ p.2 - f₁m p * maxwellianVelDensity A u₀ p.2) =
      fun p : Space3 × Space3 ↦ f₁ p * maxwellianVelDensity A u₀ p.2 := funext fun p ↦ by
    dsimp only [f₁p, f₁m]; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hp_prod : Integrable (fun p : Space3 × Space3 ↦
      f₁p p * maxwellianVelDensity A u₀ p.2) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hm_prod : Integrable (fun p : Space3 × Space3 ↦
      f₁m p * maxwellianVelDensity A u₀ p.2) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have h_sub_prod : Integrable (fun p : Space3 × Space3 ↦
      f₁ p * maxwellianVelDensity A u₀ p.2) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [← integral_prod _ h_int_p, ← integral_prod _ h_int_m, ← integral_sub hp_prod hm_prod,
    h_sub_eq, integral_prod _ h_sub_prod]

private def twoBodyF4 (A : ℝ) (u₀ : Space3) (h : (Fin 2 → Space3 × Space3) → ℝ) :
    ((Space3 × Space3) × Space3) × Space3 → ℝ :=
  fun x ↦ h (pairTuple (x.1.1.1, x.1.2) (x.1.1.2, x.2)) *
    maxwellianVelDensity A u₀ x.1.2 * maxwellianVelDensity A u₀ x.2

private lemma idealGas_twoBody_F4_layers {A : ℝ} (hA : 0 < A) (u₀ : Space3) (k : ℕ)
    {R C : ℝ} (hC : 0 ≤ C) {h : (Fin 2 → Space3 × Space3) → ℝ}
    (hh_supp : ∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → h u = 0)
    (hh_bd : ∀ u : Fin 2 → Space3 × Space3,
      |h u| ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k))
    (hh_meas : Measurable h) :
    (∀ q₀ q₁ v₀, Integrable fun v₁ ↦ twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) ∧
    (∀ q₀ q₁, Integrable fun v₀ ↦ ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) ∧
    (∀ q₀, Integrable fun q₁ ↦ ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) ∧
    Integrable fun q₀ ↦ ∫ q₁, ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
  have hvel_int : Integrable fun v : Space3 ↦ (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v :=
    ((integrable_maxwellianVelDensity hA u₀).add
      (integrable_norm_pow_mul_maxwellianVelDensity hA u₀ k)).congr
      (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
  let Ivel : ℝ := ∫ v : Space3, (1 + ‖v‖ ^ k) * maxwellianVelDensity A u₀ v
  have hI_nn : 0 ≤ Ivel := integral_nonneg fun v₁ ↦
    mul_nonneg (by positivity) (maxwellianVelDensity_nonneg hA.le u₀ v₁)
  have hq_int : Integrable fun q : Space3 ↦
      (Metric.ball (0 : Space3) R).indicator (fun _ ↦ (1 : ℝ)) q :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) measurableSet_ball
  have hdom4 : Integrable fun x : ((Space3 × Space3) × Space3) × Space3 ↦
      C * ((((Metric.ball (0 : Space3) R).indicator (fun _ ↦ (1 : ℝ)) x.1.1.1 *
          (Metric.ball (0 : Space3) R).indicator (fun _ ↦ (1 : ℝ)) x.1.1.2) *
        ((1 + ‖x.1.2‖ ^ k) * maxwellianVelDensity A u₀ x.1.2)) *
        ((1 + ‖x.2‖ ^ k) * maxwellianVelDensity A u₀ x.2)) := by
    simpa only [← Measure.volume_eq_prod] using
      (((hq_int.mul_prod hq_int).mul_prod hvel_int).mul_prod hvel_int).const_mul C
  have hm_pair : Measurable fun x : ((Space3 × Space3) × Space3) × Space3 ↦
      h (pairTuple (x.1.1.1, x.1.2) (x.1.1.2, x.2)) :=
    hh_meas.comp (measurable_pairTuple
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have hF4_int : Integrable (twoBodyF4 A u₀ h) := by
    refine hdom4.mono ((hm_pair.mul ((continuous_maxwellianVelDensity A u₀).measurable.comp
      (measurable_snd.comp measurable_fst))).mul
      ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun ⟨⟨⟨q₀, q₁⟩, v₀⟩, v₁⟩ ↦ ?_)
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
    have hdom_nn : 0 ≤ C * ((((Metric.ball (0 : Space3) R).indicator (fun _ ↦ (1 : ℝ)) q₀ *
        (Metric.ball (0 : Space3) R).indicator (fun _ ↦ (1 : ℝ)) q₁) *
        ((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀)) *
        ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁)) :=
      mul_nonneg hC (mul_nonneg (mul_nonneg (mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (mul_nonneg (by positivity) hM0)) (mul_nonneg (by positivity) hM1))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdom_nn]
    by_cases hq : q₀ ∈ Metric.ball (0 : Space3) R ∧ q₁ ∈ Metric.ball (0 : Space3) R
    · have hbd := hh_bd (pairTuple (q₀, v₀) (q₁, v₁))
      simp only [pairTuple_zero, pairTuple_one] at hbd
      dsimp [twoBodyF4]
      rw [Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2, one_mul, one_mul,
        abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hM1]
      calc |h (pairTuple (q₀, v₀) (q₁, v₁))| * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁
          ≤ C * (1 + ‖v₀‖ ^ k) * (1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
              maxwellianVelDensity A u₀ v₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hM0) hM1
        _ = C * (((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀) *
              ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁)) := by ring
    · rw [not_and_or, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
        not_lt, not_lt] at hq
      have h0 : h (pairTuple (q₀, v₀) (q₁, v₁)) = 0 :=
        hh_supp _ (by simpa only [pairTuple_zero, pairTuple_one] using hq)
      rw [twoBodyF4, h0, zero_mul, zero_mul, abs_zero]
      exact hdom_nn
  have hv1 : ∀ q₀ q₁ v₀, Integrable fun v₁ ↦ twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) :=
    fun q₀ q₁ v₀ ↦ by
      have hm1 : Measurable fun v₁ ↦ twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
        dsimp only [twoBodyF4]
        exact ((hh_meas.comp (measurable_pairTuple measurable_const
          (measurable_const.prodMk measurable_id))).mul measurable_const).mul
          (continuous_maxwellianVelDensity A u₀).measurable
      refine (hvel_int.const_mul (C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀)).mono
        hm1.aestronglyMeasurable (ae_of_all _ fun v₁ ↦ ?_)
      have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
      have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
      have hbd := hh_bd (pairTuple (q₀, v₀) (q₁, v₁))
      simp only [pairTuple_zero, pairTuple_one] at hbd
      dsimp only [twoBodyF4]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC
        (by positivity)) hM0) (mul_nonneg (by positivity) hM1)), abs_mul, abs_mul,
        abs_of_nonneg hM0, abs_of_nonneg hM1]
      calc |h (pairTuple (q₀, v₀) (q₁, v₁))| * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁
          ≤ C * (1 + ‖v₀‖ ^ k) * (1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
              maxwellianVelDensity A u₀ v₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hM0) hM1
        _ = C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
              ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁) := by ring
  have h3_int : Integrable fun p : (Space3 × Space3) × Space3 ↦
      ∫ v₁, twoBodyF4 A u₀ h (p, v₁) := by
    simpa [Measure.volume_eq_prod] using hF4_int.integral_prod_left
  have h2_int : Integrable fun q : Space3 × Space3 ↦
      ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h ((q, v₀), v₁) := by
    simpa [Measure.volume_eq_prod] using h3_int.integral_prod_left
  have h1_int : Integrable fun q₀ : Space3 ↦
      ∫ q₁, ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
    simpa [Measure.volume_eq_prod] using h2_int.integral_prod_left
  have hv0 : ∀ q₀ q₁, Integrable fun v₀ ↦ ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) :=
    fun q₀ q₁ ↦ by
      have hm0 : Measurable fun v₀ ↦ ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
        refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
        have hm01 : Measurable fun p : Space3 × Space3 ↦
            twoBodyF4 A u₀ h (((q₀, q₁), p.1), p.2) := by
          dsimp only [twoBodyF4]
          exact ((hh_meas.comp (measurable_pairTuple (measurable_const.prodMk measurable_fst)
            (measurable_const.prodMk measurable_snd))).mul
            ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_fst)).mul
            ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_snd)
        exact hm01.stronglyMeasurable
      refine (hvel_int.const_mul (C * Ivel)).mono hm0.aestronglyMeasurable
        (ae_of_all _ fun v₀ ↦ ?_)
      have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
      have hR_nn : 0 ≤ C * Ivel * ((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀) := by positivity
      rw [Real.norm_eq_abs (C * Ivel * _), abs_of_nonneg hR_nn]
      calc ‖∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖
          ≤ ∫ v₁, ‖twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v₁, C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
              ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁) := by
            refine integral_mono (hv1 q₀ q₁ v₀).norm
              (hvel_int.const_mul (C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀))
              fun v₁ ↦ ?_
            have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
            have hbd := hh_bd (pairTuple (q₀, v₀) (q₁, v₁))
            simp only [pairTuple_zero, pairTuple_one] at hbd
            rw [Real.norm_eq_abs]; dsimp [twoBodyF4]
            rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hM1]
            calc |h (pairTuple (q₀, v₀) (q₁, v₁))| * maxwellianVelDensity A u₀ v₀ *
                  maxwellianVelDensity A u₀ v₁
                ≤ C * (1 + ‖v₀‖ ^ k) * (1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
                    maxwellianVelDensity A u₀ v₁ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hM0) hM1
              _ = C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
                    ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁) := by ring
        _ = C * Ivel * ((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀) := by
            rw [integral_const_mul]; dsimp [Ivel]; ring
  have hq1 : ∀ q₀, Integrable fun q₁ ↦ ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) :=
    fun q₀ ↦ by
      have hm_q1 : Measurable fun q₁ ↦ ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
        refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
        refine StronglyMeasurable.integral_prod_right ?_
        have hm012 : Measurable fun x : (Space3 × Space3) × Space3 ↦
            twoBodyF4 A u₀ h (((q₀, x.1.1), x.1.2), x.2) := by
          dsimp only [twoBodyF4]
          exact ((hh_meas.comp (measurable_pairTuple
            (measurable_const.prodMk (measurable_snd.comp measurable_fst))
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
            ((continuous_maxwellianVelDensity A u₀).measurable.comp
              (measurable_snd.comp measurable_fst))).mul
            ((continuous_maxwellianVelDensity A u₀).measurable.comp measurable_snd)
        exact hm012.stronglyMeasurable
      refine (hq_int.const_mul (C * Ivel * Ivel)).mono hm_q1.aestronglyMeasurable
        (ae_of_all _ fun q₁ ↦ ?_)
      by_cases hq : q₁ ∈ Metric.ball (0 : Space3) R
      · have hR_nn : 0 ≤ C * Ivel * Ivel := by positivity
        rw [Set.indicator_of_mem hq, mul_one, Real.norm_eq_abs (C * Ivel * Ivel),
          abs_of_nonneg hR_nn]
        calc ‖∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖
            ≤ ∫ v₀, ‖∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ v₀, C * Ivel * ((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀) := by
              refine integral_mono (hv0 q₀ q₁).norm (hvel_int.const_mul (C * Ivel)) fun v₀ ↦ ?_
              have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
              calc ‖∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖
                  ≤ ∫ v₁, ‖twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)‖ :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ v₁, C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
                      ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁) := by
                    refine integral_mono (hv1 q₀ q₁ v₀).norm
                      (hvel_int.const_mul (C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀))
                      fun v₁ ↦ ?_
                    have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
                    have hbd := hh_bd (pairTuple (q₀, v₀) (q₁, v₁))
                    simp only [pairTuple_zero, pairTuple_one] at hbd
                    rw [Real.norm_eq_abs]; dsimp [twoBodyF4]
                    rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hM1]
                    calc |h (pairTuple (q₀, v₀) (q₁, v₁))| * maxwellianVelDensity A u₀ v₀ *
                          maxwellianVelDensity A u₀ v₁
                        ≤ C * (1 + ‖v₀‖ ^ k) * (1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
                            maxwellianVelDensity A u₀ v₁ :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hM0) hM1
                      _ = C * (1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀ *
                            ((1 + ‖v₁‖ ^ k) * maxwellianVelDensity A u₀ v₁) := by ring
                _ = C * Ivel * ((1 + ‖v₀‖ ^ k) * maxwellianVelDensity A u₀ v₀) := by
                    rw [integral_const_mul]; dsimp [Ivel]; ring
          _ = C * Ivel * Ivel := by rw [integral_const_mul]
      · have hqR : R ≤ ‖q₁‖ := by
          simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq
        have h0 : ∀ v₀ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) = 0 := fun v₀ v₁ ↦ by
          rw [twoBodyF4, hh_supp _ (Or.inr (by simpa only [pairTuple_one] using hqR)),
            zero_mul, zero_mul]
        rw [Set.indicator_of_notMem hq, mul_zero, norm_zero]
        simp_rw [h0, integral_zero, norm_zero]
        exact le_rfl
  exact ⟨hv1, hv0, hq1, h1_int⟩

private lemma idealGas_twoBody_nonneg {A : ℝ} (hA : 0 < A) (u₀ : Space3) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (k : ℕ) {R C : ℝ} (hC : 0 ≤ C) {h : (Fin 2 → Space3 × Space3) → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ u, 0 ≤ h u)
    (hh_supp : ∀ u, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → h u = 0)
    (hh_bd : ∀ u, h u ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k)) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    Integrable (fun ω : PhaseConfig ↦ ∑' t : distinctTuples 2 ω.pts, h t.1) P ∧
      ∫ ω : PhaseConfig, (∑' t : distinctTuples 2 ω.pts, h t.1) ∂P =
        ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
          twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) := by
  intro P
  have hh_abs : ∀ u, |h u| ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k) := fun u ↦ by
    rw [abs_of_nonneg (hh_nn u)]; exact hh_bd u
  obtain ⟨hv1, hv0, hq1, h1_int⟩ :=
    idealGas_twoBody_F4_layers hA u₀ k hC hh_supp hh_abs hh_meas
  let he : PhaseConfig → ℝ≥0∞ := fun ω ↦ ∑' t : distinctTuples 2 ω.pts, ENNReal.ofReal (h t.1)
  have hhe_meas : Measurable he := measurable_tsum_distinctTuples 2 hh_meas.ennreal_ofReal
  have hlint_eq : ∫⁻ ω, he ω ∂P =
      ENNReal.ofReal (ρ₀ ^ 2 *
        ∫ q₀, ∫ q₁, ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) := by
    rw [lintegral_twoBody_tsum hA u₀ ρ₀.toNNReal hh_meas.ennreal_ofReal]
    have h_in : (∫⁻ q₀, ∫⁻ q₁, ∫⁻ v₀, ∫⁻ v₁,
          ENNReal.ofReal (h (pairTuple (q₀, v₀) (q₁, v₁))) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v₀) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v₁)) =
        ENNReal.ofReal (∫ q₀, ∫ q₁, ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) := by
      have hF4_nn : ∀ q₀ q₁ v₀ v₁, 0 ≤ twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁) :=
        fun q₀ q₁ v₀ v₁ ↦
          mul_nonneg (mul_nonneg (hh_nn _) (maxwellianVelDensity_nonneg hA.le u₀ v₀))
            (maxwellianVelDensity_nonneg hA.le u₀ v₁)
      have hm_eq : ∀ q₀ q₁ v₀ v₁,
          ENNReal.ofReal (h (pairTuple (q₀, v₀) (q₁, v₁))) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v₀) *
            ENNReal.ofReal (maxwellianVelDensity A u₀ v₁) =
          ENNReal.ofReal (twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) := fun q₀ q₁ v₀ v₁ ↦ by
        dsimp [twoBodyF4]
        rw [← ENNReal.ofReal_mul (hh_nn _), ← ENNReal.ofReal_mul
          (mul_nonneg (hh_nn _) (maxwellianVelDensity_nonneg hA.le u₀ v₀))]
      simp_rw [hm_eq]
      have s1 : ∀ q₀ q₁ v₀,
          (∫⁻ v₁, ENNReal.ofReal (twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁))) =
          ENNReal.ofReal (∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) := fun q₀ q₁ v₀ ↦
        (ofReal_integral_eq_lintegral_ofReal (hv1 q₀ q₁ v₀) (ae_of_all _ (hF4_nn q₀ q₁ v₀))).symm
      simp_rw [s1]
      have s2 : ∀ q₀ q₁,
          (∫⁻ v₀, ENNReal.ofReal (∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁))) =
          ENNReal.ofReal (∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) := fun q₀ q₁ ↦
        (ofReal_integral_eq_lintegral_ofReal (hv0 q₀ q₁)
          (ae_of_all _ fun v₀ ↦ integral_nonneg (hF4_nn q₀ q₁ v₀))).symm
      simp_rw [s2]
      have s3 : ∀ q₀,
          (∫⁻ q₁, ENNReal.ofReal (∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁))) =
          ENNReal.ofReal (∫ q₁, ∫ v₀, ∫ v₁, twoBodyF4 A u₀ h (((q₀, q₁), v₀), v₁)) :=
        fun q₀ ↦ (ofReal_integral_eq_lintegral_ofReal (hq1 q₀) (ae_of_all _ fun q₁ ↦
          integral_nonneg fun v₀ ↦ integral_nonneg (hF4_nn q₀ q₁ v₀))).symm
      simp_rw [s3]
      exact (ofReal_integral_eq_lintegral_ofReal h1_int (ae_of_all _ fun q₀ ↦
        integral_nonneg fun q₁ ↦ integral_nonneg fun v₀ ↦
          integral_nonneg (hF4_nn q₀ q₁ v₀))).symm
    have hcoe : (ρ₀.toNNReal : ℝ≥0∞) = ENNReal.ofReal ρ₀ := rfl
    rw [h_in, hcoe, ← ENNReal.ofReal_pow hρ 2, ← ENNReal.ofReal_mul (sq_nonneg ρ₀)]
  have hae_fin : ∀ᵐ ω ∂P, ENNReal.ofReal (∑' t : distinctTuples 2 ω.pts, h t.1) = he ω ∧
      (he ω).toReal = ∑' t : distinctTuples 2 ω.pts, h t.1 := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hsub := finite_distinctTuples_ball hω R
    let S : Finset (distinctTuples 2 ω.pts) := hsub.toFinset
    have hts1 : ∑' t : distinctTuples 2 ω.pts, h t.1 = ∑ t ∈ S, h t.1 := by
      refine tsum_eq_sum fun t ht ↦ ?_
      have ht' : R ≤ ‖(t.1 0).1‖ ∨ R ≤ ‖(t.1 1).1‖ := by
        by_contra hnot
        rw [not_or, not_le, not_le] at hnot
        exact ht (hsub.mem_toFinset.mpr
          ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
           by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
      exact hh_supp t.1 ht'
    have hts2 : he ω = ∑ t ∈ S, ENNReal.ofReal (h t.1) := by
      refine tsum_eq_sum fun t ht ↦ ?_
      have ht' : R ≤ ‖(t.1 0).1‖ ∨ R ≤ ‖(t.1 1).1‖ := by
        by_contra hnot
        rw [not_or, not_le, not_le] at hnot
        exact ht (hsub.mem_toFinset.mpr
          ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
           by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
      simp [hh_supp t.1 ht']
    rw [hts1, hts2, ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hh_nn t.1), ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact ⟨rfl, Finset.sum_congr rfl fun t _ ↦ ENNReal.toReal_ofReal (hh_nn t.1)⟩
  have hae_eq : (fun ω : PhaseConfig ↦ ∑' t : distinctTuples 2 ω.pts, h t.1) =ᵐ[P]
      fun ω ↦ (he ω).toReal := hae_fin.mono fun _ h ↦ h.2.symm
  have h_meas_ae : AEStronglyMeasurable
      (fun ω : PhaseConfig ↦ ∑' t : distinctTuples 2 ω.pts, h t.1) P :=
    hhe_meas.ennreal_toReal.aestronglyMeasurable.congr hae_eq.symm
  have h_hasFin : HasFiniteIntegral
      (fun ω : PhaseConfig ↦ ∑' t : distinctTuples 2 ω.pts, h t.1) P := by
    rw [hasFiniteIntegral_iff_eNorm]
    have h_en : (fun ω : PhaseConfig ↦ ‖∑' t : distinctTuples 2 ω.pts, h t.1‖ₑ) =ᵐ[P] he := by
      filter_upwards [hae_fin] with ω hω
      have hnn : 0 ≤ ∑' t : distinctTuples 2 ω.pts, h t.1 :=
        tsum_nonneg fun (t : distinctTuples 2 ω.pts) ↦ hh_nn t.1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, hω.1]
    rw [lintegral_congr_ae h_en, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨h_meas_ae, h_hasFin⟩, ?_⟩
  have h_ae_nn : ∀ᵐ ω : PhaseConfig ∂P, 0 ≤ ∑' t : distinctTuples 2 ω.pts, h t.1 :=
    ae_of_all _ fun ω ↦ tsum_nonneg fun (t : distinctTuples 2 ω.pts) ↦ hh_nn t.1
  rw [integral_eq_lintegral_of_nonneg_ae h_ae_nn h_meas_ae]
  have h_en : (fun ω : PhaseConfig ↦ ENNReal.ofReal (∑' t : distinctTuples 2 ω.pts, h t.1)) =ᵐ[P]
      he := hae_fin.mono fun _ h ↦ h.1
  rw [lintegral_congr_ae h_en, hlint_eq, ENNReal.toReal_ofReal]
  exact mul_nonneg (sq_nonneg ρ₀) (integral_nonneg fun q₀ ↦ integral_nonneg fun q₁ ↦
    integral_nonneg fun v₀ ↦ integral_nonneg fun v₁ ↦
      mul_nonneg (mul_nonneg (hh_nn _) (maxwellianVelDensity_nonneg hA.le u₀ v₀))
        (maxwellianVelDensity_nonneg hA.le u₀ v₁))

theorem idealGas_twoBody_expectation_poly {A : ℝ} (hA : 0 < A) (u₀ : Space3) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (k : ℕ) {f₂ : (Fin 2 → Space3 × Space3) → ℝ} {R C : ℝ} (_hR : 0 < R)
    (hC : 0 ≤ C) (hf₂_meas : Measurable f₂)
    (hf₂_supp : ∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0)
    (hf₂_bd : ∀ u : Fin 2 → Space3 × Space3,
      |f₂ u| ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k)) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    Integrable (twoBodyObs f₂) P ∧
      ∫ ω, twoBodyObs f₂ ω ∂P =
        (1 / 2 : ℝ) * ρ₀ ^ 2 * ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
          f₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁ := by
  intro P
  let f₂p : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦ max (f₂ u) 0
  let f₂m : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦ max (-f₂ u) 0
  have hp_bd : ∀ u, f₂p u ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k) := fun u ↦
    max_le ((le_abs_self _).trans (hf₂_bd u)) (by positivity)
  have hm_bd : ∀ u, f₂m u ≤ C * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k) := fun u ↦
    max_le ((neg_le_abs _).trans (hf₂_bd u)) (by positivity)
  have hp_aux := idealGas_twoBody_nonneg hA u₀ hρ k hC (hf₂_meas.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun u hu ↦ by change max (f₂ u) 0 = 0; rw [hf₂_supp u hu, max_self]) hp_bd
  have hm_aux := idealGas_twoBody_nonneg hA u₀ hρ k hC
    (show Measurable fun u ↦ max (-f₂ u) 0 from hf₂_meas.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun u hu ↦ by rw [hf₂_supp u hu, neg_zero, max_self]) hm_bd
  have hae_diff : twoBodyObs f₂ =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * ((∑' t : distinctTuples 2 ω.pts, f₂p t.1) -
        (∑' t : distinctTuples 2 ω.pts, f₂m t.1)) := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hsub := finite_distinctTuples_ball hω R
    have hs1 : Summable fun t : distinctTuples 2 ω.pts ↦ f₂p t.1 :=
      summable_of_ne_finset_zero (s := hsub.toFinset) fun t ht ↦ by
        have ht' : R ≤ ‖(t.1 0).1‖ ∨ R ≤ ‖(t.1 1).1‖ := by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          exact ht (hsub.mem_toFinset.mpr
            ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
             by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
        dsimp [f₂p]; rw [hf₂_supp t.1 ht', max_self]
    have hs2 : Summable fun t : distinctTuples 2 ω.pts ↦ f₂m t.1 :=
      summable_of_ne_finset_zero (s := hsub.toFinset) fun t ht ↦ by
        have ht' : R ≤ ‖(t.1 0).1‖ ∨ R ≤ ‖(t.1 1).1‖ := by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          exact ht (hsub.mem_toFinset.mpr
            ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
             by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
        dsimp [f₂m]; rw [hf₂_supp t.1 ht', neg_zero, max_self]
    rw [twoBodyObs_def, ← hs1.tsum_sub hs2]
    congr 1; exact tsum_congr fun t ↦ (max_zero_sub_max_neg_zero_eq_self (f₂ t.1)).symm
  refine ⟨((hp_aux.1.sub hm_aux.1).const_mul (1 / 2 : ℝ)).congr hae_diff.symm, ?_⟩
  rw [integral_congr_ae hae_diff, integral_const_mul]
  dsimp only [f₂p, f₂m]
  rw [integral_sub hp_aux.1 hm_aux.1, hp_aux.2, hm_aux.2, ← mul_sub, ← mul_assoc]
  congr 1
  obtain ⟨hp_v1, hp_v0, hp_q1, hp_q0⟩ := idealGas_twoBody_F4_layers hA u₀ k (R := R) hC
    (h := fun u ↦ max (f₂ u) 0)
    (fun u hu ↦ by simp [hf₂_supp u hu])
    (fun u ↦ by rw [abs_of_nonneg (le_max_right _ _)]; exact hp_bd u)
    (hf₂_meas.max measurable_const)
  obtain ⟨hm_v1, hm_v0, hm_q1, hm_q0⟩ := idealGas_twoBody_F4_layers hA u₀ k (R := R) hC
    (h := fun u ↦ max (-f₂ u) 0)
    (fun u hu ↦ by simp [hf₂_supp u hu])
    (fun u ↦ by rw [abs_of_nonneg (le_max_right _ _)]; exact hm_bd u)
    (show Measurable fun u ↦ max (-f₂ u) 0 from hf₂_meas.neg.max measurable_const)
  rw [← integral_sub hp_q0 hm_q0]
  refine integral_congr_ae (ae_of_all _ fun q₀ ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← integral_sub (hp_q1 q₀) (hm_q1 q₀)]
  refine integral_congr_ae (ae_of_all _ fun q₁ ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← integral_sub (hp_v0 q₀ q₁) (hm_v0 q₀ q₁)]
  refine integral_congr_ae (ae_of_all _ fun v₀ ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← integral_sub (hp_v1 q₀ q₁ v₀) (hm_v1 q₀ q₁ v₀)]
  refine integral_congr_ae (ae_of_all _ fun v₁ ↦ ?_)
  dsimp [twoBodyF4, f₂p, f₂m]
  rw [← sub_mul, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

/-- Verification of the Gibbs equilibrium characterization `IsGibbsPhaseMeasure` (`(1.9)`) for the
monatomic ideal gas (`Φ = 0`, `g₂ ≡ 1`). -/
theorem idealGas_isGibbsPhaseMeasure :
    IsGibbsPhaseMeasure (fun _ ↦ 0) (fun _ ↦ 0) idealGasPressure idealGasGibbsMeasure
      idealGasDomain := by
  rw [isGibbsPhaseMeasure_iff]
  intro ρ₀ u₀ e₀ hΩ
  have hρ : 0 < ρ₀ := hΩ.1
  have hA : 0 < idealGasTempInv ρ₀ u₀ e₀ := idealGasTempInv_pos hΩ
  let A := idealGasTempInv ρ₀ u₀ e₀
  have : SigmaFinite (idealGasRefMeasure A u₀) := sigmaFinite_idealGasRefMeasure A u₀
  have hprob : IsProbabilityMeasure (idealGasGibbsMeasure ρ₀ u₀ e₀) := by
    dsimp [idealGasGibbsMeasure]; infer_instance
  refine ⟨hρ, hprob, ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal, ?_⟩
  refine ⟨A, fun _ ↦ 1, 1, hA, continuous_const, fun _ ↦ zero_le_one, fun _ ↦ le_rfl,
    by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro f₁ R C hR hC hf₁_diff hf₁_supp hf₁_bd
    exact idealGas_oneBody_expectation_poly hA u₀ hρ.le 3 hR hC
      (hf₁_diff.continuous.measurable) hf₁_supp hf₁_bd
  · intro f₂ R C hR hC hf₂_diff hf₂_supp hf₂_bd
    have hbd' : ∀ u : Fin 2 → Space3 × Space3,
        |f₂ u| ≤ C * (1 + ‖(u 0).2‖ ^ 1) * (1 + ‖(u 1).2‖ ^ 1) := fun u ↦ by
      refine (hf₂_bd u).trans ?_
      simp only [pow_one]
      have h0 : 0 ≤ ‖(u 0).2‖ := norm_nonneg _
      have h1 : 0 ≤ ‖(u 1).2‖ := norm_nonneg _
      have hineq : 1 + ‖(u 0).2‖ + ‖(u 1).2‖ ≤ (1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖) := by
        nlinarith
      calc C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)
          ≤ C * ((1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖)) := mul_le_mul_of_nonneg_left hineq hC
        _ = C * (1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖) := (mul_assoc _ _ _).symm
    dsimp only [idealGasGibbsMeasure]
    simpa only [mul_one] using idealGas_twoBody_expectation_poly hA u₀ hρ.le 1 hR hC
      (hf₂_diff.continuous.measurable) hf₂_supp hbd'
  · have hint : e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2 ≠ 0 := (sub_pos.mpr hΩ.2).ne'
    simp only [zero_mul, integral_zero, mul_zero, add_zero, A, idealGasTempInv]
    field_simp [hρ.ne', hint]; ring
  · have hint : e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2 ≠ 0 := (sub_pos.mpr hΩ.2).ne'
    simp only [mul_zero, zero_mul, integral_zero, sub_zero, A, idealGasTempInv, idealGasPressure]
    field_simp [hρ.ne', hint]; ring

/-! ### 3. Free-Streaming Flow and Translation Invariance -/

private def freeFlowMap (τ : ℝ) : (Space3 × Space3) ≃ᵐ (Space3 × Space3) where
  toFun p := (p.1 + τ • p.2, p.2)
  invFun p := (p.1 - τ • p.2, p.2)
  left_inv := by rintro ⟨q, v⟩; simp
  right_inv := by rintro ⟨q, v⟩; simp
  measurable_toFun := by
    change Measurable fun p : Space3 × Space3 ↦ (p.1 + τ • p.2, p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p : Space3 × Space3 ↦ (p.1 - τ • p.2, p.2)
    fun_prop

private def spatialShiftMap (y : Space3) : (Space3 × Space3) ≃ᵐ (Space3 × Space3) where
  toFun p := (p.1 - y, p.2)
  invFun p := (p.1 + y, p.2)
  left_inv := by rintro ⟨q, v⟩; simp
  right_inv := by rintro ⟨q, v⟩; simp
  measurable_toFun := by
    change Measurable fun p : Space3 × Space3 ↦ (p.1 - y, p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p : Space3 × Space3 ↦ (p.1 + y, p.2)
    fun_prop

private lemma isBounded_preimage_freeFlowMap (τ : ℝ) {Λ : Set (Space3 × Space3)}
    (hΛ : IsBounded Λ) : IsBounded ((freeFlowMap τ) ⁻¹' Λ) := by
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : Space3 × Space3)
  have hcb : IsBounded (Metric.closedBall (0 : Space3 × Space3) ((1 + |τ|) * max R 0)) :=
    Metric.isBounded_closedBall
  refine hcb.subset fun ⟨q, v⟩ hmem ↦ ?_
  have hmem' := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hmem'
  have hnorm : ‖(q + τ • v, v)‖ ≤ max R 0 := hmem'.trans (le_max_left R 0)
  have h1 : ‖q + τ • v‖ ≤ max R 0 := (le_max_left _ _).trans hnorm
  have h2 : ‖v‖ ≤ max R 0 := (le_max_right _ _).trans hnorm
  have hq : ‖q‖ ≤ (1 + |τ|) * max R 0 := by
    have ht : ‖q‖ = ‖(q + τ • v) - τ • v‖ := by simp
    rw [ht]
    calc ‖(q + τ • v) - τ • v‖ ≤ ‖q + τ • v‖ + ‖τ • v‖ := norm_sub_le _ _
      _ = ‖q + τ • v‖ + |τ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ max R 0 + |τ| * max R 0 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (1 + |τ|) * max R 0 := by ring
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hq (le_trans h2 (le_mul_of_one_le_left (le_max_right _ _)
    (by linarith [abs_nonneg τ])))

/-- Free-streaming microscopic flow `(q, v) ↦ (q + τ • v, v)` on `PhaseConfig`. -/
def idealGasFreeFlow (τ : ℝ) (ω : PhaseConfig) : PhaseConfig :=
  ⟨freeFlowMap τ '' ω.pts, isLocallyFiniteSet_iff.mpr fun Λ hΛ ↦ by
    refine ((isLocallyFiniteSet_iff.mp ω.isLocallyFinite
      (isBounded_preimage_freeFlowMap τ hΛ)).image (freeFlowMap τ)).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hpΛ⟩
    exact ⟨p, ⟨hp, hpΛ⟩, rfl⟩⟩

theorem pts_idealGasFreeFlow (τ : ℝ) (ω : PhaseConfig) :
    (idealGasFreeFlow τ ω).pts = (fun p : Space3 × Space3 ↦ (p.1 + τ • p.2, p.2)) '' ω.pts := by
  unfold idealGasFreeFlow freeFlowMap
  rfl

theorem idealGasFreeFlow_zero (ω : PhaseConfig) : idealGasFreeFlow 0 ω = ω := by
  ext1; rw [pts_idealGasFreeFlow]
  ext ⟨q, v⟩; simp

theorem idealGasFreeFlow_add (τ₁ τ₂ : ℝ) (ω : PhaseConfig) :
    idealGasFreeFlow (τ₁ + τ₂) ω = idealGasFreeFlow τ₂ (idealGasFreeFlow τ₁ ω) := by
  ext1; simp only [pts_idealGasFreeFlow]
  ext ⟨q, v⟩; constructor
  · rintro ⟨p, hp, hpe⟩
    have hq := congrArg Prod.fst hpe
    have hv := congrArg Prod.snd hpe
    dsimp only at hq hv
    refine ⟨(p.1 + τ₁ • p.2, p.2), ⟨p, hp, rfl⟩, Prod.ext ?_ hv⟩
    dsimp only; rw [← hq, add_smul, add_assoc]
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpe⟩
    have hq := congrArg Prod.fst hpe
    have hv := congrArg Prod.snd hpe
    dsimp only at hq hv
    refine ⟨p, hp, Prod.ext ?_ hv⟩
    dsimp only; rw [← hq, add_smul, add_assoc]

private lemma measurePreserving_freeFlowMap {A : ℝ} (hA : 0 < A) (u₀ : Space3) (τ : ℝ) :
    MeasurePreserving (freeFlowMap τ) (idealGasRefMeasure A u₀) (idealGasRefMeasure A u₀) := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  have : SigmaFinite (idealGasVelMeasure A u₀) := sigmaFinite_idealGasVelMeasure A u₀
  refine ⟨(freeFlowMap τ).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (freeFlowMap τ).measurable hS, idealGasRefMeasure,
    Measure.prod_apply_symm ((freeFlowMap τ).measurable hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v ↦ ?_
  have heq : (fun q : Space3 ↦ (q, v)) ⁻¹' ((freeFlowMap τ) ⁻¹' S) =
      (fun q : Space3 ↦ q + τ • v) ⁻¹' ((fun q : Space3 ↦ (q, v)) ⁻¹' S) := by
    ext q; rfl
  rw [heq]
  exact (measurePreserving_add_right volume (τ • v)).measure_preimage
    ((hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

private lemma measurePreserving_spatialShiftMap (A : ℝ) (u₀ : Space3) (y : Space3) :
    MeasurePreserving (spatialShiftMap y) (idealGasRefMeasure A u₀) (idealGasRefMeasure A u₀) := by
  have : SigmaFinite (idealGasVelMeasure A u₀) := sigmaFinite_idealGasVelMeasure A u₀
  exact (measurePreserving_sub_right (volume : Measure Space3) y).prod
    (MeasurePreserving.id (idealGasVelMeasure A u₀))

private lemma measurePreserving_configEquiv {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0)
    (e : (Space3 × Space3) ≃ᵐ (Space3 × Space3))
    (he_mp : MeasurePreserving e (idealGasRefMeasure A u₀) (idealGasRefMeasure A u₀))
    (f : PhaseConfig → PhaseConfig)
    (hf_pts : ∀ ω : PhaseConfig, (f ω).pts = e '' ω.pts)
    (hf_meas : Measurable f) :
    MeasurePreserving f (poissonConfigMeasure z (idealGasRefMeasure A u₀))
      (poissonConfigMeasure z (idealGasRefMeasure A u₀)) := by
  have : IsProbabilityMeasure (idealGasVelMeasure A u₀) :=
    isProbabilityMeasure_idealGasVelMeasure hA u₀
  have : SigmaFinite (idealGasVelMeasure A u₀) := sigmaFinite_idealGasVelMeasure A u₀
  have : IsLocallyFiniteMeasure (idealGasRefMeasure A u₀) :=
    isLocallyFiniteMeasure_idealGasRefMeasure hA u₀
  have : NullSingletonClass (idealGasRefMeasure A u₀) :=
    ⟨fun ⟨q, v⟩ ↦ by
      rw [← Set.singleton_prod_singleton, idealGasRefMeasure, Measure.prod_prod,
        measure_singleton, zero_mul]⟩
  have he_z : MeasurePreserving e (z • idealGasRefMeasure A u₀) (z • idealGasRefMeasure A u₀) :=
    he_mp.smul_measure z
  have hlaw := MeasureTheory.measurePreserving_map_poissonLaw he_z
  have hf_eq : f = PointConfig.ofMeasure ∘ (Measure.map e ∘ PointConfig.toMeasure) := by
    ext ω
    dsimp only [Function.comp_apply]
    have hto : (f ω).toMeasure = ω.toMeasure.map e := by
      ext S hS
      rw [Measure.map_apply e.measurable hS, PointConfig.toMeasure_apply _ hS,
        PointConfig.toMeasure_apply _ (hS.preimage e.measurable), hf_pts ω]
      have him : e '' ω.pts ∩ S = e '' (ω.pts ∩ e ⁻¹' S) := by
        ext x; constructor
        · rintro ⟨⟨p, hp, rfl⟩, hxS⟩; exact ⟨p, ⟨hp, hxS⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpS⟩
      rw [him, e.injective.encard_image]
    rw [← hto, PointConfig.ofMeasure_toMeasure]
  refine ⟨hf_meas, ?_⟩
  rw [hf_eq, ← Measure.map_map PointConfig.measurable_ofMeasure
      (hlaw.measurable.comp PointConfig.measurable_toMeasure),
    ← Measure.map_map hlaw.measurable PointConfig.measurable_toMeasure,
    map_toMeasure_poissonConfigMeasure, hlaw.map_eq, ← map_toMeasure_poissonConfigMeasure,
    Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    show (PointConfig.ofMeasure ∘ PointConfig.toMeasure : PhaseConfig → PhaseConfig) = id from
      funext PointConfig.ofMeasure_toMeasure, Measure.map_id]

theorem measurable_idealGasFreeFlow (τ : ℝ) : Measurable (idealGasFreeFlow τ) := by
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  have heq : (fun ω : PhaseConfig ↦ ((idealGasFreeFlow τ ω).pts ∩ Λ).ncard) =
      fun ω : PhaseConfig ↦ (ω.pts ∩ (freeFlowMap τ) ⁻¹' Λ).ncard := by
    ext ω
    have him : (idealGasFreeFlow τ ω).pts ∩ Λ =
        freeFlowMap τ '' (ω.pts ∩ (freeFlowMap τ) ⁻¹' Λ) := by
      ext x; constructor
      · rintro ⟨⟨p, hp, rfl⟩, hxΛ⟩; exact ⟨p, ⟨hp, hxΛ⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpΛ⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpΛ⟩
    rw [him, Set.ncard_image_of_injective _ (freeFlowMap τ).injective]
  rw [heq]
  exact measurable_ncard_inter_of_isBounded (isBounded_preimage_freeFlowMap τ hΛb)
    (hΛm.preimage (freeFlowMap τ).measurable)

theorem measurePreserving_idealGasFreeFlow {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0)
    (τ : ℝ) :
    MeasurePreserving (idealGasFreeFlow τ) (poissonConfigMeasure z (idealGasRefMeasure A u₀))
      (poissonConfigMeasure z (idealGasRefMeasure A u₀)) :=
  measurePreserving_configEquiv hA u₀ z (freeFlowMap τ) (measurePreserving_freeFlowMap hA u₀ τ)
    (idealGasFreeFlow τ) (fun _ ↦ rfl) (measurable_idealGasFreeFlow τ)

theorem measurePreserving_phaseConfigShift {A : ℝ} (hA : 0 < A) (u₀ : Space3) (z : ℝ≥0)
    (y : Space3) :
    MeasurePreserving (phaseConfigShift y) (poissonConfigMeasure z (idealGasRefMeasure A u₀))
      (poissonConfigMeasure z (idealGasRefMeasure A u₀)) :=
  measurePreserving_configEquiv hA u₀ z (spatialShiftMap y)
    (measurePreserving_spatialShiftMap A u₀ y) (phaseConfigShift y)
    (fun ω ↦ pts_phaseConfigShift y ω) (measurable_phaseConfigShift y)

end Papers.arxiv_2608_10612
