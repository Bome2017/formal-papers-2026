module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2604_14061.GaussianExample1D
public import Papers.arxiv_2604_14061.IncrementalPhi
public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion
public import Papers.arxiv_2604_14061.Tensorization

import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gaussian Example Verification: Rescaling and Diagonalized Multivariate Tensorization

This module builds on `Papers.«arxiv-2604.14061».GaussianExample1D` to complete the Gaussian
example verification in Section III (lines 342–344) of Jingbo Liu, *Two-Sided Bounds for
Entropic Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`),
under standard Lean axioms:

1. **Rescaling and change of variables for $\mathcal{N}(0, \sigma^2)$** ($\sigma > 0$, lines
   342–343): scaling identities for `infoConstrainedOT`, `infoRegularizedOT`, `selfRateDistortion`,
   `incrementalPhi`, and its tail integral, Gaussian law identification, limits, $\Theta$-bounds,
   and linear isometry transport invariance.
2. **General positive semidefinite $\mathcal{N}(0, S)$** (line 344): degenerate zero-variance
   vanishing, spectral diagonalization, recursive `l2ProdMeasure` tensorization over `d : ℕ`,
   $\beta \downarrow 0$ limits, $\Theta((\mathrm{tr}\, S)/\beta)$ asymptotics, and
   universal-constant verification.

## Source correspondence

* `ISIT2026.tex`, Section III (lines 342–344).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_14061

/-! ### Shared Private Helpers -/

private lemma integrable_norm_sq_stdGaussian_fin_one :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
  integrable_norm_sq_stdGaussian

private lemma klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma isCoupling_and_mutualInfo_map_prodCongr {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {γ : Measure X₁} {μ : Measure X₂} [IsFiniteMeasure γ] [IsFiniteMeasure μ]
    {ρ : Measure (X₁ × X₂)} (hρ : TauCeti.IsCoupling ρ γ μ)
    (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂) :
    TauCeti.IsCoupling (ρ.map (e₁.prodCongr e₂)) (γ.map e₁) (μ.map e₂) ∧
      InformationTheory.mutualInfo (ρ.map (e₁.prodCongr e₂)) =
        InformationTheory.mutualInfo ρ := by
  have : IsFiniteMeasure ρ := hρ.isFiniteMeasure
  have hc' : TauCeti.IsCoupling (ρ.map (e₁.prodCongr e₂)) (γ.map e₁) (μ.map e₂) :=
    hρ.map e₁.measurable e₂.measurable
  have hprod : (γ.prod μ).map (e₁.prodCongr e₂) = (γ.map e₁).prod (μ.map e₂) := by
    change (γ.prod μ).map (Prod.map e₁ e₂) = _
    rw [← Measure.map_prod_map γ μ e₁.measurable e₂.measurable]
  refine ⟨hc', ?_⟩
  rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def, hc'.fst_eq,
    hc'.snd_eq, hρ.fst_eq, hρ.snd_eq, ← hprod]
  exact klDiv_map_equiv ρ (γ.prod μ) (e₁.prodCongr e₂)

private def splitFinSucc (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) where
  toFun x :=
    WithLp.toLp 2 (EuclideanSpace.single 0 (x 0), WithLp.toLp 2 fun i : Fin d ↦ x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons (p.fst 0) p.snd.ofLp)
  left_inv x := PiLp.ext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; simp) (PiLp.ext fun _ ↦ by simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp

private lemma tendsto_finset_sum_local {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_local s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma isTheta_nonneg_of_bounds {f g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hg : ∀ᶠ x in atTop, 0 ≤ g x)
    (hup : ∀ᶠ x in atTop, f x ≤ c₁ * g x) (hlo : ∀ᶠ x in atTop, g x ≤ c₂ * f x) :
    Asymptotics.IsTheta atTop f g := by
  refine ⟨Asymptotics.IsBigO.of_bound c₁ ?_, Asymptotics.IsBigO.of_bound c₂ ?_⟩
  · filter_upwards [hf, hg, hup] with x hfx hgx hx
    rwa [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx]
  · filter_upwards [hf, hg, hlo] with x hfx hgx hx
    rwa [Real.norm_of_nonneg hgx, Real.norm_of_nonneg hfx]

/-! ### 1. Rescaling, Linear Isometry Transport, and $\mathcal{N}(0, \sigma^2)$ -/

section RescalingAndIsometryTransport

private def smulMeasEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) : E ≃ᵐ E where
  toFun z := s • z
  invFun z := s⁻¹ • z
  left_inv z := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  right_inv z := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  measurable_toFun := (continuous_const_smul s).measurable
  measurable_invFun := (continuous_const_smul s⁻¹).measurable

private lemma infoConstrainedOT_map_scale_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (e₁ e₂ : E ≃ᵐ F) {c : ℝ} (hc : 0 < c) (hinner : ∀ x y, ⟪e₁ x, e₂ y⟫ = c * ⟪x, y⟫)
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ' : Integrable (fun y : F ↦ ‖y‖ ^ 2) (γ.map e₁))
    (hμ' : Integrable (fun z : F ↦ ‖z‖ ^ 2) (μ.map e₂)) (R : ℝ) :
    c * infoConstrainedOT γ μ R ≤ infoConstrainedOT (γ.map e₁) (μ.map e₂) R := by
  let pe : E × E ≃ᵐ F × F := e₁.prodCongr e₂
  rw [← le_div_iff₀' hc, infoConstrainedOT_def]
  refine csSup_le (Set.Nonempty.image _ ⟨_, prod_mem_admissibleInfoCouplings _ _ R⟩) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  rcases mem_admissibleInfoCouplings_iff.mp hρ with ⟨hcoupl, hm⟩
  obtain ⟨hc_fwd, hmi_fwd⟩ := isCoupling_and_mutualInfo_map_prodCongr hcoupl e₁ e₂
  have hmem : ρ.map pe ∈ admissibleInfoCouplings (γ.map e₁) (μ.map e₂) R :=
    mem_admissibleInfoCouplings_iff.mpr ⟨hc_fwd, hmi_fwd ▸ hm⟩
  have heq : (fun p : E × E ↦ ⟪(pe p).1, (pe p).2⟫) = fun p : E × E ↦ c * ⟪p.1, p.2⟫ :=
    funext fun p ↦ hinner p.1 p.2
  have hint : ∫ q : F × F, ⟪q.1, q.2⟫ ∂(ρ.map pe) = c * ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ := by
    rw [integral_map pe.measurable.aemeasurable continuous_inner.aestronglyMeasurable, heq,
      integral_const_mul]
  dsimp only; rw [le_div_iff₀' hc, ← hint]
  exact le_infoConstrainedOT_of_mem hmem hγ' hμ'

private lemma infoConstrainedOT_map_scale {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (e₁ e₂ : E ≃ᵐ F) {c : ℝ} (hc : 0 < c) (hinner : ∀ x y, ⟪e₁ x, e₂ y⟫ = c * ⟪x, y⟫)
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (hγ' : Integrable (fun y : F ↦ ‖y‖ ^ 2) (γ.map e₁))
    (hμ' : Integrable (fun z : F ↦ ‖z‖ ^ 2) (μ.map e₂)) (R : ℝ) :
    infoConstrainedOT (γ.map e₁) (μ.map e₂) R = c * infoConstrainedOT γ μ R := by
  have : IsProbabilityMeasure (γ.map e₁) :=
    (Measure.isProbabilityMeasure_map_iff e₁.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map e₂) :=
    (Measure.isProbabilityMeasure_map_iff e₂.measurable.aemeasurable).mpr inferInstance
  have hinner_symm : ∀ u v : F, ⟪e₁.symm u, e₂.symm v⟫ = c⁻¹ * ⟪u, v⟫ := fun u v ↦ by
    have h := hinner (e₁.symm u) (e₂.symm v)
    rw [e₁.apply_symm_apply, e₂.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hγs : Integrable (fun y : E ↦ ‖y‖ ^ 2) ((γ.map e₁).map e₁.symm) := by
    rwa [MeasurableEquiv.map_symm_map]
  have hμs : Integrable (fun z : E ↦ ‖z‖ ^ 2) ((μ.map e₂).map e₂.symm) := by
    rwa [MeasurableEquiv.map_symm_map]
  have hbwd := infoConstrainedOT_map_scale_le e₁.symm e₂.symm (inv_pos.mpr hc) hinner_symm
    hγs hμs R
  rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hbwd
  refine le_antisymm ?_ (infoConstrainedOT_map_scale_le e₁ e₂ hc hinner hγ' hμ' R)
  calc infoConstrainedOT (γ.map e₁) (μ.map e₂) R
      = c * (c⁻¹ * infoConstrainedOT (γ.map e₁) (μ.map e₂) R) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ c * infoConstrainedOT γ μ R := mul_le_mul_of_nonneg_left hbwd hc.le

private lemma ennrealSelfRateDistortion_map_scale_le {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (e : E ≃ᵐ F) {c : ℝ} (hc : 0 < c) (hdist : ∀ x y, dist (e x) (e y) = c * dist x y)
    (μ : Measure E) [IsFiniteMeasure μ] (τ : ℝ) :
    ennrealSelfRateDistortion (μ.map e) τ ≤ ennrealSelfRateDistortion μ (τ / c) := by
  let pe : E × E ≃ᵐ F × F := e.prodCongr e
  have hfF : Measurable (fun q : F × F ↦ dist q.1 q.2 ^ 2) :=
    ((continuous_fst.dist continuous_snd).pow 2).measurable
  rw [ennrealSelfRateDistortion_def, ennrealSelfRateDistortion_def]
  refine le_iInf₂ fun ρ hρ ↦ ?_
  rcases mem_selfCouplingsWithin_iff.mp hρ with ⟨hcoupl, hint, hd⟩
  have : IsFiniteMeasure ρ := hcoupl.isFiniteMeasure
  obtain ⟨hc', hmi⟩ := isCoupling_and_mutualInfo_map_prodCongr hcoupl e e
  have heq : (fun p : E × E ↦ dist (pe p).1 (pe p).2 ^ 2) =
      fun p : E × E ↦ c ^ 2 * dist p.1 p.2 ^ 2 :=
    funext fun p ↦ by rw [show (pe p).1 = e p.1 from rfl, show (pe p).2 = e p.2 from rfl,
      hdist, mul_pow]
  have hint' : Integrable (fun q : F × F ↦ dist q.1 q.2 ^ 2) (ρ.map pe) := by
    rw [integrable_map_measure hfF.aestronglyMeasurable pe.measurable.aemeasurable]
    change Integrable (fun p : E × E ↦ dist (pe p).1 (pe p).2 ^ 2) ρ
    rw [heq]; exact hint.const_mul (c ^ 2)
  have hd' : ∫ q : F × F, dist q.1 q.2 ^ 2 ∂(ρ.map pe) ≤ τ ^ 2 := by
    rw [integral_map pe.measurable.aemeasurable hfF.aestronglyMeasurable, heq, integral_const_mul]
    calc c ^ 2 * ∫ p, dist p.1 p.2 ^ 2 ∂ρ ≤ c ^ 2 * (τ / c) ^ 2 :=
          mul_le_mul_of_nonneg_left hd (sq_nonneg c)
      _ = τ ^ 2 := by rw [div_pow]; field_simp [hc.ne']
  rw [← ennrealSelfRateDistortion_def]
  exact (ennrealSelfRateDistortion_le_of_mem
    (mem_selfCouplingsWithin_iff.mpr ⟨hc', hint', hd'⟩)).trans_eq hmi

private lemma ennrealSelfRateDistortion_map_scale {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (e : E ≃ᵐ F) {c : ℝ} (hc : 0 < c) (hdist : ∀ x y, dist (e x) (e y) = c * dist x y)
    (μ : Measure E) [IsFiniteMeasure μ] (τ : ℝ) :
    ennrealSelfRateDistortion (μ.map e) τ = ennrealSelfRateDistortion μ (τ / c) := by
  have hdist_symm : ∀ u v : F, dist (e.symm u) (e.symm v) = c⁻¹ * dist u v := fun u v ↦ by
    have h := hdist (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hbwd := ennrealSelfRateDistortion_map_scale_le e.symm (inv_pos.mpr hc) hdist_symm
    (μ.map e) (τ / c)
  rw [MeasurableEquiv.map_symm_map, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne'] at hbwd
  exact le_antisymm (ennrealSelfRateDistortion_map_scale_le e hc hdist μ τ) hbwd

private lemma integrable_norm_sq_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) (s : ℝ) :
    Integrable (fun z : E ↦ ‖z‖ ^ 2) (μ.map (s • ·)) := by
  rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    (continuous_const_smul s).measurable.aemeasurable]
  have heq : ((fun z : E ↦ ‖z‖ ^ 2) ∘ fun z : E ↦ s • z) = fun z : E ↦ s ^ 2 * ‖z‖ ^ 2 :=
    funext fun z ↦ by simp [norm_smul, mul_pow]
  rw [heq]; exact hμ.const_mul (s ^ 2)

/-- Scaling identity for `infoConstrainedOT` under dilation `s • ·` (`s > 0`). -/
theorem infoConstrainedOT_map_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {s : ℝ} (hs : 0 < s) (R : ℝ) :
    infoConstrainedOT γ (μ.map (s • ·)) R = s * infoConstrainedOT γ μ R := by
  have hid : (MeasurableEquiv.refl E : E → E) = id := rfl
  have hγ_refl : Integrable (fun y : E ↦ ‖y‖ ^ 2) (γ.map (MeasurableEquiv.refl E)) := by
    rwa [hid, Measure.map_id]
  have h := infoConstrainedOT_map_scale (MeasurableEquiv.refl E) (smulMeasEquiv E hs) hs
    (fun x y ↦ by simp [smulMeasEquiv, real_inner_smul_right]) hγ hμ hγ_refl
    (integrable_norm_sq_map_smul hμ s) R
  rwa [hid, Measure.map_id] at h

/-- Scaling identity for `infoRegularizedOT` under dilation `s • ·` (`s > 0`, `β ≥ 0`). -/
theorem infoRegularizedOT_map_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {s : ℝ} (hs : 0 < s) {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT γ (μ.map (s • ·)) β = s * infoRegularizedOT γ μ (β / s) := by
  have : IsProbabilityMeasure (μ.map (s • ·)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul s).measurable.aemeasurable).mpr inferInstance
  have hμs_int := integrable_norm_sq_map_smul hμ s
  refine le_antisymm ?_ ?_
  · rw [infoRegularizedOT_def]
    refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) fun _ ⟨R, (hR : 0 < R), hEq⟩ ↦ ?_
    dsimp only at hEq; rw [← hEq, infoConstrainedOT_map_smul hγ hμ hs R]
    have hmul := mul_le_mul_of_nonneg_left
      (le_infoRegularizedOT_of_pos hγ hμ (div_nonneg hβ hs.le) hR) hs.le
    refine le_trans ?_ hmul
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ β hs.ne']
  · rw [← le_div_iff₀' hs, infoRegularizedOT_def]
    refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) fun _ ⟨R, (hR : 0 < R), hEq⟩ ↦ ?_
    dsimp only at hEq; rw [← hEq, le_div_iff₀' hs]
    have hle := le_infoRegularizedOT_of_pos hγ hμs_int hβ hR
    rw [infoConstrainedOT_map_smul hγ hμ hs R] at hle
    refine le_trans ?_ hle
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ β hs.ne']

/-- Scaling identity for `ennrealSelfRateDistortion` under dilation `s • ·` (`s > 0`). -/
theorem ennrealSelfRateDistortion_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (τ : ℝ) :
    ennrealSelfRateDistortion (μ.map (s • ·)) τ = ennrealSelfRateDistortion μ (τ / s) :=
  ennrealSelfRateDistortion_map_scale (smulMeasEquiv E hs) hs (fun x y ↦ by
    dsimp only [smulMeasEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]) μ τ

/-- Scaling identity for `selfRateDistortion` under dilation `s • ·` (`s > 0`). -/
theorem selfRateDistortion_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (τ : ℝ) :
    selfRateDistortion (μ.map (s • ·)) τ = selfRateDistortion μ (τ / s) := by
  rw [selfRateDistortion_def, selfRateDistortion_def, ennrealSelfRateDistortion_map_smul μ hs τ]

/-- Scaling identity for `incrementalPhi` under dilation `s • ·` (`s > 0`). -/
theorem incrementalPhi_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (α : ℝ) :
    incrementalPhi (μ.map (s • ·)) α = incrementalPhi μ (α / s) := by
  refine le_antisymm (le_incrementalPhi fun u hu ↦ ?_) (le_incrementalPhi fun σ hσ ↦ ?_)
  · have hle := incrementalPhi_le_of_pos (μ.map (s • ·)) α (mul_pos hs hu)
    rw [selfRateDistortion_map_smul μ hs (s * u), mul_div_cancel_left₀ u hs.ne'] at hle
    rwa [show (s * u) ^ 2 / α ^ 2 = u ^ 2 / (α / s) ^ 2 by rw [div_pow, mul_pow]; field_simp]
      at hle
  · have hle := incrementalPhi_le_of_pos μ (α / s) (div_pos hσ hs)
    rw [← selfRateDistortion_map_smul μ hs σ] at hle
    rwa [show (σ / s) ^ 2 / (α / s) ^ 2 = σ ^ 2 / α ^ 2 by rw [div_pow, div_pow]; field_simp]
      at hle

/-- Change-of-variables identity for `∫ α in Set.Ioi a, incrementalPhi (μ.map (s • ·)) α`
(`s > 0`). -/
theorem setIntegral_Ioi_incrementalPhi_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ α in Set.Ioi a, incrementalPhi (μ.map (s • ·)) α =
      s * ∫ u in Set.Ioi (a / s), incrementalPhi μ u := by
  have heq : (fun u : ℝ ↦ incrementalPhi (μ.map (s • ·)) (s * u)) =
      fun u : ℝ ↦ incrementalPhi μ u :=
    funext fun u ↦ by rw [incrementalPhi_map_smul μ hs (s * u), mul_div_cancel_left₀ u hs.ne']
  have hcomp := integral_comp_mul_left_Ioi' (incrementalPhi (μ.map (s • ·))) (a / s) hs
  rw [smul_eq_mul, heq, mul_div_cancel₀ a hs.ne'] at hcomp
  exact hcomp.symm

/-- Identifying `(stdGaussian (EuclideanSpace ℝ (Fin 1))).map (σ • ·)` as the 1-D centered
Gaussian `multivariateGaussian 0 (Matrix.of fun _ _ ↦ σ ^ 2)`. -/
theorem map_smul_stdGaussian_fin_one (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (σ • ·) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ ^ 2
  have hS : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i; fin_cases j; rfl) fun x ↦ by
    simp only [S, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    nlinarith [sq_nonneg (σ * x 0)]
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (σ • ·)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul σ).measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 1)) (funext fun t ↦ ?_)
  have hL : charFun ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (σ • ·)) t =
      Complex.exp (-((σ ^ 2 * (t 0) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_apply, integral_map (continuous_const_smul σ).measurable.aemeasurable (by fun_prop)]
    simp_rw [real_inner_smul_left, ← real_inner_smul_right, ← charFun_apply, charFun_stdGaussian]
    have hnorm : ‖σ • t‖ ^ 2 = σ ^ 2 * (t 0) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]
    congr 1; push_cast [← hnorm]; ring
  have hR : charFun (multivariateGaussian 0 S) t =
      Complex.exp (-((σ ^ 2 * (t 0) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_multivariateGaussian hS t]
    have hquad : t.ofLp ⬝ᵥ S.mulVec t.ofLp = σ ^ 2 * (t 0) ^ 2 := by
      simp only [S, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]; ring
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1; push_cast [hquad]; ring
  exact hL.trans hR.symm

/-- Exact scaling formula for `infoRegularizedOT` of `N(0, σ²)` (`σ > 0`, `β ≥ 0`). -/
theorem infoRegularizedOT_stdGaussian_variance {σ : ℝ} (hσ : 0 < σ) {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)) β =
      σ * infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) (β / σ) := by
  rw [← map_smul_stdGaussian_fin_one σ]
  exact infoRegularizedOT_map_smul integrable_norm_sq_stdGaussian_fin_one
    integrable_norm_sq_stdGaussian_fin_one hσ hβ

/-- Exact scaling formula for the `incrementalPhi` tail integral of `N(0, σ²)` (`σ > 0`). -/
theorem setIntegral_Ioi_incrementalPhi_gaussian_variance {σ : ℝ} (hσ : 0 < σ) (β : ℝ) :
    ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun _ _ ↦ σ ^ 2)) α =
      σ * ∫ u in Set.Ioi (β / σ),
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) u := by
  rw [← map_smul_stdGaussian_fin_one σ]
  exact setIntegral_Ioi_incrementalPhi_map_smul _ hσ β

private lemma tendsto_div_const_Ioi {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β : ℝ ↦ β / σ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcont : ContinuousAt (fun β : ℝ ↦ β / σ) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin] with β hβ; exact div_pos hβ hσ⟩

/-- As `β ↓ 0`, `infoRegularizedOT γ₁ N(0, σ²) β → σ` (`σ > 0`). -/
theorem tendsto_infoRegularizedOT_stdGaussian_variance_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds σ) := by
  have hcomp := (tendsto_infoRegularizedOT_stdGaussian_fin_one_zero.comp
    (tendsto_div_const_Ioi hσ)).const_mul σ
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (infoRegularizedOT_stdGaussian_variance hσ hβ.le).symm

/-- As `β ↓ 0`, `∫_β^∞ φ(N(0, σ²), α) dα → σ * ∫_0^∞ φ(γ₁, u) du` (`σ > 0`). -/
theorem tendsto_setIntegral_Ioi_incrementalPhi_gaussian_variance_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β : ℝ ↦ ∫ α in Set.Ioi β,
        incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (Matrix.of fun _ _ ↦ σ ^ 2)) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (σ * ∫ α in Set.Ioi 0,
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)) := by
  have hcomp := (tendsto_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_zero.comp
    (tendsto_div_const_Ioi hσ)).const_mul σ
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  exact (setIntegral_Ioi_incrementalPhi_gaussian_variance hσ β).symm

/-- Lower bound `(1 / 4) * σ² * β⁻¹ ≤ infoRegularizedOT γ₁ N(0, σ²) β` (`σ > 0`, `σ ≤ β`). -/
theorem quarter_variance_inv_le_infoRegularizedOT_stdGaussian_variance {σ : ℝ} (hσ : 0 < σ)
    {β : ℝ} (hβ : σ ≤ β) :
    (1 / 4 : ℝ) * σ ^ 2 * β⁻¹ ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)) β := by
  rw [infoRegularizedOT_stdGaussian_variance hσ (hσ.le.trans hβ)]
  have hlow := quarter_inv_le_infoRegularizedOT_stdGaussian_fin_one ((one_le_div hσ).mpr hβ)
  calc (1 / 4 : ℝ) * σ ^ 2 * β⁻¹ = σ * ((1 / 4 : ℝ) * (β / σ)⁻¹) := by
        rw [inv_div]; field_simp [hσ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hσ.le

/-- Upper bound `infoRegularizedOT γ₁ N(0, σ²) β ≤ σ² * β⁻¹` (`σ > 0`, `0 < β`). -/
theorem infoRegularizedOT_stdGaussian_variance_le {σ : ℝ} (hσ : 0 < σ) {β : ℝ} (hβ : 0 < β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)) β ≤
      σ ^ 2 * β⁻¹ := by
  rw [infoRegularizedOT_stdGaussian_variance hσ hβ.le]
  calc σ * infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) (β / σ)
      ≤ σ * (β / σ)⁻¹ := mul_le_mul_of_nonneg_left
          (infoRegularizedOT_stdGaussian_fin_one_le_inv (div_pos hβ hσ)) hσ.le
    _ = σ ^ 2 * β⁻¹ := by rw [inv_div]; field_simp [hσ.ne']

/-- As `β → ∞`, `infoRegularizedOT γ₁ N(0, σ²) β = Θ(σ² * β⁻¹)` (`σ > 0`). -/
theorem isTheta_infoRegularizedOT_stdGaussian_variance {σ : ℝ} (hσ : 0 < σ) :
    Asymptotics.IsTheta atTop
      (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)))
      (fun β : ℝ ↦ σ ^ 2 * β⁻¹) :=
  isTheta_nonneg_of_bounds (c₁ := 1) (c₂ := 4)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact infoRegularizedOT_stdGaussian_nonneg
          (IsGaussian.memLp_two_id (μ := _)).norm.integrable_sq hβ.le)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [one_mul]; exact infoRegularizedOT_stdGaussian_variance_le hσ hβ)
    (by filter_upwards [eventually_ge_atTop σ] with β hβ
        linarith [quarter_variance_inv_le_infoRegularizedOT_stdGaussian_variance hσ hβ])

/-- Lower bound `(1 / 4) * σ² * β⁻¹ ≤ ∫_β^∞ φ(N(0, σ²), α) dα` (`σ > 0`, `√3 * σ ≤ β`). -/
theorem quarter_variance_inv_le_setIntegral_Ioi_incrementalPhi_gaussian_variance
    {σ : ℝ} (hσ : 0 < σ) {β : ℝ} (hβ : Real.sqrt 3 * σ ≤ β) :
    (1 / 4 : ℝ) * σ ^ 2 * β⁻¹ ≤
      ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun _ _ ↦ σ ^ 2)) α := by
  rw [setIntegral_Ioi_incrementalPhi_gaussian_variance hσ β]
  have hlow := quarter_inv_le_setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one
    ((le_div_iff₀ hσ).mpr hβ)
  calc (1 / 4 : ℝ) * σ ^ 2 * β⁻¹ = σ * ((1 / 4 : ℝ) * (β / σ)⁻¹) := by
        rw [inv_div]; field_simp [hσ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hσ.le

/-- Upper bound `∫_β^∞ φ(N(0, σ²), α) dα ≤ 4 * σ² * β⁻¹` (`σ > 0`, `0 < β`). -/
theorem setIntegral_Ioi_incrementalPhi_gaussian_variance_le
    {σ : ℝ} (hσ : 0 < σ) {β : ℝ} (hβ : 0 < β) :
    ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun _ _ ↦ σ ^ 2)) α ≤
      4 * σ ^ 2 * β⁻¹ := by
  rw [setIntegral_Ioi_incrementalPhi_gaussian_variance hσ β]
  calc σ * ∫ u in Set.Ioi (β / σ),
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) u
      ≤ σ * (4 * (β / σ)⁻¹) := mul_le_mul_of_nonneg_left
          (setIntegral_Ioi_incrementalPhi_stdGaussian_fin_one_le (div_pos hβ hσ)) hσ.le
    _ = 4 * σ ^ 2 * β⁻¹ := by rw [inv_div]; field_simp [hσ.ne']

/-- As `β → ∞`, `∫_β^∞ φ(N(0, σ²), α) dα = Θ(σ² * β⁻¹)` (`σ > 0`). -/
theorem isTheta_setIntegral_Ioi_incrementalPhi_gaussian_variance {σ : ℝ} (hσ : 0 < σ) :
    Asymptotics.IsTheta atTop
      (fun β : ℝ ↦ ∫ α in Set.Ioi β,
        incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (Matrix.of fun _ _ ↦ σ ^ 2)) α)
      (fun β : ℝ ↦ σ ^ 2 * β⁻¹) :=
  isTheta_nonneg_of_bounds (c₁ := 4) (c₂ := 4)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
        exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ incrementalPhi_nonneg _ _)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact (setIntegral_Ioi_incrementalPhi_gaussian_variance_le hσ hβ).trans_eq (by ring))
    (by filter_upwards [eventually_ge_atTop (Real.sqrt 3 * σ)] with β hβ
        linarith [quarter_variance_inv_le_setIntegral_Ioi_incrementalPhi_gaussian_variance hσ hβ])

/-- Universal-constant two-sided verification for `\mathcal{N}(0, σ²)` across all `σ > 0` and
`β ≥ 0` (constants `1 / 40` and `8` independent of `σ` and `β`). -/
theorem twoSided_infoRegularizedOT_stdGaussian_variance {σ : ℝ} (hσ : 0 < σ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 40 : ℝ) * (∫ α in Set.Ioi β,
        incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (Matrix.of fun _ _ ↦ σ ^ 2)) α) ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)) β ∧
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ σ ^ 2)) β ≤
      8 * (∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun _ _ ↦ σ ^ 2)) α) := by
  rw [infoRegularizedOT_stdGaussian_variance hσ hβ,
    setIntegral_Ioi_incrementalPhi_gaussian_variance hσ β]
  have h2 := twoSided_infoRegularizedOT_stdGaussian_fin_one (div_nonneg hβ hσ.le)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h2.1 hσ.le],
    by linarith [mul_le_mul_of_nonneg_left h2.2 hσ.le]⟩

/-- `infoConstrainedOT` is invariant under pushing both marginals forward by a linear isometry
equivalence `U : E ≃ₗᵢ[ℝ] F`. -/
theorem infoConstrainedOT_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (R : ℝ) :
    infoConstrainedOT (γ.map U) (μ.map U) R = infoConstrainedOT γ μ R := by
  let eU : E ≃ᵐ F := U.toHomeomorph.toMeasurableEquiv
  have hcontF : Continuous (fun z : F ↦ ‖z‖ ^ 2) := by fun_prop
  have hγU : Integrable (fun y : F ↦ ‖y‖ ^ 2) (γ.map eU) := by
    rw [integrable_map_measure hcontF.aestronglyMeasurable eU.measurable.aemeasurable]
    simpa [Function.comp_def, eU, U.norm_map] using hγ
  have hμU : Integrable (fun z : F ↦ ‖z‖ ^ 2) (μ.map eU) := by
    rw [integrable_map_measure hcontF.aestronglyMeasurable eU.measurable.aemeasurable]
    simpa [Function.comp_def, eU, U.norm_map] using hμ
  simpa [eU] using infoConstrainedOT_map_scale eU eU one_pos
    (fun x y ↦ by simp [eU, U.inner_map_map]) hγ hμ hγU hμU R

/-- Linear isometry invariance of `infoRegularizedOT` (general source `γ`). -/
theorem infoRegularizedOT_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (β : ℝ) :
    infoRegularizedOT (γ.map U) (μ.map U) β = infoRegularizedOT γ μ β := by
  simp_rw [infoRegularizedOT_def, infoConstrainedOT_map_linearIsometryEquiv U hγ hμ]

/-- Linear isometry invariance of `infoRegularizedOT` with standard Gaussian source. -/
theorem infoRegularizedOT_stdGaussian_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) (β : ℝ) :
    infoRegularizedOT (stdGaussian F) (μ.map U) β = infoRegularizedOT (stdGaussian E) μ β := by
  rw [← stdGaussian_map U]
  exact infoRegularizedOT_map_linearIsometryEquiv U integrable_norm_sq_stdGaussian hμ β

/-- Linear isometry invariance of `ennrealSelfRateDistortion`. -/
theorem ennrealSelfRateDistortion_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [IsFiniteMeasure μ] (σ : ℝ) :
    ennrealSelfRateDistortion (μ.map U) σ = ennrealSelfRateDistortion μ σ := by
  simpa using ennrealSelfRateDistortion_map_scale U.toHomeomorph.toMeasurableEquiv one_pos
    (fun x y ↦ by simp [U.isometry.dist_eq x y]) μ σ

/-- Linear isometry invariance of `selfRateDistortion`. -/
theorem selfRateDistortion_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [IsFiniteMeasure μ] (σ : ℝ) :
    selfRateDistortion (μ.map U) σ = selfRateDistortion μ σ := by
  rw [selfRateDistortion_def, selfRateDistortion_def,
    ennrealSelfRateDistortion_map_linearIsometryEquiv U μ σ]

/-- Linear isometry invariance of `incrementalPhi`. -/
theorem incrementalPhi_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [IsFiniteMeasure μ] (α : ℝ) :
    incrementalPhi (μ.map U) α = incrementalPhi μ α := by
  simp_rw [incrementalPhi_def, selfRateDistortion_map_linearIsometryEquiv U μ]

/-- Linear isometry invariance of the tail integral of `incrementalPhi`. -/
theorem setIntegral_Ioi_incrementalPhi_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (U : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [IsFiniteMeasure μ] (β : ℝ) :
    ∫ α in Set.Ioi β, incrementalPhi (μ.map U) α = ∫ α in Set.Ioi β, incrementalPhi μ α := by
  simp_rw [incrementalPhi_map_linearIsometryEquiv U μ]

end RescalingAndIsometryTransport

/-! ### 2. General Positive Semidefinite $\mathcal{N}(0, S)$ via Diagonalization + Tensorization -/

section MultivariateGaussianDiagonalization

/-- `infoConstrainedOT` against `Measure.dirac 0` vanishes. -/
theorem infoConstrainedOT_dirac_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (γ : Measure E) [IsProbabilityMeasure γ] (R : ℝ) :
    infoConstrainedOT γ (Measure.dirac (0 : E)) R = 0 := by
  have hint_dirac : ∀ ρ : Measure (E × E), TauCeti.IsCoupling ρ γ (Measure.dirac (0 : E)) →
      ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ = 0 := fun ρ hρ ↦ by
    have h0 : ρ {p : E × E | p.2 ≠ 0} = 0 := by
      have hpre : {p : E × E | p.2 ≠ 0} = Prod.snd ⁻¹' {(0 : E)}ᶜ := by ext p; simp
      rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton (0 : E)).compl,
        ← Measure.snd, hρ.snd_eq,
        Measure.dirac_apply' (0 : E) (measurableSet_singleton (0 : E)).compl]
      simp
    have hzero : (fun p : E × E ↦ ⟪p.1, p.2⟫) =ᵐ[ρ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_iff.mpr h0] with p hp
      simp [hp]
    rw [integral_congr_ae hzero, integral_zero]
  rw [infoConstrainedOT_def]
  have hbdd : BddAbove ((fun ρ : Measure (E × E) ↦ ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) ''
      admissibleInfoCouplings γ (Measure.dirac (0 : E)) R) :=
    ⟨0, by rintro _ ⟨ρ, hρ, rfl⟩; exact (hint_dirac ρ (mem_admissibleInfoCouplings_iff.mp hρ).1).le⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨_, prod_mem_admissibleInfoCouplings _ _ R⟩)
    (by rintro _ ⟨ρ, hρ, rfl⟩; dsimp only
        rw [hint_dirac ρ (mem_admissibleInfoCouplings_iff.mp hρ).1])) ?_
  exact le_csSup hbdd ⟨γ.prod (Measure.dirac 0), prod_mem_admissibleInfoCouplings _ _ R,
    hint_dirac _ (TauCeti.isCoupling_prod _ _)⟩

/-- `infoRegularizedOT` against `Measure.dirac 0` vanishes for all `β ≥ 0`. -/
theorem infoRegularizedOT_stdGaussian_dirac_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (stdGaussian E) (Measure.dirac (0 : E)) β = 0 := by
  refine le_antisymm ?_ (infoRegularizedOT_stdGaussian_nonneg (integrable_dirac (by simp)) hβ)
  rw [infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) fun _ ⟨R, (hR : 0 < R), hEq⟩ ↦ ?_
  dsimp only at hEq; rw [← hEq, infoConstrainedOT_dirac_zero]; nlinarith

/-- `incrementalPhi (Measure.dirac 0) α = 0` for all `α : ℝ`. -/
theorem incrementalPhi_dirac_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (α : ℝ) :
    incrementalPhi (Measure.dirac (0 : E)) α = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (incrementalPhi_nonneg _ _)
  rw [zero_add]
  by_cases hα : α = 0
  · subst hα
    have h1 := incrementalPhi_le_of_pos (Measure.dirac (0 : E)) 0 zero_lt_one
    rw [selfRateDistortion_dirac (continuous_fst.dist continuous_snd).measurable 0 1] at h1
    simpa using h1.trans_eq (by simp) |>.trans hε.le
  · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have h1 := incrementalPhi_le_of_pos (Measure.dirac (0 : E)) α
      (Real.sqrt_pos.mpr (mul_pos hε hα2))
    rw [selfRateDistortion_dirac (continuous_fst.dist continuous_snd).measurable 0 _, zero_add,
      Real.sq_sqrt (by positivity), mul_div_cancel_right₀ ε hα2.ne'] at h1
    exact h1

/-- Tail integral of `incrementalPhi (Measure.dirac 0)` vanishes for all `β : ℝ`. -/
theorem setIntegral_Ioi_incrementalPhi_dirac_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (β : ℝ) :
    ∫ α in Set.Ioi β, incrementalPhi (Measure.dirac (0 : E)) α = 0 := by
  simp_rw [incrementalPhi_dirac_zero, integral_zero]

/-- Orthogonal diagonalization of a centered PSD multivariate Gaussian along
`hS.isHermitian.eigenvectorBasis.repr`. -/
theorem map_eigenvectorBasis_repr_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map hS.isHermitian.eigenvectorBasis.repr =
      multivariateGaussian 0 (Matrix.diagonal hS.isHermitian.eigenvalues) := by
  let hH := hS.isHermitian
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hdiag_psd : (Matrix.diagonal lam).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr hS.eigenvalues_nonneg
  have : IsProbabilityMeasure ((multivariateGaussian 0 S).map b.repr) :=
    (Measure.isProbabilityMeasure_map_iff b.repr.continuous.measurable.aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d)) (funext fun t ↦ ?_)
  have hL : charFun ((multivariateGaussian 0 S).map b.repr) t =
      Complex.exp (-((∑ j : Fin d, lam j * (t j) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_apply, integral_map b.repr.continuous.measurable.aemeasurable (by fun_prop)]
    simp_rw [LinearIsometryEquiv.inner_map_eq_flip, ← charFun_apply,
      charFun_multivariateGaussian hS]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    let y : EuclideanSpace ℝ (Fin d) := b.repr.symm t
    have hrep : ∀ j : Fin d, ⟪b j, y⟫ = t j := fun j ↦ by
      rw [← b.repr_apply_apply y j]; simp [y]
    have hy_sum : y = ∑ j : Fin d, t j • b j := by
      have h := b.sum_repr' y; simp_rw [hrep] at h; exact h.symm
    have hmulVec : S.mulVec y.ofLp = ∑ j : Fin d, (t j * lam j) • (b j).ofLp := by
      have hy_of : y.ofLp = ∑ j : Fin d, t j • (b j).ofLp := by rw [hy_sum]; simp
      rw [hy_of, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul]
    have hquad : y.ofLp ⬝ᵥ S.mulVec y.ofLp = ∑ j : Fin d, lam j * (t j) ^ 2 := by
      rw [hmulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, ← star_trivial (b j).ofLp,
        ← EuclideanSpace.inner_eq_star_dotProduct, hrep j]; ring
    congr 1; rw [show b.repr.symm t = y from rfl, hquad]; push_cast; ring
  have hR : charFun (multivariateGaussian 0 (Matrix.diagonal lam)) t =
      Complex.exp (-((∑ j : Fin d, lam j * (t j) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_multivariateGaussian hdiag_psd t]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hquad : t.ofLp ⬝ᵥ (Matrix.diagonal lam).mulVec t.ofLp =
        ∑ j : Fin d, lam j * (t j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    congr 1; rw [hquad]; push_cast; ring
  exact hL.trans hR.symm

private lemma map_splitFinSucc_multivariateGaussian_diagonal {d : ℕ}
    {f : Fin (d + 1) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (multivariateGaussian 0 (Matrix.diagonal f)).map (splitFinSucc d) =
      l2ProdMeasure
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ f 0))
        (multivariateGaussian 0 (Matrix.diagonal fun i : Fin d ↦ f i.succ)) := by
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ f 0)
  let μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.diagonal fun i : Fin d ↦ f i.succ)
  have h1_psd : (Matrix.of fun (_ _ : Fin 1) ↦ f 0).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i; fin_cases j; rfl) fun x ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
      nlinarith [sq_nonneg (x 0), hf 0]
  have h2_psd : (Matrix.diagonal fun i : Fin d ↦ f i.succ).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hf i.succ
  have hf_psd : (Matrix.diagonal f).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hf
  have : IsProbabilityMeasure
      ((multivariateGaussian 0 (Matrix.diagonal f)).map (splitFinSucc d)) :=
    (Measure.isProbabilityMeasure_map_iff
      (splitFinSucc d).continuous.measurable.aemeasurable).mpr inferInstance
  have _ : FiniteDimensional ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d))) :=
    (splitFinSucc d).finiteDimensional
  have _ : CompleteSpace (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d))) :=
    FiniteDimensional.completeSpace ℝ _
  refine Measure.ext_of_charFun
    (E := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d))) (funext fun t ↦ ?_)
  have hL : charFun ((multivariateGaussian 0 (Matrix.diagonal f)).map (splitFinSucc d)) t =
      Complex.exp (-((f 0 * (t.ofLp.1 0) ^ 2 +
        ∑ i : Fin d, f i.succ * (t.ofLp.2 i) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_apply,
      integral_map (splitFinSucc d).continuous.measurable.aemeasurable (by fun_prop)]
    simp_rw [LinearIsometryEquiv.inner_map_eq_flip, ← charFun_apply,
      charFun_multivariateGaussian hf_psd]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hquad : ((splitFinSucc d).symm t).ofLp ⬝ᵥ
        (Matrix.diagonal f).mulVec ((splitFinSucc d).symm t).ofLp =
        f 0 * (t.ofLp.1 0) ^ 2 + ∑ i : Fin d, f i.succ * (t.ofLp.2 i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]
      congr 1
      · change t.ofLp.1 0 * (f 0 * t.ofLp.1 0) = _; ring
      · exact Finset.sum_congr rfl fun i _ ↦ by
          change t.ofLp.2 i * (f i.succ * t.ofLp.2 i) = _; ring
    congr 1; rw [hquad]; push_cast; ring
  have hR : charFun (l2ProdMeasure μ₁ μ₂) t =
      Complex.exp (-((f 0 * (t.ofLp.1 0) ^ 2 +
        ∑ i : Fin d, f i.succ * (t.ofLp.2 i) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [l2ProdMeasure_def, charFun_prod, charFun_multivariateGaussian h1_psd,
      charFun_multivariateGaussian h2_psd, ← Complex.exp_add]
    have hq1 : t.ofLp.1.ofLp ⬝ᵥ (Matrix.of fun (_ _ : Fin 1) ↦ f 0).mulVec t.ofLp.1.ofLp =
        f 0 * (t.ofLp.1 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]; ring
    have hq2 : t.ofLp.2.ofLp ⬝ᵥ (Matrix.diagonal fun i : Fin d ↦ f i.succ).mulVec t.ofLp.2.ofLp =
        ∑ i : Fin d, f i.succ * (t.ofLp.2 i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq1, hq2]
    congr 1; push_cast; ring
  exact hL.trans hR.symm

private lemma integrable_norm_sq_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (multivariateGaussian 0 S) :=
  (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).norm.integrable_sq

private lemma multivariateGaussian_fin_zero_diagonal (f : Fin 0 → ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) (Matrix.diagonal f) = Measure.dirac 0 := by
  rw [show Matrix.diagonal f = 0 from by ext i; exact Fin.elim0 i,
    TauCeti.Probability.multivariateGaussian_zero_right]

private lemma infoRegularizedOT_stdGaussian_diagonal :
    ∀ (d : ℕ) (f : Fin d → ℝ), (∀ i, 0 ≤ f i) → ∀ {β : ℝ}, 0 ≤ β →
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d)))
          (multivariateGaussian 0 (Matrix.diagonal f)) β =
        ∑ i : Fin d, infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ f i)) β
  | 0, f, _, β, hβ => by
    rw [multivariateGaussian_fin_zero_diagonal, infoRegularizedOT_stdGaussian_dirac_zero hβ,
      Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, f, hf, β, hβ => by
    have hid_iso := infoRegularizedOT_stdGaussian_map_linearIsometryEquiv (splitFinSucc d)
      (integrable_norm_sq_multivariateGaussian (Matrix.diagonal f)) β
    have _ : FiniteDimensional ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d))) :=
      (splitFinSucc d).finiteDimensional
    rw [map_splitFinSucc_multivariateGaussian_diagonal hf] at hid_iso
    rw [← hid_iso, infoRegularizedOT_stdGaussian_l2ProdMeasure
        (integrable_norm_sq_multivariateGaussian _) (integrable_norm_sq_multivariateGaussian _) hβ,
      infoRegularizedOT_stdGaussian_diagonal d (fun i ↦ f i.succ) (fun i ↦ hf i.succ) hβ,
      Fin.sum_univ_succ]

/-- Exact spectral + tensorization decomposition of `infoRegularizedOT` for an arbitrary centered
PSD multivariate Gaussian `N(0, S)`. -/
theorem infoRegularizedOT_stdGaussian_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) β =
      ∑ i : Fin d, infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (Matrix.of fun _ _ ↦ hS.isHermitian.eigenvalues i)) β := by
  have hU := infoRegularizedOT_stdGaussian_map_linearIsometryEquiv
    hS.isHermitian.eigenvectorBasis.repr (integrable_norm_sq_multivariateGaussian S) β
  rw [map_eigenvectorBasis_repr_multivariateGaussian hS] at hU
  rw [← hU]
  exact infoRegularizedOT_stdGaussian_diagonal d hS.isHermitian.eigenvalues
    hS.eigenvalues_nonneg hβ

private lemma incrementalPhi_diagonal :
    ∀ (d : ℕ) (f : Fin d → ℝ), (∀ i, 0 ≤ f i) → ∀ α : ℝ,
      incrementalPhi (multivariateGaussian 0 (Matrix.diagonal f)) α =
        ∑ i : Fin d, incrementalPhi
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ f i)) α
  | 0, f, _, α => by
    rw [multivariateGaussian_fin_zero_diagonal, incrementalPhi_dirac_zero α,
      Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, f, hf, α => by
    have hid_iso := incrementalPhi_map_linearIsometryEquiv (splitFinSucc d)
      (multivariateGaussian 0 (Matrix.diagonal f)) α
    have _ : FiniteDimensional ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d))) :=
      (splitFinSucc d).finiteDimensional
    rw [map_splitFinSucc_multivariateGaussian_diagonal hf] at hid_iso
    rw [← hid_iso, incrementalPhi_l2ProdMeasure (integrable_norm_sq_multivariateGaussian _)
        (integrable_norm_sq_multivariateGaussian _) α,
      incrementalPhi_diagonal d (fun i ↦ f i.succ) (fun i ↦ hf i.succ) α, Fin.sum_univ_succ]

/-- Exact spectral + tensorization decomposition of `incrementalPhi` for an arbitrary centered
PSD multivariate Gaussian `N(0, S)`. -/
theorem incrementalPhi_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (α : ℝ) :
    incrementalPhi (multivariateGaussian 0 S) α =
      ∑ i : Fin d, incrementalPhi (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun _ _ ↦ hS.isHermitian.eigenvalues i)) α := by
  have hU := incrementalPhi_map_linearIsometryEquiv hS.isHermitian.eigenvectorBasis.repr
    (multivariateGaussian 0 S) α
  rw [map_eigenvectorBasis_repr_multivariateGaussian hS] at hU
  rw [← hU]
  exact incrementalPhi_diagonal d hS.isHermitian.eigenvalues hS.eigenvalues_nonneg α

private abbrev oneDimVar (v : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun _ _ ↦ v)

private lemma oneDimVar_zero : oneDimVar 0 = Measure.dirac 0 := by
  rw [oneDimVar, show (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ)) = 0 from by ext; rfl,
    TauCeti.Probability.multivariateGaussian_zero_right]

private lemma integrableOn_Ioi_incrementalPhi_oneDimVar {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (incrementalPhi (oneDimVar v)) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have heq : incrementalPhi (oneDimVar 0) = fun _ ↦ (0 : ℝ) :=
      funext fun α ↦ by rw [oneDimVar_zero, incrementalPhi_dirac_zero]
    rw [heq]; exact integrableOn_zero
  · let σ : ℝ := Real.sqrt v
    have hσ : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have heq : oneDimVar v = (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (σ • ·) := by
      dsimp only [oneDimVar]; rw [map_smul_stdGaussian_fin_one σ, Real.sq_sqrt hv]
    have hfn : incrementalPhi (oneDimVar v) =
        (incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1)))) ∘ (σ⁻¹ * ·) :=
      funext fun α ↦ by
        rw [heq, incrementalPhi_map_smul _ hσ, Function.comp_apply, div_eq_mul_inv, mul_comm]
    rw [hfn]
    exact (integrableOn_Ioi_comp_mul_left_iff _ 0 (inv_pos.mpr hσ)).mpr
      (by simpa using integrableOn_incrementalPhi_stdGaussian_fin_one)

private lemma tendsto_oneDimVar_infoRegularizedOT {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1))) (oneDimVar v))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt v)) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp_rw [Real.sqrt_zero, oneDimVar_zero]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      exact (infoRegularizedOT_stdGaussian_dirac_zero hβ.le).symm)
  · have h := tendsto_infoRegularizedOT_stdGaussian_variance_zero (Real.sqrt_pos.mpr hv_pos)
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma tendsto_oneDimVar_tailIntegral {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun β : ℝ ↦ ∫ α in Set.Ioi β, incrementalPhi (oneDimVar v) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt v * ∫ α in Set.Ioi 0,
        incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp_rw [Real.sqrt_zero, zero_mul, oneDimVar_zero, setIntegral_Ioi_incrementalPhi_dirac_zero]
    exact tendsto_const_nhds
  · have h := tendsto_setIntegral_Ioi_incrementalPhi_gaussian_variance_zero
      (Real.sqrt_pos.mpr hv_pos)
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma twoSided_oneDimVar {v : ℝ} (hv : 0 ≤ v) {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 40 : ℝ) * (∫ α in Set.Ioi β, incrementalPhi (oneDimVar v) α) ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1))) (oneDimVar v) β ∧
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1))) (oneDimVar v) β ≤
      8 * (∫ α in Set.Ioi β, incrementalPhi (oneDimVar v) α) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [oneDimVar_zero, infoRegularizedOT_stdGaussian_dirac_zero hβ,
      setIntegral_Ioi_incrementalPhi_dirac_zero]; norm_num
  · have h := twoSided_infoRegularizedOT_stdGaussian_variance (Real.sqrt_pos.mpr hv_pos) hβ
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma oneDimVar_infoRegularizedOT_le {v : ℝ} (hv : 0 ≤ v) {β : ℝ} (hβ : 0 < β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1))) (oneDimVar v) β ≤ v * β⁻¹ := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [oneDimVar_zero, infoRegularizedOT_stdGaussian_dirac_zero hβ.le, zero_mul]
  · have h := infoRegularizedOT_stdGaussian_variance_le (Real.sqrt_pos.mpr hv_pos) hβ
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma oneDimVar_infoRegularizedOT_ge {v : ℝ} (hv : 0 ≤ v) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : Real.sqrt v ≤ β) :
    (1 / 4 : ℝ) * v * β⁻¹ ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin 1))) (oneDimVar v) β := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [oneDimVar_zero, infoRegularizedOT_stdGaussian_dirac_zero hβ_pos.le]; simp
  · have h := quarter_variance_inv_le_infoRegularizedOT_stdGaussian_variance
      (Real.sqrt_pos.mpr hv_pos) hβ
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma oneDimVar_tailIntegral_le {v : ℝ} (hv : 0 ≤ v) {β : ℝ} (hβ : 0 < β) :
    ∫ α in Set.Ioi β, incrementalPhi (oneDimVar v) α ≤ 4 * v * β⁻¹ := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [oneDimVar_zero, setIntegral_Ioi_incrementalPhi_dirac_zero]; simp
  · have h := setIntegral_Ioi_incrementalPhi_gaussian_variance_le (Real.sqrt_pos.mpr hv_pos) hβ
    simp only [Real.sq_sqrt hv] at h; exact h

private lemma oneDimVar_tailIntegral_ge {v : ℝ} (hv : 0 ≤ v) {β : ℝ}
    (hβ : Real.sqrt (3 * v) ≤ β) :
    (1 / 4 : ℝ) * v * β⁻¹ ≤ ∫ α in Set.Ioi β, incrementalPhi (oneDimVar v) α := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [oneDimVar_zero, setIntegral_Ioi_incrementalPhi_dirac_zero]; simp
  · have hσ : Real.sqrt 3 * Real.sqrt v ≤ β := by
      rwa [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have h := quarter_variance_inv_le_setIntegral_Ioi_incrementalPhi_gaussian_variance
      (Real.sqrt_pos.mpr hv_pos) hσ
    simp only [Real.sq_sqrt hv] at h; exact h

/-- `incrementalPhi (multivariateGaussian 0 S)` is integrable on `Set.Ioi 0` for any PSD `S`. -/
theorem integrableOn_Ioi_incrementalPhi_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    IntegrableOn (incrementalPhi (multivariateGaussian 0 S)) (Set.Ioi 0) := by
  rw [show incrementalPhi (multivariateGaussian 0 S) =
      fun α ↦ ∑ i : Fin d, incrementalPhi (oneDimVar (hS.isHermitian.eigenvalues i)) α from
    funext (incrementalPhi_multivariateGaussian hS)]
  exact integrable_finset_sum_local Finset.univ fun i _ ↦
    integrableOn_Ioi_incrementalPhi_oneDimVar (hS.eigenvalues_nonneg i)

/-- Exact spectral + tensorization decomposition of the tail integral
`∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α` (`β ≥ 0`). -/
theorem setIntegral_Ioi_incrementalPhi_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α =
      ∑ i : Fin d, ∫ α in Set.Ioi β, incrementalPhi
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (Matrix.of fun _ _ ↦ hS.isHermitian.eigenvalues i)) α := by
  rw [show incrementalPhi (multivariateGaussian 0 S) =
      fun α ↦ ∑ i : Fin d, incrementalPhi (oneDimVar (hS.isHermitian.eigenvalues i)) α from
    funext (incrementalPhi_multivariateGaussian hS)]
  exact integral_finset_sum_local Finset.univ fun i _ ↦
    (integrableOn_Ioi_incrementalPhi_oneDimVar (hS.eigenvalues_nonneg i)).mono_set
      (Set.Ioi_subset_Ioi hβ)

/-- As `β ↓ 0`, `infoRegularizedOT (stdGaussian _) N(0, S) β → ∑ i, √(λ_i)`. -/
theorem tendsto_infoRegularizedOT_stdGaussian_multivariateGaussian_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    Tendsto (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : Fin d, Real.sqrt (hS.isHermitian.eigenvalues i))) := by
  refine (tendsto_finset_sum_local Finset.univ fun i _ ↦
    tendsto_oneDimVar_infoRegularizedOT (hS.eigenvalues_nonneg i)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (infoRegularizedOT_stdGaussian_multivariateGaussian hS hβ.le).symm

/-- As `β ↓ 0`, `∫_β^∞ φ(N(0, S), α) dα → (∑ i, √(λ_i)) * ∫_0^∞ φ(γ₁, α) dα`. -/
theorem tendsto_setIntegral_Ioi_incrementalPhi_multivariateGaussian_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    Tendsto (fun β : ℝ ↦ ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∑ i : Fin d, Real.sqrt (hS.isHermitian.eigenvalues i)) *
        ∫ α in Set.Ioi 0, incrementalPhi (stdGaussian (EuclideanSpace ℝ (Fin 1))) α)) := by
  have hsum := tendsto_finset_sum_local Finset.univ fun i _ ↦
    tendsto_oneDimVar_tailIntegral (hS.eigenvalues_nonneg i)
  rw [← Finset.sum_mul] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (setIntegral_Ioi_incrementalPhi_multivariateGaussian hS hβ.le).symm

/-- Universal-constant two-sided verification for arbitrary PSD `\mathcal{N}(0, S)` across all
`d : ℕ`, `hS : S.PosSemidef`, and `β ≥ 0` (constants `1 / 40` and `8`). -/
theorem twoSided_infoRegularizedOT_stdGaussian_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    (1 / 40 : ℝ) * (∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α) ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) β ∧
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) β ≤
      8 * (∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α) := by
  rw [infoRegularizedOT_stdGaussian_multivariateGaussian hS hβ,
    setIntegral_Ioi_incrementalPhi_multivariateGaussian hS hβ, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (twoSided_oneDimVar (hS.eigenvalues_nonneg i) hβ).1,
    Finset.sum_le_sum fun i _ ↦ (twoSided_oneDimVar (hS.eigenvalues_nonneg i) hβ).2⟩

/-- Upper bound `infoRegularizedOT (stdGaussian _) N(0, S) β ≤ S.trace * β⁻¹` (`0 < β`). -/
theorem infoRegularizedOT_stdGaussian_multivariateGaussian_le_trace {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ : 0 < β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) β ≤
      S.trace * β⁻¹ := by
  rw [infoRegularizedOT_stdGaussian_multivariateGaussian hS hβ.le,
    hS.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ oneDimVar_infoRegularizedOT_le (hS.eigenvalues_nonneg i) hβ

/-- Lower bound `(1 / 4) * S.trace * β⁻¹ ≤ infoRegularizedOT (stdGaussian _) N(0, S) β`
for `0 < β` and `√(S.trace) ≤ β`. -/
theorem quarter_trace_inv_le_infoRegularizedOT_stdGaussian_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : Real.sqrt S.trace ≤ β) :
    (1 / 4 : ℝ) * S.trace * β⁻¹ ≤
      infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) β := by
  rw [infoRegularizedOT_stdGaussian_multivariateGaussian hS hβ_pos.le,
    hS.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum, Finset.sum_mul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_le : hS.isHermitian.eigenvalues i ≤ S.trace := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.single_le_sum (fun j _ ↦ hS.eigenvalues_nonneg j) (Finset.mem_univ i)
  have h := oneDimVar_infoRegularizedOT_ge (hS.eigenvalues_nonneg i) hβ_pos
    ((Real.sqrt_le_sqrt hi_le).trans hβ)
  simpa only [oneDimVar, mul_assoc] using h

/-- Upper bound `∫_β^∞ φ(N(0, S), α) dα ≤ 4 * S.trace * β⁻¹` (`0 < β`). -/
theorem setIntegral_Ioi_incrementalPhi_multivariateGaussian_le_trace {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ : 0 < β) :
    ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α ≤ 4 * S.trace * β⁻¹ := by
  rw [setIntegral_Ioi_incrementalPhi_multivariateGaussian hS hβ.le,
    hS.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum, Finset.sum_mul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (oneDimVar_tailIntegral_le (hS.eigenvalues_nonneg i) hβ).trans_eq (by ring)

/-- Lower bound `(1 / 4) * S.trace * β⁻¹ ≤ ∫_β^∞ φ(N(0, S), α) dα` for `0 < β` and
`√(3 * S.trace) ≤ β`. -/
theorem quarter_trace_inv_le_setIntegral_Ioi_incrementalPhi_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : Real.sqrt (3 * S.trace) ≤ β) :
    (1 / 4 : ℝ) * S.trace * β⁻¹ ≤
      ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α := by
  rw [setIntegral_Ioi_incrementalPhi_multivariateGaussian hS hβ_pos.le,
    hS.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum, Finset.sum_mul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_le : hS.isHermitian.eigenvalues i ≤ S.trace := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.single_le_sum (fun j _ ↦ hS.eigenvalues_nonneg j) (Finset.mem_univ i)
  have h := oneDimVar_tailIntegral_ge (hS.eigenvalues_nonneg i)
    ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi_le (by norm_num))).trans hβ)
  simpa only [oneDimVar, mul_assoc] using h

private lemma trace_pos_of_posSemidef_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS_ne : S ≠ 0) : 0 < S.trace := by
  have htr_nn : 0 ≤ S.trace := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hS.eigenvalues_nonneg i
  exact lt_of_le_of_ne htr_nn (Ne.symm (mt hS.trace_eq_zero_iff.mp hS_ne))

/-- When `S ≠ 0` is positive semidefinite,
`infoRegularizedOT (stdGaussian _) N(0, S) β = Θ(tr S / β)` as `β → ∞`. -/
theorem isTheta_infoRegularizedOT_stdGaussian_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS_ne : S ≠ 0) :
    Asymptotics.IsTheta atTop
      (infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S))
      (fun β : ℝ ↦ S.trace * β⁻¹) := by
  have htr_pos := trace_pos_of_posSemidef_ne_zero hS hS_ne
  exact isTheta_nonneg_of_bounds (c₁ := 1) (c₂ := 4)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact infoRegularizedOT_stdGaussian_nonneg (integrable_norm_sq_multivariateGaussian S)
          hβ.le)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [one_mul]; exact infoRegularizedOT_stdGaussian_multivariateGaussian_le_trace hS hβ)
    (by filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt S.trace))] with β hβ
        have hβ_pos : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
        linarith [quarter_trace_inv_le_infoRegularizedOT_stdGaussian_multivariateGaussian hS hβ_pos
          ((le_max_right _ _).trans hβ)])

/-- When `S ≠ 0` is positive semidefinite, `∫_β^∞ φ(N(0, S), α) dα = Θ(tr S / β)`
as `β → ∞`. -/
theorem isTheta_setIntegral_Ioi_incrementalPhi_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS_ne : S ≠ 0) :
    Asymptotics.IsTheta atTop
      (fun β : ℝ ↦ ∫ α in Set.Ioi β, incrementalPhi (multivariateGaussian 0 S) α)
      (fun β : ℝ ↦ S.trace * β⁻¹) := by
  have htr_pos := trace_pos_of_posSemidef_ne_zero hS hS_ne
  exact isTheta_nonneg_of_bounds (c₁ := 4) (c₂ := 4)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
        exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ incrementalPhi_nonneg _ _)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact (setIntegral_Ioi_incrementalPhi_multivariateGaussian_le_trace hS hβ).trans_eq
          (by ring))
    (by filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt (3 * S.trace)))] with β hβ
        have hβ_pos : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
        linarith [quarter_trace_inv_le_setIntegral_Ioi_incrementalPhi_multivariateGaussian hS
          hβ_pos ((le_max_right _ _).trans hβ)])

/-- When `S = 0`, `infoRegularizedOT (stdGaussian _) N(0, 0) β = 0` for all `β ≥ 0`. -/
theorem infoRegularizedOT_stdGaussian_multivariateGaussian_zero_cov {d : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)) β = 0 := by
  rw [TauCeti.Probability.multivariateGaussian_zero_right]
  exact infoRegularizedOT_stdGaussian_dirac_zero hβ

/-- When `S = 0`, `∫_β^∞ φ(N(0, 0), α) dα = 0` for all `β : ℝ`. -/
theorem setIntegral_Ioi_incrementalPhi_multivariateGaussian_zero_cov {d : ℕ} (β : ℝ) :
    ∫ α in Set.Ioi β,
      incrementalPhi (multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)) α = 0 := by
  rw [TauCeti.Probability.multivariateGaussian_zero_right]
  exact setIntegral_Ioi_incrementalPhi_dirac_zero β

end MultivariateGaussianDiagonalization

end Papers.arxiv_2604_14061

end

