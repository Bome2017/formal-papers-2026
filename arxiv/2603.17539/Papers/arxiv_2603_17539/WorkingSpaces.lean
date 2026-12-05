module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González,
   "Complex Markets and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 Agustín Muñoz González,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, derivations, and statements translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.DiracProba

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeIntegral

/-!
# Working Spaces, Base Constant-Product AMM Formulas, and Agent Inventory Dynamics

This module formalizes Section 2.1 and Section 2.2 of Agustín Muñoz González,
*Complex Markets and Mean Field Games: Beyond Basic Models* (`arXiv:2603.17539v1`):

1. **Probabilistic, functional, and measure-theoretic working spaces**:
   * $\mathcal{F}_0$-measurable square-integrable initial conditions
     `Papers.«arxiv-2603.17539».IsInitialL2`
     representing $L^2(\Omega, \mathcal{F}_0, \mathbb{P}; \mathbb{R})$;
   * supremum norm characterization `Papers.«arxiv-2603.17539».continuousMap_Icc_norm_eq_sSup` on
     the
     continuous path space $\mathcal{C} = C([0, T]; \mathbb{R})$;
   * $\psi$-integrable probability measures `Papers.«arxiv-2603.17539».IsProbPsi` and
     `Papers.«arxiv-2603.17539».ProbPsi` ($\mathcal{P}_\psi(E)$), $\psi$-bounded measurable
     observables
     `Papers.«arxiv-2603.17539».IsPsiBounded` ($B_\psi(E)$), and the weakest topology
     `Papers.«arxiv-2603.17539».psiWeakTopology` ($\tau_\psi(E)$) rendering $\mu \mapsto \int
     f\,d\mu$
     continuous for every $f \in B_\psi(E)$, polymorphic over any measurable space $E$ so that
     both $E = \mathbb{R}$ (Section 2.1) and $E = C([0, T]; \mathbb{R})$ (Sections 4–5) are
     covered uniformly;
   * admissible progressively measurable $A$-valued controls
     `Papers.«arxiv-2603.17539».IsAdmissibleControl`
     ($\mathbb{A}$), bounded measurable functions `Papers.«arxiv-2603.17539».IsBoundedMeasurableOn`
     ($B(A)$), the weak control-measure topology `Papers.«arxiv-2603.17539».controlWeakTopology`
     ($\tau(A)$) on $\mathcal{P}(A)$, and the first-moment functional
     `Papers.«arxiv-2603.17539».controlMean` ($\int_A \tilde{a}\,dq(\tilde{a})$).
2. **Base constant-product AMM formulas and trader dynamics**:
   * fee retention `Papers.«arxiv-2603.17539».ammFeeRetention`, mid-price factor
     `Papers.«arxiv-2603.17539».ammMidPriceFactor`, post-trade pool price
     `Papers.«arxiv-2603.17539».ammBasePrice`,
     aggregate trader ETH reserve trajectory `Papers.«arxiv-2603.17539».ammBaseEthReserve`, and
     mark-to-pool
     trader total inventory `Papers.«arxiv-2603.17539».traderTotalInventory`;
   * continuous-time stochastic ETH and USDT trader inventory processes
     `Papers.«arxiv-2603.17539».baseTraderEth` and `Papers.«arxiv-2603.17539».baseTraderUsdt`,
     together with
     proofs (`Papers.«arxiv-2603.17539».isItoProcess_baseTraderEth`,
     `Papers.«arxiv-2603.17539».isItoProcess_baseTraderUsdt`) that they form genuine
     `IsItoProcess`es.
3. **Liquidity provider (LP) proportionality relations and three-state dynamics**:
   * spot-price-preserving USDT provision rate `Papers.«arxiv-2603.17539».lpUsdtRate`, unsigned and
     signed
     pool-share rates (`Papers.«arxiv-2603.17539».lp_unsigned_share_eq`,
     `Papers.«arxiv-2603.17539».lpShareRate`),
     pool USDT value `Papers.«arxiv-2603.17539».ammPoolValueUsdt` ($V^P = 2\sqrt{kP} = 2Y$), LP
     total
     inventory `Papers.«arxiv-2603.17539».lpTotalInventory`, and the self-financing direct-drift
     cancellation `Papers.«arxiv-2603.17539».lp_selfFinancing_drift_cancel`;
   * continuous-time stochastic LP ETH, USDT, and share processes
     `Papers.«arxiv-2603.17539».lpEthProcess`,
     `Papers.«arxiv-2603.17539».lpUsdtProcess`, and `Papers.«arxiv-2603.17539».lpShareProcess`
     driven by three
     mutually independent filtered Brownian motions (`IsFilteredIndepPreBrownian`), verified as
     `IsItoProcess`es and instantiated on `MultiWienerSpace (Fin 3)`.

## Main declarations

* `Papers.«arxiv-2603.17539».IsInitialL2`,
  `Papers.«arxiv-2603.17539».continuousMap_Icc_norm_eq_sSup`
* `Papers.«arxiv-2603.17539».IsProbPsi`, `Papers.«arxiv-2603.17539».ProbPsi`,
  `Papers.«arxiv-2603.17539».IsPsiBounded`,
  `Papers.«arxiv-2603.17539».psiWeakTopology`,
  `Papers.«arxiv-2603.17539».continuous_integral_psiWeakTopology`,
  `Papers.«arxiv-2603.17539».le_psiWeakTopology_iff`
* `Papers.«arxiv-2603.17539».IsAdmissibleControl`,
  `Papers.«arxiv-2603.17539».IsBoundedMeasurableOn`,
  `Papers.«arxiv-2603.17539».controlWeakTopology`,
  `Papers.«arxiv-2603.17539».controlWeakTopology_le_iff`,
  `Papers.«arxiv-2603.17539».controlMean`
* `Papers.«arxiv-2603.17539».ammFeeRetention`, `Papers.«arxiv-2603.17539».ammMidPriceFactor`,
  `Papers.«arxiv-2603.17539».ammBasePrice`, `Papers.«arxiv-2603.17539».ammBaseEthReserve`,
  `Papers.«arxiv-2603.17539».traderTotalInventory`, `Papers.«arxiv-2603.17539».baseTraderEth`,
  `Papers.«arxiv-2603.17539».baseTraderUsdt`,
  `Papers.«arxiv-2603.17539».isItoProcess_baseTraderEth`,
  `Papers.«arxiv-2603.17539».isItoProcess_baseTraderUsdt`
* `Papers.«arxiv-2603.17539».lpUsdtRate`, `Papers.«arxiv-2603.17539».lp_add_preserves_spot_price`,
  `Papers.«arxiv-2603.17539».lp_unsigned_share_eq`, `Papers.«arxiv-2603.17539».lpShareRate`,
  `Papers.«arxiv-2603.17539».ammPoolValueUsdt`, `Papers.«arxiv-2603.17539».lpTotalInventory`,
  `Papers.«arxiv-2603.17539».lp_selfFinancing_drift_cancel`,
  `Papers.«arxiv-2603.17539».lpEthProcess`,
  `Papers.«arxiv-2603.17539».lpUsdtProcess`, `Papers.«arxiv-2603.17539».lpShareProcess`,
  `Papers.«arxiv-2603.17539».isItoProcess_lpProcesses`,
  `Papers.«arxiv-2603.17539».exists_isItoProcess_lpProcesses_multiWienerSpace`

## Source correspondence

* `Parts/Agents/Agents.tex` (`\label{sec:agentes}`).
* `Parts/Agents/Traders.tex`:
  * `\label{Pool 3: dinamica del trader}`: `ammFeeRetention`, `ammMidPriceFactor`,
    `baseTraderEth`, `baseTraderUsdt`, `isItoProcess_baseTraderEth`,
    `isItoProcess_baseTraderEth_of_isAdmissibleControl`, `isItoProcess_baseTraderUsdt`.
  * `\label{Pool 3: Eq: Ecuacion del precio base}`: `ammBasePrice`, `ammBasePrice_zero_trade`,
    `ammBasePrice_pos`.
  * `\label{Pool 3: Eq: Cambio balance ETH base}`: `ammBaseEthReserve`, `ammBaseEthReserve_zero`,
    `isStronglyProgressive_ammBaseEthReserve`, `traderTotalInventory`.
  * Working spaces (Section 2.1 itemized list): `IsInitialL2`, `continuousMap_Icc_norm_eq_sSup`,
    `IsProbPsi`, `ProbPsi`, `IsPsiBounded`, `isPsiBounded_iff_bddAbove_div`, `psiWeakTopology`,
    `IsAdmissibleControl`, `IsBoundedMeasurableOn`, `controlWeakTopology`, `controlMean`.
* `Parts/Agents/Liquidity_Provider.tex`:
  * `\label{Pool 3: dinamica de X LP}`: `lpEthProcess`, `isItoProcess_lpEthProcess`.
  * `\label{Pool 3: Eq: Relacion LP control ETH vs control USDT}`: `lpUsdtRate`,
    `lpUsdtRate_div_eq`, `lp_add_preserves_spot_price`.
  * `\label{Pool 3: Eq: Relacion LP control ETH vs control share}`: `lp_unsigned_share_eq`.
  * `\label{Pool 3: Eq: Relacion LP control ETH vs control share (Generalizada)}`: `lpShareRate`,
    `lpShareRate_neg_iff`, `lpShareRate_pos_iff`, `ammPoolValueUsdt`,
    `ammPoolValueUsdt_eq_two_mul`, `lpShareRate_mul_ammPoolValueUsdt`.
  * `\label{Pool 3: Dinamicas estados del LP}`: `lpEthProcess`, `lpUsdtProcess`, `lpShareProcess`,
    `isItoProcess_lpEthProcess`, `isItoProcess_lpUsdtProcess`, `isItoProcess_lpShareProcess`,
    `isItoProcess_lpProcesses`, `lpTotalInventory`, `lp_selfFinancing_drift_cancel`,
    `exists_isItoProcess_lpProcesses_multiWienerSpace`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### Private pathwise Lebesgue integration and stochastic-calculus helpers -/

section PrivateHelpers

private lemma map_coe_nnvolume_Ioc_zero (T : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc 0 T)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) T) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) T) = Set.Ioc 0 T := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]

private lemma continuous_integral_Ioc_nnvolume {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntegrableOn f (Set.Ioc 0 T) nnvolume) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂nnvolume) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let T : ℝ≥0 := t₀ + 1
  have hT_int : IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Set.Ioc (0 : ℝ) T) volume := by
    rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero T,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact (hf T).congr_fun (fun s _ ↦ by simp [Function.comp_apply, Real.toNNReal_coe])
      measurableSet_Ioc
  have hprim : ContinuousOn (fun r : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) r, f x.toNNReal)
      (Set.Icc (0 : ℝ) T) :=
    (intervalIntegral.continuousOn_primitive_Icc
      (hT_int.congr_set_ae Ioc_ae_eq_Icc.symm)).congr fun r _ ↦ by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  have hcoe_maps : Set.MapsTo (fun t : ℝ≥0 ↦ (t : ℝ)) (Set.Iic T) (Set.Icc (0 : ℝ) T) :=
    fun t ht ↦ ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hcont_on : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂nnvolume) (Set.Iic T) := by
    refine (hprim.comp NNReal.continuous_coe.continuousOn hcoe_maps).congr fun t _ ↦ ?_
    have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
      (μ := nnvolume.restrict (Set.Ioc 0 t)) (g := fun x : ℝ ↦ f x.toNNReal)
    rw [map_coe_nnvolume_Ioc_zero t] at hmap
    exact (integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])).symm.trans hmap.symm
  exact hcont_on.continuousAt (Iic_mem_nhds (lt_add_of_pos_right t₀ zero_lt_one))

private lemma isStronglyPredictable_integral_Ioc_nnvolume {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : ℝ≥0 → Ω → ℝ} (hμ : IsStronglyProgressive ℱ μ)
    (hint : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ μ s ω) (Set.Ioc 0 T) nnvolume) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) :=
  (hμ.integral_Ioc nnvolume 0).stronglyAdapted.isStronglyPredictable_of_continuous
    fun ω ↦ continuous_integral_Ioc_nnvolume (hint ω)

private lemma isItoProcess_drift_add_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {μ : ℝ≥0 → Ω → ℝ} (hμ_pred : IsStronglyPredictable ℱ μ)
    (hμ_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ μ s ω) (Set.Ioc 0 T) nnvolume) (σ : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω ↦ ξ ω + (∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) + σ * W t ω)
      μ (fun _ _ ↦ σ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξ_pred : IsStronglyPredictable ℱ (fun _ ω ↦ ξ ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr hξ).isStronglyPredictable
  have hint_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) :=
    isStronglyPredictable_integral_Ioc_nnvolume hμ_pred.isStronglyProgressive hμ_int
  have h1_lbi : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hσ_lbi : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine ⟨hW, hc, (hξ_pred.add hint_pred).add (hWp.const_mul σ), ?_, hμ_pred,
    .of_forall hμ_int, hσ_lbi, ?_⟩
  · filter_upwards [hc] with ω hcω
    exact (continuous_const.add (continuous_integral_Ioc_nnvolume (hμ_int ω))).add
      (continuous_const.mul hcω)
  · have hcmul := hW.localItoIntegral_const_mul_indist hc σ h1_lbi
    have hone := hW.localItoIntegral_one_indist hc
    filter_upwards [hW.eval_zero_ae_eq_zero, hcmul, hone] with ω hW0 hcm h1 t
    have hσ1 : (fun s ω' ↦ σ * (1 : ℝ≥0 → Ω → ℝ) s ω') = (fun _ _ ↦ σ) := by
      ext s ω'
      simp
    have hloc : hW.localItoIntegral (fun _ _ ↦ σ) t ω = σ * W t ω := by
      rw [← hσ1, hcm t, h1 t]
    simp [hW0, hloc]

private lemma exists_nonneg_abs_le_of_isBounded {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∃ C ≥ 0, ∀ a ∈ A, |a| ≤ C := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp hA
  refine ⟨max r 0, le_max_right r 0, fun a ha ↦ ?_⟩
  have hdist : dist a 0 ≤ r := Metric.mem_closedBall.mp (hr ha)
  simpa only [Real.dist_eq, sub_zero] using hdist.trans (le_max_left r 0)

end PrivateHelpers

/-! ### 1. Section 2.1 Working Spaces -/

section InitialL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Membership in $L^2(\Omega, \mathcal{F}_0, P; \mathbb{R})$: initial random variables that are
strongly measurable with respect to the time-zero $\sigma$-algebra $\mathcal{F}_0$ and belong to
$L^2(P)$. -/
def IsInitialL2 (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ξ : Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] ξ ∧ MemLp ξ 2 P

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».IsInitialL2`. -/
theorem isInitialL2_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ξ : Ω → ℝ) :
    IsInitialL2 ℱ P ξ = (StronglyMeasurable[ℱ 0] ξ ∧ MemLp ξ 2 P) := rfl

/-- Definitional equivalence for `Papers.«arxiv-2603.17539».IsInitialL2`. -/
@[simp, grind =]
theorem isInitialL2_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ : Ω → ℝ} :
    IsInitialL2 ℱ P ξ ↔ StronglyMeasurable[ℱ 0] ξ ∧ MemLp ξ 2 P := Iff.rfl

/-- Time-zero strong measurability of an `IsInitialL2` random variable. -/
theorem IsInitialL2.stronglyMeasurable_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ : Ω → ℝ}
    (h : IsInitialL2 ℱ P ξ) : StronglyMeasurable[ℱ 0] ξ := h.1

/-- `L²(P)` membership of an `IsInitialL2` random variable. -/
theorem IsInitialL2.memLp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ : Ω → ℝ}
    (h : IsInitialL2 ℱ P ξ) : MemLp ξ 2 P := h.2

/-- Every deterministic constant belongs to $L^2(\Omega, \mathcal{F}_0, P; \mathbb{R})$ under a
probability measure `P`. -/
theorem IsInitialL2.const {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (c : ℝ) : IsInitialL2 ℱ P (fun _ ↦ c) :=
  ⟨stronglyMeasurable_const, memLp_const c⟩

/-- Pointwise sum of two `IsInitialL2` initial conditions. -/
theorem IsInitialL2.add {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ₁ ξ₂ : Ω → ℝ}
    (h₁ : IsInitialL2 ℱ P ξ₁) (h₂ : IsInitialL2 ℱ P ξ₂) :
    IsInitialL2 ℱ P (ξ₁ + ξ₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Real scalar multiple of an `IsInitialL2` initial condition. -/
theorem IsInitialL2.smul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ : Ω → ℝ}
    (h : IsInitialL2 ℱ P ξ) (c : ℝ) :
    IsInitialL2 ℱ P (c • ξ) :=
  ⟨h.1.const_smul c, h.2.const_smul c⟩

/-- Every `IsInitialL2` random variable is Bochner integrable on any finite measure space
(in particular on any probability space). -/
theorem IsInitialL2.integrable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → ℝ} (h : IsInitialL2 ℱ P ξ) : Integrable ξ P :=
  h.2.integrable one_le_two

end InitialL2

section ContinuousPathSpace

/-- On $\mathcal{C} = C([0, T]; \mathbb{R})$ for $0 \le T$, the canonical uniform norm equals
$\sup_{s \in [0, T]} |x(s)|$ expressed as the supremum of the image of $[0, T]$. -/
theorem continuousMap_Icc_norm_eq_sSup {T : ℝ} (hT : 0 ≤ T) (x : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖x‖ = sSup ((fun s : Set.Icc (0 : ℝ) T ↦ |x s|) '' Set.univ) := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  let S : Set ℝ := (fun s : Set.Icc (0 : ℝ) T ↦ |x s|) '' Set.univ
  have hS_ne : S.Nonempty := ⟨|x t₀|, t₀, Set.mem_univ t₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨s, -, rfl⟩
    simpa only [Real.norm_eq_abs] using x.norm_coe_le_norm s
  have hS_nonneg : 0 ≤ sSup S :=
    (abs_nonneg (x t₀)).trans (le_csSup hS_bdd ⟨t₀, Set.mem_univ t₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le x hS_nonneg).mpr fun s ↦ ?_
    simpa only [Real.norm_eq_abs] using le_csSup hS_bdd ⟨s, Set.mem_univ s, rfl⟩
  · refine csSup_le hS_ne ?_
    rintro _ ⟨s, -, rfl⟩
    simpa only [Real.norm_eq_abs] using x.norm_coe_le_norm s

end ContinuousPathSpace

section WeightedProbabilityMeasures

variable {E : Type*} [MeasurableSpace E]

/-- Predicate $\mu \in \mathcal{P}_\psi(E)$ stating that the weight $\psi : E \to \mathbb{R}$ is
Bochner integrable with respect to the probability measure $\mu$. -/
def IsProbPsi (ψ : E → ℝ) (μ : ProbabilityMeasure E) : Prop :=
  Integrable ψ (μ : Measure E)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».IsProbPsi`. -/
theorem isProbPsi_def (ψ : E → ℝ) (μ : ProbabilityMeasure E) :
    IsProbPsi ψ μ = Integrable ψ (μ : Measure E) := rfl

/-- Definitional equivalence for `Papers.«arxiv-2603.17539».IsProbPsi`. -/
@[simp, grind =]
theorem isProbPsi_iff {ψ : E → ℝ} {μ : ProbabilityMeasure E} :
    IsProbPsi ψ μ ↔ Integrable ψ (μ : Measure E) := Iff.rfl

/-- Space $\mathcal{P}_\psi(E)$ of probability measures on $E$ integrating $\psi$. -/
def ProbPsi (ψ : E → ℝ) : Type _ :=
  {μ : ProbabilityMeasure E // IsProbPsi ψ μ}

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ProbPsi`. -/
theorem probPsi_def (ψ : E → ℝ) :
    ProbPsi ψ = {μ : ProbabilityMeasure E // IsProbPsi ψ μ} := rfl

/-- Every Dirac probability measure `diracProba x` integrates any measurable real weight $\psi$. -/
theorem isProbPsi_dirac {ψ : E → ℝ} (hψ : Measurable ψ) (x : E) :
    IsProbPsi ψ (diracProba x) :=
  integrable_dirac' hψ.stronglyMeasurable (by simp)

/-- Predicate $f \in B_\psi(E)$ of measurable functions $f : E \to \mathbb{R}$ dominated pointwise
by a nonnegative constant multiple of $\psi$. -/
def IsPsiBounded (ψ : E → ℝ) (f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ C ≥ 0, ∀ x, |f x| ≤ C * ψ x

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».IsPsiBounded`. -/
theorem isPsiBounded_def (ψ : E → ℝ) (f : E → ℝ) :
    IsPsiBounded ψ f = (Measurable f ∧ ∃ C ≥ 0, ∀ x, |f x| ≤ C * ψ x) := rfl

/-- Definitional equivalence for `Papers.«arxiv-2603.17539».IsPsiBounded`. -/
@[simp, grind =]
theorem isPsiBounded_iff {ψ f : E → ℝ} :
    IsPsiBounded ψ f ↔ Measurable f ∧ ∃ C ≥ 0, ∀ x, |f x| ≤ C * ψ x := Iff.rfl

/-- When $\psi$ is strictly positive everywhere, a measurable function $f : E \to \mathbb{R}$
belongs to $B_\psi(E)$ if and only if the quotient $|f(x)| / \psi(x)$ is bounded above on $E$. -/
theorem isPsiBounded_iff_bddAbove_div {ψ f : E → ℝ} (hψ : ∀ x, 0 < ψ x) (hf : Measurable f) :
    IsPsiBounded ψ f ↔ BddAbove (Set.range fun x ↦ |f x| / ψ x) := by
  rw [isPsiBounded_iff]
  constructor
  · rintro ⟨-, C, -, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (div_le_iff₀ (hψ x)).mpr (hC x)
  · rintro ⟨M, hM⟩
    refine ⟨hf, max M 0, le_max_right M 0, fun x ↦ ?_⟩
    exact (div_le_iff₀ (hψ x)).mp ((hM ⟨x, rfl⟩).trans (le_max_left M 0))

/-- Every $f \in B_\psi(E)$ is Bochner integrable under every $\mu \in \mathcal{P}_\psi(E)$. -/
theorem IsPsiBounded.integrable_of_isProbPsi {ψ f : E → ℝ} {μ : ProbabilityMeasure E}
    (hf : IsPsiBounded ψ f) (hμ : IsProbPsi ψ μ) :
    Integrable f (μ : Measure E) := by
  obtain ⟨hf_meas, C, -, hC⟩ := hf
  exact (hμ.const_mul C).mono' hf_meas.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- Weak-$\psi$ topology $\tau_\psi(E)$ on $\mathcal{P}_\psi(E)$: the coarsest (weakest) topology
making $\mu \mapsto \int_E f(x)\,d\mu(x)$ continuous for every $f \in B_\psi(E)$. -/
@[instance_reducible]
def psiWeakTopology (ψ : E → ℝ) : TopologicalSpace (ProbPsi ψ) :=
  ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
    TopologicalSpace.induced (fun μ : ProbPsi ψ ↦ ∫ x, f.1 x ∂(μ.1 : Measure E)) inferInstance

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».psiWeakTopology`. -/
theorem psiWeakTopology_def (ψ : E → ℝ) :
    psiWeakTopology ψ =
      ⨅ f : {f : E → ℝ // IsPsiBounded ψ f},
        TopologicalSpace.induced
          (fun μ : ProbPsi ψ ↦ ∫ x, f.1 x ∂(μ.1 : Measure E)) inferInstance := rfl

/-- Evaluation against any $f \in B_\psi(E)$ is continuous with respect to `psiWeakTopology ψ`. -/
theorem continuous_integral_psiWeakTopology {ψ f : E → ℝ} (hf : IsPsiBounded ψ f) :
    @Continuous (ProbPsi ψ) ℝ (psiWeakTopology ψ) inferInstance
      (fun μ : ProbPsi ψ ↦ ∫ x, f x ∂(μ.1 : Measure E)) :=
  continuous_iff_le_induced.mpr (iInf_le _ (⟨f, hf⟩ : {g : E → ℝ // IsPsiBounded ψ g}))

/-- Universal coarsest-topology characterization of $\tau_\psi(E)$: a topology $t$ on
$\mathcal{P}_\psi(E)$ is finer than or equal to `psiWeakTopology ψ` (`t ≤ psiWeakTopology ψ` in
Mathlib's topological order) if and only if $\mu \mapsto \int f\,d\mu$ is $t$-continuous for every
$f \in B_\psi(E)$. -/
theorem le_psiWeakTopology_iff {ψ : E → ℝ} {t : TopologicalSpace (ProbPsi ψ)} :
    t ≤ psiWeakTopology ψ ↔
      ∀ f, IsPsiBounded ψ f →
        @Continuous (ProbPsi ψ) ℝ t inferInstance
          (fun μ : ProbPsi ψ ↦ ∫ x, f x ∂(μ.1 : Measure E)) := by
  rw [psiWeakTopology_def, le_iInf_iff]
  exact ⟨fun h f hf ↦ continuous_iff_le_induced.mpr (h ⟨f, hf⟩),
    fun h ⟨f, hf⟩ ↦ continuous_iff_le_induced.mp (h f hf)⟩

/-- `psiWeakTopology ψ` is the greatest element (hence the weakest/coarsest topology) in the set of
topologies on $\mathcal{P}_\psi(E)$ making $\mu \mapsto \int f\,d\mu$ continuous for all
$f \in B_\psi(E)$. -/
theorem isGreatest_psiWeakTopology (ψ : E → ℝ) :
    IsGreatest
      {t : TopologicalSpace (ProbPsi ψ) |
        ∀ f, IsPsiBounded ψ f →
          @Continuous (ProbPsi ψ) ℝ t inferInstance
            (fun μ : ProbPsi ψ ↦ ∫ x, f x ∂(μ.1 : Measure E))}
      (psiWeakTopology ψ) :=
  ⟨fun _ hf ↦ continuous_integral_psiWeakTopology hf, fun _ ht ↦ le_psiWeakTopology_iff.mpr ht⟩

end WeightedProbabilityMeasures

section AdmissibleControlsAndControlMeasures

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Admissible control predicate $\alpha \in \mathbb{A}$: $\alpha$ is strongly progressively
measurable with respect to $\mathcal{F}$ and takes values everywhere in the control set
$A \subseteq \mathbb{R}$. -/
def IsAdmissibleControl (ℱ : Filtration ℝ≥0 mΩ) (A : Set ℝ) (α : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyProgressive ℱ α ∧ ∀ t ω, α t ω ∈ A

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (ℱ : Filtration ℝ≥0 mΩ) (A : Set ℝ) (α : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleControl ℱ A α = (IsStronglyProgressive ℱ α ∧ ∀ t ω, α t ω ∈ A) := rfl

/-- Definitional equivalence for `Papers.«arxiv-2603.17539».IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ} {α : ℝ≥0 → Ω → ℝ} :
    IsAdmissibleControl ℱ A α ↔ IsStronglyProgressive ℱ α ∧ ∀ t ω, α t ω ∈ A := Iff.rfl

/-- Constant control equal to $a \in A$ belongs to the admissible class $\mathbb{A}$. -/
theorem IsAdmissibleControl.const {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ} {a : ℝ} (ha : a ∈ A) :
    IsAdmissibleControl ℱ A (fun _ _ ↦ a) :=
  ⟨isStronglyProgressive_const ℱ a, fun _ _ ↦ ha⟩

/-- When the control set $A \subseteq \mathbb{R}$ is bounded, every admissible control
$\alpha \in \mathbb{A}$ is uniformly bounded in absolute value across time and sample paths. -/
theorem IsAdmissibleControl.exists_abs_le_of_isBounded {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ}
    {α : ℝ≥0 → Ω → ℝ} (hα : IsAdmissibleControl ℱ A α) (hA : Bornology.IsBounded A) :
    ∃ C ≥ 0, ∀ t ω, |α t ω| ≤ C := by
  obtain ⟨C, hC0, hCA⟩ := exists_nonneg_abs_le_of_isBounded hA
  exact ⟨C, hC0, fun t ω ↦ hCA (α t ω) (hα.2 t ω)⟩

/-- When $A \subseteq \mathbb{R}$ is bounded, every admissible control $\alpha \in \mathbb{A}$ is
pathwise Lebesgue integrable on $(0, T]$ with respect to `nnvolume` for every $T \ge 0$ and
$\omega \in \Omega$. -/
theorem IsAdmissibleControl.integrableOn_Ioc {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ}
    {α : ℝ≥0 → Ω → ℝ} (hα : IsAdmissibleControl ℱ A α) (hA : Bornology.IsBounded A)
    (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s ↦ α s ω) (Set.Ioc 0 T) nnvolume := by
  obtain ⟨C, -, hC⟩ := hα.exists_abs_le_of_isBounded hA
  let mT : MeasurableSpace Ω := ℱ T
  have hconst_meas : @Measurable ℝ≥0 Ω inferInstance mT (fun _ ↦ ω) := measurable_const
  have hclamp : Measurable (fun s : ℝ≥0 ↦ (⟨min s T, min_le_right s T⟩ : Set.Iic T)) :=
    (measurable_id.min measurable_const).subtype_mk
  have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦ α (min s T) ω) :=
    (hα.1 T).comp_measurable (hclamp.prodMk hconst_meas)
  have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ α s ω) (nnvolume.restrict (Set.Ioc 0 T)) :=
    hsm.aestronglyMeasurable.congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only
        rw [min_eq_left hs.2]
  exact (integrableOn_const (C := C) (hs := by simp)).mono' haesm
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hC s ω)

/-- Predicate $f \in B(A)$ of bounded measurable real-valued functions on a control subset
$A \subseteq \mathbb{R}$. -/
def IsBoundedMeasurableOn (A : Set ℝ) (f : A → ℝ) : Prop :=
  Measurable f ∧ ∃ C ≥ 0, ∀ a : A, |f a| ≤ C

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».IsBoundedMeasurableOn`. -/
theorem isBoundedMeasurableOn_def (A : Set ℝ) (f : A → ℝ) :
    IsBoundedMeasurableOn A f = (Measurable f ∧ ∃ C ≥ 0, ∀ a : A, |f a| ≤ C) := rfl

/-- Definitional equivalence for `Papers.«arxiv-2603.17539».IsBoundedMeasurableOn`. -/
@[simp, grind =]
theorem isBoundedMeasurableOn_iff {A : Set ℝ} {f : A → ℝ} :
    IsBoundedMeasurableOn A f ↔ Measurable f ∧ ∃ C ≥ 0, ∀ a : A, |f a| ≤ C := Iff.rfl

/-- Every $f \in B(A)$ is Bochner integrable under any control measure $q \in \mathcal{P}(A)$. -/
theorem IsBoundedMeasurableOn.integrable {A : Set ℝ} {f : A → ℝ}
    (hf : IsBoundedMeasurableOn A f) (q : ProbabilityMeasure A) :
    Integrable f (q : Measure A) := by
  obtain ⟨hf_meas, C, -, hC⟩ := hf
  exact (integrable_const C).mono' hf_meas.aestronglyMeasurable
    (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hC a)

/-- Topology $\tau(A)$ on $\mathcal{P}(A)$: the coarsest topology making $q \mapsto \int_A f\,dq$
continuous for every bounded measurable function $f \in B(A)$. -/
@[instance_reducible]
def controlWeakTopology (A : Set ℝ) : TopologicalSpace (ProbabilityMeasure A) :=
  ⨅ f : {f : A → ℝ // IsBoundedMeasurableOn A f},
    TopologicalSpace.induced (fun q : ProbabilityMeasure A ↦ ∫ a, f.1 a ∂(q : Measure A))
      inferInstance

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».controlWeakTopology`. -/
theorem controlWeakTopology_def (A : Set ℝ) :
    controlWeakTopology A =
      ⨅ f : {f : A → ℝ // IsBoundedMeasurableOn A f},
        TopologicalSpace.induced
          (fun q : ProbabilityMeasure A ↦ ∫ a, f.1 a ∂(q : Measure A)) inferInstance := rfl

/-- Integration against any bounded measurable observable $f \in B(A)$ is continuous with respect to
`controlWeakTopology A`. -/
theorem continuous_integral_controlWeakTopology {A : Set ℝ} {f : A → ℝ}
    (hf : IsBoundedMeasurableOn A f) :
    @Continuous (ProbabilityMeasure A) ℝ (controlWeakTopology A) inferInstance
      (fun q : ProbabilityMeasure A ↦ ∫ a, f a ∂(q : Measure A)) :=
  continuous_iff_le_induced.mpr (iInf_le _ (⟨f, hf⟩ : {g : A → ℝ // IsBoundedMeasurableOn A g}))

/-- Universal coarsest-topology characterization of $\tau(A)$: a topology $t$ on $\mathcal{P}(A)$
satisfies `t ≤ controlWeakTopology A` (i.e. $t$ is at least as fine as $\tau(A)$) if and only if
$q \mapsto \int_A f\,dq$ is $t$-continuous for every $f \in B(A)$. -/
theorem controlWeakTopology_le_iff {A : Set ℝ} {t : TopologicalSpace (ProbabilityMeasure A)} :
    t ≤ controlWeakTopology A ↔
      ∀ f, IsBoundedMeasurableOn A f →
        @Continuous (ProbabilityMeasure A) ℝ t inferInstance
          (fun q : ProbabilityMeasure A ↦ ∫ a, f a ∂(q : Measure A)) := by
  rw [controlWeakTopology_def, le_iInf_iff]
  exact ⟨fun h f hf ↦ continuous_iff_le_induced.mpr (h ⟨f, hf⟩),
    fun h ⟨f, hf⟩ ↦ continuous_iff_le_induced.mp (h f hf)⟩

/-- When $A \subseteq \mathbb{R}$ is bounded, the canonical inclusion $A \hookrightarrow \mathbb{R}$
is integrable under every control distribution $q \in \mathcal{P}(A)$. -/
theorem integrable_coe_of_isBounded {A : Set ℝ} (hA : Bornology.IsBounded A)
    (q : ProbabilityMeasure A) :
    Integrable (fun a : A ↦ (a : ℝ)) (q : Measure A) := by
  obtain ⟨C, hC0, hCA⟩ := exists_nonneg_abs_le_of_isBounded hA
  exact IsBoundedMeasurableOn.integrable ⟨measurable_subtype_coe, C, hC0, fun a ↦ hCA a.1 a.2⟩ q

/-- Mean control rate $\int_A \tilde{a}\,dq(\tilde{a})$ under a control measure
$q \in \mathcal{P}(A)$. -/
def controlMean (A : Set ℝ) (q : ProbabilityMeasure A) : ℝ :=
  ∫ a : A, (a : ℝ) ∂(q : Measure A)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».controlMean`. -/
theorem controlMean_def (A : Set ℝ) (q : ProbabilityMeasure A) :
    controlMean A q = ∫ a : A, (a : ℝ) ∂(q : Measure A) := rfl

/-- The mean control rate under a Dirac control measure `diracProba a` equals `(a : ℝ)`. -/
@[simp, grind =]
theorem controlMean_dirac {A : Set ℝ} (a : A) :
    controlMean A (diracProba a) = (a : ℝ) :=
  integral_dirac' (fun x : A ↦ (x : ℝ)) a measurable_subtype_coe.stronglyMeasurable

/-- If $|a| \le C$ for every $a \in A$, then $|\int_A \tilde{a}\,dq(\tilde{a})| \le C$ for every
$q \in \mathcal{P}(A)$. -/
theorem abs_controlMean_le {A : Set ℝ} {C : ℝ} (hA : ∀ a ∈ A, |a| ≤ C)
    (q : ProbabilityMeasure A) :
    |controlMean A q| ≤ C := by
  rw [controlMean_def, ← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le_const (μ := (q : Measure A)) (C := C)
    (.of_forall fun a : A ↦ by rw [Real.norm_eq_abs]; exact hA a.1 a.2)
  simpa only [probReal_univ, mul_one] using hle

/-- When $A \subseteq \mathbb{R}$ is bounded, `controlMean A` is continuous with respect to
`controlWeakTopology A`. -/
theorem continuous_controlMean_of_isBounded {A : Set ℝ} (hA : Bornology.IsBounded A) :
    @Continuous (ProbabilityMeasure A) ℝ (controlWeakTopology A) inferInstance (controlMean A) := by
  obtain ⟨C, hC0, hCA⟩ := exists_nonneg_abs_le_of_isBounded hA
  exact continuous_integral_controlWeakTopology
    ⟨measurable_subtype_coe, C, hC0, fun a ↦ hCA a.1 a.2⟩

end AdmissibleControlsAndControlMeasures

/-! ### 2. Section 2.1 Base Constant-Product AMM Formulas and Trader Dynamics -/

section BaseTraderAndPool

/-- Net fraction $\phi = 1 - \tau$ of tokens retained after paying the constant-product pool swap
fee $\tau$. -/
def ammFeeRetention (τ : ℝ) : ℝ := 1 - τ

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammFeeRetention`. -/
theorem ammFeeRetention_def (τ : ℝ) : ammFeeRetention τ = 1 - τ := rfl

/-- Zero swap fee corresponds to unit fee-retention factor $\phi = 1$. -/
@[simp, grind =]
theorem ammFeeRetention_zero : ammFeeRetention 0 = 1 := by
  simp [ammFeeRetention]

/-- `ammFeeRetention τ` is strictly positive if and only if $\tau < 1$. -/
theorem ammFeeRetention_pos_iff {τ : ℝ} : 0 < ammFeeRetention τ ↔ τ < 1 :=
  sub_pos

/-- Mid-price execution factor $\frac{1 + \phi^2}{2\phi}$ multiplying the pool spot price in the
trader's USDT drift. -/
def ammMidPriceFactor (φ : ℝ) : ℝ := (1 + φ ^ 2) / (2 * φ)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammMidPriceFactor`. -/
theorem ammMidPriceFactor_def (φ : ℝ) : ammMidPriceFactor φ = (1 + φ ^ 2) / (2 * φ) := rfl

/-- At zero fee ($\phi = 1$), the mid-price execution factor equals $1$. -/
@[simp, grind =]
theorem ammMidPriceFactor_one : ammMidPriceFactor 1 = 1 := by
  norm_num [ammMidPriceFactor]

/-- By AM-GM, $\frac{1 + \phi^2}{2\phi} \ge 1$ for every $\phi > 0$. -/
theorem one_le_ammMidPriceFactor {φ : ℝ} (hφ : 0 < φ) : 1 ≤ ammMidPriceFactor φ := by
  rw [ammMidPriceFactor_def, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - φ)]

/-- For any swap fee $\tau < 1$, the associated fee-retention factor $\phi = 1 - \tau$ satisfies
`1 ≤ ammMidPriceFactor (ammFeeRetention τ)`. -/
theorem one_le_ammMidPriceFactor_ammFeeRetention {τ : ℝ} (hτ : τ < 1) :
    1 ≤ ammMidPriceFactor (ammFeeRetention τ) :=
  one_le_ammMidPriceFactor (ammFeeRetention_pos_iff.mpr hτ)

/-- For $\phi > 0$, $\frac{1 + \phi^2}{2\phi} = 1$ holds if and only if $\phi = 1$. -/
theorem ammMidPriceFactor_eq_one_iff {φ : ℝ} (hφ : 0 < φ) :
    ammMidPriceFactor φ = 1 ↔ φ = 1 := by
  rw [ammMidPriceFactor_def, div_eq_iff (by positivity)]
  constructor
  · intro h
    have hsq : (φ - 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    norm_num

/-- Base constant-product pool spot price $P = \frac{k_0}{(X_0 + \phi \Delta X)(X_0 + \Delta X)}$
after a net ETH reserve displacement $\Delta X$ with initial invariant $k_0$ and fee retention
$\phi$. -/
def ammBasePrice (k₀ X₀ φ ΔX : ℝ) : ℝ :=
  k₀ / ((X₀ + φ * ΔX) * (X₀ + ΔX))

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammBasePrice`. -/
theorem ammBasePrice_def (k₀ X₀ φ ΔX : ℝ) :
    ammBasePrice k₀ X₀ φ ΔX = k₀ / ((X₀ + φ * ΔX) * (X₀ + ΔX)) := rfl

/-- At zero net trade ($\Delta X = 0$) and initial invariant $k_0 = X_0 Y_0$ with $X_0 \ne 0$,
`ammBasePrice` recovers the initial reserve ratio $Y_0 / X_0$. -/
@[simp]
theorem ammBasePrice_zero_trade {X₀ Y₀ φ : ℝ} (hX₀ : X₀ ≠ 0) :
    ammBasePrice (X₀ * Y₀) X₀ φ 0 = Y₀ / X₀ := by
  simp only [ammBasePrice, mul_zero, add_zero]
  exact mul_div_mul_left Y₀ X₀ hX₀

/-- Positivity of `ammBasePrice` when the invariant $k_0$ and both post-trade ETH reserve factors
are strictly positive. -/
theorem ammBasePrice_pos {k₀ X₀ φ ΔX : ℝ} (hk₀ : 0 < k₀) (h₁ : 0 < X₀ + φ * ΔX)
    (h₂ : 0 < X₀ + ΔX) :
    0 < ammBasePrice k₀ X₀ φ ΔX :=
  div_pos hk₀ (mul_pos h₁ h₂)

/-- Aggregate base pool ETH reserve trajectory
$X_t = X_0 - \frac{1}{|\iota|}\sum_{i \in \iota} \int_{(0, t]} \alpha_s^i\,ds$. -/
def ammBaseEthReserve {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (α : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammBaseEthReserve`. -/
theorem ammBaseEthReserve_def {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (α : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ammBaseEthReserve X₀ α t ω =
      X₀ - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume := rfl

/-- At time $t = 0$, `ammBaseEthReserve` equals the initial ETH reserve $X_0$. -/
@[simp, grind =]
theorem ammBaseEthReserve_zero {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ammBaseEthReserve X₀ α 0 ω = X₀ := by
  simp [ammBaseEthReserve]

/-- When every trader control $\alpha_i$ is strongly progressively measurable, the aggregate ETH
reserve trajectory `ammBaseEthReserve X₀ α` is strongly progressively measurable. -/
theorem isStronglyProgressive_ammBaseEthReserve {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (X₀ : ℝ) {α : ι → ℝ≥0 → Ω → ℝ}
    (hα : ∀ i, IsStronglyProgressive ℱ (α i)) :
    IsStronglyProgressive ℱ (ammBaseEthReserve X₀ α) := by
  have hsum : IsStronglyProgressive ℱ
      (fun t ω ↦ ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume) :=
    IsStronglyProgressive.finsetSum fun i _ ↦ (hα i).integral_Ioc nnvolume 0
  exact (isStronglyProgressive_const ℱ X₀).sub
    ((isStronglyProgressive_const ℱ (Fintype.card ι : ℝ)⁻¹).mul hsum)

/-- Mark-to-pool total inventory $V = Y + X P$ of a trader holding $Y$ units of USDT and $X$ units
of ETH at pool price $P$. -/
def traderTotalInventory (Y X P : ℝ) : ℝ := Y + X * P

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».traderTotalInventory`. -/
theorem traderTotalInventory_def (Y X P : ℝ) : traderTotalInventory Y X P = Y + X * P := rfl

/-- When ETH holdings vanish ($X = 0$), `traderTotalInventory` reduces to the USDT balance $Y$. -/
@[simp, grind =]
theorem traderTotalInventory_zero_eth (Y P : ℝ) : traderTotalInventory Y 0 P = Y := by
  simp [traderTotalInventory]

/-- Continuous-time stochastic ETH inventory trajectory
$X_t = X_0 + \int_{(0, t]} \alpha_s\,ds + \sigma W_t$ of a base trader. -/
def baseTraderEth {Ω : Type*} (X₀ : Ω → ℝ) (α : ℝ≥0 → Ω → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + (∫ s in Set.Ioc 0 t, α s ω ∂nnvolume) + σ * W t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».baseTraderEth`. -/
theorem baseTraderEth_def {Ω : Type*} (X₀ : Ω → ℝ) (α : ℝ≥0 → Ω → ℝ) (σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    baseTraderEth X₀ α σ W t ω =
      X₀ ω + (∫ s in Set.Ioc 0 t, α s ω ∂nnvolume) + σ * W t ω := rfl

/-- On any path where $W_0(\omega) = 0$, `baseTraderEth` starts at $X_0(\omega)$ at $t = 0$. -/
theorem baseTraderEth_zero_of_zero {Ω : Type*} (X₀ : Ω → ℝ) (α : ℝ≥0 → Ω → ℝ) (σ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW0 : W 0 ω = 0) :
    baseTraderEth X₀ α σ W 0 ω = X₀ ω := by
  simp [baseTraderEth, hW0]

/-- `baseTraderEth` is a genuine one-dimensional continuous Brownian `IsItoProcess` with drift
$\alpha$ and constant diffusion $\sigma$. -/
theorem isItoProcess_baseTraderEth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    {α : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ α)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ α s ω) (Set.Ioc 0 T) nnvolume) (σ : ℝ) :
    IsItoProcess ℱ W P (baseTraderEth X₀ α σ W) α (fun _ _ ↦ σ) :=
  isItoProcess_drift_add_const_mul hW hc hWp hX₀ hα_pred hα_int σ

/-- Specialization of `isItoProcess_baseTraderEth` to an `IsInitialL2` initial condition and a
strongly predictable control valued in a bounded control set $A \subseteq \mathbb{R}$. -/
theorem isItoProcess_baseTraderEth_of_isAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {A : Set ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) {X₀ : Ω → ℝ} (hX₀ : IsInitialL2 ℱ P X₀)
    {α : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ α) (hα_mem : ∀ t ω, α t ω ∈ A)
    (hA : Bornology.IsBounded A) (σ : ℝ) :
    IsItoProcess ℱ W P (baseTraderEth X₀ α σ W) α (fun _ _ ↦ σ) := by
  have hα_adm : IsAdmissibleControl ℱ A α := ⟨hα_pred.isStronglyProgressive, hα_mem⟩
  exact isItoProcess_baseTraderEth hW hc hWp hX₀.stronglyMeasurable_zero hα_pred
    (fun ω T ↦ hα_adm.integrableOn_Ioc hA T ω) σ

/-- Continuous-time USDT inventory trajectory
$Y_t = Y_0 + \int_{(0, t]} \bigl(-\alpha_s \frac{1 + \phi^2}{2\phi} P_s\bigr)\,ds$ of a base trader
executing at the pool mid-price. -/
def baseTraderUsdt {Ω : Type*} (Y₀ : Ω → ℝ) (φ : ℝ) (α price : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y₀ ω + ∫ s in Set.Ioc 0 t, (-α s ω * ammMidPriceFactor φ * price s ω) ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».baseTraderUsdt`. -/
theorem baseTraderUsdt_def {Ω : Type*} (Y₀ : Ω → ℝ) (φ : ℝ) (α price : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    baseTraderUsdt Y₀ φ α price t ω =
      Y₀ ω + ∫ s in Set.Ioc 0 t, (-α s ω * ammMidPriceFactor φ * price s ω) ∂nnvolume := rfl

/-- At time $t = 0$, `baseTraderUsdt` equals the initial USDT inventory $Y_0(\omega)$. -/
@[simp, grind =]
theorem baseTraderUsdt_zero {Ω : Type*} (Y₀ : Ω → ℝ) (φ : ℝ) (α price : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    baseTraderUsdt Y₀ φ α price 0 ω = Y₀ ω := by
  simp [baseTraderUsdt]

/-- `baseTraderUsdt` is a genuine one-dimensional continuous Brownian `IsItoProcess` with drift
$-\alpha_t \frac{1 + \phi^2}{2\phi} P_t$ and zero diffusion. -/
theorem isItoProcess_baseTraderUsdt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (φ : ℝ) {α price : ℝ≥0 → Ω → ℝ}
    (hα_pred : IsStronglyPredictable ℱ α) (hP_pred : IsStronglyPredictable ℱ price)
    (h_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ -α s ω * ammMidPriceFactor φ * price s ω) (Set.Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (baseTraderUsdt Y₀ φ α price)
      (fun t ω ↦ -α t ω * ammMidPriceFactor φ * price t ω) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℝ≥0 → Ω → ℝ := fun t ω ↦ -α t ω * ammMidPriceFactor φ * price t ω
  have hμ_pred : IsStronglyPredictable ℱ μ := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hα_pred.neg.mul stronglyMeasurable_const).mul hP_pred)
  have hY₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ Y₀ ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr hY₀).isStronglyPredictable
  have hint_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) :=
    isStronglyPredictable_integral_Ioc_nnvolume hμ_pred.isStronglyProgressive h_int
  refine ⟨hW, hc, hY₀_pred.add hint_pred,
    .of_forall fun ω ↦ continuous_const.add (continuous_integral_Ioc_nnvolume (h_int ω)),
    hμ_pred, .of_forall h_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  have h0t : hW.localItoIntegral 0 t ω = 0 := h0 t
  simp [baseTraderUsdt, h0t]

/-- Pointwise evaluation of `traderTotalInventory` along `baseTraderUsdt` and `baseTraderEth`. -/
theorem traderTotalInventory_baseTrader {Ω : Type*} (Y₀ X₀ : Ω → ℝ) (φ σ : ℝ)
    (α price W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderTotalInventory (baseTraderUsdt Y₀ φ α price t ω) (baseTraderEth X₀ α σ W t ω)
        (price t ω) =
      baseTraderUsdt Y₀ φ α price t ω + baseTraderEth X₀ α σ W t ω * price t ω := rfl

end BaseTraderAndPool

/-! ### 3. Section 2.2 Liquidity Provider Proportionality Formulas and Three-State Dynamics -/

section LiquidityProvider

/-- LP USDT provision rate $\beta^{LP} = \alpha^{LP} P$ paired with ETH rate $\alpha^{LP}$ at spot
price $P$. -/
def lpUsdtRate (αLP P : ℝ) : ℝ := αLP * P

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpUsdtRate`. -/
theorem lpUsdtRate_def (αLP P : ℝ) : lpUsdtRate αLP P = αLP * P := rfl

/-- Zero ETH provision rate implies zero USDT provision rate. -/
@[simp, grind =]
theorem lpUsdtRate_zero_left (P : ℝ) : lpUsdtRate 0 P = 0 := by
  simp [lpUsdtRate]

/-- For $\alpha^{LP} \ne 0$, the ratio $\beta^{LP} / \alpha^{LP}$ equals the pool spot price $P$. -/
theorem lpUsdtRate_div_eq {αLP P : ℝ} (hα : αLP ≠ 0) :
    lpUsdtRate αLP P / αLP = P :=
  mul_div_cancel_left₀ P hα

/-- Adding $(\alpha^{LP}, \beta^{LP})$ with $\beta^{LP} = \alpha^{LP} P$ to pool reserves $(X, Y)$
with spot price $P = Y / X$ preserves the internal pool price:
$\frac{Y + \beta^{LP}}{X + \alpha^{LP}} = P$. -/
theorem lp_add_preserves_spot_price {X Y P αLP : ℝ} (hX : X ≠ 0) (hXα : X + αLP ≠ 0)
    (hP : P = Y / X) :
    (Y + lpUsdtRate αLP P) / (X + αLP) = P := by
  have hY : Y = P * X := by
    rw [hP]
    exact (div_mul_cancel₀ Y hX).symm
  rw [lpUsdtRate_def, hY, show P * X + αLP * P = P * (X + αLP) by ring]
  exact mul_div_cancel_right₀ P hXα

/-- Unsigned pool-share rate identity $\frac{\alpha^{LP}}{X} = \frac{\beta^{LP}}{Y}$ when
$P = Y / X$ and $X, Y \ne 0$. -/
theorem lp_unsigned_share_eq {X Y P αLP : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hP : P = Y / X) :
    αLP / X = lpUsdtRate αLP P / Y := by
  rw [lpUsdtRate_def, hP, div_eq_div_iff hX hY]
  calc
    αLP * Y = αLP * (Y / X * X) := by rw [div_mul_cancel₀ Y hX]
    _ = αLP * (Y / X) * X := (mul_assoc αLP (Y / X) X).symm

/-- Signed LP pool-share rate $\gamma^{LP} = -\frac{\alpha^{LP}}{X}$: when the LP's personal ETH
inventory increases ($\alpha^{LP} > 0$), their pool share decreases ($\gamma^{LP} < 0$), and
conversely. -/
def lpShareRate (αLP X : ℝ) : ℝ := -αLP / X

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpShareRate`. -/
theorem lpShareRate_def (αLP X : ℝ) : lpShareRate αLP X = -αLP / X := rfl

/-- Zero ETH inventory rate gives zero pool-share rate. -/
@[simp, grind =]
theorem lpShareRate_zero_left (X : ℝ) : lpShareRate 0 X = 0 := by
  simp [lpShareRate]

/-- For $X > 0$, the LP's pool-share rate is negative ($\gamma^{LP} < 0$) if and only if their
personal ETH inventory rate is positive ($\alpha^{LP} > 0$). -/
theorem lpShareRate_neg_iff {αLP X : ℝ} (hX : 0 < X) :
    lpShareRate αLP X < 0 ↔ 0 < αLP := by
  rw [lpShareRate_def, div_lt_iff₀ hX, zero_mul, neg_lt_zero]

/-- For $X > 0$, the LP's pool-share rate is positive ($\gamma^{LP} > 0$) if and only if their
personal ETH inventory rate is negative ($\alpha^{LP} < 0$). -/
theorem lpShareRate_pos_iff {αLP X : ℝ} (hX : 0 < X) :
    0 < lpShareRate αLP X ↔ αLP < 0 := by
  rw [lpShareRate_def, lt_div_iff₀ hX, zero_mul, Left.neg_pos_iff]

/-- Total constant-product pool value $V^P = 2\sqrt{k P}$ in USDT units at invariant $k$ and spot
price $P$. -/
def ammPoolValueUsdt (k P : ℝ) : ℝ := 2 * Real.sqrt (k * P)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammPoolValueUsdt`. -/
theorem ammPoolValueUsdt_def (k P : ℝ) : ammPoolValueUsdt k P = 2 * Real.sqrt (k * P) := rfl

/-- When $k = X Y$ and $P = Y / X$ with $X > 0$ and $Y \ge 0$, the pool value in USDT equals
$2 Y$. -/
theorem ammPoolValueUsdt_eq_two_mul {X Y k P : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hk : k = X * Y)
    (hP : P = Y / X) :
    ammPoolValueUsdt k P = 2 * Y := by
  have hkP : k * P = Y ^ 2 := by
    rw [hk, hP]
    have hXne : X ≠ 0 := hX.ne'
    field_simp
  rw [ammPoolValueUsdt_def, hkP, Real.sqrt_sq hY]

/-- Under $k = X Y$ and $P = Y / X$ with $X > 0$ and $Y \ge 0$, the LP share-value drift
$\gamma^{LP} V^P$ simplifies to $-2 \alpha^{LP} P$. -/
theorem lpShareRate_mul_ammPoolValueUsdt {αLP X Y k P : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
    (hk : k = X * Y) (hP : P = Y / X) :
    lpShareRate αLP X * ammPoolValueUsdt k P = -2 * αLP * P := by
  rw [ammPoolValueUsdt_eq_two_mul hX hY hk hP, lpShareRate_def, hP]
  have hXne : X ≠ 0 := hX.ne'
  field_simp

/-- LP total inventory $V^{LP} = X^{LP} P + Y^{LP} + Z^{LP}$ combining personal ETH holdings
valued at $P$, personal USDT holdings, and pool-share value in USDT. -/
def lpTotalInventory (XLP P YLP ZLP : ℝ) : ℝ := XLP * P + YLP + ZLP

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpTotalInventory`. -/
theorem lpTotalInventory_def (XLP P YLP ZLP : ℝ) :
    lpTotalInventory XLP P YLP ZLP = XLP * P + YLP + ZLP := rfl

/-- Self-financing cancellation of the LP's instantaneous control drifts across ETH valued at $P$,
USDT holdings, and pool share: $\alpha^{LP} P + \beta^{LP} + (-2 \alpha^{LP} P) = 0$. -/
theorem lp_selfFinancing_drift_cancel (αLP P : ℝ) :
    αLP * P + lpUsdtRate αLP P + (-2 * αLP * P) = 0 := by
  rw [lpUsdtRate_def]
  ring

/-- Continuous-time LP ETH holdings process
$X_t^{LP} = X_0^{LP} + \int_{(0, t]} \alpha_s^{LP}\,ds + \sigma^{X, LP} W_t^{(0)}$. -/
def lpEthProcess {Ω : Type*} (X₀ : Ω → ℝ) (αLP : ℝ≥0 → Ω → ℝ) (σX : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + (∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume) + σX * W 0 t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpEthProcess`. -/
theorem lpEthProcess_def {Ω : Type*} (X₀ : Ω → ℝ) (αLP : ℝ≥0 → Ω → ℝ) (σX : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpEthProcess X₀ αLP σX W t ω =
      X₀ ω + (∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume) + σX * W 0 t ω := rfl

/-- Continuous-time LP USDT holdings process
$Y_t^{LP} = Y_0^{LP} + \int_{(0, t]} \alpha_s^{LP} P_s\,ds + \sigma^{Y, LP} W_t^{(1)}$. -/
def lpUsdtProcess {Ω : Type*} (Y₀ : Ω → ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (σY : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y₀ ω + (∫ s in Set.Ioc 0 t, lpUsdtRate (αLP s ω) (price s ω) ∂nnvolume) + σY * W 1 t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpUsdtProcess`. -/
theorem lpUsdtProcess_def {Ω : Type*} (Y₀ : Ω → ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (σY : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpUsdtProcess Y₀ αLP price σY W t ω =
      Y₀ ω + (∫ s in Set.Ioc 0 t, lpUsdtRate (αLP s ω) (price s ω) ∂nnvolume) + σY * W 1 t ω := rfl

/-- Continuous-time LP pool-share value process
$Z_t^{LP} = Z_0^{LP} + \int_{(0, t]} (-2\alpha_s^{LP} P_s)\,ds + \sigma^{Z, LP} W_t^{(2)}$. -/
def lpShareProcess {Ω : Type*} (Z₀ : Ω → ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (σZ : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Z₀ ω + (∫ s in Set.Ioc 0 t, (-2 * αLP s ω * price s ω) ∂nnvolume) + σZ * W 2 t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpShareProcess`. -/
theorem lpShareProcess_def {Ω : Type*} (Z₀ : Ω → ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (σZ : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpShareProcess Z₀ αLP price σZ W t ω =
      Z₀ ω + (∫ s in Set.Ioc 0 t, (-2 * αLP s ω * price s ω) ∂nnvolume) + σZ * W 2 t ω := rfl

/-- Pathwise equivalence between the reduced share drift $-2\alpha_s^{LP} P_s$ in `lpShareProcess`
and $\gamma_s^{LP} V_s^P$ whenever the pool reserves satisfy $X_s > 0$, $Y_s \ge 0$,
$k_s = X_s Y_s$, and $P_s = Y_s / X_s$. -/
theorem lpShareProcess_eq_of_pool_reserves {Ω : Type*} (Z₀ : Ω → ℝ)
    (αLP price X Y k : ℝ≥0 → Ω → ℝ) (σZ : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hX : ∀ s ∈ Set.Ioc 0 t, 0 < X s ω) (hY : ∀ s ∈ Set.Ioc 0 t, 0 ≤ Y s ω)
    (hk : ∀ s ∈ Set.Ioc 0 t, k s ω = X s ω * Y s ω)
    (hP : ∀ s ∈ Set.Ioc 0 t, price s ω = Y s ω / X s ω) :
    lpShareProcess Z₀ αLP price σZ W t ω =
      Z₀ ω +
        (∫ s in Set.Ioc 0 t,
          lpShareRate (αLP s ω) (X s ω) * ammPoolValueUsdt (k s ω) (price s ω) ∂nnvolume) +
        σZ * W 2 t ω := by
  rw [lpShareProcess_def]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    (lpShareRate_mul_ammPoolValueUsdt (hX s hs) (hY s hs) (hk s hs) (hP s hs)).symm

/-- Pointwise evaluation of `lpTotalInventory` along `lpEthProcess`, `lpUsdtProcess`, and
`lpShareProcess`. -/
theorem lpTotalInventory_lpProcesses {Ω : Type*} (X₀ Y₀ Z₀ : Ω → ℝ)
    (αLP price : ℝ≥0 → Ω → ℝ) (σX σY σZ : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpTotalInventory (lpEthProcess X₀ αLP σX W t ω) (price t ω)
        (lpUsdtProcess Y₀ αLP price σY W t ω) (lpShareProcess Z₀ αLP price σZ W t ω) =
      lpEthProcess X₀ αLP σX W t ω * price t ω +
        lpUsdtProcess Y₀ αLP price σY W t ω +
        lpShareProcess Z₀ αLP price σZ W t ω := rfl

/-- `lpEthProcess` is an `IsItoProcess` relative to coordinate `W 0` of a three-dimensional
`IsFilteredIndepPreBrownian` motion. -/
theorem isItoProcess_lpEthProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W 0 t ω))
    (hWp : IsStronglyPredictable ℱ (W 0)) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    {αLP : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume) (σX : ℝ) :
    IsItoProcess ℱ (W 0) P (lpEthProcess X₀ αLP σX W) αLP (fun _ _ ↦ σX) :=
  isItoProcess_drift_add_const_mul (hW.coord_isFilteredPreBrownianReal 0) hc hWp hX₀ hα_pred
    hα_int σX

/-- `lpUsdtProcess` is an `IsItoProcess` relative to coordinate `W 1` of a three-dimensional
`IsFilteredIndepPreBrownian` motion. -/
theorem isItoProcess_lpUsdtProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W 1 t ω))
    (hWp : IsStronglyPredictable ℱ (W 1)) {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    {αLP price : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hP_pred : IsStronglyPredictable ℱ price)
    (h_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ lpUsdtRate (αLP s ω) (price s ω)) (Set.Ioc 0 T) nnvolume)
    (σY : ℝ) :
    IsItoProcess ℱ (W 1) P (lpUsdtProcess Y₀ αLP price σY W)
      (fun t ω ↦ lpUsdtRate (αLP t ω) (price t ω)) (fun _ _ ↦ σY) := by
  have hβ_pred : IsStronglyPredictable ℱ (fun t ω ↦ lpUsdtRate (αLP t ω) (price t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hα_pred.mul hP_pred
  exact isItoProcess_drift_add_const_mul (hW.coord_isFilteredPreBrownianReal 1) hc hWp hY₀
    hβ_pred h_int σY

/-- `lpShareProcess` is an `IsItoProcess` relative to coordinate `W 2` of a three-dimensional
`IsFilteredIndepPreBrownian` motion. -/
theorem isItoProcess_lpShareProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W 2 t ω))
    (hWp : IsStronglyPredictable ℱ (W 2)) {Z₀ : Ω → ℝ} (hZ₀ : StronglyMeasurable[ℱ 0] Z₀)
    {αLP price : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hP_pred : IsStronglyPredictable ℱ price)
    (h_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ -2 * αLP s ω * price s ω) (Set.Ioc 0 T) nnvolume)
    (σZ : ℝ) :
    IsItoProcess ℱ (W 2) P (lpShareProcess Z₀ αLP price σZ W)
      (fun t ω ↦ -2 * αLP t ω * price t ω) (fun _ _ ↦ σZ) := by
  have hγ_pred : IsStronglyPredictable ℱ (fun t ω ↦ -2 * αLP t ω * price t ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (stronglyMeasurable_const.mul hα_pred).mul hP_pred
  exact isItoProcess_drift_add_const_mul (hW.coord_isFilteredPreBrownianReal 2) hc hWp hZ₀
    hγ_pred h_int σZ

/-- Joint `IsItoProcess` verification for all three LP state trajectories
`(lpEthProcess, lpUsdtProcess, lpShareProcess)` driven by a three-dimensional
`IsFilteredIndepPreBrownian` motion. -/
theorem isItoProcess_lpProcesses {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hWp : ∀ i : Fin 3, IsStronglyPredictable ℱ (W i))
    {X₀ Y₀ Z₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hZ₀ : StronglyMeasurable[ℱ 0] Z₀)
    {αLP price : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hP_pred : IsStronglyPredictable ℱ price)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume)
    (hαP_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ lpUsdtRate (αLP s ω) (price s ω)) (Set.Ioc 0 T) nnvolume)
    (σX σY σZ : ℝ) :
    IsItoProcess ℱ (W 0) P (lpEthProcess X₀ αLP σX W) αLP (fun _ _ ↦ σX) ∧
      IsItoProcess ℱ (W 1) P (lpUsdtProcess Y₀ αLP price σY W)
        (fun t ω ↦ lpUsdtRate (αLP t ω) (price t ω)) (fun _ _ ↦ σY) ∧
      IsItoProcess ℱ (W 2) P (lpShareProcess Z₀ αLP price σZ W)
        (fun t ω ↦ -2 * αLP t ω * price t ω) (fun _ _ ↦ σZ) := by
  have h2_int (ω : Ω) (T : ℝ≥0) :
      IntegrableOn (fun s ↦ -2 * αLP s ω * price s ω) (Set.Ioc 0 T) nnvolume := by
    have heq : (fun s ↦ -2 * αLP s ω * price s ω) =
        fun s ↦ (-2 : ℝ) * lpUsdtRate (αLP s ω) (price s ω) := by
      ext s
      rw [lpUsdtRate_def]
      ring
    rw [heq]
    exact (hαP_int ω T).const_mul (-2)
  exact ⟨isItoProcess_lpEthProcess hW (hc 0) (hWp 0) hX₀ hα_pred hα_int σX,
    isItoProcess_lpUsdtProcess hW (hc 1) (hWp 1) hY₀ hα_pred hP_pred hαP_int σY,
    isItoProcess_lpShareProcess hW (hc 2) (hWp 2) hZ₀ hα_pred hP_pred h2_int σZ⟩

/-- On canonical finite-dimensional product Wiener space `MultiWienerSpace κ`, the coordinate
Brownian motions satisfy `IsFilteredIndepPreBrownian` relative to `multiWienerFiltration κ` under
`multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWienerCoord {κ : Type*} [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) multiWienerCoord
      (multiWienerMeasure κ) := by
  refine ⟨inferInstance,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  have hcomap : MeasurableSpace.comap
      (fun ω (k : κ) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance := by
    change MeasurableSpace.comap _ MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun k ↦ by
      rw [MeasurableSpace.comap_comp]
      rfl
  rw [hcomap]
  exact indep_iSup_comap_sub_multiWienerFiltration hst

/-- Every coordinate Brownian motion `multiWienerCoord k` on `MultiWienerSpace κ` is strongly
predictable with respect to `multiWienerFiltration κ`. -/
theorem isStronglyPredictable_multiWienerCoord {κ : Type*} (k : κ) :
    IsStronglyPredictable (multiWienerFiltration κ) (multiWienerCoord k) :=
  (adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
    (continuous_multiWienerCoord k)

/-- Concrete non-degenerate realization on `MultiWienerSpace (Fin 3)` of the three-state LP
dynamics with `IsFilteredIndepPreBrownian`, `IsInitialL2` initial inventories, bounded admissible
LP control, strictly positive price, and nonzero diffusion coefficients. -/
theorem exists_isItoProcess_lpProcesses_multiWienerSpace
    (x₀ y₀ z₀ α₀ P₀ σX σY σZ : ℝ) (hα₀ : α₀ ∈ Set.Icc (-1 : ℝ) 1) (hP₀ : 0 < P₀)
    (hσX : σX ≠ 0) (hσY : σY ≠ 0) (hσZ : σZ ≠ 0) :
    let Ω := MultiWienerSpace (Fin 3)
    let ℱ := multiWienerFiltration (Fin 3)
    let P := multiWienerMeasure (Fin 3)
    let W : Fin 3 → ℝ≥0 → Ω → ℝ := multiWienerCoord
    let X₀ : Ω → ℝ := fun _ ↦ x₀
    let Y₀ : Ω → ℝ := fun _ ↦ y₀
    let Z₀ : Ω → ℝ := fun _ ↦ z₀
    let αLP : ℝ≥0 → Ω → ℝ := fun _ _ ↦ α₀
    let price : ℝ≥0 → Ω → ℝ := fun _ _ ↦ P₀
    Nontrivial Ω ∧
      IsFilteredIndepPreBrownian ℱ W P ∧
      IsInitialL2 ℱ P X₀ ∧ IsInitialL2 ℱ P Y₀ ∧ IsInitialL2 ℱ P Z₀ ∧
      IsAdmissibleControl ℱ (Set.Icc (-1 : ℝ) 1) αLP ∧
      (∀ t ω, 0 < price t ω) ∧
      σX * σY * σZ ≠ 0 ∧
      IsItoProcess ℱ (W 0) P (lpEthProcess X₀ αLP σX W) αLP (fun _ _ ↦ σX) ∧
      IsItoProcess ℱ (W 1) P (lpUsdtProcess Y₀ αLP price σY W)
        (fun t ω ↦ lpUsdtRate (αLP t ω) (price t ω)) (fun _ _ ↦ σY) ∧
      IsItoProcess ℱ (W 2) P (lpShareProcess Z₀ αLP price σZ W)
        (fun t ω ↦ -2 * αLP t ω * price t ω) (fun _ _ ↦ σZ) := by
  dsimp only
  have hnt : Nontrivial (MultiWienerSpace (Fin 3)) :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
      have h01 := congrArg (fun ω : MultiWienerSpace (Fin 3) ↦ ω 0 0 0) h
      norm_num at h01⟩
  have hW := isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 3)
  have hX₀ : IsInitialL2 (multiWienerFiltration (Fin 3)) (multiWienerMeasure (Fin 3))
      (fun _ ↦ x₀) := IsInitialL2.const x₀
  have hY₀ : IsInitialL2 (multiWienerFiltration (Fin 3)) (multiWienerMeasure (Fin 3))
      (fun _ ↦ y₀) := IsInitialL2.const y₀
  have hZ₀ : IsInitialL2 (multiWienerFiltration (Fin 3)) (multiWienerMeasure (Fin 3))
      (fun _ ↦ z₀) := IsInitialL2.const z₀
  have hα_adm : IsAdmissibleControl (multiWienerFiltration (Fin 3)) (Set.Icc (-1 : ℝ) 1)
      (fun _ _ ↦ α₀) := IsAdmissibleControl.const hα₀
  have hα_pred : IsStronglyPredictable (multiWienerFiltration (Fin 3)) (fun _ _ ↦ α₀) :=
    stronglyMeasurable_const
  have hP_pred : IsStronglyPredictable (multiWienerFiltration (Fin 3)) (fun _ _ ↦ P₀) :=
    stronglyMeasurable_const
  have hito := isItoProcess_lpProcesses hW
    (fun i ↦ .of_forall (continuous_multiWienerCoord i))
    isStronglyPredictable_multiWienerCoord
    hX₀.stronglyMeasurable_zero hY₀.stronglyMeasurable_zero hZ₀.stronglyMeasurable_zero
    hα_pred hP_pred
    (fun _ _ ↦ integrableOn_const (hs := by simp))
    (fun _ _ ↦ integrableOn_const (hs := by simp)) σX σY σZ
  exact ⟨hnt, hW, hX₀, hY₀, hZ₀, hα_adm, fun _ _ ↦ hP₀,
    mul_ne_zero (mul_ne_zero hσX hσY) hσZ, hito.1, hito.2.1, hito.2.2⟩

end LiquidityProvider

end Papers.arxiv_2603_17539
