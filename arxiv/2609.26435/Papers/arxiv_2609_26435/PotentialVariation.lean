module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.SameDerivative
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment

/-!
# Uniqueness and Dual Attainment of Quadratic Kantorovich Potentials

Formalizes the quadratic Kantorovich dual attainment and uniqueness results used in Section 3.5
of `arXiv:2609.26435v1`:

1. Quadratic `c`-transforms `cTransformOn Kν ψ` on all of `E`, their continuity, local Lipschitz
   bounds on closed balls, and dual attainment (`exists_cTransformOn_dualMax`).
2. Uniqueness of quadratic Kantorovich potentials up to an additive constant on the closure of a
   bounded open convex domain carrying strictly positive Lebesgue density
   (`kantorovichPotential_unique_continuous_on_support`,
   `kantorovichPotential_unique_on_support`, Santambrogio Proposition 7.18).

## Main declarations

- `Papers.arxiv_2609_26435.cTransformOn`,
  `Papers.arxiv_2609_26435.continuous_cTransformOn`,
  `Papers.arxiv_2609_26435.cTransformOn_add_le`,
  `Papers.arxiv_2609_26435.cTransformOn_sub_le_on_ball`,
  `Papers.arxiv_2609_26435.exists_cTransformOn_dualMax`: quadratic `c`-transform API and
  existence of dual maximizers for compactly supported probability measures.
- `Papers.arxiv_2609_26435.kantorovichPotential_unique_continuous_on_support`,
  `Papers.arxiv_2609_26435.kantorovichPotential_unique_on_support`: uniqueness of quadratic
  Kantorovich potentials up to additive constants on the connected support `closure Ω` and
  `μ`-almost everywhere (Santambrogio Proposition 7.18).

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`, Section 3.5, lines 377–392,
  citing Santambrogio 2015 Propositions 1.21 and 7.18).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Gradient BoundedContinuousFunction

namespace Papers.arxiv_2609_26435

section CostAndSupport

private def quadCostReal (E : Type*) [NormedAddCommGroup E] (z : E × E) : ℝ :=
  ‖z.1 - z.2‖ ^ 2 / 2

private lemma quadCostReal_nonneg {E : Type*} [NormedAddCommGroup E] (z : E × E) :
    0 ≤ quadCostReal E z := by
  unfold quadCostReal; positivity

private lemma continuous_quadCostReal {E : Type*} [NormedAddCommGroup E] :
    Continuous (quadCostReal E) := by
  unfold quadCostReal; fun_prop

private lemma quadCost_eq_ofReal_quadCostReal {E : Type*} [NormedAddCommGroup E] :
    quadCost E = fun z ↦ ENNReal.ofReal (quadCostReal E z) := by
  ext z; rw [quadCost_apply]; rfl

/-- Local Lipschitz bound for the quadratic cost `(x, y) ↦ ‖x - y‖² / 2` on `closedBall 0 R`. -/
theorem quadCost_real_sub_le_on_ball {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    (hR : 0 ≤ R) {x₁ x₂ y : E} (hx₁ : x₁ ∈ closedBall (0 : E) R)
    (hx₂ : x₂ ∈ closedBall (0 : E) R) (hy : y ∈ closedBall (0 : E) R) :
    |‖x₁ - y‖ ^ 2 / 2 - ‖x₂ - y‖ ^ 2 / 2| ≤ 2 * R * dist x₁ x₂ := by
  rw [mem_closedBall, dist_zero_right] at hx₁ hx₂ hy
  have h1 : ‖x₁ - y‖ ≤ 2 * R := by
    calc ‖x₁ - y‖ ≤ ‖x₁‖ + ‖y‖ := norm_sub_le x₁ y
      _ ≤ R + R := add_le_add hx₁ hy
      _ = 2 * R := by ring
  have h2 : ‖x₂ - y‖ ≤ 2 * R := by
    calc ‖x₂ - y‖ ≤ ‖x₂‖ + ‖y‖ := norm_sub_le x₂ y
      _ ≤ R + R := add_le_add hx₂ hy
      _ = 2 * R := by ring
  have hdiff : ‖x₁ - y‖ ^ 2 / 2 - ‖x₂ - y‖ ^ 2 / 2 =
      ((‖x₁ - y‖ + ‖x₂ - y‖) / 2) * (‖x₁ - y‖ - ‖x₂ - y‖) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hnorm : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ dist x₁ x₂ := by
    calc |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖(x₁ - y) - (x₂ - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x₁ - x₂‖ := by congr 1; abel
      _ = dist x₁ x₂ := (dist_eq_norm x₁ x₂).symm
  calc ((‖x₁ - y‖ + ‖x₂ - y‖) / 2) * |‖x₁ - y‖ - ‖x₂ - y‖|
      ≤ (2 * R) * dist x₁ x₂ := mul_le_mul (by linarith) hnorm (abs_nonneg _) (by positivity)

private lemma quadCostReal_sub_le_on_ball {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    (hR : 0 ≤ R) {x₁ x₂ y : E} (hx₁ : x₁ ∈ closedBall (0 : E) R)
    (hx₂ : x₂ ∈ closedBall (0 : E) R) (hy : y ∈ closedBall (0 : E) R) :
    |quadCostReal E (x₁, y) - quadCostReal E (x₂, y)| ≤ 2 * R * dist x₁ x₂ :=
  quadCost_real_sub_le_on_ball hR hx₁ hx₂ hy

/-- Almost-everywhere membership in `S` from `μ Sᶜ = 0`. -/
theorem ae_mem_of_measure_compl_eq_zero {E : Type*} [MeasurableSpace E] {S : Set E}
    {μ : Measure E} (hμS : μ Sᶜ = 0) : ∀ᵐ x ∂μ, x ∈ S :=
  mem_ae_iff.2 hμS

/-- Nonemptiness of `S` when a probability measure `μ` satisfies `μ Sᶜ = 0`. -/
theorem nonempty_of_measure_compl_eq_zero {E : Type*} [MeasurableSpace E] {S : Set E}
    {μ : Measure E} [IsProbabilityMeasure μ] (hS : μ Sᶜ = 0) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  simp only [h, Set.compl_empty, measure_univ, one_ne_zero] at hS

private def restrictSubtype {E : Type*} [MeasurableSpace E] (S : Set E) (μ : Measure E) :
    Measure S :=
  μ.comap Subtype.val

private lemma map_val_restrictSubtype {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} (hS : IsClosed S) {μ : Measure E} (hμS : μ Sᶜ = 0) :
    (restrictSubtype S μ).map Subtype.val = μ := by
  rw [restrictSubtype,
    MeasurableEmbedding.map_comap (MeasurableEmbedding.subtype_coe hS.measurableSet),
    Subtype.range_val, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμS)]

private lemma isProbabilityMeasure_restrictSubtype {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμS : μ Sᶜ = 0) :
    IsProbabilityMeasure (restrictSubtype S μ) := by
  refine ⟨?_⟩
  have h1 : (restrictSubtype S μ) Set.univ = ((restrictSubtype S μ).map Subtype.val) S := by
    rw [Measure.map_apply measurable_subtype_coe hS.measurableSet]
    simp
  rw [h1, map_val_restrictSubtype hS hμS]
  have hu : μ S + μ Sᶜ = μ Set.univ := measure_add_measure_compl hS.measurableSet
  rw [hμS, add_zero, measure_univ] at hu
  exact hu

private lemma integrable_restrictSubtype_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} (hS : IsClosed S) {μ : Measure E} (hμS : μ Sᶜ = 0)
    (φ : E → ℝ) :
    Integrable (fun x : S ↦ φ x.1) (restrictSubtype S μ) ↔ Integrable φ μ := by
  let e := MeasurableEmbedding.subtype_coe hS.measurableSet
  have hmap : (restrictSubtype S μ).map Subtype.val = μ := map_val_restrictSubtype hS hμS
  calc Integrable (fun x : S ↦ φ x.1) (restrictSubtype S μ)
      ↔ Integrable φ ((restrictSubtype S μ).map Subtype.val) := e.integrable_map_iff.symm
    _ ↔ Integrable φ μ := by rw [hmap]

private lemma integral_restrictSubtype {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} (hS : IsClosed S) {μ : Measure E} (hμS : μ Sᶜ = 0)
    {φ : E → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    ∫ x : S, φ x.1 ∂(restrictSubtype S μ) = ∫ x, φ x ∂μ := by
  have hmap : (restrictSubtype S μ).map Subtype.val = μ := map_val_restrictSubtype hS hμS
  have h : ∫ x, φ x ∂((restrictSubtype S μ).map Subtype.val) =
      ∫ x : S, φ x.1 ∂(restrictSubtype S μ) :=
    integral_map measurable_subtype_coe.aemeasurable (by rwa [hmap])
  exact h.symm.trans (by rw [hmap])

end CostAndSupport

section SubtypeTransport

/-- The closure of a bounded subset of a finite-dimensional real inner product space is compact. -/
theorem isCompact_closure_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    IsCompact (closure Ω) := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
    (closure_minimal hR isClosed_closedBall)

/-- Absolute continuity `volume.restrict Ω ≪ μ` from a positive density lower bound on `Ω`. -/
theorem ae_volume_restrict_le_of_rnDeriv_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {μ : Measure E} {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hμ_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ μ.rnDeriv volume x) :
    volume.restrict Ω ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  have hle : (c_lo : ℝ≥0∞) * volume (s ∩ Ω) ≤ μ (s ∩ Ω) := by
    calc (c_lo : ℝ≥0∞) * volume (s ∩ Ω)
        = ∫⁻ _ in s ∩ Ω, (c_lo : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in s ∩ Ω, μ.rnDeriv volume x ∂volume := by
            refine setLIntegral_mono_ae (Measure.measurable_rnDeriv _ _).aemeasurable ?_
            filter_upwards [hμ_lo] with x hx hxmem
            exact hx hxmem.2
      _ ≤ μ (s ∩ Ω) := Measure.setLIntegral_rnDeriv_le _
  have hzero : μ (s ∩ Ω) = 0 := measure_mono_null Set.inter_subset_left hμs
  have hc0 : (c_lo : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc_lo.ne'
  rw [Measure.restrict_apply hs]
  have hmul0 : (c_lo : ℝ≥0∞) * volume (s ∩ Ω) = 0 := le_antisymm (hle.trans_eq hzero) zero_le
  exact (mul_eq_zero.1 hmul0).resolve_left hc0

private lemma measure_pos_of_mem_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {μ : Measure E}
    {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hμ_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ μ.rnDeriv volume x)
    {U : Set E} (hU_open : IsOpen U) {x : E} (hxU : x ∈ U) (hxΩ : x ∈ Ω) :
    0 < μ U := by
  have hac : volume.restrict Ω ≪ μ := ae_volume_restrict_le_of_rnDeriv_ge hc_lo hμ_lo
  have hpos : 0 < volume.restrict Ω U := by
    rw [Measure.restrict_apply hU_open.measurableSet]
    exact (hU_open.inter hΩ_open).measure_pos volume ⟨x, hxU, hxΩ⟩
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  exact hpos.ne' (hac h0)

/-- Two functions continuous on `closure Ω` that agree `μ`-almost everywhere coincide everywhere
on `closure Ω` when `μ` has positive Lebesgue density on the open set `Ω`. -/
theorem eqOn_closure_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {μ : Measure E}
    {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hμ_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ μ.rnDeriv volume x)
    {f g : E → ℝ} (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hae : f =ᵐ[μ] g) :
    (closure Ω).EqOn f g := by
  have hΩ_eq : Ω.EqOn f g := by
    intro x hxΩ
    by_contra hne
    have hcont : ContinuousAt (fun y ↦ f y - g y) x :=
      (hf.sub hg).continuousAt (mem_nhds_iff.2 ⟨Ω, subset_closure, hΩ_open, hxΩ⟩)
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hcont (|f x - g x| / 2)
      (by positivity [sub_ne_zero.2 hne])
    have hpos : 0 < μ (Metric.ball x r) :=
      measure_pos_of_mem_open hΩ_open hc_lo hμ_lo Metric.isOpen_ball (mem_ball_self hr) hxΩ
    have hzero : μ (Metric.ball x r) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae)
      have hdist := hball hy
      rw [Real.dist_eq] at hdist
      intro hfg
      have hhalf : |f x - g x| < |f x - g x| / 2 := by
        simpa [hfg, abs_sub_comm] using hdist
      linarith [abs_nonneg (f x - g x)]
    exact hpos.ne' hzero
  have hclosed : IsClosed {y ∈ closure Ω | f y = g y} := by
    have hpre : IsClosed {y ∈ closure Ω | f y - g y = 0} :=
      (hf.sub hg).preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton (x := (0 : ℝ)))
    simpa only [sub_eq_zero] using hpre
  have hsub : closure Ω ⊆ {y ∈ closure Ω | f y = g y} :=
    closure_minimal (fun y hy ↦ ⟨subset_closure hy, hΩ_eq hy⟩) hclosed
  exact fun y hy ↦ (hsub hy).2

private lemma transportCost_restrictSubtype {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S₁ S₂ : Set E} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    {μ ν : Measure E}
    (hμ : μ S₁ᶜ = 0) (hν : ν S₂ᶜ = 0) :
    TauCeti.transportCost (fun z : S₁ × S₂ ↦ quadCost E (z.1.1, z.2.1))
      (restrictSubtype S₁ μ) (restrictSubtype S₂ ν) =
      TauCeti.transportCost (quadCost E) μ ν := by
  let e₁ := MeasurableEmbedding.subtype_coe hS₁.measurableSet
  let e₂ := MeasurableEmbedding.subtype_coe hS₂.measurableSet
  let e : S₁ × S₂ → E × E := Prod.map Subtype.val Subtype.val
  have he : MeasurableEmbedding e := e₁.prodMap e₂
  have he_map₁ : (restrictSubtype S₁ μ).map Subtype.val = μ := map_val_restrictSubtype hS₁ hμ
  have he_map₂ : (restrictSubtype S₂ ν).map Subtype.val = ν := map_val_restrictSubtype hS₂ hν
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    let π_S : Measure (S₁ × S₂) := π.comap e
    have hπ_ae : ∀ᵐ z ∂π, z ∈ S₁ ×ˢ S₂ := by
      have h1 : ∀ᵐ z ∂π, z.1 ∈ S₁ := by
        rw [← hπ.fst_eq] at hμ
        exact ae_of_ae_map measurable_fst.aemeasurable (mem_ae_iff.2 hμ)
      have h2 : ∀ᵐ z ∂π, z.2 ∈ S₂ := by
        rw [← hπ.snd_eq] at hν
        exact ae_of_ae_map measurable_snd.aemeasurable (mem_ae_iff.2 hν)
      filter_upwards [h1, h2] with z hz₁ hz₂ using ⟨hz₁, hz₂⟩
    have hπS_map : π_S.map e = π := by
      rw [MeasurableEmbedding.map_comap he, Set.range_prodMap, Subtype.range_val, Subtype.range_val,
        Measure.restrict_eq_self_of_ae_mem hπ_ae]
    have hcoup : TauCeti.IsCoupling π_S (restrictSubtype S₁ μ) (restrictSubtype S₂ ν) := by
      refine ⟨e₁.map_injective ?_, e₂.map_injective ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_subtype_coe measurable_fst]
        have hcomp : Subtype.val ∘ Prod.fst = Prod.fst ∘ e := rfl
        rw [hcomp, ← Measure.map_map measurable_fst he.measurable, hπS_map, he_map₁]
        exact hπ.fst_eq
      · rw [Measure.snd, Measure.map_map measurable_subtype_coe measurable_snd]
        have hcomp : Subtype.val ∘ Prod.snd = Prod.snd ∘ e := rfl
        rw [hcomp, ← Measure.map_map measurable_snd he.measurable, hπS_map, he_map₂]
        exact hπ.snd_eq
    have hlint : ∫⁻ z : S₁ × S₂, quadCost E (z.1.1, z.2.1) ∂π_S = ∫⁻ z, quadCost E z ∂π := by
      rw [← hπS_map, lintegral_map (measurable_quadCost E) he.measurable]
      rfl
    rw [← hlint]
    exact TauCeti.transportCost_le_lintegral hcoup _
  · refine TauCeti.le_transportCost fun π_S hπS ↦ ?_
    let π : Measure (E × E) := π_S.map e
    have hcoup : TauCeti.IsCoupling π μ ν := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst he.measurable]
        have hcomp : Prod.fst ∘ e = Subtype.val ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map measurable_subtype_coe measurable_fst]
        change (π_S.fst).map Subtype.val = μ
        rw [hπS.fst_eq, he_map₁]
      · rw [Measure.snd, Measure.map_map measurable_snd he.measurable]
        have hcomp : Prod.snd ∘ e = Subtype.val ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_subtype_coe measurable_snd]
        change (π_S.snd).map Subtype.val = ν
        rw [hπS.snd_eq, he_map₂]
    have hlint : ∫⁻ z : E × E, quadCost E z ∂π =
        ∫⁻ z : S₁ × S₂, quadCost E (z.1.1, z.2.1) ∂π_S := by
      rw [lintegral_map (measurable_quadCost E) he.measurable]
      rfl
    rw [← hlint]
    exact TauCeti.transportCost_le_lintegral hcoup _

private lemma transportCost_norm_sub_sq_div_two_ne_top_of_compact {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {K₁ K₂ : Set E}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ K₁ᶜ = 0) (hν : ν K₂ᶜ = 0) :
    TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (hK₁.prod hK₂).bddAbove_image continuous_quadCostReal.continuousOn
  have hbound : ∀ᵐ z ∂(μ.prod ν), quadCost E z ≤ ENNReal.ofReal M := by
    have h1 : ∀ᵐ z ∂(μ.prod ν), z.1 ∈ K₁ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_measure_compl_eq_zero hμ)
    have h2 : ∀ᵐ z ∂(μ.prod ν), z.2 ∈ K₂ :=
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_measure_compl_eq_zero hν)
    filter_upwards [h1, h2] with z hz₁ hz₂
    rw [quadCost_eq_ofReal_quadCostReal]
    exact ENNReal.ofReal_le_ofReal (hM ⟨z, ⟨hz₁, hz₂⟩, rfl⟩)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  calc TauCeti.transportCost (quadCost E) μ ν
      ≤ ∫⁻ z, quadCost E z ∂(μ.prod ν) :=
          TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _
    _ ≤ ∫⁻ _ , ENNReal.ofReal M ∂(μ.prod ν) := lintegral_mono_ae hbound
    _ = ENNReal.ofReal M := by simp

end SubtypeTransport

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma half_norm_sq_sub_iInf_eq_iSup {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' K)) (x : E) :
    ‖x‖ ^ 2 / 2 - ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1) =
      ⨆ y : K, (⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
  have : Nonempty K := hKne.coe_sort
  obtain ⟨M, hM⟩ := hψ_bdd
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hbdd_below : BddBelow (Set.range fun y : K ↦ quadCostReal E (x, y.1) - ψ y.1) := by
    refine ⟨-M, Set.forall_mem_range.2 fun y ↦ ?_⟩
    linarith [quadCostReal_nonneg (x, y.1), hM (Set.mem_image_of_mem ψ y.2)]
  have hbdd_above : BddAbove (Set.range fun y : K ↦ ⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
    refine ⟨‖x‖ * R + M, Set.forall_mem_range.2 fun y ↦ ?_⟩
    have hyR : ‖y.1‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR y.2
    have hcs : ⟪x, y.1⟫ ≤ ‖x‖ * R :=
      (real_inner_le_norm x y.1).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
    have hψy : ψ y.1 ≤ M := hM (Set.mem_image_of_mem ψ y.2)
    have hsq : 0 ≤ ‖y.1‖ ^ 2 / 2 := by positivity
    linarith
  have hid : ∀ y : K, ⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1) =
      ‖x‖ ^ 2 / 2 - (quadCostReal E (x, y.1) - ψ y.1) := fun y ↦ by
    dsimp [quadCostReal]
    rw [norm_sub_sq_real]
    ring
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    have hle := le_ciSup hbdd_above y
    rw [hid y] at hle
    linarith
  · refine ciSup_le fun y ↦ ?_
    rw [hid y]
    exact sub_le_sub_left (ciInf_le hbdd_below y) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_half_norm_sq_sub_iInf {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' K)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2 - ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1)) := by
  have : Nonempty K := hKne.coe_sort
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [half_norm_sq_sub_iInf_eq_iSup hK hKne hψ_bdd,
    half_norm_sq_sub_iInf_eq_iSup hK hKne hψ_bdd,
    half_norm_sq_sub_iInf_eq_iSup hK hKne hψ_bdd]
  refine ciSup_le fun y ↦ ?_
  have hbdd_above : ∀ z : E,
      BddAbove (Set.range fun y : K ↦ ⟪z, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := fun z ↦ by
    obtain ⟨M, hM⟩ := hψ_bdd
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine ⟨‖z‖ * R + M, Set.forall_mem_range.2 fun y' ↦ ?_⟩
    have hyR : ‖y'.1‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR y'.2
    have hcs : ⟪z, y'.1⟫ ≤ ‖z‖ * R :=
      (real_inner_le_norm z y'.1).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
    have hsq : 0 ≤ ‖y'.1‖ ^ 2 / 2 := by positivity
    linarith [hM (Set.mem_image_of_mem ψ y'.2)]
  have h1 := le_ciSup (hbdd_above x₁) y
  have h2 := le_ciSup (hbdd_above x₂) y
  have hlin : ⟪a • x₁ + b • x₂, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1) =
      a * (⟪x₁, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) +
        b * (⟪x₂, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : ‖y.1‖ ^ 2 / 2 - ψ y.1 = (a + b) * (‖y.1‖ ^ 2 / 2 - ψ y.1) := by rw [hab, one_mul]
    linarith
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_iInf_quadCost_sub {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' K)) :
    Continuous fun x : E ↦ ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1) := by
  have : Nonempty K := hKne.coe_sort
  obtain ⟨M, hM⟩ := hψ_bdd
  have hcvx : ConvexOn ℝ Set.univ
      (fun x : E ↦ ‖x‖ ^ 2 / 2 - ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1)) :=
    convexOn_half_norm_sq_sub_iInf hK hKne ⟨M, hM⟩
  have hcont_u : Continuous
      (fun x : E ↦ ‖x‖ ^ 2 / 2 - ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1)) :=
    continuousOn_univ.1 (hcvx.continuousOn_interior.mono (by simp))
  have hnorm : Continuous fun x : E ↦ ‖x‖ ^ 2 / 2 := by fun_prop
  have hsub : (fun x : E ↦ ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1)) =
      fun x ↦ ‖x‖ ^ 2 / 2 - (‖x‖ ^ 2 / 2 - ⨅ y : K, (quadCostReal E (x, y.1) - ψ y.1)) := by
    ext x; ring
  rw [hsub]
  exact hnorm.sub hcont_u

/-- Quadratic `c`-transform `φ(x) = inf_{y ∈ Kν} (‖x - y‖² / 2 - ψ(y))` defined on all of `E`. -/
def cTransformOn (Kν : Set E) (ψ : E → ℝ) (x : E) : ℝ :=
  ⨅ y : Kν, (quadCostReal E (x, y.1) - ψ y.1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional characterization of `cTransformOn`. -/
theorem cTransformOn_def (Kν : Set E) (ψ : E → ℝ) (x : E) :
    cTransformOn Kν ψ x = ⨅ y : Kν, (‖x - y.1‖ ^ 2 / 2 - ψ y.1) := (rfl)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `cTransformOn Kν ψ` on all of `E` when `Kν` is compact, nonempty, and `ψ` is
bounded above on `Kν`. -/
theorem continuous_cTransformOn {Kν : Set E} (hK : IsCompact Kν) (hKne : Kν.Nonempty)
    {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' Kν)) :
    Continuous (cTransformOn Kν ψ) :=
  continuous_iInf_quadCost_sub hK hKne hψ_bdd

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖² / 2` for every `x : E` and `y ∈ Kν`. -/
theorem cTransformOn_add_le {Kν : Set E} {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' Kν))
    (x : E) {y : E} (hy : y ∈ Kν) :
    cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2 := by
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  have hbd : BddBelow (Set.range fun y' : Kν ↦ quadCostReal E (x, y'.1) - ψ y'.1) :=
    ⟨-Mψ, Set.forall_mem_range.2 fun y' ↦ by
      linarith [quadCostReal_nonneg (x, y'.1), hMψ (Set.mem_image_of_mem ψ y'.2)]⟩
  have hle : cTransformOn Kν ψ x ≤ quadCostReal E (x, y) - ψ y := ciInf_le hbd ⟨y, hy⟩
  dsimp [quadCostReal] at hle
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Local Lipschitz bound for `cTransformOn Kν ψ` on `closedBall (0 : E) R` when
`Kν ⊆ closedBall 0 R`. -/
theorem cTransformOn_sub_le_on_ball {Kν : Set E} (hKne : Kν.Nonempty) {ψ : E → ℝ}
    (hψ_bdd : BddAbove (ψ '' Kν)) {R : ℝ} (hR : 0 ≤ R)
    (hKνR : Kν ⊆ closedBall (0 : E) R) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closedBall (0 : E) R) (hx₂ : x₂ ∈ closedBall (0 : E) R) :
    |cTransformOn Kν ψ x₁ - cTransformOn Kν ψ x₂| ≤ 2 * R * dist x₁ x₂ := by
  have : Nonempty Kν := hKne.coe_sort
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  have hbd : ∀ x : E, BddBelow (Set.range fun y : Kν ↦ quadCostReal E (x, y.1) - ψ y.1) := fun x ↦
    ⟨-Mψ, Set.forall_mem_range.2 fun y ↦ by
      linarith [quadCostReal_nonneg (x, y.1), hMψ (Set.mem_image_of_mem ψ y.2)]⟩
  have h12 : cTransformOn Kν ψ x₁ - cTransformOn Kν ψ x₂ ≤ 2 * R * dist x₁ x₂ := by
    dsimp only [cTransformOn]
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun y : Kν ↦ ?_
    have hle := ciInf_le (hbd x₁) y
    have hcost := (abs_le.1 (quadCostReal_sub_le_on_ball hR hx₁ hx₂ (hKνR y.2))).2
    linarith
  have h21 : cTransformOn Kν ψ x₂ - cTransformOn Kν ψ x₁ ≤ 2 * R * dist x₁ x₂ := by
    dsimp only [cTransformOn]
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun y : Kν ↦ ?_
    have hle := ciInf_le (hbd x₂) y
    have hcost := (abs_le.1 (quadCostReal_sub_le_on_ball hR hx₂ hx₁ (hKνR y.2))).2
    rw [dist_comm] at hcost
    linarith
  exact abs_le.2 ⟨by linarith, h12⟩

private lemma ae_eq_cTransform_of_dualMax {Ω Kν : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (hKν : IsCompact Kν) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (closure Ω)ᶜ = 0) (hν_supp : ν Kνᶜ = 0)
    {φ ψ : E → ℝ} (hφ_int : Integrable φ μ) (hψ_int : Integrable ψ ν)
    (hfeas : ∀ x ∈ closure Ω, ∀ y ∈ Kν, φ x + ψ y ≤ ‖x - y‖ ^ 2 / 2)
    (hmax : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal) :
    φ =ᵐ[μ] cTransformOn Kν ψ ∧ BddAbove (ψ '' Kν) := by
  have hKμ : IsCompact (closure Ω) := isCompact_closure_of_isBounded hΩ_bdd
  have hKμ_ne : (closure Ω).Nonempty := nonempty_of_measure_compl_eq_zero hμ_supp
  have hKν_ne : Kν.Nonempty := nonempty_of_measure_compl_eq_zero hν_supp
  have : Nonempty Kν := hKν_ne.coe_sort
  have hfin : TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ :=
    transportCost_norm_sub_sq_div_two_ne_top_of_compact hKμ hKν hμ_supp hν_supp
  obtain ⟨x₀, hx₀⟩ := hKμ_ne
  obtain ⟨M₀, hM₀⟩ := (hKμ.prod hKν).bddAbove_image continuous_quadCostReal.continuousOn
  have hψ_bdd : BddAbove (ψ '' Kν) := by
    refine ⟨M₀ - φ x₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hc : ‖x₀ - y‖ ^ 2 / 2 ≤ M₀ := hM₀ ⟨(x₀, y), ⟨hx₀, hy⟩, rfl⟩
    linarith [hfeas x₀ hx₀ y hy]
  rcases id hψ_bdd with ⟨Mψ, hMψ⟩
  have hmk_bdd_below : ∀ x : E,
      BddBelow (Set.range fun y : Kν ↦ quadCostReal E (x, y.1) - ψ y.1) := fun x ↦
    ⟨-Mψ, Set.forall_mem_range.2 fun y ↦ by
      linarith [quadCostReal_nonneg (x, y.1), hMψ (Set.mem_image_of_mem ψ y.2)]⟩
  have hmk_le : ∀ x : E, ∀ y ∈ Kν, cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2 := fun x y hy ↦ by
    have hle : cTransformOn Kν ψ x ≤ quadCostReal E (x, y) - ψ y :=
      ciInf_le (hmk_bdd_below x) ⟨y, hy⟩
    dsimp [quadCostReal] at hle
    linarith
  have hφ_le_mk : ∀ x ∈ closure Ω, φ x ≤ cTransformOn Kν ψ x := fun x hx ↦
    le_ciInf fun y ↦ by dsimp [quadCostReal]; linarith [hfeas x hx y.1 y.2]
  have hmk_cont : Continuous (cTransformOn Kν ψ) :=
    continuous_iInf_quadCost_sub hKν hKν_ne hψ_bdd
  have hmk_int : Integrable (cTransformOn Kν ψ) μ := by
    have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hKμ
    obtain ⟨C, hC⟩ := hKμ.bddAbove_image hmk_cont.norm.continuousOn
    refine Integrable.of_bound hmk_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_of_measure_compl_eq_zero hμ_supp] with x hx
    exact hC ⟨x, hx, rfl⟩
  have hdual_le : ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν ≤
      (TauCeti.transportCost (quadCost E) μ ν).toReal := by
    have : IsProbabilityMeasure (restrictSubtype (closure Ω) μ) :=
      isProbabilityMeasure_restrictSubtype isClosed_closure hμ_supp
    have : IsProbabilityMeasure (restrictSubtype Kν ν) :=
      isProbabilityMeasure_restrictSubtype hKν.isClosed hν_supp
    have hfeas_S : TauCeti.DualFeasible
        (fun z : closure Ω × Kν ↦ (quadCost E (z.1.1, z.2.1) : EReal))
        (fun x ↦ cTransformOn Kν ψ x.1) (fun y ↦ ψ y.1) := by
      rw [TauCeti.dualFeasible_iff]
      intro x y
      rw [← EReal.coe_add, quadCost_eq_ofReal_quadCostReal, EReal.coe_ennreal_ofReal,
        max_eq_left (quadCostReal_nonneg (x.1, y.1)), EReal.coe_le_coe_iff]
      exact hmk_le x.1 y.1 y.2
    have hwd := hfeas_S.kantorovichDualValue_le_toReal_transportCost
      (by
        rw [transportCost_restrictSubtype isClosed_closure hKν.isClosed hμ_supp hν_supp]
        exact hfin)
      ((integrable_restrictSubtype_iff isClosed_closure hμ_supp (cTransformOn Kν ψ)).2 hmk_int)
      ((integrable_restrictSubtype_iff hKν.isClosed hν_supp ψ).2 hψ_int)
    rw [transportCost_restrictSubtype isClosed_closure hKν.isClosed hμ_supp hν_supp,
      TauCeti.kantorovichDualValue_def,
      integral_restrictSubtype isClosed_closure hμ_supp hmk_int.aestronglyMeasurable,
      integral_restrictSubtype hKν.isClosed hν_supp hψ_int.aestronglyMeasurable] at hwd
    exact hwd
  have hae_nonneg : ∀ᵐ x ∂μ, 0 ≤ cTransformOn Kν ψ x - φ x := by
    filter_upwards [ae_mem_of_measure_compl_eq_zero hμ_supp] with x hx
    exact sub_nonneg.2 (hφ_le_mk x hx)
  have hint_eq : ∫ x, (cTransformOn Kν ψ x - φ x) ∂μ = 0 := by
    have hsub : ∫ x, (cTransformOn Kν ψ x - φ x) ∂μ =
        ∫ x, cTransformOn Kν ψ x ∂μ - ∫ x, φ x ∂μ :=
      integral_sub hmk_int hφ_int
    have hnonneg : 0 ≤ ∫ x, (cTransformOn Kν ψ x - φ x) ∂μ := integral_nonneg_of_ae hae_nonneg
    linarith
  have hae_eq : φ =ᵐ[μ] cTransformOn Kν ψ := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg (hmk_int.sub hφ_int)).1 hint_eq
    exact h0.mono fun x hx ↦ (sub_eq_zero.1 hx).symm
  exact ⟨hae_eq, hψ_bdd⟩

/-- **Santambrogio Proposition 7.18 (continuous potentials on connected support).**
If `Ω ⊆ E` is bounded, open, and convex, `Kν ⊆ E` is compact, `μ` is supported on `closure Ω`
with density bounded below by `c_lo > 0` on `Ω`, and `ν` is supported on `Kν`, then any two
continuous integrable quadratic Kantorovich dual maximizers on `closure Ω × Kν` agree on
`closure Ω` up to an additive constant. -/
theorem kantorovichPotential_unique_continuous_on_support
    {Ω Kν : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hKν : IsCompact Kν) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (closure Ω)ᶜ = 0) (hν_supp : ν Kνᶜ = 0) (hμ_ac : μ ≪ volume)
    {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hμ_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ μ.rnDeriv volume x)
    {φ₁ φ₂ ψ₁ ψ₂ : E → ℝ}
    (hφ₁_int : Integrable φ₁ μ) (hψ₁_int : Integrable ψ₁ ν)
    (hfeas₁ : ∀ x ∈ closure Ω, ∀ y ∈ Kν, φ₁ x + ψ₁ y ≤ ‖x - y‖ ^ 2 / 2)
    (hmax₁ : ∫ x, φ₁ x ∂μ + ∫ y, ψ₁ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal)
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_int : Integrable φ₂ μ) (hψ₂_int : Integrable ψ₂ ν)
    (hfeas₂ : ∀ x ∈ closure Ω, ∀ y ∈ Kν, φ₂ x + ψ₂ y ≤ ‖x - y‖ ^ 2 / 2)
    (hmax₂ : ∫ x, φ₂ x ∂μ + ∫ y, ψ₂ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal)
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω)) :
    ∃ a : ℝ, (closure Ω).EqOn φ₁ fun x ↦ φ₂ x + a := by
  have hKμ : IsCompact (closure Ω) := isCompact_closure_of_isBounded hΩ_bdd
  have hKν_ne : Kν.Nonempty := nonempty_of_measure_compl_eq_zero hν_supp
  have : Nonempty Kν := hKν_ne.coe_sort
  have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = quadCost E :=
    funext fun z ↦ (quadCost_apply E z.1 z.2).symm
  have hfin : TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ :=
    transportCost_norm_sub_sq_div_two_ne_top_of_compact hKμ hKν hμ_supp hν_supp
  have hfin' :
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ⊤ := by
    rwa [hcost_eq]
  obtain ⟨uB, -, -, -, -, hBT, -, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμ_ac hfin'
  set T : E → E := ∇ fun x ↦ (uB x).toReal
  have hT_meas : Measurable T := TauCeti.measurable_gradient _
  have hT_law : HasLaw T ν μ := hBT.toHasLaw
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap (quadCost E) μ ν T := by
    simpa only [hcost_eq] using hBT
  have h_replace : ∀ {φ ψ : E → ℝ}, Integrable φ μ → Integrable ψ ν →
      (∀ x ∈ closure Ω, ∀ y ∈ Kν, φ x + ψ y ≤ ‖x - y‖ ^ 2 / 2) →
      ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal →
      ContinuousOn φ (closure Ω) →
      (closure Ω).EqOn φ (cTransformOn Kν ψ) ∧ BddAbove (ψ '' Kν) ∧
        ∀ᵐ x ∂μ, T x ∈ TauCeti.subdifferential (innerₗ E)
          (fun z ↦ ((‖z‖ ^ 2 / 2 - cTransformOn Kν ψ z : ℝ) : EReal)) x := by
    intro φ ψ hφi hψi hfeas hmax hφcont
    obtain ⟨hae_eq, hψb⟩ :=
      ae_eq_cTransform_of_dualMax hΩ_bdd hKν hμ_supp hν_supp hφi hψi hfeas hmax
    rcases id hψb with ⟨Mψ, hMψ⟩
    have hmk_bdd_below : ∀ x : E,
        BddBelow (Set.range fun y : Kν ↦ quadCostReal E (x, y.1) - ψ y.1) := fun x ↦
      ⟨-Mψ, Set.forall_mem_range.2 fun y ↦ by
        linarith [quadCostReal_nonneg (x, y.1), hMψ (Set.mem_image_of_mem ψ y.2)]⟩
    have hmk_le : ∀ x : E, ∀ y ∈ Kν, cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2 := fun x y hy ↦ by
      have hle : cTransformOn Kν ψ x ≤ quadCostReal E (x, y) - ψ y :=
        ciInf_le (hmk_bdd_below x) ⟨y, hy⟩
      dsimp [quadCostReal] at hle
      linarith
    have hφ_le_mk : ∀ x ∈ closure Ω, φ x ≤ cTransformOn Kν ψ x := fun x hx ↦
      le_ciInf fun y ↦ by dsimp [quadCostReal]; linarith [hfeas x hx y.1 y.2]
    have hmk_cont : Continuous (cTransformOn Kν ψ) :=
      continuous_iInf_quadCost_sub hKν hKν_ne hψb
    have hmk_int : Integrable (cTransformOn Kν ψ) μ := hφi.congr hae_eq
    have heqOn : (closure Ω).EqOn φ (cTransformOn Kν ψ) :=
      eqOn_closure_of_ae_eq hΩ_open hc_lo hμ_lo hφcont hmk_cont.continuousOn hae_eq
    have hT_cost_int : Integrable (fun x ↦ ‖x - T x‖ ^ 2 / 2) μ := by
      obtain ⟨Mb, hMb⟩ := (hKμ.prod hKν).bddAbove_image continuous_quadCostReal.norm.continuousOn
      refine Integrable.of_bound
        (((measurable_id.sub hT_meas).norm.pow_const 2).div_const 2).aestronglyMeasurable Mb ?_
      have hTx : ∀ᵐ x ∂μ, T x ∈ Kν :=
        ae_of_ae_map hT_meas.aemeasurable
          (hT_law.map_eq.symm ▸ ae_mem_of_measure_compl_eq_zero hν_supp)
      filter_upwards [ae_mem_of_measure_compl_eq_zero hμ_supp, hTx] with x hx hxT
      exact hMb ⟨(x, T x), ⟨hx, hxT⟩, rfl⟩
    have hmp : MeasurePreserving T μ ν := hT_law.measurePreserving hT_meas
    have hψT_int : Integrable (fun x ↦ ψ (T x)) μ := hmp.integrable_comp_of_integrable hψi
    have hT_dual_eq : ∫ x, (cTransformOn Kν ψ x + ψ (T x)) ∂μ = ∫ x, ‖x - T x‖ ^ 2 / 2 ∂μ := by
      have h1 : ∫ x, (cTransformOn Kν ψ x + ψ (T x)) ∂μ =
          ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν := by
        rw [integral_add hmk_int hψT_int]
        congr 1
        exact (integral_map hT_meas.aemeasurable
          (hT_law.map_eq.symm ▸ hψi.aestronglyMeasurable)).symm.trans (by rw [hT_law.map_eq])
      have h2 : ∫ x, ‖x - T x‖ ^ 2 / 2 ∂μ = (TauCeti.transportCost (quadCost E) μ ν).toReal := by
        have hopt_eq := hT_opt.transportMapCost_eq
        rw [TauCeti.transportMapCost_def] at hopt_eq
        rw [← hopt_eq]
        simp_rw [quadCost_apply]
        have heq := integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x ↦ quadCostReal_nonneg (x, T x)) hT_cost_int.aestronglyMeasurable
        dsimp only [quadCostReal] at heq
        exact heq
      have h3 : ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν = ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν := by
        rw [integral_congr_ae hae_eq.symm]
      linarith
    have h_contact : ∀ᵐ x ∂μ, cTransformOn Kν ψ x + ψ (T x) = ‖x - T x‖ ^ 2 / 2 := by
      have hTx : ∀ᵐ x ∂μ, T x ∈ Kν :=
        ae_of_ae_map hT_meas.aemeasurable
          (hT_law.map_eq.symm ▸ ae_mem_of_measure_compl_eq_zero hν_supp)
      have hle_ae : ∀ᵐ x ∂μ, 0 ≤ ‖x - T x‖ ^ 2 / 2 - (cTransformOn Kν ψ x + ψ (T x)) := by
        filter_upwards [hTx] with x hxT
        linarith [hmk_le x (T x) hxT]
      have h0 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (cTransformOn Kν ψ x + ψ (T x))) ∂μ = 0 := by
        have hint : ∫ x, (‖x - T x‖ ^ 2 / 2 - (cTransformOn Kν ψ x + ψ (T x))) ∂μ =
            ∫ x, ‖x - T x‖ ^ 2 / 2 ∂μ - ∫ x, (cTransformOn Kν ψ x + ψ (T x)) ∂μ :=
          integral_sub hT_cost_int (hmk_int.add hψT_int)
        rw [hint, hT_dual_eq, sub_self]
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hle_ae
        (hT_cost_int.sub (hmk_int.add hψT_int))).1 h0
      refine hzero.mono fun x hx ↦ ?_
      dsimp only at hx
      rw [Pi.zero_apply] at hx
      linarith
    refine ⟨heqOn, hψb, ?_⟩
    have hTx : ∀ᵐ x ∂μ, T x ∈ Kν :=
      ae_of_ae_map hT_meas.aemeasurable
        (hT_law.map_eq.symm ▸ ae_mem_of_measure_compl_eq_zero hν_supp)
    filter_upwards [h_contact, hTx] with x hcx hxT
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have h1 := hmk_le x' (T x) hxT
    rw [innerₗ_apply_apply]
    have h2 : ‖x' - T x‖ ^ 2 / 2 = ‖x'‖ ^ 2 / 2 - ⟪x', T x⟫ + ‖T x‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real]; ring
    have h3 : ‖x - T x‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 - ⟪x, T x⟫ + ‖T x‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real]; ring
    rw [h2] at h1
    rw [h3] at hcx
    rw [inner_sub_left]
    linarith
  obtain ⟨heq₁, hψb₁, hsub₁⟩ := h_replace hφ₁_int hψ₁_int hfeas₁ hmax₁ hφ₁_cont
  obtain ⟨heq₂, hψb₂, hsub₂⟩ := h_replace hφ₂_int hψ₂_int hfeas₂ hmax₂ hφ₂_cont
  set u₁ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 - cTransformOn Kν ψ₁ x
  set u₂ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 - cTransformOn Kν ψ₂ x
  have hu₁_cvx : Convex ℝ {p : E × ℝ | (u₁ p.1 : EReal) ≤ p.2} := by
    have hc := convexOn_half_norm_sq_sub_iInf hKν hKν_ne hψb₁
    simpa only [u₁, cTransformOn, EReal.coe_le_coe_iff, mem_univ, true_and] using hc.convex_epigraph
  have hu₂_cvx : Convex ℝ {p : E × ℝ | (u₂ p.1 : EReal) ≤ p.2} := by
    have hc := convexOn_half_norm_sq_sub_iInf hKν hKν_ne hψb₂
    simpa only [u₂, cTransformOn, EReal.coe_le_coe_iff, mem_univ, true_and] using hc.convex_epigraph
  have hdiff₁ : ∀ᵐ x ∂volume, DifferentiableAt ℝ u₁ x := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
      hu₁_cvx (fun _ ↦ EReal.coe_ne_bot _)] with x hx
    have hdx := (hx (EReal.coe_ne_top _)).2
    have hfun : (fun x' ↦ ((u₁ x' : EReal)).toReal) = u₁ := funext fun _ ↦ rfl
    rwa [hfun] at hdx
  have hdiff₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ u₂ x := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
      hu₂_cvx (fun _ ↦ EReal.coe_ne_bot _)] with x hx
    have hdx := (hx (EReal.coe_ne_top _)).2
    have hfun : (fun x' ↦ ((u₂ x' : EReal)).toReal) = u₂ := funext fun _ ↦ rfl
    rwa [hfun] at hdx
  have hgrad_eq : (∇ fun x ↦ ((u₁ x : EReal)).toReal) =ᵐ[μ.restrict Ω]
      ∇ fun x ↦ ((u₂ x : EReal)).toReal := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hμ_ac.ae_le hdiff₁, hμ_ac.ae_le hdiff₂, hsub₁, hsub₂] with x hd₁ hd₂ hs₁ hs₂
    have g1 := TauCeti.gradient_toReal_eq_of_mem_subdifferential hs₁
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd₁
    have g2 := TauCeti.gradient_toReal_eq_of_mem_subdifferential hs₂
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd₂
    exact g1.trans g2.symm
  have hac : volume.restrict Ω ≪ μ := ae_volume_restrict_le_of_rnDeriv_ge hc_lo hμ_lo
  obtain ⟨c, hc⟩ := hΩ_open.exists_eq_add_of_gradient_ae_eq hΩ_conv.isPreconnected
    hu₁_cvx (fun _ ↦ EReal.coe_ne_bot _) hu₂_cvx (fun _ ↦ EReal.coe_ne_bot _)
    (fun _ _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_top _) hac hgrad_eq
  have hΩ_phi : Ω.EqOn (cTransformOn Kν ψ₁) (fun x ↦ cTransformOn Kν ψ₂ x - c) := fun x hx ↦ by
    have hcx := hc hx
    dsimp only at hcx
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hcx
    dsimp [u₁, u₂] at hcx
    linarith
  have hcl_phi : (closure Ω).EqOn (cTransformOn Kν ψ₁) (fun x ↦ cTransformOn Kν ψ₂ x - c) := by
    have hcont₁ := continuous_iInf_quadCost_sub hKν hKν_ne hψb₁
    have hcont₂ := continuous_iInf_quadCost_sub hKν hKν_ne hψb₂
    have hclosed : IsClosed {x ∈ closure Ω | cTransformOn Kν ψ₁ x = cTransformOn Kν ψ₂ x - c} := by
      have hpre := (isClosed_singleton (x := (0 : ℝ))).preimage
        (hcont₁.sub (hcont₂.sub (continuous_const : Continuous fun _ : E ↦ c)))
      have hEq : {x ∈ closure Ω | cTransformOn Kν ψ₁ x = cTransformOn Kν ψ₂ x - c} =
          closure Ω ∩ (fun x ↦ cTransformOn Kν ψ₁ x - (cTransformOn Kν ψ₂ x - c)) ⁻¹' {0} := by
        ext x
        simp [sub_eq_zero]
      rw [hEq]
      exact isClosed_closure.inter hpre
    have hsub : closure Ω ⊆ {x ∈ closure Ω | cTransformOn Kν ψ₁ x = cTransformOn Kν ψ₂ x - c} :=
      closure_minimal (fun y hy ↦ ⟨subset_closure hy, hΩ_phi hy⟩) hclosed
    exact fun x hx ↦ (hsub hx).2
  refine ⟨-c, fun x hx ↦ ?_⟩
  dsimp only
  rw [heq₁ hx, hcl_phi hx, heq₂ hx]
  ring

/-- **Santambrogio Proposition 7.18 (almost-everywhere uniqueness of quadratic Kantorovich
potentials).** Any two integrable quadratic Kantorovich dual maximizers on `closure Ω × Kν`
agree `μ`-almost everywhere up to an additive constant when `μ` has positive Lebesgue density on
the bounded open convex domain `Ω`. -/
theorem kantorovichPotential_unique_on_support
    {Ω Kν : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hKν : IsCompact Kν) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (closure Ω)ᶜ = 0) (hν_supp : ν Kνᶜ = 0) (hμ_ac : μ ≪ volume)
    {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hμ_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ μ.rnDeriv volume x)
    {φ₁ φ₂ ψ₁ ψ₂ : E → ℝ}
    (hφ₁_int : Integrable φ₁ μ) (hψ₁_int : Integrable ψ₁ ν)
    (hfeas₁ : ∀ x ∈ closure Ω, ∀ y ∈ Kν, φ₁ x + ψ₁ y ≤ ‖x - y‖ ^ 2 / 2)
    (hmax₁ : ∫ x, φ₁ x ∂μ + ∫ y, ψ₁ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal)
    (hφ₂_int : Integrable φ₂ μ) (hψ₂_int : Integrable ψ₂ ν)
    (hfeas₂ : ∀ x ∈ closure Ω, ∀ y ∈ Kν, φ₂ x + ψ₂ y ≤ ‖x - y‖ ^ 2 / 2)
    (hmax₂ : ∫ x, φ₂ x ∂μ + ∫ y, ψ₂ y ∂ν = (TauCeti.transportCost (quadCost E) μ ν).toReal) :
    ∃ a : ℝ, φ₁ =ᵐ[μ] fun x ↦ φ₂ x + a := by
  have hKν_ne : Kν.Nonempty := nonempty_of_measure_compl_eq_zero hν_supp
  obtain ⟨hae₁, hψb₁⟩ := ae_eq_cTransform_of_dualMax hΩ_bdd hKν hμ_supp hν_supp hφ₁_int hψ₁_int
    hfeas₁ hmax₁
  obtain ⟨hae₂, hψb₂⟩ := ae_eq_cTransform_of_dualMax hΩ_bdd hKν hμ_supp hν_supp hφ₂_int hψ₂_int
    hfeas₂ hmax₂
  have hmk_cont₁ : Continuous (cTransformOn Kν ψ₁) :=
    continuous_iInf_quadCost_sub hKν hKν_ne hψb₁
  have hmk_cont₂ : Continuous (cTransformOn Kν ψ₂) :=
    continuous_iInf_quadCost_sub hKν hKν_ne hψb₂
  have hmk_int₁ : Integrable (cTransformOn Kν ψ₁) μ := hφ₁_int.congr hae₁
  have hmk_int₂ : Integrable (cTransformOn Kν ψ₂) μ := hφ₂_int.congr hae₂
  have hmk_feas : ∀ {ψ : E → ℝ}, BddAbove (ψ '' Kν) →
      ∀ x ∈ closure Ω, ∀ y ∈ Kν, cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2 := by
    intro ψ ⟨Mψ, hMψ⟩ x _ y hy
    have hbd : BddBelow (Set.range fun y' : Kν ↦ quadCostReal E (x, y'.1) - ψ y'.1) :=
      ⟨-Mψ, Set.forall_mem_range.2 fun y' ↦ by
        linarith [quadCostReal_nonneg (x, y'.1), hMψ (Set.mem_image_of_mem ψ y'.2)]⟩
    have hle := ciInf_le hbd ⟨y, hy⟩
    dsimp [cTransformOn, quadCostReal] at hle ⊢
    linarith
  have hmk_max₁ : ∫ x, cTransformOn Kν ψ₁ x ∂μ + ∫ y, ψ₁ y ∂ν =
      (TauCeti.transportCost (quadCost E) μ ν).toReal := by
    rw [← integral_congr_ae hae₁]
    exact hmax₁
  have hmk_max₂ : ∫ x, cTransformOn Kν ψ₂ x ∂μ + ∫ y, ψ₂ y ∂ν =
      (TauCeti.transportCost (quadCost E) μ ν).toReal := by
    rw [← integral_congr_ae hae₂]
    exact hmax₂
  obtain ⟨a, ha⟩ := kantorovichPotential_unique_continuous_on_support hΩ_open hΩ_bdd hΩ_conv hKν
    hμ_supp hν_supp hμ_ac hc_lo hμ_lo hmk_int₁ hψ₁_int (hmk_feas hψb₁) hmk_max₁
    hmk_cont₁.continuousOn hmk_int₂ hψ₂_int (hmk_feas hψb₂) hmk_max₂ hmk_cont₂.continuousOn
  refine ⟨a, ?_⟩
  filter_upwards [ae_mem_of_measure_compl_eq_zero hμ_supp, hae₁, hae₂] with x hx h1 h2
  rw [h1, h2, ha hx]

/-- Existence of a quadratic Kantorovich dual maximizer pair `(cTransformOn Kν ψ, ψ)` for any two
compactly supported probability measures `μ` (on `Kμ`) and `ν` (on `Kν`). -/
theorem exists_cTransformOn_dualMax
    {Kμ Kν : Set E} (hKμ : IsCompact Kμ) (hKν : IsCompact Kν)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ Kμᶜ = 0) (hν_supp : ν Kνᶜ = 0) :
    ∃ ψ : E → ℝ,
      BddAbove (ψ '' Kν) ∧
      Integrable (cTransformOn Kν ψ) μ ∧
      Integrable ψ ν ∧
      (∀ x : E, ∀ y ∈ Kν, cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2) ∧
      ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν =
        (TauCeti.transportCost (quadCost E) μ ν).toReal := by
  classical
  have hKμ_ne : Kμ.Nonempty := nonempty_of_measure_compl_eq_zero hμ_supp
  have hKν_ne : Kν.Nonempty := nonempty_of_measure_compl_eq_zero hν_supp
  have : CompactSpace Kμ := isCompact_iff_compactSpace.1 hKμ
  have : CompactSpace Kν := isCompact_iff_compactSpace.1 hKν
  have : Nonempty Kμ := hKμ_ne.coe_sort
  have : Nonempty Kν := hKν_ne.coe_sort
  let μ_S : Measure Kμ := restrictSubtype Kμ μ
  let ν_S : Measure Kν := restrictSubtype Kν ν
  have : IsProbabilityMeasure μ_S := isProbabilityMeasure_restrictSubtype hKμ.isClosed hμ_supp
  have : IsProbabilityMeasure ν_S := isProbabilityMeasure_restrictSubtype hKν.isClosed hν_supp
  let c_S : Kμ × Kν → ℝ := fun z ↦ quadCostReal E (z.1.1, z.2.1)
  have hc_cont : Continuous c_S :=
    continuous_quadCostReal.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hc_bdd : BddAbove (Set.range c_S) := by
    simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hc_cont.continuousOn
  obtain ⟨π_S, φ_S, ψ_S, hcert, _, _⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := μ_S) (ν := ν_S) hc_cont
      (fun z ↦ quadCostReal_nonneg (z.1.1, z.2.1)) hc_bdd
  let ψ : E → ℝ := fun y ↦ if hy : y ∈ Kν then ψ_S ⟨y, hy⟩ else 0
  have hψ_eq_sub : ∀ y : Kν, ψ y.1 = ψ_S y := fun y ↦ dite_eq_left y.2
  have hψ_int : Integrable ψ ν := by
    refine (integrable_restrictSubtype_iff hKν.isClosed hν_supp ψ).1 ?_
    simpa only [hψ_eq_sub] using hcert.integrable_right
  obtain ⟨x₀, hx₀⟩ := hKμ_ne
  obtain ⟨M₀, hM₀⟩ := (hKμ.prod hKν).bddAbove_image continuous_quadCostReal.continuousOn
  have hψ_bdd : BddAbove (ψ '' Kν) := by
    refine ⟨M₀ - φ_S ⟨x₀, hx₀⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hψy : ψ y = ψ_S ⟨y, hy⟩ := dite_eq_left hy
    rw [hψy]
    have hfeas := TauCeti.dualFeasible_iff.1 hcert.dualFeasible ⟨x₀, hx₀⟩ ⟨y, hy⟩
    rw [← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (quadCostReal_nonneg _),
      EReal.coe_le_coe_iff] at hfeas
    have hc : quadCostReal E (x₀, y) ≤ M₀ := hM₀ ⟨(x₀, y), ⟨hx₀, hy⟩, rfl⟩
    linarith
  have hmk_cont : Continuous (cTransformOn Kν ψ) :=
    continuous_cTransformOn hKν hKν_ne hψ_bdd
  have hmk_int : Integrable (cTransformOn Kν ψ) μ := by
    obtain ⟨C, hC⟩ := hKμ.bddAbove_image hmk_cont.norm.continuousOn
    refine Integrable.of_bound hmk_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_of_measure_compl_eq_zero hμ_supp] with x hx
    exact hC ⟨x, hx, rfl⟩
  have hmk_feas : ∀ x : E, ∀ y ∈ Kν, cTransformOn Kν ψ x + ψ y ≤ ‖x - y‖ ^ 2 / 2 :=
    fun x y hy ↦ cTransformOn_add_le hψ_bdd x hy
  have hfin : TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ :=
    transportCost_norm_sub_sq_div_two_ne_top_of_compact hKμ hKν hμ_supp hν_supp
  have hfin_S : TauCeti.transportCost
      (fun z : Kμ × Kν ↦ ENNReal.ofReal (c_S z)) μ_S ν_S ≠ ⊤ := by
    have hcost_eq : (fun z : Kμ × Kν ↦ ENNReal.ofReal (c_S z)) =
        fun z : Kμ × Kν ↦ quadCost E (z.1.1, z.2.1) :=
      funext fun z ↦ (quadCost_eq_ofReal_quadCostReal (E := E)).symm ▸ rfl
    rw [hcost_eq, transportCost_restrictSubtype hKμ.isClosed hKν.isClosed hμ_supp hν_supp]
    exact hfin
  have hle_tc : ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν ≤
      (TauCeti.transportCost (quadCost E) μ ν).toReal := by
    have hfeas_S : TauCeti.DualFeasible
        (fun z : Kμ × Kν ↦ (quadCost E (z.1.1, z.2.1) : EReal))
        (fun x ↦ cTransformOn Kν ψ x.1) (fun y ↦ ψ y.1) := by
      rw [TauCeti.dualFeasible_iff]
      intro x y
      rw [← EReal.coe_add, quadCost_eq_ofReal_quadCostReal, EReal.coe_ennreal_ofReal,
        max_eq_left (quadCostReal_nonneg (x.1, y.1)), EReal.coe_le_coe_iff]
      exact hmk_feas x.1 y.1 y.2
    have hwd := hfeas_S.kantorovichDualValue_le_toReal_transportCost
      (by
        rw [transportCost_restrictSubtype hKμ.isClosed hKν.isClosed hμ_supp hν_supp]
        exact hfin)
      ((integrable_restrictSubtype_iff hKμ.isClosed hμ_supp (cTransformOn Kν ψ)).2 hmk_int)
      ((integrable_restrictSubtype_iff hKν.isClosed hν_supp ψ).2 hψ_int)
    rw [transportCost_restrictSubtype hKμ.isClosed hKν.isClosed hμ_supp hν_supp,
      TauCeti.kantorovichDualValue_def,
      integral_restrictSubtype hKμ.isClosed hμ_supp hmk_int.aestronglyMeasurable,
      integral_restrictSubtype hKν.isClosed hν_supp hψ_int.aestronglyMeasurable] at hwd
    exact hwd
  have hge_tc : (TauCeti.transportCost (quadCost E) μ ν).toReal ≤
      ∫ x, cTransformOn Kν ψ x ∂μ + ∫ y, ψ y ∂ν := by
    have hφ_le_mk : ∀ x : Kμ, φ_S x ≤ cTransformOn Kν ψ x.1 := fun x ↦ by
      refine le_ciInf fun y ↦ ?_
      have hfeas := TauCeti.dualFeasible_iff.1 hcert.dualFeasible x y
      rw [← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (quadCostReal_nonneg _),
        EReal.coe_le_coe_iff] at hfeas
      dsimp [c_S] at hfeas
      rw [hψ_eq_sub]
      linarith
    have hmax_S := hcert.toReal_transportCost_eq
    rw [TauCeti.kantorovichDualValue_def] at hmax_S
    have hcost_eq : (fun z : Kμ × Kν ↦ ENNReal.ofReal (c_S z)) =
        fun z : Kμ × Kν ↦ quadCost E (z.1.1, z.2.1) :=
      funext fun z ↦ (quadCost_eq_ofReal_quadCostReal (E := E)).symm ▸ rfl
    rw [hcost_eq, transportCost_restrictSubtype hKμ.isClosed hKν.isClosed hμ_supp hν_supp]
      at hmax_S
    have hφ_int_S : Integrable (fun x : Kμ ↦ cTransformOn Kν ψ x.1) μ_S :=
      (integrable_restrictSubtype_iff hKμ.isClosed hμ_supp (cTransformOn Kν ψ)).2 hmk_int
    have hψ_int_S : Integrable (fun y : Kν ↦ ψ y.1) ν_S :=
      (integrable_restrictSubtype_iff hKν.isClosed hν_supp ψ).2 hψ_int
    have hint_le : ∫ x : Kμ, φ_S x ∂μ_S ≤ ∫ x : Kμ, cTransformOn Kν ψ x.1 ∂μ_S :=
      integral_mono hcert.integrable_left hφ_int_S hφ_le_mk
    have hint_ψ : ∫ y : Kν, ψ_S y ∂ν_S = ∫ y : Kν, ψ y.1 ∂ν_S :=
      integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq_sub y).symm)
    rw [integral_restrictSubtype hKμ.isClosed hμ_supp hmk_int.aestronglyMeasurable] at hint_le
    rw [integral_restrictSubtype hKν.isClosed hν_supp hψ_int.aestronglyMeasurable] at hint_ψ
    linarith
  exact ⟨ψ, hψ_bdd, hmk_int, hψ_int, hmk_feas, le_antisymm hle_tc hge_tc⟩

end Uniqueness

end Papers.arxiv_2609_26435

end
