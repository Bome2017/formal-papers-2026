module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2610_35661.HalmosContent
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Metrizable.Basic

/-!
# The Riesz Representation Theorem and Equicontinuity in Submetric Spaces

This module formalizes Sections 2 and 3 (through Theorem `\ref{equicont}`) of Adam Jakubowski,
*"The Riesz representation in submetric spaces and its probabilistic aspects"*
(`arXiv:2610.35661`), building on `Submetric` and `HalmosContent`.

## Main declarations

* `functionalTauContent`: the Halmos `τ`-content `λ(K) = inf { Λ f | f ≥ 1_K }` associated with
  a positive linear functional `Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ` on a submetric space `(X, τ)`.
* `innerRegular_of_isTight` and `measure_eq_of_isTight_forall_integral_eq`: every `τ`-tight finite
  Borel measure on a submetric space is Radon (`Measure.InnerRegular`), and a `τ`-tight Borel
  probability measure is uniquely determined by its integrals on `X →ᵇ ℝ`.
* `exists_tauTight_measure_of_strictlyContinuous`, `riesz_representation_submetric`, and
  `riesz_representation_submetric_existsUnique`: **Theorem `\ref{main}`**, characterizing
  strictly `τ`-continuous normalized positive linear functionals on `X →ᵇ ℝ` as integration
  against unique `τ`-tight Borel probability measures.
* `isTight_of_canonicalSubmetric_tight_rep` and `tauTight_of_canonicalSubmetric_tight_rep`:
  **Remark `\ref{rem:Kiiski}`**, showing that any `τ_c`-tight probability representation of a
  strictly `τ`-continuous functional is automatically `τ`-tight and lifts uniquely to `borel τ`.
* `posPartFunctional`, `negPartFunctional`, `riesz_representation_signed_submetric`, and
  `riesz_representation_signed_submetric_prob`: Riesz–Kantorovich decomposition and integral
  representation for general strictly `τ`-continuous linear functionals.
* `strictlyEquicontinuous_iff_uniformly_tauTight`: **Theorem `\ref{equicont}`**, equivalence
  between strict equicontinuity of normalized positive linear functionals and uniform
  `τ`-tightness of their representing Borel probability measures.

## Source correspondence

* Section 2: `functionalTauContent`, `riesz_representation_submetric`
  (Theorem `\ref{main}`), `tauTight_of_canonicalSubmetric_tight_rep` (Remark `\ref{rem:Kiiski}`),
  and `riesz_representation_signed_submetric` (vector lattice extension remark).
* Section 3: `strictlyEquicontinuous_iff_uniformly_tauTight`
  (Theorem `\ref{equicont}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

/-! ### Halmos content of a positive linear functional -/

private def functionalContentSet {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) : Set ℝ :=
  {r : ℝ | ∃ f : X →ᵇ ℝ, (∀ x : X, (K : Set X).indicator 1 x ≤ f x) ∧ r = Λ f}

private lemma functionalContentSet_nonempty {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) :
    (functionalContentSet Λ K).Nonempty := by
  refine ⟨Λ 1, 1, fun x ↦ ?_, rfl⟩
  by_cases hx : x ∈ (K : Set X) <;> simp [hx]

private lemma functionalContentSet_bddBelow {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) :
    BddBelow (functionalContentSet Λ K) := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact Λ.map_nonneg fun x ↦ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf x)

private lemma functionalContent_sup_le {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K₁ K₂ : Compacts X) :
    sInf (functionalContentSet Λ (K₁ ⊔ K₂)) ≤
      sInf (functionalContentSet Λ K₁) + sInf (functionalContentSet Λ K₂) := by
  let lam₁ := sInf (functionalContentSet Λ K₁)
  let lam₂ := sInf (functionalContentSet Λ K₂)
  let lamU := sInf (functionalContentSet Λ (K₁ ⊔ K₂))
  have hstep₁ : ∀ f₁ : X →ᵇ ℝ,
      (∀ x, (K₁ : Set X).indicator 1 x ≤ f₁ x) → lamU - Λ f₁ ≤ lam₂ := by
    intro f₁ hf₁
    refine le_csInf (functionalContentSet_nonempty Λ K₂) ?_
    rintro r₂ ⟨f₂, hf₂, rfl⟩
    rw [sub_le_iff_le_add', ← map_add]
    refine csInf_le (functionalContentSet_bddBelow Λ (K₁ ⊔ K₂)) ⟨f₁ + f₂, fun x ↦ ?_, rfl⟩
    have h01 : 0 ≤ f₁ x := (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf₁ x)
    have h02 : 0 ≤ f₂ x := (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf₂ x)
    rw [add_apply, Compacts.coe_sup]
    by_cases hx₁ : x ∈ (K₁ : Set X)
    · have h1 := (Set.indicator_of_mem hx₁ (fun _ ↦ (1 : ℝ)) ▸ hf₁ x)
      rw [Set.indicator_of_mem (Or.inl hx₁), Pi.one_apply]
      linarith
    · by_cases hx₂ : x ∈ (K₂ : Set X)
      · have h2 := (Set.indicator_of_mem hx₂ (fun _ ↦ (1 : ℝ)) ▸ hf₂ x)
        rw [Set.indicator_of_mem (Or.inr hx₂), Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem (by simp [hx₁, hx₂])]
        linarith
  have hstep₂ : lamU - lam₂ ≤ lam₁ := by
    refine le_csInf (functionalContentSet_nonempty Λ K₁) ?_
    rintro r₁ ⟨f₁, hf₁, rfl⟩
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact hstep₁ f₁ hf₁
  exact sub_le_iff_le_add.mp hstep₂

/-- The Halmos `τ`-content `λ(K) = inf { Λ f | f ∈ CB(X, τ), f ≥ 1_K }` induced by a positive
linear functional `Λ` on a submetric space `(X, τ)`. -/
def functionalTauContent {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) : TauContent X where
  toFun K := sInf (functionalContentSet Λ K)
  nonneg' K := le_csInf (functionalContentSet_nonempty Λ K) fun r ⟨f, hf, hr⟩ ↦ by
    subst hr
    exact Λ.map_nonneg fun x ↦ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf x)
  bddAbove' := by
    refine ⟨Λ 1, ?_⟩
    rintro _ ⟨K, rfl⟩
    refine csInf_le (functionalContentSet_bddBelow Λ K) ⟨1, fun x ↦ ?_, rfl⟩
    by_cases hx : x ∈ (K : Set X) <;> simp [hx]
  mono' K₁ K₂ hsubK := by
    refine csInf_le_csInf (functionalContentSet_bddBelow Λ K₁)
      (functionalContentSet_nonempty Λ K₂) ?_
    rintro r ⟨f, hf, rfl⟩
    exact ⟨f, fun x ↦ (Set.indicator_le_indicator_of_subset hsubK
      (fun _ ↦ zero_le_one) x).trans (hf x), rfl⟩
  sup_le' := functionalContent_sup_le Λ
  sup_disjoint' K₁ K₂ hdisj := by
    refine le_antisymm (functionalContent_sup_le Λ K₁ K₂) ?_
    obtain ⟨h, hh01, hh1, hh2⟩ :=
      exists_continuous_sep_compacts_submetric hsub K₁.isCompact K₂.isCompact hdisj
    refine le_csInf (functionalContentSet_nonempty Λ (K₁ ⊔ K₂)) ?_
    rintro r ⟨f, hf, rfl⟩
    have hf_nn : ∀ x : X, 0 ≤ f x := fun x ↦
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf x)
    have hle₁ : sInf (functionalContentSet Λ K₁) ≤ Λ (f * h) := by
      refine csInf_le (functionalContentSet_bddBelow Λ K₁) ⟨f * h, fun x ↦ ?_, rfl⟩
      rw [mul_apply]
      by_cases hx : x ∈ (K₁ : Set X)
      · have hfx := hf x
        rw [Compacts.coe_sup, Set.indicator_of_mem (Or.inl hx), Pi.one_apply] at hfx
        simpa [Set.indicator_of_mem hx, hh1 x hx] using hfx
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hf_nn x) (hh01 x).1
    have hle₂ : sInf (functionalContentSet Λ K₂) ≤ Λ (f * (1 - h)) := by
      refine csInf_le (functionalContentSet_bddBelow Λ K₂) ⟨f * (1 - h), fun x ↦ ?_, rfl⟩
      rw [mul_apply, sub_apply, one_apply]
      by_cases hx : x ∈ (K₂ : Set X)
      · have hfx := hf x
        rw [Compacts.coe_sup, Set.indicator_of_mem (Or.inr hx), Pi.one_apply] at hfx
        simpa [Set.indicator_of_mem hx, hh2 x hx] using hfx
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hf_nn x) (sub_nonneg.mpr (hh01 x).2)
    have hsplit : f * h + f * (1 - h) = f := by ring
    calc
      sInf (functionalContentSet Λ K₁) + sInf (functionalContentSet Λ K₂)
        ≤ Λ (f * h) + Λ (f * (1 - h)) := add_le_add hle₁ hle₂
      _ = Λ (f * h + f * (1 - h)) := (map_add Λ (f * h) (f * (1 - h))).symm
      _ = Λ f := by rw [hsplit]

/-- Evaluation formula for `functionalTauContent` on a compact set `K`. -/
@[simp]
theorem functionalTauContent_apply {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) :
    functionalTauContent hsub Λ K =
      sInf {r : ℝ | ∃ f : X →ᵇ ℝ,
        (∀ x : X, (K : Set X).indicator 1 x ≤ f x) ∧ r = Λ f} := by
  unfold functionalTauContent
  rfl

/-- Unapplied function-valued characterization of `functionalTauContent`. -/
theorem functionalTauContent_def {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    (functionalTauContent hsub Λ : Compacts X → ℝ) = fun (K : Compacts X) ↦
      sInf {r : ℝ | ∃ f : X →ᵇ ℝ,
        (∀ x : X, (K : Set X).indicator 1 x ≤ f x) ∧ r = Λ f} := by
  funext K
  exact functionalTauContent_apply hsub Λ K

/-- Upper bound on `functionalTauContent` from any `f : X →ᵇ ℝ` dominating `1_K`. -/
theorem functionalTauContent_le_of_le {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) {f : X →ᵇ ℝ}
    (hf : ∀ x : X, (K : Set X).indicator 1 x ≤ f x) :
    functionalTauContent hsub Λ K ≤ Λ f := by
  rw [functionalTauContent_apply]
  exact csInf_le (functionalContentSet_bddBelow Λ K) ⟨f, hf, rfl⟩

/-- Every value of `functionalTauContent hsub Λ` is bounded above by `Λ 1`. -/
theorem functionalTauContent_le_map_one {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (K : Compacts X) :
    functionalTauContent hsub Λ K ≤ Λ 1 :=
  functionalTauContent_le_of_le hsub Λ K fun x ↦ by
    by_cases hx : x ∈ (K : Set X) <;> simp [hx]

/-! ### Inner regularity and uniqueness of tight Borel measures -/

private lemma compact_t2_pseudoMetrizable {K : Type*} (τ₁ τ₂ : TopologicalSpace K)
    (hc : @CompactSpace K τ₁) (ht2 : @T2Space K τ₂) (hcont : @Continuous K K τ₁ τ₂ id)
    (hmet : @PseudoMetrizableSpace K τ₂) : @PseudoMetrizableSpace K τ₁ := by
  have hclosed : @IsClosedMap K K τ₁ τ₂ id := by
    intro s hs
    have hs_comp : @IsCompact K τ₁ s := by
      let _ : TopologicalSpace K := τ₁
      let _ : CompactSpace K := hc
      exact hs.isCompact
    have hs_img : @IsCompact K τ₂ (id '' s) :=
      @IsCompact.image K K τ₁ τ₂ s id hs_comp hcont
    let _ : TopologicalSpace K := τ₂
    let _ : T2Space K := ht2
    exact hs_img.isClosed
  let e : @Homeomorph K K τ₁ τ₂ :=
    @Equiv.toHomeomorphOfContinuousClosed K K τ₁ τ₂ (Equiv.refl K) hcont hclosed
  exact @Topology.IsInducing.pseudoMetrizableSpace K K τ₁ τ₂ hmet e
    (@Homeomorph.isInducing K K τ₁ τ₂ e)

private lemma compact_subtype_pseudoMetrizableSpace {X : Type*} [τ : TopologicalSpace X]
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set X} (hK : IsCompact K) :
    PseudoMetrizableSpace K := by
  let τ_sub : TopologicalSpace K := inferInstance
  let d_sub : MetricSpace K := @MetricSpace.induced K X Subtype.val Subtype.val_injective d
  let τ_dsub : TopologicalSpace K := d_sub.toUniformSpace.toTopologicalSpace
  have hcomp : @CompactSpace K τ_sub := isCompact_iff_compactSpace.mp hK
  have ht2_dsub : @T2Space K τ_dsub := by
    let _ : MetricSpace K := d_sub
    infer_instance
  have hmet_d : @PseudoMetrizableSpace K τ_dsub := by
    let _ : MetricSpace K := d_sub
    infer_instance
  have hcont_id : @Continuous K K τ_sub τ_dsub id := by
    refine @Continuous.mk K K τ_sub τ_dsub id fun s hs ↦ ?_
    have hopen_m : ∀ x ∈ s, ∃ r > 0, @Metric.ball K d_sub.toPseudoMetricSpace x r ⊆ s :=
      (@Metric.isOpen_iff K d_sub.toPseudoMetricSpace s).mp hs
    let _ : TopologicalSpace K := τ_sub
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := hopen_m x hx
    let B : Set X := @Metric.ball X d.toPseudoMetricSpace x.1 r
    have hB_open_d : @IsOpen X d.toUniformSpace.toTopologicalSpace B :=
      @Metric.isOpen_ball X d.toPseudoMetricSpace x.1 r
    have hB_open_tau : @IsOpen X τ B := hd_le B hB_open_d
    refine ⟨Subtype.val ⁻¹' B, ?_, hB_open_tau.preimage continuous_subtype_val, ?_⟩
    · intro y hy
      have hy' : @Dist.dist K d_sub.toPseudoMetricSpace.toDist y x < r :=
        (@Metric.mem_ball X d.toPseudoMetricSpace _ _ _).mp hy
      exact hr_sub ((@Metric.mem_ball K d_sub.toPseudoMetricSpace _ _ _).mpr hy')
    · exact @Metric.mem_ball_self X d.toPseudoMetricSpace x.1 r hr_pos
  exact compact_t2_pseudoMetrizable τ_sub τ_dsub hcomp ht2_dsub hcont_id hmet_d

/-- Every `τ`-tight finite Borel measure on a submetric space is Radon
(`Measure.InnerRegular`). -/
theorem innerRegular_of_isTight {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (htight : IsTightMeasureSet {μ}) :
    μ.InnerRegular := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
  refine ⟨fun B hB r hr ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_between (tsub_pos_of_lt hr)
  obtain ⟨K, hKc, hKμ_all⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) δ hδ_pos
  have hcompl_lt : μ Kᶜ < μ B - r := (hKμ_all μ rfl).trans_lt hδ_lt
  have hBK_gt : r < μ (B ∩ K) := by
    have hK_meas : MeasurableSet K := hKc.isClosed.measurableSet
    have hadd : μ (B ∩ K) + μ (B \ K) = μ B := by
      rw [← MeasureTheory.measure_union disjoint_inf_sdiff (hB.diff hK_meas),
        Set.inter_union_sdiff]
    have hsdiff_lt : μ (B \ K) < μ B - r :=
      (MeasureTheory.measure_mono fun _ (hx : _ ∈ B \ K) ↦ hx.2).trans_lt hcompl_lt
    have hr_add : r + μ (B \ K) < μ B := by
      have h1 := ENNReal.add_lt_add_left (ne_top_of_lt hr) hsdiff_lt
      rwa [add_tsub_cancel_of_le hr.le] at h1
    rw [← hadd] at hr_add
    exact lt_of_add_lt_add_right hr_add
  have hme : MeasurableEmbedding (Subtype.val : K → X) :=
    hKc.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let ν : MeasureTheory.Measure K := MeasureTheory.Measure.comap (Subtype.val : K → X) μ
  have hν_apply : ∀ {S : Set K}, ν S = μ (Subtype.val '' S) := fun {S} ↦ hme.comap_apply μ S
  have hν_fin : MeasureTheory.IsFiniteMeasure ν := ⟨by
    rw [hν_apply]
    exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _))
      (MeasureTheory.measure_lt_top μ Set.univ)⟩
  have hpm : PseudoMetrizableSpace K := compact_subtype_pseudoMetrizableSpace d hd_le hKc
  have hcomp_K : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hwreg : MeasureTheory.Measure.WeaklyRegular ν :=
    MeasureTheory.Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  let s : Set K := Subtype.val ⁻¹' B
  have hs_meas : MeasurableSet s := continuous_subtype_val.measurable hB
  have hν_s : ν s = μ (B ∩ K) := by
    rw [hν_apply, Subtype.image_preimage_coe, Set.inter_comm]
  obtain ⟨F, hFs, hF_closed, hrF⟩ :=
    hwreg.innerRegular_measurable ⟨hs_meas, MeasureTheory.measure_ne_top ν s⟩ r (hν_s ▸ hBK_gt)
  refine ⟨Subtype.val '' F, ?_, hF_closed.isCompact.image continuous_subtype_val, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hFs hx
  · rwa [← hν_apply]

/-- If two Borel probability measures on a submetric space have the same integrals for all
`f : X →ᵇ ℝ`, then they agree on all compact subsets (via Lemma `\ref{compid}`). -/
theorem measure_compact_eq_of_forall_integral_eq {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (μ ν : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.IsProbabilityMeasure ν]
    (hint : ∀ f : X →ᵇ ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    {K : Set X} (hK : IsCompact K) :
    μ K = ν K := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨f, hf_mem, -, hf_tendsto⟩ :=
    exists_antitone_continuous_tendsto_indicator_compact hsub hK
  have hbound : ∀ (ρ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ρ],
      Tendsto (fun n : ℕ ↦ ∫ x, f n x ∂ρ) atTop
        (𝓝 (∫ x, K.indicator 1 x ∂ρ)) := by
    intro ρ _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (f n).continuous.aestronglyMeasurable)
      (MeasureTheory.integrable_const (1 : ℝ))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall hf_tendsto)
    rw [Real.norm_of_nonneg (hf_mem n x).1]
    exact (hf_mem n x).2
  have hlim_μ := hbound μ
  have hlim_ν := hbound ν
  simp_rw [hint] at hlim_μ
  have heq_int : ∫ x, K.indicator 1 x ∂μ = ∫ x, K.indicator 1 x ∂ν :=
    tendsto_nhds_unique hlim_μ hlim_ν
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  rw [MeasureTheory.integral_indicator_one hK_meas,
    MeasureTheory.integral_indicator_one hK_meas] at heq_int
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top μ K)
    (MeasureTheory.measure_ne_top ν K)).mp heq_int

/-- Uniqueness part of Theorem `\ref{main}`: on a submetric space, if `μ` is a `τ`-tight Borel
probability measure and `ν` is a Borel probability measure agreeing with `μ` on all integrals of
`f : X →ᵇ ℝ`, then `μ = ν`. -/
theorem measure_eq_of_isTight_forall_integral_eq {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (μ ν : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.IsProbabilityMeasure ν] (htight : IsTightMeasureSet {μ})
    (hint : ∀ f : X →ᵇ ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν := by
  have ht2 : T2Space X := hsub.t2Space
  have hagree : ∀ K : Set X, IsCompact K → μ K = ν K :=
    fun K hK ↦ measure_compact_eq_of_forall_integral_eq hsub μ ν hint hK
  have htight_ν : IsTightMeasureSet {ν} := by
    rw [isTightMeasureSet_singleton_iff_ofReal]
    intro ε hε
    obtain ⟨K, hKc, hKμ⟩ := (isTightMeasureSet_singleton_iff_ofReal μ).mp htight ε hε
    refine ⟨K, hKc, ?_⟩
    have hK_meas : MeasurableSet K := hKc.isClosed.measurableSet
    have hsum_μ : μ K + μ Kᶜ = 1 :=
      (MeasureTheory.measure_add_measure_compl hK_meas).trans MeasureTheory.measure_univ
    have hsum_ν : ν K + ν Kᶜ = 1 :=
      (MeasureTheory.measure_add_measure_compl hK_meas).trans MeasureTheory.measure_univ
    have hc_eq : μ Kᶜ = ν Kᶜ := by
      rw [← hagree K hKc] at hsum_ν
      exact (ENNReal.add_right_inj (MeasureTheory.measure_ne_top μ K)).mp
        (hsum_μ.trans hsum_ν.symm)
    exact hc_eq ▸ hKμ
  have hrad_μ : μ.InnerRegular := innerRegular_of_isTight hsub μ htight
  have hrad_ν : ν.InnerRegular := innerRegular_of_isTight hsub ν htight_ν
  refine MeasureTheory.Measure.ext fun B hB ↦ ?_
  exact hrad_μ.innerRegular.eq_of_innerRegularWRT_of_forall_eq hrad_ν.innerRegular hagree hB

/-! ### Existence and identification (Theorem `\ref{main}`) -/

private lemma sum_range_min_max_sub {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ j ∈ Finset.range n, min (max (t - (j : ℝ) * δ) 0) δ = min t ((n : ℝ) * δ) := by
  induction n with
  | zero => simp [min_eq_right ht]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_mul, one_mul]
    rcases le_total t ((m : ℝ) * δ) with h1 | h1
    · have hmax : max (t - (m : ℝ) * δ) 0 = 0 := max_eq_right (sub_nonpos.mpr h1)
      rw [hmax, min_eq_left hδ, add_zero, min_eq_left h1,
        min_eq_left (h1.trans (le_add_of_nonneg_right hδ))]
    · have hmax : max (t - (m : ℝ) * δ) 0 = t - (m : ℝ) * δ := max_eq_left (sub_nonneg.mpr h1)
      rw [hmax, min_eq_right h1]
      rcases le_total t ((m : ℝ) * δ + δ) with h2 | h2
      · rw [min_eq_left (sub_le_iff_le_add'.mpr h2), min_eq_left h2]
        ring
      · rw [min_eq_right (le_sub_iff_add_le'.mpr h2), min_eq_right h2]

private lemma le_add_sum_range_indicator_mul {t δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (ht : t ≤ (n : ℝ) * δ) :
    t ≤ δ + ∑ j ∈ Finset.range n, if ((j : ℝ) + 1) * δ < t then δ else 0 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at ht
    simp [ht.trans hδ]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases htm : t ≤ (m : ℝ) * δ
    · have hterm : 0 ≤ if ((m : ℝ) + 1) * δ < t then δ else 0 := by split_ifs <;> linarith
      exact (ih htm).trans (by linarith)
    · push Not at htm
      have hall : ∀ j ∈ Finset.range m,
          (if ((j : ℝ) + 1) * δ < t then δ else 0) = δ := fun j hj ↦ by
        have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        simp [(mul_le_mul_of_nonneg_right hjm hδ).trans_lt htm]
      have hsum : ∑ j ∈ Finset.range m, (if ((j : ℝ) + 1) * δ < t then δ else 0) =
          (m : ℝ) * δ := by
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hterm : 0 ≤ if ((m : ℝ) + 1) * δ < t then δ else 0 := by split_ifs <;> linarith
      rw [hsum]
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      linarith

private lemma integral_le_of_open_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hopen : ∀ U : Opens X, ∀ f : X →ᵇ ℝ,
      (∀ x : X, (U : Set X).indicator 1 x ≤ f x) → μ.real U ≤ Λ f)
    {f : X →ᵇ ℝ} (hf0 : ∀ x : X, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ Λ f := by
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have hbound_N : ∀ N : ℕ, ∫ x, f x ∂μ ≤ M / ((N : ℝ) + 1) + Λ f := by
    intro N
    let δ : ℝ := M / ((N : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hM_eq : ((N + 1 : ℕ) : ℝ) * δ = M := by
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      change ((N + 1 : ℕ) : ℝ) * (M / ((N : ℝ) + 1)) = M
      push_cast
      field_simp [hne]
    let V : ℕ → Opens X := fun j ↦
      ⟨f ⁻¹' Ioi (((j : ℝ) + 1) * δ), isOpen_Ioi.preimage f.continuous⟩
    let g : ℕ → (X →ᵇ ℝ) := fun j ↦
      (((1 / δ) • (f - BoundedContinuousFunction.const X ((j : ℝ) * δ))) ⊔ 0) ⊓ 1
    have hg_ind : ∀ j : ℕ, ∀ x : X, (V j : Set X).indicator 1 x ≤ g j x := by
      intro j x
      change (V j : Set X).indicator 1 x ≤ min (max ((1 / δ) * (f x - (j : ℝ) * δ)) 0) 1
      by_cases hx : x ∈ (V j : Set X)
      · have hfx : ((j : ℝ) + 1) * δ < f x := hx
        have hgt : 1 < (1 / δ) * (f x - (j : ℝ) * δ) := by
          rw [one_div, inv_mul_eq_div, lt_div_iff₀ hδ_pos]
          linarith
        rw [Set.indicator_of_mem hx, Pi.one_apply, min_eq_right (le_max_of_le_left hgt.le)]
      · rw [Set.indicator_of_notMem hx]
        exact le_min (le_max_right _ _) zero_le_one
    have hg_sum : ∑ j ∈ Finset.range (N + 1), δ • g j = f := by
      ext x
      rw [FunLike.coe_sum]
      simp only [Finset.sum_apply, smul_apply, smul_eq_mul]
      have hterm : ∀ j : ℕ, δ * g j x = min (max (f x - (j : ℝ) * δ) 0) δ := fun j ↦ by
        change δ * min (max ((1 / δ) * (f x - (j : ℝ) * δ)) 0) 1 =
          min (max (f x - (j : ℝ) * δ) 0) δ
        rw [mul_min_of_nonneg _ _ hδ_pos.le, mul_max_of_nonneg _ _ hδ_pos.le,
          mul_zero, mul_one, ← mul_assoc, mul_one_div_cancel hδ_pos.ne', one_mul]
      simp_rw [hterm]
      rw [sum_range_min_max_sub (hf0 x) hδ_pos.le (N + 1), hM_eq]
      exact min_eq_left ((f.apply_le_norm x).trans (by dsimp [M]; linarith))
    have hpt : ∀ x : X, f x ≤ δ + ∑ j ∈ Finset.range (N + 1),
        δ * (V j : Set X).indicator 1 x := fun x ↦ by
      have hle_N : f x ≤ ((N + 1 : ℕ) : ℝ) * δ :=
        (f.apply_le_norm x).trans (by rw [hM_eq]; dsimp [M]; linarith)
      have hind_eq : ∀ j : ℕ,
          δ * (V j : Set X).indicator 1 x = if ((j : ℝ) + 1) * δ < f x then δ else 0 := fun j ↦ by
        by_cases hx : ((j : ℝ) + 1) * δ < f x <;> simp [V, hx]
      simpa [hind_eq] using le_add_sum_range_indicator_mul hδ_pos.le (N + 1) hle_N
    have hf_int : Integrable (fun x ↦ f x) μ :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    have hV_int : ∀ j : ℕ, Integrable (fun x ↦ δ * (V j : Set X).indicator 1 x) μ := fun j ↦
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator (V j).isOpen.measurableSet).const_mul δ
    have hsum_int : Integrable
        (fun x ↦ δ + ∑ j ∈ Finset.range (N + 1), δ * (V j : Set X).indicator 1 x) μ :=
      (MeasureTheory.integrable_const δ).add (MeasureTheory.integrable_finsetSum _ fun j _ ↦
        hV_int j)
    have hint_le := MeasureTheory.integral_mono hf_int hsum_int hpt
    have hsum_eval :
        ∫ x, (δ + ∑ j ∈ Finset.range (N + 1), δ * (V j : Set X).indicator 1 x) ∂μ =
        δ + ∑ j ∈ Finset.range (N + 1), δ * μ.real (V j) := by
      rw [MeasureTheory.integral_add (MeasureTheory.integrable_const δ)
        (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hV_int j),
        MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ hV_int j]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_indicator_one (V j).isOpen.measurableSet]
    have hΛ_ge : ∑ j ∈ Finset.range (N + 1), δ * μ.real (V j) ≤ Λ f := calc
      ∑ j ∈ Finset.range (N + 1), δ * μ.real (V j)
        ≤ ∑ j ∈ Finset.range (N + 1), δ * Λ (g j) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hopen (V j) (g j) (hg_ind j)) hδ_pos.le
      _ = ∑ j ∈ Finset.range (N + 1), Λ (δ • g j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
      _ = Λ (∑ j ∈ Finset.range (N + 1), δ • g j) := (map_sum Λ _ _).symm
      _ = Λ f := by rw [hg_sum]
    exact (hint_le.trans_eq hsum_eval).trans (add_le_add le_rfl hΛ_ge)
  have hlim : Tendsto (fun N : ℕ ↦ M / ((N : ℝ) + 1) + Λ f) atTop (𝓝 (0 + Λ f)) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
      tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hbound_N)

private lemma strictSupNorm_one_sub_le {X : Type*} [TopologicalSpace X] {v : X → ℝ}
    (hv : VanishesAtInfinity v) {f : X →ᵇ ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf01 : ∀ x : X, f x ∈ Icc (0 : ℝ) 1) (hfK : ∀ x : X, ε ≤ v x → f x = 1) :
    strictSupNorm v (1 - f) ≤ ε := by
  refine strictSupNorm_le (1 - f) hε fun x ↦ ?_
  rw [sub_apply, one_apply]
  by_cases hx : ε ≤ v x
  · simp [hfK x hx, hε]
  · have hvx : v x < ε := lt_of_not_ge hx
    have h01 : 0 ≤ 1 - f x := sub_nonneg.mpr (hf01 x).2
    have h11 : 1 - f x ≤ 1 := by linarith [(hf01 x).1]
    rw [abs_mul, abs_of_nonneg (hv.nonneg x), abs_of_nonneg h01]
    exact ((mul_le_mul_of_nonneg_right h11 (hv.nonneg x)).trans_eq (one_mul _)).trans hvx.le

private theorem exists_tauTight_borel_measure_of_strictlyContinuous
    {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1)
    (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃ μ : @MeasureTheory.Measure X (borel X),
      @MeasureTheory.IsProbabilityMeasure X (borel X) μ ∧
      @IsTightMeasureSet X (borel X) τ {μ} ∧
      ∀ f : X →ᵇ ℝ, Λ f = MeasureTheory.integral (μ := μ) (fun x ↦ f x) := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
  let lam := functionalTauContent hsub Λ
  let μ₀ := lam.thinMeasure
  let K : ℕ → Set X := fun n ↦ {x : X | 1 / ((n : ℝ) + 1) ≤ v x}
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦ hv.isCompact_superlevel (by positivity)
  let Kc : ℕ → Compacts X := fun n ↦ ⟨K n, hK_comp n⟩
  have hcompl_le : ∀ n : ℕ, μ₀ (K n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    let U : Opens X := ⟨(K n)ᶜ, (hK_comp n).isClosed.isOpen_compl⟩
    have hinner : lam.innerContent U ≤ 1 / ((n : ℝ) + 1) := by
      rw [lam.innerContent_def]
      refine csSup_le ⟨0, ⊥, by simp, lam.apply_bot.symm⟩ ?_
      rintro r ⟨L, hLU, rfl⟩
      obtain ⟨h, hh01, hhL, hhK⟩ := exists_continuous_sep_compacts_submetric hsub L.isCompact
        (hK_comp n) (Set.disjoint_left.mpr fun _ hxL hxK ↦ hLU hxL hxK)
      have hlam_L : lam L ≤ Λ h := functionalTauContent_le_of_le hsub Λ L fun x ↦ by
        by_cases hx : x ∈ (L : Set X) <;> simp [hx, hhL, (hh01 x).1]
      have hsn : strictSupNorm v h ≤ 1 / ((n : ℝ) + 1) := by
        refine strictSupNorm_le h (by positivity) fun x ↦ ?_
        by_cases hx : x ∈ K n
        · rw [hhK x hx, zero_mul, abs_zero]
          positivity
        · have hvx : v x < 1 / ((n : ℝ) + 1) := lt_of_not_ge hx
          rw [abs_mul, abs_of_nonneg (hv.nonneg x), abs_of_nonneg (hh01 x).1]
          exact ((mul_le_mul_of_nonneg_right (hh01 x).2 (hv.nonneg x)).trans_eq (one_mul _)).trans
            hvx.le
      exact hlam_L.trans ((le_abs_self _).trans ((hbound h).trans hsn))
    have hKc_thin : MeasurableSet[thinMeasurableSpace X] (K n)ᶜ :=
      (measurableSet_thin_of_isCompact (hK_comp n)).compl
    calc
      μ₀ (K n)ᶜ = lam.outerMeasure (U : Set X) := lam.thinMeasure_apply hKc_thin
      _ = ENNReal.ofReal (lam.innerContent U) := lam.outerMeasure_opens U
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hinner
  have hKc_lower : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ≤ lam (Kc n) := by
    intro n
    rw [functionalTauContent_apply]
    refine le_csInf (functionalContentSet_nonempty Λ (Kc n)) ?_
    rintro r ⟨f, hf, rfl⟩
    let f' : X →ᵇ ℝ := f ⊓ 1
    have hΛ_le : Λ f' ≤ Λ f := Λ.monotone' inf_le_left
    have hf'_01 : ∀ x : X, f' x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      have hfx0 : 0 ≤ f x := (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf x)
      exact ⟨le_min hfx0 zero_le_one, min_le_right _ _⟩
    have hf'_K : ∀ x ∈ K n, f' x = 1 := fun x hx ↦
      min_eq_right (by simpa [Kc, Set.indicator_of_mem hx] using hf x)
    have hsn : strictSupNorm v (1 - f') ≤ 1 / ((n : ℝ) + 1) :=
      strictSupNorm_one_sub_le hv (by positivity) hf'_01 hf'_K
    have h1_sub : 1 - Λ f' ≤ 1 / ((n : ℝ) + 1) := by
      rw [show 1 - Λ f' = Λ (1 - f') by rw [map_sub, h1]]
      exact (le_abs_self _).trans ((hbound (1 - f')).trans hsn)
    linarith
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    refine le_antisymm ?_ ?_
    · have htop : lam.innerContent ⊤ ≤ 1 := by
        rw [lam.innerContent_def]
        refine csSup_le ⟨0, ⊥, by simp, lam.apply_bot.symm⟩ ?_
        rintro r ⟨L, _, rfl⟩
        exact (functionalTauContent_le_map_one hsub Λ L).trans h1.le
      calc
        μ₀ Set.univ = lam.outerMeasure (⊤ : Opens X) := lam.thinMeasure_apply MeasurableSet.univ
        _ = ENNReal.ofReal (lam.innerContent ⊤) := lam.outerMeasure_opens ⊤
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal htop
        _ = 1 := ENNReal.ofReal_one
    · have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.tendsto_ofReal ?_
        simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_of_tendsto' hlim fun n ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (hKc_lower n)).trans
        ((lam.le_thinMeasure_compact (Kc n)).trans
          (MeasureTheory.measure_mono (Set.subset_univ _)))
  have hprob₀ : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) μ₀ := ⟨hμ₀_univ⟩
  have htight₀ : @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ₀} := by
    rw [@isTightMeasureSet_singleton_iff_ofReal X τ (thinMeasurableSpace X) μ₀]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨K N, hK_comp N, (hcompl_le N).trans (ENNReal.ofReal_le_ofReal hN.le)⟩
  obtain ⟨μ_tilde, hprob_tilde, hagree, htight_tilde, _, hradon, _, _⟩ :=
    exists_unique_tauRegular_tauRadon_extension hsub μ₀ hprob₀ htight₀
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hopen_le : ∀ U : Opens X, ∀ f : X →ᵇ ℝ,
      (∀ x : X, (U : Set X).indicator 1 x ≤ f x) → μ_tilde.real U ≤ Λ f := by
    intro U f hf
    have hμ_le_inner : μ_tilde U ≤ ENNReal.ofReal (lam.innerContent U) := by
      refine le_of_forall_lt fun r hr ↦ ?_
      obtain ⟨C, hCU, hCc, hrC⟩ := hradon.innerRegular U.isOpen.measurableSet r hr
      have hC_eq : μ_tilde C = lam.outerMeasure C :=
        (hagree C hCc).trans (lam.thinMeasure_apply (measurableSet_thin_of_isCompact hCc))
      have houter : lam.outerMeasure C ≤ ENNReal.ofReal (lam.innerContent U) :=
        (lam.outerMeasure.mono hCU).trans_eq (lam.outerMeasure_opens U)
      exact hrC.trans_le (hC_eq.symm ▸ houter)
    have hinner_le : lam.innerContent U ≤ Λ f := by
      rw [lam.innerContent_def]
      refine csSup_le ⟨0, ⊥, by simp, lam.apply_bot.symm⟩ ?_
      rintro r ⟨L, hLU, rfl⟩
      refine functionalTauContent_le_of_le hsub Λ L fun x ↦
        (Set.indicator_le_indicator_of_subset hLU (fun _ ↦ zero_le_one) x).trans (hf x)
    have hΛ_nn : 0 ≤ Λ f := Λ.map_nonneg fun x ↦
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hf x)
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hΛ_nn
      (hμ_le_inner.trans (ENNReal.ofReal_le_ofReal hinner_le))
  have hnonneg_le : ∀ f : X →ᵇ ℝ, (∀ x : X, 0 ≤ f x) → ∫ x, f x ∂μ_tilde ≤ Λ f :=
    fun f hf0 ↦ integral_le_of_open_le Λ μ_tilde hopen_le hf0
  refine ⟨μ_tilde, hprob_tilde, htight_tilde, fun f ↦ ?_⟩
  have hconst_eq : BoundedContinuousFunction.const X ‖f‖ = ‖f‖ • (1 : X →ᵇ ℝ) := by
    ext x
    simp
  have hf_int : Integrable (fun x ↦ f x) μ_tilde :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have hc_int : Integrable (fun _ : X ↦ ‖f‖) μ_tilde := MeasureTheory.integrable_const ‖f‖
  have h1_le := hnonneg_le (f + BoundedContinuousFunction.const X ‖f‖)
    (BoundedContinuousFunction.add_norm_nonneg f)
  have hint1 : ∫ x, (f + BoundedContinuousFunction.const X ‖f‖) x ∂μ_tilde =
      (∫ x, f x ∂μ_tilde) + ‖f‖ := by
    simp only [add_apply, BoundedContinuousFunction.const_apply]
    rw [MeasureTheory.integral_add hf_int hc_int, MeasureTheory.integral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul]
  rw [hint1, map_add, hconst_eq, map_smul, smul_eq_mul, h1, mul_one] at h1_le
  have h2_le := hnonneg_le (BoundedContinuousFunction.const X ‖f‖ - f)
    (BoundedContinuousFunction.norm_sub_nonneg f)
  have hint2 : ∫ x, (BoundedContinuousFunction.const X ‖f‖ - f) x ∂μ_tilde =
      ‖f‖ - ∫ x, f x ∂μ_tilde := by
    simp only [sub_apply, BoundedContinuousFunction.const_apply]
    rw [MeasureTheory.integral_sub hc_int hf_int, MeasureTheory.integral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul]
  rw [hint2, map_sub, hconst_eq, map_smul, smul_eq_mul, h1, mul_one] at h2_le
  linarith

/-- Converse direction of Theorem `\ref{main}`: every normalized positive linear functional
`Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ` that is strictly `τ`-continuous is represented by a `τ`-tight Borel
probability measure on `X`. -/
theorem exists_tauTight_measure_of_strictlyContinuous
    {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [m : MeasurableSpace X] [hb : BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1)
    (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃ μ : MeasureTheory.Measure X,
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsTightMeasureSet {μ} ∧
      ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ := by
  have hbm : m = borel X := hb.measurable_eq
  clear hb
  subst hbm
  exact exists_tauTight_borel_measure_of_strictlyContinuous hsub Λ h1 hcont

/-- Equality between the Halmos content `functionalTauContent hsub Λ` and its representing
`τ`-tight Borel probability measure `μ` on all compact sets (cf. lines 363–365). -/
theorem functionalTauContent_eq_measure
    {X : Type*} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hrep : ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ) (K : Compacts X) :
    functionalTauContent hsub Λ K = μ.real K := by
  have ht2 : T2Space X := hsub.t2Space
  have hK_meas : MeasurableSet (K : Set X) := K.isCompact.isClosed.measurableSet
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf_mem, hf_anti, hf_tendsto⟩ :=
      exists_antitone_continuous_tendsto_indicator_compact hsub K.isCompact
    have hge : ∀ n : ℕ, ∀ x : X, (K : Set X).indicator 1 x ≤ f n x := fun n x ↦
      le_of_tendsto (hf_tendsto x)
        (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hf_anti n m hm x⟩)
    have hlam_le : ∀ n : ℕ, functionalTauContent hsub Λ K ≤ ∫ x, f n x ∂μ := fun n ↦
      (functionalTauContent_le_of_le hsub Λ K (hge n)).trans_eq (hrep (f n))
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x, f n x ∂μ) atTop
        (𝓝 (∫ x, (K : Set X).indicator 1 x ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (f n).continuous.aestronglyMeasurable)
        (MeasureTheory.integrable_const (1 : ℝ))
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall hf_tendsto)
      rw [Real.norm_of_nonneg (hf_mem n x).1]
      exact (hf_mem n x).2
    rw [MeasureTheory.integral_indicator_one hK_meas] at hlim
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hlam_le)
  · rw [functionalTauContent_apply]
    refine le_csInf (functionalContentSet_nonempty Λ K) ?_
    rintro r ⟨f, hf, rfl⟩
    rw [hrep f, ← MeasureTheory.integral_indicator_one hK_meas]
    have h1_int : Integrable (fun x ↦ (K : Set X).indicator 1 x) μ :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator hK_meas
    have hf_int : Integrable (fun x ↦ f x) μ :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    exact MeasureTheory.integral_mono h1_int hf_int hf

/-- **Theorem `\ref{main}`** (Riesz representation in submetric spaces): a normalized positive
linear functional `Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ` is represented by a `τ`-tight Borel probability measure
if and only if `Λ` is continuous in the strict `τ`-topology. -/
theorem riesz_representation_submetric
    {X : Type*} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    (∃ μ : MeasureTheory.Measure X,
      MeasureTheory.IsProbabilityMeasure μ ∧ IsTightMeasureSet {μ} ∧
      ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ) ↔
      IsStrictlyContinuous (fun f ↦ Λ f) := by
  constructor
  · rintro ⟨μ, hprob, htight, hrep⟩
    have hsc := strictlyContinuous_of_tauTight μ hprob htight
    simpa [show (fun f : X →ᵇ ℝ ↦ ∫ x, f x ∂μ) = (fun f ↦ Λ f) from
      funext fun f ↦ (hrep f).symm] using hsc
  · intro hcont
    exact exists_tauTight_measure_of_strictlyContinuous hsub Λ h1 hcont

/-- **Theorem `\ref{main}` (existence and uniqueness)**: every strictly `τ`-continuous normalized
positive linear functional on `X →ᵇ ℝ` is represented by a unique `τ`-tight Borel probability
measure on the submetric space `(X, τ)`. -/
theorem riesz_representation_submetric_existsUnique
    {X : Type*} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1)
    (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃! μ : MeasureTheory.Measure X,
      MeasureTheory.IsProbabilityMeasure μ ∧ IsTightMeasureSet {μ} ∧
      ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ := by
  obtain ⟨μ, hprob, htight, hrep⟩ :=
    exists_tauTight_measure_of_strictlyContinuous hsub Λ h1 hcont
  refine ⟨μ, ⟨hprob, htight, hrep⟩, ?_⟩
  rintro ν ⟨hν_prob, -, hν_rep⟩
  exact (measure_eq_of_isTight_forall_integral_eq hsub μ ν htight fun f ↦
    (hrep f).symm.trans (hν_rep f)).symm

/-! ### Canonical submetric topology (Remark `\ref{rem:Kiiski}`) -/

private lemma borel_canonicalSubmetricTopology_le_borel
    (X : Type*) [τ : TopologicalSpace X] :
    @borel X (canonicalSubmetricTopology X) ≤ @borel X τ := by
  refine MeasurableSpace.generateFrom_le
    fun U (hU : @IsOpen X (canonicalSubmetricTopology X) U) ↦ ?_
  have hU_tau : @IsOpen X τ U := le_canonicalSubmetricTopology X U hU
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hU_tau.measurableSet

private lemma canonical_compl_measure_le {X : Type*} [τ_c : TopologicalSpace X]
    (hsub_c : IsSubmetricSpace X) (μ_c : @MeasureTheory.Measure X (borel X))
    (htight_c : @IsTightMeasureSet X (borel X) τ_c {μ_c})
    (hprob_c : @MeasureTheory.IsProbabilityMeasure X (borel X) μ_c)
    {K : Set X} (hKc : IsCompact K) (ε : ℝ)
    (hint : ∀ h_c : X →ᵇ ℝ, (∀ x : X, h_c x ∈ Icc (0 : ℝ) 1) → (∀ x ∈ K, h_c x = 0) →
      @MeasureTheory.integral X ℝ _ _ (borel X) μ_c (fun x ↦ h_c x) ≤ ε) :
    μ_c Kᶜ ≤ ENNReal.ofReal ε := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : MeasureTheory.IsProbabilityMeasure μ_c := hprob_c
  have _ : T2Space X := hsub_c.t2Space
  have hrad_c : μ_c.InnerRegular := innerRegular_of_isTight hsub_c μ_c htight_c
  have hKc_open : IsOpen Kᶜ := (@IsCompact.isClosed X τ_c hsub_c.t2Space K hKc).isOpen_compl
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨L, hLK, hLc, hrL⟩ := hrad_c.innerRegular hKc_open.measurableSet r hr
  obtain ⟨h_c, hh01, hhL, hhK⟩ := exists_continuous_sep_compacts_submetric hsub_c hLc hKc
    (Set.disjoint_left.mpr fun _ hxL hxK ↦ hLK hxL hxK)
  have hL_meas : MeasurableSet L := hLc.isClosed.measurableSet
  have h1_int : Integrable (fun x ↦ L.indicator 1 x) μ_c :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hL_meas
  have hc_int : Integrable (fun x ↦ h_c x) μ_c :=
    Integrable.of_bound h_c.continuous.aestronglyMeasurable ‖h_c‖
      (Filter.Eventually.of_forall fun x ↦ h_c.norm_coe_le_norm x)
  have hind_le : ∀ x : X, L.indicator 1 x ≤ h_c x := fun x ↦ by
    by_cases hx : x ∈ L <;> simp [hx, hhL, (hh01 x).1]
  have hμL_real : μ_c.real L ≤ ε := by
    rw [← MeasureTheory.integral_indicator_one hL_meas]
    exact (MeasureTheory.integral_mono h1_int hc_int hind_le).trans (hint h_c hh01 hhK)
  rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ_c L)] at hrL
  exact hrL.trans_le (ENNReal.ofReal_le_ofReal hμL_real)

private lemma trim_eq_of_canonical_tight_integral {X : Type*}
    [τ_c : TopologicalSpace X] (hsub_c : IsSubmetricSpace X) {m : MeasurableSpace X}
    (hle : borel X ≤ m) (μ : @MeasureTheory.Measure X m)
    (hprob_m : @MeasureTheory.IsProbabilityMeasure X m μ)
    (hcompact_tight : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε)
    (μ_c : @MeasureTheory.Measure X (borel X))
    (hprob_c : @MeasureTheory.IsProbabilityMeasure X (borel X) μ_c)
    (hint : ∀ g : X →ᵇ ℝ,
      @MeasureTheory.integral X ℝ _ _ m μ (fun x ↦ g x) =
        @MeasureTheory.integral X ℝ _ _ (borel X) μ_c (fun x ↦ g x)) :
    μ.trim hle = μ_c := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : MeasureTheory.IsProbabilityMeasure μ_c := hprob_c
  have hprob_trim : MeasureTheory.IsProbabilityMeasure (μ.trim hle) := ⟨by
    rw [MeasureTheory.trim_measurableSet_eq hle MeasurableSet.univ]
    exact @MeasureTheory.measure_univ X m μ hprob_m⟩
  have htight_trim : IsTightMeasureSet {μ.trim hle} := by
    rw [isTightMeasureSet_singleton_iff_ofReal]
    intro ε hε
    obtain ⟨K, hKc, hKμ⟩ := hcompact_tight ε hε
    refine ⟨K, hKc, ?_⟩
    have hK_meas : MeasurableSet K :=
      (@IsCompact.isClosed X τ_c hsub_c.t2Space K hKc).measurableSet
    rw [MeasureTheory.trim_measurableSet_eq hle hK_meas.compl]
    exact hKμ
  refine measure_eq_of_isTight_forall_integral_eq hsub_c (μ.trim hle) μ_c htight_trim ?_
  intro g
  have hg_meas : @StronglyMeasurable X ℝ _ (borel X) (fun x ↦ g x) :=
    g.continuous.stronglyMeasurable
  rw [← MeasureTheory.integral_trim hle hg_meas, hint g]

/-- **Remark `\ref{rem:Kiiski}` (tightness upgrade)**: if `(X, τ)` is submetric, `Λ` is strictly
`τ`-continuous, and `μ_c` is a `τ_c`-tight Borel probability measure on `(X, τ_c)` representing
`Λ`, then `μ_c` is automatically `τ`-tight. -/
theorem isTight_of_canonicalSubmetric_tight_rep
    {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f))
    (μ_c : @MeasureTheory.Measure X (@borel X (canonicalSubmetricTopology X)))
    (hprob_c :
      @MeasureTheory.IsProbabilityMeasure X (@borel X (canonicalSubmetricTopology X)) μ_c)
    (htight_c :
      @IsTightMeasureSet X (@borel X (canonicalSubmetricTopology X))
        (canonicalSubmetricTopology X) {μ_c})
    (hrep_c : ∀ f : X →ᵇ ℝ, Λ f = MeasureTheory.integral (μ := μ_c) (fun x ↦ f x)) :
    @IsTightMeasureSet X (@borel X (canonicalSubmetricTopology X)) τ {μ_c} := by
  have hsub_c : @IsSubmetricSpace X (canonicalSubmetricTopology X) :=
    isSubmetricSpace_canonicalSubmetricTopology hsub
  obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
  let K : ℕ → Set X := fun n ↦ {x : X | 1 / ((n : ℝ) + 1) ≤ v x}
  have hK_tau : ∀ n : ℕ, IsCompact (K n) := fun n ↦ hv.isCompact_superlevel (by positivity)
  have hK_c : ∀ n : ℕ, @IsCompact X (canonicalSubmetricTopology X) (K n) := fun n ↦
    @VanishesAtInfinity.isCompact_superlevel X (canonicalSubmetricTopology X) v
      hv.canonicalSubmetricTopology _ (by positivity)
  rw [@isTightMeasureSet_singleton_iff_ofReal X τ (@borel X (canonicalSubmetricTopology X)) μ_c]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨K N, hK_tau N, le_trans ?_ (ENNReal.ofReal_le_ofReal hN.le)⟩
  refine @canonical_compl_measure_le X (canonicalSubmetricTopology X) hsub_c μ_c htight_c
    hprob_c (K N) (hK_c N) (1 / ((N : ℝ) + 1)) ?_
  intro h_c hh01 hhK
  let h_tau : X →ᵇ ℝ := (boundedContinuousFunctionCanonicalEquiv X).symm h_c
  have hh_eq : ∀ x : X, h_tau x = h_c x := fun x ↦
    boundedContinuousFunctionCanonicalEquiv_symm_apply h_c x
  have h_eq_int :
      @MeasureTheory.integral X ℝ _ _ (@borel X (canonicalSubmetricTopology X)) μ_c
        (fun x ↦ h_c x) = MeasureTheory.integral (μ := μ_c) (fun x ↦ h_tau x) := by
    simp only [hh_eq]
  calc
    @MeasureTheory.integral X ℝ _ _ (@borel X (canonicalSubmetricTopology X)) μ_c (fun x ↦ h_c x)
      = MeasureTheory.integral (μ := μ_c) (fun x ↦ h_tau x) := h_eq_int
    _ = Λ h_tau := (hrep_c h_tau).symm
    _ ≤ |Λ h_tau| := le_abs_self _
    _ ≤ strictSupNorm v h_tau := hbound h_tau
    _ ≤ 1 / ((N : ℝ) + 1) := by
      refine strictSupNorm_le h_tau (by positivity) fun x ↦ ?_
      rw [hh_eq x]
      by_cases hx : x ∈ K N
      · rw [hhK x hx, zero_mul, abs_zero]
        positivity
      · have hvx : v x < 1 / ((N : ℝ) + 1) := lt_of_not_ge hx
        have hx0 : 0 ≤ h_c x := (hh01 x).1
        rw [abs_mul, abs_of_nonneg (hv.nonneg x), abs_of_nonneg hx0]
        exact ((mul_le_mul_of_nonneg_right (hh01 x).2 (hv.nonneg x)).trans_eq
          (one_mul _)).trans hvx.le

/-- **Remark `\ref{rem:Kiiski}` (full statement)**: under the hypotheses of
`isTight_of_canonicalSubmetric_tight_rep`, `μ_c` is `τ`-tight and extends uniquely to a `τ`-tight
Borel probability measure `μ` on `(X, τ)` representing `Λ`. -/
theorem tauTight_of_canonicalSubmetric_tight_rep
    {X : Type*} [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [m : MeasurableSpace X] [hb : BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f))
    (μ_c : @MeasureTheory.Measure X (@borel X (canonicalSubmetricTopology X)))
    (hprob_c :
      @MeasureTheory.IsProbabilityMeasure X (@borel X (canonicalSubmetricTopology X)) μ_c)
    (htight_c :
      @IsTightMeasureSet X (@borel X (canonicalSubmetricTopology X))
        (canonicalSubmetricTopology X) {μ_c})
    (hrep_c : ∀ f : X →ᵇ ℝ, Λ f = MeasureTheory.integral (μ := μ_c) (fun x ↦ f x)) :
    @IsTightMeasureSet X (@borel X (canonicalSubmetricTopology X)) τ {μ_c} ∧
      ∃! μ : MeasureTheory.Measure X,
        MeasureTheory.IsProbabilityMeasure μ ∧ IsTightMeasureSet {μ} ∧
        (∀ B : Set X, MeasurableSet[@borel X (canonicalSubmetricTopology X)] B → μ B = μ_c B) ∧
        ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ := by
  have htight_tau :=
    isTight_of_canonicalSubmetric_tight_rep hsub Λ hcont μ_c hprob_c htight_c hrep_c
  refine ⟨htight_tau, ?_⟩
  have h1 : Λ 1 = 1 := by
    have h := hrep_c 1
    let _ : MeasurableSpace X := @borel X (canonicalSubmetricTopology X)
    have _ : MeasureTheory.IsProbabilityMeasure μ_c := hprob_c
    have hfun : (fun x : X ↦ (1 : X →ᵇ ℝ) x) = fun _ ↦ (1 : ℝ) := by ext x; simp
    rw [hfun, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one, mul_one] at h
    exact h
  obtain ⟨μ, hprob, htight, hrep⟩ :=
    exists_tauTight_measure_of_strictlyContinuous hsub Λ h1 hcont
  have hle_borel : @borel X (canonicalSubmetricTopology X) ≤ m := by
    rw [hb.measurable_eq]
    exact borel_canonicalSubmetricTopology_le_borel X
  have htrim_eq : μ.trim hle_borel = μ_c := by
    refine @trim_eq_of_canonical_tight_integral X (canonicalSubmetricTopology X)
      (isSubmetricSpace_canonicalSubmetricTopology hsub) m hle_borel μ hprob ?_ μ_c hprob_c ?_
    · intro ε hε
      obtain ⟨K, hKc_tau, hKμ⟩ := (isTightMeasureSet_singleton_iff_ofReal μ).mp htight ε hε
      refine ⟨K, ?_, hKμ⟩
      simpa using @IsCompact.image X X τ (canonicalSubmetricTopology X) K id hKc_tau
        ((@continuous_id_iff_le X τ (canonicalSubmetricTopology X)).mpr
          (le_canonicalSubmetricTopology X))
    · intro g
      let g_tau : X →ᵇ ℝ := (boundedContinuousFunctionCanonicalEquiv X).symm g
      have hg_eq : (fun x ↦ g x) = fun x ↦ g_tau x := funext fun x ↦
        (boundedContinuousFunctionCanonicalEquiv_symm_apply g x).symm
      change @MeasureTheory.integral X ℝ _ _ m μ (fun x ↦ g x) =
        @MeasureTheory.integral X ℝ _ _ (@borel X (canonicalSubmetricTopology X)) μ_c
          (fun x ↦ g x)
      rw [hg_eq, ← hrep g_tau, hrep_c g_tau]
  have hext : ∀ B : Set X, MeasurableSet[@borel X (canonicalSubmetricTopology X)] B →
      μ B = μ_c B := fun B hB ↦ by
    rw [← htrim_eq]
    exact (MeasureTheory.trim_measurableSet_eq hle_borel hB).symm
  refine ⟨μ, ⟨hprob, htight, hext, hrep⟩, ?_⟩
  rintro ν ⟨hν_prob, -, hν_ext, hν_rep⟩
  exact (measure_eq_of_isTight_forall_integral_eq hsub μ ν htight fun f ↦
    (hrep f).symm.trans (hν_rep f)).symm

/-! ### Signed strictly continuous functionals (vector lattice decomposition) -/

private def rieszKantorovichSet {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (f : X →ᵇ ℝ) : Set ℝ :=
  {r : ℝ | ∃ g : X →ᵇ ℝ, 0 ≤ g ∧ g ≤ f ∧ r = Λ g}

private lemma rieszKantorovichSet_nonempty {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {f : X →ᵇ ℝ} (hf : 0 ≤ f) :
    (rieszKantorovichSet Λ f).Nonempty :=
  ⟨0, 0, le_rfl, hf, (map_zero Λ).symm⟩

private lemma strictSupNorm_mono_of_nonneg {X : Type*} [TopologicalSpace X] {v : X → ℝ}
    (hv : VanishesAtInfinity v) {g f : X →ᵇ ℝ} (hg0 : 0 ≤ g) (hgf : g ≤ f) :
    strictSupNorm v g ≤ strictSupNorm v f := by
  refine strictSupNorm_le g (strictSupNorm_nonneg hv.bddAbove hv.nonneg f) fun x ↦ ?_
  have hvx0 : 0 ≤ v x := hv.nonneg x
  have hgx0 : 0 ≤ g x := hg0 x
  rw [abs_mul, abs_of_nonneg hgx0, abs_of_nonneg hvx0]
  exact (mul_le_mul_of_nonneg_right (hgf x) hvx0).trans
    ((le_abs_self _).trans (abs_mul_le_strictSupNorm hv f x))

private lemma rieszKantorovichSet_bddAbove {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g) (f : X →ᵇ ℝ) :
    BddAbove (rieszKantorovichSet Λ f) := by
  refine ⟨strictSupNorm v f, ?_⟩
  rintro r ⟨g, hg0, hgf, rfl⟩
  exact (le_abs_self _).trans ((hbound g).trans (strictSupNorm_mono_of_nonneg hv hg0 hgf))

private def rieszKantorovichAux {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (f : X →ᵇ ℝ) : ℝ :=
  sSup (rieszKantorovichSet Λ f)

private lemma rieszKantorovichAux_nonneg {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g) {f : X →ᵇ ℝ} (hf : 0 ≤ f) :
    0 ≤ rieszKantorovichAux Λ f :=
  le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound f) ⟨0, le_rfl, hf, (map_zero Λ).symm⟩

private lemma rieszKantorovichAux_zero {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g) :
    rieszKantorovichAux Λ 0 = 0 := by
  refine le_antisymm ?_ (rieszKantorovichAux_nonneg Λ hv hbound le_rfl)
  refine csSup_le (rieszKantorovichSet_nonempty Λ le_rfl) ?_
  rintro r ⟨g, hg0, hg_le, rfl⟩
  rw [le_antisymm hg_le hg0, map_zero]

private lemma rieszKantorovichAux_le_strictSupNorm {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g) {f : X →ᵇ ℝ} (hf : 0 ≤ f) :
    rieszKantorovichAux Λ f ≤ strictSupNorm v f :=
  csSup_le (rieszKantorovichSet_nonempty Λ hf) fun _ ⟨_, hg0, hgf, hr⟩ ↦
    hr ▸ (le_abs_self _).trans ((hbound _).trans (strictSupNorm_mono_of_nonneg hv hg0 hgf))

private lemma rieszKantorovichAux_add {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g)
    {f₁ f₂ : X →ᵇ ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    rieszKantorovichAux Λ (f₁ + f₂) =
      rieszKantorovichAux Λ f₁ + rieszKantorovichAux Λ f₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (rieszKantorovichSet_nonempty Λ (add_nonneg hf₁ hf₂)) ?_
    rintro r ⟨g, hg0, hgf, rfl⟩
    let g₁ : X →ᵇ ℝ := g ⊓ f₁
    let g₂ : X →ᵇ ℝ := g - g₁
    have hg₁0 : 0 ≤ g₁ := le_inf hg0 hf₁
    have hg₂0 : 0 ≤ g₂ := sub_nonneg.mpr inf_le_left
    have hg₂f₂ : g₂ ≤ f₂ := fun x ↦ by
      change g x - min (g x) (f₁ x) ≤ f₂ x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]
        exact hf₂ x
      · rw [min_eq_right h]
        have hsum : g x ≤ f₁ x + f₂ x := hgf x
        linarith
    have hadd_g : g = g₁ + g₂ := by ring
    rw [hadd_g, map_add]
    exact add_le_add
      (le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound f₁) ⟨g₁, hg₁0, inf_le_right, rfl⟩)
      (le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound f₂) ⟨g₂, hg₂0, hg₂f₂, rfl⟩)
  · have hstep : ∀ g₁ : X →ᵇ ℝ, 0 ≤ g₁ → g₁ ≤ f₁ →
        Λ g₁ ≤ rieszKantorovichAux Λ (f₁ + f₂) - rieszKantorovichAux Λ f₂ := by
      intro g₁ hg₁0 hg₁f₁
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine csSup_le (rieszKantorovichSet_nonempty Λ hf₂) ?_
      rintro r₂ ⟨g₂, hg₂0, hg₂f₂, rfl⟩
      rw [le_sub_iff_add_le, add_comm, ← map_add]
      exact le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound (f₁ + f₂))
        ⟨g₁ + g₂, add_nonneg hg₁0 hg₂0, add_le_add hg₁f₁ hg₂f₂, rfl⟩
    refine le_sub_iff_add_le.mp (csSup_le (rieszKantorovichSet_nonempty Λ hf₁) ?_)
    rintro r₁ ⟨g₁, hg₁0, hg₁f₁, rfl⟩
    exact hstep g₁ hg₁0 hg₁f₁

private lemma bcf_smul_nonneg {X : Type*} [TopologicalSpace X] {a : ℝ} {g : X →ᵇ ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) : 0 ≤ a • g := fun x ↦ by
  have hgx : 0 ≤ g x := hg x
  change 0 ≤ a * g x
  exact mul_nonneg ha hgx

private lemma rieszKantorovichAux_smul {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g)
    {c : ℝ} (hc : 0 ≤ c) {f : X →ᵇ ℝ} (hf : 0 ≤ f) :
    rieszKantorovichAux Λ (c • f) = c * rieszKantorovichAux Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, zero_mul]
    exact rieszKantorovichAux_zero Λ hv hbound
  · refine le_antisymm ?_ ?_
    · refine csSup_le (rieszKantorovichSet_nonempty Λ (bcf_smul_nonneg hc hf)) ?_
      rintro r ⟨g, hg0, hgf, rfl⟩
      have hcinvf : c⁻¹ • g ≤ f := fun x ↦ by
        change c⁻¹ * g x ≤ f x
        have hgfx : g x ≤ c * f x := hgf x
        rw [← div_eq_inv_mul, div_le_iff₀ hc_pos]
        linarith
      have hle := le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound f)
        ⟨c⁻¹ • g, bcf_smul_nonneg (inv_nonneg.mpr hc) hg0, hcinvf, rfl⟩
      rw [map_smul, smul_eq_mul] at hle
      exact (inv_mul_le_iff₀ hc_pos).mp hle
    · have hinv : rieszKantorovichAux Λ f ≤ c⁻¹ * rieszKantorovichAux Λ (c • f) := by
        refine csSup_le (rieszKantorovichSet_nonempty Λ hf) ?_
        rintro r ⟨g, hg0, hgf, rfl⟩
        have hcgf : c • g ≤ c • f := fun x ↦ by
          change c * g x ≤ c * f x
          exact mul_le_mul_of_nonneg_left (hgf x) hc
        have hle := le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound (c • f))
          ⟨c • g, bcf_smul_nonneg hc hg0, hcgf, rfl⟩
        rw [map_smul, smul_eq_mul] at hle
        exact (le_inv_mul_iff₀ hc_pos).mpr hle
      calc
        c * rieszKantorovichAux Λ f
          ≤ c * (c⁻¹ * rieszKantorovichAux Λ (c • f)) := mul_le_mul_of_nonneg_left hinv hc
        _ = rieszKantorovichAux Λ (c • f) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

private lemma rieszKantorovichAux_pos_sub {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) {v : X → ℝ} (hv : VanishesAtInfinity v)
    (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g)
    {f a b : X →ᵇ ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfab : f = a - b) :
    rieszKantorovichAux Λ f⁺ - rieszKantorovichAux Λ f⁻ =
      rieszKantorovichAux Λ a - rieszKantorovichAux Λ b := by
  have heq : f⁺ + b = a + f⁻ := by
    rw [← sub_eq_sub_iff_add_eq_add, posPart_sub_negPart, hfab]
  have hadd := congrArg (rieszKantorovichAux Λ) heq
  rw [rieszKantorovichAux_add Λ hv hbound (posPart_nonneg f) hb,
    rieszKantorovichAux_add Λ hv hbound ha (negPart_nonneg f)] at hadd
  linarith

/-- Positive part `Λ⁺` of a strictly `τ`-continuous linear functional `Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ`
defined via the Riesz–Kantorovich formula `Λ⁺(f) = Λ⁺(f⁺) - Λ⁺(f⁻)`. -/
def posPartFunctional {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    (X →ᵇ ℝ) →ₚ[ℝ] ℝ :=
  let h := (isStrictlyContinuous_iff _).mp hcont
  let v := h.choose
  let hv := h.choose_spec.1
  let hbound := h.choose_spec.2
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ rieszKantorovichAux Λ f⁺ - rieszKantorovichAux Λ f⁻
      map_add' := fun f₁ f₂ ↦ by
        have hp₁ : 0 ≤ f₁⁺ := posPart_nonneg f₁
        have hn₁ : 0 ≤ f₁⁻ := negPart_nonneg f₁
        have hp₂ : 0 ≤ f₂⁺ := posPart_nonneg f₂
        have hn₂ : 0 ≤ f₂⁻ := negPart_nonneg f₂
        have hsub_eq : f₁ + f₂ = (f₁⁺ + f₂⁺) - (f₁⁻ + f₂⁻) := by
          conv_lhs => rw [← posPart_sub_negPart f₁, ← posPart_sub_negPart f₂]
          ring
        rw [rieszKantorovichAux_pos_sub Λ hv hbound (add_nonneg hp₁ hp₂) (add_nonneg hn₁ hn₂)
          hsub_eq, rieszKantorovichAux_add Λ hv hbound hp₁ hp₂,
          rieszKantorovichAux_add Λ hv hbound hn₁ hn₂]
        ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hp : 0 ≤ f⁺ := posPart_nonneg f
        have hn : 0 ≤ f⁻ := negPart_nonneg f
        rcases le_total 0 c with hc | hc
        · have hsub_eq : c • f = (c • f⁺) - (c • f⁻) := by
            conv_lhs => rw [← posPart_sub_negPart f]
            rw [smul_sub]
          rw [rieszKantorovichAux_pos_sub Λ hv hbound (bcf_smul_nonneg hc hp)
            (bcf_smul_nonneg hc hn) hsub_eq, rieszKantorovichAux_smul Λ hv hbound hc hp,
            rieszKantorovichAux_smul Λ hv hbound hc hn]
          ring
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          have hsub_eq : c • f = ((-c) • f⁻) - ((-c) • f⁺) := by
            conv_lhs => rw [← posPart_sub_negPart f]
            rw [smul_sub, neg_smul, neg_smul]
            ring
          rw [rieszKantorovichAux_pos_sub Λ hv hbound (bcf_smul_nonneg hnc hn)
            (bcf_smul_nonneg hnc hp) hsub_eq, rieszKantorovichAux_smul Λ hv hbound hnc hn,
            rieszKantorovichAux_smul Λ hv hbound hnc hp]
          ring }
    fun f hf ↦ by
      change 0 ≤ rieszKantorovichAux Λ f⁺ - rieszKantorovichAux Λ f⁻
      rw [posPart_eq_self.mpr hf, negPart_eq_zero.mpr hf,
        rieszKantorovichAux_zero Λ hv hbound, sub_zero]
      exact rieszKantorovichAux_nonneg Λ hv hbound hf

/-- Evaluation formula for `posPartFunctional`. -/
theorem posPartFunctional_apply {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) (f : X →ᵇ ℝ) :
    posPartFunctional Λ hcont f =
      sSup {r : ℝ | ∃ g : X →ᵇ ℝ, 0 ≤ g ∧ g ≤ f⁺ ∧ r = Λ g} -
        sSup {r : ℝ | ∃ g : X →ᵇ ℝ, 0 ≤ g ∧ g ≤ f⁻ ∧ r = Λ g} := by
  unfold posPartFunctional
  rfl

private lemma posPartFunctional_eq_rieszKantorovichAux {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) (f : X →ᵇ ℝ) :
    posPartFunctional Λ hcont f = rieszKantorovichAux Λ f⁺ - rieszKantorovichAux Λ f⁻ := by
  unfold posPartFunctional
  rfl

/-- On nonnegative `f`, `posPartFunctional Λ hcont f` dominates `Λ f`. -/
theorem le_posPartFunctional_of_nonneg {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f))
    {f : X →ᵇ ℝ} (hf : 0 ≤ f) :
    Λ f ≤ posPartFunctional Λ hcont f := by
  obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
  rw [posPartFunctional_eq_rieszKantorovichAux, posPart_eq_self.mpr hf, negPart_eq_zero.mpr hf,
    rieszKantorovichAux_zero Λ hv hbound, sub_zero]
  exact le_csSup (rieszKantorovichSet_bddAbove Λ hv hbound f) ⟨f, hf, le_rfl, rfl⟩

/-- Negative part `Λ⁻ = Λ⁺ - Λ` of a strictly `τ`-continuous linear functional `Λ`. -/
def negPartFunctional {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    (X →ᵇ ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((posPartFunctional Λ hcont).toLinearMap - Λ)
    fun _ hf ↦ sub_nonneg.mpr (le_posPartFunctional_of_nonneg Λ hcont hf)

/-- Evaluation formula for `negPartFunctional`. -/
@[simp]
theorem negPartFunctional_apply {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) (f : X →ᵇ ℝ) :
    negPartFunctional Λ hcont f = posPartFunctional Λ hcont f - Λ f := by
  unfold negPartFunctional
  rfl

/-- Jordan decomposition identity `Λ⁺ f - Λ⁻ f = Λ f`. -/
theorem posPartFunctional_sub_negPartFunctional {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) (f : X →ᵇ ℝ) :
    posPartFunctional Λ hcont f - negPartFunctional Λ hcont f = Λ f := by
  rw [negPartFunctional_apply]
  ring

private lemma abs_posPartFunctional_le_strictSupNorm {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f))
    {v : X → ℝ} (hv : VanishesAtInfinity v) (hbound : ∀ g : X →ᵇ ℝ, |Λ g| ≤ strictSupNorm v g)
    (f : X →ᵇ ℝ) :
    |posPartFunctional Λ hcont f| ≤ strictSupNorm v f := by
  have hp_nn : 0 ≤ rieszKantorovichAux Λ f⁺ :=
    rieszKantorovichAux_nonneg Λ hv hbound (posPart_nonneg f)
  have hn_nn : 0 ≤ rieszKantorovichAux Λ f⁻ :=
    rieszKantorovichAux_nonneg Λ hv hbound (negPart_nonneg f)
  have hpart_le : ∀ {g : X →ᵇ ℝ}, 0 ≤ g → (∀ x, g x ≤ |f x|) →
      rieszKantorovichAux Λ g ≤ strictSupNorm v f := fun {g} hg0 hgf ↦ by
    refine (rieszKantorovichAux_le_strictSupNorm Λ hv hbound hg0).trans ?_
    refine strictSupNorm_le g (strictSupNorm_nonneg hv.bddAbove hv.nonneg f) fun x ↦ ?_
    have hvx : 0 ≤ v x := hv.nonneg x
    have hgx : 0 ≤ g x := hg0 x
    rw [abs_mul, abs_of_nonneg hgx, abs_of_nonneg hvx]
    exact (mul_le_mul_of_nonneg_right (hgf x) hvx).trans
      (by rw [← abs_of_nonneg hvx, ← abs_mul]; exact abs_mul_le_strictSupNorm hv f x)
  have hp_le := hpart_le (posPart_nonneg f) fun x ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hn_le := hpart_le (negPart_nonneg f) fun x ↦ max_le (neg_le_abs _) (abs_nonneg _)
  rw [posPartFunctional_eq_rieszKantorovichAux, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The positive part `posPartFunctional Λ hcont` is strictly `τ`-continuous. -/
theorem isStrictlyContinuous_posPartFunctional {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    IsStrictlyContinuous (fun f ↦ posPartFunctional Λ hcont f) := by
  obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
  exact (isStrictlyContinuous_iff _).mpr
    ⟨v, hv, fun f ↦ abs_posPartFunctional_le_strictSupNorm Λ hcont hv hbound f⟩

private lemma mul_strictSupNorm_le {X : Type*} [TopologicalSpace X] {v : X → ℝ}
    (hv : VanishesAtInfinity v) {c : ℝ} (hc : 0 ≤ c) (f : X →ᵇ ℝ) :
    c * strictSupNorm v f ≤ strictSupNorm (fun x ↦ c * v x) f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_mul]
    exact strictSupNorm_nonneg (hv.smul_nonneg le_rfl).bddAbove
      (hv.smul_nonneg le_rfl).nonneg f
  · have hnn := strictSupNorm_nonneg (hv.smul_nonneg hc).bddAbove (hv.smul_nonneg hc).nonneg f
    rw [← le_div_iff₀' hc_pos]
    refine strictSupNorm_le f (div_nonneg hnn hc) fun x ↦ ?_
    rw [le_div_iff₀' hc_pos]
    calc
      c * |f x * v x| = |c| * |f x * v x| := by rw [abs_of_nonneg hc]
      _ = |f x * (c * v x)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ strictSupNorm (fun x ↦ c * v x) f := abs_mul_le_strictSupNorm (hv.smul_nonneg hc) f x

/-- The negative part `negPartFunctional Λ hcont` is strictly `τ`-continuous. -/
theorem isStrictlyContinuous_negPartFunctional {X : Type*} [TopologicalSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    IsStrictlyContinuous (fun f ↦ negPartFunctional Λ hcont f) := by
  obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
  rw [isStrictlyContinuous_iff]
  refine ⟨fun x ↦ 2 * v x, hv.smul_nonneg (by norm_num), fun f ↦ ?_⟩
  have hpos := abs_posPartFunctional_le_strictSupNorm Λ hcont hv hbound f
  have hneg := hbound f
  have h2_eq := mul_strictSupNorm_le hv (by norm_num : (0 : ℝ) ≤ 2) f
  rw [negPartFunctional_apply]
  exact ((abs_sub _ _).trans (by linarith)).trans h2_eq

private lemma isTightMeasureSet_smul_ofReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (htight : IsTightMeasureSet {μ}) {c : ℝ} (hc : 0 < c) :
    IsTightMeasureSet {ENNReal.ofReal c • μ} := by
  rw [isTightMeasureSet_singleton_iff_ofReal]
  intro ε hε
  obtain ⟨K, hKc, hKμ⟩ := (isTightMeasureSet_singleton_iff_ofReal μ).mp htight (ε / c)
    (div_pos hε hc)
  refine ⟨K, hKc, ?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ENNReal.ofReal c * μ Kᶜ ≤ ENNReal.ofReal c * ENNReal.ofReal (ε / c) :=
      mul_le_mul_of_nonneg_left hKμ zero_le
    _ = ENNReal.ofReal (c * (ε / c)) := (ENNReal.ofReal_mul hc.le).symm
    _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc.ne']

private lemma exists_tauTight_finite_measure_of_positive {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (Ψ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Ψ f)) :
    ∃ μ : MeasureTheory.Measure X,
      MeasureTheory.IsFiniteMeasure μ ∧ IsTightMeasureSet {μ} ∧
      ∀ f : X →ᵇ ℝ, Ψ f = ∫ x, f x ∂μ := by
  have hc_nn : 0 ≤ Ψ 1 := Ψ.map_nonneg fun _ ↦ zero_le_one
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · refine ⟨0, inferInstance, ?_, fun f ↦ ?_⟩
    · rw [isTightMeasureSet_singleton_iff_ofReal]
      exact fun ε _ ↦ ⟨∅, isCompact_empty, by simp⟩
    · have hle : Ψ f ≤ ‖f‖ * Ψ 1 := by
        have h1 : f ≤ ‖f‖ • (1 : X →ᵇ ℝ) := fun x ↦ by simpa [smul_apply] using f.apply_le_norm x
        simpa [map_smul, smul_eq_mul] using Ψ.monotone' h1
      have hge : -(‖f‖ * Ψ 1) ≤ Ψ f := by
        have h1 : -(‖f‖ • (1 : X →ᵇ ℝ)) ≤ f := fun x ↦ by
          simpa [neg_apply, smul_apply] using f.neg_norm_le_apply x
        simpa [map_neg, map_smul, smul_eq_mul] using Ψ.monotone' h1
      rw [← hc0, mul_zero] at hle hge
      simp only [neg_zero] at hge
      simp [le_antisymm hle hge]
  · let c := Ψ 1
    let Ψ₀ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ ((1 / c) • Ψ.toLinearMap) fun f hf ↦
      mul_nonneg (by positivity) (Ψ.map_nonneg hf)
    have hΨ₀1 : Ψ₀ 1 = 1 := by
      change (1 / c) * Ψ 1 = 1
      exact one_div_mul_cancel hc_pos.ne'
    have hΨ₀_cont : IsStrictlyContinuous (fun f ↦ Ψ₀ f) := by
      obtain ⟨v, hv, hbound⟩ := (isStrictlyContinuous_iff _).mp hcont
      rw [isStrictlyContinuous_iff]
      refine ⟨fun x ↦ (1 / c) * v x, hv.smul_nonneg (by positivity), fun f ↦ ?_⟩
      change |(1 / c) * Ψ f| ≤ strictSupNorm (fun x ↦ (1 / c) * v x) f
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
      have hsn_le := mul_strictSupNorm_le hv (by positivity : 0 ≤ 1 / c) f
      exact (mul_le_mul_of_nonneg_left (hbound f) (by positivity)).trans hsn_le
    obtain ⟨μ₀, hprob₀, htight₀, hrep₀⟩ :=
      exists_tauTight_measure_of_strictlyContinuous hsub Ψ₀ hΨ₀1 hΨ₀_cont
    refine ⟨ENNReal.ofReal c • μ₀, ⟨by simp [MeasureTheory.measure_univ]⟩,
      isTightMeasureSet_smul_ofReal htight₀ hc_pos, fun f ↦ ?_⟩
    rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul,
      ← hrep₀ f]
    change Ψ f = c * ((1 / c) * Ψ f)
    rw [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul]

/-- Jordan/Riesz representation for general strictly `τ`-continuous linear functionals on
`X →ᵇ ℝ` via finite `τ`-tight Borel measures (Remark following `\ref{rem:Kiiski}`). -/
theorem riesz_representation_signed_submetric {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃ μ₁ μ₂ : MeasureTheory.Measure X,
      MeasureTheory.IsFiniteMeasure μ₁ ∧ MeasureTheory.IsFiniteMeasure μ₂ ∧
      IsTightMeasureSet {μ₁} ∧ IsTightMeasureSet {μ₂} ∧
      ∀ f : X →ᵇ ℝ, Λ f = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := by
  obtain ⟨μ₁, hfin₁, htight₁, hrep₁⟩ := exists_tauTight_finite_measure_of_positive hsub
    (posPartFunctional Λ hcont) (isStrictlyContinuous_posPartFunctional Λ hcont)
  obtain ⟨μ₂, hfin₂, htight₂, hrep₂⟩ := exists_tauTight_finite_measure_of_positive hsub
    (negPartFunctional Λ hcont) (isStrictlyContinuous_negPartFunctional Λ hcont)
  refine ⟨μ₁, μ₂, hfin₁, hfin₂, htight₁, htight₂, fun f ↦ ?_⟩
  rw [← hrep₁ f, ← hrep₂ f]
  exact (posPartFunctional_sub_negPartFunctional Λ hcont f).symm

/-- Probability-measure normalized form of `riesz_representation_signed_submetric` on a nonempty
submetric space: `Λ f = c₁ * ∫ f dμ₁ - c₂ * ∫ f dμ₂` with `c₁, c₂ ≥ 0` and `τ`-tight Borel
probability measures `μ₁, μ₂`. -/
theorem riesz_representation_signed_submetric_prob {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hsub : IsSubmetricSpace X) [MeasurableSpace X] [BorelSpace X]
    (Λ : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃ c₁ c₂ : ℝ, ∃ μ₁ μ₂ : MeasureTheory.Measure X,
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      MeasureTheory.IsProbabilityMeasure μ₁ ∧ MeasureTheory.IsProbabilityMeasure μ₂ ∧
      IsTightMeasureSet {μ₁} ∧ IsTightMeasureSet {μ₂} ∧
      ∀ f : X →ᵇ ℝ, Λ f = c₁ * ∫ x, f x ∂μ₁ - c₂ * ∫ x, f x ∂μ₂ := by
  have ht1 : T1Space X := hsub.t2Space.t1Space
  obtain ⟨μ₁, μ₂, hfin₁, hfin₂, htight₁, htight₂, hrep⟩ :=
    riesz_representation_signed_submetric hsub Λ hcont
  have hex_prob : ∀ μ : MeasureTheory.Measure X, MeasureTheory.IsFiniteMeasure μ →
      IsTightMeasureSet {μ} →
      ∃ c : ℝ, ∃ ν : MeasureTheory.Measure X, 0 ≤ c ∧ MeasureTheory.IsProbabilityMeasure ν ∧
        IsTightMeasureSet {ν} ∧ ∀ f : X →ᵇ ℝ, ∫ x, f x ∂μ = c * ∫ x, f x ∂ν := by
    intro μ hfin htight
    by_cases h0 : μ Set.univ = 0
    · have hμ0 : μ = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp h0
      let x₀ : X := Classical.arbitrary X
      refine ⟨0, MeasureTheory.Measure.dirac x₀, le_rfl, inferInstance, ?_, fun f ↦ by simp [hμ0]⟩
      rw [isTightMeasureSet_singleton_iff_ofReal]
      intro ε _
      refine ⟨{x₀}, isCompact_singleton, ?_⟩
      rw [MeasureTheory.Measure.dirac_apply' x₀ isClosed_singleton.measurableSet.compl]
      simp
    · have hpos : 0 < μ.real Set.univ :=
        ENNReal.toReal_pos h0 (MeasureTheory.measure_ne_top μ Set.univ)
      let c : ℝ := μ.real Set.univ
      have hc_eq : μ Set.univ = ENNReal.ofReal c :=
        (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ Set.univ)).symm
      have hinv : (μ Set.univ)⁻¹ = ENNReal.ofReal c⁻¹ := by
        rw [hc_eq, ENNReal.ofReal_inv_of_pos hpos]
      let ν : MeasureTheory.Measure X := ENNReal.ofReal c⁻¹ • μ
      have hν_prob : MeasureTheory.IsProbabilityMeasure ν :=
        ⟨by simp [ν, ← hinv, ENNReal.inv_mul_cancel h0 (MeasureTheory.measure_ne_top μ Set.univ)]⟩
      refine ⟨c, ν, hpos.le, hν_prob, isTightMeasureSet_smul_ofReal htight (inv_pos.mpr hpos),
        fun f ↦ ?_⟩
      rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  obtain ⟨c₁, ν₁, hc₁, hprob₁, htight₁', hrep₁⟩ := hex_prob μ₁ hfin₁ htight₁
  obtain ⟨c₂, ν₂, hc₂, hprob₂, htight₂', hrep₂⟩ := hex_prob μ₂ hfin₂ htight₂
  exact ⟨c₁, c₂, ν₁, ν₂, hc₁, hc₂, hprob₁, hprob₂, htight₁', htight₂', fun f ↦ by
    rw [hrep f, hrep₁ f, hrep₂ f]⟩

/-! ### Uniform tightness and strict equicontinuity (Theorem `\ref{equicont}`) -/

/-- **Theorem `\ref{equicont}`**: a family `{Λ_i}_{i ∈ ι}` of normalized positive linear
functionals on `X →ᵇ ℝ` over a submetric space `(X, τ)` is equicontinuous in the strict
`τ`-topology if and only if the corresponding representing Borel probability measures
`{μ_i}_{i ∈ ι}` exist and are uniformly `τ`-tight. -/
theorem strictlyEquicontinuous_iff_uniformly_tauTight
    {X ι : Type*} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    [MeasurableSpace X] [BorelSpace X]
    (Λ : ι → (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : ∀ i : ι, Λ i 1 = 1) :
    IsStrictlyEquicontinuous (fun i (f : X →ᵇ ℝ) ↦ Λ i f) ↔
      ∃ μ : ι → MeasureTheory.Measure X,
        (∀ i : ι, MeasureTheory.IsProbabilityMeasure (μ i)) ∧
        (∀ i : ι, ∀ f : X →ᵇ ℝ, Λ i f = ∫ x, f x ∂(μ i)) ∧
        IsTightMeasureSet (Set.range μ) := by
  have ht2 : T2Space X := hsub.t2Space
  constructor
  · intro heq
    obtain ⟨v, hv, hbound⟩ := (isStrictlyEquicontinuous_iff _).mp heq
    have hex : ∀ i : ι, ∃ μ_i : MeasureTheory.Measure X,
        MeasureTheory.IsProbabilityMeasure μ_i ∧
        ∀ f : X →ᵇ ℝ, Λ i f = ∫ x, f x ∂μ_i := fun i ↦ by
      obtain ⟨μ_i, hprob_i, -, hrep_i⟩ :=
        exists_tauTight_measure_of_strictlyContinuous hsub (Λ i) (h1 i)
          ((isStrictlyContinuous_iff _).mpr ⟨v, hv, hbound i⟩)
      exact ⟨μ_i, hprob_i, hrep_i⟩
    choose μ hprob hrep using hex
    refine ⟨μ, hprob, hrep, ?_⟩
    rw [isTightMeasureSet_range_iff_ofReal]
    intro ε hε
    let K : Set X := {x : X | ε ≤ v x}
    have hKc : IsCompact K := hv.isCompact_superlevel hε
    have hK_meas : MeasurableSet K := hKc.isClosed.measurableSet
    refine ⟨K, hKc, fun i ↦ ?_⟩
    have hprob_i := hprob i
    obtain ⟨f, hf_mem, hf_anti, hf_tendsto⟩ :=
      exists_antitone_continuous_tendsto_indicator_compact hsub hKc
    have hge : ∀ n : ℕ, ∀ x : X, K.indicator 1 x ≤ f n x := fun n x ↦
      le_of_tendsto (hf_tendsto x)
        (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hf_anti n m hm x⟩)
    have hf_lower : ∀ n : ℕ, 1 - ε ≤ ∫ x, f n x ∂(μ i) := fun n ↦ by
      have hsn : strictSupNorm v (1 - f n) ≤ ε :=
        strictSupNorm_one_sub_le hv hε.le (hf_mem n) fun x hx ↦ by
          have hxK : x ∈ K := hx
          exact le_antisymm (hf_mem n x).2 (by simpa [Set.indicator_of_mem hxK] using hge n x)
      have h1_sub : 1 - Λ i (f n) ≤ ε := by
        rw [show 1 - Λ i (f n) = Λ i (1 - f n) by rw [map_sub, h1 i]]
        exact (le_abs_self _).trans ((hbound i (1 - f n)).trans hsn)
      rw [← hrep i (f n)]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x, f n x ∂(μ i)) atTop
        (𝓝 (∫ x, K.indicator 1 x ∂(μ i))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (f n).continuous.aestronglyMeasurable)
        (MeasureTheory.integrable_const (1 : ℝ))
        (fun n ↦ Filter.Eventually.of_forall fun x ↦
          (Real.norm_of_nonneg (hf_mem n x).1).trans_le (hf_mem n x).2)
        (Filter.Eventually.of_forall hf_tendsto)
    rw [MeasureTheory.integral_indicator_one hK_meas] at hlim
    have hreal_K : 1 - ε ≤ (μ i).real K :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hf_lower)
    have hadd := MeasureTheory.measure_add_measure_compl (μ := μ i) hK_meas
    rw [MeasureTheory.measure_univ] at hadd
    have h1_eq := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top (μ i) K)
      (MeasureTheory.measure_ne_top (μ i) Kᶜ), ENNReal.toReal_one,
      ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def] at h1_eq
    have hcompl : (μ i).real Kᶜ ≤ ε := by linarith
    rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top (μ i) Kᶜ)]
    exact ENNReal.ofReal_le_ofReal hcompl
  · rintro ⟨μ, hprob, hrep, htight⟩
    have heq := strictlyEquicontinuous_of_uniformly_tauTight μ hprob htight
    have hfn : (fun i (f : X →ᵇ ℝ) ↦ ∫ x, f x ∂(μ i)) = (fun i f ↦ Λ i f) := by
      ext i f
      exact (hrep i f).symm
    rwa [hfn] at heq

end

end

end Papers.arxiv_2610_35661
