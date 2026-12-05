module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Cedeño-Pérez, Alexis E.
   López-Velázquez, "Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
   Statistical Physics", arXiv:2604.25066 (v2), https://arxiv.org/abs/2604.25066. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25066.Defs
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.RegularValue
import Papers.arxiv_2604_25066.LiouvilleCoarea
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Flow Invariance and Flow Preservation of the Microcanonical Measure

This module establishes the microcanonical invariance and flow-preservation theorems of Section 2
of `arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E. López-Velázquez):

1. **Local energy-level parametrization, area formula, and fiber continuity**:
   Using the complemented-kernel implicit function theorem
   (`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented`), near any regular point
   `x₀ ∈ H⁻¹({E₀})` we straighten `H` into local coordinates `(E, u) ∈ ℝ × ker (D H(x₀))`,
   express the microcanonical measure of fiber slices and their flow images via the weighted area
   formula (`TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul`), deduce continuity in `E`
   via dominated convergence, and combine the coarea formula with Liouville's theorem to obtain
   local chartwise invariance.
2. **Local finiteness and full Borel invariance**:
   Every regular energy surface carries a locally finite microcanonical measure
   (`isLocallyFiniteMeasure_unnormMicrocanonicalMeasure`,
   `isLocallyFiniteMeasure_microcanonicalMeasure`), and second countability with countable
   disjointification and `σ`-additivity yields full Borel invariance
   (`unnormMicrocanonicalMeasure_hamFlow_image`, `microcanonicalMeasure_hamFlow_image`).
3. **Invariance of open sets (Theorem 2.3) and short-time invariance (Theorem 2.4)**:
   Relative-open invariance (`invariance_open_sets`, `microcanonicalMeasure_invariance_open_sets`)
   combines with Dynkin's `π`-`λ` theorem (`Measure.ext_of_generateFrom_of_iUnion`) on locally
   finite Borel measures agreeing on open sets to prove short-time flow invariance
   (`unnormMicrocanonicalMeasure_invariance_short_time`,
   `microcanonicalMeasure_invariance_short_time`).
4. **Flow preservation (Theorem 2.5) and long-time invariance**:
   Pushforward invariance `PreservesFlowOn` for partial and complete Hamiltonian flows
   (`unnormMicrocanonicalMeasure_preservesFlow`, `microcanonicalMeasure_preservesFlow`,
   `unnormMicrocanonicalMeasure_preservesFlow_of_isComplete`,
   `microcanonicalMeasure_preservesFlow_of_isComplete`), together with long-time flow invariance
   both in the sharp single-regular-value form (`unnormMicrocanonicalMeasure_isFlowInvariantOn`,
   `microcanonicalMeasure_isFlowInvariantOn`) and over an open set of regular values
   (`unnormMicrocanonicalMeasure_invariance_long_times`,
   `microcanonicalMeasure_invariance_long_times`).

## Main declarations

- `Papers.«arxiv-2604.25066».isLocallyFiniteMeasure_unnormMicrocanonicalMeasure`
- `Papers.«arxiv-2604.25066».isLocallyFiniteMeasure_microcanonicalMeasure`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_hamFlow_image`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_hamFlow_image`
- `Papers.«arxiv-2604.25066».invariance_open_sets`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_invariance_open_sets`
- `Papers.«arxiv-2604.25066».isSetFlowInvariant_invariance_open_sets`
- `Papers.«arxiv-2604.25066».isSetFlowInvariant_microcanonicalMeasure_invariance_open_sets`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_invariance_short_time`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_invariance_short_time`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_preservesFlow`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_preservesFlow`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_preservesFlow_of_isComplete`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_preservesFlow_of_isComplete`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_isFlowInvariantOn`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_isFlowInvariantOn`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure_invariance_long_times`
- `Papers.«arxiv-2604.25066».microcanonicalMeasure_invariance_long_times`

## Source correspondence

- Section 2.1, Theorem 2.3 (`\label{teo.inv.abiertos}`): invariance of open sets
- Section 2.1, Theorem 2.4 (`\label{InvarianceShortTime}`): invariance for short times via
  Dynkin's `π`-`λ` theorem
- Section 2.2, Theorem 2.5: flow preservation for long times
-/

public section

open Filter Function MeasureTheory Measure Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Gradient Manifold

namespace Papers.arxiv_2604_25066

/-! ### 1. Local Energy-Level Parametrization, Area Formula, and Fiber Continuity -/

section Helpers

private lemma measurableSet_inter_preimage_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {t : Set Y}
    (hs : IsOpen s) (hf : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have hmeas : Measurable (s.domRestrict f) := hf.domRestrict.measurable
  have hsub : MeasurableSet ((s.domRestrict f) ⁻¹' t) := hmeas ht
  have heq : ((↑) : s → X) '' ((s.domRestrict f) ⁻¹' t) = s ∩ f ⁻¹' t := by
    ext x
    simp only [mem_image, mem_preimage, Set.domRestrict_apply, Subtype.exists, exists_and_right,
      exists_eq_right, exists_prop, mem_inter_iff]
  rw [← heq]
  exact (MeasurableEmbedding.subtype_coe hs.measurableSet).measurableSet_image.mpr hsub

private lemma eq_at_of_setIntegral_Icc_eq {f₁ f₂ : ℝ → ℝ} {E₀ δ : ℝ} (hδ : 0 < δ)
    (hf₁ : ContinuousOn f₁ (Set.Icc (E₀ - δ) (E₀ + δ)))
    (hf₂ : ContinuousOn f₂ (Set.Icc (E₀ - δ) (E₀ + δ)))
    (heq : ∀ a b : ℝ, E₀ - δ < a → a ≤ b → b < E₀ + δ →
      ∫ E in Set.Icc a b, f₁ E = ∫ E in Set.Icc a b, f₂ E) :
    f₁ E₀ = f₂ E₀ := by
  by_contra hne
  let g : ℝ → ℝ := fun E ↦ if f₁ E₀ < f₂ E₀ then f₂ E - f₁ E else f₁ E - f₂ E
  have hg_pos : 0 < g E₀ := by
    dsimp only [g]
    split_ifs with hlt
    · linarith
    · have hgt : f₂ E₀ < f₁ E₀ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
      linarith
  have hg_cont : ContinuousOn g (Set.Icc (E₀ - δ) (E₀ + δ)) := by
    dsimp only [g]
    split_ifs
    · exact hf₂.sub hf₁
    · exact hf₁.sub hf₂
  have hE₀_mem : E₀ ∈ Set.Ioo (E₀ - δ) (E₀ + δ) := ⟨by linarith, by linarith⟩
  have hg_at : ContinuousAt g E₀ :=
    hg_cont.continuousAt (Icc_mem_nhds hE₀_mem.1 hE₀_mem.2)
  have hev : ∀ᶠ E in 𝓝 E₀, g E₀ / 2 < g E :=
    hg_at.eventually (isOpen_Ioi.mem_nhds (show g E₀ / 2 < g E₀ by linarith))
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let η' : ℝ := min (η / 2) (δ / 2)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'_lt_η : η' < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη'_lt_δ : η' < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub_Icc : Set.Icc (E₀ - η') (E₀ + η') ⊆ Set.Icc (E₀ - δ) (E₀ + δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hf₁_int : IntegrableOn f₁ (Set.Icc (E₀ - η') (E₀ + η')) volume :=
    (hf₁.mono hsub_Icc).integrableOn_compact isCompact_Icc
  have hf₂_int : IntegrableOn f₂ (Set.Icc (E₀ - η') (E₀ + η')) volume :=
    (hf₂.mono hsub_Icc).integrableOn_compact isCompact_Icc
  have hg_int : IntegrableOn g (Set.Icc (E₀ - η') (E₀ + η')) volume :=
    (hg_cont.mono hsub_Icc).integrableOn_compact isCompact_Icc
  have hg_zero : ∫ E in Set.Icc (E₀ - η') (E₀ + η'), g E = 0 := by
    have h12 := heq (E₀ - η') (E₀ + η') (by linarith) (by linarith) (by linarith)
    dsimp only [g]
    split_ifs
    · rw [integral_sub hf₂_int hf₁_int, h12, sub_self]
    · rw [integral_sub hf₁_int hf₂_int, h12, sub_self]
  have hlow : ∀ E ∈ Set.Icc (E₀ - η') (E₀ + η'), g E₀ / 2 ≤ g E := by
    intro E hE
    have hdist : dist E E₀ < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
    exact (hη_ball hdist).le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ g E₀ / 2) (Set.Icc (E₀ - η') (E₀ + η')) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hle : ∫ _ in Set.Icc (E₀ - η') (E₀ + η'), (g E₀ / 2) ≤
      ∫ E in Set.Icc (E₀ - η') (E₀ + η'), g E :=
    setIntegral_mono_on hconst_int hg_int measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ E₀ + η' - (E₀ - η')), hg_zero] at hle
  have hprod_pos : 0 < (E₀ + η' - (E₀ - η')) * (g E₀ / 2) := by nlinarith
  linarith

end Helpers

section DerivativeHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma fderiv_ne_zero_of_isRegularValue {H : E → ℝ} {E₀ : ℝ}
    (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) {x : E} (hx : H x = E₀) :
    fderiv ℝ H x ≠ 0 := by
  have hsurj : Surjective (fderiv ℝ H x) :=
    isRegularPoint_iff_surjective_fderiv.mp (hreg.isRegularPoint hx)
  intro h0
  obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
  rw [h0, zero_apply] at hv
  exact zero_ne_one hv

private lemma range_fderiv_eq_top_of_ne_zero {H : E → ℝ} {x : E} (hx : fderiv ℝ H x ≠ 0) :
    (fderiv ℝ H x).range = ⊤ := by
  have hne : (fderiv ℝ H x).toLinearMap ≠ 0 := fun h ↦
    hx (ContinuousLinearMap.ext fun v ↦ congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L v) h)
  exact LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hne)

private lemma fderiv_map_ne_zero_of_conserves {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {U : Set E} (hU : IsOpen U) {ψ : E → E} {x : E} (hx : x ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ x) (hψ_H : ∀ y ∈ U, H (ψ y) = H y)
    (hx_reg : fderiv ℝ H x ≠ 0) :
    fderiv ℝ H (ψ x) ≠ 0 := by
  have hcomp : H ∘ ψ =ᶠ[𝓝 x] H := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hψ_H y hy
  have hHdiff : DifferentiableAt ℝ H (ψ x) :=
    (hH.differentiable (by norm_num)).differentiableAt
  have hderiv : (fderiv ℝ H (ψ x)).comp (fderiv ℝ ψ x) = fderiv ℝ H x := by
    rw [← fderiv_comp x hHdiff hψ_diff, hcomp.fderiv_eq]
  intro h0
  rw [h0, ContinuousLinearMap.zero_comp] at hderiv
  exact hx_reg hderiv.symm

variable [FiniteDimensional ℝ E]

private lemma norm_gradient_eq_norm_fderiv' (H : E → ℝ) (x : E) :
    ‖gradient H x‖ = ‖fderiv ℝ H x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma finrank_ker_fderiv_eq {H : E → ℝ} {x : E} (hx : fderiv ℝ H x ≠ 0) :
    finrank ℝ (fderiv ℝ H x).ker = finrank ℝ E - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x).toLinearMap
  have htop : LinearMap.range (fderiv ℝ H x).toLinearMap = ⊤ :=
    range_fderiv_eq_top_of_ne_zero hx
  rw [htop, finrank_top, finrank_self] at h
  omega

private lemma injective_fderiv_hamFlow {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    Injective (fderiv ℝ (hamFlow ω H t) x) := by
  have hcomp : hamFlow ω H (-t) ∘ hamFlow ω H t =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_hamFlowSlice hH t).mem_nhds hx] with y hy
    exact hamFlow_neg_hamFlow hH hy
  have hd1 : DifferentiableAt ℝ (hamFlow ω H t) x := differentiableAt_hamFlow hH hx
  have hd2 : DifferentiableAt ℝ (hamFlow ω H (-t)) (hamFlow ω H t x) :=
    differentiableAt_hamFlow hH (hamFlow_mem_hamFlowSlice_neg hH hx)
  have hderiv :
      (fderiv ℝ (hamFlow ω H (-t)) (hamFlow ω H t x)).comp (fderiv ℝ (hamFlow ω H t) x) =
        ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hd2 hd1, hcomp.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ (hamFlow ω H (-t)) (hamFlow ω H t x))
    fun v ↦ by simpa using DFunLike.congr_fun hderiv v

private lemma preimage_hamFlow_inter_levelSet {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ t : ℝ}
    (ht : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t) (hnt : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t))
    (B : Set E) :
    hamFlow ω H t ⁻¹' B ∩ H ⁻¹' {E₀} = hamFlow ω H (-t) '' (B ∩ H ⁻¹' {E₀}) := by
  ext x
  constructor
  · rintro ⟨hxB, hxE⟩
    refine ⟨hamFlow ω H t x, ⟨hxB, hamFlow_mapsTo_levelSet hH t E₀ ⟨ht hxE, hxE⟩⟩, ?_⟩
    exact hamFlow_neg_hamFlow hH (ht hxE)
  · rintro ⟨y, ⟨hyB, hyE⟩, rfl⟩
    refine ⟨?_, hamFlow_mapsTo_levelSet hH (-t) E₀ ⟨hnt hyE, hyE⟩⟩
    rw [mem_preimage]
    have hback : hamFlow ω H t (hamFlow ω H (-t) y) = y := by
      have h1 := hamFlow_neg_hamFlow hH (hnt hyE)
      rwa [neg_neg] at h1
    rwa [hback]

/-- Local straightening chart for a `C²` Hamiltonian around a regular point `x₀ ∈ U` (`U` open)
with energy values staying inside an open energy neighborhood `I` of `H x₀`, produced by the
complemented-kernel implicit function theorem. -/
private lemma exists_localEnergyChart {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {U : Set E} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {x₀ : E} (hx₀U : x₀ ∈ U) (hx₀I : H x₀ ∈ I) (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph E (ℝ × (fderiv ℝ H x₀).ker))
      (W : Set (ℝ × (fderiv ℝ H x₀).ker)) (δ r : ℝ),
      0 < δ ∧ 0 < r ∧ IsOpen W ∧ W ⊆ φ.target ∧
      x₀ ∈ φ.source ∧ φ x₀ = (H x₀, 0) ∧
      (∀ p ∈ W, ContDiffAt ℝ 2 φ.symm p) ∧
      (∀ p ∈ W, DifferentiableAt ℝ φ (φ.symm p)) ∧
      (∀ p ∈ W, φ.symm p ∈ U) ∧
      (∀ p ∈ W, p.1 ∈ I) ∧
      (∀ p ∈ W, H (φ.symm p) = p.1) ∧
      (∀ p ∈ W, fderiv ℝ H (φ.symm p) ≠ 0) ∧
      (∀ x : E, (φ x).1 = H x) ∧
      Set.Icc (H x₀ - δ) (H x₀ + δ) ×ˢ Metric.closedBall (0 : (fderiv ℝ H x₀).ker) r ⊆ W := by
  set L := fderiv ℝ H x₀
  have hstrict : HasStrictFDerivAt H L x₀ :=
    hH.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num)
  have hL_range : L.range = ⊤ := range_fderiv_eq_top_of_ne_zero hx₀
  have hker : L.ker.ClosedComplemented :=
    L.ker_closedComplemented_of_finiteDimensional_range
  let φ := hstrict.implicitToOpenPartialHomeomorphOfComplemented H L hL_range hker
  let S := hstrict.implicitCoordSource hL_range hker
  have hS_open : IsOpen S := hstrict.isOpen_implicitCoordSource hL_range hker
  let W : Set (ℝ × L.ker) := (φ.target ∩ φ.symm ⁻¹' (S ∩ U)) ∩ (I ×ˢ Set.univ)
  have hW_open : IsOpen W :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (hS_open.inter hU)).inter
      (hI.prod isOpen_univ)
  have hbase_mem : (H x₀, (0 : L.ker)) ∈ W := by
    refine ⟨⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hL_range hker, ?_⟩,
      ⟨hx₀I, Set.mem_univ _⟩⟩
    rw [mem_preimage, hstrict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hL_range hker]
    exact ⟨hstrict.mem_implicitCoordSource hL_range hker, hx₀U⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hW_open (H x₀, (0 : L.ker)) hbase_mem
  refine ⟨φ, W, ε / 2, ε / 2, by linarith, by linarith, hW_open,
    Set.inter_subset_left.trans Set.inter_subset_left,
    hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hL_range hker,
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_self hL_range hker,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
      hL_range hker hp.1.1 hp.1.2.1 hH.contDiffAt
  · intro p _
    exact (hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
      hH.contDiffAt hL_range hker).differentiableAt (by norm_num)
  · intro p hp
    exact hp.1.2.2
  · intro p hp
    exact hp.2.1
  · intro p hp
    have h1 := congrArg Prod.fst (φ.right_inv hp.1.1)
    rwa [hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hL_range hker] at h1
  · intro p hp
    have hsurj := hstrict.surjective_of_mem_implicitCoordSource hL_range hker hp.1.2.1
      (hH.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    intro h0
    obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
    rw [h0, zero_apply] at hv
    exact zero_ne_one hv
  · intro x
    exact hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hL_range hker x
  · rintro ⟨E_val, u⟩ ⟨hE, hu⟩
    apply hε_ball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
    · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by linarith)

end DerivativeHelpers

section LocalParametrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Area-formula expression and integrand regularity for a parametrized fiber map
`u ↦ ψ (φ.symm (E_val, u))` on a straightening chart. -/
private lemma localParam_areaFormula_eq {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {U : Set E} (hU : IsOpen U)
    (hdim : finrank ℝ K = finrank ℝ E - 1)
    {φ : OpenPartialHomeomorph E (ℝ × K)} {W : Set (ℝ × K)} (hW_open : IsOpen W)
    (hW_tgt : W ⊆ φ.target)
    (hφ_symm_cd : ∀ p ∈ W, ContDiffAt ℝ 2 φ.symm p)
    (hφ_diff : ∀ p ∈ W, DifferentiableAt ℝ φ (φ.symm p))
    (hφ_U : ∀ p ∈ W, φ.symm p ∈ U)
    (hφ_H : ∀ p ∈ W, H (φ.symm p) = p.1)
    (hφ_reg : ∀ p ∈ W, fderiv ℝ H (φ.symm p) ≠ 0)
    {E₀ δ r : ℝ} (hbox : Set.Icc (E₀ - δ) (E₀ + δ) ×ˢ Metric.closedBall (0 : K) r ⊆ W)
    {ψ : E → E} (hψ_cd : ∀ x ∈ U, ContDiffAt ℝ 1 ψ x) (hψ_inj : InjOn ψ U)
    (hψ_finj : ∀ x ∈ U, Injective (fderiv ℝ ψ x)) (hψ_H : ∀ x ∈ U, H (ψ x) = H x)
    {s : Set K} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Metric.closedBall (0 : K) r) :
    let F : ℝ × K → ℝ := fun p ↦
      ((fderiv ℝ ψ (φ.symm p)).comp
        ((fderiv ℝ φ.symm p).comp (ContinuousLinearMap.inr ℝ ℝ K))).normDet /
        ‖gradient H (ψ (φ.symm p))‖
    ContinuousOn F W ∧ (∀ p, 0 ≤ F p) ∧
      ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
        unnormMicrocanonicalMeasure H E_val ((ψ ∘ fun u ↦ φ.symm (E_val, u)) '' s) =
          ∫⁻ u in s, ENNReal.ofReal (F (E_val, u)) := by
  let D : ℝ × K → (K →L[ℝ] E) := fun p ↦
    (fderiv ℝ ψ (φ.symm p)).comp
      ((fderiv ℝ φ.symm p).comp (ContinuousLinearMap.inr ℝ ℝ K))
  let F : ℝ × K → ℝ := fun p ↦ (D p).normDet / ‖gradient H (ψ (φ.symm p))‖
  have hφ_symm_inj : ∀ p ∈ W, Injective (fderiv ℝ φ.symm p) := by
    intro p hp
    have hcomp : φ ∘ φ.symm =ᶠ[𝓝 p] id := by
      filter_upwards [hW_open.mem_nhds hp] with q hq
      exact φ.right_inv (hW_tgt hq)
    have hd1 : DifferentiableAt ℝ φ.symm p := (hφ_symm_cd p hp).differentiableAt (by norm_num)
    have hderiv :
        (fderiv ℝ φ (φ.symm p)).comp (fderiv ℝ φ.symm p) = ContinuousLinearMap.id ℝ (ℝ × K) := by
      rw [← fderiv_comp p (hφ_diff p hp) hd1, hcomp.fderiv_eq, fderiv_id]
    exact Function.LeftInverse.injective (g := fderiv ℝ φ (φ.symm p))
      fun v ↦ by simpa using DFunLike.congr_fun hderiv v
  have hslice_fderiv : ∀ p ∈ W,
      HasFDerivAt (ψ ∘ fun u ↦ φ.symm (p.1, u)) (D p) p.2 := by
    intro p hp
    have hmk : HasFDerivAt (fun u : K ↦ (p.1, u)) (ContinuousLinearMap.inr ℝ ℝ K) p.2 := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
      convert h1 using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro u
        exact Prod.ext (by simp) (by simp)
    have hsymm : HasFDerivAt φ.symm (fderiv ℝ φ.symm p) p :=
      ((hφ_symm_cd p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (φ.symm p)) (φ.symm p) :=
      ((hψ_cd (φ.symm p) (hφ_U p hp)).differentiableAt one_ne_zero).hasFDerivAt
    exact hψd.comp p.2 (hsymm.comp p.2 hmk)
  have hD_inj : ∀ p ∈ W, Injective (D p) := fun p hp ↦
    (hψ_finj (φ.symm p) (hφ_U p hp)).comp
      ((hφ_symm_inj p hp).comp fun _ _ h ↦ congrArg Prod.snd h)
  have hgrad_ne : ∀ p ∈ W, ‖gradient H (ψ (φ.symm p))‖ ≠ 0 := by
    intro p hp
    rw [norm_gradient_eq_norm_fderiv', norm_ne_zero_iff]
    exact fderiv_map_ne_zero_of_conserves hH hU (hφ_U p hp)
      ((hψ_cd (φ.symm p) (hφ_U p hp)).differentiableAt one_ne_zero) hψ_H (hφ_reg p hp)
  have hF_cont : ContinuousOn F W := by
    have hsymm_cont : ContinuousOn φ.symm W := φ.continuousOn_symm.mono hW_tgt
    have hfderiv_symm_cont : ContinuousOn (fderiv ℝ φ.symm) W := fun p hp ↦
      ((hφ_symm_cd p hp).continuousAt_fderiv (by norm_num)).continuousWithinAt
    have hGderiv_cont :
        ContinuousOn (fun p ↦ (fderiv ℝ φ.symm p).comp (ContinuousLinearMap.inr ℝ ℝ K)) W :=
      ((ContinuousLinearMap.compL ℝ K (ℝ × K) E).flip
        (ContinuousLinearMap.inr ℝ ℝ K)).continuous.comp_continuousOn hfderiv_symm_cont
    have hfderiv_ψ_cont : ContinuousOn (fun p ↦ fderiv ℝ ψ (φ.symm p)) W := fun p hp ↦
      (((hψ_cd (φ.symm p) (hφ_U p hp)).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
        (hsymm_cont p hp))
    have hnum_cont : ContinuousOn (fun p ↦ (D p).normDet) W :=
      ContinuousLinearMap.continuous_normDet.comp_continuousOn
        (hfderiv_ψ_cont.clm_comp hGderiv_cont)
    have hψ_cont : ContinuousOn (fun p ↦ ψ (φ.symm p)) W := fun p hp ↦
      ((hψ_cd (φ.symm p) (hφ_U p hp)).continuousAt).comp_continuousWithinAt (hsymm_cont p hp)
    have hden_cont : ContinuousOn (fun p ↦ ‖gradient H (ψ (φ.symm p))‖) W := by
      have heq : (fun p ↦ ‖gradient H (ψ (φ.symm p))‖) =
          (fun p ↦ ‖fderiv ℝ H (ψ (φ.symm p))‖) :=
        funext fun p ↦ norm_gradient_eq_norm_fderiv' H _
      rw [heq]
      exact (hH.continuous_fderiv (by norm_num)).norm.comp_continuousOn hψ_cont
    exact hnum_cont.div hden_cont hgrad_ne
  refine ⟨hF_cont, fun p ↦ div_nonneg (LinearMap.normDet_nonneg _) (norm_nonneg _), ?_⟩
  intro E_val hE
  let fE : K → E := ψ ∘ fun u ↦ φ.symm (E_val, u)
  have hfE_diff : ∀ u ∈ s, DifferentiableAt ℝ fE u := fun u hu ↦
    (hslice_fderiv (E_val, u) (hbox ⟨hE, hs_sub hu⟩)).differentiableAt
  have hfE_fderiv : ∀ u ∈ s, fderiv ℝ fE u = D (E_val, u) := fun u hu ↦
    (hslice_fderiv (E_val, u) (hbox ⟨hE, hs_sub hu⟩)).fderiv
  have hfE_finj : ∀ u ∈ s, Injective (fderiv ℝ fE u) := fun u hu ↦
    (hfE_fderiv u hu).symm ▸ hD_inj (E_val, u) (hbox ⟨hE, hs_sub hu⟩)
  have hfE_inj : InjOn fE s := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hp₁ : (E_val, u₁) ∈ W := hbox ⟨hE, hs_sub hu₁⟩
    have hp₂ : (E_val, u₂) ∈ W := hbox ⟨hE, hs_sub hu₂⟩
    have hsymm_eq : φ.symm (E_val, u₁) = φ.symm (E_val, u₂) :=
      hψ_inj (hφ_U _ hp₁) (hφ_U _ hp₂) hEq
    have hpair : (E_val, u₁) = (E_val, u₂) := by
      rw [← φ.right_inv (hW_tgt hp₁), ← φ.right_inv (hW_tgt hp₂), hsymm_eq]
    exact congrArg Prod.snd hpair
  have hfE_cont : ContinuousOn fE s := fun u hu ↦
    (hfE_diff u hu).continuousAt.continuousWithinAt
  have hfE_img_meas : MeasurableSet (fE '' s) := by
    have he := hfE_cont.measurableEmbedding hs_meas hfE_inj
    have hrange : Set.range (s.domRestrict fE) = fE '' s := by
      ext y
      simp only [mem_range, domRestrict_apply, Subtype.exists, mem_image, exists_prop]
    rw [← hrange]
    exact he.measurableSet_range
  have hfE_img_sub : fE '' s ⊆ H ⁻¹' {E_val} := by
    rintro _ ⟨u, hu, rfl⟩
    have hp : (E_val, u) ∈ W := hbox ⟨hE, hs_sub hu⟩
    simp only [fE, Function.comp_apply, mem_preimage, mem_singleton_iff]
    rw [hψ_H _ (hφ_U _ hp), hφ_H _ hp]
  rw [unnormMicrocanonicalMeasure_apply_of_subset H E_val hfE_img_meas hfE_img_sub, ← hdim,
    TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hs_meas hfE_diff hfE_finj hfE_inj]
  refine setLIntegral_congr_fun hs_meas fun u hu ↦ ?_
  have hp : (E_val, u) ∈ W := hbox ⟨hE, hs_sub hu⟩
  have hgn_pos : 0 < ‖gradient H (ψ (φ.symm (E_val, u)))‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hgrad_ne _ hp))
  rw [hfE_fderiv u hu]
  dsimp only [fE, F, Function.comp_apply]
  rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hgn_pos,
    ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), div_eq_mul_inv]

/-- Finiteness and continuity in `E` of the microcanonical measure of parametrized slices
`E_val ↦ (ψ ∘ G E_val) '' s` over a compact parameter box inside a straightening chart. -/
private lemma localParam_areaFormula_and_continuous {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {U : Set E} (hU : IsOpen U)
    (hdim : finrank ℝ K = finrank ℝ E - 1)
    {φ : OpenPartialHomeomorph E (ℝ × K)} {W : Set (ℝ × K)} (hW_open : IsOpen W)
    (hW_tgt : W ⊆ φ.target)
    (hφ_symm_cd : ∀ p ∈ W, ContDiffAt ℝ 2 φ.symm p)
    (hφ_diff : ∀ p ∈ W, DifferentiableAt ℝ φ (φ.symm p))
    (hφ_U : ∀ p ∈ W, φ.symm p ∈ U)
    (hφ_H : ∀ p ∈ W, H (φ.symm p) = p.1)
    (hφ_reg : ∀ p ∈ W, fderiv ℝ H (φ.symm p) ≠ 0)
    {E₀ δ r : ℝ} (hbox : Set.Icc (E₀ - δ) (E₀ + δ) ×ˢ Metric.closedBall (0 : K) r ⊆ W)
    {ψ : E → E} (hψ_cd : ∀ x ∈ U, ContDiffAt ℝ 1 ψ x) (hψ_inj : InjOn ψ U)
    (hψ_finj : ∀ x ∈ U, Injective (fderiv ℝ ψ x)) (hψ_H : ∀ x ∈ U, H (ψ x) = H x)
    {s : Set K} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Metric.closedBall (0 : K) r) :
    (∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      unnormMicrocanonicalMeasure H E_val ((ψ ∘ fun u ↦ φ.symm (E_val, u)) '' s) < ∞) ∧
    ContinuousOn
      (fun E_val ↦ (unnormMicrocanonicalMeasure H E_val).real
        ((ψ ∘ fun u ↦ φ.symm (E_val, u)) '' s))
      (Set.Icc (E₀ - δ) (E₀ + δ)) := by
  obtain ⟨hF_cont, hF_nonneg, hlintegral_eq⟩ := localParam_areaFormula_eq hH hU hdim hW_open
    hW_tgt hφ_symm_cd hφ_diff hφ_U hφ_H hφ_reg hbox hψ_cd hψ_inj hψ_finj hψ_H hs_meas hs_sub
  set F : ℝ × K → ℝ := fun p ↦
    ((fderiv ℝ ψ (φ.symm p)).comp
      ((fderiv ℝ φ.symm p).comp (ContinuousLinearMap.inr ℝ ℝ K))).normDet /
      ‖gradient H (ψ (φ.symm p))‖
  let Q : Set (ℝ × K) := Set.Icc (E₀ - δ) (E₀ + δ) ×ˢ Metric.closedBall (0 : K) r
  have hQ_compact : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall (0 : K) r)
  obtain ⟨C, hC⟩ := hQ_compact.exists_bound_of_continuousOn (hF_cont.mono hbox)
  let M : ℝ := max C 0
  have hF_bound : ∀ p ∈ Q, ‖F p‖ ≤ M := fun p hp ↦ (hC p hp).trans (le_max_left C 0)
  have hs_vol_lt : volume s < ∞ :=
    lt_of_le_of_lt (measure_mono hs_sub) measure_closedBall_lt_top
  have hfin : ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      unnormMicrocanonicalMeasure H E_val ((ψ ∘ fun u ↦ φ.symm (E_val, u)) '' s) < ∞ := by
    intro E_val hE
    rw [hlintegral_eq E_val hE]
    have hle : ∫⁻ u in s, ENNReal.ofReal (F (E_val, u)) ≤ ∫⁻ _ in s, ENNReal.ofReal M := by
      refine setLIntegral_mono_ae aemeasurable_const (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hFu : F (E_val, u) ≤ M :=
        (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hF_bound (E_val, u) ⟨hE, hs_sub hu⟩)
      exact ENNReal.ofReal_le_ofReal hFu
    calc ∫⁻ u in s, ENNReal.ofReal (F (E_val, u))
        ≤ ∫⁻ _ in s, ENNReal.ofReal M := hle
      _ = ENNReal.ofReal M * volume s := setLIntegral_const s (ENNReal.ofReal M)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs_vol_lt
  have hF_int : ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      IntegrableOn (fun u ↦ F (E_val, u)) s volume := by
    intro E_val hE
    have hcont_u : ContinuousOn (fun u ↦ F (E_val, u)) (Metric.closedBall (0 : K) r) :=
      (hF_cont.mono hbox).comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hE, hu⟩
    exact (hcont_u.integrableOn_compact (isCompact_closedBall (0 : K) r)).mono_set hs_sub
  have hreal_eq : ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      (unnormMicrocanonicalMeasure H E_val).real ((ψ ∘ fun u ↦ φ.symm (E_val, u)) '' s) =
        ∫ u in s, F (E_val, u) := by
    intro E_val hE
    rw [measureReal_def, hlintegral_eq E_val hE,
      ← ofReal_integral_eq_lintegral_ofReal (hF_int E_val hE)
        (Filter.Eventually.of_forall fun u ↦ hF_nonneg (E_val, u)),
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ hF_nonneg (E_val, u))]
  have hcont_int : ContinuousOn (fun E_val ↦ ∫ u in s, F (E_val, u))
      (Set.Icc (E₀ - δ) (E₀ + δ)) := by
    refine continuousOn_of_dominated (bound := fun _ : K ↦ M)
      (fun E_val hE ↦ (hF_int E_val hE).aestronglyMeasurable)
      (fun E_val hE ↦ ae_restrict_of_forall_mem hs_meas fun u hu ↦
        hF_bound (E_val, u) ⟨hE, hs_sub hu⟩)
      (integrableOn_const hs_vol_lt.ne) ?_
    refine ae_restrict_of_forall_mem hs_meas fun u hu ↦ ?_
    exact (hF_cont.mono hbox).comp (continuousOn_id.prodMk continuousOn_const)
      fun E_val hE ↦ ⟨hE, hs_sub hu⟩
  exact ⟨hfin, hcont_int.congr hreal_eq⟩

/-- Near any regular point `x₀` of a `C²` Hamiltonian `H`, there is an open neighborhood `V` of
`x₀` with finite `unnormMicrocanonicalMeasure H (H x₀)`. -/
private lemma exists_isOpen_mem_unnormMicrocanonicalMeasure_lt_top {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {x₀ : E} (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ unnormMicrocanonicalMeasure H (H x₀) V < ∞ := by
  obtain ⟨φ, W, δ, r, hδ, hr, hW_open, hW_tgt, hx₀_src, hφ_x₀, hφ_symm_cd, hφ_diff, hφ_U, _,
    hφ_H, hφ_reg, hφ_fst, hbox⟩ :=
    exists_localEnergyChart hH isOpen_univ isOpen_univ (Set.mem_univ x₀) (Set.mem_univ (H x₀)) hx₀
  let K := (fderiv ℝ H x₀).ker
  let V : Set E := φ.source ∩ φ ⁻¹' (Set.Ioo (H x₀ - δ) (H x₀ + δ) ×ˢ Metric.ball (0 : K) r)
  have hV_open : IsOpen V :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source (isOpen_Ioo.prod Metric.isOpen_ball)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀_src, ?_⟩
    rw [mem_preimage, hφ_x₀]
    exact ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr⟩
  have hV_inter : V ∩ H ⁻¹' {H x₀} =
      (id ∘ fun u : K ↦ φ.symm (H x₀, u)) '' Metric.ball (0 : K) r := by
    ext x
    constructor
    · rintro ⟨⟨hx_src, hx_box⟩, hx_lvl⟩
      have hHx : H x = H x₀ := hx_lvl
      have hfst : (φ x).1 = H x₀ := by rw [hφ_fst x, hHx]
      refine ⟨(φ x).2, hx_box.2, ?_⟩
      simp only [Function.comp_apply, id_eq]
      rw [← hfst, Prod.mk.eta, φ.left_inv hx_src]
    · rintro ⟨u, hu, rfl⟩
      simp only [Function.comp_apply, id_eq]
      have hp : (H x₀, u) ∈ W := hbox ⟨⟨by linarith, by linarith⟩, Metric.ball_subset_closedBall hu⟩
      have hsrc : φ.symm (H x₀, u) ∈ φ.source := φ.map_target (hW_tgt hp)
      have hright : φ (φ.symm (H x₀, u)) = (H x₀, u) := φ.right_inv (hW_tgt hp)
      refine ⟨⟨hsrc, ?_⟩, ?_⟩
      · rw [mem_preimage, hright]
        exact ⟨⟨by linarith, by linarith⟩, hu⟩
      · simp only [mem_preimage, mem_singleton_iff]
        exact hφ_H _ hp
  have harea := (localParam_areaFormula_and_continuous hH isOpen_univ
    (finrank_ker_fderiv_eq hx₀) hW_open hW_tgt hφ_symm_cd hφ_diff hφ_U hφ_H hφ_reg hbox
    (ψ := id) (fun _ _ ↦ contDiffAt_id) (Set.injOn_id _)
    (fun _ _ ↦ by rw [fderiv_id]; exact Function.injective_id) (fun _ _ ↦ rfl)
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall).1
    (H x₀) ⟨by linarith, by linarith⟩
  have hV_eq : unnormMicrocanonicalMeasure H (H x₀) V =
      unnormMicrocanonicalMeasure H (H x₀) (V ∩ H ⁻¹' {H x₀}) := by
    rw [unnormMicrocanonicalMeasure_apply H (H x₀) hV_open.measurableSet,
      unnormMicrocanonicalMeasure_apply_of_subset H (H x₀)
        (hV_open.measurableSet.inter
          ((measurableSet_singleton _).preimage hH.continuous.measurable))
        Set.inter_subset_right]
  rw [hV_inter] at hV_eq
  exact ⟨V, hV_open, hx₀V, hV_eq ▸ harea⟩

/-- Equality of integrated fiber microcanonical measures over any energy band `[a, b]` inside a
straightening chart, obtained from the coarea formula and Liouville's theorem. -/
private lemma localParam_setIntegral_Icc_eq {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) {t : ℝ}
    {φ : OpenPartialHomeomorph E (ℝ × K)} {W : Set (ℝ × K)} (hW_tgt : W ⊆ φ.target)
    (hφ_slice : ∀ p ∈ W, φ.symm p ∈ hamFlowSlice ω H t)
    (hφ_H : ∀ p ∈ W, H (φ.symm p) = p.1)
    (hφ_reg : ∀ p ∈ W, fderiv ℝ H (φ.symm p) ≠ 0)
    {E₀ δ r : ℝ} (hbox : Set.Icc (E₀ - δ) (E₀ + δ) ×ˢ Metric.closedBall (0 : K) r ⊆ W)
    {s : Set K} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Metric.closedBall (0 : K) r)
    (hfin₁ : ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      unnormMicrocanonicalMeasure H E_val ((id ∘ fun u ↦ φ.symm (E_val, u)) '' s) < ∞)
    (hcont₁ : ContinuousOn
      (fun E_val ↦ (unnormMicrocanonicalMeasure H E_val).real
        ((id ∘ fun u ↦ φ.symm (E_val, u)) '' s))
      (Set.Icc (E₀ - δ) (E₀ + δ)))
    (hfin₂ : ∀ E_val ∈ Set.Icc (E₀ - δ) (E₀ + δ),
      unnormMicrocanonicalMeasure H E_val ((hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s) < ∞)
    (hcont₂ : ContinuousOn
      (fun E_val ↦ (unnormMicrocanonicalMeasure H E_val).real
        ((hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s))
      (Set.Icc (E₀ - δ) (E₀ + δ)))
    {a b : ℝ} (ha : E₀ - δ < a) (hb : b < E₀ + δ) :
    ∫ E_val in Set.Icc a b,
        (unnormMicrocanonicalMeasure H E_val).real ((id ∘ fun u ↦ φ.symm (E_val, u)) '' s) =
      ∫ E_val in Set.Icc a b,
        (unnormMicrocanonicalMeasure H E_val).real
          ((hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s) := by
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (E₀ - δ) (E₀ + δ) := Set.Icc_subset_Icc ha.le hb.le
  let 𝒮 : Set E := φ.symm '' (Set.Icc a b ×ˢ s)
  have h𝒮_box : Set.Icc a b ×ˢ s ⊆ W := fun p hp ↦ hbox ⟨hIcc_sub hp.1, hs_sub hp.2⟩
  have h𝒮_eq : 𝒮 = φ.source ∩ φ ⁻¹' (Set.Icc a b ×ˢ s) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨φ.map_target (hW_tgt (h𝒮_box hp)),
        by rwa [mem_preimage, φ.right_inv (hW_tgt (h𝒮_box hp))]⟩
    · rintro ⟨hx_src, hx_pre⟩
      exact ⟨φ x, hx_pre, φ.left_inv hx_src⟩
  have h𝒮_meas : MeasurableSet 𝒮 := by
    rw [h𝒮_eq]
    exact measurableSet_inter_preimage_of_continuousOn φ.open_source φ.continuousOn
      (measurableSet_Icc.prod hs_meas)
  have h𝒮_slice : 𝒮 ⊆ hamFlowSlice ω H t := by
    rintro _ ⟨p, hp, rfl⟩
    exact hφ_slice p (h𝒮_box hp)
  have h𝒮_H : 𝒮 ⊆ H ⁻¹' Set.Icc a b := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, hφ_H p (h𝒮_box hp)]
    exact hp.1
  have h𝒮_crit : volume (𝒮 ∩ H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0 := by
    have hempty : 𝒮 ∩ H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨p, hp, rfl⟩, _⟩, hgrad⟩
      have h0 : fderiv ℝ H (φ.symm p) = 0 := by
        rw [← norm_eq_zero, ← norm_gradient_eq_norm_fderiv', hgrad, norm_zero]
      exact hφ_reg p (h𝒮_box hp) h0
    rw [hempty, measure_empty]
  have hΦ𝒮_meas : MeasurableSet (hamFlow ω H t '' 𝒮) :=
    measurableSet_hamFlow_image hH h𝒮_meas h𝒮_slice
  have hΦ𝒮_H : hamFlow ω H t '' 𝒮 ⊆ H ⁻¹' Set.Icc a b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hamFlow_conserves hH (h𝒮_slice hx)]
    exact h𝒮_H hx
  have hΦ𝒮_crit :
      volume (hamFlow ω H t '' 𝒮 ∩ H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0}) = 0 := by
    have hempty : hamFlow ω H t '' 𝒮 ∩ H ⁻¹' Set.Icc a b ∩ {x | gradient H x = 0} = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨x, ⟨p, hp, rfl⟩, rfl⟩, _⟩, hgrad⟩
      have h0 : fderiv ℝ H (hamFlow ω H t (φ.symm p)) = 0 := by
        rw [← norm_eq_zero, ← norm_gradient_eq_norm_fderiv', hgrad, norm_zero]
      exact fderiv_map_ne_zero_of_conserves hH (isOpen_hamFlowSlice hH t)
        (hφ_slice p (h𝒮_box hp)) (differentiableAt_hamFlow hH (hφ_slice p (h𝒮_box hp)))
        (fun _ hy ↦ hamFlow_conserves hH hy) (hφ_reg p (h𝒮_box hp)) h0
    rw [hempty, measure_empty]
  have hcoarea₁ := coarea_formula_measure (hH.differentiable (by norm_num))
    measurableSet_Icc h𝒮_meas h𝒮_crit
  have hcoarea₂ := coarea_formula_measure (hH.differentiable (by norm_num))
    measurableSet_Icc hΦ𝒮_meas hΦ𝒮_crit
  rw [inter_eq_left.mpr h𝒮_H] at hcoarea₁
  rw [inter_eq_left.mpr hΦ𝒮_H, liouville_theorem hH t h𝒮_meas h𝒮_slice] at hcoarea₂
  have hlint_eq : ∫⁻ E_val in Set.Icc a b, unnormMicrocanonicalMeasure H E_val 𝒮 =
      ∫⁻ E_val in Set.Icc a b, unnormMicrocanonicalMeasure H E_val (hamFlow ω H t '' 𝒮) :=
    hcoarea₁.symm.trans hcoarea₂
  have hsec_eq : ∀ E_val ∈ Set.Icc a b,
      𝒮 ∩ H ⁻¹' {E_val} = (fun u ↦ φ.symm (E_val, u)) '' s := by
    intro E_val hE
    ext x
    constructor
    · rintro ⟨⟨⟨E', u⟩, ⟨hE', hu⟩, rfl⟩, hxE⟩
      have hEqE : E' = E_val := by
        have h1 : H (φ.symm (E', u)) = E_val := hxE
        rwa [hφ_H (E', u) (h𝒮_box ⟨hE', hu⟩)] at h1
      subst hEqE
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨(E_val, u), ⟨hE, hu⟩, rfl⟩, ?_⟩
      simp only [mem_preimage, mem_singleton_iff]
      exact hφ_H (E_val, u) (h𝒮_box ⟨hE, hu⟩)
  have hfiber₁ : ∀ E_val ∈ Set.Icc a b,
      unnormMicrocanonicalMeasure H E_val 𝒮 =
        ENNReal.ofReal ((unnormMicrocanonicalMeasure H E_val).real
          ((id ∘ fun u ↦ φ.symm (E_val, u)) '' s)) := by
    intro E_val hE
    have hsec : 𝒮 ∩ H ⁻¹' {E_val} = (id ∘ fun u ↦ φ.symm (E_val, u)) '' s := by
      simpa only [Function.id_comp] using hsec_eq E_val hE
    have hmeas_sec : MeasurableSet ((id ∘ fun u ↦ φ.symm (E_val, u)) '' s) :=
      hsec ▸ h𝒮_meas.inter ((measurableSet_singleton E_val).preimage hH.continuous.measurable)
    rw [unnormMicrocanonicalMeasure_apply H E_val h𝒮_meas, hsec,
      ← unnormMicrocanonicalMeasure_apply_of_subset H E_val hmeas_sec
        (hsec ▸ Set.inter_subset_right),
      measureReal_def, ENNReal.ofReal_toReal (hfin₁ E_val (hIcc_sub hE)).ne]
  have hfiber₂ : ∀ E_val ∈ Set.Icc a b,
      unnormMicrocanonicalMeasure H E_val (hamFlow ω H t '' 𝒮) =
        ENNReal.ofReal ((unnormMicrocanonicalMeasure H E_val).real
          ((hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s)) := by
    intro E_val hE
    have hsec₂ : hamFlow ω H t '' 𝒮 ∩ H ⁻¹' {E_val} =
        (hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s := by
      rw [← hamFlow_image_inter_levelSet hH h𝒮_slice, hsec_eq E_val hE, Set.image_comp]
    have hmeas_sec : MeasurableSet ((hamFlow ω H t ∘ fun u ↦ φ.symm (E_val, u)) '' s) :=
      hsec₂ ▸ hΦ𝒮_meas.inter ((measurableSet_singleton E_val).preimage hH.continuous.measurable)
    rw [unnormMicrocanonicalMeasure_apply H E_val hΦ𝒮_meas, hsec₂,
      ← unnormMicrocanonicalMeasure_apply_of_subset H E_val hmeas_sec
        (hsec₂ ▸ Set.inter_subset_right),
      measureReal_def, ENNReal.ofReal_toReal (hfin₂ E_val (hIcc_sub hE)).ne]
  rw [setLIntegral_congr_fun measurableSet_Icc hfiber₁,
    setLIntegral_congr_fun measurableSet_Icc hfiber₂] at hlint_eq
  have hf₁_int := (hcont₁.mono hIcc_sub).integrableOn_compact (μ := volume) isCompact_Icc
  have hf₂_int := (hcont₂.mono hIcc_sub).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hf₁_int
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hf₂_int
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)] at hlint_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ measureReal_nonneg)
    (integral_nonneg fun _ ↦ measureReal_nonneg)).mp hlint_eq

/-- Local chartwise invariance: near any regular point `x₀ ∈ hamFlowSlice ω H t` of a `C²`
Hamiltonian `H` with `H x₀` in an open energy set `I`, there is an open neighborhood `V` of `x₀`
on which `unnormMicrocanonicalMeasure` is invariant under `hamFlow ω H t` for all measurable
subsets of `V ∩ H⁻¹({H x₀})`. -/
private lemma exists_chart_localInvariance {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {I : Set ℝ} (hI : IsOpen I) {t : ℝ} {x₀ : E}
    (hx₀_slice : x₀ ∈ hamFlowSlice ω H t) (hx₀I : H x₀ ∈ I) (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧
      ∀ A : Set E, A ⊆ V ∩ H ⁻¹' {H x₀} → MeasurableSet A →
        unnormMicrocanonicalMeasure H (H x₀) (hamFlow ω H t '' A) =
          unnormMicrocanonicalMeasure H (H x₀) A := by
  obtain ⟨φ, W, δ, r, hδ, hr, hW_open, hW_tgt, hx₀_src, hφ_x₀, hφ_symm_cd, hφ_diff, hφ_slice, _,
    hφ_H, hφ_reg, hφ_fst, hbox⟩ :=
    exists_localEnergyChart hH (isOpen_hamFlowSlice hH t) hI hx₀_slice hx₀I hx₀
  let K := (fderiv ℝ H x₀).ker
  let V : Set E := φ.source ∩ φ ⁻¹' (Set.Ioo (H x₀ - δ) (H x₀ + δ) ×ˢ Metric.ball (0 : K) r)
  have hV_open : IsOpen V :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source (isOpen_Ioo.prod Metric.isOpen_ball)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀_src, ?_⟩
    rw [mem_preimage, hφ_x₀]
    exact ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr⟩
  refine ⟨V, hV_open, hx₀V, fun A hA_sub hA_meas ↦ ?_⟩
  let G : ℝ → K → E := fun E_val u ↦ φ.symm (E_val, u)
  let s : Set K := Metric.ball (0 : K) r ∩ G (H x₀) ⁻¹' A
  have hG_cont_ball : ContinuousOn (G (H x₀)) (Metric.ball (0 : K) r) := by
    refine (φ.continuousOn_symm.mono hW_tgt).comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro u hu
    exact hbox ⟨⟨by linarith, by linarith⟩, Metric.ball_subset_closedBall hu⟩
  have hs_meas : MeasurableSet s :=
    measurableSet_inter_preimage_of_continuousOn Metric.isOpen_ball hG_cont_ball hA_meas
  have hs_sub : s ⊆ Metric.closedBall (0 : K) r :=
    Set.inter_subset_left.trans Metric.ball_subset_closedBall
  have hGs_eq_A : G (H x₀) '' s = A := by
    ext x
    constructor
    · rintro ⟨u, ⟨_, huA⟩, rfl⟩
      exact huA
    · intro hxA
      obtain ⟨⟨hx_src, hx_box⟩, hx_lvl⟩ := hA_sub hxA
      have hfst : (φ x).1 = H x₀ := by
        rw [hφ_fst x]
        exact hx_lvl
      have hGeq : G (H x₀) (φ x).2 = x := by
        dsimp only [G]
        rw [← hfst, Prod.mk.eta, φ.left_inv hx_src]
      refine ⟨(φ x).2, ⟨hx_box.2, ?_⟩, hGeq⟩
      rwa [mem_preimage, hGeq]
  have harea_id := localParam_areaFormula_and_continuous hH (isOpen_hamFlowSlice hH t)
    (finrank_ker_fderiv_eq hx₀) hW_open hW_tgt hφ_symm_cd hφ_diff hφ_slice hφ_H hφ_reg hbox
    (ψ := id) (fun _ _ ↦ contDiffAt_id) (Set.injOn_id _)
    (fun _ _ ↦ by rw [fderiv_id]; exact Function.injective_id) (fun _ _ ↦ rfl) hs_meas hs_sub
  have harea_flow := localParam_areaFormula_and_continuous hH (isOpen_hamFlowSlice hH t)
    (finrank_ker_fderiv_eq hx₀) hW_open hW_tgt hφ_symm_cd hφ_diff hφ_slice hφ_H hφ_reg hbox
    (ψ := hamFlow ω H t) (fun _ hx ↦ contDiffAt_hamFlow hH hx) (injOn_hamFlow hH t)
    (fun _ hx ↦ injective_fderiv_hamFlow hH hx) (fun _ hx ↦ hamFlow_conserves hH hx) hs_meas hs_sub
  have hf_eq_E₀ := eq_at_of_setIntegral_Icc_eq hδ harea_id.2 harea_flow.2 fun a b ha _ hb ↦
    localParam_setIntegral_Icc_eq hH hW_tgt hφ_slice hφ_H hφ_reg hbox hs_meas hs_sub
      harea_id.1 harea_id.2 harea_flow.1 harea_flow.2 ha hb
  have hE₀_Icc : H x₀ ∈ Set.Icc (H x₀ - δ) (H x₀ + δ) := ⟨by linarith, by linarith⟩
  have hfin₁ : unnormMicrocanonicalMeasure H (H x₀) ((id ∘ G (H x₀)) '' s) ≠ ∞ :=
    (harea_id.1 (H x₀) hE₀_Icc).ne
  have hfin₂ : unnormMicrocanonicalMeasure H (H x₀) ((hamFlow ω H t ∘ G (H x₀)) '' s) ≠ ∞ :=
    (harea_flow.1 (H x₀) hE₀_Icc).ne
  have heq_img : unnormMicrocanonicalMeasure H (H x₀) ((hamFlow ω H t ∘ G (H x₀)) '' s) =
      unnormMicrocanonicalMeasure H (H x₀) ((id ∘ G (H x₀)) '' s) := by
    rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂]
    exact congrArg ENNReal.ofReal hf_eq_E₀.symm
  rw [Set.image_comp, hGs_eq_A] at heq_img
  simpa only [Function.id_comp, hGs_eq_A] using heq_img

end LocalParametrization

/-! ### 2. Local Finiteness and Full Borel Invariance -/

section BorelInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a regular energy level `H⁻¹({E₀})` of a `C²` Hamiltonian `H`, the non-normalized
microcanonical measure `unnormMicrocanonicalMeasure H E₀` is locally finite. -/
theorem isLocallyFiniteMeasure_unnormMicrocanonicalMeasure {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) :
    IsLocallyFiniteMeasure (unnormMicrocanonicalMeasure H E₀) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ H ⁻¹' {E₀}
  · have hHx : H x = E₀ := hx
    have hx_reg : fderiv ℝ H x ≠ 0 := fderiv_ne_zero_of_isRegularValue hreg hHx
    obtain ⟨V, hV_open, hxV, hV_fin⟩ :=
      exists_isOpen_mem_unnormMicrocanonicalMeasure_lt_top hH hx_reg
    rw [hHx] at hV_fin
    exact ⟨V, hV_open.mem_nhds hxV, hV_fin⟩
  · have hopen : IsOpen (H ⁻¹' {E₀})ᶜ :=
      (isClosed_singleton.preimage hH.continuous).isOpen_compl
    refine ⟨(H ⁻¹' {E₀})ᶜ, hopen.mem_nhds hx, ?_⟩
    rw [unnormMicrocanonicalMeasure_compl_levelSet
      ((measurableSet_singleton E₀).preimage hH.continuous.measurable)]
    exact ENNReal.zero_lt_top

/-- On a regular energy level `H⁻¹({E₀})` of a `C²` Hamiltonian `H`, the normalized
microcanonical measure `microcanonicalMeasure H E₀` is locally finite. -/
theorem isLocallyFiniteMeasure_microcanonicalMeasure {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) :
    IsLocallyFiniteMeasure (microcanonicalMeasure H E₀) := by
  have hloc := isLocallyFiniteMeasure_unnormMicrocanonicalMeasure hH hreg
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs_nhds, hs_fin⟩ := hloc.finiteAtNhds x
  refine ⟨s, hs_nhds, ?_⟩
  rw [microcanonicalMeasure_apply]
  by_cases h0 : unnormMicrocanonicalMeasure H E₀ Set.univ = 0
  · have hs0 : unnormMicrocanonicalMeasure H E₀ s = 0 :=
      le_antisymm (h0 ▸ measure_mono (Set.subset_univ s)) bot_le
    rw [hs0, mul_zero]
    exact ENNReal.zero_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0)) hs_fin

private lemma unnormMicrocanonicalMeasure_hamFlow_image_on {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {I : Set ℝ} (hI : IsOpen I) {E₀ : ℝ} (hE₀ : E₀ ∈ I)
    (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) (t : ℝ) {A : Set E}
    (hA_sub : A ⊆ H ⁻¹' {E₀}) (hA_dom : A ⊆ hamFlowSlice ω H t) (hA_meas : MeasurableSet A) :
    unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' A) = unnormMicrocanonicalMeasure H E₀ A := by
  let S : Set E := H ⁻¹' {E₀} ∩ hamFlowSlice ω H t
  have hchart : ∀ x : S, ∃ V : Set E, IsOpen V ∧ x.1 ∈ V ∧
      ∀ B : Set E, B ⊆ V ∩ H ⁻¹' {E₀} → MeasurableSet B →
        unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' B) =
          unnormMicrocanonicalMeasure H E₀ B := by
    intro x
    have hHx : H x.1 = E₀ := x.2.1
    have hx_reg : fderiv ℝ H x.1 ≠ 0 := fderiv_ne_zero_of_isRegularValue hreg hHx
    obtain ⟨V, hV_open, hxV, hinv⟩ :=
      exists_chart_localInvariance hH hI x.2.2 (hHx ▸ hE₀) hx_reg
    rw [hHx] at hinv
    exact ⟨V, hV_open, hxV, hinv⟩
  choose V hV_open hV_mem hV_inv using hchart
  obtain ⟨c, hc_count, hc_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  rcases c.eq_empty_or_nonempty with rfl | hc_ne
  · have hS_empty : S = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hxU : x ∈ ⋃ y : S, V y := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem ⟨x, hx⟩⟩
      rw [← hc_eq] at hxU
      simp at hxU
    have hA_empty : A = ∅ :=
      Set.eq_empty_of_subset (Set.subset_inter hA_sub hA_dom) hS_empty
    simp [hA_empty]
  · obtain ⟨f, hf_range⟩ := hc_count.exists_eq_range hc_ne
    let W : ℕ → Set E := fun n ↦ A ∩ V (f n)
    let B : ℕ → Set E := disjointed W
    have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed W
    have hB_meas : ∀ n, MeasurableSet (B n) :=
      MeasurableSet.disjointed fun n ↦ hA_meas.inter (hV_open (f n)).measurableSet
    have hA_cov : A ⊆ ⋃ n : ℕ, V (f n) := by
      intro x hxA
      have hxS : x ∈ S := ⟨hA_sub hxA, hA_dom hxA⟩
      have hxU : x ∈ ⋃ y : S, V y := Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hV_mem ⟨x, hxS⟩⟩
      rw [← hc_eq, hf_range] at hxU
      simpa [Set.mem_iUnion] using hxU
    have hB_union : ⋃ n, B n = A := by
      rw [iUnion_disjointed]
      ext x
      simp only [W, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨_, hxA, _⟩
        exact hxA
      · intro hxA
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hA_cov hxA)
        exact ⟨n, hxA, hn⟩
    have hB_sub_A : ∀ n, B n ⊆ A := fun n ↦ (disjointed_subset W n).trans Set.inter_subset_left
    have hB_sub_V : ∀ n, B n ⊆ V (f n) ∩ H ⁻¹' {E₀} := fun n ↦
      Set.subset_inter ((disjointed_subset W n).trans Set.inter_subset_right)
        ((hB_sub_A n).trans hA_sub)
    have hB_dom : ∀ n, B n ⊆ hamFlowSlice ω H t := fun n ↦ (hB_sub_A n).trans hA_dom
    have hΦB_meas : ∀ n, MeasurableSet (hamFlow ω H t '' B n) := fun n ↦
      measurableSet_hamFlow_image hH (hB_meas n) (hB_dom n)
    have hΦB_disj : Pairwise (Disjoint on fun n ↦ hamFlow ω H t '' B n) := by
      intro m n hmn
      change Disjoint (hamFlow ω H t '' B m) (hamFlow ω H t '' B n)
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx_eq : x₁ = x₂ :=
        injOn_hamFlow hH t (hB_dom m hx₁) (hB_dom n hx₂) hEq.symm
      exact Set.disjoint_left.mp (hB_disj hmn) hx₁ (hx_eq ▸ hx₂)
    calc unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' A)
        = unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' ⋃ n, B n) := by rw [hB_union]
      _ = unnormMicrocanonicalMeasure H E₀ (⋃ n, hamFlow ω H t '' B n) := by rw [Set.image_iUnion]
      _ = ∑' n, unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' B n) :=
          measure_iUnion hΦB_disj hΦB_meas
      _ = ∑' n, unnormMicrocanonicalMeasure H E₀ (B n) := by
          congr 1
          funext n
          exact hV_inv (f n) (B n) (hB_sub_V n) (hB_meas n)
      _ = unnormMicrocanonicalMeasure H E₀ (⋃ n, B n) := (measure_iUnion hB_disj hB_meas).symm
      _ = unnormMicrocanonicalMeasure H E₀ A := by rw [hB_union]

/-- Full Borel flow invariance of `unnormMicrocanonicalMeasure` on a regular energy surface
`H⁻¹({E₀})` of a `C²` Hamiltonian `H`: for every time `t` and every measurable subset
`A ⊆ H⁻¹({E₀}) ∩ hamFlowSlice ω H t`, `ω_{E₀}(Φ_t(A)) = ω_{E₀}(A)`. -/
theorem unnormMicrocanonicalMeasure_hamFlow_image {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    (t : ℝ) {A : Set E} (hA_sub : A ⊆ H ⁻¹' {E₀}) (hA_dom : A ⊆ hamFlowSlice ω H t)
    (hA_meas : MeasurableSet A) :
    unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' A) = unnormMicrocanonicalMeasure H E₀ A :=
  unnormMicrocanonicalMeasure_hamFlow_image_on hH isOpen_univ (Set.mem_univ E₀) hreg t
    hA_sub hA_dom hA_meas

/-- Full Borel flow invariance of the normalized `microcanonicalMeasure` on a regular energy
surface `H⁻¹({E₀})` of a `C²` Hamiltonian `H`. -/
theorem microcanonicalMeasure_hamFlow_image {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    (t : ℝ) {A : Set E} (hA_sub : A ⊆ H ⁻¹' {E₀}) (hA_dom : A ⊆ hamFlowSlice ω H t)
    (hA_meas : MeasurableSet A) :
    microcanonicalMeasure H E₀ (hamFlow ω H t '' A) = microcanonicalMeasure H E₀ A := by
  rw [microcanonicalMeasure_apply, microcanonicalMeasure_apply,
    unnormMicrocanonicalMeasure_hamFlow_image hH hreg t hA_sub hA_dom hA_meas]

end BorelInvariance

/-! ### 3. Invariance of Open Sets and Short-Time Flow Invariance -/

section OpenAndShortTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Invariance of relative open sets of a regular energy surface `H⁻¹({E₀})` under the time-`t`
Hamiltonian flow of a `C²` Hamiltonian `H` for the non-normalized microcanonical measure. -/
theorem invariance_open_sets {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {t : ℝ} {A A_amb : Set E} (hA_open : IsOpen A_amb) (hA : A = A_amb ∩ H ⁻¹' {E₀})
    (hA_dom : A ⊆ hamFlowSlice ω H t) :
    unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' A) = unnormMicrocanonicalMeasure H E₀ A := by
  have hA_sub : A ⊆ H ⁻¹' {E₀} := hA ▸ Set.inter_subset_right
  have hA_meas : MeasurableSet A :=
    hA ▸ hA_open.measurableSet.inter
      ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
  exact unnormMicrocanonicalMeasure_hamFlow_image hH hreg t hA_sub hA_dom hA_meas

/-- Invariance of relative open sets of a regular energy surface `H⁻¹({E₀})` under the time-`t`
Hamiltonian flow of a `C²` Hamiltonian `H` for the normalized microcanonical measure. -/
theorem microcanonicalMeasure_invariance_open_sets {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {t : ℝ} {A A_amb : Set E} (hA_open : IsOpen A_amb) (hA : A = A_amb ∩ H ⁻¹' {E₀})
    (hA_dom : A ⊆ hamFlowSlice ω H t) :
    microcanonicalMeasure H E₀ (hamFlow ω H t '' A) = microcanonicalMeasure H E₀ A := by
  rw [microcanonicalMeasure_apply, microcanonicalMeasure_apply,
    invariance_open_sets hH hreg hA_open hA hA_dom]

/-- Every relative open subset of a regular energy surface `H⁻¹({E₀})` has flow-invariant
non-normalized microcanonical measure. -/
theorem isSetFlowInvariant_invariance_open_sets (ω : SymplecticForm E) {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {A A_amb : Set E} (hA_open : IsOpen A_amb) (hA : A = A_amb ∩ H ⁻¹' {E₀}) :
    IsSetFlowInvariant (hamFlow ω H) (hamFlowDomain ω H) A
      (unnormMicrocanonicalMeasure H E₀) := by
  rw [isSetFlowInvariant_iff]
  intro t hdom _
  exact invariance_open_sets hH hreg hA_open hA
    (fun x hx ↦ mem_hamFlowSlice_iff.mpr (hdom x hx))

/-- Every relative open subset of a regular energy surface `H⁻¹({E₀})` has flow-invariant
normalized microcanonical measure. -/
theorem isSetFlowInvariant_microcanonicalMeasure_invariance_open_sets (ω : SymplecticForm E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {A A_amb : Set E} (hA_open : IsOpen A_amb) (hA : A = A_amb ∩ H ⁻¹' {E₀}) :
    IsSetFlowInvariant (hamFlow ω H) (hamFlowDomain ω H) A (microcanonicalMeasure H E₀) := by
  rw [isSetFlowInvariant_iff]
  intro t hdom _
  exact microcanonicalMeasure_invariance_open_sets hH hreg hA_open hA
    (fun x hx ↦ mem_hamFlowSlice_iff.mpr (hdom x hx))

/-- Dynkin `π`-`λ` uniqueness for Borel measures on a finite-dimensional real inner product space:
if `μ` is locally finite and agrees with `ν` on all open sets, then `μ = ν`. -/
private lemma measure_eq_of_eq_on_isOpen {μ ν : Measure E} [IsLocallyFiniteMeasure μ]
    (h_eq : ∀ U : Set E, IsOpen U → μ U = ν U) : μ = ν := by
  have hopen_cov : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ μ U < ∞ := by
    intro x
    obtain ⟨s, hs_nhds, hs_fin⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := μ) x
    obtain ⟨U, hUs, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hs_nhds
    exact ⟨U, hU_open, hxU, lt_of_le_of_lt (measure_mono hUs) hs_fin⟩
  choose U hU_open hU_mem hU_fin using hopen_cov
  obtain ⟨c, hc_count, hc_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hU_univ : ⋃ x : E, U x = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  have hc_ne : c.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hc_eq
    have h0 : (0 : E) ∈ ⋃ x : E, U x := by rw [hU_univ]; exact Set.mem_univ 0
    rw [← hc_eq] at h0
    simp at h0
  obtain ⟨f, hf_range⟩ := hc_count.exists_eq_range hc_ne
  refine Measure.ext_of_generateFrom_of_iUnion {W : Set E | IsOpen W} (fun n ↦ U (f n))
    BorelSpace.measurable_eq (fun _ hW₁ _ hW₂ _ ↦ hW₁.inter hW₂) ?_
    (fun n ↦ hU_open (f n)) (fun n ↦ (hU_fin (f n)).ne) (fun W hW ↦ h_eq W hW)
  rw [← hU_univ, ← hc_eq, hf_range]
  ext x
  simp

private lemma unnormMicrocanonicalMeasure_eq_inter_levelSet {H : E → ℝ} (hH : Continuous H)
    (E₀ : ℝ) (B : Set E) :
    unnormMicrocanonicalMeasure H E₀ B = unnormMicrocanonicalMeasure H E₀ (B ∩ H ⁻¹' {E₀}) := by
  refine measure_congr ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null ?_
      (unnormMicrocanonicalMeasure_compl_levelSet
        ((measurableSet_singleton E₀).preimage hH.measurable))
    intro x hx
    exact fun hxE ↦ hx.2 ⟨hx.1, hxE⟩
  · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]

private lemma aemeasurable_hamFlow_unnormMicrocanonicalMeasure {ω : SymplecticForm E}
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {E₀ t : ℝ}
    (ht : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t) :
    AEMeasurable (hamFlow ω H t) (unnormMicrocanonicalMeasure H E₀) := by
  let S : Set E := hamFlowSlice ω H t
  have hS_open : IsOpen S := isOpen_hamFlowSlice hH t
  have hS_cont : ContinuousOn (hamFlow ω H t) S := fun x hx ↦
    (differentiableAt_hamFlow hH hx).continuousAt.continuousWithinAt
  have hmeas_ind : Measurable (S.indicator (hamFlow ω H t)) := by
    classical
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : (S.indicator (hamFlow ω H t)) ⁻¹' U =
        (S ∩ hamFlow ω H t ⁻¹' U) ∪ (if (0 : E) ∈ U then Sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · by_cases h0 : (0 : E) ∈ U
        · simp [hx, h0]
        · simp [hx, h0]
    rw [hpre]
    refine (hS_cont.isOpen_inter_preimage hS_open hU).measurableSet.union ?_
    split_ifs
    · exact hS_open.measurableSet.compl
    · exact MeasurableSet.empty
  refine ⟨S.indicator (hamFlow ω H t), hmeas_ind, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_
    (unnormMicrocanonicalMeasure_compl_levelSet
      ((measurableSet_singleton E₀).preimage hH.continuous.measurable))
  intro x hx hx_lvl
  exact hx (Set.indicator_of_mem (ht hx_lvl) (hamFlow ω H t)).symm

/-- Pushforward invariance `Measure.map (hamFlow ω H t) (unnormMicrocanonicalMeasure H E₀) =
unnormMicrocanonicalMeasure H E₀`, established via `invariance_open_sets` and Dynkin's `π`-`λ`
uniqueness on open sets. -/
private lemma map_hamFlow_unnormMicrocanonicalMeasure {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {t : ℝ} (ht : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t)
    (hnt : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t)) :
    Measure.map (hamFlow ω H t) (unnormMicrocanonicalMeasure H E₀) =
      unnormMicrocanonicalMeasure H E₀ := by
  have : IsLocallyFiniteMeasure (unnormMicrocanonicalMeasure H E₀) :=
    isLocallyFiniteMeasure_unnormMicrocanonicalMeasure hH hreg
  have hae := aemeasurable_hamFlow_unnormMicrocanonicalMeasure hH ht
  symm
  refine measure_eq_of_eq_on_isOpen fun U hU_open ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hae hU_open.measurableSet,
    unnormMicrocanonicalMeasure_eq_inter_levelSet hH.continuous E₀ (hamFlow ω H t ⁻¹' U),
    preimage_hamFlow_inter_levelSet hH ht hnt U,
    invariance_open_sets hH hreg hU_open rfl (Set.inter_subset_right.trans hnt),
    ← unnormMicrocanonicalMeasure_eq_inter_levelSet hH.continuous E₀ U]

/-- Short-time flow invariance of `unnormMicrocanonicalMeasure` on `(-ε, ε)` for a `C²`
Hamiltonian `H` at a regular energy value `E₀`, proved via the pushforward `Measure.map`
and Dynkin's `π`-`λ` theorem on open sets. -/
theorem unnormMicrocanonicalMeasure_invariance_short_time {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {ε : ℝ} (hdom : ∀ t ∈ Set.Ioo (-ε) ε, H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t) :
    IsFlowInvariantOnTime (hamFlow ω H) (hamFlowDomain ω H) (Set.Ioo (-ε) ε) (H ⁻¹' {E₀})
      (unnormMicrocanonicalMeasure H E₀) := by
  rw [isFlowInvariantOnTime_iff]
  intro t ht A hA_sub _ hA_meas _
  have hnt_mem : -t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht_sub : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t := hdom t ht
  have hnt_sub : H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t) := hdom (-t) hnt_mem
  have hmap : Measure.map (hamFlow ω H (-t)) (unnormMicrocanonicalMeasure H E₀) =
      unnormMicrocanonicalMeasure H E₀ :=
    map_hamFlow_unnormMicrocanonicalMeasure hH hreg hnt_sub (by simpa only [neg_neg] using ht_sub)
  have hae := aemeasurable_hamFlow_unnormMicrocanonicalMeasure hH hnt_sub
  have hpre_eq : hamFlow ω H (-t) ⁻¹' A ∩ H ⁻¹' {E₀} = hamFlow ω H t '' A := by
    have h1 := preimage_hamFlow_inter_levelSet hH hnt_sub (by simpa only [neg_neg] using ht_sub) A
    simpa only [neg_neg, Set.inter_eq_left.mpr hA_sub] using h1
  calc unnormMicrocanonicalMeasure H E₀ (hamFlow ω H t '' A)
      = unnormMicrocanonicalMeasure H E₀ (hamFlow ω H (-t) ⁻¹' A ∩ H ⁻¹' {E₀}) := by rw [hpre_eq]
    _ = unnormMicrocanonicalMeasure H E₀ (hamFlow ω H (-t) ⁻¹' A) :=
        (unnormMicrocanonicalMeasure_eq_inter_levelSet hH.continuous E₀ _).symm
    _ = Measure.map (hamFlow ω H (-t)) (unnormMicrocanonicalMeasure H E₀) A :=
        (Measure.map_apply_of_aemeasurable hae hA_meas).symm
    _ = unnormMicrocanonicalMeasure H E₀ A := by rw [hmap]

/-- Short-time flow invariance of the normalized `microcanonicalMeasure` on `(-ε, ε)` for a `C²`
Hamiltonian `H` at a regular energy value `E₀`. -/
theorem microcanonicalMeasure_invariance_short_time {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {ε : ℝ} (hdom : ∀ t ∈ Set.Ioo (-ε) ε, H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t) :
    IsFlowInvariantOnTime (hamFlow ω H) (hamFlowDomain ω H) (Set.Ioo (-ε) ε) (H ⁻¹' {E₀})
      (microcanonicalMeasure H E₀) := by
  have hunnorm := unnormMicrocanonicalMeasure_invariance_short_time hH hreg hdom
  rw [isFlowInvariantOnTime_iff] at hunnorm ⊢
  intro t ht A hA_sub hA_dom hA_meas hΦA_meas
  rw [microcanonicalMeasure_apply, microcanonicalMeasure_apply,
    hunnorm t ht A hA_sub hA_dom hA_meas hΦA_meas]

end OpenAndShortTime

/-! ### 4. Flow Preservation and Long-Time Flow Invariance -/

section FlowPreservationAndLongTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Flow preservation of `unnormMicrocanonicalMeasure` over a set of times `T` on which both
`Φ_t` and `Φ_{-t}` are defined on the regular energy surface `H⁻¹({E₀})`. -/
theorem unnormMicrocanonicalMeasure_preservesFlow {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {T : Set ℝ}
    (hdom : ∀ t ∈ T, H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t ∧ H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t)) :
    PreservesFlowOn (hamFlow ω H) T (unnormMicrocanonicalMeasure H E₀) := by
  rw [preservesFlowOn_iff]
  intro t ht
  exact map_hamFlow_unnormMicrocanonicalMeasure hH hreg (hdom t ht).1 (hdom t ht).2

/-- Flow preservation of the normalized `microcanonicalMeasure` over a set of times `T` on which
both `Φ_t` and `Φ_{-t}` are defined on the regular energy surface `H⁻¹({E₀})`. -/
theorem microcanonicalMeasure_preservesFlow {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    {T : Set ℝ}
    (hdom : ∀ t ∈ T, H ⁻¹' {E₀} ⊆ hamFlowSlice ω H t ∧ H ⁻¹' {E₀} ⊆ hamFlowSlice ω H (-t)) :
    PreservesFlowOn (hamFlow ω H) T (microcanonicalMeasure H E₀) := by
  rw [preservesFlowOn_iff]
  intro t ht
  have hmap := map_hamFlow_unnormMicrocanonicalMeasure hH hreg (hdom t ht).1 (hdom t ht).2
  have hae_u := aemeasurable_hamFlow_unnormMicrocanonicalMeasure hH (hdom t ht).1
  have hae_m : AEMeasurable (hamFlow ω H t) (microcanonicalMeasure H E₀) := by
    rw [microcanonicalMeasure_def]
    exact hae_u.smul_measure _
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hae_m hA, microcanonicalMeasure_apply,
    microcanonicalMeasure_apply, ← Measure.map_apply_of_aemeasurable hae_u hA, hmap]

/-- Global flow preservation of `unnormMicrocanonicalMeasure` for all real times when the
Hamiltonian vector field of a `C²` Hamiltonian `H` is complete. -/
theorem unnormMicrocanonicalMeasure_preservesFlow_of_isComplete {ω : SymplecticForm E}
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    (hcomp : IsCompleteVectorField (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)) :
    PreservesFlowOn (hamFlow ω H) Set.univ (unnormMicrocanonicalMeasure H E₀) := by
  refine unnormMicrocanonicalMeasure_preservesFlow hH hreg fun t _ ↦ ⟨?_, ?_⟩
  · intro x _
    rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
    exact hcomp.mem_flowDomain t x
  · intro x _
    rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
    exact hcomp.mem_flowDomain (-t) x

/-- Global flow preservation of the normalized `microcanonicalMeasure` for all real times when
the Hamiltonian vector field of a `C²` Hamiltonian `H` is complete. -/
theorem microcanonicalMeasure_preservesFlow_of_isComplete {ω : SymplecticForm E}
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀)
    (hcomp : IsCompleteVectorField (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)) :
    PreservesFlowOn (hamFlow ω H) Set.univ (microcanonicalMeasure H E₀) := by
  refine microcanonicalMeasure_preservesFlow hH hreg fun t _ ↦ ⟨?_, ?_⟩
  · intro x _
    rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
    exact hcomp.mem_flowDomain t x
  · intro x _
    rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
    exact hcomp.mem_flowDomain (-t) x

/-- Sharp single-regular-value long-time flow invariance of `unnormMicrocanonicalMeasure` for a
`C²` Hamiltonian `H` at any regular energy value `E₀`. -/
theorem unnormMicrocanonicalMeasure_isFlowInvariantOn (ω : SymplecticForm E) {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) :
    IsFlowInvariantOn (hamFlow ω H) (hamFlowDomain ω H) (H ⁻¹' {E₀})
      (unnormMicrocanonicalMeasure H E₀) := by
  rw [isFlowInvariantOn_iff]
  intro t A hA_sub hA_dom hA_meas _
  exact unnormMicrocanonicalMeasure_hamFlow_image hH hreg t hA_sub
    (fun x hx ↦ mem_hamFlowSlice_iff.mpr (hA_dom x hx)) hA_meas

/-- Sharp single-regular-value long-time flow invariance of the normalized `microcanonicalMeasure`
for a `C²` Hamiltonian `H` at any regular energy value `E₀`. -/
theorem microcanonicalMeasure_isFlowInvariantOn (ω : SymplecticForm E) {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {E₀ : ℝ} (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E₀) :
    IsFlowInvariantOn (hamFlow ω H) (hamFlowDomain ω H) (H ⁻¹' {E₀})
      (microcanonicalMeasure H E₀) := by
  rw [isFlowInvariantOn_iff]
  intro t A hA_sub hA_dom hA_meas _
  exact microcanonicalMeasure_hamFlow_image hH hreg t hA_sub
    (fun x hx ↦ mem_hamFlowSlice_iff.mpr (hA_dom x hx)) hA_meas

/-- Long-time flow invariance of `unnormMicrocanonicalMeasure` for a `C²` Hamiltonian `H` at an
energy `E₀` belonging to an open set `I` of regular values of `H`. -/
theorem unnormMicrocanonicalMeasure_invariance_long_times (ω : SymplecticForm E) {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_reg : ∀ E_val ∈ I, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E_val) {E₀ : ℝ} (hE₀ : E₀ ∈ I) :
    IsFlowInvariantOn (hamFlow ω H) (hamFlowDomain ω H) (H ⁻¹' {E₀})
      (unnormMicrocanonicalMeasure H E₀) := by
  rw [isFlowInvariantOn_iff]
  intro t A hA_sub hA_dom hA_meas _
  exact unnormMicrocanonicalMeasure_hamFlow_image_on hH hI_open hE₀ (hI_reg E₀ hE₀) t hA_sub
    (fun x hx ↦ mem_hamFlowSlice_iff.mpr (hA_dom x hx)) hA_meas

/-- Long-time flow invariance of the normalized `microcanonicalMeasure` for a `C²` Hamiltonian
`H` at an energy `E₀` belonging to an open set `I` of regular values of `H`. -/
theorem microcanonicalMeasure_invariance_long_times (ω : SymplecticForm E) {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_reg : ∀ E_val ∈ I, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) H E_val) {E₀ : ℝ} (hE₀ : E₀ ∈ I) :
    IsFlowInvariantOn (hamFlow ω H) (hamFlowDomain ω H) (H ⁻¹' {E₀})
      (microcanonicalMeasure H E₀) := by
  have hunnorm := unnormMicrocanonicalMeasure_invariance_long_times ω hH hI_open hI_reg hE₀
  rw [isFlowInvariantOn_iff] at hunnorm ⊢
  intro t A hA_sub hA_dom hA_meas hΦA_meas
  rw [microcanonicalMeasure_apply, microcanonicalMeasure_apply,
    hunnorm t A hA_sub hA_dom hA_meas hΦA_meas]

end FlowPreservationAndLongTime

end Papers.arxiv_2604_25066
