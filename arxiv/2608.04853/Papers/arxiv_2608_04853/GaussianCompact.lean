module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Papers.arxiv_2608_04853.GaussianProcessCompact
public import Papers.arxiv_2608_04853.MainOperators
public import Papers.arxiv_2608_04853.PeriodicSeriesBounds

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Conditioning Stationary Gaussian Processes on Subgroups of Compact Groups (Theorem 3.2)

This module proves Theorem 3.2 (`\label{Theorem:MainCompactResult}`, `results.tex` lines 60–106,
`proofs.tex` lines 120–157) of Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on
Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Compact-group spectral bounds**: series representation of `k̂_Y`, automatic `L^∞` membership of
   `k̂_Y` and `A`, and `essSup A = ⨆ ξ_H, A(ξ_H) ≤ 1`.
2. **Contractive conditioning operator (`compactMinimalNormExtOp`)**: pointwise discrete-dual
   Fourier formula, unconditional `L²(G)` Fourier series expansion, supremum contraction bounds
   `‖M g‖² ≤ [sup ...] ‖g‖² ≤ ‖g‖²`, and interpolation bound `‖M_θ‖ ≤ 1`.
3. **Gaussian conditional expectation (`condExp_eq_compactMinimalNormExtOp`,
   `main_compact_result`)**: proves `P[X | σ(Y)] =ᵐ[P] M ∘ Y` via Plancherel–Fubini covariance
   orthogonality and Gaussian independence, and uniqueness of `M` when `W_Y` is dense in `L²(H)`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

/-! ### 4. Compact Spectral Bounds and Discrete-Dual Operator `compactMinimalNormExtOp` -/

private lemma eq_of_ae_count_compact {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} (h : f =ᵐ[Measure.count] g) (i : α) : f i = g i := by
  by_contra hne
  have h0 : Measure.count {x | ¬f x = g x} = 0 := ae_iff.mp h
  have hle : Measure.count ({i} : Set α) ≤ Measure.count {x | ¬f x = g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [Measure.count_singleton i, h0] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private lemma eq_of_ae_eq_count {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} (hμ : μ = Measure.count) {f g : α → β} (h : f =ᵐ[μ] g) (i : α) :
    f i = g i := by
  subst hμ
  exact eq_of_ae_count_compact h i

private lemma of_ae_count_compact {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : α → Prop} (h : ∀ᵐ x ∂(Measure.count : Measure α), p x) (i : α) : p i := by
  by_contra hni
  have h0 : Measure.count {x | ¬p x} = 0 := ae_iff.mp h
  have hle : Measure.count ({i} : Set α) ≤ Measure.count {x | ¬p x} :=
    measure_mono (Set.singleton_subset_iff.mpr hni)
  rw [Measure.count_singleton i, h0] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private lemma integral_count_tsum {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (f : X → E) :
    ∫ x, f x ∂(Measure.count : Measure X) = ∑' x, f x := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    exact tsum_congr fun x ↦ by simp [measureReal_def]
  · have hns : ¬ Summable f := by
      rwa [← summable_norm_iff, ← integrable_count_iff]
    rw [integral_undef hf, tsum_eq_zero_of_not_summable hns]

private lemma integral_perp_compact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {H : AddSubgroup G}
    (f : PontryaginDual.dualAnnihilator H.toSubgroup → ℝ) :
    ∫ ξPerp, f ξPerp ∂(Measure.count : Measure (PontryaginDual.dualAnnihilator H.toSubgroup)) =
      ∑' ξPerp, f ξPerp := by
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : DiscreteTopology (PontryaginDual.dualAnnihilator H.toSubgroup) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : Countable (PontryaginDual.dualAnnihilator H.toSubgroup) := Subtype.countable
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : MeasurableSingletonClass (PontryaginDual.dualAnnihilator H.toSubgroup) := inferInstance
  exact integral_count_tsum f

private lemma discreteTopology_quot_compact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] {H : AddSubgroup G}
    (hH : IsClosed (H : Set G)) :
    DiscreteTopology
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact discreteTopology_iff_forall_isOpen.mpr fun U ↦
    (quotientAnnihilatorEquivSubgroupDual hH).toHomeomorph.isOpen_image.mp (isOpen_discrete _)

private lemma countable_quot_compact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : AddSubgroup G} (hH : IsClosed (H : Set G)) :
    Countable
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology (PontryaginDual (Multiplicative H)) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative H)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable H
  have _ : Countable (PontryaginDual (Multiplicative H)) := countable_of_discrete_sigmaCompact _
  exact (quotientAnnihilatorEquivSubgroupDual hH).toEquiv.countable_iff.mpr inferInstance

section CompactExtensionOperator

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G} (hH : IsClosed (H : Set G))
  [MeasurableSpace (PontryaginDual (Multiplicative H))]
  [BorelSpace (PontryaginDual (Multiplicative H))]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]

/-- On a compact group `G`, the spectral density `k̂_X` is pointwise nonnegative everywhere on
`PontryaginDual (Multiplicative G)`. -/
theorem nonneg_kHat_of_compact {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (ξ : PontryaginDual (Multiplicative G)) :
    0 ≤ kHat ξ := by
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative G)) := inferInstance
  by_contra hlt
  have h0 : Measure.count {η : PontryaginDual (Multiplicative G) | ¬ 0 ≤ kHat η} = 0 :=
    ae_iff.mp hk.ae_nonneg
  have hle : Measure.count ({ξ} : Set _) ≤ Measure.count {η | ¬ 0 ≤ kHat η} :=
    measure_mono (Set.singleton_subset_iff.mpr hlt)
  rw [Measure.count_singleton ξ, h0] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

/-- Summability of `k̂_X` along every coset of `H⊥` when `G` is compact (`proofs.tex` line 133). -/
theorem summable_kHat_coset_of_compact {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (ξ : PontryaginDual (Multiplicative G)) :
    Summable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
      kHat (ξ * ξPerp.1)) := by
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : Countable (PontryaginDual.dualAnnihilator H.toSubgroup) := Subtype.countable
  have hsumG : Summable kHat := by
    have hint : Integrable kHat Measure.count := hk.integrable_kHat
    rw [integrable_count_iff] at hint
    exact hint.congr fun η ↦ Real.norm_of_nonneg (nonneg_kHat_of_compact hH hk η)
  exact hsumG.comp_injective fun _ _ hab ↦ Subtype.ext (mul_left_cancel hab)

/-- Series representation `k̂_Y(ξ_H) = ∑_{ξ⊥ ∈ H⊥} k̂_X(ξ_H + ξ⊥)` (`proofs.tex` line 123). -/
theorem restrictedSpectralDensity_compact_eq_tsum {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (_hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    restrictedSpectralDensity (compactSubgroupFourierDuality hH) kHat ξH =
      ∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, kHat (ξH.out * ξPerp.1) := by
  rw [restrictedSpectralDensity_def]
  exact integral_perp_compact _

/-- Automatic `L^∞(Ĝ / H⊥)` membership of `restrictedSpectralDensity` when `G` is compact
(`appendix.tex` Lemma `lem:INL2`, line 120). -/
theorem memLp_top_restrictedSpectralDensity_compact {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat) :
    MemLp (restrictedSpectralDensity (compactSubgroupFourierDuality hH) kHat) ⊤
      (compactSubgroupFourierDuality hH).systemH.μDual :=
  memLp_top_restrictedSpectralDensity_of_count (compactSubgroupFourierDuality hH) hk rfl rfl

/-- Series formula and contraction inequality `spectralExtensionRatio ≤ 1` everywhere on `Ĝ / H⊥`
when `G` is compact (`proofs.tex` lines 129–150). -/
theorem spectralExtensionRatio_compact_eq_and_le_one {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat ξH =
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          |kHat (ξH.out * ξPerp.1)| ^ 2) /
          |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            kHat (ξH.out * ξPerp.1)| ^ 2 ∧
      spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat ξH ≤ 1 := by
  have hsum := summable_kHat_coset_of_compact hH hk ξH.out
  have hnn : ∀ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      0 ≤ kHat (ξH.out * ξPerp.1) :=
    fun ξPerp ↦ nonneg_kHat_of_compact hH hk _
  have heq : spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat ξH =
      (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        kHat (ξH.out * ξPerp.1) ^ 2) /
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          kHat (ξH.out * ξPerp.1)) ^ 2 := by
    rw [spectralExtensionRatio_def, restrictedSpectralDensity_compact_eq_tsum hH hk,
      show (compactSubgroupFourierDuality hH).μPerp = Measure.count from rfl,
      integral_perp_compact (G := G) (H := H)]
  refine ⟨?_, ?_⟩
  · rw [heq, sq_abs]
    congr 2; ext ξPerp; rw [sq_abs]
  · rw [heq]
    exact tsum_sq_div_sq_tsum_le_one hnn hsum

/-- Automatic `L^∞(Ĝ / H⊥)` membership of `spectralExtensionRatio` on compact `G`. -/
theorem memLp_top_spectralExtensionRatio_compact {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat) :
    MemLp (spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat) ⊤
      (compactSubgroupFourierDuality hH).systemH.μDual := by
  refine memLp_top_of_bound
    (aestronglyMeasurable_spectralExtensionRatio (compactSubgroupFourierDuality hH) hk) 1
    (.of_forall fun ξH ↦ ?_)
  rw [Real.norm_of_nonneg (nonneg_spectralExtensionRatio _ _ _)]
  exact (spectralExtensionRatio_compact_eq_and_le_one hH hk ξH).2

/-- Supremum identity `essSup A = ⨆ ξH, A(ξH) ≤ 1` on `Ĝ / H⊥` when `G` is compact. -/
theorem essSup_spectralExtensionRatio_compact_eq_iSup {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat) :
    essSup (spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat)
        (compactSubgroupFourierDuality hH).systemH.μDual =
      ⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          |kHat (ξH.out * ξPerp.1)| ^ 2) /
          |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            kHat (ξH.out * ξPerp.1)| ^ 2 := by
  classical
  have _ := discreteTopology_quot_compact hH
  have _ : MeasurableSingletonClass
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    inferInstance
  let A := spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat
  have hpt : ∀ ξH, A ξH =
      (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        |kHat (ξH.out * ξPerp.1)| ^ 2) /
        |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          kHat (ξH.out * ξPerp.1)| ^ 2 :=
    fun ξH ↦ (spectralExtensionRatio_compact_eq_and_le_one hH hk ξH).1
  simp_rw [← hpt]
  have hbdd : BddAbove (Set.range A) :=
    ⟨1, by rintro _ ⟨ξH, rfl⟩; exact (spectralExtensionRatio_compact_eq_and_le_one hH hk ξH).2⟩
  have _ : NeZero (Measure.count : Measure
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)) :=
    ⟨fun h0 ↦ by
      have h1 : Measure.count ({(1 : PontryaginDual (Multiplicative G) ⧸
          PontryaginDual.dualAnnihilator H.toSubgroup)} : Set _) = 1 := Measure.count_singleton 1
      simp [h0] at h1⟩
  have hcob : IsCoboundedUnder (· ≤ ·) (ae Measure.count) A :=
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc
      exact (nonneg_spectralExtensionRatio _ _ 1).trans (eq_of_ae_count_compact
        (hc.mono fun x hx ↦ max_eq_right hx) 1 ▸ le_max_left _ _)⟩
  have h1 : essSup A Measure.count ≤ ⨆ ξH, A ξH :=
    essSup_le_of_ae_le _ (.of_forall fun ξH ↦ le_ciSup hbdd ξH) hcob
  have h2 : (⨆ ξH, A ξH) ≤ essSup A Measure.count := by
    have hae : A ≤ᵐ[Measure.count] fun _ ↦ essSup A Measure.count :=
      ae_le_essSup ⟨1, eventually_map.mpr (.of_forall fun ξH ↦
        (spectralExtensionRatio_compact_eq_and_le_one hH hk ξH).2)⟩
    refine ciSup_le fun ξH ↦ ?_
    by_contra hgt
    push Not at hgt
    have h0 : Measure.count {η | ¬ A η ≤ essSup A Measure.count} = 0 := ae_iff.mp hae
    have hle : Measure.count ({ξH} : Set _) ≤
        Measure.count {η | ¬ A η ≤ essSup A Measure.count} :=
      measure_mono (Set.singleton_subset_iff.mpr (not_le.mpr hgt))
    rw [Measure.count_singleton ξH, h0] at hle
    exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
  exact le_antisymm h1 h2

/-- Bounded `L²(H) →L[ℝ] L²(G)` minimal-norm extension / Gaussian conditioning operator `M` on a
compact abelian group `G` (`results.tex` Theorem 3.2, lines 63–66). -/
def compactMinimalNormExtOp {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat) :
    Lp ℝ 2 (@addHaarProb H _ _ _ (isCompact_iff_compactSpace.mp hH.isCompact) _ _) →L[ℝ]
      Lp ℝ 2 (addHaarProb G) :=
  l2MinimalNormExtOp (compactSubgroupFourierDuality hH) hk
    (memLp_top_spectralExtensionRatio_compact hH hk)

/-- Pointwise (everywhere on `Ĝ`) Fourier multiplier formula for `compactMinimalNormExtOp`
(`results.tex` line 64):
`(M g)ˆ(ξ) = ĝ(ξ + H⊥) · k̂_X(ξ) / k̂_Y(ξ + H⊥)` (with `0 / 0 = 0`). -/
theorem compactMinimalNormExtOp_plancherelReal {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (g : Lp ℝ 2 (@addHaarProb H _ _ _ (isCompact_iff_compactSpace.mp hH.isCompact) _ _))
    (ξ : PontryaginDual (Multiplicative G)) :
    ((compactSubgroupFourierDuality hH).systemG.plancherelReal
        (compactMinimalNormExtOp hH hk g) :
      PontryaginDual (Multiplicative G) → ℂ) ξ =
      ((compactSubgroupFourierDuality hH).systemH.plancherelReal g :
        (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ)
        (QuotientGroup.mk ξ) *
        ((kHat ξ : ℂ) /
          (restrictedSpectralDensity (compactSubgroupFourierDuality hH) kHat
            (QuotientGroup.mk ξ) : ℂ)) := by
  have _ := discreteTopology_quot_compact hH
  have _ : MeasurableSingletonClass
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    inferInstance
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : DiscreteTopology (PontryaginDual.dualAnnihilator H.toSubgroup) := inferInstance
  have _ : MeasurableSingletonClass (PontryaginDual.dualAnnihilator H.toSubgroup) := inferInstance
  dsimp only [compactMinimalNormExtOp]
  let ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup :=
    QuotientGroup.mk ξ
  have hmem : (ξH.out)⁻¹ * ξ ∈ PontryaginDual.dualAnnihilator H.toSubgroup :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' ξH)
  let ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨(ξH.out)⁻¹ * ξ, hmem⟩
  have hmul : ξH.out * ξPerp.1 = ξ := mul_inv_cancel_left ξH.out ξ
  have hae := l2MinimalNormExtOp_plancherelReal_coset_ae (compactSubgroupFourierDuality hH) hk
    (memLp_top_spectralExtensionRatio_compact hH hk) g
  have hpt := of_ae_count_compact (of_ae_count_compact hae ξH) ξPerp
  rwa [hmul] at hpt

/-- Unconditional `L²(G)` Fourier series expansion of `compactMinimalNormExtOp hH hk g`
(`results.tex` lines 68–76): `M g = ∑_{ξ ∈ Ĝ} ĝ(ξ + H⊥) (k̂_X(ξ) / k̂_Y(ξ + H⊥)) ξ`. -/
theorem hasSum_compactMinimalNormExtOp {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (g : Lp ℝ 2 (@addHaarProb H _ _ _ (isCompact_iff_compactSpace.mp hH.isCompact) _ _)) :
    HasSum
      (fun ξ : PontryaginDual (Multiplicative G) ↦
        (((compactSubgroupFourierDuality hH).systemH.plancherelReal g :
            (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ)
            (QuotientGroup.mk ξ) *
          ((kHat ξ : ℂ) /
            (restrictedSpectralDensity (compactSubgroupFourierDuality hH) kHat
              (QuotientGroup.mk ξ) : ℂ))) • charLp2 ξ)
      ((compactSubgroupFourierDuality hH).systemG.lpRealToComplex
        (compactMinimalNormExtOp hH hk g)) := by
  have hsum := hasSum_plancherel_charLp2 hH
    ((compactSubgroupFourierDuality hH).systemG.lpRealToComplex
      (compactMinimalNormExtOp hH hk g))
  exact hsum.congr_fun fun ξ ↦ by
    congr 1
    have hdef : ((compactSubgroupFourierDuality hH).systemG.plancherelReal
        (compactMinimalNormExtOp hH hk g) : PontryaginDual (Multiplicative G) → ℂ) ξ =
        ((compactSubgroupFourierDuality hH).systemG.plancherel
          ((compactSubgroupFourierDuality hH).systemG.lpRealToComplex
            (compactMinimalNormExtOp hH hk g)) : PontryaginDual (Multiplicative G) → ℂ) ξ :=
      congrArg (fun φ : Lp ℂ 2 _ ↦ (φ : _ → ℂ) ξ)
        ((compactSubgroupFourierDuality hH).systemG.plancherelReal_def
          (compactMinimalNormExtOp hH hk g))
    exact (compactMinimalNormExtOp_plancherelReal hH hk g ξ).symm.trans hdef

/-- Contraction and discrete-dual supremum bounds for `compactMinimalNormExtOp`
(`results.tex` lines 80–96):
`‖M g‖² ≤ [sup_{ξ_H} (∑ |k̂_X|²) / |∑ k̂_X|²] ‖g‖² ≤ ‖g‖²`. -/
theorem norm_sq_compactMinimalNormExtOp_le {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    (g : Lp ℝ 2 (@addHaarProb H _ _ _ (isCompact_iff_compactSpace.mp hH.isCompact) _ _)) :
    ‖compactMinimalNormExtOp hH hk g‖ ^ 2 ≤
        (⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
          (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            |kHat (ξH.out * ξPerp.1)| ^ 2) /
            |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
              kHat (ξH.out * ξPerp.1)| ^ 2) * ‖g‖ ^ 2 ∧
      (⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          |kHat (ξH.out * ξPerp.1)| ^ 2) /
          |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            kHat (ξH.out * ξPerp.1)| ^ 2) * ‖g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h1 : ‖compactMinimalNormExtOp hH hk g‖ ^ 2 ≤
      ‖compactMinimalNormExtOp hH hk‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((compactMinimalNormExtOp hH hk).le_opNorm g) 2
  have hop : ‖compactMinimalNormExtOp hH hk‖ ^ 2 =
      ⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          |kHat (ξH.out * ξPerp.1)| ^ 2) /
          |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            kHat (ξH.out * ξPerp.1)| ^ 2 :=
    (opNorm_sq_l2MinimalNormExtOp (compactSubgroupFourierDuality hH) hk
      (memLp_top_spectralExtensionRatio_compact hH hk)).trans
      (essSup_spectralExtensionRatio_compact_eq_iSup hH hk)
  have hiSup_le :
      (⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
        (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          |kHat (ξH.out * ξPerp.1)| ^ 2) /
          |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            kHat (ξH.out * ξPerp.1)| ^ 2) ≤ 1 := by
    refine ciSup_le fun ξH ↦ ?_
    obtain ⟨heq, hle⟩ := spectralExtensionRatio_compact_eq_and_le_one hH hk ξH
    rwa [← heq]
  exact ⟨hop ▸ h1, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hiSup_le (sq_nonneg _)⟩

/-- Operator-norm contraction `‖compactMinimalNormExtOp hH hk‖ ≤ 1`. -/
theorem opNorm_compactMinimalNormExtOp_le_one {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat) :
    ‖compactMinimalNormExtOp hH hk‖ ≤ 1 :=
  (compactMinimalNormExtOp hH hk).opNorm_le_bound zero_le_one fun g ↦ by
    rw [one_mul]
    obtain ⟨h1, h2⟩ := norm_sq_compactMinimalNormExtOp_le hH hk g
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2)

/-- Interpolation restriction `M_θ : 𝒩(H)_θ →L[ℝ] 𝒩(G)_θ` on compact `G`
(`results.tex` line 103). -/
def compactInterpMinimalNormExtOp {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    InterpolationRKHS
        (hk.restrictSubgroup (compactSubgroupFourierDuality hH)
          (memLp_top_restrictedSpectralDensity_compact hH hk)) θ →L[ℝ]
      InterpolationRKHS hk θ :=
  interpMinimalNormExtOp (compactSubgroupFourierDuality hH) hk
    (memLp_top_restrictedSpectralDensity_compact hH hk)
    (memLp_top_spectralExtensionRatio_compact hH hk) hθ

/-- Contraction bound `‖M_θ‖ ≤ 1` for the interpolated operator on compact `G`
(`results.tex` line 104). -/
theorem opNorm_compactInterpMinimalNormExtOp_le_one {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (compactSubgroupFourierDuality hH).systemG k kHat)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖compactInterpMinimalNormExtOp hH hk hθ‖ ≤ 1 := by
  have h1 := norm_interpMinimalNormExtOp_le (compactSubgroupFourierDuality hH) hk
    (memLp_top_restrictedSpectralDensity_compact hH hk)
    (memLp_top_spectralExtensionRatio_compact hH hk) hθ
  have hS_le : essSup (spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat)
      (compactSubgroupFourierDuality hH).systemH.μDual ≤ 1 := by
    rw [essSup_spectralExtensionRatio_compact_eq_iSup hH hk]
    refine ciSup_le fun ξH ↦ ?_
    obtain ⟨heq, hle⟩ := spectralExtensionRatio_compact_eq_and_le_one hH hk ξH
    rwa [← heq]
  have hS_nn : 0 ≤ essSup (spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat)
      (compactSubgroupFourierDuality hH).systemH.μDual := by
    rw [← opNorm_sq_l2MinimalNormExtOp (compactSubgroupFourierDuality hH) hk
      (memLp_top_spectralExtensionRatio_compact hH hk)]
    exact sq_nonneg _
  calc ‖compactInterpMinimalNormExtOp hH hk hθ‖
      ≤ essSup (spectralExtensionRatio (compactSubgroupFourierDuality hH) kHat)
          (compactSubgroupFourierDuality hH).systemH.μDual ^ (θ / 2) := h1
    _ ≤ (1 : ℝ) ^ (θ / 2) := Real.rpow_le_rpow hS_nn hS_le (div_nonneg hθ.1 zero_le_two)
    _ = 1 := Real.one_rpow _

end CompactExtensionOperator

/-! ### 5. Gaussian Conditional Expectation `M Y = 𝔼(X | Y)` and Theorem 3.2 -/

section ConditionalExpectation

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G} {hH : IsClosed (H : Set G)} [CompactSpace H]
  [MeasurableSpace (Lp ℝ 2 (addHaarProb G))] [BorelSpace (Lp ℝ 2 (addHaarProb G))]
  [MeasurableSpace (Lp ℝ 2 (addHaarProb H))] [BorelSpace (Lp ℝ 2 (addHaarProb H))]
  [MeasurableSpace (PontryaginDual (Multiplicative H))]
  [BorelSpace (PontryaginDual (Multiplicative H))]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma plancherelReal_toLp_continuousMap {A Dual : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual] [DiscreteTopology Dual]
    [MeasurableSpace Dual] [BorelSpace Dual] {pair : A → Dual → Circle}
    (sys : FourierDualityPair A Dual pair) [IsProbabilityMeasure sys.μA]
    (hDual : sys.μDual = Measure.count) (f : C(A, ℝ)) (ξ : Dual) :
    (sys.plancherelReal (ContinuousMap.toLp 2 sys.μA ℝ f) : Dual → ℂ) ξ =
      ∫ x : A, (f x : ℂ) * star (pair x ξ : ℂ) ∂sys.μA := by
  have _ : MeasurableSingletonClass Dual := inferInstance
  let fC : A → ℂ := fun x ↦ (f x : ℂ)
  have hf1 : MemLp fC 1 sys.μA :=
    Complex.ofRealCLM.comp_memLp' (ContinuousMap.memLp (p := 1) sys.μA ℝ f)
  have hf2 : MemLp fC 2 sys.μA :=
    Complex.ofRealCLM.comp_memLp' (ContinuousMap.memLp (p := 2) sys.μA ℝ f)
  have hLp : sys.lpRealToComplex (ContinuousMap.toLp 2 sys.μA ℝ f) = hf2.toLp fC := by
    apply Lp.ext
    filter_upwards [sys.lpRealToComplex_ae_eq (ContinuousMap.toLp 2 sys.μA ℝ f),
      ContinuousMap.coeFn_toLp (p := 2) (μ := sys.μA) (𝕜 := ℝ) f, hf2.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3]
  have hae := sys.plancherel_ae_eq_fourierTransform hf1 hf2
  rw [← hLp, ← sys.plancherelReal_def] at hae
  exact eq_of_ae_eq_count hDual hae ξ

private lemma integral_stationary_char_prob {A Dual : Type*} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [DiscreteTopology Dual] [Countable Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    {pair : A → Dual → Circle} (sysA : FourierDualityPair A Dual pair)
    [IsProbabilityMeasure sysA.μA] (hDual : sysA.μDual = Measure.count)
    (hsep : ∀ η : Dual, η ≠ 1 → ∃ z : A, pair z η ≠ 1)
    {k : A → A → ℝ} {kHat : Dual → ℝ} (hk : IsStationaryKernel sysA k kHat)
    (ξ : Dual) (y : A) :
    ∫ x : A, (k x y : ℂ) * star (pair x ξ : ℂ) ∂sysA.μA =
      (kHat ξ : ℂ) * star (pair y ξ : ℂ) := by
  classical
  have hk_int : Integrable kHat (Measure.count : Measure Dual) := hDual ▸ hk.integrable_kHat
  let Φ : A × Dual → ℂ := fun p ↦
    (kHat p.2 : ℂ) * (pair (p.1 - y) p.2 : ℂ) * star (pair p.1 ξ : ℂ)
  have hΦ_meas : AEStronglyMeasurable Φ (sysA.μA.prod (Measure.count : Measure Dual)) := by
    refine Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun p : A × Dual ↦ (kHat p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_of_countable kHat).comp measurable_snd)
    have hm2 : Continuous (fun p : A × Dual ↦ (pair (p.1 - y) p.2 : ℂ)) :=
      sysA.continuous_pair.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    have hm3 : Continuous (fun p : A × Dual ↦ star (pair p.1 ξ : ℂ)) :=
      continuous_star.comp ((sysA.continuous_pair_left ξ).comp continuous_fst)
    exact (hm1.mul hm2.measurable).mul hm3.measurable
  have hdom : Integrable (fun p : A × Dual ↦ (1 : ℝ) * ‖kHat p.2‖)
      (sysA.μA.prod (Measure.count : Measure Dual)) :=
    (integrable_const (1 : ℝ)).mul_prod hk_int.norm
  have hΦ_int : Integrable Φ (sysA.μA.prod (Measure.count : Measure Dual)) :=
    hdom.mono' hΦ_meas (.of_forall fun p ↦ by
      dsimp only [Φ]
      rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, norm_star,
        Circle.norm_coe, mul_one, one_mul])
  have hlhs : ∫ x : A, (k x y : ℂ) * star (pair x ξ : ℂ) ∂sysA.μA =
      ∫ x : A, ∫ ζ : Dual, Φ (x, ζ) ∂Measure.count ∂sysA.μA := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Φ]
    rw [hk.integral_eq x y, hDual, ← integral_mul_const]
  rw [hlhs, ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  have hinner : ∀ ζ : Dual,
      ∫ x : A, Φ (x, ζ) ∂sysA.μA =
        if ζ = ξ then (kHat ξ : ℂ) * star (pair y ξ : ℂ) else 0 := fun ζ ↦ by
    have hfactor : ∀ x : A, Φ (x, ζ) =
        ((kHat ζ : ℂ) * star (pair y ζ : ℂ)) * star (pair x (ζ⁻¹ * ξ) : ℂ) := fun x ↦ by
      dsimp only [Φ]
      have hsub : (pair (x - y) ζ : ℂ) = (pair x ζ : ℂ) * star (pair y ζ : ℂ) := by
        rw [sub_eq_add_neg, sysA.pair_add_left, sysA.pair_neg_left, Circle.coe_mul,
          Circle.coe_inv_eq_conj, ← RCLike.star_def]
      have hmul_c : star (pair x (ζ⁻¹ * ξ) : ℂ) =
          (pair x ζ : ℂ) * star (pair x ξ : ℂ) := by
        rw [sysA.pair_mul_right, sysA.pair_inv_right, Circle.coe_mul, Circle.coe_inv_eq_conj,
          ← RCLike.star_def, star_mul', star_star, mul_comm]
      rw [hsub, hmul_c]
      ring
    simp_rw [hfactor, integral_const_mul]
    rw [sysA.integral_pair_star_of_prob hsep (ζ⁻¹ * ξ)]
    by_cases hζ : ζ = ξ
    · subst hζ
      rw [inv_mul_cancel, Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply, mul_one,
        ite_eq_left rfl]
    · have hne : ζ⁻¹ * ξ ≠ 1 := fun h1 ↦ hζ (inv_mul_eq_one.mp h1)
      simp [hζ, hne]
  simp_rw [hinner]
  have _ : MeasurableSingletonClass Dual := inferInstance
  rw [integral_count_tsum, tsum_ite_eq]

private lemma integral_plancherelReal_X_mul_star_Y
    [DecidableEq
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (proc : StationaryGaussianCompactProcess G H hH Ω P)
    (ξ : PontryaginDual (Multiplicative G))
    (ηH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    ∫ ω, ((compactSubgroupFourierDuality hH).systemG.plancherelReal (proc.X ω) : _ → ℂ) ξ *
        star (((compactSubgroupFourierDuality hH).systemH.plancherelReal (proc.Y ω) : _ → ℂ) ηH)
      ∂P =
      if QuotientGroup.mk ξ = ηH then (proc.kHatX ξ : ℂ) else 0 := by
  let sys := compactSubgroupFourierDuality hH
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : IsProbabilityMeasure sys.systemG.μA := isProbabilityMeasure_addHaarProb G
  have _ : IsProbabilityMeasure sys.systemH.μA := isProbabilityMeasure_addHaarProb H
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ := discreteTopology_quot_compact hH
  have _ := countable_quot_compact hH
  let μG := addHaarProb G
  let μH := addHaarProb H
  let Ψ : Ω × (G × H) → ℂ := fun q ↦
    ((proc.Xtilde q.1 q.2.1 * proc.Xtilde q.1 (q.2.2 : G) : ℝ) : ℂ) *
      (star (ξ (Multiplicative.ofAdd q.2.1) : ℂ) * (quotCharEval ηH q.2.2 : ℂ))
  have hm_evG : Measurable (fun q : Ω × (G × H) ↦ proc.Xtilde q.1 q.2.1) :=
    continuous_eval.measurable.comp
      ((proc.measurable_Xtilde.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm_evH : Measurable (fun q : Ω × (G × H) ↦ proc.Xtilde q.1 (q.2.2 : G)) :=
    continuous_eval.measurable.comp
      ((proc.measurable_Xtilde.comp measurable_fst).prodMk
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)))
  have hm_char : Continuous (fun p : G × H ↦
      star (ξ (Multiplicative.ofAdd p.1) : ℂ) * (quotCharEval ηH p.2 : ℂ)) :=
    (continuous_star.comp ((sys.systemG.continuous_pair_left ξ).comp continuous_fst)).mul
      ((continuous_quotCharEval_left ηH).comp continuous_snd)
  have hΨ_meas : AEStronglyMeasurable Ψ (P.prod (μG.prod μH)) :=
    ((Complex.continuous_ofReal.measurable.comp (hm_evG.mul hm_evH)).mul
      (hm_char.measurable.comp measurable_snd)).aestronglyMeasurable
  have hXt_sq : Integrable (fun ω ↦ ‖proc.Xtilde ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm proc.measurable_Xtilde.aestronglyMeasurable).mp
      proc.hasGaussianLaw_Xtilde.memLp_two
  have hΨ_int : Integrable Ψ (P.prod (μG.prod μH)) :=
    (hXt_sq.mul_prod (integrable_const (1 : ℝ))).mono' hΨ_meas (.of_forall fun q ↦ by
      dsimp only [Ψ]
      rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, norm_star, Circle.norm_coe,
        Circle.norm_coe, mul_one, mul_one, mul_one]
      calc ‖proc.Xtilde q.1 q.2.1‖ * ‖proc.Xtilde q.1 (q.2.2 : G)‖
          ≤ ‖proc.Xtilde q.1‖ * ‖proc.Xtilde q.1‖ :=
            mul_le_mul ((proc.Xtilde q.1).norm_coe_le_norm _)
              ((proc.Xtilde q.1).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
        _ = ‖proc.Xtilde q.1‖ ^ 2 := (sq _).symm)
  have hlhs : ∫ ω, (sys.systemG.plancherelReal (proc.X ω) : _ → ℂ) ξ *
        star ((sys.systemH.plancherelReal (proc.Y ω) : _ → ℂ) ηH) ∂P =
      ∫ ω, ∫ p : G × H, Ψ (ω, p) ∂(μG.prod μH) ∂P := by
    refine integral_congr_ae (proc.ae_toLp_Xtilde.mono fun ω hω ↦ ?_)
    dsimp only
    rw [← hω]
    have h1 := plancherelReal_toLp_continuousMap sys.systemG rfl (proc.Xtilde ω) ξ
    have h2 := plancherelReal_toLp_continuousMap sys.systemH rfl
      (restrictContinuousMapCLM H (proc.Xtilde ω)) ηH
    change (sys.systemG.plancherelReal
          (ContinuousMap.toLp 2 sys.systemG.μA ℝ (proc.Xtilde ω)) : _ → ℂ) ξ *
        star ((sys.systemH.plancherelReal
          (ContinuousMap.toLp 2 sys.systemH.μA ℝ
            (restrictContinuousMapCLM H (proc.Xtilde ω))) : _ → ℂ) ηH) = _
    rw [h1, h2, RCLike.star_def, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [Ψ]
    rw [restrictContinuousMapCLM_apply, map_mul, Complex.conj_ofReal, ← RCLike.star_def,
      star_star, Complex.ofReal_mul]
    ring
  rw [hlhs, ← integral_prod Ψ hΨ_int, integral_prod_symm Ψ hΨ_int]
  let Kcov : G × H → ℂ := fun p ↦
    (proc.covKernel p.1 (p.2 : G) : ℂ) *
      (star (ξ (Multiplicative.ofAdd p.1) : ℂ) * (quotCharEval ηH p.2 : ℂ))
  have hKcov_eq : ∀ p : G × H, ∫ ω, Ψ (ω, p) ∂P = Kcov p := fun p ↦ by
    dsimp only [Ψ, Kcov]
    rw [proc.covKernel_apply, integral_mul_const, integral_complex_ofReal]
  simp_rw [hKcov_eq]
  have hKcov_int : Integrable Kcov (μG.prod μH) := by
    have h := hΨ_int.integral_prod_right
    exact h.congr (.of_forall hKcov_eq)
  rw [integral_prod_symm Kcov hKcov_int]
  have hG_step : ∀ y : H,
      ∫ x : G, Kcov (x, y) ∂μG =
        (proc.kHatX ξ : ℂ) * star (quotCharEval ((QuotientGroup.mk ξ) * ηH⁻¹) y : ℂ) := fun y ↦ by
    have hrew : (fun x : G ↦ Kcov (x, y)) = fun x : G ↦
        ((proc.covKernel x (y : G) : ℂ) * star (ξ (Multiplicative.ofAdd x) : ℂ)) *
          (quotCharEval ηH y : ℂ) := funext fun x ↦ by dsimp only [Kcov]; ring
    have hinner : ∫ x : G, (proc.covKernel x (y : G) : ℂ) *
          star (ξ (Multiplicative.ofAdd x) : ℂ) ∂μG =
        (proc.kHatX ξ : ℂ) * star (ξ (Multiplicative.ofAdd (y : G)) : ℂ) :=
      integral_stationary_char_prob sys.systemG rfl
        (fun η hη ↦ by
          by_contra hall; push Not at hall
          exact hη (PontryaginDual.ext fun z ↦ hall z.toAdd))
        proc.stationary_covKernel ξ (y : G)
    rw [hrew, integral_mul_const, hinner]
    have hchar : star (quotCharEval ((QuotientGroup.mk ξ) * ηH⁻¹) y : ℂ) =
        star (ξ (Multiplicative.ofAdd (y : G)) : ℂ) * (quotCharEval ηH y : ℂ) := by
      rw [quotCharEval_mul, quotCharEval_inv, quotCharEval_mk, Circle.coe_mul,
        Circle.coe_inv_eq_conj, ← RCLike.star_def, star_mul', star_star, mul_comm]
    rw [hchar]; ring
  simp_rw [hG_step, integral_const_mul]
  have hH_orth := sys.systemH.integral_pair_star_of_prob
    (fun ζH hζH ↦ by
      refine Quotient.inductionOn' ζH (fun ζ hne ↦ ?_) hζH
      by_contra hall; push Not at hall; apply hne
      exact (QuotientGroup.eq_one_iff _).mpr <|
        PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦ by
          have h1 := hall ⟨x.toAdd, hx⟩
          rwa [quotCharEval_mk, Subtype.coe_mk, ofAdd_toAdd] at h1)
    ((QuotientGroup.mk ξ) * ηH⁻¹)
  change (proc.kHatX ξ : ℂ) *
      ∫ y : H, star (quotCharEval ((QuotientGroup.mk ξ) * ηH⁻¹) y : ℂ) ∂sys.systemH.μA = _
  rw [hH_orth]
  by_cases hmk : QuotientGroup.mk ξ = ηH
  · subst hmk; simp
  · have hne : (QuotientGroup.mk ξ) * ηH⁻¹ ≠ 1 := fun h1 ↦ hmk (mul_inv_eq_one.mp h1)
    simp [hmk, hne]

private lemma integral_plancherelReal_Y_mul_star_Y
    [DecidableEq
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (proc : StationaryGaussianCompactProcess G H hH Ω P)
    (ξH ηH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    ∫ ω, ((compactSubgroupFourierDuality hH).systemH.plancherelReal (proc.Y ω) : _ → ℂ) ξH *
        star (((compactSubgroupFourierDuality hH).systemH.plancherelReal (proc.Y ω) : _ → ℂ) ηH)
      ∂P =
      if ξH = ηH then
        (restrictedSpectralDensity (compactSubgroupFourierDuality hH) proc.kHatX ηH : ℂ)
      else 0 := by
  let sys := compactSubgroupFourierDuality hH
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : IsProbabilityMeasure sys.systemH.μA := isProbabilityMeasure_addHaarProb H
  have _ := discreteTopology_quot_compact hH
  have _ := countable_quot_compact hH
  let μH := addHaarProb H
  have hkY := proc.stationary_covKernel.restrictSubgroup sys
    (memLp_top_restrictedSpectralDensity_compact hH proc.stationary_covKernel)
  let Ψ : Ω × (H × H) → ℂ := fun q ↦
    ((proc.Xtilde q.1 (q.2.1 : G) * proc.Xtilde q.1 (q.2.2 : G) : ℝ) : ℂ) *
      (star (quotCharEval ξH q.2.1 : ℂ) * (quotCharEval ηH q.2.2 : ℂ))
  have hm_ev1 : Measurable (fun q : Ω × (H × H) ↦ proc.Xtilde q.1 (q.2.1 : G)) :=
    continuous_eval.measurable.comp
      ((proc.measurable_Xtilde.comp measurable_fst).prodMk
        (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)))
  have hm_ev2 : Measurable (fun q : Ω × (H × H) ↦ proc.Xtilde q.1 (q.2.2 : G)) :=
    continuous_eval.measurable.comp
      ((proc.measurable_Xtilde.comp measurable_fst).prodMk
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)))
  have hm_char : Continuous (fun p : H × H ↦
      star (quotCharEval ξH p.1 : ℂ) * (quotCharEval ηH p.2 : ℂ)) :=
    (continuous_star.comp ((continuous_quotCharEval_left ξH).comp continuous_fst)).mul
      ((continuous_quotCharEval_left ηH).comp continuous_snd)
  have hΨ_meas : AEStronglyMeasurable Ψ (P.prod (μH.prod μH)) :=
    ((Complex.continuous_ofReal.measurable.comp (hm_ev1.mul hm_ev2)).mul
      (hm_char.measurable.comp measurable_snd)).aestronglyMeasurable
  have hXt_sq : Integrable (fun ω ↦ ‖proc.Xtilde ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm proc.measurable_Xtilde.aestronglyMeasurable).mp
      proc.hasGaussianLaw_Xtilde.memLp_two
  have hΨ_int : Integrable Ψ (P.prod (μH.prod μH)) :=
    (hXt_sq.mul_prod (integrable_const (1 : ℝ))).mono' hΨ_meas (.of_forall fun q ↦ by
      dsimp only [Ψ]
      rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, norm_star, Circle.norm_coe,
        Circle.norm_coe, mul_one, mul_one, mul_one]
      calc ‖proc.Xtilde q.1 (q.2.1 : G)‖ * ‖proc.Xtilde q.1 (q.2.2 : G)‖
          ≤ ‖proc.Xtilde q.1‖ * ‖proc.Xtilde q.1‖ :=
            mul_le_mul ((proc.Xtilde q.1).norm_coe_le_norm _)
              ((proc.Xtilde q.1).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
        _ = ‖proc.Xtilde q.1‖ ^ 2 := (sq _).symm)
  have hlhs : ∫ ω, (sys.systemH.plancherelReal (proc.Y ω) : _ → ℂ) ξH *
        star ((sys.systemH.plancherelReal (proc.Y ω) : _ → ℂ) ηH) ∂P =
      ∫ ω, ∫ p : H × H, Ψ (ω, p) ∂(μH.prod μH) ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have h1 := plancherelReal_toLp_continuousMap sys.systemH rfl
      (restrictContinuousMapCLM H (proc.Xtilde ω)) ξH
    have h2 := plancherelReal_toLp_continuousMap sys.systemH rfl
      (restrictContinuousMapCLM H (proc.Xtilde ω)) ηH
    change (sys.systemH.plancherelReal
          (ContinuousMap.toLp 2 sys.systemH.μA ℝ
            (restrictContinuousMapCLM H (proc.Xtilde ω))) : _ → ℂ) ξH *
        star ((sys.systemH.plancherelReal
          (ContinuousMap.toLp 2 sys.systemH.μA ℝ
            (restrictContinuousMapCLM H (proc.Xtilde ω))) : _ → ℂ) ηH) = _
    rw [h1, h2, RCLike.star_def, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [Ψ]
    rw [restrictContinuousMapCLM_apply, restrictContinuousMapCLM_apply, map_mul,
      Complex.conj_ofReal, ← RCLike.star_def, star_star, Complex.ofReal_mul]
    ring
  rw [hlhs, ← integral_prod Ψ hΨ_int, integral_prod_symm Ψ hΨ_int]
  let KcovH : H × H → ℂ := fun p ↦
    (restrictedKernel H proc.covKernel p.1 p.2 : ℂ) *
      (star (quotCharEval ξH p.1 : ℂ) * (quotCharEval ηH p.2 : ℂ))
  have hKcov_eq : ∀ p : H × H, ∫ ω, Ψ (ω, p) ∂P = KcovH p := fun p ↦ by
    dsimp only [Ψ, KcovH]
    rw [restrictedKernel_apply, proc.covKernel_apply, integral_mul_const, integral_complex_ofReal]
  simp_rw [hKcov_eq]
  have hKcov_int : Integrable KcovH (μH.prod μH) :=
    hΨ_int.integral_prod_right.congr (.of_forall hKcov_eq)
  rw [integral_prod_symm KcovH hKcov_int]
  have hsepH : ∀ ζH : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup,
      ζH ≠ 1 → ∃ z : H, quotCharEval ζH z ≠ 1 := fun ζH hζH ↦ by
    refine Quotient.inductionOn' ζH (fun ζ hne ↦ ?_) hζH
    by_contra hall; push Not at hall; apply hne
    exact (QuotientGroup.eq_one_iff _).mpr <|
      PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦ by
        have h1 := hall ⟨x.toAdd, hx⟩
        rwa [quotCharEval_mk, Subtype.coe_mk, ofAdd_toAdd] at h1
  have hH_step : ∀ y : H,
      ∫ x : H, KcovH (x, y) ∂μH =
        (restrictedSpectralDensity sys proc.kHatX ξH : ℂ) *
          star (quotCharEval (ξH * ηH⁻¹) y : ℂ) := fun y ↦ by
    have hrew : (fun x : H ↦ KcovH (x, y)) = fun x : H ↦
        ((restrictedKernel H proc.covKernel x y : ℂ) * star (quotCharEval ξH x : ℂ)) *
          (quotCharEval ηH y : ℂ) := funext fun x ↦ by dsimp only [KcovH]; ring
    have hinner : ∫ x : H, (restrictedKernel H proc.covKernel x y : ℂ) *
          star (quotCharEval ξH x : ℂ) ∂μH =
        (restrictedSpectralDensity sys proc.kHatX ξH : ℂ) * star (quotCharEval ξH y : ℂ) :=
      integral_stationary_char_prob sys.systemH rfl hsepH hkY ξH y
    rw [hrew, integral_mul_const, hinner]
    have hchar : star (quotCharEval (ξH * ηH⁻¹) y : ℂ) =
        star (quotCharEval ξH y : ℂ) * (quotCharEval ηH y : ℂ) := by
      rw [quotCharEval_mul, quotCharEval_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        ← RCLike.star_def, star_mul', star_star, mul_comm]
    rw [hchar]; ring
  simp_rw [hH_step, integral_const_mul]
  have hH_orth := sys.systemH.integral_pair_star_of_prob hsepH (ξH * ηH⁻¹)
  change (restrictedSpectralDensity sys proc.kHatX ξH : ℂ) *
      ∫ y : H, star (quotCharEval (ξH * ηH⁻¹) y : ℂ) ∂sys.systemH.μA = _
  rw [hH_orth]
  by_cases hξη : ξH = ηH
  · subst hξη; simp; rfl
  · have hne : ξH * ηH⁻¹ ≠ 1 := fun h1 ↦ hξη (mul_inv_eq_one.mp h1)
    simp [hξη, hne]

private lemma indepFun_residual_Y (proc : StationaryGaussianCompactProcess G H hH Ω P) :
    IndepFun
      (fun ω ↦ proc.X ω - compactMinimalNormExtOp hH proc.stationary_covKernel (proc.Y ω))
      proc.Y P := by
  classical
  let sys := compactSubgroupFourierDuality hH
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb G)) :=
    secondCountableTopology_lp_addHaarProb G
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb H)) :=
    secondCountableTopology_lp_addHaarProb H
  have _ : DiscreteTopology (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable G
  have _ : Countable (PontryaginDual (Multiplicative G)) := countable_of_discrete_sigmaCompact _
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative G)) := inferInstance
  have _ := discreteTopology_quot_compact hH
  have _ := countable_quot_compact hH
  have _ : MeasurableSingletonClass
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    inferInstance
  let M := compactMinimalNormExtOp hH proc.stationary_covKernel
  let Z : Ω → Lp ℝ 2 (addHaarProb G) := fun ω ↦ proc.X ω - M (proc.Y ω)
  have hZY : HasGaussianLaw (fun ω ↦ (Z ω, proc.Y ω)) P :=
    proc.hasGaussianLaw_XY.map_fun
      ((ContinuousLinearMap.fst ℝ _ _ - M.comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _))
  have hZ_gauss : HasGaussianLaw Z P := hZY.fst
  have hZ_int : Integrable Z P := hZ_gauss.integrable
  have hY_int : Integrable proc.Y P := proc.hasGaussianLaw_Y.integrable
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, proc.X ω - M (proc.Y ω) ∂P = 0
    rw [integral_sub proc.hasGaussianLaw_X.integrable (M.integrable_comp hY_int),
      proc.centered_X]
    have hM : ∫ ω, M (proc.Y ω) ∂P = M (∫ ω, proc.Y ω ∂P) := M.integral_comp_comm hY_int
    rw [hM, proc.centered_Y, map_zero, sub_zero]
  refine hZY.indepFun_of_covariance_inner fun u v ↦ ?_
  let Lu : Lp ℝ 2 (addHaarProb G) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ u
  let Lv : Lp ℝ 2 (addHaarProb H) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v
  have huZ_lp2 : MemLp (fun ω ↦ ⟪u, Z ω⟫_ℝ) 2 P := (hZ_gauss.map_fun Lu).memLp_two
  have hvY_lp2 : MemLp (fun ω ↦ ⟪v, proc.Y ω⟫_ℝ) 2 P := (proc.hasGaussianLaw_Y.map_fun Lv).memLp_two
  have huZ_mean : ∫ ω, ⟪u, Z ω⟫_ℝ ∂P = 0 := by
    have h1 : ∫ ω, Lu (Z ω) ∂P = Lu (∫ ω, Z ω ∂P) := Lu.integral_comp_comm hZ_int
    change ∫ ω, Lu (Z ω) ∂P = 0
    rw [h1, hZ_mean, map_zero]
  have hvY_mean : ∫ ω, ⟪v, proc.Y ω⟫_ℝ ∂P = 0 := by
    have h1 : ∫ ω, Lv (proc.Y ω) ∂P = Lv (∫ ω, proc.Y ω ∂P) := Lv.integral_comp_comm hY_int
    change ∫ ω, Lv (proc.Y ω) ∂P = 0
    rw [h1, proc.centered_Y, map_zero]
  rw [covariance_eq_sub huZ_lp2 hvY_lp2, huZ_mean, hvY_mean, zero_mul, sub_zero]
  -- Reduce to complex `L²(Measure.count)` inner-product bilinear form `crossInt`.
  let DualG := PontryaginDual (Multiplicative G)
  let Quot := PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup
  let FG : Lp ℝ 2 (addHaarProb G) →ₗᵢ[ℝ] Lp ℂ 2 (Measure.count : Measure DualG) :=
    sys.systemG.plancherelReal
  let FH : Lp ℝ 2 (addHaarProb H) →ₗᵢ[ℝ] Lp ℂ 2 (Measure.count : Measure Quot) :=
    sys.systemH.plancherelReal
  have hm_eval_G (W : Ω → Lp ℝ 2 (addHaarProb G)) (hW : Measurable W) (ξ : DualG) :
      Measurable (fun ω ↦ (FG (W ω) : DualG → ℂ) ξ) := by
    have heq : (fun ω ↦ (FG (W ω) : DualG → ℂ) ξ) =
        fun ω ↦ lpCountEquiv DualG (FG (W ω)) ξ :=
      funext fun ω ↦ (lpCountEquiv_apply (FG (W ω)) ξ).symm
    rw [heq]
    exact ((lp.lipschitzWith_one_eval 2 ξ).continuous.comp
      ((lpCountEquiv DualG).continuous.comp FG.continuous)).measurable.comp hW
  have hm_eval_H (W : Ω → Lp ℝ 2 (addHaarProb H)) (hW : Measurable W) (ηH : Quot) :
      Measurable (fun ω ↦ (FH (W ω) : Quot → ℂ) ηH) := by
    have heq : (fun ω ↦ (FH (W ω) : Quot → ℂ) ηH) =
        fun ω ↦ lpCountEquiv Quot (FH (W ω)) ηH :=
      funext fun ω ↦ (lpCountEquiv_apply (FH (W ω)) ηH).symm
    rw [heq]
    exact ((lp.lipschitzWith_one_eval 2 ηH).continuous.comp
      ((lpCountEquiv Quot).continuous.comp FH.continuous)).measurable.comp hW
  have hnorm_eval_G (w : Lp ℝ 2 (addHaarProb G)) (ξ : DualG) :
      ‖(FG w : DualG → ℂ) ξ‖ ≤ ‖w‖ := by
    rw [← lpCountEquiv_apply (FG w) ξ]
    exact (lp.norm_apply_le_norm two_ne_zero _ ξ).trans_eq
      (((lpCountEquiv DualG).norm_map (FG w)).trans (FG.norm_map w))
  have hnorm_eval_H (w : Lp ℝ 2 (addHaarProb H)) (ηH : Quot) :
      ‖(FH w : Quot → ℂ) ηH‖ ≤ ‖w‖ := by
    rw [← lpCountEquiv_apply (FH w) ηH]
    exact (lp.norm_apply_le_norm two_ne_zero _ ηH).trans_eq
      (((lpCountEquiv Quot).norm_map (FH w)).trans (FH.norm_map w))
  let crossInt : Lp ℂ 2 (Measure.count : Measure DualG) →
      Lp ℂ 2 (Measure.count : Measure Quot) → ℝ :=
    fun φ ψ ↦ ∫ ω, RCLike.re ⟪φ, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ ∂P
  have hinner_G (w₁ w₂ : Lp ℝ 2 (addHaarProb G)) :
      ⟪w₁, w₂⟫_ℝ = RCLike.re ⟪FG w₁, FG w₂⟫_ℂ := by
    let CG : Lp ℝ 2 (addHaarProb G) →ₗᵢ[ℝ] Lp ℂ 2 (addHaarProb G) := sys.systemG.lpRealToComplex
    have hmap : ⟪FG w₁, FG w₂⟫_ℂ = ⟪CG w₁, CG w₂⟫_ℂ := by
      have hd1 := sys.systemG.plancherelReal_def w₁
      have hd2 := sys.systemG.plancherelReal_def w₂
      change ⟪sys.systemG.plancherelReal w₁, sys.systemG.plancherelReal w₂⟫_ℂ = _
      rw [hd1, hd2]
      exact sys.systemG.plancherel.inner_map_map _ _
    have hae1 : (CG w₁ : G → ℂ) =ᵐ[addHaarProb G] fun x ↦ ((w₁ : G → ℝ) x : ℂ) :=
      sys.systemG.lpRealToComplex_ae_eq w₁
    have hae2 : (CG w₂ : G → ℂ) =ᵐ[addHaarProb G] fun x ↦ ((w₂ : G → ℝ) x : ℂ) :=
      sys.systemG.lpRealToComplex_ae_eq w₂
    rw [hmap, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hinner_H (w₁ w₂ : Lp ℝ 2 (addHaarProb H)) :
      ⟪w₁, w₂⟫_ℝ = RCLike.re ⟪FH w₁, FH w₂⟫_ℂ := by
    let CH : Lp ℝ 2 (addHaarProb H) →ₗᵢ[ℝ] Lp ℂ 2 (addHaarProb H) := sys.systemH.lpRealToComplex
    have hmap : ⟪FH w₁, FH w₂⟫_ℂ = ⟪CH w₁, CH w₂⟫_ℂ := by
      have hd1 := sys.systemH.plancherelReal_def w₁
      have hd2 := sys.systemH.plancherelReal_def w₂
      change ⟪sys.systemH.plancherelReal w₁, sys.systemH.plancherelReal w₂⟫_ℂ = _
      rw [hd1, hd2]
      exact sys.systemH.plancherel.inner_map_map _ _
    have hae1 : (CH w₁ : H → ℂ) =ᵐ[addHaarProb H] fun x ↦ ((w₁ : H → ℝ) x : ℂ) :=
      sys.systemH.lpRealToComplex_ae_eq w₁
    have hae2 : (CH w₂ : H → ℂ) =ᵐ[addHaarProb H] fun x ↦ ((w₂ : H → ℝ) x : ℂ) :=
      sys.systemH.lpRealToComplex_ae_eq w₂
    rw [hmap, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  change ∫ ω, ⟪u, Z ω⟫_ℝ * ⟪v, proc.Y ω⟫_ℝ ∂P = 0
  simp_rw [hinner_G u, hinner_H v]
  change crossInt (FG u) (FH v) = 0
  have hZ_meas : Measurable Z :=
    proc.measurable_X.sub (M.continuous.measurable.comp proc.measurable_Y)
  have hcross_int_mem (φ : Lp ℂ 2 (Measure.count : Measure DualG))
      (ψ : Lp ℂ 2 (Measure.count : Measure Quot)) :
      Integrable (fun ω ↦ RCLike.re ⟪φ, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ) P := by
    have hZY_norm : Integrable (fun ω ↦ (‖φ‖ * ‖Z ω‖) * (‖ψ‖ * ‖proc.Y ω‖)) P :=
      (hZ_gauss.memLp_two.norm.const_mul ‖φ‖).integrable_mul
        (proc.hasGaussianLaw_Y.memLp_two.norm.const_mul ‖ψ‖)
    have hc1 : Continuous (fun w : Lp ℝ 2 (addHaarProb G) ↦ RCLike.re ⟪φ, FG w⟫_ℂ) :=
      Complex.continuous_re.comp (continuous_const.inner FG.continuous)
    have hc2 : Continuous (fun w : Lp ℝ 2 (addHaarProb H) ↦ RCLike.re ⟪ψ, FH w⟫_ℂ) :=
      Complex.continuous_re.comp (continuous_const.inner FH.continuous)
    refine hZY_norm.mono'
      ((hc1.measurable.comp hZ_meas).mul
        (hc2.measurable.comp proc.measurable_Y)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |RCLike.re ⟪φ, FG (Z ω)⟫_ℂ| ≤ ‖φ‖ * ‖Z ω‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [FG.norm_map]))
    have hb2 : |RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ| ≤ ‖ψ‖ * ‖proc.Y ω‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [FH.norm_map]))
    exact mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcross_add_left (φ₁ φ₂ : Lp ℂ 2 (Measure.count : Measure DualG))
      (ψ : Lp ℂ 2 (Measure.count : Measure Quot)) :
      crossInt (φ₁ + φ₂) ψ = crossInt φ₁ ψ + crossInt φ₂ ψ := by
    dsimp only [crossInt]
    rw [← integral_add (hcross_int_mem φ₁ ψ) (hcross_int_mem φ₂ ψ)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [inner_add_left, map_add, add_mul]
  have hcross_add_right (φ : Lp ℂ 2 (Measure.count : Measure DualG))
      (ψ₁ ψ₂ : Lp ℂ 2 (Measure.count : Measure Quot)) :
      crossInt φ (ψ₁ + ψ₂) = crossInt φ ψ₁ + crossInt φ ψ₂ := by
    dsimp only [crossInt]
    rw [← integral_add (hcross_int_mem φ ψ₁) (hcross_int_mem φ ψ₂)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [inner_add_left, map_add, mul_add]
  have hZY_prod_int : Integrable (fun ω ↦ ‖Z ω‖ * ‖proc.Y ω‖) P :=
    hZ_gauss.memLp_two.norm.integrable_mul proc.hasGaussianLaw_Y.memLp_two.norm
  let CZY : ℝ := ∫ ω, ‖Z ω‖ * ‖proc.Y ω‖ ∂P
  have hcross_cont_left (ψ : Lp ℂ 2 (Measure.count : Measure Quot)) :
      Continuous (fun φ ↦ crossInt φ ψ) := by
    refine Metric.continuous_iff.mpr fun φ₀ ε hε ↦ ?_
    let K : ℝ := ‖ψ‖ * CZY + 1
    have hK_pos : 0 < K := by
      have hnn : 0 ≤ CZY := integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun φ hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : crossInt φ ψ - crossInt φ₀ ψ = crossInt (φ - φ₀) ψ := by
      have := hcross_add_left (φ - φ₀) φ₀ ψ
      rw [sub_add_cancel] at this
      linarith
    rw [hsub]
    have hle : |crossInt (φ - φ₀) ψ| ≤ ‖φ - φ₀‖ * ‖ψ‖ * CZY := by
      dsimp only [crossInt, CZY]
      calc |∫ ω, RCLike.re ⟪φ - φ₀, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ ∂P|
          ≤ ∫ ω, ‖RCLike.re ⟪φ - φ₀, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ‖ ∂P :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ ω, (‖φ - φ₀‖ * ‖ψ‖) * (‖Z ω‖ * ‖proc.Y ω‖) ∂P := by
            refine integral_mono (hcross_int_mem (φ - φ₀) ψ).norm
              (hZY_prod_int.const_mul (‖φ - φ₀‖ * ‖ψ‖)) fun ω ↦ ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hb1 : |RCLike.re ⟪φ - φ₀, FG (Z ω)⟫_ℂ| ≤ ‖φ - φ₀‖ * ‖Z ω‖ :=
              (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
                (by rw [FG.norm_map]))
            have hb2 : |RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ| ≤ ‖ψ‖ * ‖proc.Y ω‖ :=
              (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
                (by rw [FH.norm_map]))
            calc |RCLike.re ⟪φ - φ₀, FG (Z ω)⟫_ℂ| * |RCLike.re ⟪ψ, FH (proc.Y ω)⟫_ℂ|
                ≤ (‖φ - φ₀‖ * ‖Z ω‖) * (‖ψ‖ * ‖proc.Y ω‖) :=
                  mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = (‖φ - φ₀‖ * ‖ψ‖) * (‖Z ω‖ * ‖proc.Y ω‖) := by ring
        _ = ‖φ - φ₀‖ * ‖ψ‖ * CZY := by rw [integral_const_mul, mul_assoc]
    rw [dist_eq_norm] at hdist
    have h1 : ‖φ - φ₀‖ * K < ε := (mul_lt_mul_of_pos_right hdist hK_pos).trans_eq
      (div_mul_cancel₀ ε hK_pos.ne')
    have h2 : ‖φ - φ₀‖ * ‖ψ‖ * CZY ≤ ‖φ - φ₀‖ * K := by
      dsimp only [K]; nlinarith [norm_nonneg (φ - φ₀)]
    linarith
  have hcross_cont_right (φ : Lp ℂ 2 (Measure.count : Measure DualG)) :
      Continuous (fun ψ ↦ crossInt φ ψ) := by
    refine Metric.continuous_iff.mpr fun ψ₀ ε hε ↦ ?_
    let K : ℝ := ‖φ‖ * CZY + 1
    have hK_pos : 0 < K := by
      have hnn : 0 ≤ CZY := integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun ψ hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : crossInt φ ψ - crossInt φ ψ₀ = crossInt φ (ψ - ψ₀) := by
      have := hcross_add_right φ (ψ - ψ₀) ψ₀
      rw [sub_add_cancel] at this
      linarith
    rw [hsub]
    have hle : |crossInt φ (ψ - ψ₀)| ≤ ‖φ‖ * ‖ψ - ψ₀‖ * CZY := by
      dsimp only [crossInt, CZY]
      calc |∫ ω, RCLike.re ⟪φ, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ - ψ₀, FH (proc.Y ω)⟫_ℂ ∂P|
          ≤ ∫ ω, ‖RCLike.re ⟪φ, FG (Z ω)⟫_ℂ * RCLike.re ⟪ψ - ψ₀, FH (proc.Y ω)⟫_ℂ‖ ∂P :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ ω, (‖φ‖ * ‖ψ - ψ₀‖) * (‖Z ω‖ * ‖proc.Y ω‖) ∂P := by
            refine integral_mono (hcross_int_mem φ (ψ - ψ₀)).norm
              (hZY_prod_int.const_mul (‖φ‖ * ‖ψ - ψ₀‖)) fun ω ↦ ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hb1 : |RCLike.re ⟪φ, FG (Z ω)⟫_ℂ| ≤ ‖φ‖ * ‖Z ω‖ :=
              (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
                (by rw [FG.norm_map]))
            have hb2 : |RCLike.re ⟪ψ - ψ₀, FH (proc.Y ω)⟫_ℂ| ≤ ‖ψ - ψ₀‖ * ‖proc.Y ω‖ :=
              (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
                (by rw [FH.norm_map]))
            calc |RCLike.re ⟪φ, FG (Z ω)⟫_ℂ| * |RCLike.re ⟪ψ - ψ₀, FH (proc.Y ω)⟫_ℂ|
                ≤ (‖φ‖ * ‖Z ω‖) * (‖ψ - ψ₀‖ * ‖proc.Y ω‖) :=
                  mul_le_mul hb1 hb2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = (‖φ‖ * ‖ψ - ψ₀‖) * (‖Z ω‖ * ‖proc.Y ω‖) := by ring
        _ = ‖φ‖ * ‖ψ - ψ₀‖ * CZY := by rw [integral_const_mul, mul_assoc]
    rw [dist_eq_norm] at hdist
    have h1 : ‖ψ - ψ₀‖ * K < ε := (mul_lt_mul_of_pos_right hdist hK_pos).trans_eq
      (div_mul_cancel₀ ε hK_pos.ne')
    have h2 : ‖φ‖ * ‖ψ - ψ₀‖ * CZY ≤ ‖ψ - ψ₀‖ * K := by
      dsimp only [K]; nlinarith [norm_nonneg (ψ - ψ₀)]
    linarith
  -- Vanishing on every Fourier mode `(ξ, ηH)`.
  have hFZ_star_FY : ∀ (ξ : DualG) (ηH : Quot),
      ∫ ω, ((FG (Z ω) : DualG → ℂ) ξ) * star ((FH (proc.Y ω) : Quot → ℂ) ηH) ∂P = 0 :=
    fun ξ ηH ↦ by
      have hZ_coeff : ∀ ω, (FG (Z ω) : DualG → ℂ) ξ =
          (FG (proc.X ω) : DualG → ℂ) ξ -
            (FH (proc.Y ω) : Quot → ℂ) (QuotientGroup.mk ξ) *
              ((proc.kHatX ξ : ℂ) /
                (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ)) :=
        fun ω ↦ by
          have hsub := eq_of_ae_count_compact
            (Lp.coeFn_sub (FG (proc.X ω)) (FG (M (proc.Y ω)))) ξ
          change (FG (proc.X ω - M (proc.Y ω)) : DualG → ℂ) ξ = _
          rw [FG.map_sub, hsub, Pi.sub_apply]
          congr 1
          exact compactMinimalNormExtOp_plancherelReal hH proc.stationary_covKernel (proc.Y ω) ξ
      have hintX : Integrable (fun ω ↦
          (FG (proc.X ω) : DualG → ℂ) ξ * star ((FH (proc.Y ω) : Quot → ℂ) ηH)) P := by
        have hmX := hm_eval_G proc.X proc.measurable_X ξ
        have hmY := continuous_star.measurable.comp (hm_eval_H proc.Y proc.measurable_Y ηH)
        have hdom : Integrable (fun ω ↦ ‖proc.X ω‖ * ‖proc.Y ω‖) P :=
          proc.hasGaussianLaw_X.memLp_two.norm.integrable_mul proc.hasGaussianLaw_Y.memLp_two.norm
        refine hdom.mono' (hmX.mul hmY).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [norm_mul, norm_star]
        exact mul_le_mul (hnorm_eval_G (proc.X ω) ξ) (hnorm_eval_H (proc.Y ω) ηH)
          (norm_nonneg _) (norm_nonneg _)
      have hintY : Integrable (fun ω ↦
          ((FH (proc.Y ω) : Quot → ℂ) (QuotientGroup.mk ξ) *
            ((proc.kHatX ξ : ℂ) /
              (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ))) *
            star ((FH (proc.Y ω) : Quot → ℂ) ηH)) P := by
        let r : ℂ := (proc.kHatX ξ : ℂ) /
          (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ)
        have hm1 := hm_eval_H proc.Y proc.measurable_Y (QuotientGroup.mk ξ)
        have hm2 := continuous_star.measurable.comp (hm_eval_H proc.Y proc.measurable_Y ηH)
        have hdom : Integrable (fun ω ↦ (‖proc.Y ω‖ * ‖r‖) * ‖proc.Y ω‖) P :=
          (proc.hasGaussianLaw_Y.memLp_two.norm.mul_const ‖r‖).integrable_mul
            proc.hasGaussianLaw_Y.memLp_two.norm
        refine hdom.mono' ((hm1.mul measurable_const).mul hm2).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (hnorm_eval_H (proc.Y ω) _) (norm_nonneg r))
          (hnorm_eval_H (proc.Y ω) ηH)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg r))
      have hint1 : ∫ ω, (FG (proc.X ω) : DualG → ℂ) ξ * star ((FH (proc.Y ω) : Quot → ℂ) ηH) ∂P =
          if QuotientGroup.mk ξ = ηH then (proc.kHatX ξ : ℂ) else 0 :=
        integral_plancherelReal_X_mul_star_Y proc ξ ηH
      have hint2 : ∫ ω, (FH (proc.Y ω) : Quot → ℂ) (QuotientGroup.mk ξ) *
            star ((FH (proc.Y ω) : Quot → ℂ) ηH) ∂P =
          if QuotientGroup.mk ξ = ηH then
            (restrictedSpectralDensity sys proc.kHatX ηH : ℂ)
          else 0 :=
        integral_plancherelReal_Y_mul_star_Y proc (QuotientGroup.mk ξ) ηH
      simp_rw [hZ_coeff, sub_mul]
      rw [integral_sub hintX hintY, hint1]
      have hmul_comm : (fun ω ↦
          ((FH (proc.Y ω) : Quot → ℂ) (QuotientGroup.mk ξ) *
            ((proc.kHatX ξ : ℂ) /
              (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ))) *
            star ((FH (proc.Y ω) : Quot → ℂ) ηH)) =
          fun ω ↦ ((proc.kHatX ξ : ℂ) /
            (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ)) *
            ((FH (proc.Y ω) : Quot → ℂ) (QuotientGroup.mk ξ) *
              star ((FH (proc.Y ω) : Quot → ℂ) ηH)) :=
        funext fun ω ↦ by ring
      rw [hmul_comm, integral_const_mul, hint2]
      by_cases hmk : QuotientGroup.mk ξ = ηH
      · subst hmk
        simp only [↓reduceIte]
        by_cases hk0 : restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) = 0
        · have hkX0 : proc.kHatX ξ = 0 := by
            have hsum := summable_kHat_coset_of_compact hH proc.stationary_covKernel ξ
            have htsum : ∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
                proc.kHatX (ξ * ξPerp.1) = 0 := by
              rw [← integral_perp_compact (G := G) (H := H),
                ← show sys.μPerp = Measure.count from rfl,
                ← restrictedSpectralDensity_mk sys proc.kHatX ξ]
              exact hk0
            have hle : proc.kHatX (ξ * (1 : PontryaginDual.dualAnnihilator H.toSubgroup).1) ≤ 0 :=
              htsum ▸ hsum.le_tsum 1 fun η _ ↦
                nonneg_kHat_of_compact hH proc.stationary_covKernel _
            rw [OneMemClass.coe_one, mul_one] at hle
            exact le_antisymm hle (nonneg_kHat_of_compact hH proc.stationary_covKernel ξ)
          simp [hk0, hkX0]
        · have hne : (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hk0
          rw [div_mul_cancel₀ _ hne, sub_self]
      · simp [hmk]
  let eG := (lpCountEquiv DualG).symm
  let eH := (lpCountEquiv Quot).symm
  have hsingle_G (ξ : DualG) (a : ℂ) (ω : Ω) :
      RCLike.re ⟪eG (lp.single 2 ξ a), FG (Z ω)⟫_ℂ =
        (star a * (FG (Z ω) : DualG → ℂ) ξ).re := by
    rw [MeasureTheory.L2.inner_def, integral_count_tsum]
    have hterm : (fun η : DualG ↦
        ⟪(eG (lp.single 2 ξ a) : DualG → ℂ) η, (FG (Z ω) : DualG → ℂ) η⟫_ℂ) =
        fun η ↦ if η = ξ then star a * (FG (Z ω) : DualG → ℂ) ξ else 0 := funext fun η ↦ by
      rw [lpCountEquiv_symm_apply, lp.single_apply]
      by_cases hη : η = ξ
      · subst hη; simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
      · simp [hη]
    rw [hterm, tsum_ite_eq, RCLike.re_to_complex]
  have hsingle_H (ηH : Quot) (b : ℂ) (ω : Ω) :
      RCLike.re ⟪eH (lp.single 2 ηH b), FH (proc.Y ω)⟫_ℂ =
        (star b * (FH (proc.Y ω) : Quot → ℂ) ηH).re := by
    rw [MeasureTheory.L2.inner_def, integral_count_tsum]
    have hterm : (fun ζH : Quot ↦
        ⟪(eH (lp.single 2 ηH b) : Quot → ℂ) ζH, (FH (proc.Y ω) : Quot → ℂ) ζH⟫_ℂ) =
        fun ζH ↦ if ζH = ηH then star b * (FH (proc.Y ω) : Quot → ℂ) ηH else 0 :=
      funext fun ζH ↦ by
        rw [lpCountEquiv_symm_apply, lp.single_apply]
        by_cases hζ : ζH = ηH
        · subst hζ; simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
        · simp [hζ]
    rw [hterm, tsum_ite_eq, RCLike.re_to_complex]
  have hbasis_zero : ∀ (ξ : DualG) (a : ℂ) (ηH : Quot) (b : ℂ),
      crossInt (eG (lp.single 2 ξ a)) (eH (lp.single 2 ηH b)) = 0 := fun ξ a ηH b ↦ by
    dsimp only [crossInt]
    simp_rw [hsingle_G ξ a, hsingle_H ηH b]
    have hFZ_FY : ∫ ω, ((FG (Z ω) : DualG → ℂ) ξ) * ((FH (proc.Y ω) : Quot → ℂ) ηH) ∂P = 0 := by
      have hinv : ∀ ω, (FH (proc.Y ω) : Quot → ℂ) ηH =
          star ((FH (proc.Y ω) : Quot → ℂ) ηH⁻¹) := fun ω ↦ by
        have h1 : (FH (proc.Y ω) : Quot → ℂ) ηH⁻¹ = star ((FH (proc.Y ω) : Quot → ℂ) ηH) :=
          eq_of_ae_count_compact (sys.systemH.plancherelReal_inv_ae_eq_star (proc.Y ω)) ηH
        rw [h1, star_star]
      simp_rw [hinv]
      exact hFZ_star_FY ξ ηH⁻¹
    let F1 : Ω → ℂ := fun ω ↦
      ((star a * star b / 2) * ((FG (Z ω) : DualG → ℂ) ξ * (FH (proc.Y ω) : Quot → ℂ) ηH))
    let F2 : Ω → ℂ := fun ω ↦
      ((star a * b / 2) * ((FG (Z ω) : DualG → ℂ) ξ * star ((FH (proc.Y ω) : Quot → ℂ) ηH)))
    have hmZ := hm_eval_G Z hZ_meas ξ
    have hmY := hm_eval_H proc.Y proc.measurable_Y ηH
    have hbound_ZY : ∀ ω,
        ‖(FG (Z ω) : DualG → ℂ) ξ‖ * ‖(FH (proc.Y ω) : Quot → ℂ) ηH‖ ≤ ‖Z ω‖ * ‖proc.Y ω‖ :=
      fun ω ↦ mul_le_mul (hnorm_eval_G (Z ω) ξ) (hnorm_eval_H (proc.Y ω) ηH)
        (norm_nonneg _) (norm_nonneg _)
    have hZZ_int : Integrable (fun ω ↦
        (FG (Z ω) : DualG → ℂ) ξ * (FH (proc.Y ω) : Quot → ℂ) ηH) P :=
      hZY_prod_int.mono' (hmZ.mul hmY).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [norm_mul]; exact hbound_ZY ω)
    have hZZs_int : Integrable (fun ω ↦
        (FG (Z ω) : DualG → ℂ) ξ * star ((FH (proc.Y ω) : Quot → ℂ) ηH)) P :=
      hZY_prod_int.mono' (hmZ.mul (continuous_star.measurable.comp hmY)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [norm_mul, norm_star]; exact hbound_ZY ω)
    have hF_zero : ∫ ω, F1 ω + F2 ω ∂P = 0 := by
      rw [integral_add (hZZ_int.const_mul _) (hZZs_int.const_mul _),
        integral_const_mul, integral_const_mul, hFZ_FY, hFZ_star_FY ξ ηH, mul_zero,
        mul_zero, add_zero]
    have hre_zero : ∫ ω, (F1 ω + F2 ω).re ∂P = 0 := by
      have h1 : ∫ ω, RCLike.re (F1 ω + F2 ω) ∂P = RCLike.re (∫ ω, F1 ω + F2 ω ∂P) :=
        integral_re ((hZZ_int.const_mul _).add (hZZs_int.const_mul _))
      simpa only [RCLike.re_to_complex, hF_zero, Complex.zero_re] using h1
    refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans hre_zero
    dsimp only [F1, F2]
    let U := star a * (FG (Z ω) : DualG → ℂ) ξ
    let V := star b * (FH (proc.Y ω) : Quot → ℂ) ηH
    have hid : (star a * star b / 2) * ((FG (Z ω) : DualG → ℂ) ξ * (FH (proc.Y ω) : Quot → ℂ) ηH) +
        (star a * b / 2) *
          ((FG (Z ω) : DualG → ℂ) ξ * star ((FH (proc.Y ω) : Quot → ℂ) ηH)) =
        U * ((V + star V) / 2) := by
      dsimp only [U, V]
      rw [star_mul', star_star]
      ring
    have hVre : (V + star V) / 2 = (V.re : ℂ) := by
      apply Complex.ext <;> simp [RCLike.star_def]
    rw [hid, hVre]
    simp only [U, V, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  -- Pass from basis vectors to arbitrary `vHat`, then arbitrary `uHat` via `HasSum`.
  let uSeq := lpCountEquiv DualG (FG u)
  let vSeq := lpCountEquiv Quot (FH v)
  have hv_hasSum : HasSum (fun ηH : Quot ↦ eH (lp.single 2 ηH (vSeq ηH))) (FH v) := by
    have h1 := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) vSeq).map
      eH.toLinearMap.toAddMonoidHom eH.continuous
    have h1' : HasSum (fun ηH : Quot ↦ eH (lp.single 2 ηH (vSeq ηH))) (eH vSeq) := h1
    have h2 : eH vSeq = FH v := (lpCountEquiv Quot).symm_apply_apply (FH v)
    rwa [h2] at h1'
  have hu_hasSum : HasSum (fun ξ : DualG ↦ eG (lp.single 2 ξ (uSeq ξ))) (FG u) := by
    have h1 := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) uSeq).map
      eG.toLinearMap.toAddMonoidHom eG.continuous
    have h1' : HasSum (fun ξ : DualG ↦ eG (lp.single 2 ξ (uSeq ξ))) (eG uSeq) := h1
    have h2 : eG uSeq = FG u := (lpCountEquiv DualG).symm_apply_apply (FG u)
    rwa [h2] at h1'
  have hzero_vHat : ∀ (ξ : DualG) (a : ℂ),
      crossInt (eG (lp.single 2 ξ a)) (FH v) = 0 := fun ξ a ↦ by
    let fR : Lp ℂ 2 (Measure.count : Measure Quot) →+ ℝ :=
      { toFun := fun ψ ↦ crossInt (eG (lp.single 2 ξ a)) ψ
        map_zero' := by simp [crossInt]
        map_add' := hcross_add_right _ }
    have hs := hv_hasSum.map fR (hcross_cont_right _)
    have h0 : (fR ∘ fun ηH : Quot ↦ eH (lp.single 2 ηH (vSeq ηH))) = fun _ ↦ (0 : ℝ) :=
      funext fun ηH ↦ hbasis_zero ξ a ηH (vSeq ηH)
    rw [h0] at hs
    exact hs.unique hasSum_zero
  let fL : Lp ℂ 2 (Measure.count : Measure DualG) →+ ℝ :=
    { toFun := fun φ ↦ crossInt φ (FH v)
      map_zero' := by simp [crossInt]
      map_add' := fun φ₁ φ₂ ↦ hcross_add_left φ₁ φ₂ _ }
  have hs := hu_hasSum.map fL (hcross_cont_left _)
  have h0 : (fL ∘ fun ξ : DualG ↦ eG (lp.single 2 ξ (uSeq ξ))) = fun _ ↦ (0 : ℝ) :=
    funext fun ξ ↦ hzero_vHat ξ (uSeq ξ)
  rw [h0] at hs
  exact hs.unique hasSum_zero

/-- Conditional expectation identity `M Y = 𝔼(X | Y)` (`prelim.tex` line 173, `results.tex`
Theorem 3.2 line 100): the conditional expectation of `X` given the σ-algebra generated by `Y`
coincides almost surely with `fun ω ↦ compactMinimalNormExtOp hH proc.stationary_covKernel
(proc.Y ω)`. -/
theorem condExp_eq_compactMinimalNormExtOp
    (proc : StationaryGaussianCompactProcess G H hH Ω P) :
    P[proc.X | MeasurableSpace.comap proc.Y inferInstance] =ᵐ[P]
      fun ω ↦ compactMinimalNormExtOp hH proc.stationary_covKernel (proc.Y ω) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb G)) :=
    secondCountableTopology_lp_addHaarProb G
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb H)) :=
    secondCountableTopology_lp_addHaarProb H
  let M := compactMinimalNormExtOp hH proc.stationary_covKernel
  let Z : Ω → Lp ℝ 2 (addHaarProb G) := fun ω ↦ proc.X ω - M (proc.Y ω)
  have hmY : MeasurableSpace.comap proc.Y inferInstance ≤ ‹MeasurableSpace Ω› :=
    proc.measurable_Y.comap_le
  have hZ_meas : Measurable Z :=
    proc.measurable_X.sub (M.continuous.measurable.comp proc.measurable_Y)
  have hmZ : MeasurableSpace.comap Z inferInstance ≤ ‹MeasurableSpace Ω› := hZ_meas.comap_le
  have _ : IsFiniteMeasure (P.trim hmY) := isFiniteMeasure_trim hmY
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] Z :=
    (comap_measurable Z).stronglyMeasurable
  have hMY_sm :
      StronglyMeasurable[MeasurableSpace.comap proc.Y inferInstance] (fun ω ↦ M (proc.Y ω)) :=
    (M.continuous.measurable.comp (comap_measurable proc.Y)).stronglyMeasurable
  have hX_int : Integrable proc.X P := proc.hasGaussianLaw_X.integrable
  have hY_int : Integrable proc.Y P := proc.hasGaussianLaw_Y.integrable
  have hMY_int : Integrable (fun ω ↦ M (proc.Y ω)) P := M.integrable_comp hY_int
  have hZ_mean : P[Z] = 0 := by
    change ∫ ω, proc.X ω - M (proc.Y ω) ∂P = 0
    rw [integral_sub hX_int hMY_int, proc.centered_X]
    have hM : ∫ ω, M (proc.Y ω) ∂P = M (∫ ω, proc.Y ω ∂P) := M.integral_comp_comm hY_int
    rw [hM, proc.centered_Y, map_zero, sub_zero]
  have hind :
      Indep (MeasurableSpace.comap Z inferInstance)
        (MeasurableSpace.comap proc.Y inferInstance) P :=
    indepFun_residual_Y proc
  have hcondZ : P[Z | MeasurableSpace.comap proc.Y inferInstance] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_indep_eq hmZ hmY hZ_sm hind] with ω hω
    rw [hω, hZ_mean, Pi.zero_apply]
  have hcondMY :
      P[fun ω ↦ M (proc.Y ω) | MeasurableSpace.comap proc.Y inferInstance] =
        fun ω ↦ M (proc.Y ω) :=
    condExp_of_stronglyMeasurable hmY hMY_sm hMY_int
  have hsub := condExp_sub hX_int hMY_int (MeasurableSpace.comap proc.Y inferInstance)
  filter_upwards [hcondZ, hsub] with ω h0 hs
  have hs' :
      P[Z | MeasurableSpace.comap proc.Y inferInstance] ω =
        P[proc.X | MeasurableSpace.comap proc.Y inferInstance] ω - M (proc.Y ω) := by
    change P[proc.X - fun ω ↦ M (proc.Y ω) | MeasurableSpace.comap proc.Y inferInstance] ω = _
    rw [hs, Pi.sub_apply, hcondMY]
  rw [h0, Pi.zero_apply] at hs'
  exact sub_eq_zero.mp hs'.symm

/-- Full statement of Theorem 3.2 (`\label{Theorem:MainCompactResult}`, `results.tex` lines
60–106): for a centered stationary Gaussian random variable `X : Ω → L²(G)` with continuous
realizations on a compact abelian group `G` and closed subgroup `H ≤ G`, `M :=
compactMinimalNormExtOp` satisfies the Fourier multiplier formula, `L²(G)` Fourier series
expansion, supremum contraction bounds `‖M g‖² ≤ [sup ...] ‖g‖² ≤ ‖g‖²`, interpolation contraction
`‖M_θ‖ ≤ 1`, and — when `W_Y` is dense in `L²(H)` — is the unique bounded extension of `M_W` with
`M Y = 𝔼(X | Y)`. -/
theorem main_compact_result (proc : StationaryGaussianCompactProcess G H hH Ω P) :
    let sys := compactSubgroupFourierDuality hH
    let hkY_top := memLp_top_restrictedSpectralDensity_compact hH proc.stationary_covKernel
    let hkY := proc.stationary_covKernel.restrictSubgroup sys hkY_top
    let M := compactMinimalNormExtOp hH proc.stationary_covKernel
    (∀ (g : Lp ℝ 2 (addHaarProb H)) (ξ : PontryaginDual (Multiplicative G)),
      (sys.systemG.plancherelReal (M g) : _ → ℂ) ξ =
        (sys.systemH.plancherelReal g : _ → ℂ) (QuotientGroup.mk ξ) *
          ((proc.kHatX ξ : ℂ) /
            (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ))) ∧
    (∀ g : Lp ℝ 2 (addHaarProb H),
      HasSum
        (fun ξ : PontryaginDual (Multiplicative G) ↦
          (((sys.systemH.plancherelReal g : _ → ℂ) (QuotientGroup.mk ξ) *
            ((proc.kHatX ξ : ℂ) /
              (restrictedSpectralDensity sys proc.kHatX (QuotientGroup.mk ξ) : ℂ))) • charLp2 ξ))
        (sys.systemG.lpRealToComplex (M g))) ∧
    (∀ g : Lp ℝ 2 (addHaarProb H),
      ‖M g‖ ^ 2 ≤
          (⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
            (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
              |proc.kHatX (ξH.out * ξPerp.1)| ^ 2) /
              |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
                proc.kHatX (ξH.out * ξPerp.1)| ^ 2) * ‖g‖ ^ 2 ∧
        (⨆ ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup,
          (∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
            |proc.kHatX (ξH.out * ξPerp.1)| ^ 2) /
            |∑' ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
              proc.kHatX (ξH.out * ξPerp.1)| ^ 2) * ‖g‖ ^ 2 ≤ ‖g‖ ^ 2) ∧
    (DenseRange (StationaryRKHS.toLpCLM (hk := hkY)) →
      (∀ g : StationaryRKHS hkY,
        M g.toLp = (minimalNormExtOp sys proc.stationary_covKernel hkY_top g).toLp) ∧
      (∀ M' : Lp ℝ 2 (addHaarProb H) →L[ℝ] Lp ℝ 2 (addHaarProb G),
        (∀ g : StationaryRKHS hkY,
          M' g.toLp = (minimalNormExtOp sys proc.stationary_covKernel hkY_top g).toLp) →
        M' = M ∧
          P[proc.X | MeasurableSpace.comap proc.Y inferInstance] =ᵐ[P]
            fun ω ↦ M' (proc.Y ω))) ∧
    (P[proc.X | MeasurableSpace.comap proc.Y inferInstance] =ᵐ[P] fun ω ↦ M (proc.Y ω)) ∧
    (∀ {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
      ‖compactInterpMinimalNormExtOp hH proc.stationary_covKernel hθ‖ ≤ 1) := by
  refine ⟨compactMinimalNormExtOp_plancherelReal hH proc.stationary_covKernel,
    hasSum_compactMinimalNormExtOp hH proc.stationary_covKernel,
    norm_sq_compactMinimalNormExtOp_le hH proc.stationary_covKernel,
    fun hdense ↦ ⟨fun g ↦ (l2MinimalNormExtOp_toLp (compactSubgroupFourierDuality hH)
        proc.stationary_covKernel
        (memLp_top_restrictedSpectralDensity_compact hH proc.stationary_covKernel)
        (memLp_top_spectralExtensionRatio_compact hH proc.stationary_covKernel) g).symm,
      fun M' hM' ↦ by
        have heq := l2MinimalNormExtOp_unique_of_dense (compactSubgroupFourierDuality hH)
          proc.stationary_covKernel
          (memLp_top_restrictedSpectralDensity_compact hH proc.stationary_covKernel)
          (memLp_top_spectralExtensionRatio_compact hH proc.stationary_covKernel)
          hdense hM'
        exact ⟨heq, heq.symm ▸ condExp_eq_compactMinimalNormExtOp proc⟩⟩,
    condExp_eq_compactMinimalNormExtOp proc,
    fun hθ ↦ opNorm_compactInterpMinimalNormExtOp_le_one hH proc.stationary_covKernel hθ⟩

end ConditionalExpectation

/-- Unconditional non-vacuity witness instantiating `main_compact_result` on the nontrivial
stationary Gaussian process `nonvacuousStationaryGaussianCompactProcess` (`G = ℝ / ℤ`,
`H = {0, 1/2}`, `Ω = ℝ × ℝ`). -/
theorem main_compact_result_nonvacuous_witness :
    let _ : CompactSpace witnessSubgroup :=
      isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
    let _ : BorelSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
    let proc := nonvacuousStationaryGaussianCompactProcess
    let M := compactMinimalNormExtOp witnessSubgroup_isClosed proc.stationary_covKernel
    MeasureTheory.condExp (MeasurableSpace.comap proc.Y inferInstance)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) proc.X =ᵐ[
          (gaussianReal 0 1).prod (gaussianReal 0 1)]
      fun ω ↦ M (proc.Y ω) := by
  let _ : CompactSpace witnessSubgroup :=
    isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
  let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
  let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
  let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := borel _
  let _ : BorelSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
  let _ : MeasurableSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
  let _ : BorelSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
  exact (main_compact_result nonvacuousStationaryGaussianCompactProcess).2.2.2.2.1

end Papers.arxiv_2608_04853

