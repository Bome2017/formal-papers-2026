module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2606_18433.BoundaryGeometry
public import Papers.arxiv_2606_18433.Defs
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Probability.Quantile
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Canonical Frame and Joint Non-Vacuity (`arXiv:2606.18433`)

Provides projection accessors for `IsReflectedMFSDEFrame`, constructs the canonical filtered
probability space `CanonicalOmega d k` carrying a rich null-complete initial $\sigma$-algebra
`canonicalInitSigma`, independent $d$-dimensional Brownian motion `canonicalBrownian`, and
independent Poisson random measure `canonicalPoisson`, and proves joint non-vacuity of all Section 2
standing hypotheses (`exists_nonempty_standing_hypotheses`).

## Main declarations

* `Papers.«arxiv-2606.18433».IsReflectedMFSDEFrame.*`: field projections and null-completeness
  helpers.
* `Papers.«arxiv-2606.18433».CanonicalOmega`, `canonicalMeasure`, `canonicalInitSigma`,
  `canonicalBrownian`, `canonicalPoisson`, `canonicalFiltration`: canonical filtered space.
* `Papers.«arxiv-2606.18433».isRichInitSubSigma_canonical`,
* `Papers.«arxiv-2606.18433».isReflectedMFSDEFrame_canonical`: verification of the Section 2
  probabilistic framework.
* `Papers.«arxiv-2606.18433».exists_nonempty_standing_hypotheses`: joint satisfiability of all
  Section 2 hypotheses on both convex `Metric.ball 0 1` and non-convex `annulusSet`.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2 (`\label{sec2}`, lines 110–164).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Frame Accessors -/

section FrameAccessors

/-- Probability measure property from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.isProbabilityMeasure {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsProbabilityMeasure P :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.1

/-- Lévy intensity property from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.isLevyIntensity {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsLevyIntensity lam :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.1

/-- Rich initial sub-$\sigma$-algebra property from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.isRichInitSubSigma {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsRichInitSubSigma ℱ₀ P :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.1

/-- Inclusion of `ℱ₀` into `ℱ t` from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.init_le_filtration {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) (t : ℝ≥0) :
    ℱ₀ ≤ ℱ t :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.1.trans (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))

/-- Multi-dimensional pre-Brownian property from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.isFilteredIndepPreBrownian {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsFilteredIndepPreBrownian ℱ W P :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1

/-- Continuous Brownian paths from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.ae_continuous_W {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) (j : Fin d) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.2.1 j

/-- Poisson random measure property from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.isPoissonRandomMeasure {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsPoissonRandomMeasure P N (nnvolume.prod lam) :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.2.2.1

/-- Filtration adaptedness of Poisson counts from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.measurable_N_Ioc {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    (t : ℝ≥0) (B : Set (NonZeroEuclidean k)) (hB : MeasurableSet B) :
    Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)) :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.2.2.2.1 t B hB

/-- Future Poisson increment independence from `IsReflectedMFSDEFrame`. -/
lemma IsReflectedMFSDEFrame.indep_restrict_Ioi {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P :=
  (isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.2.2.2.2.1 s

/-- Every `P`-null ambient-measurable set belongs to `ℱ t`. -/
lemma IsReflectedMFSDEFrame.measurableSet_of_null {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) (t : ℝ≥0)
    {s : Set Ω} (hs : MeasurableSet s) (hP : P s = 0) :
    MeasurableSet[ℱ t] s :=
  hF.init_le_filtration t s ((isRichInitSubSigma_iff.mp hF.isRichInitSubSigma).2.1 s hs hP)

end FrameAccessors

/-! ### 2. Canonical Filtered Probability Space -/

section CanonicalFrame

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun μ : Measure X ↦ μ.restrict S) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hS)

private def canonicalInitMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure canonicalInitMeasure :=
  ⟨by simp [canonicalInitMeasure]⟩

/-- Canonical sample space supporting a rich $\mathcal{F}_0$ coordinate, a $d$-dimensional
Wiener space, and a Poisson point configuration space on $\mathbb{R}_+ \times E$. -/
abbrev CanonicalOmega (d k : ℕ) : Type :=
  ℝ × MultiWienerSpace (Fin d) × Measure (ℝ≥0 × NonZeroEuclidean k)

/-- Canonical product probability measure `U(0, 1) ⊗ multiWienerMeasure ⊗ poissonLaw`
on `CanonicalOmega d k`. -/
def canonicalMeasure (d k : ℕ) (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] :
    Measure (CanonicalOmega d k) :=
  canonicalInitMeasure.prod ((multiWienerMeasure (Fin d)).prod (nnvolume.prod lam).poissonLaw)

private instance canonicalMeasure_isProbability (d k : ℕ) (lam : Measure (NonZeroEuclidean k))
    [SigmaFinite lam] : IsProbabilityMeasure (canonicalMeasure d k lam) := by
  unfold canonicalMeasure
  infer_instance

/-- Null-completed initial $\sigma$-algebra generated by the first coordinate of
`CanonicalOmega`. -/
@[instance_reducible]
def canonicalInitSigma (d k : ℕ) (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] :
    MeasurableSpace (CanonicalOmega d k) :=
  inferInstance ⊓ eventuallyMeasurableSpace (MeasurableSpace.comap Prod.fst inferInstance)
    (ae (canonicalMeasure d k lam))

/-- Canonical $d$-dimensional Brownian motion on `CanonicalOmega d k`. -/
def canonicalBrownian (d k : ℕ) (j : Fin d) (t : ℝ≥0) (ω : CanonicalOmega d k) : ℝ :=
  multiWienerCoord j t ω.2.1

/-- Canonical Poisson random measure on `CanonicalOmega d k`. -/
def canonicalPoisson (d k : ℕ) (ω : CanonicalOmega d k) : Measure (ℝ≥0 × NonZeroEuclidean k) :=
  ω.2.2

private def canonicalRawFiltration (d k : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonicalOmega d k)) where
  seq s := MeasurableSpace.comap Prod.fst inferInstance ⊔
    ((multiWienerFiltration (Fin d) s).comap (fun ω : CanonicalOmega d k ↦ ω.2.1) ⊔
      MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        ω.2.2.restrict (Set.Ioc 0 s ×ˢ Set.univ)) inferInstance)
  mono' s₁ s₂ hst := by
    refine sup_le le_sup_left (sup_le ?_ ?_)
    · exact le_sup_of_le_right <| le_sup_of_le_left <|
        MeasurableSpace.comap_mono ((multiWienerFiltration (Fin d)).mono hst)
    · refine le_sup_of_le_right <| le_sup_of_le_right ?_
      have heq : (fun ω : CanonicalOmega d k ↦ ω.2.2.restrict (Set.Ioc 0 s₁ ×ˢ Set.univ)) =
          (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
            μ.restrict (Set.Ioc 0 s₁ ×ˢ Set.univ)) ∘
          (fun ω : CanonicalOmega d k ↦ ω.2.2.restrict (Set.Ioc 0 s₂ ×ˢ Set.univ)) := by
        ext1 ω
        have hsub : Set.Ioc 0 s₁ ×ˢ (Set.univ : Set (NonZeroEuclidean k)) ⊆
            Set.Ioc 0 s₂ ×ˢ Set.univ :=
          Set.prod_mono (Set.Ioc_subset_Ioc_right hst) Subset.rfl
        rw [Function.comp_apply,
          Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
          Set.inter_eq_left.mpr hsub]
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)).comap_le
  le' s := by
    refine sup_le measurable_fst.comap_le (sup_le ?_ ?_)
    · exact (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin d)).le s)).trans
        (measurable_fst.comp measurable_snd).comap_le
    · exact ((measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)).comp
        (measurable_snd.comp measurable_snd)).comap_le

/-- Usual (right-continuous and ambient-null-augmented) canonical filtration on `CanonicalOmega`. -/
def canonicalFiltration (d k : ℕ) (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonicalOmega d k)) :=
  (canonicalRawFiltration d k).rightCont.ambientNullAugmentation (canonicalMeasure d k lam)

/-- `canonicalInitSigma` is rich enough to realize every finite-second-moment law
`μ ∈ P₂(ℝⁿ)` (`n ≥ 1`) and contains all `canonicalMeasure`-null sets. -/
theorem isRichInitSubSigma_canonical (d k : ℕ) (lam : Measure (NonZeroEuclidean k))
    [SigmaFinite lam] :
    IsRichInitSubSigma (canonicalInitSigma d k lam) (canonicalMeasure d k lam) := by
  refine isRichInitSubSigma_iff.mpr ⟨inf_le_left, ?_, ?_⟩
  · intro s hs hP
    exact ⟨hs, ∅, @MeasurableSet.empty _ (MeasurableSpace.comap Prod.fst inferInstance),
      ae_eq_empty.mpr hP⟩
  · intro n hn μ hμ_prob hμ_L2
    have hR_uncount : ¬Countable ℝ := fun _ ↦
      Cardinal.not_countable_real Set.countable_univ
    have hFn_uncount : ¬Countable (Fin n → ℝ) := by
      intro h
      let i0 : Fin n := ⟨0, hn⟩
      have hinj : Function.Injective (fun r : ℝ ↦ (fun _ : Fin n ↦ r)) := fun a b hab ↦
        congr_fun hab i0
      exact hR_uncount (hinj.countable)
    let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      (PolishSpace.measurableEquivOfNotCountable hR_uncount hFn_uncount).trans
        (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv.symm
    let μR : Measure ℝ := μ.map e.symm
    have hμR_prob : IsProbabilityMeasure μR :=
      (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr hμ_prob
    let g : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ e (μR.quantile u)
    have hg_meas : Measurable g := e.measurable.comp (Measure.measurable_quantile μR)
    have hg_mp : MeasurePreserving g canonicalInitMeasure μ := by
      have hq : MeasurePreserving μR.quantile canonicalInitMeasure μR :=
        Measure.measurePreserving_quantile μR
      have he : MeasurePreserving e μR μ :=
        ⟨e.measurable, by simp [μR, Measure.map_map e.measurable e.symm.measurable]⟩
      exact he.comp hq
    let ν : CanonicalOmega d k → EuclideanSpace ℝ (Fin n) := fun ω ↦ g ω.1
    have hfst_mp : MeasurePreserving (Prod.fst : CanonicalOmega d k → ℝ)
        (canonicalMeasure d k lam) canonicalInitMeasure :=
      MeasureTheory.measurePreserving_fst
    have hν_mp : MeasurePreserving ν (canonicalMeasure d k lam) μ := hg_mp.comp hfst_mp
    have hν_meas : Measurable[canonicalInitSigma d k lam] ν := by
      intro s hs
      have hs_amb : MeasurableSet (ν ⁻¹' s) :=
        (hg_meas.comp measurable_fst) hs
      have hs_comap : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] (ν ⁻¹' s) :=
        ⟨g ⁻¹' s, hg_meas hs, rfl⟩
      exact ⟨hs_amb, le_eventuallyMeasurableSpace _ hs_comap⟩
    have hν_L2 : MemLp ν 2 (canonicalMeasure d k lam) :=
      hμ_L2.comp_measurePreserving hν_mp
    exact ⟨ν, hν_meas.stronglyMeasurable, hν_L2, hν_mp.map_eq⟩

private lemma expNeg_le_iff {x a : ℝ≥0∞} :
    x ≤ a ↔ (ENNReal.expNeg a : ℝ) ≤ (ENNReal.expNeg x : ℝ) := by
  constructor
  · intro h
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg h)
  · intro h
    have hnn : ENNReal.expNeg a ≤ ENNReal.expNeg x := NNReal.coe_le_coe.mp h
    by_cases ha : a = ⊤
    · simp [ha]
    · have ha_pos : 0 < ENNReal.expNeg a :=
        pos_iff_ne_zero.mpr (fun heq ↦ ha (ENNReal.expNeg_eq_zero_iff.mp heq))
      have hx_ne : x ≠ ⊤ := fun hx ↦ by
        rw [hx, ENNReal.expNeg_top] at hnn
        exact not_le_of_gt ha_pos hnn
      lift a to ℝ≥0 using ha
      lift x to ℝ≥0 using hx_ne
      simp only [ENNReal.expNeg_coe] at hnn
      have hre : Real.exp (-(a : ℝ)) ≤ Real.exp (-(x : ℝ)) := by
        simpa [Real.toNNReal_le_toNNReal_iff (Real.exp_pos _).le] using hnn
      have hle : (x : ℝ) ≤ (a : ℝ) := by linarith [Real.exp_le_exp.mp hre]
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hle)

private lemma comap_expNeg_eq_self :
    MeasurableSpace.comap (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ)) inferInstance =
      (inferInstance : MeasurableSpace ℝ≥0∞) := by
  apply le_antisymm
  · exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comap_le
  · rw [show (inferInstance : MeasurableSpace ℝ≥0∞) = borel ℝ≥0∞ from BorelSpace.measurable_eq,
      borel_eq_generateFrom_Iic]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨a, rfl⟩
    refine ⟨Set.Ici (ENNReal.expNeg a : ℝ), measurableSet_Ici, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    exact expNeg_le_iff.symm

private lemma indep_triple_prod {Ω₁ Ω₂ Ω₃ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {m₃ : MeasurableSpace Ω₃}
    {μ₁ : @Measure Ω₁ m₁} (hP₁ : @IsProbabilityMeasure Ω₁ m₁ μ₁)
    {μ₂ : @Measure Ω₂ m₂} (hP₂ : @IsProbabilityMeasure Ω₂ m₂ μ₂)
    {μ₃ : @Measure Ω₃ m₃} (hP₃ : @IsProbabilityMeasure Ω₃ m₃ μ₃)
    {mA₁ : MeasurableSpace Ω₁} (hA₁ : mA₁ ≤ m₁)
    {mA₂ mB₂ : MeasurableSpace Ω₂} (hA₂ : mA₂ ≤ m₂) (hB₂ : mB₂ ≤ m₂)
    (hind₂ : @Indep _ mA₂ mB₂ m₂ μ₂)
    {mA₃ : MeasurableSpace Ω₃} (hA₃ : mA₃ ≤ m₃) :
    @Indep (Ω₁ × Ω₂ × Ω₃) (mA₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1))
      (mA₁.comap Prod.fst ⊔
        (mB₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⊔
          mA₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2)))
      (@Prod.instMeasurableSpace Ω₁ (Ω₂ × Ω₃) m₁ (@Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃))
      (@Measure.prod Ω₁ (Ω₂ × Ω₃) m₁ (@Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃) μ₁
        (@Measure.prod Ω₂ Ω₃ m₂ m₃ μ₂ μ₃)) := by
  let : MeasurableSpace Ω₁ := m₁
  let : MeasurableSpace Ω₂ := m₂
  let : MeasurableSpace Ω₃ := m₃
  have : IsProbabilityMeasure μ₁ := hP₁
  have : IsProbabilityMeasure μ₂ := hP₂
  have : IsProbabilityMeasure μ₃ := hP₃
  let P := μ₁.prod (μ₂.prod μ₃)
  let mL := mA₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1)
  let mR := mA₁.comap Prod.fst ⊔
    (mB₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⊔
      mA₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2))
  let pL : Set (Set (Ω₁ × Ω₂ × Ω₃)) := {S | MeasurableSet[mL] S}
  let pR : Set (Set (Ω₁ × Ω₂ × Ω₃)) :=
    {S | ∃ (A : Set Ω₁) (B : Set Ω₂) (C : Set Ω₃),
      MeasurableSet[mA₁] A ∧ MeasurableSet[mB₂] B ∧ MeasurableSet[mA₃] C ∧
        S = A ×ˢ (B ×ˢ C)}
  have hpL : IsPiSystem pL := fun _ hs _ ht _ ↦ @MeasurableSet.inter _ mL _ _ hs ht
  have hpR : IsPiSystem pR := by
    rintro _ ⟨A₁, B₁, C₁, h1, h2, h3, rfl⟩ _ ⟨A₂, B₂, C₂, h1', h2', h3', rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, C₁ ∩ C₂, @MeasurableSet.inter _ mA₁ _ _ h1 h1',
      @MeasurableSet.inter _ mB₂ _ _ h2 h2', @MeasurableSet.inter _ mA₃ _ _ h3 h3',
      by ext ⟨a, b, c⟩; simp only [Set.mem_inter_iff, Set.mem_prod]; tauto⟩
  have hmL : mL = MeasurableSpace.generateFrom pL :=
    (@MeasurableSpace.generateFrom_measurableSet _ mL).symm
  have hmR : mR = MeasurableSpace.generateFrom pR := by
    apply le_antisymm
    · refine sup_le ?_ (sup_le ?_ ?_)
      · rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, Set.univ, hA, @MeasurableSet.univ _ mB₂, @MeasurableSet.univ _ mA₃,
            by ext ⟨a, b, c⟩; simp⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, Set.univ, @MeasurableSet.univ _ mA₁, hB, @MeasurableSet.univ _ mA₃,
            by ext ⟨a, b, c⟩; simp⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, Set.univ, C, @MeasurableSet.univ _ mA₁, @MeasurableSet.univ _ mB₂, hC,
            by ext ⟨a, b, c⟩; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩
      have heq : A ×ˢ (B ×ˢ C) =
          (Prod.fst ⁻¹' A) ∩ (((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⁻¹' B) ∩
            ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2) ⁻¹' C)) := by
        ext ⟨a, b, c⟩; simp
      rw [heq]
      refine @MeasurableSet.inter _ mR _ _
        ((le_sup_left : _ ≤ mR) _ ⟨A, hA, rfl⟩) ?_
      exact @MeasurableSet.inter _ mR _ _
        ((le_sup_of_le_right (le_sup_left : _ ≤ _) : _ ≤ mR) _ ⟨B, hB, rfl⟩)
        ((le_sup_of_le_right (le_sup_of_le_right le_rfl) : _ ≤ mR) _ ⟨C, hC, rfl⟩)
  let m23 : MeasurableSpace (Ω₂ × Ω₃) := @Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃
  let m123 : MeasurableSpace (Ω₁ × Ω₂ × Ω₃) := @Prod.instMeasurableSpace Ω₁ (Ω₂ × Ω₃) m₁ m23
  have hm_p1 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₁ m123 m₁ Prod.fst :=
    @measurable_fst Ω₁ (Ω₂ × Ω₃) m₁ m23
  have hm_p2 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₂ m123 m₂ (fun p ↦ p.2.1) :=
    (@measurable_fst Ω₂ Ω₃ m₂ m₃).comp (@measurable_snd Ω₁ (Ω₂ × Ω₃) m₁ m23)
  have hm_p3 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₃ m123 m₃ (fun p ↦ p.2.2) :=
    (@measurable_snd Ω₂ Ω₃ m₂ m₃).comp (@measurable_snd Ω₁ (Ω₂ × Ω₃) m₁ m23)
  have hmL_le : mL ≤ m123 :=
    (MeasurableSpace.comap_mono hA₂).trans hm_p2.comap_le
  have hmR_le : mR ≤ m123 :=
    sup_le ((MeasurableSpace.comap_mono hA₁).trans hm_p1.comap_le)
      (sup_le ((MeasurableSpace.comap_mono hB₂).trans hm_p2.comap_le)
        ((MeasurableSpace.comap_mono hA₃).trans hm_p3.comap_le))
  refine IndepSets.indep hmL_le hmR_le hpL hpR hmL hmR ((IndepSets_iff _ _ _).mpr ?_)
  rintro _ _ ⟨U, hU, rfl⟩ ⟨A, B, C, hA, hB, hC, rfl⟩
  have hU_m₂ : MeasurableSet U := hA₂ U hU
  have hA_m₁ : MeasurableSet A := hA₁ A hA
  have hB_m₂ : MeasurableSet B := hB₂ B hB
  have hC_m₃ : MeasurableSet C := hA₃ C hC
  have hinter : ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⁻¹' U) ∩ (A ×ˢ (B ×ˢ C)) =
      A ×ˢ ((U ∩ B) ×ˢ C) := by
    ext ⟨a, b, c⟩; simp; tauto
  have hpre : (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⁻¹' U = Set.univ ×ˢ (U ×ˢ Set.univ) := by
    ext ⟨a, b, c⟩; simp
  rw [hinter, hpre]
  simp only [Measure.prod_prod, measure_univ, one_mul, mul_one]
  rw [(Indep_iff _ _ _).mp hind₂ U B hU hB]
  ring

private lemma indep_triple_prod_third {Ω₁ Ω₂ Ω₃ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {m₃ : MeasurableSpace Ω₃}
    {μ₁ : @Measure Ω₁ m₁} (hP₁ : @IsProbabilityMeasure Ω₁ m₁ μ₁)
    {μ₂ : @Measure Ω₂ m₂} (hP₂ : @IsProbabilityMeasure Ω₂ m₂ μ₂)
    {μ₃ : @Measure Ω₃ m₃} (hP₃ : @IsProbabilityMeasure Ω₃ m₃ μ₃)
    {mA₁ : MeasurableSpace Ω₁} (hA₁ : mA₁ ≤ m₁)
    {mA₂ : MeasurableSpace Ω₂} (hA₂ : mA₂ ≤ m₂)
    {mA₃ mB₃ : MeasurableSpace Ω₃} (hA₃ : mA₃ ≤ m₃) (hB₃ : mB₃ ≤ m₃)
    (hind₃ : @Indep _ mA₃ mB₃ m₃ μ₃) :
    @Indep (Ω₁ × Ω₂ × Ω₃) (mA₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2))
      (mA₁.comap Prod.fst ⊔
        (mA₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⊔
          mB₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2)))
      (@Prod.instMeasurableSpace Ω₁ (Ω₂ × Ω₃) m₁ (@Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃))
      (@Measure.prod Ω₁ (Ω₂ × Ω₃) m₁ (@Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃) μ₁
        (@Measure.prod Ω₂ Ω₃ m₂ m₃ μ₂ μ₃)) := by
  let : MeasurableSpace Ω₁ := m₁
  let : MeasurableSpace Ω₂ := m₂
  let : MeasurableSpace Ω₃ := m₃
  have : IsProbabilityMeasure μ₁ := hP₁
  have : IsProbabilityMeasure μ₂ := hP₂
  have : IsProbabilityMeasure μ₃ := hP₃
  let P := μ₁.prod (μ₂.prod μ₃)
  let mL := mA₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2)
  let mR := mA₁.comap Prod.fst ⊔
    (mA₂.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⊔
      mB₃.comap (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2))
  let pL : Set (Set (Ω₁ × Ω₂ × Ω₃)) := {S | MeasurableSet[mL] S}
  let pR : Set (Set (Ω₁ × Ω₂ × Ω₃)) :=
    {S | ∃ (A : Set Ω₁) (B : Set Ω₂) (C : Set Ω₃),
      MeasurableSet[mA₁] A ∧ MeasurableSet[mA₂] B ∧ MeasurableSet[mB₃] C ∧
        S = A ×ˢ (B ×ˢ C)}
  have hpL : IsPiSystem pL := fun _ hs _ ht _ ↦ @MeasurableSet.inter _ mL _ _ hs ht
  have hpR : IsPiSystem pR := by
    rintro _ ⟨A₁, B₁, C₁, h1, h2, h3, rfl⟩ _ ⟨A₂, B₂, C₂, h1', h2', h3', rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, C₁ ∩ C₂, @MeasurableSet.inter _ mA₁ _ _ h1 h1',
      @MeasurableSet.inter _ mA₂ _ _ h2 h2', @MeasurableSet.inter _ mB₃ _ _ h3 h3',
      by ext ⟨a, b, c⟩; simp only [Set.mem_inter_iff, Set.mem_prod]; tauto⟩
  have hmL : mL = MeasurableSpace.generateFrom pL :=
    (@MeasurableSpace.generateFrom_measurableSet _ mL).symm
  have hmR : mR = MeasurableSpace.generateFrom pR := by
    apply le_antisymm
    · refine sup_le ?_ (sup_le ?_ ?_)
      · rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, Set.univ, hA, @MeasurableSet.univ _ mA₂, @MeasurableSet.univ _ mB₃,
            by ext ⟨a, b, c⟩; simp⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, Set.univ, @MeasurableSet.univ _ mA₁, hB, @MeasurableSet.univ _ mB₃,
            by ext ⟨a, b, c⟩; simp⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, Set.univ, C, @MeasurableSet.univ _ mA₁, @MeasurableSet.univ _ mA₂, hC,
            by ext ⟨a, b, c⟩; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩
      have heq : A ×ˢ (B ×ˢ C) =
          (Prod.fst ⁻¹' A) ∩ (((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.1) ⁻¹' B) ∩
            ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2) ⁻¹' C)) := by
        ext ⟨a, b, c⟩; simp
      rw [heq]
      refine @MeasurableSet.inter _ mR _ _
        ((le_sup_left : _ ≤ mR) _ ⟨A, hA, rfl⟩) ?_
      exact @MeasurableSet.inter _ mR _ _
        ((le_sup_of_le_right (le_sup_left : _ ≤ _) : _ ≤ mR) _ ⟨B, hB, rfl⟩)
        ((le_sup_of_le_right (le_sup_of_le_right le_rfl) : _ ≤ mR) _ ⟨C, hC, rfl⟩)
  let m23 : MeasurableSpace (Ω₂ × Ω₃) := @Prod.instMeasurableSpace Ω₂ Ω₃ m₂ m₃
  let m123 : MeasurableSpace (Ω₁ × Ω₂ × Ω₃) := @Prod.instMeasurableSpace Ω₁ (Ω₂ × Ω₃) m₁ m23
  have hm_p1 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₁ m123 m₁ Prod.fst :=
    @measurable_fst Ω₁ (Ω₂ × Ω₃) m₁ m23
  have hm_p2 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₂ m123 m₂ (fun p ↦ p.2.1) :=
    (@measurable_fst Ω₂ Ω₃ m₂ m₃).comp (@measurable_snd Ω₁ (Ω₂ × Ω₃) m₁ m23)
  have hm_p3 : @Measurable (Ω₁ × Ω₂ × Ω₃) Ω₃ m123 m₃ (fun p ↦ p.2.2) :=
    (@measurable_snd Ω₂ Ω₃ m₂ m₃).comp (@measurable_snd Ω₁ (Ω₂ × Ω₃) m₁ m23)
  have hmL_le : mL ≤ m123 :=
    (MeasurableSpace.comap_mono hA₃).trans hm_p3.comap_le
  have hmR_le : mR ≤ m123 :=
    sup_le ((MeasurableSpace.comap_mono hA₁).trans hm_p1.comap_le)
      (sup_le ((MeasurableSpace.comap_mono hA₂).trans hm_p2.comap_le)
        ((MeasurableSpace.comap_mono hB₃).trans hm_p3.comap_le))
  refine IndepSets.indep hmL_le hmR_le hpL hpR hmL hmR ((IndepSets_iff _ _ _).mpr ?_)
  rintro _ _ ⟨U, hU, rfl⟩ ⟨A, B, C, hA, hB, hC, rfl⟩
  have hU_m₃ : MeasurableSet U := hA₃ U hU
  have hA_m₁ : MeasurableSet A := hA₁ A hA
  have hB_m₂ : MeasurableSet B := hA₂ B hB
  have hC_m₃ : MeasurableSet C := hB₃ C hC
  have hinter : ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2) ⁻¹' U) ∩ (A ×ˢ (B ×ˢ C)) =
      A ×ˢ (B ×ˢ (U ∩ C)) := by
    ext ⟨a, b, c⟩; simp; tauto
  have hpre : (fun p : Ω₁ × Ω₂ × Ω₃ ↦ p.2.2) ⁻¹' U = Set.univ ×ˢ (Set.univ ×ˢ U) := by
    ext ⟨a, b, c⟩; simp
  rw [hinter, hpre]
  simp only [Measure.prod_prod, measure_univ, one_mul]
  rw [(Indep_iff _ _ _).mp hind₃ U C hU hC]
  ring

private lemma indep_restrict_Ioi_Ioc_poissonLaw {k : ℕ}
    (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] (u : ℝ≥0) :
    Indep
      (MeasurableSpace.comap (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
        μ.restrict (Set.Ioi u ×ˢ Set.univ)) inferInstance)
      (MeasurableSpace.comap (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
        μ.restrict (Set.Ioc 0 u ×ˢ Set.univ)) inferInstance)
      ((nnvolume.prod lam).poissonLaw) := by
  let Λ := nnvolume.prod lam
  let S₁ : Set (ℝ≥0 × NonZeroEuclidean k) := Set.Ioc 0 u ×ˢ Set.univ
  let S₂ : Set (ℝ≥0 × NonZeroEuclidean k) := Set.Ioi u ×ˢ Set.univ
  have hS₁ : MeasurableSet S₁ := measurableSet_Ioc.prod MeasurableSet.univ
  have hS₂ : MeasurableSet S₂ := measurableSet_Ioi.prod MeasurableSet.univ
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨r, _⟩ ⟨⟨_, hru⟩, _⟩ ⟨hur, _⟩
    exact absurd (hur.trans_le hru) (lt_irrefl _)
  have hunion : S₁ ∪ S₂ = Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set (NonZeroEuclidean k)) := by
    ext ⟨r, e⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Ioc, Set.mem_Ioi,
      S₁, S₂]
    constructor
    · rintro (⟨h0r, _⟩ | hur)
      · exact h0r
      · exact (bot_le : (0 : ℝ≥0) ≤ u).trans_lt hur
    · intro h0r
      rcases le_or_gt r u with hru | hur
      · exact Or.inl ⟨h0r, hru⟩
      · exact Or.inr hur
  have hΛ_zero : Λ ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set (NonZeroEuclidean k))) = 0 := by
    simp [Λ, Measure.prod_prod]
  have hadd_Λ : Λ.restrict S₂ + Λ.restrict S₁ = Λ := by
    ext A hA
    rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hdisjA : Disjoint (A ∩ S₂) (A ∩ S₁) :=
      hdisj.symm.mono Set.inter_subset_right Set.inter_subset_right
    rw [← measure_union hdisjA (hA.inter hS₁), ← Set.inter_union_distrib_left,
      Set.union_comm S₂ S₁, hunion]
    have hsplit : A = (A ∩ (Set.Ioi 0 ×ˢ Set.univ)) ∪ (A ∩ ({0} ×ˢ Set.univ)) := by
      ext ⟨r, e⟩
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · simp [hr0, pos_iff_ne_zero.mpr hr0]
    have hdisj0 : Disjoint (A ∩ (Set.Ioi 0 ×ˢ Set.univ)) (A ∩ ({0} ×ˢ Set.univ)) := by
      rw [Set.disjoint_left]
      rintro ⟨r, _⟩ ⟨_, hr, _⟩ ⟨_, rfl, _⟩
      exact absurd hr (lt_irrefl _)
    conv_rhs => rw [hsplit]
    rw [measure_union hdisj0 (hA.inter ((measurableSet_singleton 0).prod MeasurableSet.univ)),
      measure_mono_null Set.inter_subset_right hΛ_zero, add_zero]
  let P₁ := (Λ.restrict S₂).poissonLaw
  let P₂ := (Λ.restrict S₁).poissonLaw
  let Q := P₁.prod P₂
  have : IsProbabilityMeasure P₁ := (isPoissonRandomMeasure_poissonLaw _).isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := (isPoissonRandomMeasure_poissonLaw _).isProbabilityMeasure
  have hmap_add : Q.map (fun p : Measure (ℝ≥0 × NonZeroEuclidean k) ×
      Measure (ℝ≥0 × NonZeroEuclidean k) ↦ p.1 + p.2) = Λ.poissonLaw := by
    have hind : IndepFun (Prod.fst : Measure (ℝ≥0 × NonZeroEuclidean k) ×
        Measure (ℝ≥0 × NonZeroEuclidean k) → Measure (ℝ≥0 × NonZeroEuclidean k))
        Prod.snd Q :=
      indepFun_prod measurable_id measurable_id
    refine (Measure.map_eq_of_laplaceFunctional_eq measurable_add.aemeasurable
        measurable_id.aemeasurable fun f hf ↦ ?_).trans Measure.map_id
    rw [hind.laplaceFunctional_add measurable_fst measurable_snd hf]
    have h1 : Q.laplaceFunctional Prod.fst f = P₁.laplaceFunctional id f := by
      have h := (Measure.laplaceFunctional_map Q measurable_fst measurable_id hf).symm
      dsimp only [Q] at h ⊢
      rwa [Measure.map_fst_prod, measure_univ, one_smul] at h
    have h2 : Q.laplaceFunctional Prod.snd f = P₂.laplaceFunctional id f := by
      have h := (Measure.laplaceFunctional_map Q measurable_snd measurable_id hf).symm
      dsimp only [Q] at h ⊢
      rwa [Measure.map_snd_prod, measure_univ, one_smul] at h
    rw [h1, h2, Measure.laplaceFunctional_poissonLaw _ hf,
      Measure.laplaceFunctional_poissonLaw _ hf, ← ENNReal.coe_mul, ← ENNReal.expNeg_add,
      ← lintegral_add_measure, hadd_Λ, ← Measure.laplaceFunctional_poissonLaw _ hf]
  have h1_supp : ∀ᵐ μ₁ ∂P₁, μ₁ S₂ᶜ = 0 := by
    have hprm := isPoissonRandomMeasure_poissonLaw (Λ.restrict S₂)
    have hbind : (P₁.bind id) S₂ᶜ = (Λ.restrict S₂) S₂ᶜ := by rw [hprm.bind_eq]
    rw [Measure.bind_apply hS₂.compl aemeasurable_id, Measure.restrict_apply hS₂.compl,
      Set.compl_inter_self, measure_empty] at hbind
    exact (lintegral_eq_zero_iff (Measure.measurable_coe hS₂.compl)).mp hbind
  have h2_supp : ∀ᵐ μ₂ ∂P₂, μ₂ S₁ᶜ = 0 := by
    have hprm := isPoissonRandomMeasure_poissonLaw (Λ.restrict S₁)
    have hbind : (P₂.bind id) S₁ᶜ = (Λ.restrict S₁) S₁ᶜ := by rw [hprm.bind_eq]
    rw [Measure.bind_apply hS₁.compl aemeasurable_id, Measure.restrict_apply hS₁.compl,
      Set.compl_inter_self, measure_empty] at hbind
    exact (lintegral_eq_zero_iff (Measure.measurable_coe hS₁.compl)).mp hbind
  have hQ_ae : ∀ᵐ p ∂Q, (p.1 + p.2).restrict S₂ = p.1 ∧ (p.1 + p.2).restrict S₁ = p.2 := by
    have h1Q : ∀ᵐ p ∂Q, p.1 S₂ᶜ = 0 :=
      (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae h1_supp
    have h2Q : ∀ᵐ p ∂Q, p.2 S₁ᶜ = 0 :=
      (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae h2_supp
    filter_upwards [h1Q, h2Q] with ⟨μ₁, μ₂⟩ h1 h2
    refine ⟨?_, ?_⟩
    · ext A hA
      rw [Measure.restrict_apply hA, add_apply]
      have h2_zero : μ₂ (A ∩ S₂) = 0 :=
        measure_mono_null (fun _ hx ↦ hdisj.notMem_of_mem_right hx.2) h2
      have h1_diff : μ₁ (A \ S₂) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) h1
      have h1_eq : μ₁ (A ∩ S₂) = μ₁ A := by
        have h := measure_inter_add_sdiff (μ := μ₁) A hS₂
        rw [h1_diff, add_zero] at h
        exact h
      rw [h1_eq, h2_zero, add_zero]
    · ext A hA
      rw [Measure.restrict_apply hA, add_apply]
      have h1_zero : μ₁ (A ∩ S₁) = 0 :=
        measure_mono_null (fun _ hx ↦ hdisj.notMem_of_mem_left hx.2) h1
      have h2_diff : μ₂ (A \ S₁) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) h2
      have h2_eq : μ₂ (A ∩ S₁) = μ₂ A := by
        have h := measure_inter_add_sdiff (μ := μ₂) A hS₁
        rw [h2_diff, add_zero] at h
        exact h
      rw [h1_zero, h2_eq, zero_add]
  let f₂ : Measure (ℝ≥0 × NonZeroEuclidean k) → Measure (ℝ≥0 × NonZeroEuclidean k) :=
    fun μ ↦ μ.restrict S₂
  let f₁ : Measure (ℝ≥0 × NonZeroEuclidean k) → Measure (ℝ≥0 × NonZeroEuclidean k) :=
    fun μ ↦ μ.restrict S₁
  have hf₂ : Measurable f₂ := measurable_restrict_set hS₂
  have hf₁ : Measurable f₁ := measurable_restrict_set hS₁
  have hadd_meas : Measurable (fun p : Measure (ℝ≥0 × NonZeroEuclidean k) ×
      Measure (ℝ≥0 × NonZeroEuclidean k) ↦ p.1 + p.2) :=
    measurable_add
  refine (Indep_iff _ _ _).mpr ?_
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
  rw [← hmap_add,
    Measure.map_apply hadd_meas ((hU.preimage hf₂).inter (hV.preimage hf₁)),
    Measure.map_apply hadd_meas (hU.preimage hf₂),
    Measure.map_apply hadd_meas (hV.preimage hf₁)]
  have hpre_inter :
      ((fun p : Measure (ℝ≥0 × NonZeroEuclidean k) ×
          Measure (ℝ≥0 × NonZeroEuclidean k) ↦ p.1 + p.2) ⁻¹'
        ((f₂ ⁻¹' U) ∩ (f₁ ⁻¹' V))) =ᵐ[Q]
      (U ×ˢ V : Set (Measure (ℝ≥0 × NonZeroEuclidean k) ×
        Measure (ℝ≥0 × NonZeroEuclidean k))) := by
    filter_upwards [hQ_ae] with ⟨μ₁, μ₂⟩ ⟨h1, h2⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, f₂, f₁, h1, h2]
  have hpre_left :
      ((fun p : Measure (ℝ≥0 × NonZeroEuclidean k) ×
          Measure (ℝ≥0 × NonZeroEuclidean k) ↦ p.1 + p.2) ⁻¹' (f₂ ⁻¹' U)) =ᵐ[Q]
      (U ×ˢ Set.univ : Set (Measure (ℝ≥0 × NonZeroEuclidean k) ×
        Measure (ℝ≥0 × NonZeroEuclidean k))) := by
    filter_upwards [hQ_ae] with ⟨μ₁, μ₂⟩ ⟨h1, _⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, f₂, h1]
  have hpre_right :
      ((fun p : Measure (ℝ≥0 × NonZeroEuclidean k) ×
          Measure (ℝ≥0 × NonZeroEuclidean k) ↦ p.1 + p.2) ⁻¹' (f₁ ⁻¹' V)) =ᵐ[Q]
      (Set.univ ×ˢ V : Set (Measure (ℝ≥0 × NonZeroEuclidean k) ×
        Measure (ℝ≥0 × NonZeroEuclidean k))) := by
    filter_upwards [hQ_ae] with ⟨μ₁, μ₂⟩ ⟨_, h2⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, f₁, h2]
  rw [measure_congr hpre_inter, measure_congr hpre_left, measure_congr hpre_right]
  simp [Q, Measure.prod_prod]

private lemma isPreBrownianReal_comp_measurePreserving {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω} {P₀ : Measure Ω₀} {g : Ω → Ω₀}
    (hg : MeasurePreserving g P P₀) {B₀ : ℝ≥0 → Ω₀ → ℝ} (hB₀ : IsPreBrownianReal B₀ P₀) :
    IsPreBrownianReal (fun t ω ↦ B₀ t (g ω)) P :=
  ⟨fun I ↦ (hB₀.hasLaw I).comp ⟨hg.measurable.aemeasurable, hg.map_eq⟩⟩

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω} {P₀ : Measure Ω₀} {g : Ω → Ω₀}
    (hg : MeasurePreserving g P P₀) {f : ι → Ω₀ → ℝ} (hf : iIndepFun f P₀)
    (hm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (g ω)) P := by
  classical
  rw [iIndepFun_iff] at hf ⊢
  intro s fsets hfsets
  let S₀ : ι → Set Ω₀ := fun i ↦
    if hi : i ∈ s then f i ⁻¹' (Classical.choose (hfsets i hi)) else Set.univ
  have hS₀_meas : ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (f i) inferInstance] (S₀ i) := by
    intro i hi
    refine ⟨Classical.choose (hfsets i hi), (Classical.choose_spec (hfsets i hi)).1, ?_⟩
    simp [S₀, hi]
  have hfsets_eq : ∀ i ∈ s, fsets i = g ⁻¹' (S₀ i) := by
    intro i hi
    simp only [S₀]
    split_ifs
    exact (Classical.choose_spec (hfsets i hi)).2.symm
  have hmeas_int : MeasurableSet (⋂ i ∈ s, S₀ i) := by
    refine MeasurableSet.biInter s.countable_toSet fun i hi ↦ ?_
    rcases hS₀_meas i hi with ⟨S, hS, hEq⟩
    rw [← hEq]
    exact (hm i) hS
  have hpre : (⋂ i ∈ s, fsets i) = g ⁻¹' (⋂ i ∈ s, S₀ i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i hi
      rw [← Set.mem_preimage, ← hfsets_eq i hi]
      exact h i hi
    · intro h i hi
      rw [hfsets_eq i hi]
      exact h i hi
  rw [hpre, hg.measure_preimage hmeas_int.nullMeasurableSet, hf s hS₀_meas]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rcases hS₀_meas i hi with ⟨S, hS, hEq⟩
  have hmeas_S₀ : MeasurableSet (S₀ i) := by rw [← hEq]; exact (hm i) hS
  rw [hfsets_eq i hi, hg.measure_preimage hmeas_S₀.nullMeasurableSet]

private lemma indep_canonicalPoisson_Ioi_raw_rightCont {d k : ℕ}
    (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] (s : ℝ≥0) :
    Indep
      (MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance)
      ((canonicalRawFiltration d k).rightCont s)
      (canonicalMeasure d k lam) := by
  let P := canonicalMeasure d k lam
  let ℱ₀ := canonicalRawFiltration d k
  have : IsProbabilityMeasure P := canonicalMeasure_isProbability d k lam
  obtain ⟨u, hu_anti, hu, hlim⟩ := exists_seq_strictAnti_tendsto s
  have hind_u (n : ℕ) :
      Indep (ℱ₀.rightCont s)
        (MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
          (canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) inferInstance)
        P := by
    have hraw :
        Indep
          (MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
            (canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) inferInstance)
          (ℱ₀ (u n)) P := by
      have hcomp := indep_triple_prod_third
        (μ₁ := canonicalInitMeasure)
        (μ₂ := multiWienerMeasure (Fin d))
        (μ₃ := (nnvolume.prod lam).poissonLaw)
        inferInstance inferInstance (isPoissonRandomMeasure_poissonLaw _).isProbabilityMeasure
        (mA₁ := (inferInstance : MeasurableSpace ℝ)) le_rfl
        (mA₂ := multiWienerFiltration (Fin d) (u n)) ((multiWienerFiltration (Fin d)).le (u n))
        (mA₃ := MeasurableSpace.comap (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
          μ.restrict (Set.Ioi (u n) ×ˢ Set.univ)) inferInstance)
        (mB₃ := MeasurableSpace.comap (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
          μ.restrict (Set.Ioc 0 (u n) ×ˢ Set.univ)) inferInstance)
        (measurable_restrict_set (measurableSet_Ioi.prod MeasurableSet.univ)).comap_le
        (measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)).comap_le
        (indep_restrict_Ioi_Ioc_poissonLaw lam (u n))
      dsimp only [P, ℱ₀, canonicalMeasure, canonicalRawFiltration, canonicalPoisson]
      simpa only [MeasurableSpace.comap_comp, Function.comp_def] using hcomp
    exact indep_of_indep_of_le_left (Indep.symm hraw) (ℱ₀.rightCont_le_of_lt (hu n))
  let ι := {A : Set (ℝ≥0 × NonZeroEuclidean k) // MeasurableSet A}
  let mF : Finset ι → MeasurableSpace (CanonicalOmega d k) := fun F ↦
    MeasurableSpace.comap (fun ω (a : F) ↦
      (ENNReal.expNeg (((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1.1) : ℝ))
      inferInstance
  have hmF_ind (F : Finset ι) : Indep (ℱ₀.rightCont s) (mF F) P := by
    let Xn : ℕ → CanonicalOmega d k → (F → ℝ) := fun n ω a ↦
      (ENNReal.expNeg
        (((canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) a.1.1) : ℝ)
    let Y : CanonicalOmega d k → (F → ℝ) := fun ω a ↦
      (ENNReal.expNeg
        (((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1.1) : ℝ)
    have hm_Xn (n : ℕ) : Measurable[MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) inferInstance] (Xn n) := by
      let mSrc := MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) inferInstance
      refine (@measurable_pi_iff _ F (fun _ ↦ ℝ) mSrc (fun _ ↦ inferInstance) (Xn n)).mpr
        fun a ↦ ?_
      exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
        ((Measure.measurable_coe a.1.2).comp (comap_measurable _))
    have hm_Y : Measurable Y := by
      refine measurable_pi_iff.mpr fun a ↦ ?_
      exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
        ((Measure.measurable_coe a.1.2).comp
          ((measurable_restrict_set (measurableSet_Ioi.prod MeasurableSet.univ)).comp
            (measurable_snd.comp measurable_snd)))
    have hX_meas (n : ℕ) : Measurable (Xn n) :=
      (hm_Xn n).mono ((measurable_restrict_set (measurableSet_Ioi.prod MeasurableSet.univ)).comp
        (measurable_snd.comp measurable_snd)).comap_le le_rfl
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (Y ω)) := by
      refine ae_of_all P fun ω ↦ tendsto_pi_nhds.mpr fun a ↦ ?_
      have h_eq : ∀ n, ((canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) a.1.1 =
          (canonicalPoisson d k ω) (a.1.1 ∩ (Set.Ioi (u n) ×ˢ Set.univ)) := fun n ↦
        Measure.restrict_apply a.1.2
      have hs_eq : ((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1.1 =
          (canonicalPoisson d k ω) (a.1.1 ∩ (Set.Ioi s ×ˢ Set.univ)) :=
        Measure.restrict_apply a.1.2
      have hmono : Monotone (fun n ↦ a.1.1 ∩ (Set.Ioi (u n) ×ˢ Set.univ)) := by
        intro m n hmn x hx
        refine ⟨hx.1, ?_, hx.2.2⟩
        exact (hu_anti.le_iff_ge.mpr hmn).trans_lt hx.2.1
      have hunion : (⋃ n, a.1.1 ∩ (Set.Ioi (u n) ×ˢ Set.univ)) =
          a.1.1 ∩ (Set.Ioi s ×ˢ Set.univ) := by
        ext ⟨r, e⟩
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ,
          and_true]
        constructor
        · rintro ⟨n, hmem, hn⟩
          exact ⟨hmem, (hu n).trans hn⟩
        · rintro ⟨hmem, hr⟩
          obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
          exact ⟨n, hmem, hn⟩
      have hmeas_tend :
          Tendsto (fun n ↦
              ((canonicalPoisson d k ω).restrict (Set.Ioi (u n) ×ˢ Set.univ)) a.1.1)
            atTop
            (𝓝 (((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1.1)) := by
        simp_rw [h_eq, hs_eq, ← hunion]
        exact tendsto_measure_iUnion_atTop hmono
      exact ((NNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto _).comp hmeas_tend
    exact indep_comap_of_ae_tendsto (ℱ₀.rightCont.le s)
      (fun n ↦ (hX_meas n).aemeasurable) hm_Y.aemeasurable
      (fun n ↦ indep_of_indep_of_le_right (hind_u n) (hm_Xn n).comap_le) hlim_ae
  have hmF_le (F : Finset ι) : mF F ≤ (inferInstance : MeasurableSpace (CanonicalOmega d k)) := by
    refine Measurable.comap_le (measurable_pi_iff.mpr fun a ↦ ?_)
    exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
      ((Measure.measurable_coe a.1.2).comp
        ((measurable_restrict_set (measurableSet_Ioi.prod MeasurableSet.univ)).comp
          (measurable_snd.comp measurable_snd)))
  have hmF_mono : Monotone mF := by
    intro F₁ F₂ hF
    let proj : (F₂ → ℝ) → (F₁ → ℝ) := fun g a ↦ g ⟨a.1, hF a.2⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun a ↦ measurable_pi_apply _
    rw [show mF F₁ = MeasurableSpace.comap (proj ∘ (fun ω (a : F₂) ↦
          (ENNReal.expNeg
            (((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1.1) : ℝ)))
          inferInstance from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  have hsup_eq : (⨆ F : Finset ι, mF F) =
      MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance := by
    apply le_antisymm
    · refine iSup_le fun F ↦ ?_
      let mSrc := MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance
      refine Measurable.comap_le
        ((@measurable_pi_iff _ F (fun _ ↦ ℝ) mSrc (fun _ ↦ inferInstance) _).mpr fun a ↦ ?_)
      exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
        ((Measure.measurable_coe a.1.2).comp (comap_measurable _))
    · rw [Measure.measurableSpace_comap_eq_comap_eval]
      change MeasurableSpace.comap (fun ω (a : ι) ↦
          ((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1)
        MeasurableSpace.pi ≤ ⨆ F : Finset ι, mF F
      rw [show (MeasurableSpace.pi : MeasurableSpace (ι → ℝ≥0∞)) =
          ⨆ a : ι, MeasurableSpace.comap (fun g : ι → ℝ≥0∞ ↦ g a) inferInstance from rfl,
        MeasurableSpace.comap_iSup]
      refine iSup_le fun a ↦ ?_
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (fun ω ↦
          ((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) a.1) inferInstance ≤
        ⨆ F : Finset ι, mF F
      rw [← comap_expNeg_eq_self, MeasurableSpace.comap_comp]
      refine le_trans ?_ (le_iSup mF {a})
      let eval0 : (({a} : Finset ι) → ℝ) → ℝ := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩
      change MeasurableSpace.comap (fun ω ↦ (ENNReal.expNeg (((canonicalPoisson d k ω).restrict
            (Set.Ioi s ×ˢ Set.univ)) a.1) : ℝ)) inferInstance ≤ mF {a}
      rw [show (fun ω ↦ (ENNReal.expNeg (((canonicalPoisson d k ω).restrict
            (Set.Ioi s ×ˢ Set.univ)) a.1) : ℝ)) =
          eval0 ∘ (fun ω (b : ({a} : Finset ι)) ↦ (ENNReal.expNeg
            (((canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) b.1.1) : ℝ)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hind_sup : Indep (⨆ F : Finset ι, mF F) (ℱ₀.rightCont s) P :=
    indep_iSup_of_monotone (fun F ↦ Indep.symm (hmF_ind F)) hmF_le (ℱ₀.rightCont.le s) hmF_mono
  rwa [hsup_eq] at hind_sup

/-- The canonical construction `(canonicalInitSigma, canonicalFiltration, canonicalMeasure,
canonicalBrownian, canonicalPoisson)` satisfies all Section 2 framework conditions
`IsReflectedMFSDEFrame`. -/
theorem isReflectedMFSDEFrame_canonical {d k : ℕ} {T : ℝ≥0} (hd : 0 < d) (hk : 0 < k) (hT : 0 < T)
    (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] (hlam : IsLevyIntensity lam) :
    IsReflectedMFSDEFrame d k T (canonicalInitSigma d k lam) (canonicalFiltration d k lam)
      (canonicalMeasure d k lam) (canonicalBrownian d k) (canonicalPoisson d k) lam := by
  let P := canonicalMeasure d k lam
  let ℱ₀ := canonicalRawFiltration d k
  let ℱ := canonicalFiltration d k lam
  have : IsProbabilityMeasure P := canonicalMeasure_isProbability d k lam
  have hmp_W : MeasurePreserving (fun ω : CanonicalOmega d k ↦ ω.2.1) P
      (multiWienerMeasure (Fin d)) :=
    MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  have hmp_N : MeasurePreserving (fun ω : CanonicalOmega d k ↦ ω.2.2) P
      ((nnvolume.prod lam).poissonLaw) :=
    MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
  have hinit_le : canonicalInitSigma d k lam ≤ ℱ 0 := by
    intro s hs
    rcases hs.2 with ⟨t, ht, hst⟩
    exact (ℱ₀.rightCont.measurableSet_ambientNullAugmentation_iff P 0 s).mpr
      ⟨hs.1, t, ℱ₀.le_rightCont 0 t ((le_sup_left : _ ≤ ℱ₀ 0) _ ht), hst⟩
  have hrc : ℱ.rightCont ≤ ℱ := by
    intro i s hs
    have hs_amb : MeasurableSet s := ℱ.rightCont.le i s hs
    obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto i
    have hB : ∀ n : ℕ, ∃ B : Set (CanonicalOmega d k),
        MeasurableSet[ℱ₀.rightCont (u n)] B ∧ s =ᵐ[P] B := fun n ↦
      ((ℱ₀.rightCont.measurableSet_ambientNullAugmentation_iff P (u n) s).mp
        (ℱ.rightCont_le_of_lt (hu n) s hs)).2
    choose B hB_meas hB_ae using hB
    let B_lim : Set (CanonicalOmega d k) := ⋂ m : ℕ, ⋃ n ≥ m, B n
    have hs_lim : s =ᵐ[P] B_lim := by
      have hB_iff : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ B n := fun n ↦ by
        filter_upwards [hB_ae n] with ω hω
        simpa only [eq_iff_iff] using hω
      have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ s ↔ ω ∈ B n := ae_all_iff.mpr hB_iff
      filter_upwards [hall] with ω hω
      simp only [B_lim, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      constructor
      · intro h m
        exact ⟨m, le_rfl, (hω m).mp h⟩
      · rintro h
        obtain ⟨n, _, hn⟩ := h 0
        exact (hω n).mpr hn
    have hB_lim_rc : MeasurableSet[ℱ₀.rightCont i] B_lim := by
      rw [ℱ₀.rightCont_eq, MeasurableSpace.measurableSet_iInf]
      intro j
      rw [MeasurableSpace.measurableSet_iInf]
      intro hij
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hij))
      have h_eq : B_lim = ⋂ m ≥ M, ⋃ n ≥ m, B n := by
        ext ω
        simp only [B_lim, Set.mem_iInter, Set.mem_iUnion, exists_prop]
        constructor
        · intro h m _
          exact h m
        · intro h m
          obtain ⟨n, hMn, hn⟩ := h (max m M) (le_max_right m M)
          exact ⟨n, (le_max_left m M).trans hMn, hn⟩
      rw [h_eq]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hm ↦
        MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun hmn ↦ ?_
      exact ℱ₀.rightCont_le_of_lt (hM n (hm.trans hmn)) (B n) (hB_meas n)
    exact (ℱ₀.rightCont.measurableSet_ambientNullAugmentation_iff P i s).mpr
      ⟨hs_amb, B_lim, hB_lim_rc, hs_lim⟩
  have hW_raw : IsFilteredIndepPreBrownian ℱ₀ (canonicalBrownian d k) P := by
    have hmw := isFilteredIndepPreBrownian_multiWiener (Fin d)
    refine ⟨canonicalMeasure_isProbability d k lam, ?_, ?_, ?_⟩
    · intro j
      exact isPreBrownianReal_comp_measurePreserving hmp_W (hmw.2.1 j)
    · intro j t
      have hm_mw : Measurable[(multiWienerFiltration (Fin d) t)] (multiWienerCoord j t) :=
        hmw.2.2.1 j t
      exact (hm_mw.comp (comap_measurable _)).mono (le_sup_of_le_right le_sup_left) le_rfl
    · intro s t hst
      refine ⟨?_, ?_⟩
      · exact iIndepFun_comp_measurePreserving hmp_W (hmw.2.2.2 hst).1 fun j ↦
          ((hmw.2.2.1 j t).mono ((multiWienerFiltration (Fin d)).le t) le_rfl).sub
            ((hmw.2.2.1 j s).mono ((multiWienerFiltration (Fin d)).le s) le_rfl)
      · have h2 := (hmw.2.2.2 hst).2
        have hcomp := indep_triple_prod
          (μ₁ := canonicalInitMeasure)
          (μ₂ := multiWienerMeasure (Fin d))
          (μ₃ := (nnvolume.prod lam).poissonLaw)
          inferInstance inferInstance (isPoissonRandomMeasure_poissonLaw _).isProbabilityMeasure
          (mA₁ := (inferInstance : MeasurableSpace ℝ)) le_rfl
          (mA₂ := MeasurableSpace.comap (fun (w : MultiWienerSpace (Fin d)) (j : Fin d) ↦
            multiWienerCoord j t w - multiWienerCoord j s w) inferInstance)
          (mB₂ := multiWienerFiltration (Fin d) s)
          (Measurable.comap_le (measurable_pi_iff.mpr fun j ↦
            ((hmw.2.2.1 j t).mono ((multiWienerFiltration (Fin d)).le t) le_rfl).sub
              ((hmw.2.2.1 j s).mono ((multiWienerFiltration (Fin d)).le s) le_rfl)))
          ((multiWienerFiltration (Fin d)).le s)
          h2
          (mA₃ := MeasurableSpace.comap (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
            μ.restrict (Set.Ioc 0 s ×ˢ Set.univ)) inferInstance)
          (measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)).comap_le
        dsimp only [P, ℱ₀, canonicalMeasure, canonicalRawFiltration, canonicalBrownian,
          canonicalPoisson]
        simpa only [MeasurableSpace.comap_comp, Function.comp_def] using hcomp
  have hW_cont_pt : ∀ (j : Fin d) (ω : CanonicalOmega d k),
      Continuous (fun t ↦ canonicalBrownian d k j t ω) :=
    fun j ω ↦ continuous_multiWienerCoord j ω.2.1
  have hW_rc : IsFilteredIndepPreBrownian ℱ₀.rightCont (canonicalBrownian d k) P :=
    hW_raw.rightCont fun j s ↦ ae_of_all P fun ω ↦ (hW_cont_pt j ω).continuousWithinAt
  have hW_ℱ : IsFilteredIndepPreBrownian ℱ (canonicalBrownian d k) P :=
    hW_rc.ambientNullAugmentation
  have hN_prm : IsPoissonRandomMeasure P (canonicalPoisson d k) (nnvolume.prod lam) :=
    (isPoissonRandomMeasure_poissonLaw (nnvolume.prod lam)).of_identDistrib
      (measurable_snd.comp measurable_snd)
      ⟨measurable_id.aemeasurable, (measurable_snd.comp measurable_snd).aemeasurable,
        by rw [Measure.map_id]; exact hmp_N.map_eq.symm⟩
  have hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ canonicalPoisson d k ω (Set.Ioc 0 t ×ˢ B)) := by
    intro t B hB
    have heq : (fun ω : CanonicalOmega d k ↦ canonicalPoisson d k ω (Set.Ioc 0 t ×ˢ B)) =
        fun ω ↦ ((canonicalPoisson d k ω).restrict (Set.Ioc 0 t ×ˢ Set.univ))
          (Set.Ioc 0 t ×ˢ B) := by
      ext ω
      rw [Measure.restrict_apply (measurableSet_Ioc.prod hB), Set.prod_inter_prod, Set.inter_self,
        Set.inter_univ]
    rw [heq]
    have hm_raw : Measurable[ℱ₀ t] (fun ω : CanonicalOmega d k ↦
        ((canonicalPoisson d k ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)) (Set.Ioc 0 t ×ˢ B)) :=
      ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp (comap_measurable _)).mono
        (le_sup_of_le_right le_sup_right) le_rfl
    exact hm_raw.mono ((ℱ₀.le_rightCont t).trans (ℱ₀.rightCont.le_ambientNullAugmentation P t))
      le_rfl
  have hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance)
      (ℱ s) P := by
    intro s
    have hraw := indep_canonicalPoisson_Ioi_raw_rightCont (d := d) lam s
    have haug : Indep (MeasurableSpace.comap
        (fun ω ↦ (canonicalPoisson d k ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance)
        (eventuallyMeasurableSpace (ℱ₀.rightCont s) (ae P)) P :=
      Indep.eventuallyMeasurableSpace_right hraw
    have hle : ℱ s ≤ eventuallyMeasurableSpace (ℱ₀.rightCont s) (ae P) := fun t ht ↦
      ((ℱ₀.rightCont.measurableSet_ambientNullAugmentation_iff P s t).mp ht).2
    exact indep_of_indep_of_le_right haug hle
  have hinit_indep : Indep (canonicalInitSigma d k lam)
      (MeasurableSpace.comap (fun ω : CanonicalOmega d k ↦
        (fun j t ↦ canonicalBrownian d k j t ω, canonicalPoisson d k ω)) inferInstance) P := by
    have hprod_ind : Indep (MeasurableSpace.comap (Prod.fst : CanonicalOmega d k → ℝ) inferInstance)
        (MeasurableSpace.comap (Prod.snd : CanonicalOmega d k →
          MultiWienerSpace (Fin d) × Measure (ℝ≥0 × NonZeroEuclidean k)) inferInstance) P := by
      dsimp only [P, canonicalMeasure]
      exact indepFun_prod measurable_id measurable_id
    have hcompl : Indep (canonicalInitSigma d k lam)
        (MeasurableSpace.comap (Prod.snd : CanonicalOmega d k →
          MultiWienerSpace (Fin d) × Measure (ℝ≥0 × NonZeroEuclidean k)) inferInstance) P :=
      indep_of_indep_of_le_left (Indep.eventuallyMeasurableSpace_left hprod_ind) inf_le_right
    let mSnd : MeasurableSpace (CanonicalOmega d k) :=
      MeasurableSpace.comap (Prod.snd : CanonicalOmega d k →
        MultiWienerSpace (Fin d) × Measure (ℝ≥0 × NonZeroEuclidean k)) inferInstance
    have hm_pair : @Measurable (CanonicalOmega d k)
        ((Fin d → ℝ≥0 → ℝ) × Measure (ℝ≥0 × NonZeroEuclidean k)) mSnd inferInstance
        (fun ω : CanonicalOmega d k ↦
          (fun j t ↦ canonicalBrownian d k j t ω, canonicalPoisson d k ω)) := by
      have hm1 : @Measurable (CanonicalOmega d k) (Fin d → ℝ≥0 → ℝ) mSnd inferInstance
          (fun ω j t ↦ canonicalBrownian d k j t ω) := by
        refine (@measurable_pi_iff _ (Fin d) _ mSnd (fun _ ↦ inferInstance) _).mpr fun j ↦
          (@measurable_pi_iff _ ℝ≥0 (fun _ ↦ ℝ) mSnd (fun _ ↦ inferInstance) _).mpr fun t ↦ ?_
        have hmw1 : Measurable (fun w : MultiWienerSpace (Fin d) ↦ multiWienerCoord j t w) :=
          (isFilteredIndepPreBrownian_multiWiener (Fin d)).2.2.1 j t |>.mono
            ((multiWienerFiltration (Fin d)).le t) le_rfl
        have hmw2 : @Measurable (CanonicalOmega d k) (MultiWienerSpace (Fin d)) mSnd _
            (fun ω ↦ ω.2.1) :=
          measurable_fst.comp (comap_measurable _)
        exact hmw1.comp hmw2
      have hm2 : @Measurable (CanonicalOmega d k) (Measure (ℝ≥0 × NonZeroEuclidean k)) mSnd _
          (canonicalPoisson d k) :=
        measurable_snd.comp (comap_measurable (Prod.snd : CanonicalOmega d k →
          MultiWienerSpace (Fin d) × Measure (ℝ≥0 × NonZeroEuclidean k)))
      let : MeasurableSpace (CanonicalOmega d k) := mSnd
      exact hm1.prodMk hm2
    exact indep_of_indep_of_le_right hcompl hm_pair.comap_le
  have hWN_indep : IndepFun (fun ω j t ↦ canonicalBrownian d k j t ω) (canonicalPoisson d k) P := by
    have h23 :
        IndepFun (fun ω : CanonicalOmega d k ↦ ω.2.1)
          (fun ω : CanonicalOmega d k ↦ ω.2.2) P := by
      refine (IndepFun_iff _ _ _).mpr ?_
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      have hinter :
          ((fun ω : CanonicalOmega d k ↦ ω.2.1) ⁻¹' A) ∩
            ((fun ω : CanonicalOmega d k ↦ ω.2.2) ⁻¹' B) =
          Set.univ ×ˢ (A ×ˢ B) := by
        ext ⟨_, w, n⟩; simp
      have hpre₁ : (fun ω : CanonicalOmega d k ↦ ω.2.1) ⁻¹' A =
          Set.univ ×ˢ (A ×ˢ Set.univ) := by
        ext ⟨_, w, n⟩; simp
      have hpre₂ : (fun ω : CanonicalOmega d k ↦ ω.2.2) ⁻¹' B =
          Set.univ ×ˢ (Set.univ ×ˢ B) := by
        ext ⟨_, w, n⟩; simp
      rw [hinter, hpre₁, hpre₂]
      simp [P, canonicalMeasure, Measure.prod_prod]
    have hmW : Measurable (fun w : MultiWienerSpace (Fin d) ↦
        fun j t ↦ multiWienerCoord j t w) := by
      refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun t ↦ ?_
      exact (isFilteredIndepPreBrownian_multiWiener (Fin d)).2.2.1 j t |>.mono
        ((multiWienerFiltration (Fin d)).le t) le_rfl
    exact h23.comp hmW measurable_id
  exact isReflectedMFSDEFrame_iff.mpr ⟨hd, hk, hT, canonicalMeasure_isProbability d k lam, hlam,
    isRichInitSubSigma_canonical d k lam, hinit_le, hrc, hW_ℱ,
    fun j ↦ ae_of_all P (hW_cont_pt j), hN_prm, hN_adapt, hN_indep, hinit_indep, hWN_indep⟩

/-- Public `IsProbabilityMeasure` instance for `canonicalMeasure d k lam`. -/
instance canonicalMeasure_isProbabilityMeasure (d k : ℕ) (lam : Measure (NonZeroEuclidean k))
    [SigmaFinite lam] : IsProbabilityMeasure (canonicalMeasure d k lam) :=
  canonicalMeasure_isProbability d k lam

/-- Definitional expansion of `canonicalMeasure`. -/
theorem canonicalMeasure_def (d k : ℕ) (lam : Measure (NonZeroEuclidean k)) [SigmaFinite lam] :
    canonicalMeasure d k lam = (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      ((multiWienerMeasure (Fin d)).prod (nnvolume.prod lam).poissonLaw) := by
  unfold canonicalMeasure canonicalInitMeasure
  rfl

/-- Definitional expansion of `canonicalBrownian`. -/
theorem canonicalBrownian_def (d k : ℕ) (j : Fin d) (t : ℝ≥0) (ω : CanonicalOmega d k) :
    canonicalBrownian d k j t ω = multiWienerCoord j t ω.2.1 := by
  unfold canonicalBrownian
  rfl

/-- Definitional expansion of `canonicalPoisson`. -/
theorem canonicalPoisson_def (d k : ℕ) (ω : CanonicalOmega d k) :
    canonicalPoisson d k ω = ω.2.2 := by
  unfold canonicalPoisson
  rfl

/-- Preimages under `Prod.fst` of Borel subsets of `ℝ` are measurable in `canonicalInitSigma`. -/
theorem measurableSet_canonicalInitSigma_fst (d k : ℕ) (lam : Measure (NonZeroEuclidean k))
    [SigmaFinite lam] {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet[canonicalInitSigma d k lam] (Prod.fst ⁻¹' s) :=
  ⟨hs.preimage measurable_fst, le_eventuallyMeasurableSpace _ ⟨s, hs, rfl⟩⟩

/-- Measure of `Prod.fst ⁻¹' s` under `canonicalMeasure d k lam`. -/
theorem canonicalMeasure_preimage_fst (d k : ℕ) (lam : Measure (NonZeroEuclidean k))
    [SigmaFinite lam] {s : Set ℝ} (hs : MeasurableSet s) :
    canonicalMeasure d k lam (Prod.fst ⁻¹' s) = volume (s ∩ Set.Ioo (0 : ℝ) 1) := by
  have hpre : (Prod.fst : CanonicalOmega d k → ℝ) ⁻¹' s =
      s ×ˢ (Set.univ : Set (MultiWienerSpace (Fin d) ×
        Measure (ℝ≥0 × NonZeroEuclidean k))) := by
    ext ⟨r, w, n⟩
    simp
  rw [hpre, canonicalMeasure_def, Measure.prod_prod, measure_univ, mul_one,
    Measure.restrict_apply hs]

end CanonicalFrame

/-! ### 3. Joint Non-Vacuity of Section 2 Hypotheses -/

section JointNonVacuity

/-- Joint non-vacuity of all Section 2 standing hypotheses on both the convex Euclidean ball
`Metric.ball 0 1` and the non-convex 2D annulus `annulusSet`. -/
theorem exists_nonempty_standing_hypotheses :
    ∃ (lam : Measure (NonZeroEuclidean 1))
      (_ : SigmaFinite lam)
      (μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2))
      (ρ : NonZeroEuclidean 1 → ℝ) (C c₀ : ℝ),
      IsReflectedMFSDEFrame 2 1 1 (canonicalInitSigma 2 1 lam) (canonicalFiltration 2 1 lam)
        (canonicalMeasure 2 1 lam) (canonicalBrownian 2 1) (canonicalPoisson 2 1) lam ∧
      IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1) ∧
      SatisfiesConvexBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (ballDefiningFn 2 1) ∧
      IsSmoothDefiningDomain annulusSet annulusDefiningFn ∧
      SatisfiesBoundaryCond annulusSet annulusDefiningFn c₀ ∧
      SatisfiesCoeffH1 1 μ σ γ ∧
      SatisfiesCoeffH2 1 C μ σ ∧
      SatisfiesCoeffH3 1 lam ρ γ ∧
      SatisfiesCoeffH4 1 C μ σ γ := by
  let e0_raw : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_ne : e0_raw ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e0_raw] at h0
  let e0 : NonZeroEuclidean 1 := ⟨e0_raw, he0_ne⟩
  let lam : Measure (NonZeroEuclidean 1) := Measure.dirac e0
  have hlam : IsLevyIntensity lam := by
    refine isLevyIntensity_iff.mpr ⟨inferInstance, ?_⟩
    refine Integrable.of_bound
      ((continuous_const.min ((continuous_subtype_val.norm).pow 2)).measurable.aestronglyMeasurable)
      1 (ae_of_all lam fun e ↦ ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x' x ↦ x' + x
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ _ ↦ 1
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x' x e ↦ (min (1 : ℝ) ‖e.1‖) • (x' - x)
  let ρ : NonZeroEuclidean 1 → ℝ := fun e ↦ min (1 : ℝ) ‖e.1‖
  let C : ℝ := 2
  obtain ⟨c₀, hc₀⟩ := satisfiesBoundaryCond_annulus
  refine ⟨lam, inferInstance, μ, σ, γ, ρ, C, c₀, ?_, ?_, ?_, ?_, hc₀, ?_, ?_, ?_, ?_⟩
  · exact isReflectedMFSDEFrame_canonical (T := 1) (by decide) (by decide) (by norm_num) lam hlam
  · exact isSmoothDefiningDomain_ball (by decide) one_pos
  · exact satisfiesConvexBoundaryCond_ball (by decide) one_pos
  · exact isSmoothDefiningDomain_annulus
  · rw [satisfiesCoeffH1_iff]
    refine ⟨?_, ?_, ?_, fun _ _ _ _ ↦
        ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
    · exact (continuous_fst.add continuous_snd).measurable.comp
        (measurable_snd.comp measurable_snd)
    · exact measurable_const
    · have hm_x' : Measurable (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × NonZeroEuclidean 1 ↦
          p.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hm_x : Measurable (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × NonZeroEuclidean 1 ↦
          p.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hm_e : Measurable (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × NonZeroEuclidean 1 ↦
          p.2.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hm_sc : Measurable (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × NonZeroEuclidean 1 ↦
          min (1 : ℝ) ‖p.2.2.2.2.1‖) :=
        ((continuous_const.min continuous_norm).measurable.comp measurable_subtype_coe).comp hm_e
      exact hm_sc.smul (hm_x'.sub hm_x)
  · rw [satisfiesCoeffH2_iff]
    refine ⟨by norm_num [C], fun _ _ _ x₁ x₁' x₂ x₂' ↦ ?_⟩
    have hsub : ‖(x₁' + x₁) - (x₂' + x₂)‖ ≤ ‖x₁' - x₂'‖ + ‖x₁ - x₂‖ := by
      rw [show (x₁' + x₁) - (x₂' + x₂) = (x₁' - x₂') + (x₁ - x₂) by abel]
      exact norm_add_le _ _
    simpa [μ, σ, C] using hsub.trans (by
      have hnon1 : 0 ≤ ‖x₁' - x₂'‖ := norm_nonneg _
      have hnon2 : 0 ≤ ‖x₁ - x₂‖ := norm_nonneg _
      linarith)
  · rw [satisfiesCoeffH3_iff]
    refine ⟨fun e ↦ le_min zero_le_one (norm_nonneg _), ?_,
        fun _ _ _ x₁ x₁' x₂ x₂' e ↦ ?_⟩
    · refine Integrable.of_bound
        (((continuous_const.min continuous_subtype_val.norm).pow 2).measurable.aestronglyMeasurable)
        1 (ae_of_all lam fun e ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (le_min zero_le_one (norm_nonneg _)) (min_le_left _ _)
    · dsimp only [γ, ρ]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (le_min zero_le_one (norm_nonneg _))
      rw [show (x₁' - x₁) - (x₂' - x₂) = (x₁' - x₂') - (x₁ - x₂) by abel]
      exact norm_sub_le _ _
  · rw [satisfiesCoeffH4_iff]
    refine ⟨by norm_num [C], fun _ _ _ x x' e ↦ ⟨?_, ?_⟩⟩
    · have hσ : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
        rw [Matrix.frobenius_norm_def]
        norm_num
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hμ : ‖x' + x‖ ≤ ‖x'‖ + ‖x‖ := norm_add_le _ _
      dsimp only [μ, σ, C]
      linarith [norm_nonneg x, norm_nonneg x']
    · dsimp only [γ, C]
      rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
      have h1 : min (1 : ℝ) ‖e.1‖ ≤ 1 := min_le_left _ _
      have h2 : ‖x' - x‖ ≤ ‖x'‖ + ‖x‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (x' - x), norm_nonneg x, norm_nonneg x', norm_nonneg e.1]

end JointNonVacuity

end Papers.arxiv_2606_18433
