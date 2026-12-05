module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Bychkov, V. V. Ryzhikov, "Singular
   geometric averages for ergodic multiflows", arXiv:2605.12695,
   https://arxiv.org/abs/2605.12695v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Universal Averaging for Ergodic Multiflows (Theorem 1)

Ergodic $L^1$ averaging theory for measure-preserving additive group actions and multidimensional
flows (multiflows) on probability spaces, following I. V. Bychkov and V. V. Ryzhikov,
*Singular geometric averages for ergodic multiflows*, `arXiv:2605.12695v1`:

1. **Ergodicity via invariant observables** (`univ11111.tex`,
   lines 37–38 / 129): metric transitivity (`MeasureTheory.IsErgodicAddAction`) on a probability
   space is equivalent to $\mu$-a.e. constancy of all shift-invariant measurable (or a.e. strongly
   measurable) real observables.
2. **Dilated multiflow averages and universal weights** (lines 42–61 / 133–152): the dilated
   average operator $P_t f(x) = \int_{\mathbb{R}^d} f(T_{t r} x)\,\mathrm{d}\nu(r)$
   (`dilatedMeasureAvg`), universal probability measures on $\mathbb{R}^d$
   (`IsUniversalMeasure`), and universal sequences of probability measures on additive monoids
   (`IsUniversalMeasureSeq`), with sequential and translation APIs.
3. **Theorem 1** (lines 42–47 / 133–137): every probability measure $\nu \ll \mathrm{volume}$ on
   $\mathbb{R}^d$ is universal for ergodic measure-preserving multiflows in $L^1(\mu)$,
   generalizing the Kozlov–Treshchev ergodic theorem.
-/

public section

namespace Papers.arxiv_2605_12695

open Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

universe u v

/-! ### 1. Ergodicity Characterization via Invariant Measurable Observables -/

section ErgodicityCharacterization

variable {G X : Type*} [MeasurableSpace X] {T : G → X → X} {μ : Measure X}

/-- On a probability space with quasi-measure-preserving transformations $T_g$, metric transitivity
is equivalent to every a.e. strongly measurable shift-invariant real observable being $\mu$-a.e.
constant. -/
theorem isErgodicAddAction_iff_ae_const_of_aestronglyMeasurable [IsProbabilityMeasure μ]
    (hmp : ∀ g : G, QuasiMeasurePreserving (T g) μ μ) :
    IsErgodicAddAction T μ ↔ ∀ ⦃f : X → ℝ⦄, AEStronglyMeasurable f μ →
      (∀ g : G, (fun x ↦ f (T g x)) =ᵐ[μ] f) → ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  rw [isErgodicAddAction_iff_isWideSenseErgodicAddAction hmp, isWideSenseErgodicAddAction_def]
  refine ⟨fun hwse f hf hinv ↦ ?_, fun h f hf hinv ↦ h hf.aestronglyMeasurable hinv⟩
  have hh_lp : MemLp (fun x ↦ Real.arctan (f x)) 2 μ :=
    MemLp.of_bound (Real.continuous_arctan.comp_aestronglyMeasurable hf) (Real.pi / 2) <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan (f x)).le, (Real.arctan_lt_pi_div_two (f x)).le⟩
  obtain ⟨c, hc⟩ := hwse hh_lp fun g ↦ (hinv g).mono fun _ hx ↦ congrArg Real.arctan hx
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀⟩ := hc.exists
  exact ⟨f x₀, hc.mono fun _ hx ↦ Real.arctan_injective (hx.trans hx₀.symm)⟩

/-- On a probability space with quasi-measure-preserving transformations $T_g$, metric transitivity
is equivalent to every measurable shift-invariant real observable being $\mu$-a.e. constant. -/
theorem isErgodicAddAction_iff_ae_const_of_measurable [IsProbabilityMeasure μ]
    (hmp : ∀ g : G, QuasiMeasurePreserving (T g) μ μ) :
    IsErgodicAddAction T μ ↔ ∀ ⦃f : X → ℝ⦄, Measurable f →
      (∀ g : G, (fun x ↦ f (T g x)) =ᵐ[μ] f) → ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  rw [isErgodicAddAction_iff_ae_const_of_aestronglyMeasurable hmp]
  refine ⟨fun h f hf hinv ↦ h hf.aestronglyMeasurable hinv, fun h f hf hinv ↦ ?_⟩
  obtain ⟨c, hc⟩ := h hf.stronglyMeasurable_mk.measurable fun g ↦
    ((hmp g).ae_eq_comp hf.ae_eq_mk.symm).trans ((hinv g).trans hf.ae_eq_mk)
  exact ⟨c, hf.ae_eq_mk.trans hc⟩

end ErgodicityCharacterization

/-! ### 2. Dilated Multiflow Averages, Universal Measures, and Universal Sequences -/

section DilatedAverages

/-- Dilated multiflow average $P_t f(x) = \int_{\mathbb{R}^d} f(T_{t r} x)\,\mathrm{d}\nu(r)$ along
a measure $\nu$ on $\mathbb{R}^d$ at scale $t \in \mathbb{R}$. -/
noncomputable def dilatedMeasureAvg {d : ℕ} {X : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (T : EuclideanSpace ℝ (Fin d) → X → X)
    (t : ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ r, f (T (t • r) x) ∂ν

section BasicAPI

variable {d : ℕ} {X : Type*} (ν : Measure (EuclideanSpace ℝ (Fin d)))
  (T : EuclideanSpace ℝ (Fin d) → X → X)

lemma dilatedMeasureAvg_def (t : ℝ) (f : X → ℝ) (x : X) :
    dilatedMeasureAvg ν T t f x = ∫ r, f (T (t • r) x) ∂ν := by rfl

@[simp, grind =] lemma dilatedMeasureAvg_zero_measure (t : ℝ) (f : X → ℝ) (x : X) :
    dilatedMeasureAvg (0 : Measure (EuclideanSpace ℝ (Fin d))) T t f x = 0 := by
  simp [dilatedMeasureAvg]

@[simp, grind =] lemma dilatedMeasureAvg_zero_fun (t : ℝ) (x : X) :
    dilatedMeasureAvg ν T t (0 : X → ℝ) x = 0 := by simp [dilatedMeasureAvg]

@[simp, grind =] lemma dilatedMeasureAvg_smul (t c : ℝ) (f : X → ℝ) (x : X) :
    dilatedMeasureAvg ν T t (c • f) x = c * dilatedMeasureAvg ν T t f x := by
  simp [dilatedMeasureAvg, integral_const_mul]

@[simp, grind =] lemma dilatedMeasureAvg_neg (t : ℝ) (f : X → ℝ) (x : X) :
    dilatedMeasureAvg ν T t (-f) x = -dilatedMeasureAvg ν T t f x := by
  simp [dilatedMeasureAvg, integral_neg]

/-- Dilated multiflow average of a constant function against a probability measure $\nu$. -/
lemma dilatedMeasureAvg_const [IsProbabilityMeasure ν] (t c : ℝ) (x : X) :
    dilatedMeasureAvg ν T t (fun _ ↦ c) x = c := by simp [dilatedMeasureAvg]

@[simp, grind =] lemma dilatedMeasureAvg_one (f : X → ℝ) (x : X) :
    dilatedMeasureAvg ν T 1 f x = addActionMeasureAvg ν T f x := by
  simp [dilatedMeasureAvg, addActionMeasureAvg_def]

end BasicAPI

private def scaleAddHom (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) :=
  AddMonoidHom.mk' (fun r ↦ t • r) (smul_add t)

/-- At scale $t \in \mathbb{R}$, `dilatedMeasureAvg ν T t f` agrees $\mu$-a.e. with
`addActionMeasureAvg` along the pushforward measure `ν.map (fun r ↦ t • r)`. -/
theorem dilatedMeasureAvg_ae_eq_addActionMeasureAvg_map {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {T : EuclideanSpace ℝ (Fin d) → X → X} (hT : IsMeasurePreservingAddAction T μ)
    (t : ℝ) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    dilatedMeasureAvg ν T t f =ᵐ[μ] addActionMeasureAvg (ν.map (fun r ↦ t • r)) T f := by
  let f₀ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hlhs : dilatedMeasureAvg ν T t f =ᵐ[μ] dilatedMeasureAvg ν T t f₀ :=
    addActionMeasureAvg_congr_ae (hT.comp_addMonoidHom (π := scaleAddHom d t)
      (measurable_const_smul t)) hf.ae_eq_mk
  have hmid : dilatedMeasureAvg ν T t f₀ = addActionMeasureAvg (ν.map (fun r ↦ t • r)) T f₀ := by
    ext x; rw [dilatedMeasureAvg_def, addActionMeasureAvg_def,
      integral_map (measurable_const_smul t).aemeasurable (f := fun r ↦ f₀ (T r x))
        (hf₀_meas.comp (hT.measurable_uncurry.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable]
  exact hlhs.trans
    ((EventuallyEq.of_eq hmid).trans (addActionMeasureAvg_congr_ae hT hf.ae_eq_mk.symm))

/-- Integrability of `dilatedMeasureAvg ν T t f` for an integrable observable `f`. -/
theorem integrable_dilatedMeasureAvg {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {T : EuclideanSpace ℝ (Fin d) → X → X} (hT : IsMeasurePreservingAddAction T μ)
    (t : ℝ) {f : X → ℝ} (hf : Integrable f μ) : Integrable (dilatedMeasureAvg ν T t f) μ :=
  integrable_addActionMeasureAvg
    (hT.comp_addMonoidHom (π := scaleAddHom d t) (measurable_const_smul t)) hf

/-- Conversion between `ENNReal.ofReal (∫ |g|)` and `eLpNorm g 1`. -/
theorem ofReal_integral_abs_eq_eLpNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Integrable g μ) : ENNReal.ofReal (∫ x, |g x| ∂μ) = eLpNorm g 1 μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm,
    ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  · exact lintegral_congr fun _ ↦ by simp [Real.eNorm_eq_ofReal_abs]
  · exact hg.aestronglyMeasurable

/-- A Borel probability measure $\nu$ on $\mathbb{R}^d$ is *universal* (at universe `u`) if for
every probability space $(X, \mu)$, every ergodic $\mu$-preserving multiflow $T$ of $\mathbb{R}^d$
on $X$, and every $f \in L^1(\mu)$, the dilated averages $P_t f$ converge to
$\int f\,\mathrm{d}\mu$ in $L^1(\mu)$ as $t \to +\infty$. -/
def IsUniversalMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure ν ∧
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin d) → X → X),
    IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
    ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0)

lemma isUniversalMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsUniversalMeasure.{u} ν = (IsProbabilityMeasure ν ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : EuclideanSpace ℝ (Fin d) → X → X),
        IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ)
            atTop (𝓝 0)) := by rfl

@[simp, grind =] lemma isUniversalMeasure_iff {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUniversalMeasure.{u} ν ↔ IsProbabilityMeasure ν ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : EuclideanSpace ℝ (Fin d) → X → X),
        IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ)
            atTop (𝓝 0) := by rfl

/-- Every universal measure on $\mathbb{R}^d$ is a probability measure. -/
theorem IsUniversalMeasure.isProbabilityMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsUniversalMeasure.{u} ν) :
    IsProbabilityMeasure ν := hν.1

/-- $L^1(\mu)$ convergence of `dilatedMeasureAvg` for a universal measure $\nu$. -/
theorem IsUniversalMeasure.tendsto_l1 {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsUniversalMeasure.{u} ν) {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : EuclideanSpace ℝ (Fin d) → X → X}
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) :=
  hν.2 μ T hT herg f hf

/-- `eLpNorm`-$1$ convergence of `dilatedMeasureAvg` for a universal measure $\nu$. -/
theorem IsUniversalMeasure.tendsto_eLpNorm_one {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsUniversalMeasure.{u} ν) {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : EuclideanSpace ℝ (Fin d) → X → X}
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ) 1 μ)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := hν.1
  have hfun : (fun t : ℝ ↦ eLpNorm (fun x ↦ dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ) 1 μ) =
      fun t : ℝ ↦ ENNReal.ofReal (∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ) :=
    funext fun t ↦ (ofReal_integral_abs_eq_eLpNorm_one
      ((integrable_dilatedMeasureAvg ν hT t hf).sub (integrable_const _))).symm
  simpa [hfun] using ENNReal.tendsto_ofReal (hν.tendsto_l1 hT herg hf)

/-- $L^1(\mu)$ convergence of `dilatedMeasureAvg` for an `ErgodicVAdd` action of $\mathbb{R}^d$. -/
theorem IsUniversalMeasure.tendsto_vadd {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsUniversalMeasure.{u} ν) {X : Type u} [MeasurableSpace X]
    [AddAction (EuclideanSpace ℝ (Fin d)) X] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd (EuclideanSpace ℝ (Fin d)) X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν (fun g y ↦ g +ᵥ y) t f x - ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) :=
  hν.tendsto_l1 (IsMeasurePreservingAddAction.of_vaddInvariantMeasure _ μ)
    ((ergodicVAdd_iff_isErgodicAddAction (EuclideanSpace ℝ (Fin d))).mp inferInstance) hf

/-- Characterization of `IsUniversalMeasure` in terms of `ErgodicVAdd` actions of
$\mathbb{R}^d$. -/
theorem isUniversalMeasure_iff_ergodicVAdd {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUniversalMeasure.{u} ν ↔ IsProbabilityMeasure ν ∧
      ∀ {X : Type u} [MeasurableSpace X] [AddAction (EuclideanSpace ℝ (Fin d)) X]
        [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) X] (μ : Measure X) [IsProbabilityMeasure μ]
        [ErgodicVAdd (EuclideanSpace ℝ (Fin d)) X μ] (f : X → ℝ), Integrable f μ →
        Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν (fun g y ↦ g +ᵥ y) t f x - ∫ y, f y ∂μ| ∂μ)
          atTop (𝓝 0) := by
  refine ⟨fun hν ↦ ⟨hν.1, fun {_} _ _ _ μ _ _ _ hf ↦ hν.tendsto_vadd μ hf⟩,
    fun ⟨hprob, hvadd⟩ ↦ ⟨hprob, fun {X} mX μ hμ T hT herg f hf ↦ ?_⟩⟩
  let instAct : AddAction (EuclideanSpace ℝ (Fin d)) X :=
    { vadd := T, zero_vadd := hT.map_zero, add_vadd := hT.map_add }
  let instMeas : @MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) X instAct.toVAdd _ mX :=
    ⟨hT.measurable_uncurry⟩
  let instInv : @VAddInvariantMeasure (EuclideanSpace ℝ (Fin d)) X instAct.toVAdd mX μ :=
    ⟨fun g _ hs ↦ (hT.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
  let instErg : @ErgodicVAdd (EuclideanSpace ℝ (Fin d)) X instAct.toVAdd mX μ :=
    (@ergodicVAdd_iff_isErgodicAddAction X mX μ (EuclideanSpace ℝ (Fin d)) instAct.toVAdd
      instInv).mpr herg
  exact @hvadd X mX instAct instMeas μ hμ instErg f hf

/-- A sequence of probability measures $(\nu_j)$ on a measurable additive monoid $G$ is a
*universal sequence* (at universe `u`) if for every probability space $(X, \mu)$, every ergodic
$\mu$-preserving action $T$ of $G$ on $X$, and every $f \in L^1(\mu)$, the weighted averages
$P_j f$ converge to $\int f\,\mathrm{d}\mu$ in $L^1(\mu)$ as $j \to \infty$. -/
def IsUniversalMeasureSeq {G : Type v} [AddMonoid G] [MeasurableSpace G]
    (ν : ℕ → Measure G) : Prop :=
  (∀ j : ℕ, IsProbabilityMeasure (ν j)) ∧
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X),
    IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
    ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0)

lemma isUniversalMeasureSeq_def {G : Type v} [AddMonoid G] [MeasurableSpace G]
    (ν : ℕ → Measure G) :
    IsUniversalMeasureSeq.{u, v} ν = ((∀ j : ℕ, IsProbabilityMeasure (ν j)) ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X),
        IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ)
            atTop (𝓝 0)) := by rfl

@[simp, grind =] lemma isUniversalMeasureSeq_iff {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} :
    IsUniversalMeasureSeq.{u, v} ν ↔ (∀ j : ℕ, IsProbabilityMeasure (ν j)) ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X),
        IsMeasurePreservingAddAction T μ → IsErgodicAddAction T μ →
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ)
            atTop (𝓝 0) := by rfl

/-- Every term of a universal measure sequence is a probability measure. -/
theorem IsUniversalMeasureSeq.isProbabilityMeasure {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) (j : ℕ) :
    IsProbabilityMeasure (ν j) := hν.1 j

/-- $L^1(\mu)$ convergence of `addActionMeasureAvg` along a universal measure sequence. -/
theorem IsUniversalMeasureSeq.tendsto_l1 {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : G → X → X}
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) :=
  hν.2 μ T hT herg f hf

/-- `eLpNorm`-$1$ convergence of `addActionMeasureAvg` along a universal measure sequence. -/
theorem IsUniversalMeasureSeq.tendsto_eLpNorm_one {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : G → X → X}
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦ eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ) 1 μ)
      atTop (𝓝 0) := by
  have hfun : (fun j : ℕ ↦ eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ) 1 μ) =
      fun j : ℕ ↦ ENNReal.ofReal (∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ) := by
    ext j; have : IsProbabilityMeasure (ν j) := hν.1 j
    exact (ofReal_integral_abs_eq_eLpNorm_one
      ((integrable_addActionMeasureAvg hT hf).sub (integrable_const _))).symm
  simpa [hfun] using ENNReal.tendsto_ofReal (hν.tendsto_l1 hT herg hf)

/-- $L^1(\mu)$ convergence of `addActionMeasureAvg` for an `ErgodicVAdd` action of $G$. -/
theorem IsUniversalMeasureSeq.tendsto_vadd {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) {X : Type u} [MeasurableSpace X]
    [AddAction G X] [MeasurableVAdd₂ G X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicVAdd G X μ] {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) (fun g y ↦ g +ᵥ y) f x - ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) :=
  hν.tendsto_l1 (IsMeasurePreservingAddAction.of_vaddInvariantMeasure G μ)
    ((ergodicVAdd_iff_isErgodicAddAction G).mp inferInstance) hf

/-- Characterization of `IsUniversalMeasureSeq` in terms of `ErgodicVAdd` actions of $G$. -/
theorem isUniversalMeasureSeq_iff_ergodicVAdd {G : Type v} [AddMonoid G] [MeasurableSpace G]
    {ν : ℕ → Measure G} :
    IsUniversalMeasureSeq.{u, v} ν ↔ (∀ j : ℕ, IsProbabilityMeasure (ν j)) ∧
      ∀ {X : Type u} [MeasurableSpace X] [AddAction G X] [MeasurableVAdd₂ G X]
        (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd G X μ] (f : X → ℝ), Integrable f μ →
        Tendsto
          (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) (fun g y ↦ g +ᵥ y) f x - ∫ y, f y ∂μ| ∂μ)
          atTop (𝓝 0) := by
  refine ⟨fun hν ↦ ⟨hν.1, fun {_} _ _ _ μ _ _ _ hf ↦ hν.tendsto_vadd μ hf⟩,
    fun ⟨hprob, hvadd⟩ ↦ ⟨hprob, fun {X} mX μ hμ T hT herg f hf ↦ ?_⟩⟩
  let instAct : AddAction G X := { vadd := T, zero_vadd := hT.map_zero, add_vadd := hT.map_add }
  let instMeas : @MeasurableVAdd₂ G X instAct.toVAdd _ mX := ⟨hT.measurable_uncurry⟩
  let instInv : @VAddInvariantMeasure G X instAct.toVAdd mX μ :=
    ⟨fun g _ hs ↦ (hT.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
  let instErg : @ErgodicVAdd G X instAct.toVAdd mX μ :=
    (@ergodicVAdd_iff_isErgodicAddAction X mX μ G instAct.toVAdd instInv).mpr herg
  exact @hvadd X mX instAct instMeas μ hμ instErg f hf

/-- Sequential characterization of `IsUniversalMeasure`: $\nu$ is universal iff it is a probability
measure and its rescaled pushforwards along every sequence $t_j \to +\infty$ form a universal
measure sequence. -/
theorem isUniversalMeasure_iff_forall_seq {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUniversalMeasure.{u} ν ↔ IsProbabilityMeasure ν ∧
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        IsUniversalMeasureSeq.{u, 0} (fun j ↦ ν.map (fun r ↦ t j • r)) := by
  refine ⟨fun hν ↦ ⟨hν.1, fun t ht ↦ ?_⟩, fun ⟨hprob, hseq⟩ ↦ ⟨hprob, ?_⟩⟩
  · have : IsProbabilityMeasure ν := hν.1
    refine ⟨fun _ ↦ inferInstance, fun {_} _ μ _ T hT herg f hf ↦ ?_⟩
    have heq : (fun j : ℕ ↦
          ∫ x, |addActionMeasureAvg (ν.map (fun r ↦ t j • r)) T f x - ∫ y, f y ∂μ| ∂μ) =
        fun j : ℕ ↦ ∫ x, |dilatedMeasureAvg ν T (t j) f x - ∫ y, f y ∂μ| ∂μ :=
      funext fun j ↦ integral_congr_ae <|
        (dilatedMeasureAvg_ae_eq_addActionMeasureAvg_map ν hT (t j)
          hf.aestronglyMeasurable).symm.mono fun _ hx ↦ by dsimp only; rw [hx]
    exact heq ▸ (hν.tendsto_l1 hT herg hf).comp ht
  · intro X _ μ _ T hT herg f hf
    rw [tendsto_iff_seq_tendsto]; intro t ht
    have heq : ((fun s : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T s f x - ∫ y, f y ∂μ| ∂μ) ∘ t) =
        fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν.map (fun r ↦ t j • r)) T f x - ∫ y, f y ∂μ| ∂μ :=
      funext fun j ↦ integral_congr_ae <|
        (dilatedMeasureAvg_ae_eq_addActionMeasureAvg_map ν hT (t j)
          hf.aestronglyMeasurable).mono fun _ hx ↦ by dsimp only [comp_apply]; rw [hx]
    exact heq ▸ (hseq t ht).tendsto_l1 hT herg hf

/-- Translating each measure $\nu_j$ by an element $c_j \in G$ on a measurable commutative additive
monoid preserves `IsUniversalMeasureSeq`. -/
theorem IsUniversalMeasureSeq.map_const_add {G : Type v} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd G] {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) (c : ℕ → G) :
    IsUniversalMeasureSeq.{u, v} (fun j ↦ (ν j).map (c j + ·)) := by
  have hprob : ∀ j, IsProbabilityMeasure ((ν j).map (c j + ·)) := fun j ↦
    have : IsProbabilityMeasure (ν j) := hν.1 j; inferInstance
  refine ⟨hprob, fun {X} _ μ _ T hT herg f hf ↦ ?_⟩
  have heq : (fun j : ℕ ↦
        ∫ x, |addActionMeasureAvg ((ν j).map (c j + ·)) T f x - ∫ y, f y ∂μ| ∂μ) =
      fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ := by
    ext j; have : IsProbabilityMeasure (ν j) := hν.1 j
    let f₀ := hf.aestronglyMeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hlhs := addActionMeasureAvg_congr_ae (ν := (ν j).map (c j + ·)) hT
      hf.aestronglyMeasurable.ae_eq_mk
    have hmid : ∀ x : X, addActionMeasureAvg ((ν j).map (c j + ·)) T f₀ x =
        addActionMeasureAvg (ν j) T f₀ (T (c j) x) := fun x ↦ by
      rw [addActionMeasureAvg_def, addActionMeasureAvg_def,
        integral_map (measurable_const_add (c j)).aemeasurable (f := fun g ↦ f₀ (T g x))
          (hf₀_meas.comp (hT.measurable_uncurry.comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun g ↦ by
        dsimp only; rw [add_comm (c j) g, hT.map_add g (c j) x])
    have hrhs := (hT.quasiMeasurePreserving (c j)).ae_eq_comp
      (addActionMeasureAvg_congr_ae (ν := ν j) hT hf.aestronglyMeasurable.ae_eq_mk.symm)
    have hae := hlhs.trans ((EventuallyEq.of_eq (funext hmid)).trans hrhs)
    rw [integral_congr_ae (hae.mono fun _ hx ↦ congrArg (fun v ↦ |v - ∫ y, f y ∂μ|) hx)]
    have hmap := (hT.measurePreserving (c j)).map_eq
    have htr := integral_map (μ := μ) (φ := T (c j)) (hT.measurable_apply (c j)).aemeasurable
      (f := fun z ↦ |addActionMeasureAvg (ν j) T f z - ∫ y, f y ∂μ|)
      (by rw [hmap]; exact ((integrable_addActionMeasureAvg hT hf).sub
        (integrable_const _)).abs.aestronglyMeasurable)
    rw [hmap] at htr; exact htr.symm
  exact heq ▸ hν.tendsto_l1 hT herg hf

/-- Convolving each measure $\nu_j$ on the left with a point mass $\delta_{c_j}$ on a measurable
commutative additive monoid preserves `IsUniversalMeasureSeq`. -/
theorem IsUniversalMeasureSeq.dirac_conv {G : Type v} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {ν : ℕ → Measure G} (hν : IsUniversalMeasureSeq.{u, v} ν) (c : ℕ → G) :
    IsUniversalMeasureSeq.{u, v} (fun j ↦ Measure.dirac (c j) ∗ ν j) := by
  have heq : (fun j ↦ Measure.dirac (c j) ∗ ν j) = fun j ↦ (ν j).map (c j + ·) :=
    funext fun j ↦ (have : IsProbabilityMeasure (ν j) := hν.1 j; Measure.dirac_conv (c j) (ν j))
  exact heq ▸ hν.map_const_add c

private lemma exists_measurable_bdd_l1_approx {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ℝ) (M : ℝ), 0 ≤ M ∧ Measurable g ∧ (∀ x, |g x| ≤ M) ∧ Integrable g μ ∧
      ∫ x, |f x - g x| ∂μ < ε := by
  obtain ⟨g, hg_err, hg_mem⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  have hg_int : Integrable (g : X → ℝ) μ := memLp_one_iff_integrable.mp hg_mem
  refine ⟨g, ∑ y ∈ g.range, |y|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, g.measurable,
    fun x ↦ Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (g.mem_range_self x), hg_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ x, |f x - g x| ∂μ) = eLpNorm (f - ⇑g) 1 μ :=
    ofReal_integral_abs_eq_eLpNorm_one (hf.sub hg_int)
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (h1.trans_lt hg_err)

/-- $L^1$ density reduction for `addActionMeasureAvg`: $L^1$ convergence on all bounded measurable
observables implies $L^1$ convergence on all $f \in L^1(\mu)$. -/
theorem tendsto_l1_avg_of_forall_bdd {G X : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure G} [∀ j, IsProbabilityMeasure (ν j)]
    {T : G → X → X} (hT : IsMeasurePreservingAddAction T μ)
    (hbdd : ∀ (g : X → ℝ) (M : ℝ), 0 ≤ M → Measurable g → (∀ x, |g x| ≤ M) →
      Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0))
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, M, hM0, hg_meas, hg_bdd, hg_int, hfg⟩ :=
    exists_measurable_bdd_l1_approx hf (by positivity : 0 < ε / 3)
  filter_upwards [(Metric.tendsto_nhds.mp (hbdd g M hM0 hg_meas hg_bdd)) (ε / 3) (by positivity)]
    with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hj ⊢
  have hpoint : (fun x ↦ |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ|) ≤ᵐ[μ]
      fun x ↦ (|addActionMeasureAvg (ν j) T (f - g) x| +
        |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ|) + ∫ y, |f y - g y| ∂μ := by
    have hint_diff : |∫ y, g y ∂μ - ∫ y, f y ∂μ| ≤ ∫ y, |f y - g y| ∂μ := by
      rw [abs_sub_comm, ← integral_sub hf hg_int]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - g y)
    filter_upwards [addActionMeasureAvg_sub_ae (ν := ν j) hT hf hg_int] with x hx
    rw [Pi.sub_apply] at hx
    have hsplit : addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ =
        addActionMeasureAvg (ν j) T (f - g) x +
          (addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) + (∫ y, g y ∂μ - ∫ y, f y ∂μ) := by
      linarith
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add le_rfl hint_diff)
  have hint1 : Integrable (fun x ↦ |addActionMeasureAvg (ν j) T (f - g) x|) μ :=
    (integrable_addActionMeasureAvg hT (hf.sub hg_int)).abs
  have hint2 : Integrable (fun x ↦ |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ|) μ :=
    ((integrable_addActionMeasureAvg hT hg_int).sub (integrable_const _)).abs
  have hint12 : Integrable (fun x ↦ |addActionMeasureAvg (ν j) T (f - g) x| +
      |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ|) μ := hint1.add hint2
  calc ∫ x, |addActionMeasureAvg (ν j) T f x - ∫ y, f y ∂μ| ∂μ
      ≤ ∫ x, ((|addActionMeasureAvg (ν j) T (f - g) x| +
          |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ|) + ∫ y, |f y - g y| ∂μ) ∂μ :=
        integral_mono_ae ((integrable_addActionMeasureAvg hT hf).sub (integrable_const _)).abs
          (hint12.add (integrable_const _)) hpoint
    _ = (∫ x, |addActionMeasureAvg (ν j) T (f - g) x| ∂μ +
          ∫ x, |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ| ∂μ) + ∫ y, |f y - g y| ∂μ := by
        rw [integral_add hint12 (integrable_const _), integral_add hint1 hint2, integral_const]
        simp
    _ ≤ (∫ x, |f x - g x| ∂μ +
          ∫ x, |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ| ∂μ) + ∫ y, |f y - g y| ∂μ :=
        add_le_add (add_le_add (integral_abs_addActionMeasureAvg_le hT (hf.sub hg_int)) le_rfl)
          le_rfl
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Every $L^2$ mean averaging sequence of probability measures is a universal measure sequence for
ergodic actions. -/
theorem IsMeanAveragingMeasureSeq.isUniversalMeasureSeq {G : Type v} [AddMonoid G]
    [MeasurableSpace G] {ν : ℕ → Measure G} [∀ j, IsProbabilityMeasure (ν j)]
    (hmean : IsMeanAveragingMeasureSeq.{u, v} ν) : IsUniversalMeasureSeq.{u, v} ν := by
  refine ⟨inferInstance, fun {X} _ μ _ T hT herg f hf ↦ ?_⟩
  refine tendsto_l1_avg_of_forall_bdd hT (fun g M _ hg_meas hg_bdd ↦ ?_) hf
  have hg_lp : MemLp g 2 μ :=
    MemLp.of_bound hg_meas.aestronglyMeasurable M (Eventually.of_forall hg_bdd)
  have hce := herg.condExp_ae_eq_integral (hg_lp.integrable one_le_two)
  have hl2 : Tendsto (fun j : ℕ ↦
      eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) 2 μ) atTop (𝓝 0) := by
    have heq : (fun j : ℕ ↦ eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) 2 μ) =
        fun j : ℕ ↦ eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x -
          μ[g | addActionInvariantSigma T μ] x) 2 μ :=
      funext fun j ↦ eLpNorm_congr_ae (hce.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    exact heq ▸ (isMeanAveragingMeasureSeq_iff.mp hmean).2 μ T hT g hg_lp
  have hl1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2
    (fun _ ↦ _root_.zero_le) fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have hfun : (ENNReal.toReal ∘ fun j : ℕ ↦
        eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) 1 μ) =
      fun j : ℕ ↦ ∫ x, |addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ| ∂μ := by
    ext j
    have hint : Integrable (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) μ :=
      (integrable_addActionMeasureAvg (ν := ν j) hT (hg_lp.integrable one_le_two)).sub
        (integrable_const (∫ y, g y ∂μ))
    change (eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) 1 μ).toReal = _
    rw [← ofReal_integral_abs_eq_eLpNorm_one hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  simpa [hfun] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1

/-- Every asymptotically translation-invariant sequence of probability measures on a measurable
commutative additive group is a universal measure sequence. -/
theorem IsAsymptoticallyAddInvariantMeasureSeq.isUniversalMeasureSeq {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] {ν : ℕ → Measure G} [∀ j, IsProbabilityMeasure (ν j)]
    (hν : IsAsymptoticallyAddInvariantMeasureSeq ν) : IsUniversalMeasureSeq.{u, v} ν :=
  IsMeanAveragingMeasureSeq.isUniversalMeasureSeq
    (hν.isMeanAveragingMeasureSeq (Eventually.of_forall fun _ ↦ inferInstance))

end DilatedAverages

/-! ### 3. Universality of Absolutely Continuous Measures on $\mathbb{R}^d$ (Theorem 1) -/

section Theorem1

private lemma tendsto_integral_abs_sub_translate_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h volume) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ r, |h (r - y) - h r| ∂volume) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨ψ, hsupp, happrox, hcont, hψ_int⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 3)
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ψ
  let L : Set (EuclideanSpace ℝ (Fin d)) := K + Metric.closedBall 0 1
  have hL_comp : IsCompact L := IsCompact.add hsupp (isCompact_closedBall 0 1)
  have hL_meas : MeasurableSet L := hL_comp.isClosed.measurableSet
  set V : ℝ := (volume L).toReal + 1
  have hV_pos : 0 < V := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hcont) ((ε / 3) / V) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (lt_min one_pos hδ_pos)]
    with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy1 : ‖y‖ ≤ 1 := (hy.trans_le (min_le_left 1 δ)).le
  have hyδ : ‖y‖ < δ := hy.trans_le (min_le_right 1 δ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hψ_bound : ∀ r : EuclideanSpace ℝ (Fin d),
      |ψ (r - y) - ψ r| ≤ L.indicator (fun _ ↦ (ε / 3) / V) r := fun r ↦ by
    by_cases hrL : r ∈ L
    · rw [indicator_of_mem hrL]
      exact Real.dist_eq (ψ (r - y)) (ψ r) ▸ (hδ (by simpa [dist_eq_norm] using hyδ)).le
    · rw [indicator_of_notMem hrL]
      have hrK : r ∉ K := fun hrK ↦ hrL ⟨r, hrK, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
      have hryK : r - y ∉ K := fun hryK ↦
        hrL ⟨r - y, hryK, y, by simpa using hy1, sub_add_cancel r y⟩
      rw [image_eq_zero_of_notMem_tsupport hrK, image_eq_zero_of_notMem_tsupport hryK, sub_self,
        abs_zero]
  have hψ_int_le : ∫ r, |ψ (r - y) - ψ r| ∂volume < ε / 3 := by
    calc ∫ r, |ψ (r - y) - ψ r| ∂volume
        ≤ ∫ r, L.indicator (fun _ ↦ (ε / 3) / V) r ∂volume :=
          integral_mono ((hψ_int.comp_sub_right y).sub hψ_int).abs
            ((integrable_indicator_iff hL_meas).mpr
              (integrableOn_const hL_comp.measure_lt_top.ne)) hψ_bound
      _ = (volume L).toReal * ((ε / 3) / V) := by
          rw [integral_indicator hL_meas, setIntegral_const, Measure.real, smul_eq_mul]
      _ < V * ((ε / 3) / V) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 3 := mul_div_cancel₀ _ hV_pos.ne'
  have h1 : ∫ r, |h (r - y) - ψ (r - y)| ∂volume ≤ ε / 3 := by
    rw [integral_sub_right_eq_self (fun z ↦ |h z - ψ z|) y]
    simpa only [Real.norm_eq_abs] using happrox
  have h2 : ∫ r, |ψ r - h r| ∂volume ≤ ε / 3 := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using happrox
  have hint_a : Integrable (fun r ↦ |h (r - y) - ψ (r - y)|) volume :=
    ((hh.sub hψ_int).comp_sub_right y).abs
  have hint_b : Integrable (fun r ↦ |ψ (r - y) - ψ r|) volume :=
    ((hψ_int.comp_sub_right y).sub hψ_int).abs
  have hint_ab : Integrable (fun r ↦ |h (r - y) - ψ (r - y)| + |ψ (r - y) - ψ r|) volume :=
    hint_a.add hint_b
  have hint_c : Integrable (fun r ↦ |ψ r - h r|) volume := (hψ_int.sub hh).abs
  calc ∫ r, |h (r - y) - h r| ∂volume
      ≤ ∫ r, ((|h (r - y) - ψ (r - y)| + |ψ (r - y) - ψ r|) + |ψ r - h r|) ∂volume :=
        integral_mono ((hh.comp_sub_right y).sub hh).abs (hint_ab.add hint_c) fun r ↦ by
          have hsplit : h (r - y) - h r =
              (h (r - y) - ψ (r - y)) + (ψ (r - y) - ψ r) + (ψ r - h r) := by ring
          rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (∫ r, |h (r - y) - ψ (r - y)| ∂volume + ∫ r, |ψ (r - y) - ψ r| ∂volume) +
          ∫ r, |ψ r - h r| ∂volume := by
        rw [integral_add hint_ab hint_c, integral_add hint_a hint_b]
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

private lemma isAsymptoticallyAddInvariantMeasureSeq_map_smul_of_ac {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    IsAsymptoticallyAddInvariantMeasureSeq (fun j ↦ ν.map (fun r ↦ t j • r)) := by
  rw [isAsymptoticallyAddInvariantMeasureSeq_iff]; intro g
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ (ν.rnDeriv volume r).toReal
  have hh_int : Integrable h volume := Measure.integrable_toReal_rnDeriv
  have hy_lim : Tendsto (fun j : ℕ ↦ (t j)⁻¹ • g) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).smul_const g
  refine ⟨fun j ↦ ∫ r, |h (r - (t j)⁻¹ • g) - h r| ∂volume,
    (tendsto_integral_abs_sub_translate_zero hh_int).comp hy_lim, ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0] with j hj u hu_meas hu_bdd
  set y : EuclideanSpace ℝ (Fin d) := (t j)⁻¹ • g
  have h1 : ∫ x, u (x + g) ∂(ν.map (fun r ↦ t j • r)) = ∫ r, h (r - y) * u (t j • r) ∂volume := by
    rw [integral_map (measurable_const_smul (t j)).aemeasurable (f := fun x ↦ u (x + g))
        (hu_meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable,
      ← integral_toReal_rnDeriv_mul hν]
    refine (integral_congr_ae (Eventually.of_forall fun r ↦ ?_)).trans
      (integral_add_right_eq_self (fun z ↦ h (z - y) * u (t j • z)) y)
    dsimp only [y]; rw [add_sub_cancel_right, smul_add, smul_smul, mul_inv_cancel₀ hj.ne', one_smul]
  have h2 : ∫ x, u x ∂(ν.map (fun r ↦ t j • r)) = ∫ r, h r * u (t j • r) ∂volume := by
    rw [integral_map (measurable_const_smul (t j)).aemeasurable hu_meas.aestronglyMeasurable,
      ← integral_toReal_rnDeriv_mul hν]
  have hint1 : Integrable (fun r ↦ h (r - y) * u (t j • r)) volume :=
    (hh_int.comp_sub_right y).abs.mono'
      (((ν.measurable_rnDeriv volume).ennreal_toReal.comp
        (measurable_id.sub measurable_const)).mul
        (hu_meas.comp (measurable_const_smul (t j)))).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu_bdd _))
  have hint2 : Integrable (fun r ↦ h r * u (t j • r)) volume :=
    hh_int.abs.mono'
      ((ν.measurable_rnDeriv volume).ennreal_toReal.mul
        (hu_meas.comp (measurable_const_smul (t j)))).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu_bdd _))
  rw [h1, h2, ← integral_sub hint1 hint2]
  have hnorm_le : |∫ r, (h (r - y) * u (t j • r) - h r * u (t j • r)) ∂volume| ≤
      ∫ r, |h (r - y) * u (t j • r) - h r * u (t j • r)| ∂volume := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun r ↦ h (r - y) * u (t j • r) - h r * u (t j • r))
  exact hnorm_le.trans <| integral_mono (hint1.sub hint2).abs
    ((hh_int.comp_sub_right y).sub hh_int).abs fun r ↦ by
      rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu_bdd _)

/-- **Theorem 1** (`arXiv:2605.12695v1`, lines 42–47 / 133–137): every Borel probability measure
$\nu$ on $\mathbb{R}^d$ that is absolutely continuous with respect to Lebesgue measure is
universal for ergodic measure-preserving multiflows. -/
theorem isUniversalMeasure_of_absolutelyContinuous {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume) :
    IsUniversalMeasure.{u} ν :=
  isUniversalMeasure_iff_forall_seq.mpr
    ⟨inferInstance, fun _ ht ↦
      IsAsymptoticallyAddInvariantMeasureSeq.isUniversalMeasureSeq
        (isAsymptoticallyAddInvariantMeasureSeq_map_smul_of_ac ν hν ht)⟩

/-- **Theorem 1** ($L^1(\mu)$ convergence form): if $\nu$ is a probability measure on $\mathbb{R}^d$
absolutely continuous with respect to Lebesgue measure, then for any ergodic $\mu$-preserving
multiflow $T$ on a probability space $(X, \mu)$ and any $f \in L^1(\mu)$, the dilated averages
$P_t f$ converge to $\int f\,\mathrm{d}\mu$ in $L^1(\mu)$ as $t \to +\infty$. -/
theorem tendsto_dilatedMeasureAvg_l1_of_absolutelyContinuous {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin d) → X → X)
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) :=
  (isUniversalMeasure_of_absolutelyContinuous ν hν).tendsto_l1 hT herg hf

/-- `eLpNorm`-$1$ formulation of Theorem 1 for absolutely continuous probability measures on
$\mathbb{R}^d$. -/
theorem tendsto_dilatedMeasureAvg_eLpNorm_one_of_absolutelyContinuous {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin d) → X → X)
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ dilatedMeasureAvg ν T t f x - ∫ y, f y ∂μ) 1 μ)
      atTop (𝓝 0) :=
  (isUniversalMeasure_of_absolutelyContinuous ν hν).tendsto_eLpNorm_one hT herg hf

/-- `ErgodicVAdd` formulation of Theorem 1 for absolutely continuous probability measures on
$\mathbb{R}^d$. -/
theorem tendsto_dilatedMeasureAvg_vadd_l1_of_absolutelyContinuous {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    {X : Type u} [MeasurableSpace X] [AddAction (EuclideanSpace ℝ (Fin d)) X]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicVAdd (EuclideanSpace ℝ (Fin d)) X μ] (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, |dilatedMeasureAvg ν (fun g y ↦ g +ᵥ y) t f x - ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) :=
  (isUniversalMeasure_of_absolutelyContinuous ν hν).tendsto_vadd μ hf

/-- `ErgodicVAdd` and `eLpNorm`-$1$ formulation of Theorem 1 for absolutely continuous probability
measures on $\mathbb{R}^d$. -/
theorem tendsto_dilatedMeasureAvg_vadd_eLpNorm_one_of_absolutelyContinuous {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    {X : Type u} [MeasurableSpace X] [AddAction (EuclideanSpace ℝ (Fin d)) X]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicVAdd (EuclideanSpace ℝ (Fin d)) X μ] (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun t : ℝ ↦ eLpNorm
      (fun x ↦ dilatedMeasureAvg ν (fun g y ↦ g +ᵥ y) t f x - ∫ y, f y ∂μ) 1 μ) atTop (𝓝 0) :=
  (isUniversalMeasure_of_absolutelyContinuous ν hν).tendsto_eLpNorm_one
    (IsMeasurePreservingAddAction.of_vaddInvariantMeasure _ μ)
    ((ergodicVAdd_iff_isErgodicAddAction (EuclideanSpace ℝ (Fin d))).mp inferInstance) hf

end Theorem1

end Papers.arxiv_2605_12695
