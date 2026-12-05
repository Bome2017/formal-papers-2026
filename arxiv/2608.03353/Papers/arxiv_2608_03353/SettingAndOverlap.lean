module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Markov Chain Setting, Total Variation, and Overlap Criteria

This module formalizes the general measure-theoretic setting and the density-free and
minorant-based convergence machinery for discrete-time Markov chains on an arbitrary measurable
space `(𝓧, 𝓑_𝓧)` with no topological, countability, or standard Borel assumptions.

## Main declarations

* `Papers.arxiv_2608_03353.kernelSignedAction`: linear action of `T ^ n` on finite signed
  measures via their Jordan decompositions.
* `Papers.arxiv_2608_03353.signedSupNorm` and `Papers.arxiv_2608_03353.supTVDist`: eventwise
  supremum norm on signed measures and supremum total variation distance on measures.
* `Papers.arxiv_2608_03353.supTVDist_withDensity_eq_integral_posPart` and
  `Papers.arxiv_2608_03353.supTVDist_withDensity_eq_half_integral_abs`: density formulas for
  total variation distance.
* `Papers.arxiv_2608_03353.HasUniformOverlap`,
  `Papers.arxiv_2608_03353.HasRegularisationAt`, and
  `Papers.arxiv_2608_03353.HasRegularisation`: uniform overlap and regularisation properties.
* `Papers.arxiv_2608_03353.tendsto_supTVDist_of_dominated`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_of_ae_pointwise`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_UR`: density-free convergence and
  uniqueness theorems.
* `Papers.arxiv_2608_03353.supTVDist_le_one_sub_of_le` and
  `Papers.arxiv_2608_03353.exists_pos_setLIntegral_lower_bound`: common-minorant distance bound
  and quantitative positivity.
* `Papers.arxiv_2608_03353.noRateTarget`, `Papers.arxiv_2608_03353.noRateMean`,
  `Papers.arxiv_2608_03353.noRateDensity`, and `Papers.arxiv_2608_03353.noRateKernel`:
  reversible chain on `ℕ+` with strictly positive density and unit worst-case distance at all steps.
* `Papers.arxiv_2608_03353.exists_overlap_of_minorant`: uniform overlap after `N` steps from a
  jointly measurable minorant density.

## Source correspondence

* `\label{def:action}` — `kernelSignedAction` and its linearity, integral, and composition API.
* `\label{def:tv}` — `signedSupNorm`, `supTVDist`, Hahn–Jordan zero-mass identities, and
  `supTVDist_eq_half_tvDist`.
* `\label{lem:tvformulas}` — `supTVDist_withDensity_eq_integral_posPart` and
  `supTVDist_withDensity_eq_half_integral_abs`.
* `\label{lem:contraction}` — `signedSupNorm_kernelSignedAction_le`, `supTVDist_comp_pow_le`, and
  `antitone_supTVDist_comp_pow`.
* `\label{lem:domination}` — `comp_pow_le_smul_ennreal` and `comp_pow_le_smul_of_invariant`.
* `\label{prop:U}` and `\label{prop:R}` — `HasUniformOverlap`, `HasRegularisationAt`, and
  `HasRegularisation`.
* `\label{thm:dominated}` — `tendsto_supTVDist_of_dominated` and
  `tendsto_supTVDist_target_of_dominated`.
* `\label{lem:pointwise}` — `tendsto_supTVDist_of_ae_pointwise` and
  `tendsto_supTVDist_of_forall_pointwise`.
* `\label{thm:abstract}` — `tendsto_supTVDist_and_unique_of_UR`.
* `\label{lem:minorant}` — `supTVDist_le_one_sub_of_le`.
* `\label{lem:positivity}` — `exists_pos_setLIntegral_lower_bound`.
* `\label{ex:norate}` — `noRateTarget`, `noRateMean`, `noRateDensity`, `noRateKernel`, and
  `sSup_supTVDist_noRateKernel_pow`.
* `\label{prop:minorisation}` — `exists_overlap_of_minorant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Action of Markov Kernels on Finite Signed Measures -/

section KernelSignedAction

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The action `T ^ n ∘ h` of the `n`-step Markov kernel `T ^ n` on a finite signed measure `h`,
defined by pushing forward the positive and negative parts of the Jordan decomposition of `h`. -/
noncomputable def kernelSignedAction (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) : SignedMeasure 𝓧 :=
  ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ h.toJordanDecomposition.posPart).toSignedMeasure -
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ h.toJordanDecomposition.negPart).toSignedMeasure

theorem kernelSignedAction_def (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) : kernelSignedAction T n h =
      ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ h.toJordanDecomposition.posPart).toSignedMeasure -
        ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ h.toJordanDecomposition.negPart).toSignedMeasure := rfl

private theorem integrable_kernel_real_apply (κ : Kernel 𝓧 𝓧) [IsMarkovKernel κ]
    (μ : Measure 𝓧) [IsFiniteMeasure μ] {A : Set 𝓧} (hA : MeasurableSet A) :
    Integrable (fun x ↦ (κ x).real A) μ :=
  (integrable_const (1 : ℝ)).mono' ((κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private theorem comp_real_apply_eq_integral (κ : Kernel 𝓧 𝓧) [IsMarkovKernel κ]
    (μ : Measure 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    (κ ∘ₘ μ).real A = ∫ x, (κ x).real A ∂μ := by
  rw [Measure.real, Measure.bind_apply hA κ.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr fun x ↦ (ofReal_measureReal (μ := κ x)).symm)

private theorem pow_add_comp_measure (T : Kernel 𝓧 𝓧) (m n : ℕ) (μ : Measure 𝓧) :
    (T ^ (m + n) : Kernel 𝓧 𝓧) ∘ₘ μ = (T ^ m : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
  rw [pow_add]; exact Measure.comp_assoc.symm

/-- On every measurable event `A`, `(T ^ n ∘ h)(A)` is the integral of `x ↦ (T ^ n)_x(A)` against
the positive part of `h` minus its integral against the negative part of `h`. -/
theorem kernelSignedAction_apply (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    kernelSignedAction T n h A =
      (∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.posPart) -
        ∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.negPart := by
  rw [kernelSignedAction, Measure.toSignedMeasure_sub_apply hA,
    comp_real_apply_eq_integral (T ^ n) _ hA, comp_real_apply_eq_integral (T ^ n) _ hA]

/-- The signed-measure action of `T ^ n` commutes with taking the signed difference of any two
finite nonnegative measures. -/
theorem kernelSignedAction_toSignedMeasure_sub (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kernelSignedAction T n (μ.toSignedMeasure - ν.toSignedMeasure) =
      ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure -
        ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν).toSignedMeasure := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  have hadd_sm : (s.toJordanDecomposition.posPart + ν).toSignedMeasure =
      (μ + s.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp s.toSignedMeasure_toJordanDecomposition
  have hcomp : (T ^ n : Kernel 𝓧 𝓧) ∘ₘ s.toJordanDecomposition.posPart +
      (T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν =
      (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ + (T ^ n : Kernel 𝓧 𝓧) ∘ₘ s.toJordanDecomposition.negPart := by
    simpa only [Measure.comp_add] using
      congrArg ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ·)
        (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hadd_sm)
  have hsm : (((T ^ n : Kernel 𝓧 𝓧) ∘ₘ s.toJordanDecomposition.posPart) +
      ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν)).toSignedMeasure =
      (((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) +
        ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ s.toJordanDecomposition.negPart)).toSignedMeasure := by
    ext A hA
    rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
      Measure.real, Measure.real, hcomp]
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hsm
  exact sub_eq_sub_iff_add_eq_add.mpr hsm

/-- On a finite nonnegative measure coerced to `SignedMeasure`, `kernelSignedAction` agrees with
ordinary kernel-measure composition. -/
@[simp] theorem kernelSignedAction_toSignedMeasure (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    kernelSignedAction T n μ.toSignedMeasure = ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure := by
  have h0 : μ.toSignedMeasure = μ.toSignedMeasure - (0 : Measure 𝓧).toSignedMeasure := by simp
  rw [h0, kernelSignedAction_toSignedMeasure_sub]; simp

@[simp] theorem kernelSignedAction_zero (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ) :
    kernelSignedAction T n 0 = 0 := by
  rw [← Measure.toSignedMeasure_zero, kernelSignedAction_toSignedMeasure]; simp

@[simp] theorem kernelSignedAction_neg (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) : kernelSignedAction T n (-h) = -kernelSignedAction T n h := by
  have hh : -h = h.toJordanDecomposition.negPart.toSignedMeasure -
      h.toJordanDecomposition.posPart.toSignedMeasure := by
    simpa [JordanDecomposition.toSignedMeasure, neg_sub] using
      congrArg Neg.neg h.toSignedMeasure_toJordanDecomposition.symm
  rw [hh, kernelSignedAction_toSignedMeasure_sub, kernelSignedAction, neg_sub]

private theorem comp_add_toSignedMeasure (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ (μ + ν)).toSignedMeasure =
      ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure +
        ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν).toSignedMeasure := by
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, ← Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_apply_measurable hA, Measure.comp_add]

theorem kernelSignedAction_add (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h₁ h₂ : SignedMeasure 𝓧) :
    kernelSignedAction T n (h₁ + h₂) = kernelSignedAction T n h₁ + kernelSignedAction T n h₂ := by
  have hsum : h₁ + h₂ =
      (h₁.toJordanDecomposition.posPart + h₂.toJordanDecomposition.posPart).toSignedMeasure -
        (h₁.toJordanDecomposition.negPart + h₂.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    nth_rw 1 [← h₁.toSignedMeasure_toJordanDecomposition,
      ← h₂.toSignedMeasure_toJordanDecomposition]
    simp only [JordanDecomposition.toSignedMeasure]; abel
  rw [hsum, kernelSignedAction_toSignedMeasure_sub, comp_add_toSignedMeasure,
    comp_add_toSignedMeasure, kernelSignedAction, kernelSignedAction]; abel

theorem kernelSignedAction_sub (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h₁ h₂ : SignedMeasure 𝓧) :
    kernelSignedAction T n (h₁ - h₂) = kernelSignedAction T n h₁ - kernelSignedAction T n h₂ := by
  rw [sub_eq_add_neg, kernelSignedAction_add, kernelSignedAction_neg, ← sub_eq_add_neg]

private theorem comp_nnreal_smul_toSignedMeasure (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (r : ℝ≥0) (μ : Measure 𝓧) [IsFiniteMeasure μ] :
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ (r • μ)).toSignedMeasure =
      (r : ℝ) • ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure := by
  ext A hA
  have hsmul : (T ^ n : Kernel 𝓧 𝓧) ∘ₘ (r • μ) = r • ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) :=
    Measure.comp_smul (r : ℝ≥0∞)
  rw [Measure.toSignedMeasure_apply_measurable hA, hsmul, measureReal_nnreal_smul_apply]
  change (r : ℝ) * ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).real A =
    (r : ℝ) * (((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure A)
  rw [Measure.toSignedMeasure_apply_measurable hA]

private theorem kernelSignedAction_smul_nonneg (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : SignedMeasure 𝓧) :
    kernelSignedAction T n (c • h) = c • kernelSignedAction T n h := by
  lift c to ℝ≥0 using hc
  have hh : (c : ℝ) • h = (c • h.toJordanDecomposition.posPart).toSignedMeasure -
      (c • h.toJordanDecomposition.negPart).toSignedMeasure := by
    ext A hA
    rw [Measure.toSignedMeasure_sub_apply hA, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, ← mul_sub, ← h.apply_eq_posPart_real_sub_negPart_real hA]; rfl
  rw [hh, kernelSignedAction_toSignedMeasure_sub, comp_nnreal_smul_toSignedMeasure,
    comp_nnreal_smul_toSignedMeasure, ← smul_sub, ← kernelSignedAction]

theorem kernelSignedAction_smul (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (c : ℝ) (h : SignedMeasure 𝓧) :
    kernelSignedAction T n (c • h) = c • kernelSignedAction T n h := by
  by_cases hc : 0 ≤ c
  · exact kernelSignedAction_smul_nonneg T n hc h
  · push Not at hc
    rw [show c • h = -((-c) • h) by rw [neg_smul, neg_neg], kernelSignedAction_neg,
      kernelSignedAction_smul_nonneg T n (neg_pos.mpr hc).le, neg_smul, neg_neg]

@[simp] theorem kernelSignedAction_zero_steps (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (h : SignedMeasure 𝓧) : kernelSignedAction T 0 h = h := by
  have hid : ∀ (μ : Measure 𝓧) [IsFiniteMeasure μ],
      ((T ^ 0 : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure = μ.toSignedMeasure := fun μ _ ↦ by
    ext A hA
    rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
      pow_zero, Kernel.one_def, Measure.id_comp]
  rw [kernelSignedAction, hid, hid]; exact h.toSignedMeasure_toJordanDecomposition

/-- Semigroup property `(T ^ m) ∘ ((T ^ n) ∘ h) = (T ^ (m + n)) ∘ h` on signed measures. -/
theorem kernelSignedAction_comp (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (m n : ℕ)
    (h : SignedMeasure 𝓧) :
    kernelSignedAction T m (kernelSignedAction T n h) = kernelSignedAction T (m + n) h := by
  have hpow : ∀ (μ : Measure 𝓧) [IsFiniteMeasure μ],
      ((T ^ m : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)).toSignedMeasure =
        ((T ^ (m + n) : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure := fun μ _ ↦ by
    ext A hA
    rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
      pow_add_comp_measure]
  rw [kernelSignedAction_def T n h, kernelSignedAction_toSignedMeasure_sub, hpow, hpow,
    ← kernelSignedAction]

theorem kernelSignedAction_one_comp (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) :
    kernelSignedAction T 1 (kernelSignedAction T n h) = kernelSignedAction T (n + 1) h := by
  rw [kernelSignedAction_comp, Nat.add_comm 1 n]

/-- A Markov kernel preserves the total signed mass `(T ^ n ∘ h)(𝓧) = h(𝓧)`. -/
@[simp] theorem kernelSignedAction_univ (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (h : SignedMeasure 𝓧) : kernelSignedAction T n h Set.univ = h Set.univ := by
  rw [kernelSignedAction_apply T n h MeasurableSet.univ,
    h.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  simp [Measure.real]

end KernelSignedAction

/-! ### Supremum Total Variation Norm and Distance -/

section TotalVariation

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The supremum norm `sup_{A ∈ 𝓑_𝓧} |h(A)|` of a finite signed measure `h`. -/
noncomputable def signedSupNorm (h : SignedMeasure 𝓧) : ℝ :=
  sSup ((fun A ↦ |h A|) '' {A : Set 𝓧 | MeasurableSet A})

/-- The supremum total variation distance `sup_{A ∈ 𝓑_𝓧} |μ(A) - ν(A)|` between two measures. -/
noncomputable def supTVDist (μ ν : Measure 𝓧) : ℝ :=
  sSup ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set 𝓧 | MeasurableSet A})

theorem signedSupNorm_def (h : SignedMeasure 𝓧) :
    signedSupNorm h = sSup ((fun A ↦ |h A|) '' {A : Set 𝓧 | MeasurableSet A}) := rfl

theorem supTVDist_def (μ ν : Measure 𝓧) :
    supTVDist μ ν = sSup ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set 𝓧 | MeasurableSet A}) := rfl

theorem nonempty_signedSupNorm_image (h : SignedMeasure 𝓧) :
    ((fun A ↦ |h A|) '' {A : Set 𝓧 | MeasurableSet A}).Nonempty :=
  ⟨|h ∅|, ∅, MeasurableSet.empty, rfl⟩

theorem nonempty_supTVDist_image (μ ν : Measure 𝓧) :
    ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set 𝓧 | MeasurableSet A}).Nonempty :=
  ⟨|μ.real ∅ - ν.real ∅|, ∅, MeasurableSet.empty, rfl⟩

private theorem abs_apply_le_max_jordanPart (h : SignedMeasure 𝓧) {A : Set 𝓧}
    (hA : MeasurableSet A) :
    |h A| ≤ max (h.toJordanDecomposition.posPart.real Set.univ)
      (h.toJordanDecomposition.negPart.real Set.univ) := by
  rw [h.apply_eq_posPart_real_sub_negPart_real hA, abs_le]
  have hp_le := measureReal_mono (μ := h.toJordanDecomposition.posPart) (subset_univ A)
  have hn_le := measureReal_mono (μ := h.toJordanDecomposition.negPart) (subset_univ A)
  have hp_nn : 0 ≤ h.toJordanDecomposition.posPart.real A := measureReal_nonneg
  have hn_nn : 0 ≤ h.toJordanDecomposition.negPart.real A := measureReal_nonneg
  have hm1 := le_max_left (h.toJordanDecomposition.posPart.real Set.univ)
    (h.toJordanDecomposition.negPart.real Set.univ)
  have hm2 := le_max_right (h.toJordanDecomposition.posPart.real Set.univ)
    (h.toJordanDecomposition.negPart.real Set.univ)
  constructor <;> linarith

theorem bddAbove_signedSupNorm_image (h : SignedMeasure 𝓧) :
    BddAbove ((fun A ↦ |h A|) '' {A : Set 𝓧 | MeasurableSet A}) :=
  ⟨_, by rintro _ ⟨A, hA, rfl⟩; exact abs_apply_le_max_jordanPart h hA⟩

theorem abs_apply_le_signedSupNorm (h : SignedMeasure 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    |h A| ≤ signedSupNorm h :=
  le_csSup (bddAbove_signedSupNorm_image h) ⟨A, hA, rfl⟩

theorem signedSupNorm_le_iff {h : SignedMeasure 𝓧} {c : ℝ} :
    signedSupNorm h ≤ c ↔ ∀ A : Set 𝓧, MeasurableSet A → |h A| ≤ c := by
  rw [signedSupNorm, csSup_le_iff (bddAbove_signedSupNorm_image h) (nonempty_signedSupNorm_image h)]
  exact ⟨fun H A hA ↦ H |h A| ⟨A, hA, rfl⟩, by rintro H _ ⟨A, hA, rfl⟩; exact H A hA⟩

theorem signedSupNorm_nonneg (h : SignedMeasure 𝓧) : 0 ≤ signedSupNorm h := by
  simpa using abs_apply_le_signedSupNorm h MeasurableSet.empty

@[simp] theorem signedSupNorm_zero : signedSupNorm (0 : SignedMeasure 𝓧) = 0 :=
  le_antisymm (signedSupNorm_le_iff.mpr fun _ _ ↦ by simp) (signedSupNorm_nonneg 0)

@[simp] theorem signedSupNorm_neg (h : SignedMeasure 𝓧) :
    signedSupNorm (-h) = signedSupNorm h := by simp [signedSupNorm]

theorem signedSupNorm_add_le (h₁ h₂ : SignedMeasure 𝓧) :
    signedSupNorm (h₁ + h₂) ≤ signedSupNorm h₁ + signedSupNorm h₂ :=
  signedSupNorm_le_iff.mpr fun A hA ↦ (abs_add_le (h₁ A) (h₂ A)).trans
    (add_le_add (abs_apply_le_signedSupNorm h₁ hA) (abs_apply_le_signedSupNorm h₂ hA))

theorem signedSupNorm_sub_le (h₁ h₂ : SignedMeasure 𝓧) :
    signedSupNorm (h₁ - h₂) ≤ signedSupNorm h₁ + signedSupNorm h₂ := by
  simpa only [sub_eq_add_neg, signedSupNorm_neg] using signedSupNorm_add_le h₁ (-h₂)

theorem signedSupNorm_smul (c : ℝ) (h : SignedMeasure 𝓧) :
    signedSupNorm (c • h) = |c| * signedSupNorm h := by
  apply le_antisymm
  · refine signedSupNorm_le_iff.mpr fun A hA ↦ ?_
    change |c * h A| ≤ |c| * signedSupNorm h
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_signedSupNorm h hA) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, signedSupNorm_le_iff]
      intro A hA; rw [le_div_iff₀' hpos, ← abs_mul]
      simpa using abs_apply_le_signedSupNorm (c • h) hA

/-- Existence of a measurable Hahn set `E` decomposing `h` into its positive and negative parts. -/
theorem exists_hahnSet (h : SignedMeasure 𝓧) :
    ∃ E : Set 𝓧, MeasurableSet E ∧
      (∀ A : Set 𝓧, MeasurableSet A → A ⊆ E → 0 ≤ h A) ∧
      (∀ A : Set 𝓧, MeasurableSet A → A ⊆ Eᶜ → h A ≤ 0) ∧
      h.toJordanDecomposition.posPart = h.toJordanDecomposition.posPart.restrict E ∧
      h.toJordanDecomposition.negPart = h.toJordanDecomposition.negPart.restrict Eᶜ ∧
      h E = h.toJordanDecomposition.posPart.real Set.univ ∧
      h Eᶜ = -h.toJordanDecomposition.negPart.real Set.univ := by
  obtain ⟨S, hS, hposS, hnegSc⟩ := h.toJordanDecomposition.mutuallySingular
  refine ⟨Sᶜ, hS.compl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hAE
    rw [h.apply_eq_posPart_real_sub_negPart_real hA]
    simp [Measure.real, measure_mono_null hAE hnegSc]
  · intro A hA hAEc
    rw [compl_compl] at hAEc
    rw [h.apply_eq_posPart_real_sub_negPart_real hA]
    simp [Measure.real, measure_mono_null hAEc hposS]
  · ext A hA
    rw [Measure.restrict_apply hA, ← measure_inter_add_sdiff A hS.compl, sdiff_compl,
      measure_mono_null Set.inter_subset_right hposS, add_zero]
  · ext A hA
    have h0 : h.toJordanDecomposition.negPart (A \ S) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hnegSc
    rw [compl_compl, Measure.restrict_apply hA, ← measure_inter_add_sdiff A hS, h0, add_zero]
  · rw [h.apply_eq_posPart_real_sub_negPart_real hS.compl]
    simp only [Measure.real, hnegSc, ENNReal.toReal_zero, sub_zero]
    rw [← measure_add_measure_compl hS, hposS, zero_add]
  · rw [compl_compl, h.apply_eq_posPart_real_sub_negPart_real hS]
    simp only [Measure.real, hposS, ENNReal.toReal_zero, zero_sub]
    rw [← measure_add_measure_compl hS, hnegSc, add_zero]

/-- For every finite signed measure `h`, `signedSupNorm h` is the maximum of the total masses of
its positive and negative Jordan parts. -/
theorem signedSupNorm_eq_max_jordanPart (h : SignedMeasure 𝓧) :
    signedSupNorm h = max (h.toJordanDecomposition.posPart.real Set.univ)
      (h.toJordanDecomposition.negPart.real Set.univ) := by
  obtain ⟨E, hE, -, -, -, -, hposE, hnegEc⟩ := exists_hahnSet h
  refine le_antisymm (signedSupNorm_le_iff.mpr fun _ hA ↦ abs_apply_le_max_jordanPart h hA)
    (max_le ?_ ?_)
  · simpa [hposE, abs_of_nonneg measureReal_nonneg] using abs_apply_le_signedSupNorm h hE
  · simpa [hnegEc, abs_of_nonneg measureReal_nonneg] using abs_apply_le_signedSupNorm h hE.compl

/-- If `h(𝓧) = 0`, the total mass of `h⁺` equals `signedSupNorm h`. -/
theorem posPart_real_univ_eq_signedSupNorm {h : SignedMeasure 𝓧} (hh : h Set.univ = 0) :
    h.toJordanDecomposition.posPart.real Set.univ = signedSupNorm h := by
  have h0 := hh
  rw [h.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] at h0
  rw [signedSupNorm_eq_max_jordanPart, show h.toJordanDecomposition.posPart.real Set.univ =
    h.toJordanDecomposition.negPart.real Set.univ by linarith, max_self]

/-- If `h(𝓧) = 0`, the total mass of `h⁻` equals `signedSupNorm h`. -/
theorem negPart_real_univ_eq_signedSupNorm {h : SignedMeasure 𝓧} (hh : h Set.univ = 0) :
    h.toJordanDecomposition.negPart.real Set.univ = signedSupNorm h := by
  have h0 := hh
  rw [h.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] at h0
  rw [signedSupNorm_eq_max_jordanPart, show h.toJordanDecomposition.posPart.real Set.univ =
    h.toJordanDecomposition.negPart.real Set.univ by linarith, max_self]

/-- For a zero-mass signed measure `h(𝓧) = 0`, there is a measurable Hahn set `E` achieving
`h(E) = signedSupNorm h`. -/
theorem exists_hahnSet_of_univ_eq_zero {h : SignedMeasure 𝓧} (hh : h Set.univ = 0) :
    ∃ E : Set 𝓧, MeasurableSet E ∧
      (∀ A : Set 𝓧, MeasurableSet A → A ⊆ E → 0 ≤ h A) ∧
      (∀ A : Set 𝓧, MeasurableSet A → A ⊆ Eᶜ → h A ≤ 0) ∧
      h.toJordanDecomposition.posPart = h.toJordanDecomposition.posPart.restrict E ∧
      h.toJordanDecomposition.negPart = h.toJordanDecomposition.negPart.restrict Eᶜ ∧
      h E = signedSupNorm h := by
  obtain ⟨E, hE, hp, hn, hpr, hnr, hEu, -⟩ := exists_hahnSet h
  exact ⟨E, hE, hp, hn, hpr, hnr, hEu.trans (posPart_real_univ_eq_signedSupNorm hh)⟩

theorem supTVDist_eq_signedSupNorm_sub (μ ν : Measure 𝓧) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    supTVDist μ ν = signedSupNorm (μ.toSignedMeasure - ν.toSignedMeasure) := by
  rw [supTVDist, signedSupNorm]
  exact congrArg sSup (Set.image_congr fun A hA ↦ by rw [Measure.toSignedMeasure_sub_apply hA])

theorem bddAbove_supTVDist_image (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set 𝓧 | MeasurableSet A}) := by
  have heq : ((fun A ↦ |μ.real A - ν.real A|) '' {A : Set 𝓧 | MeasurableSet A}) =
      ((fun A ↦ |(μ.toSignedMeasure - ν.toSignedMeasure) A|) ''
        {A : Set 𝓧 | MeasurableSet A}) :=
    Set.image_congr fun A hA ↦ by rw [Measure.toSignedMeasure_sub_apply hA]
  rw [heq]; exact bddAbove_signedSupNorm_image _

theorem abs_measureReal_sub_le_supTVDist (μ ν : Measure 𝓧) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set 𝓧} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ supTVDist μ ν :=
  le_csSup (bddAbove_supTVDist_image μ ν) ⟨A, hA, rfl⟩

theorem supTVDist_le_iff {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} :
    supTVDist μ ν ≤ c ↔ ∀ A : Set 𝓧, MeasurableSet A → |μ.real A - ν.real A| ≤ c := by
  rw [supTVDist_eq_signedSupNorm_sub, signedSupNorm_le_iff]
  exact forall₂_congr fun A hA ↦ by rw [Measure.toSignedMeasure_sub_apply hA]

theorem supTVDist_nonneg (μ ν : Measure 𝓧) : 0 ≤ supTVDist μ ν :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

@[simp]
theorem supTVDist_self (μ : Measure 𝓧) : supTVDist μ μ = 0 := by
  have himg : ((fun A ↦ |μ.real A - μ.real A|) '' {A : Set 𝓧 | MeasurableSet A}) = {0} := by
    ext x
    simp only [mem_image, Set.mem_ofPred_eq, sub_self, abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨∅, MeasurableSet.empty, hx.symm⟩⟩
  rw [supTVDist, himg, csSup_singleton]

theorem supTVDist_comm (μ ν : Measure 𝓧) : supTVDist μ ν = supTVDist ν μ := by
  simp only [supTVDist, abs_sub_comm]

theorem supTVDist_triangle (μ ν ρ : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] :
    supTVDist μ ρ ≤ supTVDist μ ν + supTVDist ν ρ := by
  rw [supTVDist_eq_signedSupNorm_sub, supTVDist_eq_signedSupNorm_sub,
    supTVDist_eq_signedSupNorm_sub, show μ.toSignedMeasure - ρ.toSignedMeasure =
      (μ.toSignedMeasure - ν.toSignedMeasure) + (ν.toSignedMeasure - ρ.toSignedMeasure) by abel]
  exact signedSupNorm_add_le _ _

theorem supTVDist_le_one (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    supTVDist μ ν ≤ 1 := by
  refine supTVDist_le_iff.mpr fun A _ ↦ abs_le.mpr ?_
  have h1 : 0 ≤ μ.real A := measureReal_nonneg
  have h2 : μ.real A ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ ν.real A := measureReal_nonneg
  have h4 : ν.real A ≤ 1 := measureReal_le_one
  constructor <;> linarith

theorem supTVDist_eq_zero_iff (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    supTVDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ supTVDist_self μ⟩
  ext A hA
  have heq : μ.real A = ν.real A :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (h0 ▸ abs_measureReal_sub_le_supTVDist μ ν hA))
  rwa [measureReal_eq_measureReal_iff] at heq

/-- For finite measures of equal total mass, `supTVDist μ ν = (1 / 2) * tvDist μ ν`. -/
theorem supTVDist_eq_half_tvDist {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ Set.univ = ν Set.univ) :
    supTVDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  have hs0 : s Set.univ = 0 := by
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ, Measure.real, Measure.real, h,
      sub_self]
  rw [supTVDist_eq_signedSupNorm_sub, tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change signedSupNorm s = (1 / 2 : ℝ) * (s.toJordanDecomposition.posPart.real Set.univ +
    s.toJordanDecomposition.negPart.real Set.univ)
  rw [posPart_real_univ_eq_signedSupNorm hs0, negPart_real_univ_eq_signedSupNorm hs0]; ring

end TotalVariation

/-! ### Total Variation Distance in Terms of Densities -/

section DensityFormulas

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- A nonnegative density of unit Lebesgue integral defines a probability measure. -/
theorem isProbabilityMeasure_withDensity {lam : Measure 𝓧} {f : 𝓧 → ℝ≥0∞}
    (hf_int : ∫⁻ x, f x ∂lam = 1) :
    IsProbabilityMeasure (lam.withDensity f) :=
  ⟨by rw [withDensity_apply f MeasurableSet.univ, Measure.restrict_univ, hf_int]⟩

/-- The real difference of two measurable probability densities is Bochner integrable. -/
theorem integrable_toReal_sub_of_lintegral_eq_one {lam : Measure 𝓧} {f g : 𝓧 → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf_int : ∫⁻ x, f x ∂lam = 1) (hg_int : ∫⁻ x, g x ∂lam = 1) :
    Integrable (fun x ↦ (f x).toReal - (g x).toReal) lam :=
  (integrable_toReal_of_lintegral_ne_top hf.aemeasurable (by simp [hf_int])).sub
    (integrable_toReal_of_lintegral_ne_top hg.aemeasurable (by simp [hg_int]))

/-- Total variation distance in terms of the positive part `(f - g)⁺` of the density difference. -/
theorem supTVDist_withDensity_eq_integral_posPart {lam : Measure 𝓧} {f g : 𝓧 → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∀ᵐ x ∂lam, f x < ⊤) (hg_fin : ∀ᵐ x ∂lam, g x < ⊤)
    (hf_int : ∫⁻ x, f x ∂lam = 1) (hg_int : ∫⁻ x, g x ∂lam = 1) :
    supTVDist (lam.withDensity f) (lam.withDensity g) =
      ∫ x, max ((f x).toReal - (g x).toReal) 0 ∂lam := by
  let _ := isProbabilityMeasure_withDensity hf_int
  let _ := isProbabilityMeasure_withDensity hg_int
  set d : 𝓧 → ℝ := fun x ↦ (f x).toReal - (g x).toReal
  have hf_intb : Integrable (fun x ↦ (f x).toReal) lam :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable (by rw [hf_int]; simp)
  have hg_intb : Integrable (fun x ↦ (g x).toReal) lam :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable (by rw [hg_int]; simp)
  have hd_intb : Integrable d lam := hf_intb.sub hg_intb
  have hpos_intb : Integrable (fun x ↦ max (d x) 0) lam := hd_intb.sup (integrable_zero _ _ _)
  have hneg_intb : Integrable (fun x ↦ max (-d x) 0) lam :=
    hd_intb.neg.sup (integrable_zero _ _ _)
  have hdiff : ∀ A : Set 𝓧, MeasurableSet A →
      (lam.withDensity f).real A - (lam.withDensity g).real A = ∫ x in A, d x ∂lam := fun A hA ↦ by
    rw [withDensity_real_apply f hA, withDensity_real_apply g hA,
      ← integral_toReal hf.aemeasurable.restrict (ae_restrict_of_ae hf_fin),
      ← integral_toReal hg.aemeasurable.restrict (ae_restrict_of_ae hg_fin),
      ← integral_sub hf_intb.integrableOn hg_intb.integrableOn]
  have hint_zero : ∫ x, d x ∂lam = 0 := by
    simpa [Measure.real, hf_int, hg_int] using (hdiff Set.univ MeasurableSet.univ).symm
  have hpos_eq_neg : ∫ x, max (-d x) 0 ∂lam = ∫ x, max (d x) 0 ∂lam := by
    have hsub : ∫ x, (max (d x) 0 - max (-d x) 0) ∂lam = ∫ x, d x ∂lam :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rcases le_total 0 (d x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg])
    rw [integral_sub hpos_intb hneg_intb, hint_zero] at hsub; linarith
  have hpos_nn : 0 ≤ ∫ x, max (d x) 0 ∂lam := integral_nonneg fun _ ↦ le_max_right _ _
  set P : Set 𝓧 := {x | 0 ≤ d x}
  have hP : MeasurableSet P := measurableSet_le measurable_const
    (hf.ennreal_toReal.sub hg.ennreal_toReal)
  have hP_eq : ∫ x in P, d x ∂lam = ∫ x, max (d x) 0 ∂lam := by
    rw [← integral_indicator hP]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx, max_eq_left hx]
    · have hx' : ¬ 0 ≤ d x := hx
      rw [indicator_of_notMem hx, max_eq_right (le_of_lt (not_le.mp hx'))]
  refine le_antisymm (supTVDist_le_iff.mpr fun A hA ↦ ?_) ?_
  · rw [hdiff A hA, abs_le]
    refine ⟨neg_le.mp ?_, (setIntegral_mono hd_intb.integrableOn hpos_intb.integrableOn
      fun _ ↦ le_max_left _ _).trans (setIntegral_le_integral hpos_intb
        (Eventually.of_forall fun _ ↦ le_max_right _ _))⟩
    calc
      -(∫ x in A, d x ∂lam) = ∫ x in A, (-d x) ∂lam := (integral_neg _).symm
      _ ≤ ∫ x in A, max (-d x) 0 ∂lam :=
        setIntegral_mono hd_intb.neg.integrableOn hneg_intb.integrableOn fun _ ↦ le_max_left _ _
      _ ≤ ∫ x, max (-d x) 0 ∂lam :=
        setIntegral_le_integral hneg_intb (Eventually.of_forall fun _ ↦ le_max_right _ _)
      _ = ∫ x, max (d x) 0 ∂lam := hpos_eq_neg
  · rw [← abs_of_nonneg hpos_nn, ← hP_eq, ← hdiff P hP]
    exact abs_measureReal_sub_le_supTVDist _ _ hP

/-- Total variation distance as half the `L¹(lam)` distance `(1/2) ∫ |f - g| dλ` of densities. -/
theorem supTVDist_withDensity_eq_half_integral_abs {lam : Measure 𝓧} {f g : 𝓧 → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∀ᵐ x ∂lam, f x < ⊤) (hg_fin : ∀ᵐ x ∂lam, g x < ⊤)
    (hf_int : ∫⁻ x, f x ∂lam = 1) (hg_int : ∫⁻ x, g x ∂lam = 1) :
    supTVDist (lam.withDensity f) (lam.withDensity g) =
      (1 / 2 : ℝ) * ∫ x, |(f x).toReal - (g x).toReal| ∂lam := by
  have h1 := supTVDist_withDensity_eq_integral_posPart hf hg hf_fin hg_fin hf_int hg_int
  have h2 := supTVDist_withDensity_eq_integral_posPart hg hf hg_fin hf_fin hg_int hf_int
  rw [supTVDist_comm] at h2
  have hpos : Integrable (fun x ↦ max ((f x).toReal - (g x).toReal) 0) lam :=
    (integrable_toReal_sub_of_lintegral_eq_one hf hg hf_int hg_int).sup (integrable_zero _ _ _)
  have hneg : Integrable (fun x ↦ max ((g x).toReal - (f x).toReal) 0) lam :=
    (integrable_toReal_sub_of_lintegral_eq_one hg hf hg_int hf_int).sup (integrable_zero _ _ _)
  have habs : (fun x ↦ |(f x).toReal - (g x).toReal|) =
      fun x ↦ max ((f x).toReal - (g x).toReal) 0 + max ((g x).toReal - (f x).toReal) 0 := by
    ext x
    rcases le_total 0 ((f x).toReal - (g x).toReal) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith), zero_add, neg_sub]
  have hint := integral_add hpos hneg
  rw [← habs] at hint
  linarith

end DensityFormulas

/-! ### Contraction and Preservation of Domination -/

section ContractionAndDomination

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Every Markov kernel contracts `signedSupNorm` on zero-mass finite signed measures. -/
theorem signedSupNorm_kernelSignedAction_le (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    {h : SignedMeasure 𝓧} (hh : h Set.univ = 0) :
    signedSupNorm (kernelSignedAction T n h) ≤ signedSupNorm h := by
  refine signedSupNorm_le_iff.mpr fun A hA ↦ ?_
  rw [kernelSignedAction_apply T n h hA, abs_le]
  have hp_nn : 0 ≤ ∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.posPart :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  have hn_nn : 0 ≤ ∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.negPart :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  have hp_le : (∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.posPart) ≤
      signedSupNorm h :=
    (integral_mono (integrable_kernel_real_apply (T ^ n) _ hA) (integrable_const 1)
      fun _ ↦ measureReal_le_one).trans_eq (by simp [posPart_real_univ_eq_signedSupNorm hh])
  have hn_le : (∫ x, ((T ^ n : Kernel 𝓧 𝓧) x).real A ∂h.toJordanDecomposition.negPart) ≤
      signedSupNorm h :=
    (integral_mono (integrable_kernel_real_apply (T ^ n) _ hA) (integrable_const 1)
      fun _ ↦ measureReal_le_one).trans_eq (by simp [negPart_real_univ_eq_signedSupNorm hh])
  constructor <;> linarith

/-- Every Markov kernel contracts `supTVDist` between probability measures. -/
theorem supTVDist_comp_pow_le (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (n : ℕ)
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν) ≤ supTVDist μ ν := by
  have hh : (μ.toSignedMeasure - ν.toSignedMeasure) Set.univ = 0 := by
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  rw [supTVDist_eq_signedSupNorm_sub, ← kernelSignedAction_toSignedMeasure_sub,
    supTVDist_eq_signedSupNorm_sub]
  exact signedSupNorm_kernelSignedAction_le T n hh

/-- Total variation distance along a Markov chain `n ↦ supTVDist ((T ^ n) ∘ₘ μ) ((T ^ n) ∘ₘ ν)`
is non-increasing. -/
theorem antitone_supTVDist_comp_pow (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Antitone fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν) := by
  intro m k hmk
  dsimp only
  rw [← Nat.sub_add_cancel hmk, pow_add_comp_measure, pow_add_comp_measure]
  exact supTVDist_comp_pow_le T (k - m) ((T ^ m : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ m : Kernel 𝓧 𝓧) ∘ₘ ν)

/-- Preservation of domination `μ ≤ c • π` under iterates of a kernel leaving `π` invariant
(`ℝ≥0∞` scalar version). -/
theorem comp_pow_le_smul_ennreal {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} (hπ : T.Invariant π)
    {c : ℝ≥0∞} (hμ : μ ≤ c • π) (n : ℕ) :
    (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ ≤ c • π := by
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  calc
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) A = ∫⁻ x, (T ^ n : Kernel 𝓧 𝓧) x A ∂μ :=
      Measure.bind_apply hA (T ^ n : Kernel 𝓧 𝓧).aemeasurable
    _ ≤ ∫⁻ x, (T ^ n : Kernel 𝓧 𝓧) x A ∂(c • π) := lintegral_mono' hμ le_rfl
    _ = c * ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ π) A := by
      rw [lintegral_smul_measure, smul_eq_mul,
        Measure.bind_apply hA (T ^ n : Kernel 𝓧 𝓧).aemeasurable]
    _ = (c • π) A := by rw [hπ.pow_comp n, smul_apply, smul_eq_mul]

/-- Preservation of domination `μ ≤ ENNReal.ofReal M • π` under iterates of a kernel leaving `π`
invariant. -/
theorem comp_pow_le_smul_of_invariant {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} (hπ : T.Invariant π)
    {M : ℝ} (hμ : μ ≤ ENNReal.ofReal M • π) (n : ℕ) :
    (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ ≤ ENNReal.ofReal M • π :=
  comp_pow_le_smul_ennreal hπ hμ n

end ContractionAndDomination

/-! ### Uniform Overlap and Regularisation Properties -/

section PropertiesUR

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The uniform overlap property: for every domination constant `M ≥ 1` there exist `N ≥ 1` and
`γ ∈ (0, 1]` contracting all pairs of `M • π`-dominated probability laws below `1 - γ`. -/
def HasUniformOverlap (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ N : ℕ, 1 ≤ N ∧ ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
    ∀ μ ν : Measure 𝓧, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ ≤ ENNReal.ofReal M • π → ν ≤ ENNReal.ofReal M • π →
      supTVDist ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ ν) ≤ 1 - γ

theorem hasUniformOverlap_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasUniformOverlap T π = (∀ M : ℝ, 1 ≤ M → ∃ N : ℕ, 1 ≤ N ∧ ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ μ ν : Measure 𝓧, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ ≤ ENNReal.ofReal M • π → ν ≤ ENNReal.ofReal M • π →
        supTVDist ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ ν) ≤ 1 - γ) := rfl

theorem hasUniformOverlap_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasUniformOverlap T π ↔ ∀ M : ℝ, 1 ≤ M → ∃ N : ℕ, 1 ≤ N ∧ ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ μ ν : Measure 𝓧, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ ≤ ENNReal.ofReal M • π → ν ≤ ENNReal.ofReal M • π →
        supTVDist ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ ν) ≤ 1 - γ := Iff.rfl

/-- Regularisation at a given initial measure `μ`: for every `ε ∈ (0, 1)`, some iterate
`(T ^ n₁) ∘ₘ μ` is within `ε` in `supTVDist` of a probability measure dominated by `M • π`. -/
def HasRegularisationAt (T : Kernel 𝓧 𝓧) (π μ : Measure 𝓧) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
    ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) ρ ≤ ε

theorem hasRegularisationAt_def (T : Kernel 𝓧 𝓧) (π μ : Measure 𝓧) :
    HasRegularisationAt T π μ = (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
        ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) ρ ≤ ε) := rfl

theorem hasRegularisationAt_iff {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} :
    HasRegularisationAt T π μ ↔ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
        ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) ρ ≤ ε := Iff.rfl

/-- Pointwise regularisation: for every starting state `x : 𝓧` and accuracy `ε ∈ (0, 1)`, some
iterate `(T ^ n₁) x` lies within `ε` in `supTVDist` of an `M • π`-dominated probability measure. -/
def HasRegularisation (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ x : 𝓧, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∃ ρ : Measure 𝓧,
    IsProbabilityMeasure ρ ∧ ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) x) ρ ≤ ε

theorem hasRegularisation_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasRegularisation T π = (∀ x : 𝓧, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
        ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) x) ρ ≤ ε) := rfl

theorem hasRegularisation_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasRegularisation T π ↔ ∀ x : 𝓧, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₁ : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∃ ρ : Measure 𝓧, IsProbabilityMeasure ρ ∧
        ρ ≤ ENNReal.ofReal M • π ∧ supTVDist ((T ^ n₁ : Kernel 𝓧 𝓧) x) ρ ≤ ε := Iff.rfl

/-- Pointwise regularisation is equivalent to regularisation at every Dirac initial law. -/
theorem hasRegularisation_iff_forall_dirac {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasRegularisation T π ↔ ∀ x : 𝓧, HasRegularisationAt T π (Measure.dirac x) :=
  forall_congr' fun x ↦ forall₃_congr fun _ _ _ ↦ exists_congr fun n₁ ↦ by
    rw [Measure.dirac_bind (T ^ n₁ : Kernel 𝓧 𝓧).measurable x]

end PropertiesUR

/-! ### Density-Free Convergence Criteria under Overlap and Regularisation -/

section AbstractConvergence

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem posPart_toSignedMeasure_sub_le (μ₁ μ₂ : Measure 𝓧) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart ≤ μ₁ := by
  set s := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  obtain ⟨E, hE, -, -, hposr, hnegr, -, -⟩ := exists_hahnSet s
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  have hnegAE : s.toJordanDecomposition.negPart (A ∩ E) = 0 := by
    rw [hnegr, Measure.restrict_apply (hA.inter hE), inter_assoc, inter_compl_self, inter_empty,
      measure_empty]
  have hreal : s.toJordanDecomposition.posPart.real A ≤ μ₁.real A := by
    have hpAE : s.toJordanDecomposition.posPart.real A =
        s.toJordanDecomposition.posPart.real (A ∩ E) := by
      conv_lhs => rw [hposr]
      exact measureReal_restrict_apply hA
    have hsAE : s (A ∩ E) = s.toJordanDecomposition.posPart.real (A ∩ E) := by
      rw [s.apply_eq_posPart_real_sub_negPart_real (hA.inter hE)]
      simp [Measure.real, hnegAE]
    rw [hpAE, ← hsAE, Measure.toSignedMeasure_sub_apply (hA.inter hE)]
    exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono Set.inter_subset_left)
  rw [← ofReal_measureReal (μ := s.toJordanDecomposition.posPart), ← ofReal_measureReal (μ := μ₁)]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem negPart_toSignedMeasure_sub_le (μ₁ μ₂ : Measure 𝓧) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart ≤ μ₂ := by
  rw [← neg_sub μ₂.toSignedMeasure μ₁.toSignedMeasure, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_negPart]
  exact posPart_toSignedMeasure_sub_le μ₂ μ₁

private theorem renormalised_part_prob_and_dom {π τ : Measure 𝓧} {p : Measure 𝓧}
    [IsFiniteMeasure p] {Δ M d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ Δ) (hM_nn : 0 ≤ M)
    (hp_mass : p.real Set.univ = Δ) (hp_le : p ≤ τ) (hτ_dom : τ ≤ ENNReal.ofReal M • π) :
    IsProbabilityMeasure (ENNReal.ofReal Δ⁻¹ • p) ∧
      ENNReal.ofReal Δ⁻¹ • p ≤ ENNReal.ofReal (M / d) • π := by
  have hΔ_pos : 0 < Δ := hd_pos.trans_le hd_le
  refine ⟨⟨?_⟩, ?_⟩
  · rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, hp_mass,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne',
      ENNReal.ofReal_one]
  · have hinv : Δ⁻¹ * M ≤ M / d := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hd_pos hd_le) hM_nn
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    calc
      ENNReal.ofReal Δ⁻¹ * p A ≤ ENNReal.ofReal Δ⁻¹ * (ENNReal.ofReal M * π A) :=
        mul_le_mul' le_rfl ((hp_le A).trans (hτ_dom A))
      _ = ENNReal.ofReal (Δ⁻¹ * M) * π A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΔ_pos.le)]
      _ ≤ ENNReal.ofReal (M / d) * π A := mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) le_rfl

/-- Under `T`-invariance of `π` and uniform overlap, any two `M • π`-dominated probability laws
merge in total variation distance as `n → ∞`. -/
theorem tendsto_supTVDist_of_dominated {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧}
    (hπ : T.Invariant π) (hU : HasUniformOverlap T π) {M : ℝ} (hM : 1 ≤ M)
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≤ ENNReal.ofReal M • π) (hν : ν ≤ ENNReal.ofReal M • π) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν))
      atTop (𝓝 0) := by
  set Δ : ℕ → ℝ := fun n ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν)
  have hΔ_bdd : BddBelow (Set.range Δ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact supTVDist_nonneg _ _⟩
  set d : ℝ := ⨅ n, Δ n
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 d) :=
    tendsto_atTop_ciInf (antitone_supTVDist_comp_pow T μ ν) hΔ_bdd
  have hd_nn : 0 ≤ d := Real.iInf_nonneg fun _ ↦ supTVDist_nonneg _ _
  have hd_le : ∀ n, d ≤ Δ n := fun n ↦ ciInf_le hΔ_bdd n
  have hd_le_one : d ≤ 1 := (hd_le 0).trans (by
    simpa [Δ, pow_zero, Kernel.one_def] using supTVDist_le_one μ ν)
  suffices hd0 : d = 0 by simpa [hd0] using hΔ_tendsto
  by_contra hd_ne
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd_ne)
  obtain ⟨N, -, γ, hγ_pos, hγ_le, hU_M'⟩ :=
    hU (M / d) ((one_le_div hd_pos).mpr (hd_le_one.trans hM))
  set h : ℕ → SignedMeasure 𝓧 := fun n ↦
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure - ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ ν).toSignedMeasure
  have hh_zero : ∀ n, h n Set.univ = 0 := fun n ↦ by
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  have hstep : ∀ n, Δ (N + n) ≤ (1 - γ) * Δ n := fun n ↦ by
    have hΔ_pos : 0 < Δ n := hd_pos.trans_le (hd_le n)
    obtain ⟨hα_prob, hα_dom⟩ := renormalised_part_prob_and_dom hd_pos (hd_le n)
      (zero_le_one.trans hM)
      ((posPart_real_univ_eq_signedSupNorm (hh_zero n)).trans
        (supTVDist_eq_signedSupNorm_sub _ _).symm)
      (posPart_toSignedMeasure_sub_le _ _) (comp_pow_le_smul_of_invariant hπ hμ n)
    obtain ⟨hβ_prob, hβ_dom⟩ := renormalised_part_prob_and_dom hd_pos (hd_le n)
      (zero_le_one.trans hM)
      ((negPart_real_univ_eq_signedSupNorm (hh_zero n)).trans
        (supTVDist_eq_signedSupNorm_sub _ _).symm)
      (negPart_toSignedMeasure_sub_le _ _) (comp_pow_le_smul_of_invariant hπ hν n)
    have hov := hU_M' _ _ hα_prob hβ_prob hα_dom hβ_dom
    let _ := hα_prob; let _ := hβ_prob
    rw [supTVDist_le_iff] at hov
    refine supTVDist_le_iff.mpr fun A hA ↦ ?_
    have hA_bound := hov A hA
    rw [Measure.comp_smul, Measure.comp_smul, measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr hΔ_pos.le),
      ← mul_sub, ← Measure.toSignedMeasure_sub_apply hA, ← kernelSignedAction, abs_mul,
      abs_of_pos (inv_pos.mpr hΔ_pos), inv_mul_le_iff₀ hΔ_pos, mul_comm] at hA_bound
    rwa [pow_add_comp_measure, pow_add_comp_measure, ← Measure.toSignedMeasure_sub_apply hA,
      ← kernelSignedAction_toSignedMeasure_sub]
  have hind : ∀ k : ℕ, Δ (k * N) ≤ (1 - γ) ^ k * Δ 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        Δ ((k + 1) * N) = Δ (N + k * N) := by ring_nf
        _ ≤ (1 - γ) * ((1 - γ) ^ k * Δ 0) :=
          (hstep (k * N)).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hγ_le))
        _ = (1 - γ) ^ (k + 1) * Δ 0 := by ring
  have hgeom : Tendsto (fun k : ℕ ↦ (1 - γ) ^ k * Δ 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hγ_le)
      (sub_lt_self 1 hγ_pos)).mul_const (Δ 0)
  exact not_lt_of_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hgeom
    fun k ↦ (hd_le (k * N)).trans (hind k)) hd_pos

/-- Under `T`-invariance of `π` and uniform overlap, every `M • π`-dominated probability measure
converges in total variation to `π`. -/
theorem tendsto_supTVDist_target_of_dominated {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    {M : ℝ} (hM : 1 ≤ M) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal M • π) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := by
  have hπ_dom : π ≤ ENNReal.ofReal M • π := Measure.le_iff.mpr fun A _ ↦ by
    simpa [smul_apply, smul_eq_mul] using mul_le_mul' (ENNReal.one_le_ofReal.mpr hM) (le_refl (π A))
  simpa only [hπ.pow_comp] using tendsto_supTVDist_of_dominated hπ hU hM μ π hμ hπ_dom

/-- If `supTVDist ((T ^ n) x) π → 0` for every `x` in a measurable set `X'` of `μ`-mass `1`, then
`supTVDist ((T ^ n) ∘ₘ μ) π → 0`. The proof uses a single Hahn set per step and Fatou's lemma,
avoiding any measurability hypothesis on `x ↦ supTVDist ((T ^ n) x) π`. -/
theorem tendsto_supTVDist_of_ae_pointwise {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    {X' : Set 𝓧} (hX' : MeasurableSet X') (hμX' : μ X' = 1)
    (hconv : ∀ x ∈ X', Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := by
  classical
  set Δ : ℕ → ℝ := fun n ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π
  set hn : ℕ → SignedMeasure 𝓧 := fun n ↦
    ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).toSignedMeasure - π.toSignedMeasure
  have hex : ∀ n, ∃ E : Set 𝓧, MeasurableSet E ∧ hn n E = Δ n := fun n ↦ by
    have hz : hn n Set.univ = 0 := by rw [Measure.toSignedMeasure_sub_apply .univ]; simp
    obtain ⟨E, hE, -, -, -, -, hEq⟩ := exists_hahnSet_of_univ_eq_zero hz
    exact ⟨E, hE, hEq.trans (supTVDist_eq_signedSupNorm_sub _ _).symm⟩
  choose E hEm hEh using hex
  set φ : ℕ → 𝓧 → ℝ := fun n x ↦ ((T ^ n : Kernel 𝓧 𝓧) x).real (E n) - π.real (E n)
  set ψ : ℕ → 𝓧 → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (1 - φ n x)
  have hψ_meas : ∀ n, Measurable (ψ n) := fun n ↦
    (measurable_const.sub ((((T ^ n : Kernel 𝓧 𝓧).measurable_coe (hEm n)).ennreal_toReal).sub
      measurable_const)).ennreal_ofReal
  have hψ_lintegral : ∀ n, ∫⁻ x, ψ n x ∂μ = ENNReal.ofReal (1 - Δ n) := fun n ↦ by
    have hφ_int : Integrable (φ n) μ :=
      (integrable_kernel_real_apply (T ^ n) μ (hEm n)).sub (integrable_const _)
    have h1_nn : ∀ x, 0 ≤ 1 - φ n x := fun x ↦ by
      linarith [measureReal_le_one (μ := (T ^ n : Kernel 𝓧 𝓧) x) (s := E n),
        measureReal_nonneg (μ := π) (s := E n),
        show φ n x = ((T ^ n : Kernel 𝓧 𝓧) x).real (E n) - π.real (E n) from rfl]
    have hint_φ : ∫ x, φ n x ∂μ = Δ n := by
      rw [integral_sub (integrable_kernel_real_apply (T ^ n) μ (hEm n)) (integrable_const _),
        ← comp_real_apply_eq_integral (T ^ n) μ (hEm n), integral_const, probReal_univ, one_smul,
        ← Measure.toSignedMeasure_sub_apply (hEm n), hEh n]
    have hlin := (ofReal_integral_eq_lintegral_ofReal
      (f := fun x ↦ 1 - φ n x) ((integrable_const (1 : ℝ)).sub hφ_int)
      (Eventually.of_forall h1_nn)).symm
    rw [integral_sub (integrable_const (1 : ℝ)) hφ_int, hint_φ, integral_const,
      probReal_univ, one_smul] at hlin
    exact hlin
  have hae_liminf : ∀ᵐ x ∂μ, (1 : ℝ≥0∞) ≤ liminf (fun n ↦ ψ n x) atTop := by
    have hX'c : μ X'ᶜ = 0 := (prob_compl_eq_zero_iff hX').mpr hμX'
    have hsub : {x : 𝓧 | ¬ (1 : ℝ≥0∞) ≤ liminf (fun n ↦ ψ n x) atTop} ⊆ X'ᶜ := fun x hx hxX' ↦ by
      apply hx
      have hpt : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (1 - supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub (hconv x hxX'))
      rw [← hpt.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      linarith [(le_abs_self (φ n x)).trans
        (abs_measureReal_sub_le_supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π (hEm n))]
    rw [ae_iff]; exact measure_mono_null hsub hX'c
  have hfatou : (1 : ℝ≥0∞) ≤ liminf (fun n ↦ ENNReal.ofReal (1 - Δ n)) atTop := by
    calc
      (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x, liminf (fun n ↦ ψ n x) atTop ∂μ := lintegral_mono_ae hae_liminf
      _ ≤ liminf (fun n ↦ ∫⁻ x, ψ n x ∂μ) atTop := lintegral_liminf_le hψ_meas
      _ = liminf (fun n ↦ ENNReal.ofReal (1 - Δ n)) atTop := by simp_rw [hψ_lintegral]
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (supTVDist_nonneg _ _), fun ε hε ↦ ?_⟩
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  have hle : liminf (fun n ↦ ENNReal.ofReal (1 - Δ n)) atTop ≤ ENNReal.ofReal (1 - ε) :=
    liminf_le_of_frequently_le' (hfreq.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal (by linarith))
  have hlt : ENNReal.ofReal (1 - ε) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact not_lt_of_ge hfatou (hle.trans_lt hlt)

/-- Pointwise convergence from every state implies convergence from every initial probability
distribution. -/
theorem tendsto_supTVDist_of_forall_pointwise {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  tendsto_supTVDist_of_ae_pointwise μ MeasurableSet.univ measure_univ fun x _ ↦ hconv x

/-- Under `T`-invariance of `π`, uniform overlap, and regularisation, the Markov chain converges
in total variation from every initial probability measure and `π` is the unique invariant
probability measure of `T`. -/
theorem tendsto_supTVDist_and_unique_of_UR {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  have hpt : ∀ x : 𝓧,
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := fun x ↦ by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (supTVDist_nonneg _ _),
      fun ε hε ↦ ?_⟩
    set ε' : ℝ := min (ε / 2) (1 / 2)
    obtain ⟨n₁, M, hM, ρ, hρ_prob, hρ_dom, hρ_dist⟩ :=
      hR x ε' (lt_min (half_pos hε) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
    let _ := hρ_prob
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp
      (tendsto_supTVDist_target_of_dominated hπ hU hM ρ hρ_dom)).2 (ε / 2)
      (half_pos hε)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨n₀ + n₁, fun m hm ↦ ?_⟩
    have hx_eq : (T ^ m : Kernel 𝓧 𝓧) x =
        (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) x) := by
      have hm_eq : m = (m - n₁) + n₁ := (Nat.sub_add_cancel (by omega : n₁ ≤ m)).symm
      calc
        (T ^ m : Kernel 𝓧 𝓧) x = (T ^ m : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x :=
          (Measure.dirac_bind (T ^ m : Kernel 𝓧 𝓧).measurable x).symm
        _ = (T ^ ((m - n₁) + n₁) : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x := by rw [← hm_eq]
        _ = (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x) :=
          pow_add_comp_measure T (m - n₁) n₁ _
        _ = (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) x) := by
          rw [Measure.dirac_bind (T ^ n₁ : Kernel 𝓧 𝓧).measurable x]
    have h1 : supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) ≤ ε' :=
      hx_eq ▸ (supTVDist_comp_pow_le T (m - n₁) ((T ^ n₁ : Kernel 𝓧 𝓧) x) ρ).trans hρ_dist
    have h2 : supTVDist ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) π < ε / 2 := hn₀ (m - n₁) (by omega)
    linarith [supTVDist_triangle ((T ^ m : Kernel 𝓧 𝓧) x) ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) π,
      min_le_left (ε / 2) (1 / 2)]
  have hall : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
    fun μ hμ ↦ @tendsto_supTVDist_of_forall_pointwise _ _ T _ π _ μ hμ hpt
  refine ⟨hall, fun π' hπ'_prob hπ'_inv ↦ ?_⟩
  let _ := hπ'_prob
  have hconv := hall π' hπ'_prob
  simp only [hπ'_inv.pow_comp] at hconv
  exact (supTVDist_eq_zero_iff π' π).mp (tendsto_nhds_unique tendsto_const_nhds hconv)

end AbstractConvergence

/-! ### Minorants and Quantitative Positivity -/

section MinorantsAndPositivity

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem measureReal_le_of_le {μ ν : Measure 𝓧} [IsFiniteMeasure ν] (h : μ ≤ ν)
    (s : Set 𝓧) : μ.real s ≤ ν.real s :=
  ENNReal.toReal_mono (measure_ne_top ν s) (h s)

/-- A common nonnegative minorant `ζ` of two probability measures `α` and `β` bounds their total
variation distance by `1 - ζ(𝓧)`. -/
theorem supTVDist_le_one_sub_of_le {α β ζ : Measure 𝓧} [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hζα : ζ ≤ α) (hζβ : ζ ≤ β) :
    supTVDist α β ≤ 1 - ζ.real Set.univ := by
  let _ : IsFiniteMeasure ζ := ⟨(hζα Set.univ).trans_lt (measure_lt_top α Set.univ)⟩
  refine supTVDist_le_iff.mpr fun A hA ↦ ?_
  have hbound : ∀ (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ζ ≤ μ → ζ ≤ ν → μ.real A - ν.real A ≤ 1 - ζ.real Set.univ := fun μ ν _ _ hμ hν ↦ by
    have hμ_part : μ.real A + μ.real Aᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hA (μ := μ)
    linarith [measureReal_le_of_le hμ Aᶜ, measureReal_le_of_le hν A,
      measureReal_add_measureReal_compl hA (μ := ζ)]
  exact abs_le.mpr ⟨by linarith [hbound β α hζβ hζα], hbound α β hζα hζβ⟩

/-- **Quantitative positivity**: if a jointly measurable nonnegative function `s` vanishes on at
most `δ / 4` of `Y` in `π`-measure for every `y ∈ Y'` and `π(Y'ᶜ) ≤ δ / 4`, then there exist
`η ∈ (0, 1]` and a measurable set `G` with `π(G) ≥ 1 / 2` such that `∫⁻ x in L, s x y ∂π ≥ η δ / 2`
for every `y ∈ G` and every measurable subset `L ⊆ Y` with `π(L) ≥ δ`. -/
theorem exists_pos_setLIntegral_lower_bound {π : Measure 𝓧} [IsProbabilityMeasure π]
    {Y Y' : Set 𝓧} (hY : MeasurableSet Y) (hY' : MeasurableSet Y')
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hY'c : π.real Y'ᶜ ≤ δ / 4)
    {s : 𝓧 → 𝓧 → ℝ≥0} (hs : Measurable (Function.uncurry s))
    (hzero : ∀ y ∈ Y', π.real {x ∈ Y | s x y = 0} ≤ δ / 4) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ G : Set 𝓧, MeasurableSet G ∧ (1 / 2 : ℝ) ≤ π.real G ∧
      ∀ y ∈ G, ∀ L : Set 𝓧, MeasurableSet L → L ⊆ Y → δ ≤ π.real L →
        ENNReal.ofReal (η * δ / 2) ≤ ∫⁻ x in L, (s x y : ℝ≥0∞) ∂π := by
  set Φ : ℝ → 𝓧 → ℝ := fun η y ↦ π.real {x ∈ Y | (s x y : ℝ) < η}
  have hs_real : Measurable fun p : 𝓧 × 𝓧 ↦ (s p.1 p.2 : ℝ) := hs.coe_nnreal_real
  have hΦ_meas : ∀ η : ℝ, Measurable (Φ η) := fun η ↦
    (measurable_measure_prodMk_right (μ := π)
      ((hY.preimage measurable_fst).inter (measurableSet_lt hs_real measurable_const))
      ).ennreal_toReal
  set A : 𝓧 → ℕ → Set 𝓧 := fun y n ↦ {x ∈ Y | (s x y : ℝ) < 1 / ((n : ℝ) + 1)}
  have hA_meas : ∀ y n, MeasurableSet (A y n) := fun y n ↦
    hY.inter (measurableSet_lt (hs_real.comp (measurable_id.prodMk measurable_const))
      measurable_const)
  have hA_anti : ∀ y, Antitone (A y) := fun y m n hmn _ hx ↦
    ⟨hx.1, hx.2.trans_le (one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hA_inter : ∀ y, (⋂ n : ℕ, A y n) = {x ∈ Y | s x y = 0} := fun y ↦ by
    ext x
    simp only [mem_iInter, A, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨(hx 0).1, ?_⟩, fun ⟨hxY, hx0⟩ n ↦ ⟨hxY, ?_⟩⟩
    · ext; change (s x y : ℝ) = 0
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact not_lt_of_ge (hx n).2.le hn
    · rw [hx0, NNReal.coe_zero]; exact one_div_pos.mpr (Nat.cast_add_one_pos n)
  set Gseq : ℕ → Set 𝓧 := fun n ↦ {y ∈ Y' | Φ (1 / ((n : ℝ) + 1)) y ≤ δ / 2}
  have hGseq_meas : ∀ n, MeasurableSet (Gseq n) := fun n ↦
    hY'.inter (measurableSet_le (hΦ_meas _) measurable_const)
  have hGseq_mono : Monotone Gseq := fun m n hmn y hy ↦
    ⟨hy.1, (measureReal_mono (hA_anti y hmn)).trans hy.2⟩
  have hGseq_union : (⋃ n : ℕ, Gseq n) = Y' := by
    ext y
    simp only [mem_iUnion, Gseq, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
    have htend : Tendsto (fun n ↦ π.real (A y n)) atTop (𝓝 (π.real {x ∈ Y | s x y = 0})) := by
      rw [← hA_inter y]
      exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hA_meas y n).nullMeasurableSet) (hA_anti y)
          ⟨0, measure_ne_top π _⟩)
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (δ / 2) (by linarith [hzero y hy])).exists
    exact ⟨n, hy, hn.le⟩
  have hY'_gt : (1 / 2 : ℝ) < π.real Y' := by
    have hpart : π.real Y' + π.real Y'ᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hY' (μ := π)
    linarith
  have hGseq_tendsto : Tendsto (fun n ↦ π.real (Gseq n)) atTop (𝓝 (π.real Y')) := by
    rw [← hGseq_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp
      (tendsto_measure_iUnion_atTop hGseq_mono)
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp hGseq_tendsto).1 (1 / 2) hY'_gt).exists
  set η : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hη_pos : 0 < η := one_div_pos.mpr (Nat.cast_add_one_pos n₀)
  have hη_le : η ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
    (Nat.cast_add_one_pos n₀).le
  refine ⟨η, hη_pos, hη_le, Gseq n₀, hGseq_meas n₀, hn₀.le, fun y hy L hL hLY hLδ ↦ ?_⟩
  set Ey : Set 𝓧 := {x : 𝓧 | η ≤ (s x y : ℝ)}
  have hEy : MeasurableSet Ey :=
    measurableSet_le measurable_const (hs_real.comp (measurable_id.prodMk measurable_const))
  have hsub_A : L \ Ey ⊆ A y n₀ := fun _ hx ↦ ⟨hLY hx.1, not_le.mp hx.2⟩
  have hdiff_le : π.real (L \ Ey) ≤ δ / 2 := (measureReal_mono hsub_A).trans hy.2
  have hL_part : π.real (L ∩ Ey) + π.real (L \ Ey) = π.real L :=
    measureReal_inter_add_sdiff hEy
  calc
    ENNReal.ofReal (η * δ / 2) = ENNReal.ofReal η * ENNReal.ofReal (δ / 2) := by
      rw [mul_div_assoc, ENNReal.ofReal_mul hη_pos.le]
    _ ≤ ENNReal.ofReal η * π (L ∩ Ey) := by
      rw [← ofReal_measureReal (μ := π) (s := L ∩ Ey)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ∫⁻ _ in L ∩ Ey, ENNReal.ofReal η ∂π := (setLIntegral_const (L ∩ Ey) _).symm
    _ ≤ ∫⁻ x in L ∩ Ey, (s x y : ℝ≥0∞) ∂π := setLIntegral_mono' (hL.inter hEy) fun x hx ↦
      (ENNReal.ofReal_le_ofReal hx.2).trans_eq ENNReal.ofReal_coe_nnreal
    _ ≤ ∫⁻ x in L, (s x y : ℝ≥0∞) ∂π := lintegral_mono_set Set.inter_subset_left

end MinorantsAndPositivity

/-! ### Reversible Positive-Density Chain on `ℕ+` with No Uniform Rate -/

section NoRateExample

/-- Discrete measurable space structure on `ℕ+` (the power set `⊤`). -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every subset of `ℕ+` is measurable under `instMeasurableSpacePNat`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ :=
  ⟨fun _ ↦ trivial⟩

/-- The geometric target probability measure `π({i}) = 2^{-i}` on `ℕ+`. -/
noncomputable def noRateTarget : Measure ℕ+ :=
  Measure.sum fun i : ℕ+ ↦ ((2 : ℝ≥0∞) ^ (i : ℕ))⁻¹ • Measure.dirac i

theorem noRateTarget_def :
    noRateTarget = Measure.sum fun i : ℕ+ ↦ ((2 : ℝ≥0∞) ^ (i : ℕ))⁻¹ • Measure.dirac i := rfl

@[simp] theorem noRateTarget_singleton (i : ℕ+) :
    noRateTarget {i} = ((2 : ℝ≥0∞) ^ (i : ℕ))⁻¹ := Measure.sum_smul_dirac_singleton

@[simp] theorem noRateTarget_real_singleton (i : ℕ+) :
    noRateTarget.real {i} = (2 : ℝ) ^ (-(i : ℤ)) := by
  rw [Measure.real, noRateTarget_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, zpow_neg, zpow_natCast]

instance instIsProbabilityMeasureNoRateTarget : IsProbabilityMeasure noRateTarget := by
  refine ⟨?_⟩
  rw [noRateTarget, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← Equiv.pnatEquivNat.symm.tsum_eq]
  have hterm : (fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ (Equiv.pnatEquivNat.symm k : ℕ))⁻¹) =
      fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    ext k; simp [Equiv.pnatEquivNat, pow_succ', ENNReal.mul_inv, ENNReal.inv_pow]
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- The mean `m = ∑_{i ∈ ℕ+} (1 / i) 2^{-i}` of `b(i) = 1 / i` under `noRateTarget`. -/
noncomputable def noRateMean : ℝ := ∑' i : ℕ+, (1 / (i : ℝ)) * (2 : ℝ) ^ (-(i : ℤ))

theorem noRateMean_def : noRateMean = ∑' i : ℕ+, (1 / (i : ℝ)) * (2 : ℝ) ^ (-(i : ℤ)) := rfl

private theorem hasSum_noRateMean :
    HasSum (fun i : ℕ+ ↦ (1 / (i : ℝ)) * (2 : ℝ) ^ (-(i : ℤ))) (Real.log 2) := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  rw [show -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]] at hlog
  refine hlog.congr_fun fun n ↦ ?_
  change (1 / ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ))) =
    (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1)
  rw [zpow_neg, zpow_natCast, one_div_pow]; push_cast; ring

/-- The series `noRateMean` evaluates to `ln 2`. -/
theorem noRateMean_eq_log_two : noRateMean = Real.log 2 := hasSum_noRateMean.tsum_eq

theorem noRateMean_pos : 0 < noRateMean := noRateMean_eq_log_two ▸ Real.log_pos one_lt_two

theorem noRateMean_lt_one : noRateMean < 1 := by
  rw [noRateMean_eq_log_two, Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

theorem noRateMean_pos_and_lt_one : 0 < noRateMean ∧ noRateMean < 1 :=
  ⟨noRateMean_pos, noRateMean_lt_one⟩

/-- The everywhere strictly positive symmetric transition density `t(j | i)` on `ℕ+` with respect
to `noRateTarget`. -/
noncomputable def noRateDensity (i j : ℕ+) : ℝ≥0 :=
  Real.toNNReal ((1 / (i : ℝ)) * (1 / (j : ℝ)) +
    if i = j then (1 - (1 / (i : ℝ)) * noRateMean) * (2 : ℝ) ^ (i : ℕ) else 0)

theorem noRateDensity_def (i j : ℕ+) :
    noRateDensity i j = Real.toNNReal ((1 / (i : ℝ)) * (1 / (j : ℝ)) +
      if i = j then (1 - (1 / (i : ℝ)) * noRateMean) * (2 : ℝ) ^ (i : ℕ) else 0) := rfl

private theorem one_sub_inv_mul_noRateMean_pos (i : ℕ+) :
    0 < 1 - (1 / (i : ℝ)) * noRateMean := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast i.pos
  have hinv_le : 1 / (i : ℝ) ≤ 1 := div_le_one_of_le₀ hi1 (by positivity)
  nlinarith [noRateMean_pos, noRateMean_lt_one]

private theorem coe_noRateDensity (i j : ℕ+) :
    (noRateDensity i j : ℝ) = (1 / (i : ℝ)) * (1 / (j : ℝ)) +
      if i = j then (1 - (1 / (i : ℝ)) * noRateMean) * (2 : ℝ) ^ (i : ℕ) else 0 := by
  rw [noRateDensity, Real.coe_toNNReal]
  refine add_nonneg (by positivity) ?_
  split_ifs
  · exact mul_nonneg (one_sub_inv_mul_noRateMean_pos i).le (by positivity)
  · exact le_rfl

/-- Every entry of `noRateDensity` is strictly positive. -/
theorem noRateDensity_pos (i j : ℕ+) : 0 < noRateDensity i j := by
  rw [← NNReal.coe_pos, coe_noRateDensity]
  refine add_pos_of_pos_of_nonneg (by positivity) ?_
  split_ifs
  · exact mul_nonneg (one_sub_inv_mul_noRateMean_pos i).le (by positivity)
  · exact le_rfl

private theorem noRateDensity_symm (i j : ℕ+) : noRateDensity i j = noRateDensity j i := by
  ext; rw [coe_noRateDensity, coe_noRateDensity, mul_comm (1 / (i : ℝ)) (1 / (j : ℝ))]; congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The Markov kernel on `ℕ+` with transition density `noRateDensity` with respect to
`noRateTarget`. -/
noncomputable def noRateKernel : Kernel ℕ+ ℕ+ where
  toFun i := noRateTarget.withDensity fun j ↦ (noRateDensity i j : ℝ≥0∞)
  measurable' := Measurable.of_discrete

theorem noRateKernel_def (i : ℕ+) :
    noRateKernel i = noRateTarget.withDensity fun j ↦ (noRateDensity i j : ℝ≥0∞) := rfl

/-- Transition probabilities of `noRateKernel` are given by integrating `noRateDensity` against
`noRateTarget`. -/
theorem noRateKernel_apply_eq_setLIntegral (i : ℕ+) {A : Set ℕ+} (hA : MeasurableSet A) :
    noRateKernel i A = ∫⁻ j in A, (noRateDensity i j : ℝ≥0∞) ∂noRateTarget :=
  withDensity_apply _ hA

instance instIsMarkovKernelNoRateKernel : IsMarkovKernel noRateKernel := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  rw [noRateKernel_apply_eq_setLIntegral i MeasurableSet.univ, Measure.restrict_univ,
    noRateTarget, lintegral_sum_measure]
  have hterm : ∀ j : ℕ+,
      (∫⁻ k, (noRateDensity i k : ℝ≥0∞) ∂(((2 : ℝ≥0∞) ^ (j : ℕ))⁻¹ • Measure.dirac j)) =
        ENNReal.ofReal ((1 / (i : ℝ)) * ((1 / (j : ℝ)) * (2 : ℝ) ^ (-(j : ℤ))) +
          if i = j then 1 - (1 / (i : ℝ)) * noRateMean else 0) := fun j ↦ by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← ENNReal.ofReal_coe_nnreal]
    have hpow : ((2 : ℝ≥0∞) ^ (j : ℕ))⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) := by
      rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hpow, ← ENNReal.ofReal_mul (by positivity), coe_noRateDensity]
    congr 1
    split_ifs with hij
    · subst hij
      rw [zpow_neg, zpow_natCast]
      have h2ne : (2 : ℝ) ^ (i : ℕ) ≠ 0 := by positivity
      field_simp [h2ne]
    · ring
  simp_rw [hterm]
  have hsum : HasSum (fun j : ℕ+ ↦ (1 / (i : ℝ)) * ((1 / (j : ℝ)) * (2 : ℝ) ^ (-(j : ℤ))) +
      if i = j then 1 - (1 / (i : ℝ)) * noRateMean else 0) 1 := by
    have h1 := hasSum_noRateMean.mul_left (1 / (i : ℝ))
    rw [← noRateMean_eq_log_two] at h1
    have h2 : HasSum (fun j : ℕ+ ↦ if i = j then 1 - (1 / (i : ℝ)) * noRateMean else 0)
        (1 - (1 / (i : ℝ)) * noRateMean) := by
      refine (hasSum_ite_eq i (1 - (1 / (i : ℝ)) * noRateMean)).congr_fun fun j ↦ ?_
      simp [eq_comm]
    convert h1.add h2 using 1; ring
  have hnn : ∀ j : ℕ+, 0 ≤ (1 / (i : ℝ)) * ((1 / (j : ℝ)) * (2 : ℝ) ^ (-(j : ℤ))) +
      if i = j then 1 - (1 / (i : ℝ)) * noRateMean else 0 := fun j ↦ by
    refine add_nonneg (by positivity) ?_
    split_ifs
    · exact (one_sub_inv_mul_noRateMean_pos i).le
    · exact le_rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- `noRateKernel` is reversible with respect to `noRateTarget`. -/
theorem noRateKernel_isReversible : noRateKernel.IsReversible noRateTarget := by
  intro A B hA hB
  simp_rw [noRateKernel_apply_eq_setLIntegral _ hB, noRateKernel_apply_eq_setLIntegral _ hA]
  rw [lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  exact setLIntegral_congr_fun hB fun j _ ↦ setLIntegral_congr_fun hA fun i _ ↦
    by rw [noRateDensity_symm i j]

/-- `noRateTarget` is invariant under `noRateKernel`. -/
theorem noRateKernel_invariant : noRateKernel.Invariant noRateTarget :=
  noRateKernel_isReversible.invariant

private theorem noRateKernel_pow_singleton_ge (n : ℕ) (i : ℕ+) :
    ENNReal.ofReal ((1 - noRateMean / (i : ℝ)) ^ n) ≤
      (noRateKernel ^ n : Kernel ℕ+ ℕ+) i {i} := by
  have hbase_nn : 0 ≤ 1 - noRateMean / (i : ℝ) := by
    have h := (one_sub_inv_mul_noRateMean_pos i).le
    rwa [one_div, inv_mul_eq_div] at h
  have hstep1 : ENNReal.ofReal (1 - noRateMean / (i : ℝ)) ≤ noRateKernel i {i} := by
    rw [noRateKernel_apply_eq_setLIntegral i MeasurableSet.of_discrete,
      lintegral_singleton' Measurable.of_discrete, noRateTarget_singleton,
      ← ENNReal.ofReal_coe_nnreal]
    have hpow : ((2 : ℝ≥0∞) ^ (i : ℕ))⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ (i : ℕ))⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    rw [hpow, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), coe_noRateDensity, ite_eq_left rfl]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2ne : (2 : ℝ) ^ (i : ℕ) ≠ 0 := by positivity
    have hcancel : (1 - (1 / (i : ℝ)) * noRateMean) * (2 : ℝ) ^ (i : ℕ) * ((2 : ℝ) ^ (i : ℕ))⁻¹ =
        1 - noRateMean / (i : ℝ) := by field_simp [h2ne]
    linarith [show 0 ≤ (1 / (i : ℝ)) * (1 / (i : ℝ)) * ((2 : ℝ) ^ (i : ℕ))⁻¹ by positivity]
  induction n with
  | zero =>
    have hid : (noRateKernel ^ 0 : Kernel ℕ+ ℕ+) = Kernel.id := pow_zero noRateKernel
    rw [hid, Kernel.id_apply, Measure.dirac_apply_of_mem (mem_singleton i)]
    simp
  | succ n ih =>
    calc
      ENNReal.ofReal ((1 - noRateMean / (i : ℝ)) ^ (n + 1)) =
          ENNReal.ofReal ((1 - noRateMean / (i : ℝ)) ^ n) *
            ENNReal.ofReal (1 - noRateMean / (i : ℝ)) := by
        rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hbase_nn n)]
      _ ≤ (noRateKernel ^ n : Kernel ℕ+ ℕ+) i {i} * (noRateKernel ^ 1 : Kernel ℕ+ ℕ+) i {i} := by
        rw [pow_one]; exact mul_le_mul' ih hstep1
      _ ≤ (noRateKernel ^ (n + 1) : Kernel ℕ+ ℕ+) i {i} :=
        Kernel.pow_apply_singleton_mul_le_pow_add_apply noRateKernel n 1 i i

/-- Despite everywhere strict positivity of `noRateDensity`, the worst-case `n`-step total
variation distance over starting states equals `1` for every `n`. -/
theorem sSup_supTVDist_noRateKernel_pow (n : ℕ) :
    sSup ((fun i : ℕ+ ↦
      supTVDist ((noRateKernel ^ n : Kernel ℕ+ ℕ+) i) noRateTarget) '' Set.univ) = 1 := by
  set S : Set ℝ := (fun i : ℕ+ ↦
    supTVDist ((noRateKernel ^ n : Kernel ℕ+ ℕ+) i) noRateTarget) '' Set.univ
  have hS_ne : S.Nonempty := ⟨_, 1, trivial, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨_, -, rfl⟩; exact supTVDist_le_one _ _⟩
  refine le_antisymm (csSup_le hS_ne <| by rintro _ ⟨_, -, rfl⟩; exact supTVDist_le_one _ _) ?_
  set u : ℕ → ℝ := fun k ↦ (1 - noRateMean / ((k : ℝ) + 1)) ^ n - ((2 : ℝ)⁻¹ ^ (k + 1))
  have hu_le : ∀ k : ℕ, u k ≤ sSup S := fun k ↦ by
    set ik : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hbase_nn : 0 ≤ 1 - noRateMean / (ik : ℝ) := by
      have h := (one_sub_inv_mul_noRateMean_pos ik).le
      rwa [one_div, inv_mul_eq_div] at h
    have hprob_ge : (1 - noRateMean / (ik : ℝ)) ^ n ≤
        ((noRateKernel ^ n : Kernel ℕ+ ℕ+) ik).real {ik} := by
      have h := ENNReal.toReal_mono (measure_ne_top _ _) (noRateKernel_pow_singleton_ge n ik)
      rwa [ENNReal.toReal_ofReal (pow_nonneg hbase_nn n)] at h
    have hik_eq : u k = (1 - noRateMean / (ik : ℝ)) ^ n - noRateTarget.real {ik} := by
      have hcast : (ik : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
      have hnat : (ik : ℕ) = k + 1 := rfl
      rw [noRateTarget_real_singleton, zpow_neg, zpow_natCast, hcast, hnat, ← inv_pow]
    have htv_ge : u k ≤ supTVDist ((noRateKernel ^ n : Kernel ℕ+ ℕ+) ik) noRateTarget :=
      hik_eq.trans_le <| ((sub_le_sub_right hprob_ge _).trans (le_abs_self _)).trans
        (abs_measureReal_sub_le_supTVDist _ _ MeasurableSet.of_discrete)
    exact htv_ge.trans (le_csSup hS_bdd ⟨ik, trivial, rfl⟩)
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ noRateMean / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow1 : Tendsto (fun k : ℕ ↦ (1 - noRateMean / ((k : ℝ) + 1)) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).pow n
    have hpow2 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [u] using hpow1.sub hpow2
  exact le_of_tendsto' hu_tendsto hu_le

end NoRateExample

/-! ### Uniform Overlap from Minorant Densities -/

section OverlapBound

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Uniform overlap after `N` steps**: if `Y` and `Y'` omit little `π`-mass relative to
`δ = 1 / (4 M)` and `(T ^ N)_x` admits a jointly measurable nonnegative `π`-minorant density `s`
on `Y` whose zero-locus in `Y` has `π`-measure at most `1 / (16 M)` for every `y ∈ Y'`, then all
pairs of `M • π`-dominated probability measures contract below `1 - γ` after `N` steps. -/
theorem exists_overlap_of_minorant {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {M : ℝ} (hM : 1 ≤ M) (N : ℕ)
    {Y Y' : Set 𝓧} (hY : MeasurableSet Y) (hY' : MeasurableSet Y')
    {s : 𝓧 → 𝓧 → ℝ≥0} (hs : Measurable (Function.uncurry s))
    (hYc : π.real Yᶜ ≤ 1 / (4 * M))
    (hY'c : π.real Y'ᶜ ≤ 1 / (16 * M))
    (hminor : ∀ x ∈ Y, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (s x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    (hzero : ∀ y ∈ Y', π.real {x ∈ Y | s x y = 0} ≤ 1 / (16 * M)) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ μ ν : Measure 𝓧, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ ≤ ENNReal.ofReal M • π → ν ≤ ENNReal.ofReal M • π →
        supTVDist ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ ν) ≤ 1 - γ := by
  set δ : ℝ := 1 / (4 * M)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ4 : δ / 4 = 1 / (16 * M) := by dsimp [δ]; ring
  obtain ⟨η, hη_pos, hη_le, G, hG, hG_mass, hpos⟩ :=
    exists_pos_setLIntegral_lower_bound hY hY' hδ_pos (hδ_le_quarter.trans_lt (by norm_num))
      (hδ4 ▸ hY'c) hs (fun y hy ↦ hδ4 ▸ hzero y hy)
  set γ : ℝ := η * δ / 8
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 := by
    have hηδ : η * δ ≤ 1 * (1 / 4) := mul_le_mul hη_le hδ_le_quarter hδ_pos.le zero_le_one
    dsimp [γ]; linarith
  set ζ : Measure 𝓧 := ENNReal.ofReal (η * δ / 4) • π.restrict G
  have hζ_le_image : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      μ ≤ ENNReal.ofReal M • π → ζ ≤ (T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ := fun μ hμ_prob hμ_dom ↦ by
    let _ := hμ_prob
    set w : SignedMeasure 𝓧 := μ.toSignedMeasure - ((2 : ℝ≥0)⁻¹ • π).toSignedMeasure
    obtain ⟨E, hE, hw_pos, hw_neg, -, -, -, -⟩ := exists_hahnSet w
    have hμE : (1 / 2 : ℝ) ≤ μ.real E := by
      have hwEc := hw_neg Eᶜ hE.compl Subset.rfl
      rw [Measure.toSignedMeasure_sub_apply hE.compl, measureReal_nnreal_smul_apply] at hwEc
      change μ.real Eᶜ - (2 : ℝ)⁻¹ * π.real Eᶜ ≤ 0 at hwEc
      have hpart : μ.real E + μ.real Eᶜ = 1 := by
        simpa using measureReal_add_measureReal_compl hE (μ := μ)
      linarith [measureReal_le_one (μ := π) (s := Eᶜ)]
    have hπE : 2 * δ ≤ π.real E := by
      have hdomE : μ.real E ≤ M * π.real E := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hμ_dom E)
        change μ.real E ≤ (ENNReal.ofReal M * π E).toReal at h
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le] at h
      rw [show 2 * δ = (1 / 2 : ℝ) / M by dsimp [δ]; ring, div_le_iff₀ hM_pos, mul_comm]
      exact hμE.trans hdomE
    set L : Set 𝓧 := E ∩ Y
    have hL : MeasurableSet L := hE.inter hY
    have hπL : δ ≤ π.real L := by
      have hsub : E ⊆ L ∪ Yᶜ := fun x hx ↦ by
        by_cases hxY : x ∈ Y; exacts [Or.inl ⟨hx, hxY⟩, Or.inr hxY]
      linarith [(measureReal_mono (μ := π) hsub).trans (measureReal_union_le L Yᶜ), hYc]
    have hrestrict_le : ENNReal.ofReal (1 / 2) • π.restrict L ≤ μ.restrict L :=
      Measure.le_iff.mpr fun B hB ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hB, Measure.restrict_apply hB]
        have hwBL := hw_pos (B ∩ L) (hB.inter hL)
          (Set.inter_subset_right.trans Set.inter_subset_left)
        rw [Measure.toSignedMeasure_sub_apply (hB.inter hL),
          measureReal_nnreal_smul_apply] at hwBL
        change 0 ≤ μ.real (B ∩ L) - (2 : ℝ)⁻¹ * π.real (B ∩ L) at hwBL
        rw [← ofReal_measureReal (μ := π), ← ofReal_measureReal (μ := μ),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hswap : Measurable (Function.uncurry fun y x : 𝓧 ↦ (s x y : ℝ≥0∞)) :=
      hs.coe_nnreal_ennreal.comp measurable_swap
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    calc
      ζ A = ENNReal.ofReal (1 / 2) * ∫⁻ _ in A ∩ G, ENNReal.ofReal (η * δ / 2) ∂π := by
        rw [setLIntegral_const, smul_apply, smul_eq_mul, Measure.restrict_apply hA, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
      _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ y in A ∩ G, (∫⁻ x in L, (s x y : ℝ≥0∞) ∂π) ∂π :=
        mul_le_mul' le_rfl (setLIntegral_mono' (hA.inter hG) fun y hy ↦
          hpos y hy.2 L hL Set.inter_subset_right hπL)
      _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ y in A, (∫⁻ x in L, (s x y : ℝ≥0∞) ∂π) ∂π :=
        mul_le_mul' le_rfl (lintegral_mono_set Set.inter_subset_left)
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ x in L, (∫⁻ y in A, (s x y : ℝ≥0∞) ∂π) ∂π := by
        rw [lintegral_lintegral_swap hswap.aemeasurable]
      _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ x in L, (T ^ N : Kernel 𝓧 𝓧) x A ∂π :=
        mul_le_mul' le_rfl (setLIntegral_mono' hL fun x hx ↦
          hminor x (Set.inter_subset_right hx) A hA)
      _ = ∫⁻ x, (T ^ N : Kernel 𝓧 𝓧) x A ∂(ENNReal.ofReal (1 / 2) • π.restrict L) := by
        rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∫⁻ x, (T ^ N : Kernel 𝓧 𝓧) x A ∂(μ.restrict L) := lintegral_mono' hrestrict_le le_rfl
      _ ≤ ∫⁻ x, (T ^ N : Kernel 𝓧 𝓧) x A ∂μ := setLIntegral_le_lintegral L _
      _ = ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ μ) A :=
        (Measure.bind_apply hA (T ^ N : Kernel 𝓧 𝓧).aemeasurable).symm
  refine ⟨γ, hγ_pos, hγ_le, fun μ ν hμ_prob hν_prob hμ_dom hν_dom ↦ ?_⟩
  let _ := hμ_prob; let _ := hν_prob
  have hminor_bound := supTVDist_le_one_sub_of_le
    (hζ_le_image μ hμ_prob hμ_dom) (hζ_le_image ν hν_prob hν_dom)
  have hζ_mass : γ ≤ ζ.real Set.univ := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
      measureReal_restrict_apply_univ]
    dsimp [γ]; nlinarith [show 0 ≤ η * δ / 4 by positivity]
  linarith

end OverlapBound

end Papers.arxiv_2608_03353
