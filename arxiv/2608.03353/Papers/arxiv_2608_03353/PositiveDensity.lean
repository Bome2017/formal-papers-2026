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

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2608_03353.SettingAndOverlap

/-!
# Markov Chain Convergence under a Positive Transition Density

This module formalizes convergence to equilibrium and uniqueness of the invariant probability
measure for Markov kernels admitting an everywhere or almost-everywhere strictly positive
jointly measurable transition density with respect to the invariant measure or a sigma-finite
reference measure, together with the uniform Doeblin geometric rate and the pointwise convergence
of the no-rate example on `ℕ+`.

## Main declarations

* `Papers.arxiv_2608_03353.HasPositiveDensity` and
  `Papers.arxiv_2608_03353.HasAEPositiveDensity`: assumption `(D)` and its almost-everywhere
  positivity variant.
* `Papers.arxiv_2608_03353.lintegral_density_eq_one_of_isMarkovKernel` and
  `Papers.arxiv_2608_03353.invariant_iff_ae_lintegral_density_eq_one`: double stochasticity
  of a transition density with respect to `π`.
* `Papers.arxiv_2608_03353.comp_eq_withDensity_of_density` and
  `Papers.arxiv_2608_03353.comp_absolutelyContinuous_of_density`: one-step density and
  absolute continuity `(T ∘ₘ μ) ≪ π`.
* `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_hasAEPositiveDensity` and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_hasPositiveDensity`: convergence in
  total variation from every initial probability measure and uniqueness of `π`.
* `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_refDensity_on_support`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_pos_refDensity`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_pos_refDensityKernel`: convergence
  stated with respect to a sigma-finite reference measure and specialized to
  `ProbabilityTheory.proposalDensityKernel`.
* `Papers.arxiv_2608_03353.withDensity_le_smul_withDensity_iff_ae_le`: domination dictionary
  between measures and their reference densities.
* `Papers.arxiv_2608_03353.supTVDist_comp_pow_le_one_sub_pow_of_lower_bound`: geometric Doeblin
  rate under a uniform positive lower bound on the transition density.
* `Papers.arxiv_2608_03353.hasPositiveDensity_noRateKernel` and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_noRateKernel_dirac`: verification of `(D)` and
  pointwise convergence for `noRateKernel` on `ℕ+`.

## Source correspondence

* `\label{ass:A4}` — `HasPositiveDensity`.
* `\label{rem:normalisation}` — `lintegral_density_eq_one_of_isMarkovKernel`,
  `isMarkovKernel_iff_lintegral_density_eq_one`, and `invariant_iff_ae_lintegral_density_eq_one`.
* `\label{rem:aepositivity}` — `HasAEPositiveDensity`, `HasPositiveDensity.hasAEPositiveDensity`,
  and `tendsto_supTVDist_and_unique_of_hasAEPositiveDensity`.
* `\label{lem:onestep}` — `comp_eq_withDensity_of_density` and
  `comp_absolutelyContinuous_of_density`.
* `\label{thm:main}` — `tendsto_supTVDist_and_unique_of_hasPositiveDensity` and
  `tendsto_supTVDist_dirac_of_hasPositiveDensity`.
* `\label{cor:reference}` — `tendsto_supTVDist_and_unique_of_refDensity_on_support` and
  `tendsto_supTVDist_and_unique_of_refDensityKernel_on_support`.
* `\label{thm:posdens}` — `tendsto_supTVDist_and_unique_of_pos_refDensity` and
  `tendsto_supTVDist_and_unique_of_pos_refDensityKernel`.
* `\label{rem:reference}` — `tendsto_supTVDist_and_unique_of_ae_pos_refDensity`,
  `tendsto_supTVDist_and_unique_of_ae_pos_refDensityKernel`, and
  `withDensity_le_smul_withDensity_iff_ae_le`.
* `\label{rem:uniform}` — `supTVDist_comp_pow_le_one_sub_pow_of_lower_bound`.
* `\label{ex:norate}` — `hasPositiveDensity_noRateKernel` and
  `tendsto_supTVDist_noRateKernel_dirac`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Positive Transition Density and Row Normalisation -/

section PositiveDensityAndNormalisation

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- A Markov kernel `T` has a strictly positive transition density with respect to `π` if there is
a jointly measurable map `t : 𝓧 → 𝓧 → ℝ≥0` with `0 < t x y` everywhere such that
`T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π` for every `x` and measurable `A`. -/
def HasPositiveDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧ (∀ x y : 𝓧, 0 < t x y) ∧
    ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π

theorem hasPositiveDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasPositiveDensity T π = (∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (∀ x y : 𝓧, 0 < t x y) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) := rfl

theorem hasPositiveDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasPositiveDensity T π ↔ ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (∀ x y : 𝓧, 0 < t x y) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := Iff.rfl

/-- Almost-everywhere positivity form of a transition density: `0 < t q.1 q.2` holds for
`(π.prod π)`-almost every pair `q`, while `T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π` still holds
for every `x : 𝓧` and measurable `A`. -/
def HasAEPositiveDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧ (∀ᵐ q ∂(π.prod π), 0 < t q.1 q.2) ∧
    ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π

theorem hasAEPositiveDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasAEPositiveDensity T π = (∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (∀ᵐ q ∂(π.prod π), 0 < t q.1 q.2) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) := rfl

theorem hasAEPositiveDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAEPositiveDensity T π ↔ ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (∀ᵐ q ∂(π.prod π), 0 < t q.1 q.2) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := Iff.rfl

/-- Every kernel with an everywhere strictly positive transition density satisfies the
almost-everywhere positivity condition. -/
theorem HasPositiveDensity.hasAEPositiveDensity {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    (h : HasPositiveDensity T π) : HasAEPositiveDensity T π := by
  obtain ⟨t, ht, hpos, hker⟩ := h
  exact ⟨t, ht, Eventually.of_forall fun q ↦ hpos q.1 q.2, hker⟩

/-- Equivalent formulation of almost-everywhere positivity in terms of the `(π.prod π)`-nullity
of the zero set of `t`. -/
theorem hasAEPositiveDensity_iff_measure_zero {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAEPositiveDensity T π ↔ ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (π.prod π) {q : 𝓧 × 𝓧 | t q.1 q.2 = 0} = 0 ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [ae_iff, show {q : 𝓧 × 𝓧 | ¬ 0 < t q.1 q.2} = {q : 𝓧 × 𝓧 | t q.1 q.2 = 0} by
    ext q; simp [pos_iff_ne_zero]]

/-- Row normalisation of a transition density: for a Markov kernel `T` with `π`-density `t`,
each row `y ↦ t x y` integrates to `1` against `π`. -/
theorem lintegral_density_eq_one_of_isMarkovKernel {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} {t : 𝓧 → 𝓧 → ℝ≥0}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    ∀ x : 𝓧, ∫⁻ y, (t x y : ℝ≥0∞) ∂π = 1 := fun x ↦ by
  simpa [Measure.restrict_univ] using (hker x Set.univ MeasurableSet.univ).symm.trans measure_univ

/-- A kernel represented by a `π`-density `t` is Markov if and only if every row `y ↦ t x y` has
unit `π`-integral. -/
theorem isMarkovKernel_iff_lintegral_density_eq_one {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {t : 𝓧 → 𝓧 → ℝ≥0}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    IsMarkovKernel T ↔ ∀ x : 𝓧, ∫⁻ y, (t x y : ℝ≥0∞) ∂π = 1 := by
  refine ⟨fun _ ↦ lintegral_density_eq_one_of_isMarkovKernel hker, fun hmass ↦ ⟨fun x ↦ ⟨?_⟩⟩⟩
  rw [hker x Set.univ MeasurableSet.univ, Measure.restrict_univ, hmass x]

end PositiveDensityAndNormalisation

/-! ### One-Step Density and Column Normalisation -/

section OneStepAndInvariance

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **One step produces a density**: if `T` has jointly measurable `π`-density `t` and `μ`, `π` are
`s`-finite, then `T ∘ₘ μ = π.withDensity (fun y ↦ ∫⁻ x, (t x y : ℝ≥0∞) ∂μ)`. -/
theorem comp_eq_withDensity_of_density {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} [SFinite π]
    [SFinite μ] {t : 𝓧 → 𝓧 → ℝ≥0} (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    T ∘ₘ μ = π.withDensity (fun y ↦ ∫⁻ x, (t x y : ℝ≥0∞) ∂μ) := by
  ext A hA
  rw [Measure.bind_apply hA T.aemeasurable, withDensity_apply _ hA]
  calc
    ∫⁻ x, T x A ∂μ = ∫⁻ x, (∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) ∂μ :=
      lintegral_congr fun x ↦ hker x A hA
    _ = ∫⁻ y in A, (∫⁻ x, (t x y : ℝ≥0∞) ∂μ) ∂π :=
      lintegral_lintegral_swap ht.coe_nnreal_ennreal.aemeasurable

/-- If `T` has a jointly measurable `π`-density `t` and `μ`, `π` are `s`-finite, then `T ∘ₘ μ` is
absolutely continuous with respect to `π`. -/
theorem comp_absolutelyContinuous_of_density {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} [SFinite π]
    [SFinite μ] {t : 𝓧 → 𝓧 → ℝ≥0} (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    (T ∘ₘ μ) ≪ π := by
  rw [comp_eq_withDensity_of_density ht hker]
  exact withDensity_absolutelyContinuous _ _

/-- Under almost-everywhere positive density, one step makes every `s`-finite initial measure
absolutely continuous with respect to `π`. -/
theorem HasAEPositiveDensity.comp_absolutelyContinuous {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧}
    [SFinite π] [SFinite μ] (hD : HasAEPositiveDensity T π) : (T ∘ₘ μ) ≪ π := by
  obtain ⟨t, ht, -, hker⟩ := hD
  exact comp_absolutelyContinuous_of_density ht hker

/-- Under positive density, one step makes every `s`-finite initial measure absolutely continuous
with respect to `π`. -/
theorem HasPositiveDensity.comp_absolutelyContinuous {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧}
    [SFinite π] [SFinite μ] (hD : HasPositiveDensity T π) : (T ∘ₘ μ) ≪ π :=
  hD.hasAEPositiveDensity.comp_absolutelyContinuous

/-- Column normalisation of a transition density: for a sigma-finite measure `π`, `π` is invariant
under `T` if and only if `∫⁻ x, (t x y : ℝ≥0∞) ∂π = 1` for `π`-almost every `y`. -/
theorem invariant_iff_ae_lintegral_density_eq_one {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [SigmaFinite π] {t : 𝓧 → 𝓧 → ℝ≥0} (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    T.Invariant π ↔ ∀ᵐ y ∂π, ∫⁻ x, (t x y : ℝ≥0∞) ∂π = 1 := by
  have hmeas : Measurable fun y ↦ ∫⁻ x, (t x y : ℝ≥0∞) ∂π :=
    ht.coe_nnreal_ennreal.lintegral_prod_left
  have h1 : (π.withDensity fun y ↦ ∫⁻ x, (t x y : ℝ≥0∞) ∂π) = π ↔
      ∀ᵐ y ∂π, ∫⁻ x, (t x y : ℝ≥0∞) ∂π = 1 := by
    conv_lhs => rhs; rw [← withDensity_one (μ := π)]
    exact withDensity_eq_iff_of_sigmaFinite (μ := π) hmeas.aemeasurable measurable_one.aemeasurable
  change T ∘ₘ π = π ↔ _
  rwa [comp_eq_withDensity_of_density ht hker]

end OneStepAndInvariance

/-! ### Convergence under `(A)` and `(D)` -/

section ConvergenceUnderD

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Almost-everywhere positivity of a jointly measurable `π`-density implies uniform overlap after
one step (`N = 1`). -/
theorem hasUniformOverlap_of_hasAEPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hD : HasAEPositiveDensity T π) :
    HasUniformOverlap T π := by
  obtain ⟨t, ht, hae, hker⟩ := hD
  intro M hM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set Z : Set (𝓧 × 𝓧) := {q : 𝓧 × 𝓧 | t q.1 q.2 = 0}
  have hZ : MeasurableSet Z := ht (measurableSet_singleton 0)
  set Y' : Set 𝓧 := {y : 𝓧 | π {x : 𝓧 | t x y = 0} = 0}
  have hY'_meas : MeasurableSet Y' :=
    (measurable_measure_prodMk_right hZ) (measurableSet_singleton 0)
  have hae_swap : ∀ᵐ y ∂π, ∀ᵐ x ∂π, 0 < t x y := by
    have hlt_meas : MeasurableSet {q : 𝓧 × 𝓧 | 0 < t q.1 q.2} :=
      measurableSet_lt measurable_const ht
    exact (Measure.ae_ae_comm hlt_meas).mp ((Measure.ae_prod_iff_ae_ae hlt_meas).mp hae)
  have hY'_ae : ∀ᵐ y ∂π, y ∈ Y' := by
    filter_upwards [hae_swap] with y hy
    change π {x : 𝓧 | t x y = 0} = 0
    rw [show {x : 𝓧 | t x y = 0} = {x : 𝓧 | ¬ 0 < t x y} by
      ext x; simp [pos_iff_ne_zero], ← ae_iff]
    exact hy
  have hY'c : π.real Y'ᶜ ≤ 1 / (16 * M) := by
    have hnull : π Y'ᶜ = 0 := ae_iff.mp hY'_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hYc : π.real (Set.univ : Set 𝓧)ᶜ ≤ 1 / (4 * M) := by
    rw [compl_univ, measureReal_empty]
    positivity
  have hminor : ∀ x ∈ (Set.univ : Set 𝓧), ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π ≤ (T ^ 1 : Kernel 𝓧 𝓧) x A := by
    intro x _ A hA
    rw [pow_one, hker x A hA]
  have hzero : ∀ y ∈ Y', π.real {x ∈ (Set.univ : Set 𝓧) | t x y = 0} ≤ 1 / (16 * M) := by
    intro y hy
    have hy0 : π {x ∈ (Set.univ : Set 𝓧) | t x y = 0} = 0 := by simpa [Y'] using hy
    rw [Measure.real, hy0, ENNReal.toReal_zero]
    positivity
  obtain ⟨γ, hγ_pos, hγ_le, hcontract⟩ :=
    exists_overlap_of_minorant hM 1 MeasurableSet.univ hY'_meas ht hYc hY'c hminor hzero
  exact ⟨1, le_rfl, γ, hγ_pos, hγ_le, hcontract⟩

/-- Every kernel admitting a jointly measurable `π`-density satisfies pointwise regularisation
at step `n₁ = 1`. -/
theorem hasRegularisation_of_density {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    HasRegularisation T π := by
  intro x ε hε_pos _
  set f : 𝓧 → ℝ≥0∞ := fun y ↦ (t x y : ℝ≥0∞)
  have hf_meas : Measurable f :=
    (ht.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  have hf_fin : ∀ᵐ y ∂π, f y < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top
  have hf_int : ∫⁻ y, f y ∂π = 1 := lintegral_density_eq_one_of_isMarkovKernel hker x
  have hTx_eq : T x = π.withDensity f := by
    ext A hA
    rw [hker x A hA, withDensity_apply f hA]
  set g : ℕ → 𝓧 → ℝ≥0∞ := fun k y ↦ min (f y) (k : ℝ≥0∞)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ hf_meas.min measurable_const
  have hg_mono : Monotone g := fun m n hmn y ↦ min_le_min_left (f y) (Nat.cast_le.mpr hmn)
  have hg_sup : ∀ y : 𝓧, (⨆ k : ℕ, g k y) = f y := fun y ↦ by
    refine le_antisymm (iSup_le fun k ↦ min_le_left _ _) ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (t x y : ℝ)
    have hk_le : f y ≤ (k : ℝ≥0∞) := by
      change ((t x y : ℝ≥0∞)) ≤ ((k : ℝ≥0) : ℝ≥0∞)
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hk.le)
    exact (min_eq_left hk_le).symm.trans_le (le_iSup (fun n ↦ g n y) k)
  set c : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ y, g k y ∂π
  have hc_mono : Monotone c := fun m n hmn ↦ lintegral_mono fun y ↦ hg_mono hmn y
  have hc_le_one : ∀ k : ℕ, c k ≤ 1 := fun k ↦
    (lintegral_mono fun y ↦ min_le_left _ _).trans_eq hf_int
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    have hsup : (⨆ k : ℕ, c k) = 1 := by
      calc
        (⨆ k : ℕ, c k) = ∫⁻ y, (⨆ k : ℕ, g k y) ∂π := (lintegral_iSup hg_meas hg_mono).symm
        _ = ∫⁻ y, f y ∂π := lintegral_congr hg_sup
        _ = 1 := hf_int
    simpa [hsup] using tendsto_atTop_iSup hc_mono
  have hreal_tendsto : Tendsto (fun k : ℕ ↦ 1 - (c k).toReal) atTop (𝓝 0) := by
    have htoReal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hc_tendsto
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htoReal
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hreal_tendsto).2 ε hε_pos).exists
  set h : 𝓧 → ℝ≥0∞ := fun y ↦ g k y + (1 - c k)
  have hh_meas : Measurable h := (hg_meas k).add measurable_const
  have hh_top : ∀ y : 𝓧, h y < ⊤ := fun y ↦
    ENNReal.add_lt_top.mpr ⟨(min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k),
      (tsub_le_self : 1 - c k ≤ 1).trans_lt ENNReal.one_lt_top⟩
  have hh_fin : ∀ᵐ y ∂π, h y < ⊤ := Eventually.of_forall hh_top
  have hh_int : ∫⁻ y, h y ∂π = 1 := by
    rw [lintegral_add_left (hg_meas k), lintegral_const, measure_univ, mul_one]
    exact add_tsub_cancel_of_le (hc_le_one k)
  have hρ_prob : IsProbabilityMeasure (π.withDensity h) := isProbabilityMeasure_withDensity hh_int
  set M : ℝ := (k : ℝ) + 1
  have hM : 1 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hρ_dom : π.withDensity h ≤ ENNReal.ofReal M • π := by
    have hle : h ≤ fun _ ↦ ENNReal.ofReal M := fun y ↦ by
      have h1 : g k y ≤ (k : ℝ≥0∞) := min_le_right _ _
      have h2 : 1 - c k ≤ 1 := tsub_le_self
      have hM_eq : ENNReal.ofReal M = (k : ℝ≥0∞) + 1 := by
        dsimp [M]
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      exact (add_le_add h1 h2).trans_eq hM_eq.symm
    simpa [withDensity_const] using withDensity_mono (μ := π) (Eventually.of_forall hle)
  have hdist_le : supTVDist ((T ^ 1 : Kernel 𝓧 𝓧) x) (π.withDensity h) ≤ ε := by
    rw [pow_one, hTx_eq, supTVDist_withDensity_eq_integral_posPart hf_meas hh_meas hf_fin hh_fin
      hf_int hh_int]
    have hf_intb : Integrable (fun y ↦ (f y).toReal) π :=
      integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable (by simp [hf_int])
    have hg_intb : Integrable (fun y ↦ (g k y).toReal) π :=
      integrable_toReal_of_lintegral_ne_top (hg_meas k).aemeasurable
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hc_le_one k))
    have hpos_intb : Integrable (fun y ↦ max ((f y).toReal - (h y).toReal) 0) π :=
      (integrable_toReal_sub_of_lintegral_eq_one hf_meas hh_meas hf_int hh_int).sup
        (integrable_zero _ _ _)
    have hmono : ∀ y : 𝓧, max ((f y).toReal - (h y).toReal) 0 ≤ (f y).toReal - (g k y).toReal :=
      fun y ↦ by
        have hgf : (g k y).toReal ≤ (f y).toReal :=
          ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)
        have hgh : (g k y).toReal ≤ (h y).toReal :=
          ENNReal.toReal_mono (hh_top y).ne le_self_add
        exact max_le (sub_le_sub_left hgh _) (sub_nonneg.mpr hgf)
    have hdiff_eq : (∫ y, ((f y).toReal - (g k y).toReal) ∂π) = 1 - (c k).toReal := by
      rw [integral_sub hf_intb hg_intb, integral_toReal hf_meas.aemeasurable hf_fin,
        integral_toReal (hg_meas k).aemeasurable
          (Eventually.of_forall fun y ↦ (min_le_left _ _).trans_lt ENNReal.coe_lt_top),
        hf_int, ENNReal.toReal_one]
    exact ((integral_mono hpos_intb (hf_intb.sub hg_intb) hmono).trans_eq hdiff_eq).trans hk.le
  exact ⟨1, M, hM, π.withDensity h, hρ_prob, hρ_dom, hdist_le⟩

/-- **Convergence under `(A)` and almost-everywhere `(D)`**: if `T` leaves the probability
measure `π` invariant and satisfies `HasAEPositiveDensity T π`, then `(T ^ n) ∘ₘ μ` converges in
total variation to `π` for every initial probability measure `μ`, and `π` is the unique invariant
probability measure of `T`. -/
theorem tendsto_supTVDist_and_unique_of_hasAEPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hD : HasAEPositiveDensity T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  have hU : HasUniformOverlap T π := hasUniformOverlap_of_hasAEPositiveDensity hD
  obtain ⟨t, ht, -, hker⟩ := hD
  exact tendsto_supTVDist_and_unique_of_UR hπ hU (hasRegularisation_of_density ht hker)

/-- Pointwise convergence from every starting state under `HasAEPositiveDensity`. -/
theorem tendsto_supTVDist_dirac_of_hasAEPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hD : HasAEPositiveDensity T π) :
    ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  fun x ↦ by
    simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
      (tendsto_supTVDist_and_unique_of_hasAEPositiveDensity hπ hD).1 (Measure.dirac x) inferInstance

/-- **Convergence under `(A)` and `(D)`**: if `T` leaves the probability measure `π` invariant and
admits an everywhere strictly positive jointly measurable `π`-density, then `(T ^ n) ∘ₘ μ`
converges in total variation to `π` for every initial probability measure `μ`, and `π` is the
unique invariant probability measure of `T`. -/
theorem tendsto_supTVDist_and_unique_of_hasPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hD : HasPositiveDensity T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_hasAEPositiveDensity hπ hD.hasAEPositiveDensity

/-- Pointwise total variation convergence from every starting state under `(A)` and `(D)`. -/
theorem tendsto_supTVDist_dirac_of_hasPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hD : HasPositiveDensity T π) :
    ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  tendsto_supTVDist_dirac_of_hasAEPositiveDensity hπ hD.hasAEPositiveDensity

end ConvergenceUnderD

/-! ### Convergence Stated with a Reference Measure -/

section ReferenceMeasure

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem measurable_nnreal_div {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a / g a) := by
  have hreal : Measurable (fun a ↦ Real.toNNReal ((f a : ℝ) / (g a : ℝ))) :=
    (hf.coe_nnreal_real.div hg.coe_nnreal_real).real_toNNReal
  convert hreal using 1
  ext a
  rw [NNReal.coe_div, Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]

private theorem comp_withDensity_eq_withDensity_lintegral {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam) :
    T ∘ₘ (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
      lam.withDensity fun y ↦ ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam := by
  ext A hA
  rw [Measure.bind_apply hA T.aemeasurable, withDensity_apply _ hA]
  have hinner : Measurable fun x ↦ ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam :=
    hτ.coe_nnreal_ennreal.lintegral_prod_right
  have hswap : Measurable (Function.uncurry fun x y : 𝓧 ↦ (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞)) :=
    hτ.coe_nnreal_ennreal.mul (hp.coe_nnreal_ennreal.comp measurable_fst)
  calc
    ∫⁻ x, T x A ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞))
        = ∫⁻ x, (∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam) ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
      lintegral_congr fun x ↦ hker x A hA
    _ = ∫⁻ x, (p x : ℝ≥0∞) * (∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam) ∂lam :=
      lintegral_withDensity_eq_lintegral_mul lam hp.coe_nnreal_ennreal hinner
    _ = ∫⁻ x, (∫⁻ y in A, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) ∂lam :=
      lintegral_congr fun x ↦ by
        have hτx : Measurable fun y ↦ (τ x y : ℝ≥0∞) :=
          (hτ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
        exact (lintegral_const_mul (p x : ℝ≥0∞) hτx).symm.trans
          (lintegral_congr fun y ↦ mul_comm _ _)
    _ = ∫⁻ y in A, (∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) ∂lam :=
      lintegral_lintegral_swap hswap.aemeasurable

/-- Reference-measure invariance criterion: for a sigma-finite measure `lam`, `lam.withDensity p`
is invariant under `T` if and only if `∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞)`
for `lam`-almost every `y`. -/
theorem invariant_withDensity_iff_ae_lintegral_mul_eq {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam) :
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ↔
      ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞) := by
  have hmeas : Measurable fun y ↦ ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam :=
    (hτ.coe_nnreal_ennreal.mul (hp.coe_nnreal_ennreal.comp measurable_fst)).lintegral_prod_left
  change T ∘ₘ (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) = lam.withDensity (fun x ↦ (p x : ℝ≥0∞)) ↔ _
  rw [comp_withDensity_eq_withDensity_lintegral hp hτ hker]
  exact withDensity_eq_iff_of_sigmaFinite (μ := lam) hmeas.aemeasurable
    hp.coe_nnreal_ennreal.aemeasurable

/-- **Convergence with a reference measure (general support form)**: if `lam` is sigma-finite,
`p` is a probability density wrt `lam`, and `T` has transition density `τ` wrt `lam` satisfying
stationarity `(i)`, non-exit from `{p > 0}` `(ii)`, and a.e. positivity on `{p > 0} ×ˢ {p > 0}`
`(iii)`, then `π := lam.withDensity p` is the unique invariant probability measure of `T` and
`(T ^ n) ∘ₘ μ` converges in `supTVDist` to `π` for every probability measure `μ`. -/
theorem tendsto_supTVDist_and_unique_of_refDensity_on_support {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {τ : 𝓧 → 𝓧 → ℝ≥0} (hτ : Measurable (Function.uncurry τ))
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hi : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → τ x y = 0)
    (hiii : ∀ᵐ q ∂((lam.prod lam).restrict ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y})),
      0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  set π : Measure 𝓧 := lam.withDensity fun x ↦ (p x : ℝ≥0∞)
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_withDensity hp_int
  have hπ_inv : T.Invariant π :=
    (invariant_withDensity_iff_ae_lintegral_mul_eq hp hτ hker).mpr hi
  set t : 𝓧 → 𝓧 → ℝ≥0 := fun x y ↦ τ x y / p y
  have ht_meas : Measurable (Function.uncurry t) :=
    measurable_nnreal_div hτ (hp.comp measurable_snd)
  have ht_ker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := fun x A hA ↦ by
    rw [hker x A hA]
    have htx_meas : Measurable fun y ↦ (t x y : ℝ≥0∞) :=
      (ht_meas.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal htx_meas hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hii x] with y hy
    by_cases hpy : p y = 0
    · simp [hpy, hy hpy]
    · simp only [Pi.mul_apply]
      rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hpy]
  have hXp_meas : MeasurableSet ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y}) :=
    (measurableSet_lt measurable_const hp).prod (measurableSet_lt measurable_const hp)
  have hae_pos : ∀ᵐ q ∂(π.prod π), 0 < t q.1 q.2 := by
    rw [show π.prod π = (lam.prod lam).withDensity (fun q : 𝓧 × 𝓧 ↦
        (p q.1 : ℝ≥0∞) * (p q.2 : ℝ≥0∞)) from
      prod_withDensity hp.coe_nnreal_ennreal hp.coe_nnreal_ennreal]
    have hpp : Measurable fun q : 𝓧 × 𝓧 ↦ (p q.1 : ℝ≥0∞) * (p q.2 : ℝ≥0∞) :=
      (hp.coe_nnreal_ennreal.comp measurable_fst).mul
        (hp.coe_nnreal_ennreal.comp measurable_snd)
    rw [ae_withDensity_iff hpp]
    rw [ae_restrict_iff' hXp_meas] at hiii
    filter_upwards [hiii] with q hq hmul
    have hp1 : p q.1 ≠ 0 := fun h ↦ hmul (by simp [h])
    have hp2 : p q.2 ≠ 0 := fun h ↦ hmul (by simp [h])
    have hp1_pos : 0 < p q.1 := pos_iff_ne_zero.mpr hp1
    have hp2_pos : 0 < p q.2 := pos_iff_ne_zero.mpr hp2
    have hτ_pos : 0 < τ q.1 q.2 := hq ⟨hp1_pos, hp2_pos⟩
    exact div_pos hτ_pos hp2_pos
  have hD : HasAEPositiveDensity T π := ⟨t, ht_meas, hae_pos, ht_ker⟩
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_hasAEPositiveDensity hπ_inv hD
  exact ⟨hπ_prob, hπ_inv, hconv, huniq⟩

theorem measurable_uncurry_coe_nnreal_ennreal {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β → ℝ≥0} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun x y ↦ (f x y : ℝ≥0∞)) :=
  hf.coe_nnreal_ennreal

/-- Specialization of `tendsto_supTVDist_and_unique_of_refDensity_on_support` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_refDensityKernel_on_support {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hi : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → τ x y = 0)
    (hiii : ∀ᵐ q ∂((lam.prod lam).restrict ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y})),
      0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_refDensity_on_support hp hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hi hii hiii

/-- **Markov chains with a strictly positive transition density** wrt a sigma-finite reference
measure `lam`: when `0 < p y` everywhere and `0 < τ q.1 q.2` `(lam.prod lam)`-almost everywhere,
`π := lam.withDensity p` is the unique invariant probability measure and `(T ^ n) ∘ₘ μ` converges
in total variation to `π` for every initial probability distribution `μ`. -/
theorem tendsto_supTVDist_and_unique_of_pos_refDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ y : 𝓧, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  have hii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → τ x y = 0 := fun _ ↦
    Eventually.of_forall fun y hy ↦ absurd hy (hp_pos y).ne'
  have hiii : ∀ᵐ q ∂((lam.prod lam).restrict ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y})),
      0 < τ q.1 q.2 := ae_restrict_of_ae hpos
  exact tendsto_supTVDist_and_unique_of_refDensity_on_support hp hp_int hτ hker hinv hii hiii

/-- Specialization of `tendsto_supTVDist_and_unique_of_pos_refDensity` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_pos_refDensityKernel {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ y : 𝓧, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_pos_refDensity hp hp_pos hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hinv hpos

/-- Almost-everywhere positive reference target specialization: when `0 < p y` for `lam`-almost
every `y`, the support non-exit assumption holds automatically. -/
theorem tendsto_supTVDist_and_unique_of_ae_pos_refDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_ae : ∀ᵐ y ∂lam, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  have hii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → τ x y = 0 := fun _ ↦
    hp_ae.mono fun y hy hpy ↦ absurd hpy hy.ne'
  exact tendsto_supTVDist_and_unique_of_refDensity_on_support hp hp_int hτ hker hinv hii
    (ae_restrict_of_ae hpos)

/-- Specialization of `tendsto_supTVDist_and_unique_of_ae_pos_refDensity` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_ae_pos_refDensityKernel {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_ae : ∀ᵐ y ∂lam, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_ae_pos_refDensity hp hp_ae hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hinv hpos

/-- Domination dictionary with respect to a sigma-finite reference measure `lam`:
`lam.withDensity m ≤ ENNReal.ofReal M • lam.withDensity p` holds if and only if
`(m x : ℝ) ≤ M * (p x : ℝ)` for `lam`-almost every `x`. -/
theorem withDensity_le_smul_withDensity_iff_ae_le {lam : Measure 𝓧} [SigmaFinite lam]
    {m p : 𝓧 → ℝ≥0} (hm : Measurable m) (hp : Measurable p) {M : ℝ} (hM : 0 ≤ M) :
    lam.withDensity (fun x ↦ (m x : ℝ≥0∞)) ≤
        ENNReal.ofReal M • lam.withDensity (fun x ↦ (p x : ℝ≥0∞)) ↔
      ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ) := by
  lift M to ℝ≥0 using hM
  have hsmul : ENNReal.ofReal (M : ℝ) • lam.withDensity (fun x ↦ (p x : ℝ≥0∞)) =
      lam.withDensity (fun x ↦ ((M * p x : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.ofReal_coe_nnreal, ← withDensity_smul (M : ℝ≥0∞) hp.coe_nnreal_ennreal]
    rfl
  rw [hsmul]
  have hpt : (∀ᵐ x ∂lam, (m x : ℝ≥0∞) ≤ ((M * p x : ℝ≥0) : ℝ≥0∞)) ↔
      ∀ᵐ x ∂lam, (m x : ℝ) ≤ (M : ℝ) * (p x : ℝ) := by
    refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul]
  rw [← hpt]
  refine ⟨fun hle ↦ ?_, fun hae ↦ withDensity_mono hae⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm.coe_nnreal_ennreal fun s hs _ ↦ ?_
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
  exact hle s

end ReferenceMeasure

/-! ### Uniformly Positive Density and Geometric Rate -/

section UniformLowerBound

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- One-step contraction of `supTVDist` under a uniform lower bound `ε₀ ≤ t x y` on the
`π`-transition density. -/
theorem supTVDist_comp_le_one_sub_mul_of_lower_bound {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {ε₀ : ℝ} (hε_pos : 0 < ε₀) (hbound : ∀ x y : 𝓧, ε₀ ≤ (t x y : ℝ))
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    supTVDist (T ∘ₘ μ) (T ∘ₘ ν) ≤ (1 - ε₀) * supTVDist μ ν := by
  have hminor : ∀ (ρ : Measure 𝓧) [IsProbabilityMeasure ρ],
      ENNReal.ofReal ε₀ • π ≤ T ∘ₘ ρ := fun ρ _ ↦ by
    rw [comp_eq_withDensity_of_density ht hker]
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun y _ ↦ ?_
    calc
      ENNReal.ofReal ε₀ = ∫⁻ _, ENNReal.ofReal ε₀ ∂ρ := by simp
      _ ≤ ∫⁻ x, (t x y : ℝ≥0∞) ∂ρ := lintegral_mono fun x ↦
        (ENNReal.ofReal_le_ofReal (hbound x y)).trans_eq ENNReal.ofReal_coe_nnreal
  set Δ : ℝ := supTVDist μ ν
  rcases eq_or_lt_of_le (supTVDist_nonneg μ ν) with hΔ0 | hΔ_pos
  · have hμν : μ = ν := (supTVDist_eq_zero_iff μ ν).mp hΔ0.symm
    simp [Δ, hμν, ← hΔ0]
  · set s : SignedMeasure 𝓧 := μ.toSignedMeasure - ν.toSignedMeasure
    have hs0 : s Set.univ = 0 := by rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
    set p₁ : Measure 𝓧 := s.toJordanDecomposition.posPart
    set p₂ : Measure 𝓧 := s.toJordanDecomposition.negPart
    have hp₁_mass : p₁.real Set.univ = Δ :=
      (posPart_real_univ_eq_signedSupNorm hs0).trans (supTVDist_eq_signedSupNorm_sub μ ν).symm
    have hp₂_mass : p₂.real Set.univ = Δ :=
      (negPart_real_univ_eq_signedSupNorm hs0).trans (supTVDist_eq_signedSupNorm_sub μ ν).symm
    set α : Measure 𝓧 := ENNReal.ofReal Δ⁻¹ • p₁
    set β : Measure 𝓧 := ENNReal.ofReal Δ⁻¹ • p₂
    have hα_prob : IsProbabilityMeasure α := ⟨by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, hp₁_mass,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne',
        ENNReal.ofReal_one]⟩
    have hβ_prob : IsProbabilityMeasure β := ⟨by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, hp₂_mass,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne',
        ENNReal.ofReal_one]⟩
    have hov := supTVDist_le_one_sub_of_le (hminor α) (hminor β)
    have hζ_mass : (ENNReal.ofReal ε₀ • π).real Set.univ = ε₀ := by
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hε_pos.le, probReal_univ, mul_one]
    rw [hζ_mass] at hov
    rw [supTVDist_le_iff] at hov
    refine supTVDist_le_iff.mpr fun A hA ↦ ?_
    have hA_bound := hov A hA
    rw [Measure.comp_smul, Measure.comp_smul, measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr hΔ_pos.le),
      ← mul_sub, ← Measure.toSignedMeasure_sub_apply hA] at hA_bound
    have hact : ((T ∘ₘ p₁).toSignedMeasure - (T ∘ₘ p₂).toSignedMeasure) =
        ((T ∘ₘ μ).toSignedMeasure - (T ∘ₘ ν).toSignedMeasure) := by
      have h1 : kernelSignedAction T 1 s =
          (T ∘ₘ p₁).toSignedMeasure - (T ∘ₘ p₂).toSignedMeasure := by
        simp only [kernelSignedAction_def, pow_one, p₁, p₂]
      have h2 : kernelSignedAction T 1 (μ.toSignedMeasure - ν.toSignedMeasure) =
          (T ∘ₘ μ).toSignedMeasure - (T ∘ₘ ν).toSignedMeasure := by
        simpa only [pow_one] using kernelSignedAction_toSignedMeasure_sub T 1 μ ν
      exact h1.symm.trans h2
    rw [hact, Measure.toSignedMeasure_sub_apply hA, abs_mul, abs_of_pos (inv_pos.mpr hΔ_pos),
      inv_mul_le_iff₀ hΔ_pos, mul_comm] at hA_bound
    exact hA_bound

/-- **Doeblin geometric convergence rate**: if `T` leaves `π` invariant and admits a jointly
measurable `π`-density `t` satisfying `ε₀ ≤ t x y` everywhere for some `ε₀ ∈ (0, 1]`, then
`supTVDist ((T ^ n) ∘ₘ μ) π ≤ (1 - ε₀) ^ n` for every initial probability measure `μ` and step
`n : ℕ`. -/
theorem supTVDist_comp_pow_le_one_sub_pow_of_lower_bound {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {ε₀ : ℝ} (hε_pos : 0 < ε₀) (hε_le : ε₀ ≤ 1) (hbound : ∀ x y : 𝓧, ε₀ ≤ (t x y : ℝ))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (n : ℕ) :
    supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ (1 - ε₀) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, pow_zero]
    exact supTVDist_le_one μ π
  | succ n ih =>
    have hpow : (T ^ (n + 1) : Kernel 𝓧 𝓧) ∘ₘ μ =
        T ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
      rw [Nat.add_comm n 1, pow_add, pow_one]
      exact Measure.comp_assoc.symm
    have hπ_eq : T ∘ₘ π = π := hπ.def
    rw [hpow]
    calc
      supTVDist (T ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)) π
          = supTVDist (T ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)) (T ∘ₘ π) := by rw [hπ_eq]
      _ ≤ (1 - ε₀) * supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π :=
        supTVDist_comp_le_one_sub_mul_of_lower_bound ht hker hε_pos hbound _ π
      _ ≤ (1 - ε₀) * (1 - ε₀) ^ n := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε_le)
      _ = (1 - ε₀) ^ (n + 1) := by ring

end UniformLowerBound

/-! ### Reversible Positive-Density Chain on `ℕ+` with No Rate -/

section NoRateExample

open scoped Papers.arxiv_2608_03353

/-- `noRateKernel` satisfies assumption `(D)` with respect to `noRateTarget`. -/
theorem hasPositiveDensity_noRateKernel : HasPositiveDensity noRateKernel noRateTarget := by
  refine ⟨noRateDensity, ?_, noRateDensity_pos, fun i _ hA ↦
    noRateKernel_apply_eq_setLIntegral i hA⟩
  exact measurable_of_countable _

/-- Although `sSup_supTVDist_noRateKernel_pow` shows worst-case total variation distance equals `1`
at every finite horizon `n`, `noRateKernel` converges to `noRateTarget` from every fixed initial
state `i : ℕ+` (and every initial probability law). -/
theorem tendsto_supTVDist_noRateKernel_dirac :
    ∀ i : ℕ+, Tendsto (fun n : ℕ ↦ supTVDist ((noRateKernel ^ n : Kernel ℕ+ ℕ+) i) noRateTarget)
      atTop (𝓝 0) :=
  tendsto_supTVDist_dirac_of_hasPositiveDensity noRateKernel_invariant
    hasPositiveDensity_noRateKernel

/-- Global convergence from every initial probability law and uniqueness of `noRateTarget` for
`noRateKernel`. -/
theorem tendsto_supTVDist_and_unique_noRateKernel :
    (∀ μ : Measure ℕ+, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((noRateKernel ^ n : Kernel ℕ+ ℕ+) ∘ₘ μ) noRateTarget)
        atTop (𝓝 0)) ∧
    (∀ π' : Measure ℕ+, IsProbabilityMeasure π' → noRateKernel.Invariant π' →
      π' = noRateTarget) :=
  tendsto_supTVDist_and_unique_of_hasPositiveDensity noRateKernel_invariant
    hasPositiveDensity_noRateKernel

end NoRateExample

end Papers.arxiv_2608_03353
