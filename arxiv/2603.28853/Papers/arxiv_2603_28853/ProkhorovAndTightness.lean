module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.SelfDualMoments

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Tightness, Prokhorov's Theorem, Lévy Continuity, and Regularization II

This module formalizes sequential tightness, Prokhorov's compactness criterion, Lévy's
continuity theorem, second-moment tightness and goodness of Regularization II (rescaled OPE
measures and their characteristic functions), and the bijection between maximally heavy classical
measures and characteristic functions from Section 3.2 (and Appendix C) of Poland and Rogelberg,
`arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `IsTightSequence`, `isTightSequence_iff_isTightMeasureSet`,
  `prokhorov_isCompact_closure_iff_isTight`, `exists_weak_limit_subseq_of_isTight`,
  `levy_continuity_tfae`: sequential tightness, Prokhorov's theorem, and Lévy's five-way
  continuity equivalence.
- `CrossingCorrelator.rescaledMeasure_second_moment_le`, `norm_charFunRescaled_sub_le`,
  `rescaledMeasure_tight_square_bound`, `rescaledMeasure_isTight`,
  `isGoodRegularization_rescaledMeasureReg`, `isGoodRegularization_charFunRescaledReg`,
  `charFunClassicalMap`, `isMaximallyHeavyObservable_charFunRescaledReg_iff`,
  `charFunClassicalMapEquiv`: tightness and goodness of Regularization II and the
  characteristic-function bijection.

## Source correspondence

- `\label{deftightness}`, `\label{thm:prokhorov}`, `\label{cor:prokhorov}`, `\label{levycont}`:
  `IsTightSequence`, `prokhorov_isCompact_closure_iff_isTight`,
  `exists_weak_limit_subseq_of_isTight`, `levy_continuity_tfae`.
- `\label{tightnessofmeasuresequence}`, `\label{prop:tight}`,
  `\label{prop:goodnesspreview}` (ii), `\label{pointwiseconvergence1}`:
  `CrossingCorrelator.rescaledMeasure_second_moment_le`,
  `rescaledMeasure_tight_square_bound`, `rescaledMeasure_isTight`,
  `isGoodRegularization_rescaledMeasureReg`, `isGoodRegularization_charFunRescaledReg`,
  `charFunClassicalMapEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Tightness, Prokhorov's theorem, and Lévy's continuity theorem -/

/-- A sequence $\{\mu_n\}_{n \in \mathbb{N}}$ of Borel probability measures on $X$ is *tight* if
for every $\varepsilon > 0$ there exist a compact subset $K \subseteq X$ and $N \in \mathbb{N}$
such that $\mu_n(X \setminus K) < \varepsilon$ for all $n \ge N$. -/
def IsTightSequence {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : ℕ → ProbabilityMeasure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : Set X) (N : ℕ), IsCompact K ∧
    ∀ n ≥ N, (μ n : Measure X) Kᶜ < ENNReal.ofReal ε

theorem isTightSequence_def {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    IsTightSequence μ = (∀ ε : ℝ, 0 < ε → ∃ (K : Set X) (N : ℕ), IsCompact K ∧
      ∀ n ≥ N, (μ n : Measure X) Kᶜ < ENNReal.ofReal ε) := by rfl

@[simp, grind =] theorem isTightSequence_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : ℕ → ProbabilityMeasure X} :
    IsTightSequence μ ↔ ∀ ε : ℝ, 0 < ε → ∃ (K : Set X) (N : ℕ), IsCompact K ∧
      ∀ n ≥ N, (μ n : Measure X) Kᶜ < ENNReal.ofReal ε := by rfl

/-- Any tight set of measures indexed by $\mathbb{N}$ defines a tight sequence. -/
theorem isTightSequence_of_isTightMeasureSet {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : ℕ → ProbabilityMeasure X}
    (hμ : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure X))) : IsTightSequence μ := by
  intro ε hε
  obtain ⟨K, hKc, hK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hμ
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  exact ⟨K, 0, hKc, fun n _ ↦
    (hK _ ⟨n, rfl⟩).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩

/-- On a Polish Borel space, sequential tightness agrees with `IsTightMeasureSet` of the range. -/
theorem isTightSequence_iff_isTightMeasureSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → ProbabilityMeasure X) :
    IsTightSequence μ ↔ IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure X)) := by
  refine ⟨fun hμ ↦ ?_, isTightSequence_of_isTightMeasureSet⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  obtain ⟨K₀, N, hK₀, htail⟩ := hμ ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
  have hsing : ∀ i : ℕ, ∃ Kᵢ : Set X, IsCompact Kᵢ ∧ (μ i : Measure X) Kᵢᶜ ≤ ε := fun i ↦ by
    obtain ⟨Kᵢ, hKcᵢ, hKᵢ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ i : Measure X))) ε hε
    exact ⟨Kᵢ, hKcᵢ, hKᵢ _ rfl⟩
  choose K hKc hK using hsing
  let Kfin : Set X := ⋃ i ∈ Finset.range N, K i
  have hKfin_c : IsCompact Kfin :=
    (Finset.finite_toSet (Finset.range N)).isCompact_biUnion fun i _ ↦ hKc i
  refine ⟨K₀ ∪ Kfin, hK₀.union hKfin_c, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact (measure_mono (Set.compl_subset_compl.mpr
      ((Set.subset_biUnion_of_mem (u := K) (Finset.mem_range.mpr hn)).trans
        Set.subset_union_right))).trans (hK n)
  · exact (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
      ((htail n hn).le.trans_eq (ENNReal.ofReal_toReal hε_top))

/-- **Prokhorov's theorem (`\label{thm:prokhorov}`)**: on a complete separable metric space $X$,
a family of Borel probability measures has compact closure in the weak topology if and only if
it is tight. -/
theorem prokhorov_isCompact_closure_iff_isTight {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (S : Set (ProbabilityMeasure X)) :
    IsCompact (closure S) ↔
      IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} :=
  ⟨fun h ↦ isTightMeasureSet_of_isCompact_closure h,
    fun h ↦ isCompact_closure_of_isTightMeasureSet h⟩

/-- **Corollary of Prokhorov's theorem (`\label{cor:prokhorov}`)**: every tight sequence of Borel
probability measures on a complete separable metric space admits a weakly convergent subsequence. -/
theorem exists_weak_limit_subseq_of_isTight {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (hμ : IsTightSequence μ) :
    ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have heq : {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ Set.range μ} =
      Set.range fun n ↦ (μ n : Measure X) := by ext m; simp
  have hcpt : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet
      (heq ▸ (isTightSequence_iff_isTightMeasureSet μ).mp hμ)
  obtain ⟨ν, -, φ, hφ, htend⟩ :=
    hcpt.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨ν, φ, hφ, htend⟩

/-- **Lévy's continuity theorem (`\label{levycont}`)**: if the characteristic functions of a
sequence $\{\mu_n\}$ on a finite-dimensional real inner product space converge pointwise to
$\varphi$, then weak convergence of $\{\mu_n\}$, tightness of $\{\mu_n\}$, representability of
$\varphi$ as a characteristic function, continuity of $\varphi$, and continuity of $\varphi$ at
$0$ are pairwise equivalent. -/
theorem levy_continuity_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (φ : E → ℂ)
    (hconv : ∀ t : E, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop (𝓝 (φ t))) :
    List.TFAE [
      ∃ μ₀ : ProbabilityMeasure E, Tendsto μ atTop (𝓝 μ₀),
      IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure E)),
      ∃ μ₀ : ProbabilityMeasure E, φ = charFun (μ₀ : Measure E),
      Continuous φ,
      ContinuousAt φ 0] := by
  tfae_have 1 → 3 := fun ⟨μ₀, hμ₀⟩ ↦ ⟨μ₀, funext fun t ↦ tendsto_nhds_unique (hconv t)
    ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ₀) t)⟩
  tfae_have 3 → 4 := fun ⟨_, hφ⟩ ↦ hφ ▸ continuous_charFun
  tfae_have 4 → 5 := fun hφ ↦ hφ.continuousAt
  tfae_have 5 → 2 := fun hφ0 ↦ isTightMeasureSet_of_tendsto_charFun hφ0 hconv
  tfae_have 2 → 1 := fun htight ↦ by
    have heq : {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range μ} =
        Set.range fun n ↦ (μ n : Measure E) := by ext m; simp
    have hcpt : IsCompact (closure (Set.range μ)) :=
      isCompact_closure_of_isTightMeasureSet (heq ▸ htight)
    obtain ⟨μ₀, -, ψ, hψ, htend⟩ :=
      hcpt.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
    have hφ_eq (t : E) : φ t = charFun (μ₀ : Measure E) t :=
      tendsto_nhds_unique ((hconv t).comp hψ.tendsto_atTop)
        ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend) t)
    exact ⟨μ₀, ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
      simpa only [hφ_eq t] using hconv t⟩
  tfae_finish

/-- Every weakly convergent sequence of Borel probability measures on $\mathbb{R}^2$ has a tight
range. -/
theorem isTightMeasureSet_range_of_tendsto {μ : ℕ → ProbabilityMeasure R2}
    {ν : ProbabilityMeasure R2} (hμ : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure R2)) := by
  have hcpt : IsCompact (insert ν (Set.range μ)) := hμ.isCompact_insert_range
  have hsub : Set.range (fun n ↦ (μ n : Measure R2)) ⊆
      {((σ : ProbabilityMeasure R2) : Measure R2) | σ ∈ insert ν (Set.range μ)} := by
    rintro _ ⟨n, rfl⟩
    exact ⟨μ n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩
  exact (isTightMeasureSet_of_isCompact_closure (S := insert ν (Set.range μ))
    (by rw [hcpt.isClosed.closure_eq]; exact hcpt)).subset hsub

/-! ### 2. Second moment bounds, tightness, and goodness of Regularization II -/

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let F : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (τ : ℂ))
  have hF_d : ∀ τ ∈ Set.uIcc 0 θ, HasDerivWithinAt F (Complex.I * F τ) (Set.uIcc 0 θ) τ :=
    fun τ _ ↦ by
      have ha : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I τ := by
        simpa using (hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I
      exact ((Complex.hasDerivAt_exp _).comp τ ha).hasDerivWithinAt.congr_deriv
        (by dsimp [F]; ring)
  have hF_bd : ∀ τ ∈ Set.uIcc 0 θ, ‖Complex.I * F τ‖ ≤ 1 := fun τ _ ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simpa [F] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d hF_bd
    (convex_uIcc 0 θ) Set.left_mem_uIcc Set.right_mem_uIcc

private lemma norm_cexp_I_two_pi_inner (t η : R2) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * (2 * (Real.pi : ℂ) * (⟪t, η⟫_ℝ : ℂ))).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma integrable_cexp_two_pi (μ : Measure R2) [IsFiniteMeasure μ] (t : R2) :
    Integrable (fun η : R2 ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η ↦ (norm_cexp_I_two_pi_inner t η).le)

private lemma cexp_two_pi_sub_norm (t s η : R2) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) -
      Complex.exp (Complex.I * (2 * Real.pi * ⟪s, η⟫_ℝ))‖ ≤
      2 * Real.pi * ‖t - s‖ * ‖η‖ := by
  have hfact : Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) -
      Complex.exp (Complex.I * (2 * Real.pi * ⟪s, η⟫_ℝ)) =
      Complex.exp (Complex.I * (2 * Real.pi * ⟪s, η⟫_ℝ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * ⟪t - s, η⟫_ℝ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_left]; congr 2; push_cast; ring
  rw [hfact, norm_mul, norm_cexp_I_two_pi_inner s η, one_mul]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * ⟪t - s, η⟫_ℝ : ℝ) : ℂ)) - 1‖
      ≤ |2 * Real.pi * ⟪t - s, η⟫_ℝ| := norm_cexp_I_mul_sub_one_le _
    _ = 2 * Real.pi * |⟪t - s, η⟫_ℝ| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
    _ ≤ 2 * Real.pi * (‖t - s‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (t - s) η) Real.two_pi_pos.le
    _ = 2 * Real.pi * ‖t - s‖ * ‖η‖ := by ring

namespace CrossingCorrelator

section SecondMoments

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Second moment of the first coordinate of `G.rescaledMeasure`:
$\int \eta_0^2 \, d\nu = \omega_2 / \Delta^2$. -/
theorem rescaledMeasure_fst_sq_integral :
    (∫ η : R2, η 0 ^ 2 ∂(G.rescaledMeasure : Measure R2)) = G.pureMoment 2 / Δ ^ 2 := by
  have hm : Measurable (fun η : R2 ↦ η 0 ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.pow_const 2
  rw [G.toMeasure_rescaledMeasure,
    integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hm.aestronglyMeasurable]
  have heq : (fun h : R2 ↦ (Δ⁻¹ • h) 0 ^ 2) = fun h : R2 ↦ (Δ ^ 2)⁻¹ * h 0 ^ 2 := by
    ext h; simp [PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [heq, integral_const_mul, ← G.pureMoment_eq 2, div_eq_inv_mul]

/-- Second moment of the second coordinate of `G.rescaledMeasure`:
$\int \eta_1^2 \, d\nu = \omega_2 / \Delta^2$. -/
theorem rescaledMeasure_snd_sq_integral :
    (∫ η : R2, η 1 ^ 2 ∂(G.rescaledMeasure : Measure R2)) = G.pureMoment 2 / Δ ^ 2 := by
  rw [← G.rescaledMeasure_fst_sq_integral]
  conv_lhs => rw [← G.rescaledMeasure_chiral]
  have hm : Measurable (fun η : R2 ↦ η 1 ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.pow_const 2
  rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
  simp

theorem integrable_fst_sq_rescaledMeasure :
    Integrable (fun η : R2 ↦ η 0 ^ 2) (G.rescaledMeasure : Measure R2) := by
  have hm : Measurable (fun η : R2 ↦ η 0 ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.pow_const 2
  rw [G.toMeasure_rescaledMeasure,
    integrable_map_measure hm.aestronglyMeasurable
      (continuous_const_smul Δ⁻¹).measurable.aemeasurable]
  have heq : (fun h : R2 ↦ h 0 ^ 2) ∘ (fun h : R2 ↦ Δ⁻¹ • h) =
      fun h : R2 ↦ (Δ ^ 2)⁻¹ * h 0 ^ 2 := by
    ext h; simp [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [heq]
  exact ((by simpa using G.integrable_moment 2 0 :
    Integrable (fun h : R2 ↦ h 0 ^ 2) (G.baseMeasure : Measure R2))).const_mul _

theorem integrable_snd_sq_rescaledMeasure :
    Integrable (fun η : R2 ↦ η 1 ^ 2) (G.rescaledMeasure : Measure R2) := by
  conv_rhs => rw [← G.rescaledMeasure_chiral]
  have hm : Measurable (fun η : R2 ↦ η 1 ^ 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.pow_const 2
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_chiralSwap.aemeasurable]
  simpa [Function.comp_def] using G.integrable_fst_sq_rescaledMeasure

theorem rescaledMeasure_fst_integral :
    (∫ η : R2, η 0 ∂(G.rescaledMeasure : Measure R2)) = (Real.sqrt 2)⁻¹ := by
  have hm : Measurable (fun η : R2 ↦ η 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  rw [G.toMeasure_rescaledMeasure,
    integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hm.aestronglyMeasurable]
  have h0 : ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
    simpa [G.pureMoment_eq 1] using G.pureMoment_one
  simp only [PiLp.smul_apply, smul_eq_mul, integral_const_mul, h0, div_eq_mul_inv]
  rw [← mul_assoc, inv_mul_cancel₀ G.dim_pos.ne', one_mul]

theorem integrable_fst_rescaledMeasure :
    Integrable (fun η : R2 ↦ η 0) (G.rescaledMeasure : Measure R2) := by
  have hm : Measurable (fun η : R2 ↦ η 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  rw [G.toMeasure_rescaledMeasure,
    integrable_map_measure hm.aestronglyMeasurable
      (continuous_const_smul Δ⁻¹).measurable.aemeasurable]
  have h0 : Integrable (fun h : R2 ↦ h 0) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 1 0
  simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using h0.const_mul Δ⁻¹

/-- Uniform second-moment upper bound $\int \eta_j^2 \, d\nu \le \omega_2^{(+)}(\Delta)/\Delta^2$
for both $j \in \{0, 1\}$. -/
theorem rescaledMeasure_second_moment_le :
    (∫ η : R2, η 0 ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤ omega2Plus Δ / Δ ^ 2 ∧
      (∫ η : R2, η 1 ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤ omega2Plus Δ / Δ ^ 2 := by
  rw [G.rescaledMeasure_fst_sq_integral, G.rescaledMeasure_snd_sq_integral]
  have h := div_le_div_of_nonneg_right G.pureMoment_two_bounds.2 (sq_nonneg Δ)
  exact ⟨h, h⟩

/-- Explicit Euclidean Lipschitz bound
$\|\phi_{\nu}(\boldsymbol{t}) - \phi_{\nu}(\boldsymbol{s})\| \le
2\pi \sqrt{2} \|\boldsymbol{t} - \boldsymbol{s}\|$ for every crossing correlator. -/
theorem norm_charFunRescaled_sub_le (t s : R2) :
    ‖G.charFunRescaled t - G.charFunRescaled s‖ ≤ 2 * Real.pi * Real.sqrt 2 * ‖t - s‖ := by
  have hint0 := G.integrable_fst_rescaledMeasure
  have hint1 : Integrable (fun η : R2 ↦ η 1) (G.rescaledMeasure : Measure R2) := by
    have hm : Measurable (fun η : R2 ↦ η 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    conv_rhs => rw [← G.rescaledMeasure_chiral]
    rw [integrable_map_measure hm.aestronglyMeasurable measurable_chiralSwap.aemeasurable]
    simpa [Function.comp_def] using hint0
  have hm0 := G.rescaledMeasure_fst_integral
  have hm1 : ∫ η : R2, η 1 ∂(G.rescaledMeasure : Measure R2) = (Real.sqrt 2)⁻¹ := by
    have hm : Measurable (fun η : R2 ↦ η 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    conv_lhs => rw [← G.rescaledMeasure_chiral]
    rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
    simpa using hm0
  have hint_t := integrable_cexp_two_pi (G.rescaledMeasure : Measure R2) t
  have hint_s := integrable_cexp_two_pi (G.rescaledMeasure : Measure R2) s
  rw [G.charFunRescaled_def, G.charFunRescaled_def, ← integral_sub hint_t hint_s]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ η : R2 ∂(G.rescaledMeasure : Measure R2),
      ‖Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) -
        Complex.exp (Complex.I * (2 * Real.pi * ⟪s, η⟫_ℝ))‖ ≤
        2 * Real.pi * ‖t - s‖ * (η 0 + η 1) := by
    filter_upwards [mem_ae_iff.mpr G.rescaledMeasure_support_nonneg] with η hη
    rw [mem_nonnegQuadrant_iff] at hη
    have hnorm_η : ‖η‖ ≤ η 0 + η 1 := by
      rw [r2_norm_eq]
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg hη.1 hη.2, by nlinarith [hη.1, hη.2]⟩
    exact (cexp_two_pi_sub_norm t s η).trans
      (mul_le_mul_of_nonneg_left hnorm_η (by positivity [Real.two_pi_pos]))
  have hsum : (∫ η : R2, 2 * Real.pi * ‖t - s‖ * (η 0 + η 1)
        ∂(G.rescaledMeasure : Measure R2)) =
      2 * Real.pi * ‖t - s‖ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) := by
    rw [integral_const_mul, integral_add hint0 hint1, hm0, hm1]
  refine (integral_mono_ae (hint_t.sub hint_s).norm
    ((hint0.add hint1).const_mul (2 * Real.pi * ‖t - s‖)) hpt).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [hsum]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp [h2ne]; rw [hsq]; ring

end SecondMoments

end CrossingCorrelator

/-- For any dimension sequence $\Delta_n > 0$ tending to $+\infty$, $\omega_2^{(+)}(\Delta_n) /
\Delta_n^2$ is uniformly bounded above by a constant $C > 0$. -/
theorem rescaledMeasure_second_moment_uniform_le {Δ : ℕ → ℝ} (hΔ_pos : ∀ n, 0 < Δ n)
    (hΔ_tend : Tendsto Δ atTop atTop) :
    ∃ C > 0, ∀ n, omega2Plus (Δ n) / (Δ n) ^ 2 ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hΔ_tend.eventually_ge_atTop (1 : ℝ))
  let vals : Finset ℝ :=
    insert 2 ((Finset.range N).image fun i ↦ omega2Plus (Δ i) / (Δ i) ^ 2)
  refine ⟨vals.max' (Finset.insert_nonempty _ _), lt_of_lt_of_le (by norm_num)
    (Finset.le_max' vals 2 (Finset.mem_insert_self _ _)), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact Finset.le_max' vals _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  · have hΔ1 : 1 ≤ Δ n := hN n hn
    have hbd := (omega2Plus_sub_asymptotic_bounds (hΔ_pos n)).2
    have h1 : 3 / (4 * Δ n) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 1 / (8 * (Δ n) ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) (by nlinarith)
    exact (by linarith : omega2Plus (Δ n) / (Δ n) ^ 2 ≤ 2).trans
      (Finset.le_max' vals 2 (Finset.mem_insert_self _ _))

/-- **Tightness on explicit squares (`\label{prop:tight}`)**: given $\varepsilon > 0$ and a
uniform second-moment bound $C > 0$, the compact square
$K_\varepsilon = [0, 2\sqrt{C/\varepsilon}]^2 \subset \mathbb{R}^2_+$ captures mass at least
$1 - \varepsilon/2$ for all $n \in \mathbb{N}$. -/
theorem rescaledMeasure_tight_square_bound {Δ : ℕ → ℝ} (G : ∀ n, CrossingCorrelator (Δ n))
    {C : ℝ} (hC_pos : 0 < C) (hC : ∀ n, omega2Plus (Δ n) / (Δ n) ^ 2 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set R2, IsCompact K ∧ K ⊆ NonnegQuadrant ∧
      ∀ n : ℕ, ((G n).rescaledMeasure : Measure R2) Kᶜ ≤ ENNReal.ofReal (ε / 2) ∧
        ((G n).rescaledMeasure : Measure R2) Kᶜ < ENNReal.ofReal ε := by
  set R : ℝ := 2 * Real.sqrt (C / ε)
  have hR_pos : 0 < R := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hC_pos hε))
  have hR_sq : R ^ 2 = 4 * C / ε := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt (div_pos hC_pos hε).le]; ring
  let K : Set R2 := {p : R2 | p 0 ∈ Set.Icc 0 R ∧ p 1 ∈ Set.Icc 0 R}
  have hK_cl : IsClosed K :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hK_cpt : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hK_cl ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * R, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, r2_norm_eq]
    have h0 : p 0 ^ 2 ≤ R ^ 2 := by nlinarith [hp.1.1, hp.1.2, hR_pos]
    have h1 : p 1 ^ 2 ≤ R ^ 2 := by nlinarith [hp.2.1, hp.2.2, hR_pos]
    exact (Real.sqrt_le_sqrt (by nlinarith [hR_pos] : p 0 ^ 2 + p 1 ^ 2 ≤ (2 * R) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  refine ⟨K, hK_cpt, fun _ hp ↦ mem_nonnegQuadrant_iff.mpr ⟨hp.1.1, hp.2.1⟩, fun n ↦ ?_⟩
  let μ : Measure R2 := ((G n).rescaledMeasure : Measure R2)
  have hsub : Kᶜ ⊆ NonnegQuadrantᶜ ∪ ({η : R2 | R ^ 2 ≤ η 0 ^ 2} ∪
      {η : R2 | R ^ 2 ≤ η 1 ^ 2}) := by
    intro η hη
    by_cases hnn : η ∈ NonnegQuadrant
    · rw [mem_nonnegQuadrant_iff] at hnn; right; by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
      exact hη ⟨⟨hnn.1, le_of_not_gt fun _ ↦ (by nlinarith [hR_pos] : R ^ 2 ≤ η 0 ^ 2).not_gt
        hcon.1⟩, ⟨hnn.2, le_of_not_gt fun _ ↦ (by nlinarith [hR_pos] : R ^ 2 ≤ η 1 ^ 2).not_gt
          hcon.2⟩⟩
    · exact Or.inl hnn
  have hm0 : μ.real {η : R2 | R ^ 2 ≤ η 0 ^ 2} ≤ ε / 4 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun η ↦ sq_nonneg (η 0))
      (G n).integrable_fst_sq_rescaledMeasure (R ^ 2)
    have hdiv : μ.real {η : R2 | R ^ 2 ≤ η 0 ^ 2} ≤ C / R ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hR_pos)).mpr
        (hmk.trans ((G n).rescaledMeasure_second_moment_le.1.trans (hC n)))
    refine hdiv.trans_eq ?_; rw [hR_sq]; field_simp [hC_pos.ne', hε.ne']
  have hm1 : μ.real {η : R2 | R ^ 2 ≤ η 1 ^ 2} ≤ ε / 4 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun η ↦ sq_nonneg (η 1))
      (G n).integrable_snd_sq_rescaledMeasure (R ^ 2)
    have hdiv : μ.real {η : R2 | R ^ 2 ≤ η 1 ^ 2} ≤ C / R ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hR_pos)).mpr
        (hmk.trans ((G n).rescaledMeasure_second_moment_le.2.trans (hC n)))
    refine hdiv.trans_eq ?_; rw [hR_sq]; field_simp [hC_pos.ne', hε.ne']
  have hle : μ Kᶜ ≤ ENNReal.ofReal (ε / 2) := by
    calc μ Kᶜ
        ≤ μ (NonnegQuadrantᶜ ∪ ({η : R2 | R ^ 2 ≤ η 0 ^ 2} ∪
            {η : R2 | R ^ 2 ≤ η 1 ^ 2})) := measure_mono hsub
      _ ≤ μ NonnegQuadrantᶜ +
            (μ {η : R2 | R ^ 2 ≤ η 0 ^ 2} + μ {η : R2 | R ^ 2 ≤ η 1 ^ 2}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = ENNReal.ofReal (μ.real {η : R2 | R ^ 2 ≤ η 0 ^ 2}) +
            ENNReal.ofReal (μ.real {η : R2 | R ^ 2 ≤ η 1 ^ 2}) := by
          rw [(G n).rescaledMeasure_support_nonneg, zero_add,
            ofReal_measureReal, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add (ENNReal.ofReal_le_ofReal hm0) (ENNReal.ofReal_le_ofReal hm1)
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact ⟨hle, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩

/-- **Sequential tightness of Regularization II (`\label{tightnessofmeasuresequence}`)**:
every sequence of rescaled OPE measures with $\Delta_n \to \infty$ is tight. -/
theorem rescaledMeasure_isTightSequence {Δ : ℕ → ℝ} (hΔ_tend : Tendsto Δ atTop atTop)
    (G : ∀ n, CrossingCorrelator (Δ n)) : IsTightSequence (fun n ↦ (G n).rescaledMeasure) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    rescaledMeasure_second_moment_uniform_le (fun n ↦ (G n).dim_pos) hΔ_tend
  intro ε hε
  obtain ⟨K, hKc, _, htail⟩ := rescaledMeasure_tight_square_bound G hC_pos hC hε
  exact ⟨K, 0, hKc, fun n _ ↦ (htail n).2⟩

/-- Tightness as a set (`IsTightMeasureSet`) of any rescaled OPE measure sequence with
$\Delta_n \to \infty$. -/
theorem rescaledMeasure_isTight {Δ : ℕ → ℝ} (hΔ_tend : Tendsto Δ atTop atTop)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    IsTightMeasureSet (Set.range fun n ↦ ((G n).rescaledMeasure : Measure R2)) :=
  (isTightSequence_iff_isTightMeasureSet _).mp (rescaledMeasure_isTightSequence hΔ_tend G)

/-- Tightness of `(H.corr n).rescaledMeasure` along any heavying sequence `H`. -/
theorem HeavyingSequence.rescaledMeasure_isTight (H : HeavyingSequence) :
    IsTightMeasureSet (Set.range fun n ↦ ((H.corr n).rescaledMeasure : Measure R2)) :=
  Papers.arxiv_2603_28853.rescaledMeasure_isTight H.dim_tendsto H.corr

/-- **Goodness of Regularization II (`\label{prop:goodnesspreview}` (ii))**: `rescaledMeasureReg Δ`
is a good regularization into `ProbabilityMeasure R2`. -/
theorem isGoodRegularization_rescaledMeasureReg (Δ : ℕ → ℝ) :
    IsGoodRegularization Δ (ProbabilityMeasure R2) (rescaledMeasureReg Δ) := by
  rw [isGoodRegularization_iff]
  refine ⟨inferInstance, fun _ hΔ_tend G ↦ ?_⟩
  have heq : {((ν : ProbabilityMeasure R2) : Measure R2) |
        ν ∈ Set.range ((rescaledMeasureReg Δ).regulatedSeq G)} =
      Set.range fun n ↦ ((G n).rescaledMeasure : Measure R2) := by
    ext m; simp [Regularization.regulatedSeq_apply, rescaledMeasureReg_map]
  exact isCompact_closure_of_isTightMeasureSet (heq ▸ rescaledMeasure_isTight hΔ_tend G)

/-- Every heavying sequence admits a weakly convergent subsequence of rescaled OPE measures. -/
theorem exists_rescaledMeasure_tendsto_subseq (H : HeavyingSequence) :
    ∃ (ν : ProbabilityMeasure R2) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν) :=
  exists_weak_limit_subseq_of_isTight (fun n ↦ (H.corr n).rescaledMeasure)
    (rescaledMeasure_isTightSequence H.dim_tendsto H.corr)

/-- Continuous embedding sending a probability measure $\nu \in \mathcal{P}(\mathbb{R}^2)$ to
its characteristic function $\phi_\nu \in C(\mathbb{R}^2, \mathbb{C})$. -/
noncomputable def charFunClassicalMap (ν : ProbabilityMeasure R2) : C(R2, ℂ) :=
  ⟨charFunClassical ν, continuous_charFunClassical ν⟩

theorem charFunClassicalMap_def (ν : ProbabilityMeasure R2) :
    charFunClassicalMap ν = ⟨charFunClassical ν, continuous_charFunClassical ν⟩ := by rfl

@[simp, grind =] theorem charFunClassicalMap_apply (ν : ProbabilityMeasure R2) (t : R2) :
    charFunClassicalMap ν t = charFunClassical ν t := by rfl

/-- Injectivity of `charFunClassicalMap` (`\label{pointwiseconvergence1}` uniqueness). -/
theorem charFunClassicalMap_injective : Function.Injective charFunClassicalMap := by
  intro ν₁ ν₂ h
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  have ht := congrArg (fun f : C(R2, ℂ) ↦ f ((2 * Real.pi)⁻¹ • t)) h
  simp only [charFunClassicalMap_apply, charFunClassical_eq_charFun, smul_smul] at ht
  rw [mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at ht
  exact ht

/-- Uniform equicontinuity of characteristic functions for any tight family of probability
measures on $\mathbb{R}^2$. -/
theorem equicontinuous_charFunClassical_of_isTightMeasureSet {ι : Type*}
    {μ : ι → ProbabilityMeasure R2}
    (htight : IsTightMeasureSet (Set.range fun i ↦ (μ i : Measure R2))) :
    Equicontinuous (fun i t ↦ charFunClassical (μ i) t) := by
  refine UniformEquicontinuous.equicontinuous ?_
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨K, hKc, hK_bd⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  set δ : ℝ := ε / (4 * (2 * Real.pi * R' + 1))
  refine ⟨δ, div_pos hε (by positivity [Real.two_pi_pos]), fun s t hst i ↦ ?_⟩
  rw [dist_eq_norm, charFunClassical_def, charFunClassical_def]
  have hs_i := integrable_cexp_two_pi (μ i : Measure R2) s
  have ht_i := integrable_cexp_two_pi (μ i : Measure R2) t
  let g : R2 → ℝ := fun η ↦
    ‖Complex.exp (Complex.I * (2 * Real.pi * ⟪s, η⟫_ℝ)) -
      Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))‖
  have hg_int : Integrable g (μ i : Measure R2) := (hs_i.sub ht_i).norm
  rw [← integral_sub hs_i ht_i]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  change ∫ η : R2, g η ∂(μ i : Measure R2) < ε
  rw [← integral_add_compl hKc.measurableSet hg_int]
  have hK_int : ∫ η in K, g η ∂(μ i : Measure R2) ≤ 2 * Real.pi * ‖s - t‖ * R' := by
    refine (setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn
      hKc.measurableSet fun η hη ↦ (cexp_two_pi_sub_norm s t η).trans
        (mul_le_mul_of_nonneg_left ((hR η hη).trans (le_max_left R 0))
          (by positivity [Real.two_pi_pos]))).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hm1 : (μ i : Measure R2).real K ≤ 1 := by
      simpa [measureReal_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (μ i : Measure R2) K ≤ 1)
    exact mul_le_of_le_one_left (by positivity [Real.two_pi_pos]) hm1
  have hKc_int : ∫ η in Kᶜ, g η ∂(μ i : Measure R2) ≤ ε / 2 := by
    have hpt : ∀ η ∈ Kᶜ, g η ≤ 2 := fun η _ ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_cexp_I_two_pi_inner s η, norm_cexp_I_two_pi_inner t η]; norm_num
    refine (setIntegral_mono_on hg_int.integrableOn (integrable_const (2 : ℝ)).integrableOn
      hKc.measurableSet.compl hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hmr : (μ i : Measure R2).real Kᶜ ≤ ε / 4 := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_bd _ ⟨i, rfl⟩)
    linarith
  have hlin : 2 * Real.pi * ‖s - t‖ * R' < ε / 2 := by
    rw [dist_eq_norm] at hst
    calc 2 * Real.pi * ‖s - t‖ * R'
        ≤ (2 * Real.pi * R' + 1) * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
      _ < (2 * Real.pi * R' + 1) * δ :=
          mul_lt_mul_of_pos_left hst (by positivity [Real.two_pi_pos])
      _ = ε / 4 := by dsimp [δ]; field_simp [(by positivity [Real.two_pi_pos] :
          2 * Real.pi * R' + 1 ≠ 0)]
      _ < ε / 2 := by linarith
  linarith

/-- Equicontinuity of the characteristic functions of a rescaled OPE measure sequence with
$\Delta_n \to \infty$ (`\label{pointwiseconvergence1}`). -/
theorem equicontinuous_charFunRescaled {Δ : ℕ → ℝ} (hΔ_tend : Tendsto Δ atTop atTop)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    Equicontinuous (fun n t ↦ (G n).charFunRescaled t) := by
  simpa only [CrossingCorrelator.charFunRescaled_eq_charFunClassical] using
    equicontinuous_charFunClassical_of_isTightMeasureSet (rescaledMeasure_isTight hΔ_tend G)

/-- Continuity of `charFunClassicalMap : ProbabilityMeasure R2 → C(R2, ℂ)` from weak convergence
to compact-open convergence. -/
theorem continuous_charFunClassicalMap : Continuous charFunClassicalMap := by
  rw [continuous_iff_seqContinuous]
  intro μ ν hμ
  have heq := equicontinuous_charFunClassical_of_isTightMeasureSet
    (isTightMeasureSet_range_of_tendsto hμ)
  have hpi : Tendsto (fun n t ↦ charFunClassical (μ n) t) atTop (𝓝 (charFunClassical ν)) := by
    rw [tendsto_pi_nhds]; intro t
    simpa only [charFunClassical_eq_charFun] using
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ) ((2 * Real.pi) • t)
  have hu := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (𝔖 := {K : Set R2 | IsCompact K})
    (fun _ hK ↦ hK) (Set.eq_univ_iff_forall.mpr fun x ↦
      Set.mem_sUnion_of_mem (Set.mem_singleton x) isCompact_singleton)
    (fun K _ ↦ heq.equicontinuousOn K) atTop (charFunClassical ν)).mpr hpi
  exact (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := R2)
    (β := ℂ)).isInducing.tendsto_nhds_iff.mpr hu

/-- **Goodness of the characteristic-function regularization**: `charFunRescaledReg Δ` is a good
regularization into $C(\mathbb{R}^2, \mathbb{C})$. -/
theorem isGoodRegularization_charFunRescaledReg (Δ : ℕ → ℝ) :
    IsGoodRegularization Δ C(R2, ℂ) (charFunRescaledReg Δ) := by
  have : MetrizableSpace C(R2, ℂ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  rw [isGoodRegularization_iff]
  refine ⟨inferInstance, fun hΔ_mono hΔ_tend G ↦ ?_⟩
  have hgood := (isGoodRegularization_iff.mp (isGoodRegularization_rescaledMeasureReg Δ)).2
    hΔ_mono hΔ_tend G
  have himg_cpt : IsCompact
      (charFunClassicalMap '' closure (Set.range ((rescaledMeasureReg Δ).regulatedSeq G))) :=
    hgood.image continuous_charFunClassicalMap
  have hsub : Set.range ((charFunRescaledReg Δ).regulatedSeq G) ⊆
      charFunClassicalMap '' closure (Set.range ((rescaledMeasureReg Δ).regulatedSeq G)) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(rescaledMeasureReg Δ).regulatedSeq G n, subset_closure (Set.mem_range_self n), ?_⟩
    ext t
    simp [Regularization.regulatedSeq_apply, charFunRescaledReg_map, rescaledMeasureReg_map,
      charFunClassicalMap_apply, CrossingCorrelator.charFunRescaled_eq_charFunClassical]
  exact himg_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub himg_cpt.isClosed)

/-- Characterization of maximally heavy characteristic functions as images of maximally heavy
classical measures (`\label{prop:goodnesspreview}` (ii)). -/
theorem isMaximallyHeavyObservable_charFunRescaledReg_iff (H : HeavyingSequence) (f : C(R2, ℂ)) :
    IsMaximallyHeavyObservable H (charFunRescaledReg H.dim) f ↔
      ∃ ν : ProbabilityMeasure R2,
        IsMaximallyHeavyObservable H (rescaledMeasureReg H.dim) ν ∧
          f = charFunClassicalMap ν := by
  have : MetrizableSpace C(R2, ℂ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  rw [isMaximallyHeavyObservable_iff_subseq]
  constructor
  · rintro ⟨φ, hφ, htend⟩
    obtain ⟨ν, ψ, hψ, htend_ν⟩ := exists_weak_limit_subseq_of_isTight
      (fun k ↦ (H.corr (φ k)).rescaledMeasure)
      (rescaledMeasure_isTightSequence (H.dim_tendsto.comp hφ.tendsto_atTop)
        (fun k ↦ H.corr (φ k)))
    have htend_f : Tendsto (fun k ↦ charFunClassicalMap ((H.corr (φ (ψ k))).rescaledMeasure))
        atTop (𝓝 f) :=
      (htend.comp hψ.tendsto_atTop).congr fun k ↦ by
        ext t; simp [Regularization.regulatedSeq_apply, charFunRescaledReg_map,
          charFunClassicalMap_apply, CrossingCorrelator.charFunRescaled_eq_charFunClassical]
    refine ⟨ν, (isMaximallyHeavyObservable_iff_subseq H (rescaledMeasureReg H.dim) ν).mpr
      ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩,
      tendsto_nhds_unique htend_f ((continuous_charFunClassicalMap.tendsto ν).comp htend_ν)⟩
    simpa [Function.comp_def, Regularization.regulatedSeq_apply, rescaledMeasureReg_map]
      using htend_ν
  · rintro ⟨ν, hν, rfl⟩
    obtain ⟨φ, hφ, htend⟩ :=
      (isMaximallyHeavyObservable_iff_subseq H (rescaledMeasureReg H.dim) ν).mp hν
    exact ⟨φ, hφ, ((continuous_charFunClassicalMap.tendsto ν).comp htend).congr fun k ↦ by
      ext t; simp [Regularization.regulatedSeq_apply, rescaledMeasureReg_map,
        charFunRescaledReg_map, charFunClassicalMap_apply,
        CrossingCorrelator.charFunRescaled_eq_charFunClassical]⟩

theorem isMaximallyHeavyObservable_charFunClassicalMap_iff (H : HeavyingSequence)
    (ν : ProbabilityMeasure R2) :
    IsMaximallyHeavyObservable H (charFunRescaledReg H.dim) (charFunClassicalMap ν) ↔
      IsMaximallyHeavyObservable H (rescaledMeasureReg H.dim) ν := by
  rw [isMaximallyHeavyObservable_charFunRescaledReg_iff]
  exact ⟨fun ⟨ν', hν', heq⟩ ↦ charFunClassicalMap_injective heq ▸ hν', fun h ↦ ⟨ν, h, rfl⟩⟩

/-- Canonical equivalence between maximally heavy rescaled measures and maximally heavy
characteristic functions for any heavying sequence. -/
noncomputable def charFunClassicalMapEquiv (H : HeavyingSequence) :
    {ν : ProbabilityMeasure R2 // IsMaximallyHeavyObservable H (rescaledMeasureReg H.dim) ν} ≃
      {f : C(R2, ℂ) // IsMaximallyHeavyObservable H (charFunRescaledReg H.dim) f} where
  toFun ν := ⟨charFunClassicalMap ν.1,
    (isMaximallyHeavyObservable_charFunClassicalMap_iff H ν.1).mpr ν.2⟩
  invFun f :=
    ⟨Classical.choose ((isMaximallyHeavyObservable_charFunRescaledReg_iff H f.1).mp f.2),
      (Classical.choose_spec
        ((isMaximallyHeavyObservable_charFunRescaledReg_iff H f.1).mp f.2)).1⟩
  left_inv ν := Subtype.ext <| charFunClassicalMap_injective <| (Classical.choose_spec
    ((isMaximallyHeavyObservable_charFunRescaledReg_iff H (charFunClassicalMap ν.1)).mp
      ((isMaximallyHeavyObservable_charFunClassicalMap_iff H ν.1).mpr ν.2))).2.symm
  right_inv f := Subtype.ext <| (Classical.choose_spec
    ((isMaximallyHeavyObservable_charFunRescaledReg_iff H f.1).mp f.2)).2.symm

end Papers.arxiv_2603_28853
