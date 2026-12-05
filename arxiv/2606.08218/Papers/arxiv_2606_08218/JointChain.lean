module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08218.GPComposition
public import Papers.arxiv_2606_08218.JointDrift
public import Papers.arxiv_2606_08218.NonGaussian
public import Papers.arxiv_2606_08218.StationaryMoments

import PaperLib.MeasureTheory.Group.TranslationOverlap
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Topology.Constructions.Pi

/-!
# Joint Pairwise-Distance Ergodicity and Total-Variation Convergence of Compositional GPs

This module completes the main convergence theorem (`thm:sync_Z_convergence`), unconditional
non-Gaussianity (`prop:sync_not_gaussian`), stationary log-moment consequences
(`cor:sync_log_stationary`, `cor:sync_subcrit_d_scaling`, `rem:sync_indep_gaussian_comparison`),
and `IsGPCompositionChain` wiring (`thm:sync_v_convergence_d`) for Mark Kozdoba and Shie Mannor,
*How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs*
(`arXiv:2606.08218v1`).

## Main declarations

* `gpStepKernel`, `stationaryPairwiseDistLaw`, `stationaryPositionLaw`: the step mixture kernel
  `u ↦ 𝒩(0, R(u) ⊗ I_d)`, the unique stationary pairwise squared-distance distribution `π^u` on
  `RealizableSqDist n d`, and the stationary position distribution `π_Z`
  (`eq:sync_Z_limit_measure`).
* `stationaryPairwiseDistLaw_map_pairProj`: every `(s, t)`-marginal of `π^u` equals
  `stationaryScalarLaw r d` (`π^v`).
* `invariant_stationaryPositionLaw`, `eq_stationaryPositionLaw_of_invariant`,
  `tvDist_gpPositionKernel_pow_succ_comp_le`, `tvDist_gpPositionKernel_pow_succ_dirac_le`,
  `thm_sync_Z_convergence`: total-variation bound (`eq:sync_Z_tv_bound`), convergence to `π_Z`, and
  uniqueness on pairwise-distinct configurations (`thm:sync_Z_convergence`).
* `stationaryPositionLaw_not_gaussian`, `stationaryScalarLaw_moments`,
  `tendsto_integral_log_stationaryScalarLaw_atBot`, `stationaryPositionLaw_pair_subcrit_moments`,
  `thm_sync_v_convergence_d_isGPCompositionChain`: unconditional `prop:sync_not_gaussian`,
  `cor:sync_log_stationary`, `cor:sync_subcrit_d_scaling`, `rem:sync_indep_gaussian_comparison`,
  and `thm:sync_v_convergence_d`.

## Source correspondence

* `main.tex`:
  - Section 4: `thm:sync_v_convergence_d` (L235–249),
    `thm:sync_Z_convergence` (L265–281, `eq:sync_Z_limit_measure`, `eq:sync_Z_tv_bound`),
    `prop:sync_not_gaussian` (L290–297), `cor:sync_log_stationary` (L311–327),
    `cor:sync_subcrit_d_scaling` (L329–336), `rem:sync_indep_gaussian_comparison` (L338–353).
  - Section 7: Proof of `thm:sync_Z_convergence` (L605–662).

## Formalization Notes

* `main.tex:272-280, 644` treats `(0, ∞)^{C(n, 2)}` as the state space for `thm:sync_Z_convergence`
  assuming `R(u)` is positive definite everywhere on `(0, ∞)^{C(n, 2)}` and claiming a positive
  joint Lebesgue density on `(0, ∞)^{C(n, 2)}`, and `main.tex:271` claims uniqueness of `π_Z` on
  all of `(ℝ^d)^n`. As established in `Witnesses.lean` and `README.md#formalization-notes`, `R(u)`
  fails to be
  positive semidefinite on `(0, ∞)^{C(3, 2)}`, the realizable set has Lebesgue measure zero for
  `n ≥ d + 2`, and the diagonal law `syncDiagonalLaw` is a second invariant law on `(ℝ^d)^n`.
  Here `thm:sync_Z_convergence` is proved on the invariant realizable state space
  `RealizableSqDist n d` with uniqueness on pairwise-distinct configurations (`∀ᵐ z, Injective z`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

/-! ### 1. Step Mixture Kernel and Pairwise-Distance Ergodicity (`thm:sync_Z_convergence` Part I) -/

/-- Markov kernel mapping a realizable squared-distance vector `u : RealizableSqDist n d` to
the multi-point Gaussian step law `gpStepLaw r u.1` (`𝒩(0, R(u) ⊗ I_d)` on `(ℝ^d)^n`). -/
def gpStepKernel (r : ℝ) (n d : ℕ) :
    Kernel (RealizableSqDist n d) (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Kernel.mk (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)
    ((measurable_gpStepLaw r n d).comp measurable_subtype_coe)

theorem gpStepKernel_apply (r : ℝ) (n d : ℕ) (u : RealizableSqDist n d) :
    gpStepKernel r n d u = gpStepLaw r (n := n) (d := d) u.1 := by
  rfl

instance instIsMarkovKernel_gpStepKernel (r : ℝ) (n d : ℕ) :
    IsMarkovKernel (gpStepKernel r n d) :=
  ⟨fun u ↦ instIsProbabilityMeasure_gpStepLaw r n d u.1⟩

private lemma integrable_pow_of_drift_realizable {n d : ℕ}
    {κ : Kernel (RealizableSqDist n d) (RealizableSqDist n d)} [IsMarkovKernel κ]
    {V : RealizableSqDist n d → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (x₀ : RealizableSqDist n d) :
    ∀ i : ℕ, Integrable V ((κ ^ i) x₀) := fun i ↦ by
  induction i with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact integrable_dirac' hV.stronglyMeasurable (by simp)
  | succ i ih =>
    rw [show (κ ^ (i + 1) : Kernel (RealizableSqDist n d) (RealizableSqDist n d)) x₀ =
          κ ∘ₘ ((κ ^ i) x₀) from by rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ i) x₀,
      Measure.integrable_comp_iff hV.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hdrift x).1,
      ((ih.const_mul γ).add (integrable_const K)).mono'
        hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
    have hnorm : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; exact abs_of_nonneg (hV0 y))
    rw [Real.norm_eq_abs, hnorm, abs_of_nonneg (integral_nonneg hV0)]
    exact (hdrift x).2

private lemma jointDistKernel_drift_minorization_setup {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (L₀ L_hi θ γ K R α : ℝ) (ν : Measure (RealizableSqDist n d)),
      0 < θ ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ K ∧ 2 * K / (1 - γ) < R ∧ 0 < α ∧
      (∀ u : RealizableSqDist n d,
        Integrable (jointTentWeight L₀ L_hi θ) (jointDistKernel r n d u) ∧
        ∫ v, jointTentWeight L₀ L_hi θ v ∂(jointDistKernel r n d u) ≤
          γ * jointTentWeight L₀ L_hi θ u + K) ∧
      ProbabilityTheory.IsSmallSetDoeblinMinorized (jointDistKernel r n d)
        {u : RealizableSqDist n d | jointTentWeight L₀ L_hi θ u ≤ R} α ν := by
  obtain ⟨L₀, L_hi, θ, γ, K, _, hθ0, _, hγ0, hγ1, hK0, hdrift⟩ :=
    jointDistKernel_tent_drift_exists hr0 hd hr1 n
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set R : ℝ := 2 * K / (1 - γ) + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ 2 * K) h1γ.le]
  obtain ⟨α, hα0, ν, hmin⟩ :=
    jointDistKernel_minorized_on_sublevel hr0 hn hd L₀ L_hi hθ0 hR_ge1
  exact ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, by dsimp [R]; linarith, hα0,
    hdrift, hmin⟩

/-- Existence and uniqueness of an invariant probability measure for `jointDistKernel r n d` on
`RealizableSqDist n d` when `0 < r < r_c(d)`, `2 ≤ n`, and `1 ≤ d`. -/
theorem existsUnique_invariant_jointDistKernel {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃! μ : Measure (RealizableSqDist n d),
      IsProbabilityMeasure μ ∧ (jointDistKernel r n d).Invariant μ := by
  have _ : Nonempty (RealizableSqDist n d) := nonempty_realizableSqDist hd
  obtain ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, hR, hα0, hdrift, hmin⟩ :=
    jointDistKernel_drift_minorization_setup hr0 hr1 hn hd
  exact ProbabilityTheory.existsUnique_invariant_of_drift_minorization
    (measurable_jointTentWeight L₀ L_hi θ n d) (jointTentWeight_nonneg hθ0.le)
    hγ0 hγ1 hK0 hR hα0 hdrift hmin

/-- Unique invariant probability distribution `π^{\mathbf{u}}` on `RealizableSqDist n d` of the
joint pairwise squared-distance Markov chain `jointDistKernel r n d` in the subcritical regime
`0 < r < r_c(d)` (`2 ≤ n`, `1 ≤ d`). -/
def stationaryPairwiseDistLaw (r : ℝ) (n d : ℕ) : Measure (RealizableSqDist n d) :=
  let _ := Classical.propDecidable
  if h : 0 < r ∧ r < criticalRadius d ∧ 2 ≤ n ∧ 1 ≤ d then
    Classical.choose (existsUnique_invariant_jointDistKernel h.1 h.2.1 h.2.2.1 h.2.2.2)
  else if h1 : 1 ≤ d then
    Measure.dirac (Classical.choice (nonempty_realizableSqDist h1))
  else
    0

private lemma stationaryPairwiseDistLaw_spec {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) ∧
    (jointDistKernel r n d).Invariant (stationaryPairwiseDistLaw r n d) ∧
    (∀ μ' : Measure (RealizableSqDist n d),
      IsProbabilityMeasure μ' → (jointDistKernel r n d).Invariant μ' →
        μ' = stationaryPairwiseDistLaw r n d) ∧
    (∃ (L₀ L_hi θ : ℝ), 0 < θ ∧
      Integrable (jointTentWeight L₀ L_hi θ) (stationaryPairwiseDistLaw r n d) ∧
      (∀ (i : ℕ) (u : RealizableSqDist n d),
        Integrable (jointTentWeight L₀ L_hi θ) (((jointDistKernel r n d) ^ i) u)) ∧
      ∃ M > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (u : RealizableSqDist n d) (i : ℕ),
        ProbabilityTheory.weightedTVDist (fun v ↦ 1 + jointTentWeight L₀ L_hi θ v)
          (((jointDistKernel r n d) ^ i) u) (stationaryPairwiseDistLaw r n d) ≤
          M * (1 + jointTentWeight L₀ L_hi θ u) * ρ ^ i) := by
  let _ := Classical.propDecidable
  have hcond : 0 < r ∧ r < criticalRadius d ∧ 2 ≤ n ∧ 1 ≤ d := ⟨hr0, hr1, hn, hd⟩
  set μ := Classical.choose (existsUnique_invariant_jointDistKernel hr0 hr1 hn hd)
  have hμ_spec := Classical.choose_spec (existsUnique_invariant_jointDistKernel hr0 hr1 hn hd)
  have hdef : stationaryPairwiseDistLaw r n d = μ := by
    dsimp only [stationaryPairwiseDistLaw]
    rw [dite_eq_left hcond]
  have _ : IsProbabilityMeasure μ := hμ_spec.1.1
  obtain ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, hR, hα0, hdrift, hmin⟩ :=
    jointDistKernel_drift_minorization_setup hr0 hr1 hn hd
  rw [hdef]
  refine ⟨hμ_spec.1.1, hμ_spec.1.2, fun μ' h1 h2 ↦ hμ_spec.2 μ' ⟨h1, h2⟩, L₀, L_hi, θ, hθ0,
    (ProbabilityTheory.integrable_and_integral_le_of_drift_invariant
      (measurable_jointTentWeight L₀ L_hi θ n d) (jointTentWeight_nonneg hθ0.le)
      hγ1 hK0 hdrift hμ_spec.1.2).1,
    fun i u ↦ integrable_pow_of_drift_realizable (measurable_jointTentWeight L₀ L_hi θ n d)
      (jointTentWeight_nonneg hθ0.le) hdrift u i,
    ProbabilityTheory.weightedTVDist_pow_invariant_le_of_drift_minorization
      (measurable_jointTentWeight L₀ L_hi θ n d) (jointTentWeight_nonneg hθ0.le)
      hγ0 hγ1 hK0 hR hα0 hdrift hmin hμ_spec.1.2⟩

/-- `stationaryPairwiseDistLaw r n d` is a probability measure whenever `1 ≤ d`. -/
theorem isProbabilityMeasure_stationaryPairwiseDistLaw (r : ℝ) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) := by
  let _ := Classical.propDecidable
  by_cases h : 0 < r ∧ r < criticalRadius d ∧ 2 ≤ n ∧ 1 ≤ d
  · exact (stationaryPairwiseDistLaw_spec h.1 h.2.1 h.2.2.1 h.2.2.2).1
  · dsimp only [stationaryPairwiseDistLaw]
    rw [dite_eq_right h, dite_eq_left hd]
    infer_instance

/-- Invariance of `stationaryPairwiseDistLaw r n d` under `jointDistKernel r n d`. -/
theorem invariant_stationaryPairwiseDistLaw {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (jointDistKernel r n d).Invariant (stationaryPairwiseDistLaw r n d) :=
  (stationaryPairwiseDistLaw_spec hr0 hr1 hn hd).2.1

/-- Uniqueness of the invariant probability measure of `jointDistKernel r n d` on
`RealizableSqDist n d` in the subcritical regime `0 < r < r_c(d)`. -/
theorem eq_stationaryPairwiseDistLaw_of_invariant {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d)
    {μ : Measure (RealizableSqDist n d)} (hμ_prob : IsProbabilityMeasure μ)
    (hμ_inv : (jointDistKernel r n d).Invariant μ) :
    μ = stationaryPairwiseDistLaw r n d :=
  (stationaryPairwiseDistLaw_spec hr0 hr1 hn hd).2.2.1 μ hμ_prob hμ_inv

/-- Geometric total-variation convergence of `((jointDistKernel r n d) ^ i) u` to
`stationaryPairwiseDistLaw r n d` from every initial state `u : RealizableSqDist n d`. -/
theorem tendsto_tvDist_pow_jointDistKernel {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) (u : RealizableSqDist n d) :
    Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((jointDistKernel r n d) ^ i) u)
        (stationaryPairwiseDistLaw r n d))
      atTop (nhds 0) := by
  obtain ⟨_, _, _, L₀, L_hi, θ, hθ0, hVπ, hVn, M, _, ρ, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    stationaryPairwiseDistLaw_spec hr0 hr1 hn hd
  have _ : IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) :=
    isProbabilityMeasure_stationaryPairwiseDistLaw r n hd
  have hW1 : ∀ v : RealizableSqDist n d, 1 ≤ 1 + jointTentWeight L₀ L_hi θ v := fun v ↦ by
    linarith [jointTentWeight_nonneg (n := n) (d := d) (L₀ := L₀) (L_hi := L_hi) hθ0.le v]
  refine squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun i ↦
    (ProbabilityTheory.tvDist_le_weightedTVDist hW1
      ((integrable_const 1).add (hVn i u)) ((integrable_const 1).add hVπ)).trans (hgeom u i)) ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul
    (M * (1 + jointTentWeight L₀ L_hi θ u))

/-- Total-variation convergence of `((jointDistKernel r n d) ^ i) ∘ₘ ν_u` to
`stationaryPairwiseDistLaw r n d` for any initial probability measure `ν_u` on
`RealizableSqDist n d`. -/
theorem tendsto_tvDist_comp_jointDistKernel {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ν_u : Measure (RealizableSqDist n d)) [IsProbabilityMeasure ν_u] :
    Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((jointDistKernel r n d) ^ i) ∘ₘ ν_u)
        (stationaryPairwiseDistLaw r n d))
      atTop (nhds 0) := by
  obtain ⟨_, _, _, L₀, L_hi, θ, hθ0, hVπ, hVn, M, hM, ρ, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    stationaryPairwiseDistLaw_spec hr0 hr1 hn hd
  let π₀ := stationaryPairwiseDistLaw r n d
  have _ : IsProbabilityMeasure π₀ := isProbabilityMeasure_stationaryPairwiseDistLaw r n hd
  let g : ℕ → RealizableSqDist n d → ℝ :=
    fun i u ↦ min 2 (M * (1 + jointTentWeight L₀ L_hi θ u) * ρ ^ i)
  have hg_meas (i : ℕ) : Measurable (g i) := by
    refine measurable_const.min ?_
    exact ((measurable_const.add (measurable_jointTentWeight L₀ L_hi θ n d)).const_mul
      M).mul_const (ρ ^ i)
  have hg_nonneg (i : ℕ) (u : RealizableSqDist n d) : 0 ≤ g i u := by
    refine le_min zero_le_two ?_
    have hV0 := jointTentWeight_nonneg (n := n) (d := d) (L₀ := L₀) (L_hi := L_hi) hθ0.le u
    exact mul_nonneg (mul_nonneg hM.le (by linarith)) (pow_nonneg hρ0.le i)
  have hg_le_two (i : ℕ) (u : RealizableSqDist n d) : g i u ≤ 2 := min_le_left _ _
  have hetv_le (i : ℕ) (u : RealizableSqDist n d) :
      MeasureTheory.etvDist (((jointDistKernel r n d) ^ i) u) π₀ ≤ ENNReal.ofReal (g i u) := by
    have huniv : (((jointDistKernel r n d) ^ i) u) univ = π₀ univ := by
      rw [measure_univ, measure_univ]
    have hetv_two : MeasureTheory.etvDist (((jointDistKernel r n d) ^ i) u) π₀ ≤ 2 := by
      rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv]
      have hsup : ⨆ (B : Set (RealizableSqDist n d)) (_ : MeasurableSet B),
          (((jointDistKernel r n d) ^ i) u) B - π₀ B ≤ 1 := by
        refine iSup₂_le fun B _ ↦ tsub_le_self.trans ?_
        exact measure_mono (Set.subset_univ B) |>.trans_eq measure_univ
      calc
        2 * ⨆ (B : Set (RealizableSqDist n d)) (_ : MeasurableSet B),
            (((jointDistKernel r n d) ^ i) u) B - π₀ B ≤ 2 * 1 := mul_le_mul_right hsup 2
        _ = 2 := mul_one 2
    rcases le_total 2 (M * (1 + jointTentWeight L₀ L_hi θ u) * ρ ^ i) with h2 | h2
    · rw [show g i u = 2 from min_eq_left h2]
      simpa using hetv_two
    · rw [show g i u = M * (1 + jointTentWeight L₀ L_hi θ u) * ρ ^ i from min_eq_right h2]
      have hetv_ne_top : MeasureTheory.etvDist (((jointDistKernel r n d) ^ i) u) π₀ ≠ ⊤ :=
        (lt_of_le_of_lt hetv_two (by norm_num)).ne
      have hW1 : ∀ v : RealizableSqDist n d, 1 ≤ 1 + jointTentWeight L₀ L_hi θ v := fun v ↦ by
        linarith [jointTentWeight_nonneg (n := n) (d := d) (L₀ := L₀) (L_hi := L_hi) hθ0.le v]
      have htv := (ProbabilityTheory.tvDist_le_weightedTVDist hW1
        ((integrable_const 1).add (hVn i u)) ((integrable_const 1).add hVπ)).trans (hgeom u i)
      rw [← ENNReal.ofReal_toReal hetv_ne_top]
      exact ENNReal.ofReal_le_ofReal htv
  have hcomp_etv (i : ℕ) :
      MeasureTheory.etvDist (((jointDistKernel r n d) ^ i) ∘ₘ ν_u) π₀ ≤
        2 * ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u := by
    have huniv : (((jointDistKernel r n d) ^ i) ∘ₘ ν_u) univ = π₀ univ := by
      rw [measure_univ, measure_univ]
    refine (MeasureTheory.etvDist_le_two_mul_iff huniv).mpr fun A hA ↦ ?_
    have hpt : ∀ u : RealizableSqDist n d,
        (((jointDistKernel r n d) ^ i) u) A ≤ π₀ A + ENNReal.ofReal (g i u / 2) := fun u ↦ by
      have huniv_u : (((jointDistKernel r n d) ^ i) u) univ = π₀ univ := by
        rw [measure_univ, measure_univ]
      have hsub : 2 * ((((jointDistKernel r n d) ^ i) u) A - π₀ A) ≤
          ENNReal.ofReal (g i u) := by
        have h1 : (((jointDistKernel r n d) ^ i) u) A - π₀ A ≤
            ⨆ (B : Set (RealizableSqDist n d)) (_ : MeasurableSet B),
              (((jointDistKernel r n d) ^ i) u) B - π₀ B :=
          le_iSup₂ (f := fun B _ ↦ (((jointDistKernel r n d) ^ i) u) B - π₀ B) A hA
        calc
          2 * ((((jointDistKernel r n d) ^ i) u) A - π₀ A)
              ≤ 2 * ⨆ (B : Set (RealizableSqDist n d)) (_ : MeasurableSet B),
                  (((jointDistKernel r n d) ^ i) u) B - π₀ B := mul_le_mul_right h1 2
          _ = MeasureTheory.etvDist (((jointDistKernel r n d) ^ i) u) π₀ :=
                (MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv_u).symm
          _ ≤ ENNReal.ofReal (g i u) := hetv_le i u
      have h2eq : ENNReal.ofReal (g i u) = 2 * ENNReal.ofReal (g i u / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
      rw [h2eq] at hsub
      exact tsub_le_iff_left.mp ((ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hsub)
    change (ν_u.bind ((jointDistKernel r n d) ^ i)) A ≤ _
    rw [Measure.bind_apply hA ((jointDistKernel r n d) ^ i).aemeasurable]
    calc
      ∫⁻ u, (((jointDistKernel r n d) ^ i) u) A ∂ν_u
          ≤ ∫⁻ u, (π₀ A + ENNReal.ofReal (g i u / 2)) ∂ν_u := lintegral_mono hpt
      _ = (∫⁻ _, π₀ A ∂ν_u) + ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u :=
            lintegral_add_left measurable_const _
      _ = π₀ A + ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u := by
            rw [lintegral_const, measure_univ, mul_one]
  have htend_int : Tendsto (fun i : ℕ ↦ ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u) atTop (nhds 0) := by
    have h0 : ∫⁻ _ : RealizableSqDist n d, (0 : ℝ≥0∞) ∂ν_u = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun i ↦ ENNReal.measurable_ofReal.comp ((hg_meas i).div_const 2))
      (fun i ↦ Eventually.of_forall fun u ↦ ?_)
      (by simp [measure_univ])
      (Eventually.of_forall fun u ↦ ?_)
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hg_le_two i u])
    · have hg_tend : Tendsto (fun i : ℕ ↦ g i u / 2) atTop (nhds 0) := by
        have hzero : Tendsto (fun i : ℕ ↦ M * (1 + jointTentWeight L₀ L_hi θ u) * ρ ^ i)
            atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul
              (M * (1 + jointTentWeight L₀ L_hi θ u))
        have hmin : Tendsto (fun i : ℕ ↦ g i u) atTop (nhds 0) := by
          have hmin_cont : Continuous fun x : ℝ ↦ min (2 : ℝ) x :=
            (continuous_const (y := (2 : ℝ))).min continuous_id
          dsimp only [g]
          simpa only [Function.comp_def, min_eq_right zero_le_two] using
            hmin_cont.continuousAt.tendsto.comp hzero
        simpa only [zero_div] using hmin.div_const 2
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hg_tend
  have htend_two :
      Tendsto (fun i : ℕ ↦ (2 * ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u).toReal)
        atTop (nhds 0) := by
    have hmul : Tendsto (fun i : ℕ ↦ 2 * ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u)
        atTop (nhds 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_int (Or.inr ENNReal.ofNat_ne_top)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmul
  refine squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun i ↦ ?_) htend_two
  have hfin : 2 * ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u ≠ ⊤ := by
    have hle : ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u ≤ 1 := by
      calc
        ∫⁻ u, ENNReal.ofReal (g i u / 2) ∂ν_u ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν_u := by
              refine lintegral_mono fun u ↦ ?_
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith [hg_le_two i u])
        _ = 1 := by simp [measure_univ]
    exact ne_top_of_le_ne_top (by norm_num) (mul_le_mul_right hle 2)
  exact ENNReal.toReal_mono hfin (hcomp_etv i)

/-- Every pairwise coordinate marginal of `stationaryPairwiseDistLaw r n d` (`0 < r < r_c(d)`,
`2 ≤ n`, `1 ≤ d`) equals `stationaryScalarLaw r d`. -/
theorem stationaryPairwiseDistLaw_map_pairProj {r : ℝ} (hr0 : 0 < r) {n d : ℕ}
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) (p : PairIdx n) :
    (stationaryPairwiseDistLaw r n d).map (pairProj n d p) = stationaryScalarLaw r d := by
  let _ := isMarkovKernel_scalarChainKernel hd r
  have _ : IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) :=
    isProbabilityMeasure_stationaryPairwiseDistLaw r n hd
  have hm := measurable_pairProj n d p
  have _ : IsProbabilityMeasure ((stationaryPairwiseDistLaw r n d).map (pairProj n d p)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hinv : (scalarChainKernel r d).Invariant
      ((stationaryPairwiseDistLaw r n d).map (pairProj n d p)) := by
    rw [ProbabilityTheory.Kernel.Invariant]
    rw [Measure.bind_map hm.aemeasurable (scalarChainKernel r d).measurable.aemeasurable]
    simp_rw [← jointDistKernel_map_pairProj hr0 hd _ p]
    rw [← Measure.map_bind (jointDistKernel r n d).aemeasurable hm.aemeasurable]
    rw [(invariant_stationaryPairwiseDistLaw hr0 hr1 hn hd).def]
  exact eq_stationaryScalarLaw_of_invariant hr0 hr1 hd inferInstance hinv

/-! ### 2. Stationary Position Law and TV Convergence (`thm:sync_Z_convergence` Part II) -/

/-- Stationary limit position distribution `π_{\bar Z}` on `(ℝ^d)^n` (`eq:sync_Z_limit_measure`):
`π_{\bar Z} := ∫ 𝒩(0, R(u) ⊗ I_d) dπ^{u}(u)`. -/
def stationaryPositionLaw (r : ℝ) (n d : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (stationaryPairwiseDistLaw r n d).bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)

theorem stationaryPositionLaw_def (r : ℝ) (n d : ℕ) :
    stationaryPositionLaw r n d =
      (stationaryPairwiseDistLaw r n d).bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1) := by
  rfl

theorem stationaryPositionLaw_eq_comp (r : ℝ) (n d : ℕ) :
    stationaryPositionLaw r n d = gpStepKernel r n d ∘ₘ stationaryPairwiseDistLaw r n d := by
  rfl

instance instIsProbabilityMeasure_stationaryPositionLaw (r : ℝ) (n : ℕ) {d : ℕ}
    [Fact (1 ≤ d)] :
    IsProbabilityMeasure (stationaryPositionLaw r n d) := by
  have _ : IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) :=
    isProbabilityMeasure_stationaryPairwiseDistLaw r n Fact.out
  rw [stationaryPositionLaw_eq_comp]
  infer_instance

theorem isProbabilityMeasure_stationaryPositionLaw (r : ℝ) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (stationaryPositionLaw r n d) := by
  have _ : Fact (1 ≤ d) := ⟨hd⟩
  infer_instance

/-- Under `stationaryPositionLaw r n d`, almost every point configuration is pairwise distinct. -/
theorem stationaryPositionLaw_ae_injective {r : ℝ} (hr : 0 < r) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂(stationaryPositionLaw r n d), Function.Injective z := by
  rw [ae_iff, stationaryPositionLaw_def]
  have hset : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) | ¬ Function.Injective z} :=
    (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d))
      (κ := Fin n)).measurableSet.compl
  have hm_gp : AEMeasurable (fun u : RealizableSqDist n d ↦ gpStepLaw r (n := n) (d := d) u.1)
      (stationaryPairwiseDistLaw r n d) :=
    ((measurable_gpStepLaw r n d).comp measurable_subtype_coe).aemeasurable
  rw [Measure.bind_apply hset hm_gp]
  have hzero : ∀ u : RealizableSqDist n d,
      (gpStepLaw r (n := n) (d := d) u.1)
        {z : Fin n → EuclideanSpace ℝ (Fin d) | ¬ Function.Injective z} = 0 := fun u ↦
    ae_iff.mp (gpStepLaw_ae_injective hr hd u)
  simp [hzero]

/-- Pushing forward `stationaryPositionLaw r n d` under `stepDistMap n d u₀` recovers
`stationaryPairwiseDistLaw r n d`. -/
theorem stationaryPositionLaw_map_stepDistMap {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) (u₀ : RealizableSqDist n d) :
    (stationaryPositionLaw r n d).map (stepDistMap n d u₀) = stationaryPairwiseDistLaw r n d := by
  have _ : IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) :=
    isProbabilityMeasure_stationaryPairwiseDistLaw r n hd
  have hm_gp : AEMeasurable (fun u : RealizableSqDist n d ↦ gpStepLaw r (n := n) (d := d) u.1)
      (stationaryPairwiseDistLaw r n d) :=
    ((measurable_gpStepLaw r n d).comp measurable_subtype_coe).aemeasurable
  rw [stationaryPositionLaw_def,
    Measure.map_bind hm_gp (measurable_stepDistMap n d u₀).aemeasurable]
  have hstep : ∀ u : RealizableSqDist n d,
      (gpStepLaw r (n := n) (d := d) u.1).map (stepDistMap n d u₀) = jointDistKernel r n d u :=
    fun u ↦ by
      rw [jointDistKernel_apply]
      refine Measure.map_congr ?_
      filter_upwards [gpStepLaw_ae_injective hr0 hd u] with z hz
      rw [stepDistMap_of_injective u₀ hz, stepDistMap_of_injective u hz]
  simp_rw [hstep]
  exact (invariant_stationaryPairwiseDistLaw hr0 hr1 hn hd).def

/-- For any measure `μ` on `(ℝ^d)^n` giving full measure to `Function.Injective`, pushing one
step of `gpPositionKernel r n d` equals applying `gpStepKernel r n d` to `μ.map (stepDistMap)`. -/
theorem gpPositionKernel_comp_eq_gpStepKernel_comp {r : ℝ} {n d : ℕ}
    {μ : Measure (Fin n → EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ᵐ z ∂μ, Function.Injective z) (u₀ : RealizableSqDist n d) :
    gpPositionKernel r n d ∘ₘ μ = gpStepKernel r n d ∘ₘ (μ.map (stepDistMap n d u₀)) := by
  rw [Measure.bind_map (measurable_stepDistMap n d u₀).aemeasurable
    (gpStepKernel r n d).measurable.aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [hμ] with z hz
  rw [gpPositionKernel_apply, gpStepKernel_apply, stepDistMap_of_injective u₀ hz,
    toRealizableSqDist_val]

/-- `stationaryPositionLaw r n d` is invariant under `gpPositionKernel r n d`. -/
theorem invariant_stationaryPositionLaw {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (gpPositionKernel r n d).Invariant (stationaryPositionLaw r n d) := by
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) hd
  rw [ProbabilityTheory.Kernel.Invariant,
    gpPositionKernel_comp_eq_gpStepKernel_comp (stationaryPositionLaw_ae_injective hr0 n hd) u₀,
    stationaryPositionLaw_map_stepDistMap hr0 hr1 hn hd u₀, ← stationaryPositionLaw_eq_comp]

/-- Uniqueness of `stationaryPositionLaw r n d` among `gpPositionKernel`-invariant probability
measures giving full measure to pairwise-distinct configurations (`Function.Injective`). -/
theorem eq_stationaryPositionLaw_of_invariant {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d)
    {π' : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π']
    (hπ'_inv : (gpPositionKernel r n d).Invariant π')
    (hπ'_inj : ∀ᵐ z ∂π', Function.Injective z) :
    π' = stationaryPositionLaw r n d := by
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) hd
  have hm := measurable_stepDistMap n d u₀
  have _ : IsProbabilityMeasure (π'.map (stepDistMap n d u₀)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hinv_u : (jointDistKernel r n d).Invariant (π'.map (stepDistMap n d u₀)) := by
    rw [ProbabilityTheory.Kernel.Invariant]
    rw [Measure.bind_map hm.aemeasurable (jointDistKernel r n d).measurable.aemeasurable]
    have hstep : (fun z ↦ jointDistKernel r n d (stepDistMap n d u₀ z)) =ᵐ[π']
        fun z ↦ (gpPositionKernel r n d z).map (stepDistMap n d u₀) := by
      filter_upwards [hπ'_inj] with z hz
      rw [stepDistMap_of_injective u₀ hz, jointDistKernel_apply, gpPositionKernel_apply,
        toRealizableSqDist_val]
      refine Measure.map_congr ?_
      filter_upwards [gpStepLaw_ae_injective hr0 hd (toRealizableSqDist ⟨z, hz⟩)] with w hw
      rw [stepDistMap_of_injective _ hw, stepDistMap_of_injective u₀ hw]
    rw [Measure.bind_congr_right hstep,
      ← Measure.map_bind (gpPositionKernel r n d).aemeasurable hm.aemeasurable]
    rw [hπ'_inv.def]
  have hmap_eq := eq_stationaryPairwiseDistLaw_of_invariant hr0 hr1 hn hd inferInstance hinv_u
  calc
    π' = gpPositionKernel r n d ∘ₘ π' := hπ'_inv.def.symm
    _ = gpStepKernel r n d ∘ₘ (π'.map (stepDistMap n d u₀)) :=
          gpPositionKernel_comp_eq_gpStepKernel_comp hπ'_inj u₀
    _ = stationaryPositionLaw r n d := by rw [hmap_eq, ← stationaryPositionLaw_eq_comp]

/-- Exact representation of step `k + 1` of `gpPositionKernel r n d` via `gpStepKernel` applied to
step `k` of `jointDistKernel r n d` when `ν` gives full measure to `Function.Injective`. -/
theorem gpPositionKernel_pow_succ_comp_eq {r : ℝ} (hr0 : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) (u₀ : RealizableSqDist n d) (k : ℕ) :
    ((gpPositionKernel r n d) ^ (k + 1)) ∘ₘ ν =
      (gpStepKernel r n d) ∘ₘ (((jointDistKernel r n d) ^ k) ∘ₘ (ν.map (stepDistMap n d u₀))) := by
  let P : Measure (ℕ → Fin n → EuclideanSpace ℝ (Fin d)) :=
    TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d)
  have hZ : IsGPCompositionChain r n d ν P (fun i ω ↦ ω i) := by
    rw [isGPCompositionChain_iff]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have h_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, Function.Injective (ω i) :=
    isGPCompositionChain_ae_injective hr0 hd hν hZ
  have h_inj_k : ∀ᵐ z ∂(((gpPositionKernel r n d) ^ k) ∘ₘ ν), Function.Injective z := by
    rw [← Measure.markovChainLaw_map_eval ν (gpPositionKernel r n d) k]
    have hopen : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective z} :=
      (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d)) (κ := Fin n)).measurableSet
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable hopen).mpr
      (h_ae.mono fun ω hω ↦ hω k)
  have h_map_k : (((gpPositionKernel r n d) ^ k) ∘ₘ ν).map (stepDistMap n d u₀) =
      ((jointDistKernel r n d) ^ k) ∘ₘ (ν.map (stepDistMap n d u₀)) := by
    have hpath := isGPCompositionChain_map_realizableSqDist hr0 hd hν u₀ hZ
    have hmap := congrArg (Measure.map (fun η : ℕ → RealizableSqDist n d ↦ η k)) hpath
    have hm_path : Measurable (fun (ω : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) (i : ℕ) ↦
        stepDistMap n d u₀ (ω i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_stepDistMap n d u₀).comp (measurable_pi_apply i)
    have hcomp1 :
        ((fun η : ℕ → RealizableSqDist n d ↦ η k) ∘
            fun (ω : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) (i : ℕ) ↦ stepDistMap n d u₀ (ω i)) =
          stepDistMap n d u₀ ∘ (fun ω ↦ ω k) := rfl
    rw [Measure.map_map (measurable_pi_apply k) hm_path, hcomp1,
      ← Measure.map_map (measurable_stepDistMap n d u₀) (measurable_pi_apply k),
      Measure.markovChainLaw_map_eval, Measure.markovChainLaw_map_eval] at hmap
    exact hmap
  rw [show k + 1 = 1 + k from add_comm k 1, Kernel.pow_add _ 1 k, pow_one, ← Measure.comp_assoc]
  exact (gpPositionKernel_comp_eq_gpStepKernel_comp h_inj_k u₀).trans
    (congrArg (fun m ↦ gpStepKernel r n d ∘ₘ m) h_map_k)

/-- **Total-variation comparison bound (`eq:sync_Z_tv_bound`)** for random initial distributions
supported on pairwise-distinct configurations. -/
theorem tvDist_gpPositionKernel_pow_succ_comp_le {r : ℝ} (hr0 : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) (u₀ : RealizableSqDist n d) (k : ℕ) :
    MeasureTheory.tvDist (((gpPositionKernel r n d) ^ (k + 1)) ∘ₘ ν)
        (stationaryPositionLaw r n d) ≤
      MeasureTheory.tvDist (((jointDistKernel r n d) ^ k) ∘ₘ (ν.map (stepDistMap n d u₀)))
        (stationaryPairwiseDistLaw r n d) := by
  rw [gpPositionKernel_pow_succ_comp_eq hr0 hd hν u₀ k, stationaryPositionLaw_eq_comp]
  exact MeasureTheory.tvDist_bind_le (gpStepKernel r n d) _ _

/-- **Total-variation comparison bound (`eq:sync_Z_tv_bound`)** for every deterministic
pairwise-distinct initial configuration `z₁ : DistinctConfig n d`. -/
theorem tvDist_gpPositionKernel_pow_succ_dirac_le {r : ℝ} (hr0 : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (z₁ : DistinctConfig n d) (k : ℕ) :
    MeasureTheory.tvDist (((gpPositionKernel r n d) ^ (k + 1)) z₁.1)
        (stationaryPositionLaw r n d) ≤
      MeasureTheory.tvDist (((jointDistKernel r n d) ^ k) (toRealizableSqDist z₁))
        (stationaryPairwiseDistLaw r n d) := by
  have hν : ∀ᵐ z ∂(Measure.dirac z₁.1), Function.Injective z := by simp [z₁.2]
  have h1 := tvDist_gpPositionKernel_pow_succ_comp_le hr0 hd hν (toRealizableSqDist z₁) k
  rw [Measure.dirac_bind ((gpPositionKernel r n d) ^ (k + 1)).measurable,
    Measure.map_dirac' (measurable_stepDistMap n d _),
    stepDistMap_of_injective _ z₁.2,
    Measure.dirac_bind ((jointDistKernel r n d) ^ k).measurable] at h1
  exact h1

/-- Total-variation convergence of `((gpPositionKernel r n d) ^ i) ∘ₘ ν` to
`stationaryPositionLaw r n d` for any `ae_injective` initial probability distribution `ν`. -/
theorem tendsto_tvDist_gpPositionKernel_pow_comp {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) :
    Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((gpPositionKernel r n d) ^ i) ∘ₘ ν)
        (stationaryPositionLaw r n d))
      atTop (nhds 0) := by
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) hd
  have _ : IsProbabilityMeasure (ν.map (stepDistMap n d u₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stepDistMap n d u₀).aemeasurable).mpr
      inferInstance
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg)
    (fun k ↦ tvDist_gpPositionKernel_pow_succ_comp_le hr0 hd hν u₀ k)
    (tendsto_tvDist_comp_jointDistKernel hr0 hr1 hn hd (ν.map (stepDistMap n d u₀)))

/-- Total-variation convergence of `((gpPositionKernel r n d) ^ i) z₁.1` to
`stationaryPositionLaw r n d` from every pairwise-distinct initial point `z₁ : DistinctConfig n d`.
-/
theorem tendsto_tvDist_gpPositionKernel_pow_dirac {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) (z₁ : DistinctConfig n d) :
    Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((gpPositionKernel r n d) ^ i) z₁.1)
        (stationaryPositionLaw r n d))
      atTop (nhds 0) := by
  have hν : ∀ᵐ z ∂(Measure.dirac z₁.1), Function.Injective z := by simp [z₁.2]
  have h := tendsto_tvDist_gpPositionKernel_pow_comp hr0 hr1 hn hd hν
  simp_rw [Measure.dirac_bind ((gpPositionKernel r n d) ^ _).measurable] at h
  exact h

/-- **Main Joint Convergence Theorem (`thm:sync_Z_convergence`)** along any compositional GP chain
`IsGPCompositionChain r n d ν P Z` starting from an `ae_injective` probability measure `ν` in
the subcritical regime `0 < r < r_c(d)` (`2 ≤ n`, `1 ≤ d`):
1. The pairwise squared-distance process `u_i = stepDistMap n d u₀ (Z i)` is a Markov chain on
   `RealizableSqDist n d` with transition kernel `jointDistKernel r n d`.
2. `stationaryPairwiseDistLaw r n d` (`π^{\mathbf{u}}`) is the unique invariant probability
   distribution of `jointDistKernel r n d`, and every `(s, t)`-marginal (`s ≠ t`) equals
   `stationaryScalarLaw r d` (`π^{\mathbf{v}}`).
3. `stationaryPositionLaw r n d` (`π_{\bar Z}`) is an invariant probability distribution of
   `gpPositionKernel r n d` supported a.s. on `DistinctConfig n d`, and is unique among all
   invariant probability measures giving full measure to pairwise-distinct configurations.
4. For every depth `i ≥ 1`,
   `tvDist (P.map (Z i)) π_{\bar Z} ≤ tvDist (P.map (u (i - 1))) π^{\mathbf{u}}`
   (`eq:sync_Z_tv_bound`), and `tvDist (P.map (Z i)) π_{\bar Z} → 0` as `i → ∞`. -/
theorem thm_sync_Z_convergence {r : ℝ} {n d : ℕ} (hr0 : 0 < r) (hr1 : r < criticalRadius d)
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) (u₀ : RealizableSqDist n d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) :
    P.map (fun ω i ↦ stepDistMap n d u₀ (Z i ω)) =
      TauCeti.Probability.markovChainLaw
        (ν.map (stepDistMap n d u₀)) (jointDistKernel r n d) ∧
    IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) ∧
    (jointDistKernel r n d).Invariant (stationaryPairwiseDistLaw r n d) ∧
    (∀ μ' : Measure (RealizableSqDist n d),
      IsProbabilityMeasure μ' → (jointDistKernel r n d).Invariant μ' →
        μ' = stationaryPairwiseDistLaw r n d) ∧
    (∀ p : PairIdx n,
      (stationaryPairwiseDistLaw r n d).map (pairProj n d p) = stationaryScalarLaw r d) ∧
    IsProbabilityMeasure (stationaryPositionLaw r n d) ∧
    (∀ᵐ z ∂(stationaryPositionLaw r n d), Function.Injective z) ∧
    (gpPositionKernel r n d).Invariant (stationaryPositionLaw r n d) ∧
    (∀ π' : Measure (Fin n → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π' → (gpPositionKernel r n d).Invariant π' →
        (∀ᵐ z ∂π', Function.Injective z) → π' = stationaryPositionLaw r n d) ∧
    (∀ i : ℕ, 1 ≤ i →
      MeasureTheory.tvDist (P.map (Z i)) (stationaryPositionLaw r n d) ≤
        MeasureTheory.tvDist (P.map (fun ω ↦ stepDistMap n d u₀ (Z (i - 1) ω)))
          (stationaryPairwiseDistLaw r n d)) ∧
    Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist (P.map (Z i)) (stationaryPositionLaw r n d))
      atTop (nhds 0) := by
  have hmc_u := isGPCompositionChain_map_realizableSqDist hr0 hd hν u₀ hZ
  have hZ_eval (i : ℕ) : P.map (Z i) = ((gpPositionKernel r n d) ^ i) ∘ₘ ν := by
    rw [show Z i = (fun η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) ↦ η i) ∘
          (fun ω j ↦ Z j ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        hZ.aemeasurable,
      hZ.map_eq, Measure.markovChainLaw_map_eval]
  have hm_step : Measurable (stepDistMap n d u₀) := measurable_stepDistMap n d u₀
  have hm_path : Measurable (fun (η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) (i : ℕ) ↦
      stepDistMap n d u₀ (η i)) :=
    measurable_pi_iff.mpr fun i ↦ hm_step.comp (measurable_pi_apply i)
  have hm_u : AEMeasurable (fun ω (i : ℕ) ↦ stepDistMap n d u₀ (Z i ω)) P :=
    hm_path.comp_aemeasurable hZ.aemeasurable
  have hu_eval (k : ℕ) :
      P.map (fun ω ↦ stepDistMap n d u₀ (Z k ω)) =
        ((jointDistKernel r n d) ^ k) ∘ₘ (ν.map (stepDistMap n d u₀)) := by
    rw [show (fun ω ↦ stepDistMap n d u₀ (Z k ω)) =
          (fun η : ℕ → RealizableSqDist n d ↦ η k) ∘
            (fun ω i ↦ stepDistMap n d u₀ (Z i ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable hm_u,
      hmc_u, Measure.markovChainLaw_map_eval]
  refine ⟨hmc_u, isProbabilityMeasure_stationaryPairwiseDistLaw r n hd,
    invariant_stationaryPairwiseDistLaw hr0 hr1 hn hd,
    fun μ' h1 h2 ↦ eq_stationaryPairwiseDistLaw_of_invariant hr0 hr1 hn hd h1 h2,
    fun p ↦ stationaryPairwiseDistLaw_map_pairProj hr0 hr1 hn hd p,
    isProbabilityMeasure_stationaryPositionLaw r n hd,
    stationaryPositionLaw_ae_injective hr0 n hd,
    invariant_stationaryPositionLaw hr0 hr1 hn hd,
    fun π' h1 h2 h3 ↦ eq_stationaryPositionLaw_of_invariant hr0 hr1 hn hd h2 h3,
    fun i hi ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_eq_add_one, hZ_eval (k + 1), Nat.add_sub_cancel, hu_eval k]
    exact tvDist_gpPositionKernel_pow_succ_comp_le hr0 hd hν u₀ k
  · simp_rw [hZ_eval]
    exact tendsto_tvDist_gpPositionKernel_pow_comp hr0 hr1 hn hd hν

/-! ### 3. Unconditional Marginals and Non-Gaussianity (`prop:sync_not_gaussian`) -/

/-- **Unconditional non-Gaussianity (`prop:sync_not_gaussian`)**: for `1 ≤ d`, `2 ≤ n`, and
`0 < r < r_c(d)`, every coordinate marginal of `stationaryPositionLaw r n d` (`π_{\bar Z}`) is
`𝒩(0, I_d)`, whereas no distinct pair `(w s, w t)` (`s ≠ t`) is jointly Gaussian and `π_{\bar Z}`
itself is not jointly Gaussian. -/
theorem stationaryPositionLaw_not_gaussian {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (∀ k : Fin n, (stationaryPositionLaw r n d).map (fun w ↦ w k) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∀ {s t : Fin n}, s ≠ t →
      ¬ ProbabilityTheory.IsGaussian
        ((stationaryPositionLaw r n d).map (fun w ↦ (w s, w t)))) ∧
    ¬ ProbabilityTheory.IsGaussian (stationaryPositionLaw r n d) := by
  have _ : IsProbabilityMeasure (stationaryPairwiseDistLaw r n d) :=
    isProbabilityMeasure_stationaryPairwiseDistLaw r n hd
  let s₀ : Fin n := ⟨0, by omega⟩
  let t₀ : Fin n := ⟨1, by omega⟩
  have hst₀ : s₀ ≠ t₀ := by simp [s₀, t₀, Fin.ext_iff]
  have hres := fun {s t : Fin n} (hst : s ≠ t) ↦
    not_isGaussian_pair_of_marginal_stationaryScalarLaw hr0 hd hr1
      (stationaryPairwiseDistLaw r n d) hst
      (by
        have hm := stationaryPairwiseDistLaw_map_pairProj hr0 hr1 hn hd
          ⟨(min s t, max s t), min_lt_max.mpr hst⟩
        rwa [pairProj_def] at hm)
  dsimp only at hres
  simp_rw [← stationaryPositionLaw_def] at hres
  exact ⟨(hres hst₀).1, fun hst ↦ (hres hst).2.1, (hres hst₀).2.2 hn⟩

/-! ### 4. Unconditional Stationary Log-Moments and Null Comparison (`cor:sync_log_stationary`,
`cor:sync_subcrit_d_scaling`, `rem:sync_indep_gaussian_comparison`) -/

/-- **Unconditional stationary log-moments (`cor:sync_log_stationary`)** on
`stationaryScalarLaw`. -/
theorem stationaryScalarLaw_moments {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) :
    Integrable (fun u : PosReal ↦ |Real.log u.1|) (stationaryScalarLaw r d) ∧
    Integrable (fun u : PosReal ↦ logDriftFn r (Real.log u.1)) (stationaryScalarLaw r d) ∧
    ∫ u : PosReal, logDriftFn r (Real.log u.1) ∂(stationaryScalarLaw r d) =
      -Real.digamma ((d : ℝ) / 2) - Real.log 2 ∧
    ∫ u : PosReal, Real.log u.1 ∂(stationaryScalarLaw r d) ≤ lStar r d :=
  have _ : IsProbabilityMeasure (stationaryScalarLaw r d) :=
    isProbabilityMeasure_stationaryScalarLaw r d
  have hint := integrable_abs_log_stationaryScalarLaw hr0 hr1 hd
  have hm := stationary_log_moments hd hr0 hr1 (invariant_stationaryScalarLaw hr0 hr1 hd) hint
  ⟨hint, hm.1, hm.2.1, hm.2.2⟩

/-- Critical divergence `𝔼_{π^{\mathbf{v}}}[log u] → -∞` as `r ↑ r_c(d)`
(`cor:sync_log_stationary`). -/
theorem tendsto_integral_log_stationaryScalarLaw_atBot {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℝ ↦ ∫ u : PosReal, Real.log u.1 ∂(stationaryScalarLaw r d))
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) atBot := by
  refine tendsto_atBot.mpr fun b ↦ ?_
  have hev := (tendsto_lStar_atBot d).eventually (eventually_le_atBot b)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (criticalRadius_pos d)),
    self_mem_nhdsWithin, hev] with r hr0 hr1 hb
  exact (stationaryScalarLaw_moments hd hr0 hr1).2.2.2.trans hb

/-- Under `stationaryPositionLaw r n d` (`π_{\bar Z}`), pushing forward by `w ↦ ‖w s - w t‖ ^ 2`
(`s ≠ t`) recovers `(stationaryScalarLaw r d).map Subtype.val`. -/
theorem stationaryPositionLaw_map_pair_sqDist {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d)
    {s t : Fin n} (hst : s ≠ t) :
    (stationaryPositionLaw r n d).map (fun w ↦ ‖w s - w t‖ ^ 2) =
      (stationaryScalarLaw r d).map Subtype.val := by
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) hd
  let p : PairIdx n := ⟨(min s t, max s t), min_lt_max.mpr hst⟩
  have hcomp_eq : (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖w s - w t‖ ^ 2) =ᵐ[
      stationaryPositionLaw r n d]
      (Subtype.val ∘ pairProj n d p ∘ stepDistMap n d u₀) := by
    filter_upwards [stationaryPositionLaw_ae_injective hr0 n hd] with w hw
    simp only [Function.comp_apply, pairProj_coe, stepDistMap_of_injective u₀ hw,
      toRealizableSqDist_val, pairwiseSqDist_apply, p]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    · exact absurd rfl hst
    · rw [min_eq_right hgt.le, max_eq_left hgt.le, norm_sub_rev]
  have hm_step : Measurable (stepDistMap n d u₀) := measurable_stepDistMap n d u₀
  have hm_proj : Measurable (pairProj n d p) := measurable_pairProj n d p
  rw [Measure.map_congr hcomp_eq, ← Measure.map_map measurable_subtype_coe (hm_proj.comp hm_step),
    ← Measure.map_map hm_proj hm_step,
    stationaryPositionLaw_map_stepDistMap hr0 hr1 hn hd u₀,
    stationaryPairwiseDistLaw_map_pairProj hr0 hr1 hn hd p]

/-- **Subcritical dimension scaling and persistent coordinate dependence
(`cor:sync_log_stationary`, `cor:sync_subcrit_d_scaling`, `rem:sync_indep_gaussian_comparison`)**
for every distinct coordinate pair `(w s, w t)` under `stationaryPositionLaw (lam * r_c(d)) n d`. -/
theorem stationaryPositionLaw_pair_subcrit_moments {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s t : Fin n} (hst : s ≠ t) :
    let r := lam * criticalRadius d
    let E := EuclideanSpace ℝ (Fin d)
    Integrable (fun w ↦ |Real.log (‖w s - w t‖ ^ 2)|) (stationaryPositionLaw r n d) ∧
    ∫ w, Real.log (‖w s - w t‖ ^ 2) ∂(stationaryPositionLaw r n d) ≤
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) ∧
    Real.log (lam ^ 2 * alphaLambda lam) < 0 ∧
    (stationaryPositionLaw r n d).map (fun w ↦ (w s, w t)) ≠
      (ProbabilityTheory.stdGaussian E).prod (ProbabilityTheory.stdGaussian E) := by
  intro r E
  have hr0 : 0 < r := mul_pos hlam.1 (criticalRadius_pos d)
  have hr1 : r < criticalRadius d := by nlinarith [hlam.2, criticalRadius_pos d]
  have _ : IsProbabilityMeasure (stationaryScalarLaw r d) :=
    isProbabilityMeasure_stationaryScalarLaw r d
  have _ : IsProbabilityMeasure (stationaryPositionLaw r n d) :=
    isProbabilityMeasure_stationaryPositionLaw r n hd
  have hm_sq : Measurable (fun w : Fin n → E ↦ ‖w s - w t‖ ^ 2) :=
    ((continuous_apply s).sub (continuous_apply t)).norm.pow 2 |>.measurable
  have hm_abs : Measurable (fun x : ℝ ↦ |Real.log x|) :=
    continuous_abs.measurable.comp Real.measurable_log
  have hmap_sq := stationaryPositionLaw_map_pair_sqDist hr0 hr1 hn hd hst
  have hint_abs_val : Integrable (fun x : ℝ ↦ |Real.log x|)
      ((stationaryScalarLaw r d).map Subtype.val) :=
    (integrable_map_measure hm_abs.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mpr (integrable_abs_log_stationaryScalarLaw hr0 hr1 hd)
  have hint_abs : Integrable (fun w : Fin n → E ↦ |Real.log (‖w s - w t‖ ^ 2)|)
      (stationaryPositionLaw r n d) :=
    (integrable_map_measure hm_abs.aestronglyMeasurable hm_sq.aemeasurable).mp
      (hmap_sq ▸ hint_abs_val)
  have hlog_eq : ∫ w : Fin n → E, Real.log (‖w s - w t‖ ^ 2) ∂(stationaryPositionLaw r n d) =
      ∫ u : PosReal, Real.log u.1 ∂(stationaryScalarLaw r d) := by
    rw [← integral_map hm_sq.aemeasurable Real.measurable_log.aestronglyMeasurable, hmap_sq,
      integral_map measurable_subtype_coe.aemeasurable Real.measurable_log.aestronglyMeasurable]
  have hbound : ∫ w : Fin n → E, Real.log (‖w s - w t‖ ^ 2) ∂(stationaryPositionLaw r n d) ≤
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) := by
    rw [hlog_eq]
    exact integral_log_le_subcrit_scaling hd hlam (invariant_stationaryScalarLaw hr0 hr1 hd)
      (integrable_abs_log_stationaryScalarLaw hr0 hr1 hd)
  have hne : (stationaryPositionLaw r n d).map (fun w ↦ (w s, w t)) ≠
      (ProbabilityTheory.stdGaussian E).prod (ProbabilityTheory.stdGaussian E) := by
    intro heq
    have hm_pair : Measurable (fun w : Fin n → E ↦ (w s, w t)) :=
      (measurable_pi_apply s).prodMk (measurable_pi_apply t)
    have hm_diff : Measurable (fun q : E × E ↦ ‖q.1 - q.2‖ ^ 2) := by fun_prop
    have hpush := congrArg (Measure.map (fun q : E × E ↦ ‖q.1 - q.2‖ ^ 2)) heq
    rw [Measure.map_map hm_diff hm_pair] at hpush
    change (stationaryPositionLaw r n d).map (fun w ↦ ‖w s - w t‖ ^ 2) = _ at hpush
    rw [hmap_sq] at hpush
    exact stationary_sqDist_ne_indep_gaussian hd hlam
      (invariant_stationaryScalarLaw hr0 hr1 hd)
      (integrable_abs_log_stationaryScalarLaw hr0 hr1 hd) hpush
  exact ⟨hint_abs, hbound, log_mul_sq_alphaLambda_neg hlam, hne⟩

/-! ### 5. `thm:sync_v_convergence_d` Along `IsGPCompositionChain` -/

private lemma chiSquaredLog_ac_volume {d : ℕ} (hd : 1 ≤ d) :
    ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)) ≪ volume := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  have hchi_ac : TauCeti.Probability.chiSquaredMeasure d ≪ volume := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd_pos]
    exact withDensity_absolutelyContinuous _ _
  intro s hs
  let s' : Set ℝ := toMeasurable volume s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs'_vol : volume s' = 0 := by rwa [measure_toMeasurable]
  have himg_vol : volume (Real.exp '' s') = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume Real.differentiable_exp.differentiableOn hs'_vol
  have himg_eq : (fun x : ℝ ↦ Real.log x) ⁻¹' s' ∩ Ioi 0 = Real.exp '' s' := by
    ext x; constructor
    · rintro ⟨hx, hx0⟩; exact ⟨Real.log x, hx, Real.exp_log hx0⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨by simpa [Real.log_exp] using hy, Real.exp_pos y⟩
  have hchi_inter : (TauCeti.Probability.chiSquaredMeasure d)
      ((fun x : ℝ ↦ Real.log x) ⁻¹' s' ∩ Ioi 0) = 0 := by
    rw [himg_eq]; exact hchi_ac himg_vol
  have hchi_compl : (TauCeti.Probability.chiSquaredMeasure d) (Ioi (0 : ℝ))ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure hd_pos)
  have hchi_pre : (TauCeti.Probability.chiSquaredMeasure d)
      ((fun x : ℝ ↦ Real.log x) ⁻¹' s') = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      (TauCeti.Probability.chiSquaredMeasure d) ((fun x : ℝ ↦ Real.log x) ⁻¹' s')
          ≤ (TauCeti.Probability.chiSquaredMeasure d)
              (((fun x : ℝ ↦ Real.log x) ⁻¹' s' ∩ Ioi 0) ∪ (Ioi (0 : ℝ))ᶜ) :=
            measure_mono fun x hx ↦ by
              by_cases hx0 : x ∈ Ioi (0 : ℝ)
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr hx0
      _ ≤ (TauCeti.Probability.chiSquaredMeasure d)
              ((fun x : ℝ ↦ Real.log x) ⁻¹' s' ∩ Ioi 0) +
            (TauCeti.Probability.chiSquaredMeasure d) (Ioi (0 : ℝ))ᶜ := measure_union_le _ _
      _ = 0 := by rw [hchi_inter, hchi_compl, add_zero]
  refine le_antisymm ?_ bot_le
  calc
    ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)) s
        ≤ ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)) s' :=
          measure_mono (subset_toMeasurable volume s)
    _ = ((chiSquaredPosMeasure d).map Subtype.val) ((fun x : ℝ ↦ Real.log x) ⁻¹' s') := by
          have hlog_eq : (fun x : PosReal ↦ Real.log x.1) = Real.log ∘ Subtype.val := rfl
          rw [hlog_eq, Measure.map_apply (Real.measurable_log.comp measurable_subtype_coe) hs'_meas,
            Measure.map_apply measurable_subtype_coe (hs'_meas.preimage Real.measurable_log)]
          rfl
    _ = 0 := by rw [map_coe_chiSquaredPosMeasure hd, hchi_pre]

private lemma continuous_tvDist_scalarChainKernel {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (v : PosReal) :
    Continuous fun u : PosReal ↦
      MeasureTheory.tvDist (scalarChainKernel r d u) (scalarChainKernel r d v) := by
  let _ := isMarkovKernel_scalarChainKernel hd r
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  let χlog : Measure ℝ := (chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)
  have _ : IsProbabilityMeasure χlog :=
    (Measure.isProbabilityMeasure_map_iff
      (Real.measurable_log.comp measurable_subtype_coe).aemeasurable).mpr inferInstance
  let m : PosReal → ℝ := fun u ↦ Real.log (rbfStepVariance r u.1)
  have hm_cont : Continuous m :=
    ((continuous_rbfStepVariance r).comp continuous_subtype_val).log fun u ↦
      (rbfStepVariance_pos hr u.2).ne'
  have hlog_eq (u : PosReal) :
      (scalarChainKernel r d u).map expPosRealMeasurableEquiv.symm =
        Measure.dirac (m u) ∗ χlog := by
    have hm_step : Measurable (fun x : PosReal ↦
        (⟨rbfStepVariance r u.1 * x.1, mul_pos (rbfStepVariance_pos hr u.2) x.2⟩ : PosReal)) :=
      (measurable_const.mul measurable_subtype_coe).subtype_mk
    dsimp only [χlog]
    rw [scalarChainKernel_apply hr d u,
      Measure.map_map expPosRealMeasurableEquiv.symm.measurable hm_step,
      Measure.dirac_conv,
      show (fun x : PosReal ↦ Real.log x.1) = Real.log ∘ Subtype.val from rfl,
      Measure.map_map (measurable_const_add (m u))
        (Real.measurable_log.comp measurable_subtype_coe)]
    refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, expPosRealMeasurableEquiv_symm_apply, m,
      Real.log_mul (rbfStepVariance_pos hr u.2).ne' x.2.ne']
  have htv_eq : (fun u : PosReal ↦
        MeasureTheory.tvDist (scalarChainKernel r d u) (scalarChainKernel r d v)) =
      fun u : PosReal ↦ MeasureTheory.tvDist (Measure.dirac (m u - m v) ∗ χlog) χlog := by
    funext u
    rw [← MeasureTheory.tvDist_map_eq_of_measurableEquiv expPosRealMeasurableEquiv.symm,
      hlog_eq u, hlog_eq v, MeasureTheory.tvDist_dirac_conv_dirac_conv]
  rw [htv_eq]
  exact (MeasureTheory.continuous_tvDist_dirac_conv_of_absolutelyContinuous
    (chiSquaredLog_ac_volume hd)).comp (hm_cont.sub continuous_const)

private lemma tendsto_tvDist_comp_scalarChainKernel {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d)
    (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    Tendsto
      (fun i : ℕ ↦
        MeasureTheory.tvDist (((scalarChainKernel r d) ^ i) ∘ₘ ν) (stationaryScalarLaw r d))
      atTop (nhds 0) := by
  let _ := isMarkovKernel_scalarChainKernel hd r
  let π₀ := stationaryScalarLaw r d
  have _ : IsProbabilityMeasure π₀ := isProbabilityMeasure_stationaryScalarLaw r d
  rw [← tendsto_add_atTop_iff_nat 1]
  let f : ℕ → PosReal → ℝ := fun k u ↦
    MeasureTheory.tvDist (((scalarChainKernel r d) ^ (k + 1)) u) π₀
  have hf_cont (k : ℕ) : Continuous (f k) := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_v := Metric.continuousAt_iff.mp
      ((continuous_tvDist_scalarChainKernel hr0 hd v).continuousAt (x := v)) ε hε
    obtain ⟨δ, hδ, hball⟩ := hcont_v
    refine ⟨δ, hδ, fun {u} hdu ↦ ?_⟩
    have hu := hball hdu
    have hself : MeasureTheory.tvDist (scalarChainKernel r d v) (scalarChainKernel r d v) = 0 :=
      MeasureTheory.tvDist_self _
    rw [Real.dist_eq, hself, sub_zero, abs_of_nonneg MeasureTheory.tvDist_nonneg] at hu
    have htri1 : f k u - f k v ≤
        MeasureTheory.tvDist (((scalarChainKernel r d) ^ (k + 1)) u)
          (((scalarChainKernel r d) ^ (k + 1)) v) := by
      have := MeasureTheory.tvDist_triangle (((scalarChainKernel r d) ^ (k + 1)) u)
        (((scalarChainKernel r d) ^ (k + 1)) v) π₀
      dsimp only [f]; linarith
    have htri2 : f k v - f k u ≤
        MeasureTheory.tvDist (((scalarChainKernel r d) ^ (k + 1)) u)
          (((scalarChainKernel r d) ^ (k + 1)) v) := by
      have := MeasureTheory.tvDist_triangle (((scalarChainKernel r d) ^ (k + 1)) v)
        (((scalarChainKernel r d) ^ (k + 1)) u) π₀
      rw [MeasureTheory.tvDist_comm (((scalarChainKernel r d) ^ (k + 1)) v)
        (((scalarChainKernel r d) ^ (k + 1)) u)] at this
      dsimp only [f]; linarith
    have hpow_le :
        MeasureTheory.tvDist (((scalarChainKernel r d) ^ (k + 1)) u)
            (((scalarChainKernel r d) ^ (k + 1)) v) ≤
          MeasureTheory.tvDist (scalarChainKernel r d u) (scalarChainKernel r d v) := by
      have hsucc (w : PosReal) :
          ((scalarChainKernel r d) ^ (k + 1)) w =
            (scalarChainKernel r d w).bind ((scalarChainKernel r d) ^ k) := by
        rw [Kernel.pow_add _ k 1, pow_one, Kernel.comp_apply]
      rw [hsucc u, hsucc v]
      exact MeasureTheory.tvDist_bind_le ((scalarChainKernel r d) ^ k) _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hf_le_two (k : ℕ) (u : PosReal) : f k u ≤ 2 := by
    have huniv : (((scalarChainKernel r d) ^ (k + 1)) u) univ = π₀ univ := by
      rw [measure_univ, measure_univ]
    have hetv : MeasureTheory.etvDist (((scalarChainKernel r d) ^ (k + 1)) u) π₀ ≤ 2 := by
      rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv]
      have hsup : ⨆ (B : Set PosReal) (_ : MeasurableSet B),
          (((scalarChainKernel r d) ^ (k + 1)) u) B - π₀ B ≤ 1 := by
        refine iSup₂_le fun B _ ↦ tsub_le_self.trans ?_
        exact (measure_mono (Set.subset_univ B)).trans_eq measure_univ
      calc
        2 * ⨆ (B : Set PosReal) (_ : MeasurableSet B),
            (((scalarChainKernel r d) ^ (k + 1)) u) B - π₀ B ≤ 2 * 1 := mul_le_mul_right hsup 2
        _ = 2 := mul_one 2
    dsimp only [f]
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_two, MeasureTheory.ofReal_tvDist]
    simpa only [ENNReal.ofReal_ofNat] using hetv
  have hcomp_etv (k : ℕ) :
      MeasureTheory.etvDist (((scalarChainKernel r d) ^ (k + 1)) ∘ₘ ν) π₀ ≤
        2 * ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν := by
    have huniv : (((scalarChainKernel r d) ^ (k + 1)) ∘ₘ ν) univ = π₀ univ := by
      rw [measure_univ, measure_univ]
    refine (MeasureTheory.etvDist_le_two_mul_iff huniv).mpr fun A hA ↦ ?_
    have hpt : ∀ u : PosReal,
        (((scalarChainKernel r d) ^ (k + 1)) u) A ≤ π₀ A + ENNReal.ofReal (f k u / 2) := fun u ↦ by
      have huniv_u : (((scalarChainKernel r d) ^ (k + 1)) u) univ = π₀ univ := by
        rw [measure_univ, measure_univ]
      have hsub : 2 * ((((scalarChainKernel r d) ^ (k + 1)) u) A - π₀ A) ≤
          ENNReal.ofReal (f k u) := by
        have h1 : (((scalarChainKernel r d) ^ (k + 1)) u) A - π₀ A ≤
            ⨆ (B : Set PosReal) (_ : MeasurableSet B),
              (((scalarChainKernel r d) ^ (k + 1)) u) B - π₀ B :=
          le_iSup₂ (f := fun B _ ↦ (((scalarChainKernel r d) ^ (k + 1)) u) B - π₀ B) A hA
        calc
          2 * ((((scalarChainKernel r d) ^ (k + 1)) u) A - π₀ A)
              ≤ 2 * ⨆ (B : Set PosReal) (_ : MeasurableSet B),
                  (((scalarChainKernel r d) ^ (k + 1)) u) B - π₀ B := mul_le_mul_right h1 2
          _ = MeasureTheory.etvDist (((scalarChainKernel r d) ^ (k + 1)) u) π₀ :=
                (MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv_u).symm
          _ = ENNReal.ofReal (f k u) := by
                dsimp only [f]; exact (MeasureTheory.ofReal_tvDist _ _).symm
      have h2eq : ENNReal.ofReal (f k u) = 2 * ENNReal.ofReal (f k u / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
      rw [h2eq] at hsub
      exact tsub_le_iff_left.mp ((ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hsub)
    change (ν.bind ((scalarChainKernel r d) ^ (k + 1))) A ≤ _
    rw [Measure.bind_apply hA ((scalarChainKernel r d) ^ (k + 1)).aemeasurable]
    calc
      ∫⁻ u, (((scalarChainKernel r d) ^ (k + 1)) u) A ∂ν
          ≤ ∫⁻ u, (π₀ A + ENNReal.ofReal (f k u / 2)) ∂ν := lintegral_mono hpt
      _ = (∫⁻ _, π₀ A ∂ν) + ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν :=
            lintegral_add_left measurable_const _
      _ = π₀ A + ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν := by
            rw [lintegral_const, measure_univ, mul_one]
  have htend_int : Tendsto (fun k : ℕ ↦ ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν) atTop (nhds 0) := by
    have h0 : ∫⁻ _ : PosReal, (0 : ℝ≥0∞) ∂ν = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun k ↦ ENNReal.measurable_ofReal.comp ((hf_cont k).measurable.div_const 2))
      (fun k ↦ Eventually.of_forall fun u ↦ ?_)
      (by simp [measure_univ])
      (Eventually.of_forall fun u ↦ ?_)
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hf_le_two k u])
    · have hpt_tend : Tendsto (fun k : ℕ ↦ f k u / 2) atTop (nhds 0) := by
        have ht := (tendsto_tvDist_pow_scalarChainKernel hr0 hr1 hd u).comp
          (tendsto_add_atTop_nat 1)
        dsimp only [f]
        simpa only [Function.comp_def, zero_div] using ht.div_const 2
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hpt_tend
  have htend_two :
      Tendsto (fun k : ℕ ↦ (2 * ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν).toReal) atTop (nhds 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ 2 * ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν)
        atTop (nhds 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_int (Or.inr ENNReal.ofNat_ne_top)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmul
  refine squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun k ↦ ?_) htend_two
  have hfin : 2 * ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν ≠ ⊤ := by
    have hle : ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν ≤ 1 := by
      calc
        ∫⁻ u, ENNReal.ofReal (f k u / 2) ∂ν ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
              refine lintegral_mono fun u ↦ ?_
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith [hf_le_two k u])
        _ = 1 := by simp [measure_univ]
    exact ne_top_of_le_ne_top (by norm_num) (mul_le_mul_right hle 2)
  exact ENNReal.toReal_mono hfin (hcomp_etv k)

/-- **`thm:sync_v_convergence_d` wired directly to `IsGPCompositionChain`** for any pair `s ≠ t`
(`1 ≤ d`). Both the supercritical exponential collapse (`r > r_c(d)`) and the subcritical
non-convergence and total-variation ergodicity (`0 < r < r_c(d)`) follow directly from the
multi-point GP dynamics. -/
theorem thm_sync_v_convergence_d_isGPCompositionChain {r : ℝ} {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) {s t : Fin n} (hst : s ≠ t) :
    (criticalRadius d < r →
      (∀ᵐ ω ∂P,
        Tendsto (fun i ↦ ‖Z i ω s - Z i ω t‖ ^ 2) atTop (nhds 0) ∧
        Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (‖Z i ω s - Z i ω t‖ ^ 2)))
          atTop ≤ (criticalRate r d : EReal)) ∧
      criticalRate r d < 0) ∧
    (0 < r → r < criticalRadius d → (∀ᵐ z ∂ν, z s ≠ z t) →
      (∀ᵐ ω ∂P, ¬ Tendsto (fun i ↦ ‖Z i ω s - Z i ω t‖ ^ 2) atTop (nhds 0)) ∧
      Tendsto (fun i : ℕ ↦
        MeasureTheory.tvDist
          (P.map (fun ω ↦ (⟨‖Z i ω s - Z i ω t‖ ^ 2, sq_nonneg _⟩ : NonnegReal)))
          ((stationaryScalarLaw r d).map posToNonneg)) atTop (nhds 0) ∧
      Tendsto (fun i : ℕ ↦
        MeasureTheory.tvDist
          (P.map (fun ω ↦ ‖Z i ω s - Z i ω t‖ ^ 2))
          ((stationaryScalarLaw r d).map Subtype.val)) atTop (nhds 0)) := by
  refine ⟨fun hrc ↦ ?_, fun hr0 hr1 hne ↦ ?_⟩
  · have hr : 0 < r := lt_trans (criticalRadius_pos d) hrc
    exact ⟨isGPCompositionChain_supercritical hd hrc hZ hst,
      (criticalRate_lt_zero_iff hr d).mpr hrc⟩
  · let _ := isMarkovKernel_scalarChainKernel hd r
    let _ := isProbabilityMeasure_stationaryScalarLaw r d
    let φ : (Fin n → EuclideanSpace ℝ (Fin d)) → NonnegReal :=
      fun z ↦ ⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩
    have hφ : Measurable φ :=
      ((((continuous_apply s).sub (continuous_apply t)).norm.pow 2).subtype_mk _).measurable
    let nonnegToPos : NonnegReal → PosReal :=
      let _ := Classical.propDecidable
      fun u ↦ if h : 0 < u.1 then ⟨u.1, h⟩ else ⟨1, zero_lt_one⟩
    have hnonnegToPos_meas : Measurable nonnegToPos := by
      let _ := Classical.propDecidable
      have hset : MeasurableSet {u : NonnegReal | 0 < u.1} :=
        measurableSet_lt measurable_const measurable_subtype_coe
      have hval : Measurable (fun u : NonnegReal ↦ (nonnegToPos u).1) := by
        have hfun : (fun u : NonnegReal ↦ (nonnegToPos u).1) =
            fun u ↦ if 0 < u.1 then u.1 else 1 := by
          funext u; dsimp only [nonnegToPos]; split_ifs <;> rfl
        rw [hfun]
        exact Measurable.piecewise hset measurable_subtype_coe measurable_const
      exact hval.subtype_mk
    let ν_pos : Measure PosReal := (ν.map φ).map nonnegToPos
    have _ : IsProbabilityMeasure ν_pos :=
      (Measure.isProbabilityMeasure_map_iff hnonnegToPos_meas.aemeasurable).mpr
        ((Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance)
    have hν_pos_map : ν_pos.map posToNonneg = ν.map φ := by
      dsimp only [ν_pos]
      rw [Measure.map_map measurable_posToNonneg hnonnegToPos_meas,
        Measure.map_map (measurable_posToNonneg.comp hnonnegToPos_meas) hφ]
      refine Measure.map_congr ?_
      filter_upwards [hne] with z hz
      have hpos : 0 < (φ z).1 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
      let _ := Classical.propDecidable
      dsimp only [Function.comp_apply]
      apply Subtype.ext
      rw [posToNonneg_val]
      simp [nonnegToPos, hpos]
    have hm_pos_path : Measurable (fun (η : ℕ → PosReal) (i : ℕ) ↦ posToNonneg (η i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_posToNonneg.comp (measurable_pi_apply i)
    have hmc_pos :
        P.map (fun ω i ↦ φ (Z i ω)) =
          (TauCeti.Probability.markovChainLaw ν_pos (scalarChainKernel r d)).map
            (fun η i ↦ posToNonneg (η i)) := by
      rw [isGPCompositionChain_map_pair_sqDist hr0 hZ hst,
        Measure.markovChainLaw_map_comp ν_pos (scalarChainKernel r d)
          (scalarNonnegKernel r d) measurable_posToNonneg
          (scalarChainKernel_map_posToNonneg hr0 hd),
        hν_pos_map]
    have hnot_tend :
        ∀ᵐ ω ∂P, ¬ Tendsto (fun i ↦ ‖Z i ω s - Z i ω t‖ ^ 2) atTop (nhds 0) := by
      let S : Set (ℕ → NonnegReal) := {ξ | ¬ Tendsto (fun i ↦ (ξ i).1) atTop (nhds 0)}
      have hS_meas : MeasurableSet S := (MeasureTheory.measurableSet_tendsto_fun
        (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).compl
      let S_pos : Set (ℕ → PosReal) := {η | ¬ Tendsto (fun i ↦ (η i).1) atTop (nhds 0)}
      have hS_pos_meas : MeasurableSet S_pos := (MeasureTheory.measurableSet_tendsto_fun
        (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).compl
      have hdirac_null (u₁ : PosReal) :
          (@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
            (isMarkovKernel_scalarChainKernel hd r)) S_posᶜ = 0 :=
        ae_iff.mp (scalarChain_subcritical_not_tendsto_zero hr0 hd hr1 u₁).2
      have hpos_ae : ∀ᵐ η ∂(@TauCeti.Probability.markovChainLaw _ _ ν_pos
          (scalarChainKernel r d) (isMarkovKernel_scalarChainKernel hd r)), η ∈ S_pos := by
        rw [ae_iff, Measure.markovChainLaw_eq_comp]
        change (ν_pos.bind (scalarChainKernel r d).markovChainKernel) S_posᶜ = 0
        rw [Measure.bind_apply hS_pos_meas.compl (Kernel.aemeasurable _)]
        simp_rw [Kernel.markovChainKernel_apply, hdirac_null, lintegral_zero]
      have hnonneg_ae : ∀ᵐ ξ ∂(P.map (fun ω i ↦ φ (Z i ω))), ξ ∈ S := by
        rw [hmc_pos]
        exact (ae_map_iff hm_pos_path.aemeasurable hS_meas).mpr hpos_ae
      have hm_Z : AEMeasurable (fun ω i ↦ φ (Z i ω)) P :=
        (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)).comp_aemeasurable
          hZ.aemeasurable
      exact (ae_map_iff hm_Z hS_meas).mp hnonneg_ae
    have hmarg_eq (i : ℕ) :
        P.map (fun ω ↦ φ (Z i ω)) =
          (((scalarChainKernel r d) ^ i) ∘ₘ ν_pos).map posToNonneg := by
      have hm_Z : AEMeasurable (fun ω j ↦ φ (Z j ω)) P :=
        (measurable_pi_iff.mpr fun j ↦ hφ.comp (measurable_pi_apply j)).comp_aemeasurable
          hZ.aemeasurable
      rw [show (fun ω ↦ φ (Z i ω)) =
            (fun ξ : ℕ → NonnegReal ↦ ξ i) ∘ (fun ω j ↦ φ (Z j ω)) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hm_Z,
        hmc_pos, Measure.map_map (measurable_pi_apply i) hm_pos_path,
        show (fun ξ : ℕ → NonnegReal ↦ ξ i) ∘ (fun η j ↦ posToNonneg (η j)) =
          posToNonneg ∘ (fun η : ℕ → PosReal ↦ η i) from rfl,
        ← Measure.map_map measurable_posToNonneg (measurable_pi_apply i),
        Measure.markovChainLaw_map_eval]
    have htv_nonneg :
        Tendsto (fun i : ℕ ↦
          MeasureTheory.tvDist
            (P.map (fun ω ↦ φ (Z i ω)))
            ((stationaryScalarLaw r d).map posToNonneg)) atTop (nhds 0) := by
      simp_rw [hmarg_eq]
      exact squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg)
        (fun i ↦ MeasureTheory.tvDist_map_le measurable_posToNonneg _ _)
        (tendsto_tvDist_comp_scalarChainKernel hr0 hr1 hd ν_pos)
    have htv_real :
        Tendsto (fun i : ℕ ↦
          MeasureTheory.tvDist
            (P.map (fun ω ↦ ‖Z i ω s - Z i ω t‖ ^ 2))
            ((stationaryScalarLaw r d).map Subtype.val)) atTop (nhds 0) := by
      have hreal_eq (i : ℕ) :
          P.map (fun ω ↦ ‖Z i ω s - Z i ω t‖ ^ 2) =
            (P.map (fun ω ↦ φ (Z i ω))).map Subtype.val := by
        have hm_Zi : AEMeasurable (fun ω ↦ φ (Z i ω)) P :=
          show AEMeasurable ((φ ∘ fun η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) ↦ η i) ∘
            fun ω j ↦ Z j ω) P from
            (hφ.comp (measurable_pi_apply i)).comp_aemeasurable hZ.aemeasurable
        rw [show (fun ω ↦ ‖Z i ω s - Z i ω t‖ ^ 2) = Subtype.val ∘ (fun ω ↦ φ (Z i ω)) from rfl,
          ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hm_Zi]
      have hstat_eq :
          (stationaryScalarLaw r d).map Subtype.val =
            ((stationaryScalarLaw r d).map posToNonneg).map Subtype.val := by
        rw [Measure.map_map measurable_subtype_coe measurable_posToNonneg]
        rfl
      simp_rw [hreal_eq, hstat_eq]
      exact squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg)
        (fun i ↦ MeasureTheory.tvDist_map_le measurable_subtype_coe _ _) htv_nonneg
    exact ⟨hnot_tend, htv_nonneg, htv_real⟩

end Papers.arxiv_2606_08218
