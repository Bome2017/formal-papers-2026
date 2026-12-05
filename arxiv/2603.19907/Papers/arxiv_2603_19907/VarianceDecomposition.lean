module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Papers.arxiv_2603_19907.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Hybrid Infinite-Dimensional Spherical-Radial Decomposition: Representation and Variance Analysis

This module formalizes the hybrid infinite-dimensional spherical-radial decomposition (hiSRD)
representation, unbiased sample estimator, conditional expectation identity, and total-variance
decomposition from `arXiv:2603.19907v1` (Sections 3.1 and 3.2).

## Main declarations

- **Hybrid SRD ray distances, probability representations, and sample estimator**:
  `rayEntryDist`, `rayExitDist`, `rayExitDist_zero_right`, `rayEntryDist_eq_top_of_pos`,
  `rayExitDist_eq_zero_of_pos`, `hiSRDRayProb`, `hiSRDRayProb_eq_max_extendedChiCDF`,
  `probFunc_prod_gaussian_eq_integral_hiSRDRayProb`,
  `probFunc_prod_gaussian_eq_integral_max_extendedChiCDF`, `hiSRDEstimator`,
  `integral_hiSRDEstimator_eq_probFunc`.
- **Conditional expectation and total-variance decomposition**:
  `hiSRDCondProb`, `integral_hiSRDCondProb_eq_probFunc`, `condExp_hiSRDRayProb_eq_hiSRDCondProb`,
  `hiSRDTotalVar`, `hiSRDSphericalVar`, `hiSRDRemainderVar`, `hiSRDTotalVar_eq_add`,
  `hiSRDTotalVar_le_bernoulli`.

## Source correspondence

- `\label{sec:hiSRD}`, `\eqref{Eq:iint_mu}`, `\eqref{Eq:phi_u_dis}`:
  `rayEntryDist`, `rayExitDist`, `hiSRDRayProb`, `hiSRDRayProb_eq_max_extendedChiCDF`,
  `probFunc_prod_gaussian_eq_integral_hiSRDRayProb`,
  `probFunc_prod_gaussian_eq_integral_max_extendedChiCDF`, `hiSRDEstimator`,
  `integral_hiSRDEstimator_eq_probFunc`.
- `\label{subsec:variance-analysis}`, `\eqref{eq:VSRD}`:
  `hiSRDCondProb`, `integral_hiSRDCondProb_eq_probFunc`, `condExp_hiSRDRayProb_eq_hiSRDCondProb`,
  `hiSRDTotalVar`, `hiSRDSphericalVar`, `hiSRDRemainderVar`, `hiSRDTotalVar_eq_add`,
  `hiSRDTotalVar_le_bernoulli`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

private lemma measureReal_eq_integral_indicator_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  simpa using (integral_indicator_const (1 : ℝ) hs).symm

private lemma nontrivial_euclideanSpace_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    Nontrivial (EuclideanSpace ℝ (Fin K)) :=
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  ⟨⟨e₀.1, 0, ne_zero_of_mem_sphere one_ne_zero e₀⟩⟩

private lemma integral_sampleMean_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N) {ψ : α → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_le : ∀ y, ψ y ≤ 1) {X : Fin N → Ω → α}
    (hX : ∀ i : Fin N, HasLaw (X i) ν P) :
    ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (X i ω) ∂P = ∫ y, ψ y ∂ν := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hint (i : Fin N) : Integrable (fun ω ↦ ψ (X i ω)) P :=
    Integrable.of_bound (hψ_meas.comp_aemeasurable (hX i).aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hψ_nn _)]; exact hψ_le _)
  have hterm (i : Fin N) : ∫ ω, ψ (X i ω) ∂P = ∫ y, ψ y ∂ν := by
    rw [← integral_map (hX i).aemeasurable hψ_meas.aestronglyMeasurable, (hX i).map_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]

section HiSRDDefs

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma convex_raySublevel {g : H → ℝ} (h_conv : ConvexOn ℝ univ g) (x₀ w : H) :
    Convex ℝ {r : ℝ | 0 ≤ r ∧ g (x₀ + r • w) ≤ 0} := by
  rintro r₁ ⟨hr₁, hg₁⟩ r₂ ⟨hr₂, hg₂⟩ a b ha hb hab
  refine ⟨by positivity, ?_⟩
  have hcomb : x₀ + (a • r₁ + b • r₂) • w = a • (x₀ + r₁ • w) + b • (x₀ + r₂ • w) := by
    simp only [smul_eq_mul]
    rw [add_smul, mul_smul, mul_smul, smul_add, smul_add,
      show x₀ + (a • r₁ • w + b • r₂ • w) = (a + b) • x₀ + (a • r₁ • w + b • r₂ • w) by
        rw [hab, one_smul], add_smul]
    abel
  rw [hcomb]
  have hle := h_conv.2 (mem_univ (x₀ + r₁ • w)) (mem_univ (x₀ + r₂ • w)) ha hb hab
  simp only [smul_eq_mul] at hle; nlinarith

private lemma ray_setOf_toReal_eq (g : H → ℝ) (x₀ w : H) :
    {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ {t : ℝ | 0 ≤ t ∧ g (x₀ + t • w) ≤ 0}} =
      {r : ℝ≥0∞ | r ≠ ⊤ ∧ g (x₀ + r.toReal • w) ≤ 0} := by ext r; simp [ENNReal.toReal_nonneg]

/-- Entry distance `ρ_in(u, v, z)` along ray `ξ_bar + z + r • L_K v` into `{ξ | g u ξ ≤ 0}`,
taking value `⊤` (`+∞`) when the ray misses the feasible sublevel set. -/
noncomputable def rayEntryDist {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0}

theorem rayEntryDist_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    rayEntryDist g ξ_bar L_K u v z =
      sInf {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} := by rfl

/-- Exit distance `ρ_out(u, v, z)` along ray `ξ_bar + z + r • L_K v` from `{ξ | g u ξ ≤ 0}`,
taking value `0` when the ray misses the feasible sublevel set. -/
noncomputable def rayExitDist {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0}

theorem rayExitDist_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    rayExitDist g ξ_bar L_K u v z =
      sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} := by rfl

@[simp] theorem rayExitDist_zero_right {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) :
    rayExitDist g ξ_bar L_K u v 0 = srdRayLength g ξ_bar L_K u v := by
  simp [rayExitDist_def, srdRayLength_def]

/-- When a ray never enters `{ξ | g u ξ ≤ 0}` (`0 < g u (ξ_bar + z + r • L_K v)` for all `r ≥ 0`),
its entry distance `rayEntryDist` equals `⊤`. -/
theorem rayEntryDist_eq_top_of_pos {K : ℕ} {g : U → H → ℝ} {ξ_bar : H}
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U}
    {v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : H}
    (h_empty : ∀ r : ℝ, 0 ≤ r → 0 < g u (ξ_bar + z + r • L_K v.1)) :
    rayEntryDist g ξ_bar L_K u v z = ⊤ := by
  have hempty : {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} = ∅ :=
    eq_empty_of_forall_notMem fun r hr ↦ (h_empty r.toReal ENNReal.toReal_nonneg).not_ge hr.2
  rw [rayEntryDist_def, hempty, sInf_empty]

/-- When a ray never enters `{ξ | g u ξ ≤ 0}` (`0 < g u (ξ_bar + z + r • L_K v)` for all `r ≥ 0`),
its exit distance `rayExitDist` equals `0`. -/
theorem rayExitDist_eq_zero_of_pos {K : ℕ} {g : U → H → ℝ} {ξ_bar : H}
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U}
    {v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : H}
    (h_empty : ∀ r : ℝ, 0 ≤ r → 0 < g u (ξ_bar + z + r • L_K v.1)) :
    rayExitDist g ξ_bar L_K u v z = 0 := by
  have hempty : {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} = ∅ :=
    eq_empty_of_forall_notMem fun r hr ↦ (h_empty r.toReal ENNReal.toReal_nonneg).not_ge hr.2
  rw [rayExitDist_def, hempty, sSup_empty, bot_eq_zero]

/-- One-ray probability `φ̃(u; v, z) = μ_{χ_K}({r ≥ 0 | g(u, ξ_bar + z + r L_K v) ≤ 0})` conditioned
on direction `v` and remainder realization `z`. -/
noncomputable def hiSRDRayProb {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) : ℝ :=
  (chiMeasure K 1).real {r : ℝ | 0 ≤ r ∧ g u (ξ_bar + z + r • L_K v.1) ≤ 0}

theorem hiSRDRayProb_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    hiSRDRayProb g ξ_bar L_K u v z =
      (chiMeasure K 1).real {r : ℝ | 0 ≤ r ∧ g u (ξ_bar + z + r • L_K v.1) ≤ 0} := by rfl

/-- `hiSRDRayProb` is nonnegative. -/
theorem hiSRDRayProb_nonneg {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    0 ≤ hiSRDRayProb g ξ_bar L_K u v z := measureReal_nonneg

/-- `hiSRDRayProb` is bounded above by `1`. -/
theorem hiSRDRayProb_le_one {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    hiSRDRayProb g ξ_bar L_K u v z ≤ 1 := by
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos; exact measureReal_le_one

/-- **Convex interval identity for `hiSRDRayProb`.** When `1 ≤ K` and `g u` is convex, the one-ray
probability equals
`max 0 (extendedChiCDF K (rayExitDist ...) - extendedChiCDF K (rayEntryDist ...))` for every `v` and
`z` (whether `ξ_bar + z` lies inside or outside `{ξ | g u ξ ≤ 0}`). -/
theorem hiSRDRayProb_eq_max_extendedChiCDF {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) (h_conv : ConvexOn ℝ univ (g u))
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    hiSRDRayProb g ξ_bar L_K u v z = max 0 (extendedChiCDF K (rayExitDist g ξ_bar L_K u v z) -
      extendedChiCDF K (rayEntryDist g ξ_bar L_K u v z)) := by
  rw [hiSRDRayProb_def, measureReal_chiMeasure_ordConnected_eq hK
      (convex_raySublevel h_conv (ξ_bar + z) (L_K v.1)).ordConnected (fun _ hr ↦ hr.1),
    ray_setOf_toReal_eq (g u) (ξ_bar + z) (L_K v.1), ← rayExitDist_def, ← rayEntryDist_def]

/-- Hybrid infinite-dimensional SRD sample estimator
`φ̃_N(u) = N⁻¹ * ∑ i, max 0 (F_{χ_K}(ρ_out(u, v_i, z_i)) - F_{χ_K}(ρ_in(u, v_i, z_i)))`. -/
noncomputable def hiSRDEstimator {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (extendedChiCDF K (rayExitDist g ξ_bar L_K u (v i) (z i)) -
    extendedChiCDF K (rayEntryDist g ξ_bar L_K u (v i) (z i)))

theorem hiSRDEstimator_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) :
    hiSRDEstimator g ξ_bar L_K N v z u = (N : ℝ)⁻¹ * ∑ i : Fin N,
      max 0 (extendedChiCDF K (rayExitDist g ξ_bar L_K u (v i) (z i)) -
        extendedChiCDF K (rayEntryDist g ξ_bar L_K u (v i) (z i))) := by rfl

/-- Spherical average `φ̃_S(u; z) = ∫ v, hiSRDRayProb g ξ_bar L_K u v z ∂(uniformSphereMeasure _)`
representing the conditional feasibility probability given remainder realization `z`. -/
noncomputable def hiSRDCondProb {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) (z : H) : ℝ :=
  ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
    hiSRDRayProb g ξ_bar L_K u v z ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K)))

theorem hiSRDCondProb_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) (z : H) :
    hiSRDCondProb g ξ_bar L_K u z = ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
      hiSRDRayProb g ξ_bar L_K u v z ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) := by rfl

private lemma hiSRDCondProb_nonneg {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) (z : H) :
    0 ≤ hiSRDCondProb g ξ_bar L_K u z :=
  integral_nonneg fun v ↦ hiSRDRayProb_nonneg g ξ_bar L_K u v z

end HiSRDDefs

section HiSRDVarDefs

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]

/-- Total single-sample variance `V_total = Var_{v, z}(φ̃(u; v, z))` under
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R`. -/
noncomputable def hiSRDTotalVar {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) : ℝ :=
  Var[fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2;
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R]

theorem hiSRDTotalVar_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) :
    hiSRDTotalVar g ξ_bar L_K μ_R u =
      Var[fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2;
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R] := by rfl

/-- Expected conditional spherical SRD variance `V_SRD = ∫ z, Var_v(φ̃(u; v, z)) ∂μ_R`. -/
noncomputable def hiSRDSphericalVar {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) : ℝ :=
  ∫ z : H, Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦ hiSRDRayProb g ξ_bar L_K u v z;
    uniformSphereMeasure (EuclideanSpace ℝ (Fin K))] ∂μ_R

theorem hiSRDSphericalVar_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) :
    hiSRDSphericalVar g ξ_bar L_K μ_R u = ∫ z : H,
      Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦ hiSRDRayProb g ξ_bar L_K u v z;
        uniformSphereMeasure (EuclideanSpace ℝ (Fin K))] ∂μ_R := by rfl

/-- Remainder variance `V_rem = Var_z(φ̃_S(u; z))` under `μ_R`. -/
noncomputable def hiSRDRemainderVar {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) : ℝ :=
  Var[fun z : H ↦ hiSRDCondProb g ξ_bar L_K u z; μ_R]

theorem hiSRDRemainderVar_def {K : ℕ} (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) (u : U) :
    hiSRDRemainderVar g ξ_bar L_K μ_R u =
      Var[fun z : H ↦ hiSRDCondProb g ξ_bar L_K u z; μ_R] := by rfl

end HiSRDVarDefs

section HiSRDCore

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

private lemma measurable_uncurry_hiSRDRayProb {K : ℕ} {g : U → H → ℝ} {ξ_bar : H}
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U} (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      hiSRDRayProb g ξ_bar L_K u p.1 p.2) := by
  have : IsProbabilityMeasure (chiMeasure K 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos
  let Ψ : (sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H) × ℝ → H :=
    fun q ↦ ξ_bar + q.1.2 + q.2 • L_K q.1.1.1
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.add (continuous_snd.comp continuous_fst)).add
      (continuous_snd.smul (L_K.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
  let T : Set ((sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H) × ℝ) :=
    {q | 0 ≤ q.2 ∧ Ψ q ∈ {ξ : H | g u ξ ≤ 0}}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ici.preimage measurable_snd).inter (h_meas.preimage hΨ_cont.measurable)
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      hiSRDRayProb g ξ_bar L_K u p.1 p.2) =
      fun p ↦ ∫ r : ℝ, T.indicator (fun _ ↦ (1 : ℝ)) (p, r) ∂(chiMeasure K 1) := by
    ext p
    have hp_meas : MeasurableSet {r : ℝ | 0 ≤ r ∧ g u (ξ_bar + p.2 + r • L_K p.1.1) ≤ 0} :=
      hT_meas.preimage measurable_prodMk_left
    have h_ind : (fun r : ℝ ↦ T.indicator (fun _ ↦ (1 : ℝ)) (p, r)) =
        {r : ℝ | 0 ≤ r ∧ g u (ξ_bar + p.2 + r • L_K p.1.1) ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; by_cases hr : 0 ≤ r ∧ g u (ξ_bar + p.2 + r • L_K p.1.1) ≤ 0 <;> simp [T, Ψ, hr]
    rw [hiSRDRayProb_def, h_ind, ← measureReal_eq_integral_indicator_const _ hp_meas]
  exact heq ▸ ((measurable_const : Measurable fun _ ↦ (1 : ℝ)).indicator
    hT_meas).stronglyMeasurable.integral_prod_right'.measurable

/-- **Integral representation of hybrid infinite-dimensional SRD.** For `1 ≤ K`, any probability
measure `μ_R` on `H`, and `μ_ξ = ((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
(fun p ↦ ξ_bar + L_K p.1 + p.2)`, `probFunc g μ_ξ u` equals the iterated integral of `hiSRDRayProb`
over the unit sphere and `μ_R`. -/
theorem probFunc_prod_gaussian_eq_integral_hiSRDRayProb {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H)
    [IsProbabilityMeasure μ_R] (u : U) (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    probFunc g (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
      (fun p ↦ ξ_bar + L_K p.1 + p.2)) u =
      ∫ z : H, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1, hiSRDRayProb g ξ_bar L_K u v z
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) ∂μ_R := by
  let F : EuclideanSpace ℝ (Fin K) × H → H := fun p ↦ ξ_bar + L_K p.1 + p.2
  have hF_meas : Measurable F :=
    ((continuous_const.add (L_K.continuous.comp continuous_fst)).add continuous_snd).measurable
  let S : Set H := {ξ : H | g u ξ ≤ 0}
  rw [probFunc_def, map_measureReal_apply hF_meas h_meas,
    measureReal_eq_integral_indicator_const _ (h_meas.preimage hF_meas),
    integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator (h_meas.preimage hF_meas))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  have hz_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin K) | g u ((ξ_bar + z) + L_K x) ≤ 0} :=
    h_meas.preimage (by fun_prop)
  have h_ind : (fun x : EuclideanSpace ℝ (Fin K) ↦ (F ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
      {x : EuclideanSpace ℝ (Fin K) | g u ((ξ_bar + z) + L_K x) ≤ 0}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext x; have hcomm : ξ_bar + L_K x + z = (ξ_bar + z) + L_K x := add_right_comm ξ_bar (L_K x) z
    by_cases hx : g u ((ξ_bar + z) + L_K x) ≤ 0 <;> simp [F, S, hcomm, hx]
  have hslice : (stdGaussian (EuclideanSpace ℝ (Fin K))).real
      {x : EuclideanSpace ℝ (Fin K) | g u ((ξ_bar + z) + L_K x) ≤ 0} =
      probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin K))).map
        (fun x ↦ (ξ_bar + z) + L_K x)) u := by
    rw [probFunc_def]
    exact (map_measureReal_apply
      (continuous_const.add (L_K.continuous.comp continuous_id)).measurable h_meas).symm
  rw [h_ind, ← measureReal_eq_integral_indicator_const _ hz_meas, hslice,
    probFunc_gaussian_eq_integral_sphere hK g (ξ_bar + z) L_K u h_meas]
  rfl

/-- **Convex CDF-difference integral representation of hybrid infinite-dimensional SRD.** Under
`1 ≤ K` and convexity of `g u`, `probFunc g μ_ξ u` equals the iterated integral over `μ_R` and the
unit sphere of
`max 0 (extendedChiCDF K (rayExitDist ...) - extendedChiCDF K (rayEntryDist ...))`. -/
theorem probFunc_prod_gaussian_eq_integral_max_extendedChiCDF {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H)
    [IsProbabilityMeasure μ_R] (u : U) (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0})
    (h_conv : ConvexOn ℝ univ (g u)) :
    probFunc g (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
      (fun p ↦ ξ_bar + L_K p.1 + p.2)) u =
      ∫ z : H, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        max 0 (extendedChiCDF K (rayExitDist g ξ_bar L_K u v z) -
          extendedChiCDF K (rayEntryDist g ξ_bar L_K u v z))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) ∂μ_R := by
  rw [probFunc_prod_gaussian_eq_integral_hiSRDRayProb hK g ξ_bar L_K μ_R u h_meas]
  exact integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun v ↦
    hiSRDRayProb_eq_max_extendedChiCDF hK g ξ_bar L_K u h_conv v z))

end HiSRDCore

section HiSRDEstimatorAndVariance

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

private lemma memLp_uncurry_hiSRDRayProb {K : ℕ} (hK : 1 ≤ K) {g : U → H → ℝ} {ξ_bar : H}
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {μ_R : Measure H} [IsProbabilityMeasure μ_R] {u : U}
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) (p : ℝ≥0∞) :
    MemLp (fun q : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      hiSRDRayProb g ξ_bar L_K u q.1 q.2) p
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R) := by
  have := nontrivial_euclideanSpace_of_one_le hK
  exact MemLp.of_bound (measurable_uncurry_hiSRDRayProb h_meas).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (hiSRDRayProb_nonneg _ _ _ _ _ _)]
      exact hiSRDRayProb_le_one _ _ _ _ _ _)

/-- **Exact unbiasedness of `hiSRDEstimator`.** For every truncation dimension `1 ≤ K` and sample
count `1 ≤ N`, when `g u` is convex with measurable sublevel set `{ξ | g u ξ ≤ 0}` and each pair
`(v i, z i)` has joint marginal law `(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R`,
the expectation of `hiSRDEstimator` equals `probFunc g μ_ξ u` with zero truncation bias. -/
theorem integral_hiSRDEstimator_eq_probFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R] (u : U)
    (h_conv : ConvexOn ℝ univ (g u)) (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0})
    {v : Fin N → Ω → sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : Fin N → Ω → H}
    (h_law : ∀ i : Fin N, HasLaw (fun ω ↦ (v i ω, z i ω))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R) P) :
    ∫ ω, hiSRDEstimator g ξ_bar L_K N (fun i ↦ v i ω) (fun i ↦ z i ω) u ∂P =
      probFunc g (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
        (fun p ↦ ξ_bar + L_K p.1 + p.2)) u := by
  have := nontrivial_euclideanSpace_of_one_le hK
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2
  have hrew (ω : Ω) : hiSRDEstimator g ξ_bar L_K N (fun i ↦ v i ω) (fun i ↦ z i ω) u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (v i ω, z i ω) := by
    simp only [hiSRDEstimator_def, ψ]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
      (hiSRDRayProb_eq_max_extendedChiCDF hK g ξ_bar L_K u h_conv (v i ω) (z i ω)).symm
  simp_rw [hrew]
  rw [integral_sampleMean_eq hN (measurable_uncurry_hiSRDRayProb h_meas)
      (fun _ ↦ hiSRDRayProb_nonneg _ _ _ _ _ _) (fun _ ↦ hiSRDRayProb_le_one _ _ _ _ _ _) h_law,
    integral_prod_symm _ ((memLp_uncurry_hiSRDRayProb hK h_meas 1).integrable le_rfl),
    probFunc_prod_gaussian_eq_integral_hiSRDRayProb hK g ξ_bar L_K μ_R u h_meas]

private lemma measurable_hiSRDCondProb {K : ℕ} {g : U → H → ℝ} {ξ_bar : H}
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U} (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    Measurable (hiSRDCondProb g ξ_bar L_K u) :=
  ((measurable_uncurry_hiSRDRayProb (K := K) (ξ_bar := ξ_bar) (L_K := L_K) h_meas).comp
    measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

private lemma hiSRDCondProb_le_one {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) (z : H)
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) : hiSRDCondProb g ξ_bar L_K u z ≤ 1 := by
  have := nontrivial_euclideanSpace_of_one_le hK
  have hmeas_v : Measurable (fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦
      hiSRDRayProb g ξ_bar L_K u v z) :=
    (measurable_uncurry_hiSRDRayProb h_meas).comp measurable_prodMk_right
  calc hiSRDCondProb g ξ_bar L_K u z
      ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1, (1 : ℝ)
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) :=
        integral_mono (Integrable.of_bound hmeas_v.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
            rw [Real.norm_of_nonneg (hiSRDRayProb_nonneg _ _ _ _ _ _)]
            exact hiSRDRayProb_le_one _ _ _ _ _ _))
          (integrable_const 1) (fun v ↦ hiSRDRayProb_le_one _ _ _ _ v z)
    _ = 1 := by simp

/-- **Marginal expectation of `hiSRDCondProb`.** Integrating `hiSRDCondProb` over `μ_R` recovers
`probFunc g μ_ξ u`. -/
theorem integral_hiSRDCondProb_eq_probFunc {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R] (u : U)
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    ∫ z : H, hiSRDCondProb g ξ_bar L_K u z ∂μ_R =
      probFunc g (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
        (fun p ↦ ξ_bar + L_K p.1 + p.2)) u :=
  (probFunc_prod_gaussian_eq_integral_hiSRDRayProb hK g ξ_bar L_K μ_R u h_meas).symm

/-- **Conditional expectation characterization of `hiSRDCondProb`.** Under the product law
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R`, the conditional expectation of
`p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2` given `Prod.snd` equals
`p ↦ hiSRDCondProb g ξ_bar L_K u p.2` almost everywhere. -/
theorem condExp_hiSRDRayProb_eq_hiSRDCondProb {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R] (u : U)
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    let μ_prod := (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R
    μ_prod[fun p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[μ_prod]
      fun p ↦ hiSRDCondProb g ξ_bar L_K u p.2 := by
  have := nontrivial_euclideanSpace_of_one_le hK
  let μ_U := uniformSphereMeasure (EuclideanSpace ℝ (Fin K)); let μ_prod := μ_U.prod μ_R
  let F : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2
  let G : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ hiSRDCondProb g ξ_bar L_K u p.2
  have hF_int : Integrable F μ_prod := (memLp_uncurry_hiSRDRayProb hK h_meas 1).integrable le_rfl
  have hG_int : Integrable G μ_prod :=
    Integrable.of_bound ((measurable_hiSRDCondProb h_meas).comp measurable_snd).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (hiSRDCondProb_nonneg _ _ _ _ _)]
        exact hiSRDCondProb_le_one hK _ _ _ _ _ h_meas)
  have hm_snd : MeasurableSpace.comap (Prod.snd : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → H)
      inferInstance ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have : SigmaFinite (μ_prod.trim hm_snd) := isFiniteMeasure_trim hm_snd |>.toSigmaFinite
  have hG_m : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] G :=
    ((measurable_hiSRDCondProb h_meas).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_snd hF_int
    (fun _ _ _ ↦ hG_int.integrableOn) ?_ hG_m.aestronglyMeasurable).symm
  rintro s ⟨B, hB, rfl⟩ _
  have hs_meas :
      MeasurableSet (Prod.snd ⁻¹' B : Set (sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H)) :=
    hB.preimage measurable_snd
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas,
    integral_prod_symm _ (hG_int.indicator hs_meas),
    integral_prod_symm _ (hF_int.indicator hs_meas)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  by_cases hz : z ∈ B
  · have hG_z : (fun v ↦ (Prod.snd ⁻¹' B).indicator G (v, z)) =
        fun _ ↦ hiSRDCondProb g ξ_bar L_K u z := by ext v; simp [G, hz]
    have hF_z : (fun v ↦ (Prod.snd ⁻¹' B).indicator F (v, z)) =
        fun v ↦ hiSRDRayProb g ξ_bar L_K u v z := by ext v; simp [F, hz]
    rw [hG_z, hF_z, integral_const, probReal_univ, one_smul, hiSRDCondProb_def]
  · have hG_z : (fun v ↦ (Prod.snd ⁻¹' B).indicator G (v, z)) = 0 := by ext v; simp [hz]
    have hF_z : (fun v ↦ (Prod.snd ⁻¹' B).indicator F (v, z)) = 0 := by ext v; simp [hz]
    rw [hG_z, hF_z]

/-- **Law of total variance for hybrid infinite-dimensional SRD.** For `1 ≤ K`, any probability
measure `μ_R` on `H`, and measurable `{ξ | g u ξ ≤ 0}`, `hiSRDTotalVar = hiSRDSphericalVar +
hiSRDRemainderVar`. -/
theorem hiSRDTotalVar_eq_add {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R] (u : U)
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    hiSRDTotalVar g ξ_bar L_K μ_R u =
      hiSRDSphericalVar g ξ_bar L_K μ_R u + hiSRDRemainderVar g ξ_bar L_K μ_R u := by
  have := nontrivial_euclideanSpace_of_one_le hK
  let μ_U := uniformSphereMeasure (EuclideanSpace ℝ (Fin K)); let μ_prod := μ_U.prod μ_R
  let F : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2
  let m : H → ℝ := hiSRDCondProb g ξ_bar L_K u
  have hF_lp : MemLp F 2 μ_prod := memLp_uncurry_hiSRDRayProb hK h_meas 2
  have hm_lp : MemLp m 2 μ_R :=
    MemLp.of_bound (measurable_hiSRDCondProb h_meas).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (hiSRDCondProb_nonneg _ _ _ _ _)]
      exact hiSRDCondProb_le_one hK _ _ _ _ _ h_meas)
  have hFz_lp (z : H) : MemLp (fun v ↦ F (v, z)) 2 μ_U :=
    MemLp.of_bound ((measurable_uncurry_hiSRDRayProb h_meas).comp
      measurable_prodMk_right).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (hiSRDRayProb_nonneg _ _ _ _ _ _)]
        exact hiSRDRayProb_le_one _ _ _ _ _ _)
  have hvar_z (z : H) : Var[fun v ↦ F (v, z); μ_U] = (∫ v, F (v, z) ^ 2 ∂μ_U) - m z ^ 2 := by
    rw [variance_eq_sub (hFz_lp z)]; rfl
  have hF2_int : Integrable (fun p ↦ F p ^ 2) μ_prod := by
    simpa only [Real.norm_eq_abs, sq_abs] using hF_lp.integrable_norm_pow (by norm_num)
  have hm2_int : Integrable (fun z ↦ m z ^ 2) μ_R := by
    simpa only [Real.norm_eq_abs, sq_abs] using hm_lp.integrable_norm_pow (by norm_num)
  rw [hiSRDTotalVar_def, hiSRDSphericalVar_def, hiSRDRemainderVar_def]
  change Var[F; μ_prod] = (∫ z, Var[fun v ↦ F (v, z); μ_U] ∂μ_R) + Var[m; μ_R]
  simp_rw [hvar_z]
  rw [integral_sub hF2_int.integral_prod_right hm2_int, variance_eq_sub hF_lp,
    variance_eq_sub hm_lp]
  simp only [Pi.pow_apply]
  rw [integral_prod_symm F (hF_lp.integrable one_le_two),
    integral_prod_symm (fun p ↦ F p ^ 2) hF2_int]
  change (∫ y, ∫ x, F (x, y) ^ 2 ∂μ_U ∂μ_R) - (∫ y, m y ∂μ_R) ^ 2 =
    ((∫ y, ∫ x, F (x, y) ^ 2 ∂μ_U ∂μ_R) - ∫ z, m z ^ 2 ∂μ_R) +
      ((∫ z, m z ^ 2 ∂μ_R) - (∫ z, m z ∂μ_R) ^ 2)
  ring

/-- **Variance dominance of hybrid SRD over standard Monte Carlo.** For `1 ≤ K`, any probability
measure `μ_R` on `H`, and measurable `{ξ | g u ξ ≤ 0}`, `hiSRDTotalVar` is bounded above by the
standard Monte Carlo Bernoulli variance `probFunc g μ_ξ u * (1 - probFunc g μ_ξ u)`. -/
theorem hiSRDTotalVar_le_bernoulli {K : ℕ} (hK : 1 ≤ K) (g : U → H → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R] (u : U)
    (h_meas : MeasurableSet {ξ : H | g u ξ ≤ 0}) :
    let μ_ξ := ((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
      (fun p ↦ ξ_bar + L_K p.1 + p.2)
    hiSRDTotalVar g ξ_bar L_K μ_R u ≤ probFunc g μ_ξ u * (1 - probFunc g μ_ξ u) := by
  intro μ_ξ; have := nontrivial_euclideanSpace_of_one_le hK
  let μ_U := uniformSphereMeasure (EuclideanSpace ℝ (Fin K)); let μ_prod := μ_U.prod μ_R
  let F : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ hiSRDRayProb g ξ_bar L_K u p.1 p.2
  have hF_lp : MemLp F 2 μ_prod := memLp_uncurry_hiSRDRayProb hK h_meas 2
  have hF_int : Integrable F μ_prod := hF_lp.integrable one_le_two
  have hF2_int : Integrable (fun p ↦ F p ^ 2) μ_prod := by
    simpa only [Real.norm_eq_abs, sq_abs] using hF_lp.integrable_norm_pow (by norm_num)
  have hmean : ∫ p, F p ∂μ_prod = probFunc g μ_ξ u := by
    rw [integral_prod_symm F hF_int,
      probFunc_prod_gaussian_eq_integral_hiSRDRayProb hK g ξ_bar L_K μ_R u h_meas]
  have hsq_le : ∫ p, F p ^ 2 ∂μ_prod ≤ ∫ p, F p ∂μ_prod :=
    integral_mono hF2_int hF_int fun p ↦ by
      rw [sq]
      exact mul_le_of_le_one_right (hiSRDRayProb_nonneg _ _ _ _ _ _)
        (hiSRDRayProb_le_one _ _ _ _ _ _)
  rw [hiSRDTotalVar_def]; change Var[F; μ_prod] ≤ _; rw [variance_eq_sub hF_lp]
  simp only [Pi.pow_apply]; rw [hmean] at hsq_le ⊢; nlinarith

end HiSRDEstimatorAndVariance

end Papers.arxiv_2603_19907
