module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee,
   "Watch your neighbors: Training statistically accurate chaotic systems with local phase space
   information", arXiv:2605.14405 (v1), https://arxiv.org/abs/2605.14405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_14405.ChaoticSystems
public import Papers.arxiv_2605_14405.CoveringMeasure
public import Papers.arxiv_2605_14405.MaximumMeanDiscrepancy

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neighborhood-Based Neural ODE Dynamics, Taylor Expansion, Evaluation Metrics, and Errata

This module formalizes the dynamical systems framework, training objectives, second-order Taylor
neighborhood evolution equations, evaluation metrics, coupled variational equations, and formal
counterexamples/repairs for Joon-Hyuk Ko, Andrus Giraldo, and Deok-Sun Lee,
*"Watch your neighbors: Training statistically accurate chaotic systems with local phase space
information"* (`arXiv:2605.14405v1`).

## Main declarations

- **Autonomous ODE time-$T$ maps, semigroup iterates, and physical measures (Section 2)**:
  `timeTMap_eq_add_intervalIntegral`, `flow_add_eq_comp_on`, `flow_nsmul_eq_iterate_on`,
  `flow_nsmul_eq_iterate`, `boundedLipschitzFlow_nsmul_eq_iterate`,
  `homeomorph_boundedLipschitzFlow`, `map_flow_nsmul_eq_self`,
  `setIntegral_eq_integral_of_compl_null`, `IsPhysicalMeasureOn`,
  `isPhysicalMeasureOn_of_ergodic_genericBasin`, and `exists_isPhysicalMeasureOn_threeD_witness`.
- **Training objectives and second-order Taylor neighborhood ODE (Sections 3–4)**:
  `trajectoryLoss`, `statisticalLoss`, `neighborhoodTaylorField`, `neighborhoodLoss`,
  `neighborhoodLossRestrictedImage`, `empiricalNeighborhoodLoss`, `trajectoryLoss_nonneg`,
  `trajectoryLoss_eq_zero_of_eq`, `neighborhoodLoss_nonneg`, `neighborhoodLoss_eq_zero_of_eqOn`,
  `hasDerivAt_reconstructed_sub_field`, `taylor2_remainder_norm_le`, `IsQuadraticVectorField`,
  `quadratic_taylor2_exact`, `reconstructed_solves_ode_of_quadratic`,
  `isQuadraticVectorField_lorenz63`, `isQuadraticVectorField_hyperchaoticChen`, and
  `isQuadraticVectorField_lorenz96`.
- **Evaluation metrics and coupled variational equation (Appendix D)**:
  `trajNRMSE`, `meanNRMSE`, `validPredictionTime`, `meanValidPredictionTime`, `frobeniusNormCLM`,
  `opNorm_le_frobeniusNormCLM`, `relVectorFieldError`, `relJacobianError`, `SolvesVariationalEq`,
  `hasDerivAt_variational_apply`, `solvesVariationalEq_at_equilibrium`, `meanLyapunovSpectrum`, and
  `meanAbsLyapunovError`.
- **Formal counterexamples and repairs (`README.md#formalization-notes`)**:
  `exists_mmd_evolved_cover_eq_zero_ne_image` (Erratum 1: vanishing characteristic-kernel MMD on
  evolved neighborhood covers does not imply $\phi_{\Delta t;\theta}(U_i) = \phi_{\Delta t}(U_i)$),
  `restrict_map_image_eq_map_restrict`, `map_eq_of_mmd_evolved_cover_eq_zero` (repaired Theorem 1
  implication via measurable embeddings without evolved-cover set equality), and
  `lorenz63_permuted_params_butterfly_hurwitzStable` /
  `lorenz63_canonical_params_butterfly_not_hurwitzStable` (Erratum 2: Routh–Hurwitz stability
  analysis of the permuted vs. canonical Lorenz 63 parameter tuples in Appendix B.2).

## Source correspondence

- `neurips_2026.tex`:
  - Section 2: `timeTMap_eq_add_intervalIntegral`,
    `flow_add_eq_comp_on`, `flow_nsmul_eq_iterate_on`, `IsPhysicalMeasureOn`.
  - Section 3:
    `trajectoryLoss`, `statisticalLoss`.
  - Section 4: `neighborhoodTaylorField`, `neighborhoodLoss`,
    `empiricalNeighborhoodLoss`, `taylor2_remainder_norm_le`, `quadratic_taylor2_exact`,
    `reconstructed_solves_ode_of_quadratic`, `exists_mmd_evolved_cover_eq_zero_ne_image`,
    `map_eq_of_mmd_evolved_cover_eq_zero`.
  - Appendix B.2 (Lorenz 63 parameters): `lorenz63_permuted_params_butterfly_hurwitzStable`,
    `lorenz63_canonical_params_butterfly_not_hurwitzStable`.
  - Appendix D.1, D.3, D.4:
    `trajNRMSE`, `meanNRMSE`, `validPredictionTime`, `meanValidPredictionTime`, `frobeniusNormCLM`,
    `relVectorFieldError`, `relJacobianError`, `SolvesVariationalEq`, `meanLyapunovSpectrum`,
    `meanAbsLyapunovError`.

## Formalization Notes

- Two formal discrepancies are proved and repaired in Part 4 of this module and documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_14405

noncomputable section

/-! ### Part 1: Autonomous ODE Flows, Iterates, and Physical Measures (Section 2) -/

section AutonomousDynamics

/-- Integral representation of the time-$T$ state along any solution of $\dot{u} = f(u)$ with
$u(0) = u_0$: $\phi_T(u_0) = u(T) = u_0 + \int_0^T f(u(t))\,dt$. -/
theorem timeTMap_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {u : ℝ → E} {u₀ : E} {T : ℝ}
    (hu0 : u 0 = u₀) (hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt u (f (u t)) t)
    (hcont : ContinuousOn (fun t ↦ f (u t)) (Set.uIcc 0 T)) :
    u T = u₀ + ∫ t in (0 : ℝ)..T, f (u t) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint, hu0]
  abel

/-- Forward semigroup composition law $\phi_{s+t}(u_0) = \phi_t(\phi_s(u_0))$ for a forward
flow of a $C^1$ autonomous vector field on an open positively invariant domain $U \subseteq E$. -/
theorem flow_add_eq_comp_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    {φ : ℝ → E → E} (hφ0 : ∀ u ∈ U, φ 0 u = u)
    (hφ_sol : ∀ u ∈ U, ∀ t ≥ 0, φ t u ∈ U ∧ HasDerivAt (fun r ↦ φ r u) (f (φ t u)) t)
    {u₀ : E} (hu₀ : u₀ ∈ U) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ (s + t) u₀ = φ t (φ s u₀) := by
  have hus : φ s u₀ ∈ U := (hφ_sol u₀ hu₀ s hs).1
  have h1 : ∀ r ∈ Set.Ici (0 : ℝ), φ (s + r) u₀ ∈ U ∧
      HasDerivWithinAt (fun τ ↦ φ (s + τ) u₀) (f (φ (s + r) u₀)) (Set.Ici 0) r := by
    intro r hr
    have hsr : 0 ≤ s + r := add_nonneg hs hr
    have hsol := hφ_sol u₀ hu₀ (s + r) hsr
    refine ⟨hsol.1, ?_⟩
    have hc : HasDerivAt (fun τ ↦ φ (s + τ) u₀) (f (φ (s + r) u₀)) r := by
      simpa only [Function.comp_def, one_smul] using hsol.2.scomp r ((hasDerivAt_id r).const_add s)
    exact hc.hasDerivWithinAt
  have h2 : ∀ r ∈ Set.Ici (0 : ℝ), φ r (φ s u₀) ∈ U ∧
      HasDerivWithinAt (fun τ ↦ φ τ (φ s u₀)) (f (φ r (φ s u₀))) (Set.Ici 0) r :=
    fun r hr ↦ ⟨(hφ_sol (φ s u₀) hus r hr).1, (hφ_sol (φ s u₀) hus r hr).2.hasDerivWithinAt⟩
  have heq0 : φ (s + 0) u₀ = φ 0 (φ s u₀) := by rw [add_zero, hφ0 (φ s u₀) hus]
  exact ODE.eqOn_Ici_of_contDiffOn_open hU hf h1 h2 heq0 ht

/-- $n$-fold iterate law $\phi_{nT}(u_0) = \phi_T^{[n]}(u_0)$ on an open forward-invariant domain
$U \subseteq E$ for all $n \in \mathbb{N}$ and $T \ge 0$. -/
theorem flow_nsmul_eq_iterate_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    {φ : ℝ → E → E} (hφ0 : ∀ u ∈ U, φ 0 u = u)
    (hφ_sol : ∀ u ∈ U, ∀ t ≥ 0, φ t u ∈ U ∧ HasDerivAt (fun r ↦ φ r u) (f (φ t u)) t)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {u₀ : E} (hu₀ : u₀ ∈ U) :
    φ ((n : ℝ) * T) u₀ = (φ T)^[n] u₀ := by
  induction n generalizing u₀ with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, Function.iterate_zero, id_eq]
    exact hφ0 u₀ hu₀
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      flow_add_eq_comp_on hU hf hφ0 hφ_sol hu₀ hT (by positivity),
      Function.iterate_succ_apply, ih (hφ_sol u₀ hu₀ T hT).1]

/-- Global $n$-fold iterate law $\phi_{nT} = \phi_T^{[n]}$ on all of $E$ when
$U = \mathrm{univ}$. -/
theorem flow_nsmul_eq_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ 1 f) {φ : ℝ → E → E} (hφ0 : ∀ u, φ 0 u = u)
    (hφ_sol : ∀ u t, HasDerivAt (fun r ↦ φ r u) (f (φ t u)) t)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (u₀ : E) :
    φ ((n : ℝ) * T) u₀ = (φ T)^[n] u₀ :=
  flow_nsmul_eq_iterate_on isOpen_univ hf.contDiffOn (fun u _ ↦ hφ0 u)
    (fun u _ t _ ↦ ⟨Set.mem_univ _, hφ_sol u t⟩) hT n (Set.mem_univ u₀)

/-- Global $n$-fold iterate identity for canonical `ODE.boundedLipschitzFlow`. -/
theorem boundedLipschitzFlow_nsmul_eq_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : E → E)
    (hv_lip : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (T : ℝ) (n : ℕ) (x : E) :
    ODE.boundedLipschitzFlow v hv_lip hv_bdd x ((n : ℝ) * T) =
      (fun y ↦ ODE.boundedLipschitzFlow v hv_lip hv_bdd y T)^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      ODE.boundedLipschitzFlow_add v hv_lip hv_bdd x T ((k : ℝ) * T),
      Function.iterate_succ_apply, ih]

/-- Time-$T$ map of a global bounded locally Lipschitz autonomous ODE is a homeomorphism
$E \simeq_t E$ with inverse given by time $-T$ evolution. -/
noncomputable def homeomorph_boundedLipschitzFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v : E → E)
    (hv_lip : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (T : ℝ) : E ≃ₜ E where
  toFun x := ODE.boundedLipschitzFlow v hv_lip hv_bdd x T
  invFun x := ODE.boundedLipschitzFlow v hv_lip hv_bdd x (-T)
  left_inv x := by
    simp only [← ODE.boundedLipschitzFlow_add, add_neg_cancel, ODE.boundedLipschitzFlow_zero]
  right_inv x := by
    simp only [← ODE.boundedLipschitzFlow_add, neg_add_cancel, ODE.boundedLipschitzFlow_zero]
  continuous_toFun :=
    (ODE.continuous_boundedLipschitzFlow v hv_lip hv_bdd).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : E ↦ T))
  continuous_invFun :=
    (ODE.continuous_boundedLipschitzFlow v hv_lip hv_bdd).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : E ↦ -T))

/-- Pushforward invariance $(\phi_{nT})_\#\mu = (\phi_T^{[n]})_\#\mu = \mu$ for any
$\phi_T$-invariant measure $\mu$ when $\phi_{nT}$ agrees $\mu$-a.e. with $\phi_T^{[n]}$. -/
theorem map_flow_nsmul_eq_self {E : Type*} [MeasurableSpace E]
    {φ_nT φ_T : E → E} {μ : Measure E} {n : ℕ}
    (hmp : MeasurePreserving φ_T μ μ) (hae : φ_nT =ᵐ[μ] φ_T^[n]) :
    Measure.map φ_nT μ = μ ∧ Measure.map (φ_T^[n]) μ = μ := by
  have hit : MeasurePreserving (φ_T^[n]) μ μ := hmp.iterate n
  exact ⟨(Measure.map_congr hae).trans hit.map_eq, hit.map_eq⟩

/-- When $\mu(\mathcal{A}^c) = 0$, the integral over $\mathcal{A}$ equals the global integral
$\int_{\mathcal{A}} g\,d\mu = \int g\,d\mu$. -/
theorem setIntegral_eq_integral_of_compl_null {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {A : Set E} (hcompl : μ Aᶜ = 0) (g : E → ℝ) :
    ∫ x in A, g x ∂μ = ∫ x, g x ∂μ := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)]

/-- **Physical measure on an attractor** (Young 2002; Section 2 of `arXiv:2605.14405v1`): a Borel
probability measure $\mu$ supported on a compact set $\mathcal{A} \subset \mathbb{R}^d$
($\mu(\mathcal{A}^c) = 0$), invariant under $\phi_T$, admitting a Borel basin
$V \subset \mathbb{R}^d$ of strictly positive Lebesgue measure such that time averages along
$\phi_T$-orbits converge to $\int_{\mathcal{A}} g\,d\mu$ for every continuous observable
$g : \mathbb{R}^d \to \mathbb{R}$ and every $x \in V$. -/
structure IsPhysicalMeasureOn {d : ℕ}
    (φ_T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  compact_attractor : IsCompact A
  prob_measure : IsProbabilityMeasure μ
  supported_on : μ Aᶜ = 0
  measurePreserving : MeasurePreserving φ_T μ μ
  exists_basin :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet V ∧ 0 < volume V ∧
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Continuous g → ∀ x ∈ V,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (φ_T^[i] x))
          atTop (𝓝 (∫ y in A, g y ∂μ))

/-- Any ergodic probability measure $\mu$ supported on a compact set $\mathcal{A}$ that is a
physical measure on a positive-Lebesgue-measure basin $V$ of $\mu$-generic points satisfies
`IsPhysicalMeasureOn`. -/
theorem isPhysicalMeasureOn_of_ergodic_genericBasin {d : ℕ}
    {φ_T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A V : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) [IsProbabilityMeasure μ] (hsupp : μ Aᶜ = 0)
    (herg : Ergodic φ_T μ) (hV_meas : MeasurableSet V) (hV_pos : 0 < volume V)
    (hgen : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Continuous g → ∀ x ∈ V,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (φ_T^[i] x))
        atTop (𝓝 (∫ y, g y ∂μ))) :
    IsPhysicalMeasureOn φ_T A μ where
  compact_attractor := hA
  prob_measure := inferInstance
  supported_on := hsupp
  measurePreserving := herg.toMeasurePreserving
  exists_basin := ⟨V, hV_meas, hV_pos, fun g hg x hx ↦ by
    rw [setIntegral_eq_integral_of_compl_null hsupp]
    exact hgen g hg x hx⟩

private lemma tendsto_cesaro_real {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  let B : ℝ := ∑ i ∈ Finset.range N, |a i - L|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ n ≥ M₀, B / (n : ℝ) < ε / 2 := by
    have hdiv : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hdiv) (ε / 2) (half_pos hε)
    exact ⟨M₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg, hB] using hM₀ n hn⟩
  refine ⟨max N (max M₀ 1), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnM : M₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsum_L : (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, L = L := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hdiff : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, a i) - L =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (a i - L) := by
    conv_lhs => rw [← hsum_L]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsplit : ∑ i ∈ Finset.range n, (a i - L) =
      (∑ i ∈ Finset.range N, (a i - L)) + ∑ i ∈ Finset.Ico N n, (a i - L) :=
    (Finset.sum_range_add_sum_Ico (fun i ↦ a i - L) hnN).symm
  have hhead : |∑ i ∈ Finset.range N, (a i - L)| ≤ B :=
    Finset.abs_sum_le_sum_abs _ _
  have htail : |∑ i ∈ Finset.Ico N n, (a i - L)| ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc
      |∑ i ∈ Finset.Ico N n, (a i - L)|
        ≤ ∑ i ∈ Finset.Ico N n, |a i - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico N n, (ε / 2) :=
        Finset.sum_le_sum fun i hi ↦ (Real.dist_eq (a i) L ▸ hN i (Finset.mem_Ico.mp hi).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htot : |∑ i ∈ Finset.range n, (a i - L)| ≤ B + (n : ℝ) * (ε / 2) := by
    rw [hsplit]
    have hn_sub : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n N)
    calc
      |(∑ i ∈ Finset.range N, (a i - L)) + ∑ i ∈ Finset.Ico N n, (a i - L)|
        ≤ |∑ i ∈ Finset.range N, (a i - L)| + |∑ i ∈ Finset.Ico N n, (a i - L)| :=
          abs_add_le _ _
      _ ≤ B + ((n - N : ℕ) : ℝ) * (ε / 2) := add_le_add hhead htail
      _ ≤ B + (n : ℝ) * (ε / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hn_sub (half_pos hε).le)
  calc
    (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, (a i - L)|
      ≤ (n : ℝ)⁻¹ * (B + (n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
    _ = B / (n : ℝ) + ε / 2 := by
        rw [mul_add, inv_mul_eq_div, inv_mul_cancel_left₀ hn_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hM₀ n hnM) le_rfl
    _ = ε := add_halves ε

/-- Concrete 3D Euclidean non-vacuity witness for `IsPhysicalMeasureOn`: on
`EuclideanSpace ℝ (Fin 3)`, the contracting diffeomorphism
$\phi_T(x) = x_0 + \frac{1}{2}(x - x_0)$ around $x_0 = (1, -2, 3)$ admits $\mu = \delta_{x_0}$ as
an invariant physical measure supported on the compact singleton attractor $\mathcal{A} = \{x_0\}$
with positive-volume open basin $V = B(x_0, 1)$. -/
theorem exists_isPhysicalMeasureOn_threeD_witness :
    ∃ (φ_T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (A : Set (EuclideanSpace ℝ (Fin 3)))
      (μ : Measure (EuclideanSpace ℝ (Fin 3))),
      Continuous φ_T ∧ Function.Bijective φ_T ∧ IsPhysicalMeasureOn φ_T A μ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, -2, 3]
  let φ_T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ x₀ + (1 / 2 : ℝ) • (x - x₀)
  let A : Set (EuclideanSpace ℝ (Fin 3)) := {x₀}
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac x₀
  have hcont : Continuous φ_T := by fun_prop
  have hbij : Function.Bijective φ_T := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ x₀ + (2 : ℝ) • (y - x₀), ?_, ?_⟩
    · intro x
      simp only [φ_T, add_sub_cancel_left, smul_smul]
      norm_num
    · intro y
      simp only [φ_T, add_sub_cancel_left, smul_smul]
      norm_num
  have hφ_x₀ : φ_T x₀ = x₀ := by simp [φ_T]
  have hiter : ∀ i : ℕ, ∀ x, φ_T^[i] x - x₀ = ((1 / 2 : ℝ) ^ i) • (x - x₀) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hsub : φ_T (φ_T^[k] x) - x₀ = (1 / 2 : ℝ) • (φ_T^[k] x - x₀) := by simp [φ_T]
      rw [Function.iterate_succ_apply', hsub, ih x, smul_smul, pow_succ']
  refine ⟨φ_T, A, μ, hcont, hbij, ⟨isCompact_singleton, inferInstance, ?_, ⟨hcont.measurable, ?_⟩,
    ⟨Metric.ball x₀ 1, measurableSet_ball, Metric.measure_ball_pos volume x₀ one_pos, ?_⟩⟩⟩
  · simp [μ, A, Measure.dirac_apply' _ isCompact_singleton.measurableSet.compl]
  · rw [Measure.map_dirac' hcont.measurable, hφ_x₀]
  · intro g hg x _
    have hlim_pt : Tendsto (fun i : ℕ ↦ φ_T^[i] x) atTop (𝓝 x₀) := by
      have h0 : Tendsto (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ i) • (x - x₀)) atTop (𝓝 (0 : _)) := by
        simpa only [zero_smul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).smul_const (x - x₀)
      have h1 : Tendsto (fun i : ℕ ↦ x₀ + ((1 / 2 : ℝ) ^ i) • (x - x₀)) atTop (𝓝 x₀) := by
        simpa only [add_zero] using h0.const_add x₀
      refine h1.congr fun i ↦ ?_
      rw [← hiter i x, add_sub_cancel]
    have hg_lim : Tendsto (fun i : ℕ ↦ g (φ_T^[i] x)) atTop (𝓝 (g x₀)) :=
      (hg.tendsto x₀).comp hlim_pt
    have hint_eq : (∫ y in A, g y ∂μ) = g x₀ := by
      rw [setIntegral_eq_integral_of_compl_null
        (by simp [μ, A, Measure.dirac_apply' _ isCompact_singleton.measurableSet.compl]),
        integral_dirac' _ _ hg.stronglyMeasurable]
    rw [hint_eq]
    simpa only [smul_eq_mul] using tendsto_cesaro_real hg_lim

end AutonomousDynamics

/-! ### Part 2: Training Objectives and Second-Order Taylor Neighborhood ODE (Sections 3–4) -/

section NeighborhoodTraining

/-- Short-term trajectory rollout loss:
$\mathcal{L}_{\mathrm{traj}}(\theta) = \frac{1}{S \cdot |\mathcal{D}|}
\sum_{\alpha \in \mathcal{D}} \sum_{s=1}^S
\|\phi_{s\Delta t;\theta}(u_\alpha(0)) - u_\alpha(s)\|_2^2$. -/
def trajectoryLoss {E ι : Type*} [NormedAddCommGroup E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ : ℕ → E → E) : ℝ :=
  (1 / ((S : ℝ) * (D.card : ℝ))) *
    ∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S, ‖φ_θ s (u α 0) - u α s‖ ^ 2

/-- Statistically accurate regularized loss:
$\mathcal{L}_{\mathrm{stat}}(\theta) =
\mathcal{L}_{\mathrm{traj}}(\theta) + \lambda \cdot \ell(\mu_\theta, \mu)$. -/
def statisticalLoss {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ : ℕ → E → E)
    (ℓ : Measure E → Measure E → ℝ) (μ_θ μ : Measure E) (lam : ℝ) : ℝ :=
  trajectoryLoss S D u φ_θ + lam * ℓ μ_θ μ

/-- Neighborhood-regularized training objective:
$\mathcal{L}(\theta) = \mathcal{L}_{\mathrm{traj}}(\theta) +
\lambda \cdot \frac{1}{S \cdot |\mathcal{D}|} \sum_{\alpha \in \mathcal{D}} \sum_{s=1}^S
\ell((\phi_{s\Delta t;\theta})_\#(\mu|_{U_\alpha}), (\phi_{s\Delta t})_\#(\mu|_{U_\alpha}))$. -/
noncomputable def neighborhoodLoss {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ φ : ℕ → E → E)
    (μ : Measure E) (U : ι → Set E) (ℓ : Measure E → Measure E → ℝ) (lam : ℝ) : ℝ :=
  trajectoryLoss S D u φ_θ +
    lam * ((1 / ((S : ℝ) * (D.card : ℝ))) *
      ∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S,
        ℓ (Measure.map (φ_θ s) (μ.restrict (U α)))
          (Measure.map (φ s) (μ.restrict (U α))))

/-- Restricted-image form of the neighborhood-regularized training objective matching
$\ell((\phi_{s\Delta t;\theta})_\#\mu|_{\phi_{s\Delta t;\theta}(U_\alpha)},
(\phi_{s\Delta t})_\#\mu|_{\phi_{s\Delta t}(U_\alpha)})$ in
`\label{eqn: neighborhood loss function}`. -/
noncomputable def neighborhoodLossRestrictedImage {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ φ : ℕ → E → E)
    (μ : Measure E) (U : ι → Set E) (ℓ : Measure E → Measure E → ℝ) (lam : ℝ) : ℝ :=
  trajectoryLoss S D u φ_θ +
    lam * ((1 / ((S : ℝ) * (D.card : ℝ))) *
      ∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S,
        ℓ ((Measure.map (φ_θ s) μ).restrict (φ_θ s '' U α))
          ((Measure.map (φ s) μ).restrict (φ s '' U α)))

/-- Sample-based empirical neighborhood loss using `empiricalMMDSq`. -/
noncomputable def empiricalNeighborhoodLoss {E ι : Type*} [NormedAddCommGroup E]
    (S K : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ : ℕ → E → E)
    (uNbr uModelNbr : ι → ℕ → Fin K → E) (κ : E → E → ℝ) (lam : ℝ) : ℝ :=
  trajectoryLoss S D u φ_θ +
    lam * ((1 / ((S : ℝ) * (D.card : ℝ))) *
      ∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S, empiricalMMDSq κ (uNbr α s) (uModelNbr α s))

/-- Nonnegativity of `trajectoryLoss`. -/
theorem trajectoryLoss_nonneg {E ι : Type*} [NormedAddCommGroup E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ : ℕ → E → E) :
    0 ≤ trajectoryLoss S D u φ_θ := by
  unfold trajectoryLoss
  positivity

/-- Vanishing of `trajectoryLoss` when all predicted rollout states match the data trajectories. -/
theorem trajectoryLoss_eq_zero_of_eq {E ι : Type*} [NormedAddCommGroup E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ : ℕ → E → E)
    (h : ∀ α ∈ D, ∀ s ∈ Finset.Icc 1 S, φ_θ s (u α 0) = u α s) :
    trajectoryLoss S D u φ_θ = 0 := by
  unfold trajectoryLoss
  have hsum : (∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S, ‖φ_θ s (u α 0) - u α s‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    rw [h α hα s hs, sub_self, norm_zero, sq_eq_zero_iff]
  rw [hsum, mul_zero]

/-- Nonnegativity of `neighborhoodLoss` whenever `0 ≤ lam` and the measure discrepancy `ℓ` is
nonnegative (such as `populationMMDSq κ` for a positive-semidefinite kernel). -/
theorem neighborhoodLoss_nonneg {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ φ : ℕ → E → E)
    (μ : Measure E) (U : ι → Set E) (ℓ : Measure E → Measure E → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hℓ : ∀ ν₁ ν₂, 0 ≤ ℓ ν₁ ν₂) :
    0 ≤ neighborhoodLoss S D u φ_θ φ μ U ℓ lam := by
  unfold neighborhoodLoss
  have h1 := trajectoryLoss_nonneg S D u φ_θ
  have h2 : 0 ≤ (1 / ((S : ℝ) * (D.card : ℝ))) *
      ∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S,
        ℓ (Measure.map (φ_θ s) (μ.restrict (U α)))
          (Measure.map (φ s) (μ.restrict (U α))) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun s _ ↦ hℓ _ _)
  linarith [mul_nonneg hlam h2]

/-- Exact vanishing of `neighborhoodLoss` when the surrogate time-$s\Delta t$ maps reproduce
trajectories on $\mathcal{D}$ and agree with $\phi_{s\Delta t}$ on $\mathcal{A}$ (with
$\mu(\mathcal{A}^c) = 0$) for any self-vanishing discrepancy such as `populationMMDSq κ`. -/
theorem neighborhoodLoss_eq_zero_of_eqOn {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : ℕ) (D : Finset ι) (u : ι → ℕ → E) (φ_θ φ : ℕ → E → E)
    (μ : Measure E) (A : Set E) (hcompl : μ Aᶜ = 0)
    (U : ι → Set E) (κ : E → E → ℝ) (lam : ℝ)
    (htraj : ∀ α ∈ D, ∀ s ∈ Finset.Icc 1 S, φ_θ s (u α 0) = u α s)
    (hflow : ∀ s ∈ Finset.Icc 1 S, Set.EqOn (φ_θ s) (φ s) A) :
    neighborhoodLoss S D u φ_θ φ μ U (populationMMDSq κ) lam = 0 := by
  unfold neighborhoodLoss
  rw [trajectoryLoss_eq_zero_of_eq S D u φ_θ htraj, zero_add]
  have hterm : ∀ α ∈ D, ∀ s ∈ Finset.Icc 1 S,
      populationMMDSq κ (Measure.map (φ_θ s) (μ.restrict (U α)))
        (Measure.map (φ s) (μ.restrict (U α))) = 0 := by
    intro α _ s hs
    have hae_μ : φ_θ s =ᵐ[μ] φ s :=
      ae_iff.mpr (measure_mono_null (t := Aᶜ)
        (fun x (hx : φ_θ s x ≠ φ s x) (hxA : x ∈ A) ↦ hx (hflow s hs hxA)) hcompl)
    have hae_rest : φ_θ s =ᵐ[μ.restrict (U α)] φ s :=
      ae_restrict_of_ae hae_μ
    rw [Measure.map_congr hae_rest, populationMMDSq_self]
  have hsum : (∑ α ∈ D, ∑ s ∈ Finset.Icc 1 S,
      populationMMDSq κ (Measure.map (φ_θ s) (μ.restrict (U α)))
        (Measure.map (φ s) (μ.restrict (U α)))) = 0 :=
    Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun s hs ↦ hterm α hα s hs
  rw [hsum, mul_zero, mul_zero]

/-- Coupled second-order Taylor neighborhood ODE vector field:
$\mathcal{F}_\theta(u, w) =
(f_\theta(u),\; Df_\theta|_u[w] + \frac{1}{2} D^2 f_\theta|_u[w, w])$. -/
noncomputable def neighborhoodTaylorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : E × E) : E × E :=
  (f p.1,
    fderiv ℝ f p.1 p.2 + (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) p.1 p.2 p.2)

/-- Definitional unfolding of `neighborhoodTaylorField`. -/
theorem neighborhoodTaylorField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u w : E) :
    neighborhoodTaylorField f (u, w) =
      (f u, fderiv ℝ f u w + (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) u w w) :=
  rfl

/-- Along any solution $(u(t), w(t))$ of the coupled neighborhood ODE
`\label{eqn: neighborhood neural ode}`, the reconstructed neighbor $v(t) = u(t) + w(t)$ satisfies
$v'(t) - f(v(t)) = -(f(u(t) + w(t)) - f(u(t)) - Df|_{u(t)}[w(t)] -
\frac{1}{2} D^2 f|_{u(t)}[w(t), w(t)])$. -/
theorem hasDerivAt_reconstructed_sub_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u w : ℝ → E} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t)
    (hw : HasDerivAt w
      (fderiv ℝ f (u t) (w t) +
        (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) (u t) (w t) (w t)) t) :
    HasDerivAt (fun s ↦ u s + w s)
      (f (u t + w t) -
        (f (u t + w t) - f (u t) - fderiv ℝ f (u t) (w t) -
          (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) (u t) (w t) (w t))) t := by
  convert hu.add hw using 1
  abel

private lemma taylor2_segment_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ 3 f) (u w : E) :
    let g : ℝ → E := fun t ↦ f (u + t • w)
    let df : E → E →L[ℝ] E := fun x ↦ fderiv ℝ f x
    let d2f : E → E →L[ℝ] (E →L[ℝ] E) := fun x ↦ fderiv ℝ df x
    let d3f : E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E)) := fun x ↦ fderiv ℝ d2f x
    (∀ t : ℝ, HasDerivAt g (df (u + t • w) w) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ df (u + s • w) w) (d2f (u + t • w) w w) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ d2f (u + s • w) w w) (d3f (u + t • w) w w w) t) ∧
    (∀ t : ℝ, iteratedDeriv 3 g t = d3f (u + t • w) w w w) ∧
    taylorWithinEval g 2 (Set.uIcc 0 1) 0 1 =
      f u + df u w + (1 / 2 : ℝ) • d2f u w w := by
  intro g df d2f d3f
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ u + s • w) w t := fun t ↦ by
    simpa only [zero_add, one_smul] using ((hasDerivAt_id' t).smul_const w).const_add u
  have hg1 : ∀ t : ℝ, HasDerivAt g (df (u + t • w) w) t := fun t ↦
    (hf.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hdf_smooth : ContDiff ℝ 2 df := hf.fderiv_right (by norm_num)
  have hg2 : ∀ t : ℝ, HasDerivAt (fun s ↦ df (u + s • w) w) (d2f (u + t • w) w w) t :=
    fun t ↦ by
      have hd :=
        (hdf_smooth.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt (x := u + t • w)
      have hc :
          HasFDerivAt (fun x ↦ df x w) ((ContinuousLinearMap.apply ℝ E w).comp (d2f (u + t • w)))
            (u + t • w) :=
        (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (u + t • w) hd
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using hc.comp_hasDerivAt t (hγ t)
  have hd2f_smooth : ContDiff ℝ 1 d2f := hdf_smooth.fderiv_right (by norm_num)
  have hg3 : ∀ t : ℝ, HasDerivAt (fun s ↦ d2f (u + s • w) w w) (d3f (u + t • w) w w w) t :=
    fun t ↦ by
      have hd :=
        (hd2f_smooth.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt (x := u + t • w)
      have hc1 : HasFDerivAt (fun x ↦ d2f x w)
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).comp (d3f (u + t • w))) (u + t • w) :=
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).hasFDerivAt.comp (u + t • w) hd
      have hc2 : HasFDerivAt (fun x ↦ d2f x w w)
          ((ContinuousLinearMap.apply ℝ E w).comp
            ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) w).comp (d3f (u + t • w))))
          (u + t • w) :=
        (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (u + t • w) hc1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using hc2.comp_hasDerivAt t (hγ t)
  have hit3 : ∀ t : ℝ, iteratedDeriv 3 g t = d3f (u + t • w) w w w := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h_d1 : deriv g = fun s ↦ df (u + s • w) w := funext fun s ↦ (hg1 s).deriv
    have h_d2 : deriv (fun s ↦ df (u + s • w) w) = fun s ↦ d2f (u + s • w) w w :=
      funext fun s ↦ (hg2 s).deriv
    rw [h_d1, h_d2, (hg3 t).deriv]
  have htay : taylorWithinEval g 2 (Set.uIcc 0 1) 0 1 =
      f u + df u w + (1 / 2 : ℝ) • d2f u w w := by
    have hu_diff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
    have hg_smooth : ContDiff ℝ 3 g :=
      hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have h_id1 : derivWithin g (Set.uIcc 0 1) 0 = df u w := by
      rw [iteratedDerivWithin_one.symm,
        iteratedDerivWithin_eq_iteratedDeriv hu_diff (hg_smooth.contDiffAt.of_le (by norm_num))
          h0_mem,
        iteratedDeriv_one, (hg1 0).deriv, zero_smul, add_zero]
    have h_id2 : iteratedDerivWithin 2 g (Set.uIcc 0 1) 0 = d2f u w w := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu_diff (hg_smooth.contDiffAt.of_le (by norm_num))
          h0_mem,
        iteratedDeriv_succ, iteratedDeriv_one]
      have h_d1 : deriv g = fun s ↦ df (u + s • w) w := funext fun s ↦ (hg1 s).deriv
      rw [h_d1, (hg2 0).deriv, zero_smul, add_zero]
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    dsimp only [g]
    rw [iteratedDerivWithin_one, h_id1, h_id2]
    norm_num [zero_smul, add_zero]
  exact ⟨hg1, hg2, hg3, hit3, htay⟩

/-- **Cubic $O(\|w\|^3)$ Taylor remainder bound** for the second-order neighborhood approximation
`\label{eqn: neighborhood neural ode}`: if $f$ is $C^3$ and its third derivative along the segment
$[u, u + w]$ is bounded by $M_3 \ge 0$, then
$\|f(u + w) - f(u) - Df|_u[w] - \frac{1}{2} D^2 f|_u[w, w]\| \le \frac{M_3}{6} \|w\|^3$. -/
theorem taylor2_remainder_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 3 f) (u w : E) {M₃ : ℝ}
    (hM₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w)‖ ≤ M₃) :
    ‖f (u + w) - f u - fderiv ℝ f u w -
      (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) u w w‖ ≤
      (M₃ / 6) * ‖w‖ ^ 3 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨_, _, _, hit3, htay⟩ := taylor2_segment_iteratedDeriv hf u w
  let g : ℝ → E := fun t ↦ f (u + t • w)
  have hg_smooth : ContDiffOn ℝ 3 g (Set.uIcc 0 1) :=
    (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have hrem := taylor_integral_remainder (f := g) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 2) hg_smooth
  have hg1_eq : g 1 = f (u + w) := by simp [g]
  rw [hg1_eq, htay, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at hrem
  rw [hrem]
  have hu_diff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(((1 : ℝ) - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
          iteratedDerivWithin 3 g (Set.uIcc 0 1) t‖ ≤
        (((1 : ℝ) - t) ^ 2 / 2) * (M₃ * ‖w‖ ^ 3) := by
    intro t ht
    have ht_uIcc : t ∈ Set.uIcc (0 : ℝ) 1 := Set.Icc_subset_uIcc ht
    have hid_eq : iteratedDerivWithin 3 g (Set.uIcc 0 1) t =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w) w w w := by
      have hg3_at : ContDiffAt ℝ 3 g t :=
        (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv hu_diff hg3_at ht_uIcc, hit3 t]
    rw [norm_smul, hid_eq, Real.norm_of_nonneg (by positivity)]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w) w w w‖
        ≤ ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w) w w‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ w
      _ ≤ (‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w) w‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)
      _ ≤ ((‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w)‖ * ‖w‖) * ‖w‖) *
            ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w))
            (norm_nonneg w)
      _ = ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) (u + t • w)‖ * ‖w‖ ^ 3 := by ring
      _ ≤ M₃ * ‖w‖ ^ 3 := mul_le_mul_of_nonneg_right (hM₃ t ht) (by positivity)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (((1 : ℝ) - t) ^ 2 / 2) * (M₃ * ‖w‖ ^ 3)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (((1 : ℝ) - t) ^ 2 / 2) * (M₃ * ‖w‖ ^ 3)).intervalIntegrable 0 1
  have h_int_bound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun t ht ↦ hnorm_le t ⟨ht.1.le, ht.2⟩) hint_rhs
  have hint_val :
      (∫ t in (0 : ℝ)..1, (((1 : ℝ) - t) ^ 2 / 2) * (M₃ * ‖w‖ ^ 3)) = (M₃ / 6) * ‖w‖ ^ 3 := by
    have hpoly : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (-((1 - s) ^ 3 / 6)) * (M₃ * ‖w‖ ^ 3))
          ((((1 : ℝ) - t) ^ 2 / 2) * (M₃ * ‖w‖ ^ 3)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext s; simp
        · norm_num
      have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t :=
        h1.pow 3
      convert ((h3.div_const 6).neg).mul_const (M₃ * ‖w‖ ^ 3) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hpoly t) hint_rhs]
    ring
  exact h_int_bound.trans_eq hint_val

/-- A vector field $f : E \to E$ is quadratic if it is $C^3$ and its third Fréchet derivative
vanishes identically on $E$. -/
def IsQuadraticVectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : Prop :=
  ContDiff ℝ 3 f ∧
    ∀ x : E, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) x = 0

/-- For any quadratic vector field $f$, the second-order Taylor expansion in
`\label{eqn: neighborhood neural ode}` has identically zero remainder for all $u, w \in E$. -/
theorem quadratic_taylor2_exact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : IsQuadraticVectorField f) (u w : E) :
    f (u + w) =
      f u + fderiv ℝ f u w + (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) u w w := by
  have hnorm := taylor2_remainder_norm_le hf.1 u w fun t _ ↦ by
    rw [hf.2 (u + t • w), norm_zero]
  rw [zero_div, zero_mul] at hnorm
  have hsub : f (u + w) - f u - fderiv ℝ f u w -
      (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) u w w = 0 :=
    norm_le_zero_iff.mp hnorm
  rw [sub_sub, sub_sub] at hsub
  exact (sub_eq_zero.mp hsub).trans (add_assoc _ _ _).symm

/-- **Exact trajectory reconstruction for quadratic vector fields**: if $f$ is quadratic and
$(u(t), w(t))$ solves the coupled second-order Taylor neighborhood ODE
`\label{eqn: neighborhood neural ode}`, then $v(t) = u(t) + w(t)$ solves the exact ODE
$\dot{v}(t) = f(v(t))$ with zero approximation error. -/
theorem reconstructed_solves_ode_of_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : IsQuadraticVectorField f) {u w : ℝ → E} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t)
    (hw : HasDerivAt w
      (fderiv ℝ f (u t) (w t) +
        (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ f y) (u t) (w t) (w t)) t) :
    HasDerivAt (fun s ↦ u s + w s) (f (u t + w t)) t := by
  have hex := quadratic_taylor2_exact hf (u t) (w t)
  rw [add_assoc] at hex
  convert hu.add hw using 1

private lemma isQuadraticVectorField_of_constant_hessian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} (hf : ContDiff ℝ ⊤ f)
    {J : E → E →L[ℝ] E} (hJ : ∀ x, fderiv ℝ f x = J x)
    (H : E →L[ℝ] (E →L[ℝ] E)) (hH : ∀ x, fderiv ℝ J x = H) :
    IsQuadraticVectorField f := by
  refine ⟨hf.of_le (by norm_num), fun x ↦ ?_⟩
  have h1 : (fun y ↦ fderiv ℝ f y) = J := funext hJ
  have h2 : (fun y ↦ fderiv ℝ J y) = fun _ ↦ H := funext hH
  rw [h1, h2]
  exact (hasFDerivAt_const H x).fderiv

/-- The 3D Lorenz 63 vector field is quadratic (`IsQuadraticVectorField`), so the second-order
Taylor neighborhood ODE `\label{eqn: neighborhood neural ode}` is exact on Lorenz 63. -/
theorem isQuadraticVectorField_lorenz63 (σ ρ β : ℝ) :
    IsQuadraticVectorField (lorenz63Field σ ρ β) :=
  isQuadraticVectorField_of_constant_hessian (contDiff_lorenz63Field σ ρ β)
    (fderiv_lorenz63Field σ ρ β) (lorenz63Hessian σ ρ β 0)
    (fderiv_lorenz63Jacobian σ ρ β)

/-- The 4D hyperchaotic Chen vector field is quadratic (`IsQuadraticVectorField`), so the
second-order Taylor neighborhood ODE `\label{eqn: neighborhood neural ode}` is exact on
hyperchaotic Chen. -/
theorem isQuadraticVectorField_hyperchaoticChen (a b c d r : ℝ) :
    IsQuadraticVectorField (hyperchaoticChenField a b c d r) :=
  isQuadraticVectorField_of_constant_hessian (contDiff_hyperchaoticChenField a b c d r)
    (fderiv_hyperchaoticChenField a b c d r) (hyperchaoticChenHessian a b c d r 0)
    (fderiv_hyperchaoticChenJacobian a b c d r)

/-- The $d$-dimensional periodic Lorenz 96 vector field is quadratic (`IsQuadraticVectorField`), so
the second-order Taylor neighborhood ODE `\label{eqn: neighborhood neural ode}` is exact on
Lorenz 96. -/
theorem isQuadraticVectorField_lorenz96 (d : ℕ) [NeZero d] (F : ℝ) :
    IsQuadraticVectorField (lorenz96Field d F) :=
  isQuadraticVectorField_of_constant_hessian (contDiff_lorenz96Field d F)
    (fderiv_lorenz96Field d F) (lorenz96Hessian d) (fderiv_lorenz96Jacobian d)

end NeighborhoodTraining

/-! ### Part 3: Evaluation Metrics and Coupled Variational Equation (Appendix D) -/

section EvaluationAndVariational

/-- Normalized root mean squared error at a time point (Appendix D.1):
$\mathrm{NRMSE}^i(t_j) = \frac{1}{\sqrt{d}} \|\hat{u}^i(t_j) - u^i(t_j)\|_2^2$. -/
noncomputable def trajNRMSE (d : ℕ) (uHat u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / √(d : ℝ)) * ‖uHat - u‖ ^ 2

/-- Nonnegativity of `trajNRMSE`. -/
theorem trajNRMSE_nonneg (d : ℕ) (uHat u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ trajNRMSE d uHat u := by
  unfold trajNRMSE
  positivity

/-- Vanishing of `trajNRMSE` when predicted and ground-truth states agree. -/
@[simp]
theorem trajNRMSE_self (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    trajNRMSE d u u = 0 := by
  simp [trajNRMSE]

/-- Mean normalized root mean squared error across $m$ test trajectories (Appendix D.1):
$\mathrm{NRMSE}(t_j) = \frac{1}{m} \sum_{i=1}^m \mathrm{NRMSE}^i(t_j)$. -/
noncomputable def meanNRMSE {ι : Type*} (d : ℕ) (I : Finset ι)
    (uHat u : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (I.card : ℝ)) * ∑ i ∈ I, trajNRMSE d (uHat i) (u i)

/-- Valid prediction time (`VPT`, Appendix D.1):
$\mathrm{VPT}^i = \lambda_1 \cdot \sup \{T \in \mathbb{R} \mid \forall t \le T,\
\mathrm{NRMSE}^i(t) \le \varepsilon\}$. -/
noncomputable def validPredictionTime (lam₁ eps : ℝ) (nrmse : ℝ → ℝ) : ℝ :=
  lam₁ * sSup {T : ℝ | ∀ t ≤ T, nrmse t ≤ eps}

/-- Lower bound on `validPredictionTime` when $\lambda_1 \ge 0$, the threshold set is bounded above,
and $\mathrm{NRMSE}(t) \le \varepsilon$ holds for all $t \le T_0$. -/
theorem le_validPredictionTime_of_forall {lam₁ eps T₀ : ℝ} {nrmse : ℝ → ℝ}
    (hlam : 0 ≤ lam₁) (hbdd : BddAbove {T : ℝ | ∀ t ≤ T, nrmse t ≤ eps})
    (hT₀ : ∀ t ≤ T₀, nrmse t ≤ eps) :
    lam₁ * T₀ ≤ validPredictionTime lam₁ eps nrmse :=
  mul_le_mul_of_nonneg_left (le_csSup hbdd hT₀) hlam

/-- Upper bound on `validPredictionTime` when $\lambda_1 \ge 0$, the threshold set is nonempty,
and $\varepsilon < \mathrm{NRMSE}(t_1)$ at some time $t_1$. -/
theorem validPredictionTime_le_of_exists {lam₁ eps T₀ t₁ : ℝ} {nrmse : ℝ → ℝ}
    (hlam : 0 ≤ lam₁) (hT₀ : ∀ t ≤ T₀, nrmse t ≤ eps) (ht₁ : eps < nrmse t₁) :
    validPredictionTime lam₁ eps nrmse ≤ lam₁ * t₁ := by
  refine mul_le_mul_of_nonneg_left (csSup_le ⟨T₀, hT₀⟩ fun T hT ↦ ?_) hlam
  by_contra hlt
  exact not_le.mpr ht₁ (hT t₁ (not_le.mp hlt).le)

/-- Mean valid prediction time across $m$ test trajectories (Appendix D.1):
$\mathrm{VPT} = \frac{1}{m} \sum_{i=1}^m \mathrm{VPT}^i$. -/
noncomputable def meanValidPredictionTime {ι : Type*} (I : Finset ι)
    (vpt : ι → ℝ) : ℝ :=
  (1 / (I.card : ℝ)) * ∑ i ∈ I, vpt i

/-- Frobenius norm $\|A\|_F = \sqrt{\sum_{j=0}^{d-1} \|A e_j\|_2^2}$ of a continuous linear
operator $A$ on `EuclideanSpace ℝ (Fin d)` (Appendix D.3). -/
noncomputable def frobeniusNormCLM {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(∑ j : Fin d, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)

/-- Nonnegativity of `frobeniusNormCLM`. -/
theorem frobeniusNormCLM_nonneg {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 ≤ frobeniusNormCLM A :=
  Real.sqrt_nonneg _

/-- Operator norm is dominated by the Frobenius norm: $\|A\|_{\mathrm{op}} \le \|A\|_F$. -/
theorem opNorm_le_frobeniusNormCLM {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖A‖ ≤ frobeniusNormCLM A := by
  refine ContinuousLinearMap.opNorm_le_bound A (frobeniusNormCLM_nonneg A) fun x ↦ ?_
  let b := PiLp.basisFun 2 ℝ (Fin d)
  have hx_sum : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    have h := (b.sum_repr x).symm
    simpa [b] using h
  have hAx : A x = ∑ j : Fin d, x j • A (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul A (x j) _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d ↦ |x j|) (fun j : Fin d ↦ ‖A (EuclideanSpace.single j (1 : ℝ))‖)
  have hx_sq : (∑ j : Fin d, |x j| ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ sq_abs (x j)
  calc
    ‖A x‖ = ‖∑ j : Fin d, x j • A (EuclideanSpace.single j (1 : ℝ))‖ := by rw [hAx]
    _ ≤ ∑ j : Fin d, ‖x j • A (EuclideanSpace.single j (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |x j| * ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ = √((∑ j : Fin d, |x j| * ‖A (EuclideanSpace.single j (1 : ℝ))‖) ^ 2) :=
      (Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (abs_nonneg _) (norm_nonneg _))).symm
    _ ≤ √((∑ j : Fin d, |x j| ^ 2) * ∑ j : Fin d, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) :=
      Real.sqrt_le_sqrt hcs
    _ = frobeniusNormCLM A * ‖x‖ := by
      rw [hx_sq, mul_comm, Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
        Real.sqrt_sq (norm_nonneg x), frobeniusNormCLM]

/-- Definiteness of `frobeniusNormCLM`: $\|A\|_F = 0 \iff A = 0$. -/
theorem frobeniusNormCLM_eq_zero_iff {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    frobeniusNormCLM A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [← norm_le_zero_iff]
    exact (opNorm_le_frobeniusNormCLM A).trans_eq h
  · rintro rfl
    simp [frobeniusNormCLM]

/-- Relative vector field error (Appendix D.3):
$\mathrm{RelVectorFieldError}(u) = \frac{\|f_\theta(u) - f(u)\|_2}{\|f(u)\|_2}$. -/
noncomputable def relVectorFieldError {E : Type*} [NormedAddCommGroup E]
    (f_θ f : E → E) (u : E) : ℝ :=
  ‖f_θ u - f u‖ / ‖f u‖

/-- Relative Jacobian error in Frobenius norm (Appendix D.3):
$\mathrm{RelJacobianError}(u) = \frac{\|Df_\theta(u) - Df(u)\|_F}{\|Df(u)\|_F}$. -/
noncomputable def relJacobianError {d : ℕ}
    (f_θ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  frobeniusNormCLM (fderiv ℝ f_θ u - fderiv ℝ f u) / frobeniusNormCLM (fderiv ℝ f u)

/-- Nonnegativity of `relVectorFieldError` and `relJacobianError`. -/
theorem relErrors_nonneg {d : ℕ}
    (f_θ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ relVectorFieldError f_θ f u ∧ 0 ≤ relJacobianError f_θ f u :=
  ⟨div_nonneg (norm_nonneg _) (norm_nonneg _),
    div_nonneg (frobeniusNormCLM_nonneg _) (frobeniusNormCLM_nonneg _)⟩

/-- Vanishing of `relVectorFieldError` and `relJacobianError` when $f_\theta$ agrees with $f$ on a
neighborhood of $u$. -/
theorem relErrors_eq_zero_of_eventuallyEq {d : ℕ}
    {f_θ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} (h : f_θ =ᶠ[𝓝 u] f) :
    relVectorFieldError f_θ f u = 0 ∧ relJacobianError f_θ f u = 0 := by
  refine ⟨?_, ?_⟩
  · simp [relVectorFieldError, h.eq_of_nhds]
  · simp [relJacobianError, h.fderiv_eq, frobeniusNormCLM]

/-- Coupled autonomous ODE and fundamental-matrix variational equation:
$\dot{u}(t) = f(u(t))$, $\dot{M}_u(t) = Df|_{u(t)} M_u(t)$ with $(u(0), M_u(0)) = (u_0, I)$. -/
def SolvesVariationalEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u : ℝ → E) (M : ℝ → E →L[ℝ] E) (u₀ : E) : Prop :=
  u 0 = u₀ ∧ M 0 = ContinuousLinearMap.id ℝ E ∧
    (∀ t : ℝ, HasDerivAt u (f (u t)) t) ∧
    (∀ t : ℝ, HasDerivAt M ((fderiv ℝ f (u t)).comp (M t)) t)

/-- Any directional perturbation $w(t) = M_u(t)w_0$ induced by a fundamental matrix
solution `M` of `SolvesVariationalEq` solves the linearized perturbation ODE
$\dot{w}(t) = Df|_{u(t)}[w(t)]$ with $w(0) = w_0$. -/
theorem hasDerivAt_variational_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u : ℝ → E} {M : ℝ → E →L[ℝ] E} {u₀ : E}
    (hsol : SolvesVariationalEq f u M u₀) (w₀ : E) :
    M 0 w₀ = w₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ M s w₀) (fderiv ℝ f (u t) (M t w₀)) t := by
  refine ⟨by rw [hsol.2.1, ContinuousLinearMap.id_apply], fun t ↦ ?_⟩
  have hev := (ContinuousLinearMap.apply ℝ E w₀).hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply] using hev

/-- At any equilibrium $f(u_0) = 0$ of a Banach-space vector field, the stationary trajectory
$u(t) \equiv u_0$ and operator exponential $M(t) = \exp(t\,Df|_{u_0})$ solve the coupled
variational equation `SolvesVariationalEq`. -/
theorem solvesVariationalEq_at_equilibrium {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {u₀ : E} (heq : f u₀ = 0) :
    SolvesVariationalEq f (fun _ ↦ u₀)
      (fun t : ℝ ↦ NormedSpace.exp (t • fderiv ℝ f u₀)) u₀ := by
  refine ⟨rfl, ?_, fun t ↦ by simpa only [heq] using hasDerivAt_const t u₀, fun t ↦ ?_⟩
  · dsimp only
    rw [zero_smul, NormedSpace.exp_zero]
    rfl
  · exact hasDerivAt_exp_smul_const' (fderiv ℝ f u₀) t

/-- Mean Lyapunov spectrum across $m$ initial conditions:
$\bar{\lambda}_r = \frac{1}{m} \sum_{i=1}^m \lambda_r(u_0^i)$. -/
noncomputable def meanLyapunovSpectrum {ι : Type*} (d : ℕ) (I : Finset ι)
    (lyap : ι → Fin d → ℝ) (r : Fin d) : ℝ :=
  (1 / (I.card : ℝ)) * ∑ i ∈ I, lyap i r

/-- Mean absolute error between model and reference Lyapunov spectra (Appendix D.4):
$\mathrm{MeanAbsLyapunovError} =
\frac{1}{d} \sum_{r=1}^d |\bar{\lambda}_{r;\theta} - \bar{\lambda}_r|$. -/
noncomputable def meanAbsLyapunovError (d : ℕ) (lamBarModel lamBarRef : Fin d → ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ r : Fin d, |lamBarModel r - lamBarRef r|

/-- Nonnegativity and zero-error characterization for `meanAbsLyapunovError`. -/
theorem meanAbsLyapunovError_nonneg (d : ℕ) (lamBarModel lamBarRef : Fin d → ℝ) :
    0 ≤ meanAbsLyapunovError d lamBarModel lamBarRef := by
  unfold meanAbsLyapunovError
  positivity

/-- Vanishing of `meanAbsLyapunovError` when all mean Lyapunov exponents match. -/
theorem meanAbsLyapunovError_eq_zero_of_eq (d : ℕ) {lamBarModel lamBarRef : Fin d → ℝ}
    (h : ∀ r : Fin d, lamBarModel r = lamBarRef r) :
    meanAbsLyapunovError d lamBarModel lamBarRef = 0 := by
  unfold meanAbsLyapunovError
  simp [h]

end EvaluationAndVariational

/-! ### Part 4: Formal Counterexamples and Repairs (`README.md#formalization-notes`) -/

section SourceErrata

private def basis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma basis3_eval (i j : Fin 3) :
    basis3 i j = if i = j then (1 : ℝ) else 0 := by
  simp [basis3, PiLp.single_apply, eq_comm]

private lemma dist_basis3_succ (i : Fin 3) :
    1 < ‖basis3 (i + 1) - basis3 i‖ ∧ ‖basis3 (i + 1) - basis3 i‖ < 2 := by
  have hsq : ‖basis3 (i + 1) - basis3 i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [basis3_eval] <;> norm_num
  have h1 : (1 : ℝ) ^ 2 < ‖basis3 (i + 1) - basis3 i‖ ^ 2 := by linarith
  have h2 : ‖basis3 (i + 1) - basis3 i‖ ^ 2 < (2 : ℝ) ^ 2 := by linarith
  exact ⟨(sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp h1,
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp h2⟩

private def shearShift3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 2 + 2 * x 0 * x 1, x 0, x 1]

private def shearShift3Inv (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z 1, z 2, z 0 - 2 * z 1 * z 2]

private def cycleMap3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 2, x 0, x 1]

/-- **Erratum 1 counterexample (Section 4, lines 269–276)**: vanishing characteristic-kernel MMD
between $\left.((\phi_{\Delta t;\theta})_\#\mu)\right|_{\phi_{\Delta t;\theta}(U_i)}$ and
$\left.((\phi_{\Delta t})_\#\mu)\right|_{\phi_{\Delta t}(U_i)}$ across a finite open annular cover
$\{U_i\}_{i=0}^2$ of a compact invariant set $\mathcal{A}$ does **not** imply
$\phi_{\Delta t;\theta}(U_i) = \phi_{\Delta t}(U_i)$, even when both $\phi_{\Delta t}$ and
$\phi_{\Delta t;\theta}$ are smooth diffeomorphisms preserving $\mu$. -/
theorem exists_mmd_evolved_cover_eq_zero_ne_image :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 3)))
      (μ : Measure (EuclideanSpace ℝ (Fin 3)))
      (φ φ_θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (U : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact A ∧ MeasurableSet A ∧ IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧
      ContDiff ℝ ⊤ φ ∧ Function.Bijective φ ∧
      ContDiff ℝ ⊤ φ_θ ∧ Function.Bijective φ_θ ∧
      MeasurePreserving φ μ μ ∧ MeasurePreserving φ_θ μ μ ∧
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
      (A ⊆ ⋃ i, U i) ∧
      (∀ i, populationMMDSq paperMixtureRQKernel
        ((Measure.map φ_θ μ).restrict (φ_θ '' U i))
        ((Measure.map φ μ).restrict (φ '' U i)) = 0) ∧
      (∀ i, φ_θ '' U i ≠ φ '' U i) := by
  let A : Set (EuclideanSpace ℝ (Fin 3)) := Set.range basis3
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (1 / 3 : ℝ≥0∞) • (Measure.dirac (basis3 0) + Measure.dirac (basis3 1) +
      Measure.dirac (basis3 2))
  let U : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ annularNeighborhood (basis3 i) 1 2
  have hA_comp : IsCompact A := (Set.finite_range basis3).isCompact
  have hA_meas : MeasurableSet A := hA_comp.measurableSet
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      measure_univ, smul_eq_mul, one_div]
    have h3 : (1 : ℝ≥0∞) + 1 + 1 = 3 := by norm_num
    rw [h3, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hμ_compl : μ Aᶜ = 0 := by
    have h0 : basis3 0 ∉ Aᶜ := not_not.mpr ⟨0, rfl⟩
    have h1 : basis3 1 ∉ Aᶜ := not_not.mpr ⟨1, rfl⟩
    have h2 : basis3 2 ∉ Aᶜ := not_not.mpr ⟨2, rfl⟩
    simp [μ, Measure.dirac_apply' _ hA_meas.compl, h0, h1, h2]
  have hφ_smooth : ContDiff ℝ ⊤ cycleMap3 := by
    rw [show cycleMap3 = fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![x 2, x 0, x 1] from rfl, contDiff_piLp]
    intro i; fin_cases i <;> dsimp <;> fun_prop
  have hφ_bij : Function.Bijective cycleMap3 := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z ↦ !₂[z 1, z 2, z 0], fun x ↦ by ext i; fin_cases i <;> rfl,
        fun z ↦ by ext i; fin_cases i <;> rfl⟩
  have hφθ_smooth : ContDiff ℝ ⊤ shearShift3 := by
    rw [show shearShift3 = fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![x 2 + 2 * x 0 * x 1, x 0, x 1] from rfl, contDiff_piLp]
    intro i; fin_cases i <;> dsimp <;> fun_prop
  have hφθ_bij : Function.Bijective shearShift3 := by
    refine Function.bijective_iff_has_inverse.mpr ⟨shearShift3Inv, ?_, ?_⟩
    · intro x; ext i; fin_cases i <;> simp [shearShift3, shearShift3Inv]
    · intro z; ext i; fin_cases i <;> simp [shearShift3, shearShift3Inv]
  have h_basis_cycle : ∀ i : Fin 3, cycleMap3 (basis3 i) = basis3 (i + 1) := by
    intro i; fin_cases i <;> ext j <;> fin_cases j <;> rfl
  have h_basis_eq : ∀ i : Fin 3, shearShift3 (basis3 i) = cycleMap3 (basis3 i) := by
    intro i; fin_cases i <;> ext j <;> fin_cases j <;> simp [shearShift3, cycleMap3, basis3_eval]
  have hφ_mp : MeasurePreserving cycleMap3 μ μ := by
    have hm : Measurable cycleMap3 := hφ_smooth.continuous.measurable
    refine ⟨hm, ?_⟩
    ext S hS
    have hd : ∀ x, Measure.dirac x (cycleMap3 ⁻¹' S) = Measure.dirac (cycleMap3 x) S := fun x ↦ by
      rw [Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      by_cases hx : cycleMap3 x ∈ S <;> simp [hx]
    simp only [μ, Measure.map_apply hm hS, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, hd, h_basis_cycle 0, h_basis_cycle 1, h_basis_cycle 2,
      smul_eq_mul]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    ring
  have hae : shearShift3 =ᵐ[μ] cycleMap3 :=
    ae_iff.mpr (measure_mono_null (t := Aᶜ)
      (fun x (hx : shearShift3 x ≠ cycleMap3 x) ⟨j, hj⟩ ↦ hx (hj ▸ h_basis_eq j)) hμ_compl)
  have h_map_eq : Measure.map shearShift3 μ = Measure.map cycleMap3 μ :=
    Measure.map_congr hae
  have hφθ_mp : MeasurePreserving shearShift3 μ μ :=
    ⟨hφθ_smooth.continuous.measurable, h_map_eq.trans hφ_mp.map_eq⟩
  have h_rest_eq : ∀ i : Fin 3,
      (Measure.map shearShift3 μ).restrict (shearShift3 '' U i) =
      (Measure.map cycleMap3 μ).restrict (cycleMap3 '' U i) := by
    intro i
    rw [h_map_eq, hφ_mp.map_eq]
    ext S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    have hdir : ∀ j : Fin 3,
        Measure.dirac (basis3 j) (S ∩ shearShift3 '' U i) =
        Measure.dirac (basis3 j) (S ∩ cycleMap3 '' U i) := by
      intro j
      have h_in_iff : basis3 j ∈ shearShift3 '' U i ↔ basis3 j ∈ cycleMap3 '' U i := by
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, basis3 j = cycleMap3 (basis3 k) :=
          ⟨j + 2, by rw [h_basis_cycle]; fin_cases j <;> rfl⟩
        have hk' : basis3 j = shearShift3 (basis3 k) := hk.trans (h_basis_eq k).symm
        constructor
        · rintro ⟨x, hx, hkx⟩
          obtain rfl : x = basis3 k := hφθ_bij.injective (hkx.trans hk')
          exact ⟨basis3 k, hx, hk.symm⟩
        · rintro ⟨x, hx, hkx⟩
          obtain rfl : x = basis3 k := hφ_bij.injective (hkx.trans hk)
          exact ⟨basis3 k, hx, hk'.symm⟩
      by_cases hjS : basis3 j ∈ S
      · by_cases hjU : basis3 j ∈ cycleMap3 '' U i
        · have hL : basis3 j ∈ S ∩ shearShift3 '' U i := ⟨hjS, h_in_iff.mpr hjU⟩
          have hR : basis3 j ∈ S ∩ cycleMap3 '' U i := ⟨hjS, hjU⟩
          simp [hL, hR]
        · have hL : basis3 j ∉ S ∩ shearShift3 '' U i := fun h ↦ hjU (h_in_iff.mp h.2)
          have hR : basis3 j ∉ S ∩ cycleMap3 '' U i := fun h ↦ hjU h.2
          simp [hL, hR]
      · have hL : basis3 j ∉ S ∩ shearShift3 '' U i := fun h ↦ hjS h.1
        have hR : basis3 j ∉ S ∩ cycleMap3 '' U i := fun h ↦ hjS h.1
        simp [hL, hR]
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      hdir 0, hdir 1, hdir 2]
  have hU_prop : ∀ i, IsOpen (U i) ∧ (U i).Nonempty := fun i ↦
    ⟨isOpen_annularNeighborhood (basis3 i) 1 2,
      nonempty_annularNeighborhood (basis3 i) zero_le_one one_lt_two⟩
  have hAU : A ⊆ ⋃ i, U i := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mem_iUnion.mpr ⟨2, by simpa [U, mem_annularNeighborhood_iff] using dist_basis3_succ 2⟩
    · exact mem_iUnion.mpr ⟨0, by simpa [U, mem_annularNeighborhood_iff] using dist_basis3_succ 0⟩
    · exact mem_iUnion.mpr ⟨1, by simpa [U, mem_annularNeighborhood_iff] using dist_basis3_succ 1⟩
  have hmmd_zero : ∀ i, populationMMDSq paperMixtureRQKernel
      ((Measure.map shearShift3 μ).restrict (shearShift3 '' U i))
      ((Measure.map cycleMap3 μ).restrict (cycleMap3 '' U i)) = 0 := fun i ↦ by
    rw [h_rest_eq i, populationMMDSq_self]
  have himg_ne : ∀ i : Fin 3, shearShift3 '' U i ≠ cycleMap3 '' U i := by
    let p : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1 / 2]
    have hp_mem : ∀ i : Fin 3, p ∈ U i := by
      intro i
      rw [mem_annularNeighborhood_iff]
      have hsq : ‖p - basis3 i‖ ^ 2 = if i = 2 then (9 / 4 : ℝ) else (5 / 4 : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [p, basis3_eval] <;> norm_num
      have h1 : (1 : ℝ) ^ 2 < ‖p - basis3 i‖ ^ 2 := by
        rw [hsq]; split_ifs <;> norm_num
      have h2 : ‖p - basis3 i‖ ^ 2 < (2 : ℝ) ^ 2 := by
        rw [hsq]; split_ifs <;> norm_num
      exact ⟨(sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp h1,
        (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp h2⟩
    intro i heq
    have hmem_L : shearShift3 p ∈ shearShift3 '' U i := ⟨p, hp_mem i, rfl⟩
    rw [heq] at hmem_L
    rcases hmem_L with ⟨q, hqU, hqp⟩
    have hq_norm : ‖q - basis3 i‖ = ‖shearShift3 p - basis3 (i + 1)‖ := by
      have hsub : shearShift3 p - basis3 (i + 1) = cycleMap3 (q - basis3 i) := by
        rw [← hqp, ← h_basis_cycle i]
        ext k; fin_cases k <;> simp [cycleMap3]
      have hiso : ∀ v : EuclideanSpace ℝ (Fin 3), ‖cycleMap3 v‖ = ‖v‖ := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change v 2 ^ 2 + v 0 ^ 2 + v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
        ring
      rw [hsub, hiso]
    have hq_lt : ‖shearShift3 p - basis3 (i + 1)‖ < 2 := by
      rw [← hq_norm]
      rw [mem_annularNeighborhood_iff] at hqU
      exact hqU.2
    have hsq_gt : (2 : ℝ) ^ 2 < ‖shearShift3 p - basis3 (i + 1)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      fin_cases i <;> simp [shearShift3, p, basis3_eval] <;> norm_num
    have h_gt : 2 < ‖shearShift3 p - basis3 (i + 1)‖ :=
      (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp hsq_gt
    linarith
  exact ⟨A, μ, cycleMap3, shearShift3, U, hA_comp, hA_meas, hμ_prob, hμ_compl,
    hφ_smooth, hφ_bij, hφθ_smooth, hφθ_bij, hφ_mp, hφθ_mp, hU_prop, hAU, hmmd_zero, himg_ne⟩

/-- **Pushforward restriction identity for measurable embeddings**: for any measurable embedding
$g : X \to Y$ (such as a diffeomorphism or homeomorphism) and any measurable set $U \subseteq X$,
$(g_\#\mu)|_{g(U)} = g_\#(\mu|_U)$. -/
theorem restrict_map_image_eq_map_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg : MeasurableEmbedding g) (μ : Measure X) {U : Set X} (hU : MeasurableSet U) :
    (Measure.map g μ).restrict (g '' U) = Measure.map g (μ.restrict U) := by
  ext S hS
  rw [Measure.restrict_apply hS,
    Measure.map_apply hg.measurable (hS.inter (hg.measurableSet_image.mpr hU)),
    Measure.map_apply hg.measurable hS, Measure.restrict_apply (hg.measurable hS)]
  congr 1
  ext x
  simp [hg.injective.eq_iff]

/-- **Repaired Section 4 covering recovery theorem**: if $\phi_{\Delta t}$ and
$\phi_{\Delta t;\theta}$ are measurable embeddings on `EuclideanSpace ℝ (Fin d)` and the four-scale
rational quadratic mixture MMD vanishes between
$\left.((\phi_{\Delta t;\theta})_\#\mu)\right|_{\phi_{\Delta t;\theta}(U_i)}$ and
$\left.((\phi_{\Delta t})_\#\mu)\right|_{\phi_{\Delta t}(U_i)}$ across a finite measurable cover
$\{U_i\}_{i=0}^{P-1}$ of $\mathcal{A}$ (with $\mu(\mathcal{A}^c) = 0$), then
$(\phi_{\Delta t;\theta})_\#(\mu|_{U_i}) = (\phi_{\Delta t})_\#(\mu|_{U_i})$ for every $i$ and
hence $(\phi_{\Delta t;\theta})_\#\mu = (\phi_{\Delta t})_\#\mu = \mu$ globally — without
requiring $\phi_{\Delta t;\theta}(U_i) = \phi_{\Delta t}(U_i)$. -/
theorem map_eq_of_mmd_evolved_cover_eq_zero {d P : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hcompl : μ Aᶜ = 0)
    {φ φ_θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_emb : MeasurableEmbedding φ) (hφθ_emb : MeasurableEmbedding φ_θ)
    (hmp : MeasurePreserving φ μ μ)
    {U : Fin P → Set (EuclideanSpace ℝ (Fin d))} (hU : ∀ i, MeasurableSet (U i))
    (hAU : A ⊆ ⋃ i, U i)
    (hmmd : ∀ i, populationMMDSq paperMixtureRQKernel
      ((Measure.map φ_θ μ).restrict (φ_θ '' U i))
      ((Measure.map φ μ).restrict (φ '' U i)) = 0) :
    (∀ i, Measure.map φ_θ (μ.restrict (U i)) = Measure.map φ (μ.restrict (U i))) ∧
      Measure.map φ_θ μ = Measure.map φ μ ∧
      MeasurePreserving φ_θ μ μ ∧
      (∀ n : ℕ, Measure.map (φ_θ^[n]) μ = μ) := by
  have h_loc : ∀ i, Measure.map φ_θ (μ.restrict (U i)) = Measure.map φ (μ.restrict (U i)) := by
    intro i
    have h_mmd_i := hmmd i
    rw [restrict_map_image_eq_map_restrict hφθ_emb μ (hU i),
      restrict_map_image_eq_map_restrict hφ_emb μ (hU i)] at h_mmd_i
    exact eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero h_mmd_i
  have h_glob : Measure.map φ_θ μ = Measure.map φ μ :=
    map_eq_of_map_restrict_finCover_eq hcompl hφ_emb hφθ_emb.measurable hU hAU h_loc
  have h_mp_θ : MeasurePreserving φ_θ μ μ :=
    ⟨hφθ_emb.measurable, h_glob.trans hmp.map_eq⟩
  exact ⟨h_loc, h_glob, h_mp_θ, fun n ↦ (h_mp_θ.iterate n).map_eq⟩

/-- Jacobian matrix of the 3D Lorenz 63 vector field at the positive butterfly equilibrium
$(\sqrt{\beta(\rho - 1)}, \sqrt{\beta(\rho - 1)}, \rho - 1)$. -/
def lorenz63ButterflyJacobianMatrix (σ ρ β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -σ
    | 0, 1 => σ
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => -√(β * (ρ - 1))
    | 2, 0 => √(β * (ρ - 1))
    | 2, 1 => √(β * (ρ - 1))
    | 2, 2 => -β
    | _, _ => 0

/-- Definitional unfolding of `lorenz63ButterflyJacobianMatrix`. -/
theorem lorenz63ButterflyJacobianMatrix_def (σ ρ β : ℝ) (i j : Fin 3) :
    lorenz63ButterflyJacobianMatrix σ ρ β i j =
      match i, j with
      | 0, 0 => -σ
      | 0, 1 => σ
      | 1, 0 => 1
      | 1, 1 => -1
      | 1, 2 => -√(β * (ρ - 1))
      | 2, 0 => √(β * (ρ - 1))
      | 2, 1 => √(β * (ρ - 1))
      | 2, 2 => -β
      | _, _ => 0 :=
  rfl

/-- **Erratum 2 (Appendix B.2, line 502 — literal permuted parameters)**: under the parameter
values $(\sigma, \rho, \beta) = (8/3, 10, 28)$ literal to the tuple order in line 502 of the source,
the symmetric butterfly equilibria $(\pm\sqrt{252}, \pm\sqrt{252}, 9)$ exist and their linearized
Jacobian is **Hurwitz stable** (`Matrix.IsHurwitzStable`, with Routh–Hurwitz margin
$\frac{88984}{9} > 0$), so both equilibria are asymptotically stable sinks rather than chaotic
saddle-foci. -/
theorem lorenz63_permuted_params_butterfly_hurwitzStable :
    lorenz63Field (8 / 3) 10 28 !₂[√(28 * (10 - 1)), √(28 * (10 - 1)), 10 - 1] = 0 ∧
      (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28).IsHurwitzStable := by
  refine ⟨lorenz63Field_butterfly_pos_eq_zero (by norm_num), ?_⟩
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  have hsq : √((28 : ℝ) * (10 - 1)) * √((28 : ℝ) * (10 - 1)) = 252 := by
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have htr : (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28).trace = -95 / 3 := by
    rw [Matrix.trace_fin_three]
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    norm_num
  have hdet : (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28).det = -1344 := by
    rw [Matrix.det_fin_three]
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    linear_combination -(16 / 3 : ℝ) * hsq
  have hm2 :
      (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 0 0 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 1 1 -
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 0 1 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 1 0) +
      (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 0 0 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 2 2 -
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 0 2 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 2 0) +
      (lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 1 1 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 2 2 -
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 1 2 *
        lorenz63ButterflyJacobianMatrix (8 / 3) 10 28 2 1) = 1064 / 3 := by
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    linear_combination hsq
  rw [htr, hdet, hm2]
  norm_num

/-- **Erratum 2 (Appendix B.2, line 502 — canonical Lorenz parameters)**: under the canonical Lorenz
parameters $(\sigma, \rho, \beta) = (10, 28, 8/3)$ (`lorenz63Sigma`, `lorenz63Rho`, `lorenz63Beta`),
the Routh–Hurwitz product inequality fails (`trace * principalMinorSum 2 - det = 496 / 9 > 0`,
so `trace * principalMinorSum 2 > det`), proving `¬ Matrix.IsHurwitzStable` at the symmetric
butterfly equilibria as required for the chaotic Lorenz attractor. -/
theorem lorenz63_canonical_params_butterfly_not_hurwitzStable :
    ¬ (lorenz63ButterflyJacobianMatrix lorenz63Sigma lorenz63Rho lorenz63Beta).IsHurwitzStable := by
  rw [lorenz63Sigma_def, lorenz63Rho_def, lorenz63Beta_def,
    Matrix.isHurwitzStable_fin_three_iff_entries]
  have hsq : √((8 / 3 : ℝ) * (28 - 1)) * √((8 / 3 : ℝ) * (28 - 1)) = 72 := by
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have htr : (lorenz63ButterflyJacobianMatrix 10 28 (8 / 3)).trace = -41 / 3 := by
    rw [Matrix.trace_fin_three]
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    norm_num
  have hdet : (lorenz63ButterflyJacobianMatrix 10 28 (8 / 3)).det = -1440 := by
    rw [Matrix.det_fin_three]
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    linear_combination -(20 : ℝ) * hsq
  have hm2 :
      (lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 0 0 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 1 1 -
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 0 1 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 1 0) +
      (lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 0 0 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 2 2 -
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 0 2 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 2 0) +
      (lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 1 1 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 2 2 -
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 1 2 *
        lorenz63ButterflyJacobianMatrix 10 28 (8 / 3) 2 1) = 304 / 3 := by
    simp only [lorenz63ButterflyJacobianMatrix, Matrix.of_apply]
    linear_combination hsq
  rw [htr, hdet, hm2]
  norm_num

end SourceErrata

end

end Papers.arxiv_2605_14405
