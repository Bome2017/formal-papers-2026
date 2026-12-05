module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_07919.FlowMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Energetic Variational Method for Dynamic Optimal Transport (EVMDOT)

This module formalizes the first half of Section 2.2 of `arXiv:2607.07919` (`v1`), coupling
Lagrangian--Eulerian flow-map kinematics with the least action principle (LAP), the maximum
dissipation principle (MDP), Newton's force balance, and the Hamilton--Jacobi dual equation.

## Main declarations

* `Papers.arxiv_2607_07919.evmdotAction`, `Papers.arxiv_2607_07919.evmdotDissipation`,
  `Papers.arxiv_2607_07919.lagrangian_pullback_action_eq`, and
  `Papers.arxiv_2607_07919.lagrangian_pullback_dissipation_eq`: Eulerian action and Darcy
  dissipation functionals, nonnegativity, and Lagrangian pullback identities.
* `Papers.arxiv_2607_07919.evmdotActionForce`,
  `Papers.arxiv_2607_07919.hasDerivAt_lagrangian_action`, and
  `Papers.arxiv_2607_07919.hasDerivAt_lagrangian_action_eulerian`: conservative action force
  `ρ ∇φ`, Gâteaux trajectory variation, and Eulerian pushforward.
* `Papers.arxiv_2607_07919.evmdotDissipativeForce`,
  `Papers.arxiv_2607_07919.hasDerivAt_evmdotDissipation`,
  `Papers.arxiv_2607_07919.hasDerivAt_lagrangian_dissipation`, and
  `Papers.arxiv_2607_07919.eqOn_of_integral_inner_eq_of_contDiff_tsupport`: dissipative force
  `ρ u`, Gâteaux rate variation, and `L²` bump-function uniqueness.
* `Papers.arxiv_2607_07919.evmdotActionForce_eq_dissipativeForce_iff`,
  `Papers.arxiv_2607_07919.evmdotHamiltonian`,
  `Papers.arxiv_2607_07919.IsEvmdotHamiltonJacobiSolution`, and
  `Papers.arxiv_2607_07919.hasDerivAt_velocity_zero_along_trajectory`: force balance `u = ∇φ`,
  quadratic Hamiltonian `H(p) = (1 / 2) ‖p‖²`, Hamilton--Jacobi recovery, and geodesic motion.

## Source correspondence

* Action and dissipation functionals and Lagrangian pullbacks (`arXiv:2607.07919`, `ws-m3as.tex`,
  Section 2.2, lines 123--134): `evmdotAction`, `evmdotDissipation`,
  `lagrangian_pullback_action_eq`, `lagrangian_pullback_dissipation_eq`.
* Least action principle (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.2, lines 135--148):
  `evmdotActionForce`, `hasDerivAt_lagrangian_action`, `hasDerivAt_lagrangian_action_eulerian`.
* Maximum dissipation principle (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.2, lines 149--162):
  `evmdotDissipativeForce`, `hasDerivAt_evmdotDissipation`, `hasDerivAt_lagrangian_dissipation`.
* Newton force balance and Hamilton--Jacobi equation (`arXiv:2607.07919`, `ws-m3as.tex`, Section
  2.2, lines 163--185): `evmdotActionForce_eq_dissipativeForce_iff`, `evmdotHamiltonian`,
  `IsEvmdotHamiltonJacobiSolution`, `hasDerivAt_velocity_zero_along_trajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval Matrix

/-! ### 1. Action and Dissipation Functionals and Lagrangian Pullback -/

section ActionAndDissipation

variable {d : ℕ}

/-- Eulerian action functional `𝒜(φ, ρ) = ∫₀ᵀ ∫_Ω φ(y, t) ρ(y, t) dy dt` in EVMDOT. -/
noncomputable def evmdotAction (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ := ∫ t in 0..T, ∫ y in Ω, φ y t * ρ y t

/-- Definitional expansion of `evmdotAction`. -/
theorem evmdotAction_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    evmdotAction Ω T φ ρ = ∫ t in 0..T, ∫ y in Ω, φ y t * ρ y t := by rfl

@[simp, grind =] theorem evmdotAction_zero_horizon (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : evmdotAction Ω 0 φ ρ = 0 := by
  simp [evmdotAction_def]

@[simp, grind =] theorem evmdotAction_zero_density (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : evmdotAction Ω T φ 0 = 0 := by
  simp [evmdotAction_def]

/-- Darcy-type kinetic dissipation `𝒟(u, ρ) = (1 / 2) * ∫₀ᵀ ∫_Ω ‖u(y, t)‖² ρ(y, t) dy dt`. -/
noncomputable def evmdotDissipation (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in 0..T, ∫ y in Ω, ‖u y t‖ ^ 2 * ρ y t

/-- Definitional expansion of `evmdotDissipation`. -/
theorem evmdotDissipation_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    evmdotDissipation Ω T u ρ = (1 / 2) * ∫ t in 0..T, ∫ y in Ω, ‖u y t‖ ^ 2 * ρ y t := by rfl

@[simp, grind =] theorem evmdotDissipation_zero_velocity (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : evmdotDissipation Ω T 0 ρ = 0 := by
  simp [evmdotDissipation_def]

@[simp, grind =] theorem evmdotDissipation_zero_density (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    evmdotDissipation Ω T u 0 = 0 := by simp [evmdotDissipation_def]

/-- Nonnegativity of `evmdotDissipation` when `0 ≤ T` and `0 ≤ ρ`. -/
theorem evmdotDissipation_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    0 ≤ evmdotDissipation Ω T u ρ := by
  rw [evmdotDissipation_def]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun t _ ↦
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hρ y t))

/-- **Lagrangian--Eulerian pullback of the action functional** under
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` (`0 < det F(X, t)`). -/
theorem lagrangian_pullback_action_eq
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    ∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' Ω₀, φ y t * ρ y t =
      ∫ t in 0..T, ∫ X in Ω₀, φ (x X t) t * ρ₀ X := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simpa only [smul_eq_mul, mul_comm] using integral_image_flowMap_mul_density_eq hΩ₀
    (fun y ↦ φ y t) (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht) (hρ t ht)

/-- **Lagrangian--Eulerian pullback of the dissipation functional** under
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` (`0 < det F(X, t)`). -/
theorem lagrangian_pullback_dissipation_eq
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {x u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    (1 / 2) * ∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' Ω₀, ‖u y t‖ ^ 2 * ρ y t =
      (1 / 2) * ∫ t in 0..T, ∫ X in Ω₀, ‖u (x X t) t‖ ^ 2 * ρ₀ X := by
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simpa only [smul_eq_mul, mul_comm] using integral_image_flowMap_mul_density_eq hΩ₀
    (fun y ↦ ‖u y t‖ ^ 2) (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht) (hρ t ht)

end ActionAndDissipation

/-! ### 2. Least Action Principle (`δ𝒜`) and Conservative Action Force -/

section ParametricDoubleIntegral

variable {d : ℕ}

/-- Continuity in `t ∈ uIcc 0 T` of a parametric box integral `∫ X in euclideanBox a b, g X t`.
-/
theorem continuousOn_box_integral_of_continuousOn {a b : Fin d → ℝ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (euclideanBox a b ×ˢ Set.uIcc 0 T)) :
    ContinuousOn (fun t ↦ ∫ X in euclideanBox a b, g X t) (Set.uIcc 0 T) := by
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  obtain ⟨B, hB⟩ := (hK_comp.prod isCompact_uIcc).bddAbove_image hg.norm
  exact continuousOn_of_dominated (bound := fun _ ↦ max B 0)
    (fun t ht ↦ (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hX ↦ ⟨hX, ht⟩).aestronglyMeasurable hK_meas)
    (fun t ht ↦ ae_restrict_of_forall_mem hK_meas fun X hX ↦
      (hB ⟨(X, t), ⟨hX, ht⟩, rfl⟩).trans (le_max_left B 0))
    (integrableOn_const hK_comp.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK_meas fun X hX ↦
      hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hX, ht⟩)

/-- Leibniz differentiation at `ε = 0` under a space--time integral on
`euclideanBox a b × uIcc 0 T`. -/
theorem hasDerivAt_doubleIntegral_of_continuousOn {a b : Fin d → ℝ} {T : ℝ} {u : Set ℝ}
    (hu : u ∈ 𝓝 (0 : ℝ)) {f f' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2.1 p.2.2)
      (u ×ˢ (euclideanBox a b ×ˢ Set.uIcc 0 T)))
    (hf'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ f' p.1 p.2.1 p.2.2)
      (u ×ˢ (euclideanBox a b ×ˢ Set.uIcc 0 T)))
    (hderiv : ∀ ε ∈ u, ∀ X ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ f s X t) (f' ε X t) ε) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in 0..T, ∫ X in euclideanBox a b, f ε X t)
      (∫ t in 0..T, ∫ X in euclideanBox a b, f' 0 X t) 0 := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hu
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hcb_sub : Metric.closedBall (0 : ℝ) δ ⊆ u :=
    (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)).trans hδ₀_sub
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod (hK_comp.prod isCompact_uIcc)
    ).bddAbove_image (hf'_cont.norm.mono (Set.prod_mono_left hcb_sub))
  let M := max B 0
  have hM_bound : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ∀ X ∈ K, ∀ t ∈ Set.uIcc 0 T,
      ‖f' ε X t‖ ≤ M := fun ε hε X hX t ht ↦
    (hB ⟨(ε, X, t), ⟨hε, hX, ht⟩, rfl⟩).trans (le_max_left B 0)
  have hball_u : ∀ s ∈ Metric.ball (0 : ℝ) δ, s ∈ u :=
    fun s hs ↦ hcb_sub (Metric.ball_subset_closedBall hs)
  have hslice_emb (s t : ℝ) : ContinuousOn
      (fun X : EuclideanSpace ℝ (Fin d) ↦ (s, (X, t))) K :=
    continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)
  have hinner_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ ∫ X in K, f s X t) (∫ X in K, f' ε X t) ε := fun t ht ε hε ↦ by
    have hb_nhds : Metric.ball (0 : ℝ) δ ∈ 𝓝 ε := Metric.isOpen_ball.mem_nhds hε
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s X ↦ f s X t)
      (F' := fun s X ↦ f' s X t) (μ := volume.restrict K) (bound := fun _ ↦ M)
      hb_nhds ?_ ?_ ?_ ?_ (integrableOn_const hK_fin) ?_).2
    · filter_upwards [hb_nhds] with s hs
      exact (hf_cont.comp (hslice_emb s t) fun _ hX ↦ ⟨hball_u s hs, hX, ht⟩).aestronglyMeasurable
        hK_meas
    · exact (hf_cont.comp (hslice_emb ε t) fun _ hX ↦ ⟨hball_u ε hε, hX, ht⟩).integrableOn_compact
        hK_comp
    · exact (hf'_cont.comp (hslice_emb ε t) fun _ hX ↦
        ⟨hball_u ε hε, hX, ht⟩).aestronglyMeasurable hK_meas
    · exact ae_restrict_of_forall_mem hK_meas fun X hX s hs ↦
        hM_bound s (Metric.ball_subset_closedBall hs) X hX t ht
    · exact ae_restrict_of_forall_mem hK_meas fun X hX s hs ↦ hderiv s (hball_u s hs) X hX t ht
  have hslice_f_cont : ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ContinuousOn (fun t ↦ ∫ X in K, f ε X t) (Set.uIcc 0 T) := fun ε hε ↦
    continuousOn_box_integral_of_continuousOn (hf_cont.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hball_u ε hε, hp⟩)
  have hslice_f'_cont : ContinuousOn (fun t ↦ ∫ X in K, f' 0 X t) (Set.uIcc 0 T) :=
    continuousOn_box_integral_of_continuousOn (hf'_cont.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_of_mem_nhds hu, hp⟩)
  have h0_ball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε t ↦ ∫ X in K, f ε X t) (F' := fun ε t ↦ ∫ X in K, f' ε X t)
    (μ := volume) (a := 0) (b := T) (bound := fun _ ↦ volume.real K * M)
    h0_ball ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [h0_ball] with ε hε
    exact ((hslice_f_cont ε hε).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice_f_cont 0 (Metric.mem_ball_self hδ_pos)).intervalIntegrable
  · exact (hslice_f'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun t ht ε hε ↦ ?_
    have ht' := Set.uIoc_subset_uIcc ht
    have hεc' : ContinuousOn (fun X ↦ f' ε X t) K :=
      hf'_cont.comp (hslice_emb ε t) fun _ hX ↦ ⟨hball_u ε hε, hX, ht'⟩
    calc ‖∫ X in K, f' ε X t‖ ≤ ∫ X in K, ‖f' ε X t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, M := integral_mono_ae (hεc'.norm.integrableOn_compact hK_comp)
          (integrableOn_const hK_fin) (ae_restrict_of_forall_mem hK_meas fun X hX ↦
            hM_bound ε (Metric.ball_subset_closedBall hε) X hX t ht')
      _ = volume.real K * M := by simp
  · exact Eventually.of_forall fun t ht ε hε ↦ hinner_deriv t (Set.uIoc_subset_uIcc ht) ε hε

/-- Spatial Fréchet derivative of a jointly `C¹` space--time map `f` at fixed time `q.2`.
-/
theorem hasFDerivAt_space_slice_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → ℝ → E}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasFDerivAt (fun z ↦ f z q.2)
      ((fderiv ℝ (Function.uncurry f) q).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) q.1 := by
  have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, q.2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) q.1 :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
      (hasFDerivAt_const q.2 q.1)
  change HasFDerivAt (Function.uncurry f ∘ fun z ↦ (z, q.2)) _ q.1
  exact (hf.differentiable one_ne_zero q).hasFDerivAt.comp q.1 hinl

end ParametricDoubleIntegral

section LeastActionPrinciple

variable {d : ℕ}

/-- Conservative action force density `force_𝒜(y, t) = ρ(y, t) • ∇_y φ(y, t)` obtained from the
least action principle for `evmdotAction`. -/
noncomputable def evmdotActionForce (φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ρ y t • gradient (fun z ↦ φ z t) y

/-- Definitional expansion of `evmdotActionForce`. -/
theorem evmdotActionForce_def (φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evmdotActionForce φ ρ y t = ρ y t • gradient (fun z ↦ φ z t) y := by rfl

@[simp, grind =]
theorem evmdotActionForce_zero_density (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : evmdotActionForce φ 0 y t = 0 := by
  simp [evmdotActionForce_def]

private lemma continuous_gradient_space_of_contDiff
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ φ z q.2) q.1) := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hgrad_eq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ φ z q.2) q.1) =
      fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (Function.uncurry φ) q).comp inl) := by
    ext q j; simp [gradient, (hasFDerivAt_space_slice_of_contDiff hφ q).fderiv, inl]
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl).continuous.comp
      (hφ.continuous_fderiv one_ne_zero))

/-- **Gâteaux variation of the Lagrangian action functional** along perturbed flow trajectories
`x^ε(X, t) = x(X, t) + ε • δx(X, t)` over `[0, T] × euclideanBox a b`. -/
theorem hasDerivAt_lagrangian_action {a b : Fin d → ℝ} {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hx_cont : ContinuousOn (Function.uncurry x) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hδx_cont : ContinuousOn (Function.uncurry δx) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hρ₀_cont : ContinuousOn ρ₀ (euclideanBox a b)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in 0..T, ∫ X in euclideanBox a b, φ (x X t + ε • δx X t) t * ρ₀ X)
      (∫ t in 0..T, ∫ X in euclideanBox a b,
        inner ℝ (gradient (fun z ↦ φ z t) (x X t)) (δx X t) * ρ₀ X) 0 := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
    (Set.univ : Set ℝ) ×ˢ (euclideanBox a b ×ˢ Set.uIcc 0 T)
  have hx' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ x p.2.1 p.2.2) S :=
    hx_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hδx' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ δx p.2.1 p.2.2) S :=
    hδx_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hpt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (x p.2.1 p.2.2 + p.1 • δx p.2.1 p.2.2, p.2.2)) S :=
    (hx'.add (continuousOn_fst.smul hδx')).prodMk (continuous_snd.comp continuous_snd).continuousOn
  have hρ₀' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ρ₀ p.2.1) S :=
    hρ₀_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hp ↦ hp.2.1
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      φ (x p.2.1 p.2.2 + p.1 • δx p.2.1 p.2.2) p.2.2 * ρ₀ p.2.1) S :=
    (hφ.continuous.comp_continuousOn hpt).mul hρ₀'
  have hf'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      inner ℝ (gradient (fun z ↦ φ z p.2.2) (x p.2.1 p.2.2 + p.1 • δx p.2.1 p.2.2))
        (δx p.2.1 p.2.2) * ρ₀ p.2.1) S :=
    (((continuous_gradient_space_of_contDiff hφ).comp_continuousOn hpt).inner hδx').mul hρ₀'
  refine (hasDerivAt_doubleIntegral_of_continuousOn
    (f := fun ε X t ↦ φ (x X t + ε • δx X t) t * ρ₀ X)
    (f' := fun ε X t ↦ inner ℝ (gradient (fun z ↦ φ z t) (x X t + ε • δx X t)) (δx X t) * ρ₀ X)
    Filter.univ_mem hf_cont hf'_cont fun ε _ X _ t _ ↦ ?_).congr_deriv (by simp)
  let pos := x X t + ε • δx X t
  have hlin : HasDerivAt (fun s : ℝ ↦ x X t + s • δx X t) (δx X t) ε :=
    (((hasDerivAt_id ε).smul_const (δx X t)).congr_deriv (one_smul ℝ _)).const_add (x X t)
  have hcomp := (hasFDerivAt_space_slice_of_contDiff hφ (pos, t)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt ε hlin
  rw [Function.comp_def, ← inner_gradient_left] at hcomp
  exact hcomp.mul_const (ρ₀ X)

/-- **Eulerian pushforward of the Lagrangian action variation** under `δx(X, t) = ξ(x(X, t), t)`
and `ρ(x(X, t), t) = ρ₀(X) / det F(X, t)`. -/
theorem lagrangian_action_variation_eq_eulerian
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x δx ξ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det)
    (hδx : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, δx X t = ξ (x X t) t) :
    ∫ t in 0..T, ∫ X in Ω₀, inner ℝ (gradient (fun z ↦ φ z t) (x X t)) (δx X t) * ρ₀ X =
      ∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' Ω₀,
        inner ℝ (evmdotActionForce φ ρ y t) (ξ y t) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hpush := integral_image_flowMap_mul_density_eq hΩ₀
    (fun y ↦ inner ℝ (gradient (fun z ↦ φ z t) y) (ξ y t))
    (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht) (hρ t ht)
  have hrhs : ∫ y in (fun X ↦ x X t) '' Ω₀, inner ℝ (evmdotActionForce φ ρ y t) (ξ y t) =
      ∫ X in Ω₀, ρ₀ X • inner ℝ (gradient (fun z ↦ φ z t) (x X t)) (ξ (x X t) t) := by
    rw [← hpush]; simp_rw [evmdotActionForce_def, real_inner_smul_left, smul_eq_mul]
  rw [hrhs]
  exact setIntegral_congr_fun hΩ₀ fun X hX ↦ by simp only [hδx t ht X hX, smul_eq_mul]; ring

/-- **Combined Lagrangian--Eulerian Gâteaux variation of the action functional** on
`euclideanBox a b` under `δx(X, t) = ξ(x(X, t), t)`. -/
theorem hasDerivAt_lagrangian_action_eulerian {a b : Fin d → ℝ} {T : ℝ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x δx ξ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hx_cont : ContinuousOn (Function.uncurry x) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hδx_cont : ContinuousOn (Function.uncurry δx) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hρ₀_cont : ContinuousOn ρ₀ (euclideanBox a b))
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) (euclideanBox a b) X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) (euclideanBox a b))
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b,
      ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det)
    (hδx : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b, δx X t = ξ (x X t) t) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in 0..T, ∫ X in euclideanBox a b, φ (x X t + ε • δx X t) t * ρ₀ X)
      (∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' euclideanBox a b,
        inner ℝ (evmdotActionForce φ ρ y t) (ξ y t)) 0 := by
  rw [← lagrangian_action_variation_eq_eulerian (measurableSet_euclideanBox a b)
    hx_deriv hx_inj hdet_pos hρ hδx]
  exact hasDerivAt_lagrangian_action hφ hx_cont hδx_cont hρ₀_cont

end LeastActionPrinciple

/-! ### 3. Maximum Dissipation Principle (`δ𝒟`), Dissipative Force, and `L²` Uniqueness -/

section MaximumDissipationPrinciple

variable {d : ℕ}

/-- Dissipative force density `force_dissipative(y, t) = ρ(y, t) • u(y, t)` from MDP. -/
def evmdotDissipativeForce (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := ρ y t • u y t

/-- Definitional expansion of `evmdotDissipativeForce`. -/
theorem evmdotDissipativeForce_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evmdotDissipativeForce u ρ y t = ρ y t • u y t := by rfl

@[simp, grind =] theorem evmdotDissipativeForce_zero_velocity
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evmdotDissipativeForce (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) ρ y t =
      0 := by simp [evmdotDissipativeForce_def]

@[simp, grind =] theorem evmdotDissipativeForce_zero_density
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : evmdotDissipativeForce u 0 y t = 0 := by
  simp [evmdotDissipativeForce_def]

private lemma hasDerivAt_half_norm_sq_perturbation
    (v w : EuclideanSpace ℝ (Fin d)) (r ε : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2) * (‖v + s • w‖ ^ 2 * r)) (inner ℝ (v + ε • w) w * r) ε := by
  have hlin : HasDerivAt (fun s : ℝ ↦ v + s • w) w ε :=
    (((hasDerivAt_id ε).smul_const w).congr_deriv (one_smul ℝ _)).const_add v
  have hnorm_eq : (fun s : ℝ ↦ ‖v + s • w‖ ^ 2) = fun s ↦ inner ℝ (v + s • w) (v + s • w) :=
    funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖v + s • w‖ ^ 2) (2 * inner ℝ (v + ε • w) w) ε := by
    rw [hnorm_eq]; refine (hlin.inner ℝ hlin).congr_deriv ?_; rw [real_inner_comm w]; ring
  exact ((hsq.mul_const r).const_mul (1 / 2)).congr_deriv (by ring)

/-- **Eulerian Gâteaux variation of the dissipation functional** with respect to rate perturbations
`u + ε • δu` on `euclideanBox a b`. -/
theorem hasDerivAt_evmdotDissipation {a b : Fin d → ℝ} {T : ℝ}
    {u δu : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hδu_cont : ContinuousOn (Function.uncurry δu) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (euclideanBox a b ×ˢ Set.uIcc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ evmdotDissipation (euclideanBox a b) T (fun y t ↦ u y t + ε • δu y t) ρ)
      (∫ t in 0..T, ∫ y in euclideanBox a b,
        inner ℝ (evmdotDissipativeForce u ρ y t) (δu y t)) 0 := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
    (Set.univ : Set ℝ) ×ˢ (euclideanBox a b ×ˢ Set.uIcc 0 T)
  have hu' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.2.1 p.2.2) S :=
    hu_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hδu' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ δu p.2.1 p.2.2) S :=
    hδu_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hρ' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ρ p.2.1 p.2.2) S :=
    hρ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hpert : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      u p.2.1 p.2.2 + p.1 • δu p.2.1 p.2.2) S := hu'.add (continuousOn_fst.smul hδu')
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (1 / 2) * (‖u p.2.1 p.2.2 + p.1 • δu p.2.1 p.2.2‖ ^ 2 * ρ p.2.1 p.2.2)) S :=
    continuousOn_const.mul ((hpert.norm.pow 2).mul hρ')
  have hf'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      inner ℝ (u p.2.1 p.2.2 + p.1 • δu p.2.1 p.2.2) (δu p.2.1 p.2.2) * ρ p.2.1 p.2.2) S :=
    (hpert.inner hδu').mul hρ'
  have hd := hasDerivAt_doubleIntegral_of_continuousOn Filter.univ_mem hf_cont hf'_cont
    fun ε _ y _ t _ ↦ hasDerivAt_half_norm_sq_perturbation (u y t) (δu y t) (ρ y t) ε
  have hfn_eq : (fun ε : ℝ ↦ evmdotDissipation (euclideanBox a b) T
      (fun y t ↦ u y t + ε • δu y t) ρ) = fun ε ↦ ∫ t in 0..T, ∫ y in euclideanBox a b,
        (1 / 2) * (‖u y t + ε • δu y t‖ ^ 2 * ρ y t) := by
    ext ε; rw [evmdotDissipation_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ (MeasureTheory.integral_const_mul _ _).symm
  rw [hfn_eq]
  refine hd.congr_deriv (intervalIntegral.integral_congr fun t _ ↦
    setIntegral_congr_fun (measurableSet_euclideanBox a b) fun y _ ↦ ?_)
  simp [evmdotDissipativeForce_def, real_inner_smul_left, mul_comm]

/-- **Lagrangian Gâteaux variation of the dissipation functional** on `euclideanBox a b`. -/
theorem hasDerivAt_lagrangian_dissipation {a b : Fin d → ℝ} {T : ℝ}
    {x u δv : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_cont : ContinuousOn (Function.uncurry x) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u)
      ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.uIcc 0 T))
    (hδv_cont : ContinuousOn (Function.uncurry δv) (euclideanBox a b ×ˢ Set.uIcc 0 T))
    (hρ₀_cont : ContinuousOn ρ₀ (euclideanBox a b)) :
    HasDerivAt
      (fun ε : ℝ ↦ (1 / 2) * ∫ t in 0..T, ∫ X in euclideanBox a b,
        ‖u (x X t) t + ε • δv X t‖ ^ 2 * ρ₀ X)
      (∫ t in 0..T, ∫ X in euclideanBox a b, ρ₀ X * inner ℝ (u (x X t) t) (δv X t)) 0 := by
  have hux_cont : ContinuousOn (Function.uncurry fun X t ↦ u (x X t) t)
      (euclideanBox a b ×ˢ Set.uIcc 0 T) :=
    hu_cont.comp (hx_cont.prodMk continuousOn_snd) fun _ hp ↦ ⟨trivial, hp.2⟩
  have hρ₀_st : ContinuousOn (Function.uncurry fun X (_ : ℝ) ↦ ρ₀ X)
      (euclideanBox a b ×ˢ Set.uIcc 0 T) := hρ₀_cont.comp continuousOn_fst fun _ hp ↦ hp.1
  simpa only [evmdotDissipation_def, evmdotDissipativeForce_def, real_inner_smul_left] using
    hasDerivAt_evmdotDissipation hux_cont hδv_cont hρ₀_st

/-- **Eulerian pushforward of the Lagrangian dissipation variation**. -/
theorem lagrangian_dissipation_variation_eq_eulerian
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {x u δv δu : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det)
    (hδv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, δv X t = δu (x X t) t) :
    ∫ t in 0..T, ∫ X in Ω₀, ρ₀ X * inner ℝ (u (x X t) t) (δv X t) =
      ∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' Ω₀,
        inner ℝ (evmdotDissipativeForce u ρ y t) (δu y t) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hpush := integral_image_flowMap_mul_density_eq hΩ₀ (fun y ↦ inner ℝ (u y t) (δu y t))
    (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht) (hρ t ht)
  rw [show (∫ y in (fun X ↦ x X t) '' Ω₀, inner ℝ (evmdotDissipativeForce u ρ y t) (δu y t)) =
      ∫ X in Ω₀, ρ₀ X • inner ℝ (u (x X t) t) (δu (x X t) t) by
    rw [← hpush]; simp_rw [evmdotDissipativeForce_def, real_inner_smul_left, smul_eq_mul] ]
  exact setIntegral_congr_fun hΩ₀ fun X hX ↦ by simp [hδv t ht X hX, smul_eq_mul]

private lemma setIntegral_eq_of_subset_of_eq_zero_off {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {f : α → ℝ} (hzero : ∀ z, z ∉ A → f z = 0) : ∫ z in B, f z ∂μ = ∫ z in A, f z ∂μ := by
  rw [← integral_indicator hB, ← integral_indicator hA]; congr 1; ext z
  by_cases hz : z ∈ A; · simp [hz, hAB hz]
  by_cases hzB : z ∈ B <;> simp [hz, hzB, hzero z hz]

/-- **Fundamental lemma of the calculus of variations on open sets in `EuclideanSpace ℝ (Fin d)`**:
continuous vector fields `F₁, F₂` on open `U` with equal `L²` pairings against all smooth compactly
supported `ξ` (`tsupport ξ ⊆ U`) agree pointwise on `U`. -/
theorem eqOn_of_integral_inner_eq_of_contDiff_tsupport {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {F₁ F₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (hpair : ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ y in U, inner ℝ (F₁ y) (ξ y) = ∫ y in U, inner ℝ (F₂ y) (ξ y)) : Set.EqOn F₁ F₂ U := by
  intro y₀ hy₀; by_contra hne
  let v := F₁ y₀ - F₂ y₀
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ inner ℝ (F₁ y - F₂ y) v
  have hg₀ : 0 < g y₀ := by
    simp only [g, v, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hg_cont : ContinuousAt g y₀ :=
    ((hF₁.sub hF₂).continuousAt (hU.mem_nhds hy₀)).inner continuousAt_const
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hU.mem_nhds hy₀) (hg_cont.eventually (lt_mem_nhds hg₀)))
  let r := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_ball : Metric.closedBall y₀ r ⊆ Metric.ball y₀ r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  have hcb_U : Metric.closedBall y₀ r ⊆ U := fun y hy ↦ (hr₀_sub y (hcb_ball hy)).1
  have hg_pos : ∀ y ∈ Metric.closedBall y₀ r, 0 < g y := fun y hy ↦ (hr₀_sub y (hcb_ball hy)).2
  let χ : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff
  let ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ χ y • v
  have hξ_sm : ContDiff ℝ (⊤ : ℕ∞) ξ := hχ_sm.smul contDiff_const
  have hξ_ts : tsupport ξ ⊆ Metric.closedBall y₀ r :=
    (tsupport_smul_subset_left _ _).trans χ.tsupport_eq.le
  have heq := hpair ξ hξ_sm
    ((isCompact_closedBall y₀ r).of_isClosed_subset (isClosed_tsupport ξ) hξ_ts)
    (hξ_ts.trans hcb_U)
  have hres : ∀ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∫ y in U, inner ℝ (F y) (ξ y) = ∫ y in Metric.closedBall y₀ r, inner ℝ (F y) (ξ y) :=
    fun F ↦ setIntegral_eq_of_subset_of_eq_zero_off measurableSet_closedBall hU.measurableSet
      hcb_U fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hξ_ts hm)]
  rw [hres F₁, hres F₂] at heq
  have hint₁ : IntegrableOn (fun y ↦ inner ℝ (F₁ y) (ξ y)) (Metric.closedBall y₀ r) volume :=
    ((hF₁.mono hcb_U).inner (𝕜 := ℝ) hξ_sm.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall y₀ r)
  have hint₂ : IntegrableOn (fun y ↦ inner ℝ (F₂ y) (ξ y)) (Metric.closedBall y₀ r) volume :=
    ((hF₂.mono hcb_U).inner (𝕜 := ℝ) hξ_sm.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall y₀ r)
  have hzero : ∫ y in Metric.closedBall y₀ r, χ y * g y = 0 := by
    have hsub : ∫ y in Metric.closedBall y₀ r,
        (inner ℝ (F₁ y) (ξ y) - inner ℝ (F₂ y) (ξ y)) = 0 := by
      rw [integral_sub hint₁ hint₂, heq, sub_self]
    refine (setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_).trans hsub
    simp [ξ, g, inner_sub_left, real_inner_smul_right]; ring
  have hint_prod : IntegrableOn (fun y ↦ χ y * g y) (Metric.closedBall y₀ r) volume :=
    (hχ_sm.continuous.continuousOn.mul
      (((hF₁.mono hcb_U).sub (hF₂.mono hcb_U)).inner (𝕜 := ℝ) continuousOn_const)
      ).integrableOn_compact (isCompact_closedBall y₀ r)
  have hpos : 0 < ∫ y in Metric.closedBall y₀ r, χ y * g y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦
        mul_nonneg χ.nonneg (hg_pos y hy).le) hint_prod]
    exact (Metric.measure_ball_pos volume y₀ hr_pos).trans_le (measure_mono fun y hy ↦
      ⟨mul_ne_zero (χ.pos_of_mem_ball hy).ne'
        (hg_pos y (Metric.ball_subset_closedBall hy)).ne', Metric.ball_subset_closedBall hy⟩)
  exact hpos.ne' hzero

end MaximumDissipationPrinciple

/-! ### 4. Force Balance and Recovery of the Hamilton--Jacobi Equation -/

section ForceBalanceAndHamiltonJacobi

variable {d : ℕ}

/-- **Newton's force balance** `force_𝒜 = force_dissipative` at a point with nonvanishing density
`ρ(y, t) ≠ 0` is equivalent to the potential-flow relation `u(y, t) = ∇_y φ(y, t)`. -/
theorem evmdotActionForce_eq_dissipativeForce_iff {φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hρ : ρ y t ≠ 0) :
    evmdotActionForce φ ρ y t = evmdotDissipativeForce u ρ y t ↔
      u y t = gradient (fun z ↦ φ z t) y := by
  rw [evmdotActionForce_def, evmdotDissipativeForce_def]
  exact ⟨fun h ↦ (smul_right_injective _ hρ h).symm, fun h ↦ by rw [h]⟩

/-- Variational derivation of `u(y, t) = ∇_y φ(y, t)` on an open domain `U` from `L²` equality of
continuous action and dissipative forces against smooth compactly supported test fields. -/
theorem velocity_eq_gradient_of_integral_inner_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {t : ℝ} {φ ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hF_act : ContinuousOn (fun y ↦ evmdotActionForce φ ρ y t) U)
    (hF_dis : ContinuousOn (fun y ↦ evmdotDissipativeForce u ρ y t) U) (hρ_ne : ∀ y ∈ U, ρ y t ≠ 0)
    (hbalance : ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ y in U, inner ℝ (evmdotActionForce φ ρ y t) (ξ y) =
        ∫ y in U, inner ℝ (evmdotDissipativeForce u ρ y t) (ξ y)) :
    ∀ y ∈ U, u y t = gradient (fun z ↦ φ z t) y := fun y hy ↦
  (evmdotActionForce_eq_dissipativeForce_iff (hρ_ne y hy)).mp
    (eqOn_of_integral_inner_eq_of_contDiff_tsupport hU hF_act hF_dis hbalance hy)

/-- Canonical quadratic Hamiltonian `H(p) = (1 / 2) * ‖p‖²` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def evmdotHamiltonian (p : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2) * ‖p‖ ^ 2

/-- Definitional expansion of `evmdotHamiltonian`. -/
theorem evmdotHamiltonian_def (p : EuclideanSpace ℝ (Fin d)) :
    evmdotHamiltonian p = (1 / 2) * ‖p‖ ^ 2 := by rfl

@[simp, grind =] theorem evmdotHamiltonian_zero :
    evmdotHamiltonian (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [evmdotHamiltonian_def]

/-- Nonnegativity of `evmdotHamiltonian`. -/
theorem evmdotHamiltonian_nonneg (p : EuclideanSpace ℝ (Fin d)) : 0 ≤ evmdotHamiltonian p := by
  rw [evmdotHamiltonian_def]; positivity

/-- Exact gradient `HasGradientAt evmdotHamiltonian p p` (`∂H/∂p = p`). -/
theorem hasGradientAt_evmdotHamiltonian (p : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt evmdotHamiltonian p p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hid : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ q) idCLM p := idCLM.hasFDerivAt
  have hsq := (hid.inner ℝ hid).const_mul (1 / 2 : ℝ)
  rw [show evmdotHamiltonian = fun q : EuclideanSpace ℝ (Fin d) ↦ (1 / 2) * inner ℝ q q by
    ext q; rw [evmdotHamiltonian_def, real_inner_self_eq_norm_sq] ]
  refine hsq.congr_fderiv ?_; ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, idCLM,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]
  rw [real_inner_comm w p]; ring

@[simp, grind =] theorem gradient_evmdotHamiltonian (p : EuclideanSpace ℝ (Fin d)) :
    gradient evmdotHamiltonian p = p := (hasGradientAt_evmdotHamiltonian p).gradient

/-- Classical pointwise solution of `∂_t φ(y, t) + (1 / 2) * ‖∇_y φ(y, t)‖² = 0` on `Ω × I`. -/
def IsEvmdotHamiltonJacobiSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ φ y s) t + (1 / 2) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0

/-- Definitional expansion of `IsEvmdotHamiltonJacobiSolution`. -/
theorem isEvmdotHamiltonJacobiSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsEvmdotHamiltonJacobiSolution Ω I φ = (∀ y ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ φ y s) t + (1 / 2) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0) := by rfl

@[simp, grind =] theorem isEvmdotHamiltonJacobiSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {I : Set ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsEvmdotHamiltonJacobiSolution Ω I φ ↔ ∀ y ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ φ y s) t + (1 / 2) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0 := by rfl

/-- Substituting `p = ∇_y φ(y, t)` into `∂_t φ + H(p) = 0` recovers Hamilton--Jacobi. -/
theorem hamiltonian_eq_iff_isEvmdotHamiltonJacobiSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    (∀ y ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ φ y s) t + evmdotHamiltonian (gradient (fun z ↦ φ z t) y) = 0) ↔
      IsEvmdotHamiltonJacobiSolution Ω I φ := by simp [evmdotHamiltonian_def]

/-- Along `γ'(t) = u(γ(t), t)` with `u = ∇φ`, `d/ds φ(γ(s), s)|_{s=t} = (1 / 2) * ‖u(γ(t), t)‖²`. -/
theorem hasDerivAt_potential_along_trajectory {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hγ : HasDerivAt γ (u (γ t) t) t)
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (γ t, t))
    (hu : u (γ t) t = gradient (fun z ↦ φ z t) (γ t))
    (hHJ : deriv (fun s ↦ φ (γ t) s) t + (1 / 2) * ‖gradient (fun z ↦ φ z t) (γ t)‖ ^ 2 = 0) :
    HasDerivAt (fun s ↦ φ (γ s) s) ((1 / 2) * ‖u (γ t) t‖ ^ 2) t := by
  refine (hasDerivAt_along_trajectory hγ hφ_diff).congr_deriv ?_
  rw [hu, real_inner_self_eq_norm_sq]; linarith

/-- **Zero-acceleration geodesic motion along optimal EVMDOT trajectories**: if `φ` is `C²` near
`(γ(t), t)` and solves the Hamilton--Jacobi equation near `(γ(t), t)` with velocity `u = ∇φ` near
`(γ(t), t)`, then any trajectory solving `γ'(t) = u(γ(t), t)` has zero material acceleration
`d/ds u(γ(s), s)|_{s=t} = 0`. -/
theorem hasDerivAt_velocity_zero_along_trajectory {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hφ_c2 : ContDiffAt ℝ 2 (Function.uncurry φ) (γ t, t))
    (hHJ : ∀ᶠ q in 𝓝 (γ t, t),
      deriv (fun s ↦ φ q.1 s) q.2 + (1 / 2) * ‖gradient (fun z ↦ φ z q.2) q.1‖ ^ 2 = 0)
    (hu : ∀ᶠ q in 𝓝 (γ t, t), u q.1 q.2 = gradient (fun z ↦ φ z q.2) q.1)
    (hγ : HasDerivAt γ (u (γ t) t) t) :
    HasDerivAt (fun s ↦ u (γ s) s) 0 t := by
  let g := Function.uncurry φ
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  let projSpace : ((EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    toD.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl)
  have hproj_inner : ∀ (L : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ)
      (w : EuclideanSpace ℝ (Fin d)), inner ℝ (projSpace L) w = L (w, 0) := fun L w ↦ by
    change toD (toD.symm (L.comp inl)) w = L (w, 0); rw [toD.apply_symm_apply]; rfl
  have hsymm : IsSymmSndFDerivAt ℝ g (γ t, t) := hφ_c2.isSymmSndFDerivAt (by simp)
  have hg_fd_diff : DifferentiableAt ℝ (fderiv ℝ g) (γ t, t) :=
    (hφ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_ev_diff : ∀ᶠ q in 𝓝 (γ t, t), DifferentiableAt ℝ g q :=
    (hφ_c2.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt two_ne_zero
  have hgrad_eq : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, DifferentiableAt ℝ g q →
      gradient (fun z ↦ φ z q.2) q.1 = projSpace (fderiv ℝ g q) := fun q hq ↦ by
    have hinl_q : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, q.2)) inl q.1 :=
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
        (hasFDerivAt_const q.2 q.1)
    change toD.symm (fderiv ℝ (g ∘ fun z ↦ (z, q.2)) q.1) = projSpace (fderiv ℝ g q)
    rw [(hq.hasFDerivAt.comp q.1 hinl_q).fderiv]; rfl
  let v := u (γ t) t
  have hv_eq : v = projSpace (fderiv ℝ g (γ t, t)) :=
    (hu.self_of_nhds).trans (hgrad_eq (γ t, t) hg_ev_diff.self_of_nhds)
  have hcurve_cont : ContinuousAt (fun s : ℝ ↦ (γ s, s)) t :=
    hγ.continuousAt.prodMk continuousAt_id
  have hu_ev : (fun s ↦ u (γ s) s) =ᶠ[𝓝 t] fun s ↦ projSpace (fderiv ℝ g (γ s, s)) := by
    filter_upwards [hcurve_cont.eventually hu, hcurve_cont.eventually hg_ev_diff] with s hus hgs
    exact hus.trans (hgrad_eq (γ s, s) hgs)
  let a := projSpace (fderiv ℝ (fderiv ℝ g) (γ t, t) (v, 1))
  have ha_deriv : HasDerivAt (fun s ↦ projSpace (fderiv ℝ g (γ s, s))) a t :=
    projSpace.hasFDerivAt.comp_hasDerivAt t
      (hg_fd_diff.hasFDerivAt.comp_hasDerivAt_of_eq t (hγ.prodMk (hasDerivAt_id t)) rfl)
  have hspace_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t)) (γ t) :=
    continuousAt_id.prodMk continuousAt_const
  have hinl_t : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t)) inl (γ t) :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
      (hasFDerivAt_const t (γ t))
  have hfd_space : HasFDerivAt (fun y ↦ fderiv ℝ g (y, t))
      ((fderiv ℝ (fderiv ℝ g) (γ t, t)).comp inl) (γ t) := by
    change HasFDerivAt (fderiv ℝ g ∘ fun y ↦ (y, t)) _ (γ t)
    exact hg_fd_diff.hasFDerivAt.comp (γ t) hinl_t
  have hterm1 : HasFDerivAt (fun y ↦ fderiv ℝ g (y, t) (0, 1))
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ g) (γ t, t))).comp inl) (γ t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).hasFDerivAt.comp
      (γ t) hfd_space
  have hG_space : HasFDerivAt (fun y ↦ projSpace (fderiv ℝ g (y, t)))
      (projSpace.comp ((fderiv ℝ (fderiv ℝ g) (γ t, t)).comp inl)) (γ t) :=
    projSpace.hasFDerivAt.comp (γ t) hfd_space
  have hsum_fderiv := hterm1.add ((hG_space.inner ℝ hG_space).const_mul (1 / 2 : ℝ))
  have hsum_ev_zero : ((fun y ↦ fderiv ℝ g (y, t) (0, 1)) +
      fun y ↦ (1 / 2 : ℝ) *
        inner ℝ (projSpace (fderiv ℝ g (y, t))) (projSpace (fderiv ℝ g (y, t)))) =ᶠ[
      𝓝 (γ t)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hspace_cont.eventually hg_ev_diff, hspace_cont.eventually hHJ] with y hgy hHJy
    have hdt : deriv (fun s ↦ φ y s) t = fderiv ℝ g (y, t) (0, 1) :=
      (hgy.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
    dsimp only [Pi.add_apply]
    rw [← hdt, ← hgrad_eq (y, t) hgy, real_inner_self_eq_norm_sq]; exact hHJy
  have hzero_clm :=
    (hsum_fderiv.congr_of_eventuallyEq hsum_ev_zero.symm).unique (hasFDerivAt_const (0 : ℝ) (γ t))
  have ha_zero : a = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have hval := DFunLike.congr_fun hzero_clm a
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply,
      smul_eq_mul] at hval
    simp_rw [show inl a = (a, 0) from rfl, ← hv_eq,
      real_inner_comm (projSpace (fderiv ℝ (fderiv ℝ g) (γ t, t) (a, 0))) v,
      hproj_inner _ v] at hval
    have h2 : fderiv ℝ (fderiv ℝ g) (γ t, t) (a, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ g) (γ t, t) (a, 0) (v, 0) =
        fderiv ℝ (fderiv ℝ g) (γ t, t) (a, 0) (v, 1) := by rw [← map_add]; simp
    have hlin : fderiv ℝ (fderiv ℝ g) (γ t, t) (a, 0) (v, 1) = 0 := by linarith
    rw [hsymm.eq (a, 0) (v, 1), ← hproj_inner _ a] at hlin; exact hlin
  rw [ha_zero] at ha_deriv; exact ha_deriv.congr_of_eventuallyEq hu_ev

end ForceBalanceAndHamiltonJacobi

end Papers.arxiv_2607_07919
