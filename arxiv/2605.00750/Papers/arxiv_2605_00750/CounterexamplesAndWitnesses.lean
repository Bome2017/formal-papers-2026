module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2605_00750.AnnealedStability
public import Papers.arxiv_2605_00750.DDDASControl
public import Papers.arxiv_2605_00750.QuenchedTailRisk

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Counterexamples for Section 3.5 / Lemma 2 / Step 2 and Joint Non-Vacuity Witness

Formalizes:
1. `counterexample_section3_hurwitz_soe_bounded`: a concrete `1`-node, `1`-memory-mode nominal SOE
   matrix `A_U^(0) = [[-3, 5], [1, -2]]` (`w_1 = 5 > 0`, `r_1 = 2 > 0`) satisfying Section 3.5's
   `ass:growth_channel` (`⟪v, symmPart A_U^(0) v⟫ = 1/2 > 0` for a unit vector `v`), whose exact
   trajectories satisfy `x(t)^2 + 5 y(t)^2 ≤ 6` for all `t ≥ 0` under zero forcing, refuting
   Section 3.5's `\label{lem:exp_growth}` and `\label{thm:tail}`.
2. `counterexample_cone_ineq_without_redefinition`: a concrete `1`-node, `1`-memory-mode nominal
   SOE system (`A_U^(0) = [[-1, 4], [1, -1]]`, `μ_2(A_U^(0)) = 3/2`, `α = 1/√2`, `X₀ = (1, 0)^T`,
   `f ≡ 1`) satisfying all assumptions of Lemma 2 (`\label{lem:cone_projected_growth}`), yet
   obeying `ζ'(t) < μ_2(A_U^(0)) ζ(t) + c_f` on `[0, τ]` when `γ_U` is not redefined to
   `γ_U^cone`.
3. `counterexample_poly_tail_step2_c1_small`: shows that when `c_1 ∈ (0, 1)` and `b > 1`,
   `τ_b = (1/γ_U) log((b + c_2)/c_1) > (1/γ_U) log b`, explaining the explicit `c_1` lower-bound
   hypothesis in `polynomial_tail_lower_bound`.
4. `joint_intended_domain_witness`: constructs a concrete 2-regime (`Bool`), 3-mode
   (`ControlMode`) SOE switched ODE system on the probability space
   `Ω = Bool × ℝ` with `P = bernoulliMeasure true false (1/2) ⊗ Exp(1)`, jointly satisfying
   `UniformOpNormBound`, `SusceptibilityPos`, `0 < gammaUCone`, `ForcingInConeOn`,
   `HasLaw τ_U (expMeasure 1)`, and `MitigationSusceptibilityContraction` /
   `StrictMitigationContraction`.

## Main declarations

* `Papers.«arxiv-2605.00750».vecOneOne`
* `Papers.«arxiv-2605.00750».counterexample_section3_hurwitz_soe_bounded`
* `Papers.«arxiv-2605.00750».counterexample_cone_ineq_without_redefinition`
* `Papers.«arxiv-2605.00750».counterexample_poly_tail_step2_c1_small`
* `Papers.«arxiv-2605.00750».joint_intended_domain_witness`

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{lem:cone_projected_growth}`, `\label{thm:poly_tail_cone}`,
  `\label{ass:growth_channel}`, `\label{lem:exp_growth}`, `\label{thm:tail}`,
  `\label{thm:finite_horizon_bound}`, `\label{thm:dddas_trunc}`.

See `README.md#formalization-notes` for detailed documentation of the Section 3.5 and
Lemma 2 / Theorem 2 discrepancies witnessed here.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2605_00750

/-! ### 1. Helper Coordinates on `LiftedIdx 1 1` -/

section LiftedOneOne

/-- Lifted vector `(x₀, y₀)^T ∈ EuclideanSpace ℝ (LiftedIdx 1 1)`. -/
noncomputable def vecOneOne (x₀ y₀ : ℝ) : EuclideanSpace ℝ (LiftedIdx 1 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ x₀) (fun _ ↦ y₀))

/-- Definitional unfolding of `vecOneOne`. -/
theorem vecOneOne_def (x₀ y₀ : ℝ) :
    vecOneOne x₀ y₀ = WithLp.toLp 2 (Sum.elim (fun _ ↦ x₀) (fun _ ↦ y₀)) := by rfl

@[simp]
theorem vecOneOne_apply_inl (x₀ y₀ : ℝ) (i : Fin 1) :
    vecOneOne x₀ y₀ (Sum.inl i) = x₀ := by rfl

@[simp]
theorem vecOneOne_apply_inr (x₀ y₀ : ℝ) (p : Fin 1 × Fin 1) :
    vecOneOne x₀ y₀ (Sum.inr p) = y₀ := by rfl

theorem stateBlock_vecOneOne (x₀ y₀ : ℝ) :
    stateBlock (vecOneOne x₀ y₀) 0 = x₀ := by
  rw [stateBlock_apply]
  rfl

theorem memoryBlock_vecOneOne (x₀ y₀ : ℝ) :
    memoryBlock (vecOneOne x₀ y₀) 0 0 = y₀ := by
  rw [memoryBlock_apply]
  rfl

private noncomputable def coordCLM (p : LiftedIdx 1 1) :
    EuclideanSpace ℝ (LiftedIdx 1 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v.ofLp p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def innerWithCLM (v : EuclideanSpace ℝ (LiftedIdx 1 1)) :
    EuclideanSpace ℝ (LiftedIdx 1 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟪v, u⟫_ℝ
      map_add' := inner_add_right v
      map_smul' := fun c u ↦ real_inner_smul_right v u c }

private lemma norm_sq_vecOneOne (x₀ y₀ : ℝ) :
    ‖vecOneOne x₀ y₀‖ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := by
  rw [norm_sq_eq_stateBlock_add_sum_memoryBlock, Finset.univ_unique, Finset.sum_singleton]
  simp [EuclideanSpace.real_norm_sq_eq, vecOneOne]

private lemma inner_vecOneOne (a b c d : ℝ) :
    ⟪vecOneOne a b, vecOneOne c d⟫_ℝ = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, vecOneOne]
  ring

private lemma toLpCLM_soeOneOne (b w r x₀ y₀ : ℝ) :
    Matrix.toLpCLM 2
      (soeNominalMatrix (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ w) (fun _ ↦ r))
      (vecOneOne x₀ y₀) = vecOneOne (b * x₀ + w * y₀) (x₀ - r * y₀) := by
  ext p
  rcases p with i | ⟨k, i⟩
  · fin_cases i
    simp [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, soeNominalMatrix_def,
      vecOneOne]
  · fin_cases k; fin_cases i
    simp [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, soeNominalMatrix_def,
      vecOneOne]
    ring

private lemma diagonal_unit_vecOneOne :
    let v := (1 / Real.sqrt 2) • vecOneOne 1 1
    ‖v‖ = 1 := by
  intro v
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sq_vecOneOne]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [h2]
    linarith
  nlinarith [norm_nonneg v]

private lemma hasDerivAt_isLiftedODESol {n K : ℕ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX0 : X 0 = X₀)
    (hX_deriv : ∀ t : ℝ, HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t)
    (hrhs_cont : Continuous (fun t ↦ Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t))) :
    IsLiftedODESol Apath f T X₀ X := by
  rw [isLiftedODESol_iff]
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t := by
    filter_upwards with t
    exact hX_deriv t
  have hac : AbsolutelyContinuousOnInterval X 0 T := by
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      hrhs_cont.integrableOn_Icc).mpr fun t _ ↦ ?_).1
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hX_deriv s) (hrhs_cont.intervalIntegrable (μ := volume) 0 t)
    rw [hint, add_sub_cancel]
  exact ⟨hac, hX0, hae⟩

end LiftedOneOne

/-! ### 2. Counterexample to Section 3.5 (`lem:exp_growth` and `thm:tail`) -/

section Section3Counterexample

/-- **Counterexample to Section 3.5 (`\label{lem:exp_growth}` and `\label{thm:tail}`)**:
For `n = 1, K = 1`, the nominal SOE matrix `A_U^(0) = [[-3, 5], [1, -2]]` (`w_1 = 5 > 0`,
`r_1 = 2 > 0`) satisfies Assumption 6 (`\label{ass:growth_channel}`) with `γ_U = 1 / 2 > 0` on the
unit vector `v = (1/√2, 1/√2)^T`, yet every trajectory under zero forcing (`f ≡ 0`, bounded in
`L^∞`) with initial condition `X₀ = (1, 1)^T` satisfies `‖X(τ)‖₂ ≤ √6` and `B_T ≤ √6` for all
`T, τ ≥ 0`, refuting both exponential lower growth (`c₁ e^{γ_U τ} - c₂`) and power-law tail
behavior (`ℙ(B_T > b) ≍ b^{-λ_U / γ_U}`). -/
theorem counterexample_section3_hurwitz_soe_bounded :
    let B_U : Matrix (Fin 1) (Fin 1) ℝ := (-3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let w : Fin 1 → ℝ := fun _ ↦ 5
    let r : Fin 1 → ℝ := fun _ ↦ 2
    let A_U : Matrix (LiftedIdx 1 1) (LiftedIdx 1 1) ℝ := soeNominalMatrix B_U w r
    let v : EuclideanSpace ℝ (LiftedIdx 1 1) := (1 / Real.sqrt 2) • vecOneOne 1 1
    let X₀ : EuclideanSpace ℝ (LiftedIdx 1 1) := vecOneOne 1 1
    let X : ℝ → EuclideanSpace ℝ (LiftedIdx 1 1) :=
      fun t ↦ NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) X₀
    (∀ k, 0 < w k ∧ 0 < r k) ∧
    ‖v‖ = 1 ∧
    (1 / 2 : ℝ) ≤ ⟪v, Matrix.toLpCLM 2 (symmPart A_U) v⟫_ℝ ∧
    (1 / 2 : ℝ) ≤ susceptibility A_U ∧
    (∀ T : ℝ, 0 ≤ T → IsLiftedODESol (fun _ ↦ A_U) (fun _ ↦ 0) T X₀ X) ∧
    (∀ τ : ℝ, 0 ≤ τ → ‖X τ‖ ≤ Real.sqrt 6) ∧
    (∀ T : ℝ, 0 ≤ T → burstSize X T ≤ Real.sqrt 6) ∧
    (∀ (γ c₁ c₂ : ℝ), 0 < γ → 0 < c₁ → ∃ τ : ℝ, 0 < τ ∧ ‖X τ‖ < c₁ * Real.exp (γ * τ) - c₂) := by
  intro B_U w r A_U v X₀ X
  have hwr : ∀ k : Fin 1, 0 < w k ∧ 0 < r k := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hv_norm : ‖v‖ = 1 := diagonal_unit_vecOneOne
  have hAv_raw : Matrix.toLpCLM 2 A_U (vecOneOne 1 1) = vecOneOne 2 (-1) := by
    have h1 := toLpCLM_soeOneOne (-3) 5 2 1 1
    have h2 : (-3 : ℝ) * 1 + 5 * 1 = 2 := by norm_num
    have h3 : (1 : ℝ) - 2 * 1 = -1 := by norm_num
    rw [h2, h3] at h1
    simpa [A_U, B_U, w, r] using h1
  have hquad : ⟪v, Matrix.toLpCLM 2 A_U v⟫_ℝ = 1 / 2 := by
    dsimp [v]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAv_raw, inner_vecOneOne]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [h2]
    linarith
  have hsymm_quad : ⟪v, Matrix.toLpCLM 2 (symmPart A_U) v⟫_ℝ = 1 / 2 := by
    have hT : ⟪v, Matrix.toLpCLM 2 A_Uᵀ v⟫_ℝ = ⟪v, Matrix.toLpCLM 2 A_U v⟫_ℝ := by
      have h1 : ∀ (M : Matrix (LiftedIdx 1 1) (LiftedIdx 1 1) ℝ)
          (u : EuclideanSpace ℝ (LiftedIdx 1 1)),
          Matrix.toLpCLM 2 M u = M.toEuclideanLin u := fun _ _ ↦ by
        rw [Matrix.toLpCLM_apply]; rfl
      rw [h1 A_Uᵀ v, h1 A_U v, ← Matrix.conjTranspose_eq_transpose_of_trivial A_U,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_comm]
    have hadd : Matrix.toLpCLM 2 (symmPart A_U) v =
        (1 / 2 : ℝ) • (Matrix.toLpCLM 2 A_U v + Matrix.toLpCLM 2 A_Uᵀ v) := by
      rw [symmPart_def, Matrix.toLpCLM_smul, Matrix.toLpCLM_add]
      rfl
    rw [hadd, real_inner_smul_right, inner_add_right, hT, hquad]
    ring
  have hsusc : (1 / 2 : ℝ) ≤ susceptibility A_U := by
    have h1 := inner_le_susceptibility_mul_norm_sq A_U v
    rw [hquad, hv_norm, one_pow, mul_one] at h1
    exact h1
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (Matrix.toLpCLM 2 A_U (X t)) t := fun t ↦ by
    have hd := (ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (LiftedIdx 1 1)) X₀).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (Matrix.toLpCLM 2 A_U) t)
    have hcomm : Commute (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U)) (Matrix.toLpCLM 2 A_U) :=
      (Commute.smul_left (Commute.refl (Matrix.toLpCLM 2 A_U)) t).exp_left
    refine hd.congr_deriv ?_
    change (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) * Matrix.toLpCLM 2 A_U) X₀ = _
    rw [hcomm.eq]
    rfl
  have hX_sol : ∀ T : ℝ, 0 ≤ T → IsLiftedODESol (fun _ ↦ A_U) (fun _ ↦ 0) T X₀ X := by
    intro T hT
    have he0 : embedState (K := 1) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      rw [embedState_def, map_zero]
    have hcont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hX_deriv t).continuousAt
    refine hasDerivAt_isLiftedODESol hT (by simp [X, NormedSpace.exp_zero])
      (fun t ↦ by simpa only [he0, add_zero] using hX_deriv t) ?_
    have hrhs_eq : (fun t ↦ Matrix.toLpCLM 2 A_U (X t) +
        embedState (K := 1) (0 : EuclideanSpace ℝ (Fin 1))) =
        fun t ↦ Matrix.toLpCLM 2 A_U (X t) := by
      ext t; simp [he0]
    rw [hrhs_eq]
    exact (Matrix.toLpCLM 2 A_U).continuous.comp hcont
  let x : ℝ → ℝ := fun t ↦ stateBlock (X t) 0
  let y : ℝ → ℝ := fun t ↦ memoryBlock (X t) 0 0
  have hX_vec : ∀ t : ℝ, X t = vecOneOne (x t) (y t) := fun t ↦ by
    ext p
    rcases p with i | ⟨k, i⟩
    · fin_cases i; simp [x, vecOneOne]
    · fin_cases k; fin_cases i; simp [y, vecOneOne]
  have hx_eq : x = fun t ↦ coordCLM (Sum.inl 0) (X t) := by
    ext t
    change stateBlock (X t) 0 = (X t).ofLp (Sum.inl 0)
    rw [stateBlock_apply]
  have hy_eq : y = fun t ↦ coordCLM (Sum.inr (0, 0)) (X t) := by
    ext t
    change memoryBlock (X t) 0 0 = (X t).ofLp (Sum.inr (0, 0))
    rw [memoryBlock_apply]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (-3 * x t + 5 * y t) t := fun t ↦ by
    have hd := (coordCLM (Sum.inl 0)).hasFDerivAt.comp_hasDerivAt t (hX_deriv t)
    have hrhs : coordCLM (Sum.inl 0) (Matrix.toLpCLM 2 A_U (X t)) = -3 * x t + 5 * y t := by
      conv_lhs => rw [hX_vec t]
      have hmul : Matrix.toLpCLM 2 A_U (vecOneOne (x t) (y t)) =
          vecOneOne (-3 * x t + 5 * y t) (x t - 2 * y t) := by
        simpa [A_U, B_U, w, r] using toLpCLM_soeOneOne (-3) 5 2 (x t) (y t)
      rw [hmul]
      rfl
    rw [← hrhs, hx_eq]
    exact hd
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (x t - 2 * y t) t := fun t ↦ by
    have hd := (coordCLM (Sum.inr (0, 0))).hasFDerivAt.comp_hasDerivAt t (hX_deriv t)
    have hrhs : coordCLM (Sum.inr (0, 0)) (Matrix.toLpCLM 2 A_U (X t)) = x t - 2 * y t := by
      conv_lhs => rw [hX_vec t]
      have hmul : Matrix.toLpCLM 2 A_U (vecOneOne (x t) (y t)) =
          vecOneOne (-3 * x t + 5 * y t) (x t - 2 * y t) := by
        simpa [A_U, B_U, w, r] using toLpCLM_soeOneOne (-3) 5 2 (x t) (y t)
      rw [hmul]
      rfl
    rw [← hrhs, hy_eq]
    exact hd
  let V : ℝ → ℝ := fun t ↦ x t ^ 2 + 5 * y t ^ 2
  have hV_deriv : ∀ t : ℝ,
      HasDerivAt V (2 * (-3 * (x t - (5 / 3 : ℝ) * y t) ^ 2 - (5 / 3 : ℝ) * y t ^ 2)) t := by
    intro t
    have h1 := ((hx_deriv t).pow 2).add (((hy_deriv t).pow 2).const_mul 5)
    refine h1.congr_deriv ?_
    ring
  have hV_anti : AntitoneOn V Set.univ := by
    refine antitoneOn_of_deriv_nonpos convex_univ
      (continuous_iff_continuousAt.mpr fun t ↦ (hV_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hV_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hV_deriv t).deriv]
    nlinarith [sq_nonneg (x t - (5 / 3 : ℝ) * y t), sq_nonneg (y t)]
  have hV_0 : V 0 = 6 := by
    have hx0 : x 0 = 1 := by simp [x, X, X₀, NormedSpace.exp_zero, vecOneOne]
    have hy0 : y 0 = 1 := by simp [y, X, X₀, NormedSpace.exp_zero, vecOneOne]
    dsimp [V]
    rw [hx0, hy0]
    norm_num
  have hX_bdd : ∀ τ : ℝ, 0 ≤ τ → ‖X τ‖ ≤ Real.sqrt 6 := by
    intro τ hτ
    have hVτ : V τ ≤ 6 := by
      have hle := hV_anti (Set.mem_univ 0) (Set.mem_univ τ) hτ
      linarith
    have hsq : ‖X τ‖ ^ 2 ≤ 6 := by
      rw [hX_vec τ, norm_sq_vecOneOne]
      dsimp [V] at hVτ
      nlinarith [sq_nonneg (y τ)]
    calc ‖X τ‖
      _ = Real.sqrt (‖X τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt 6 := Real.sqrt_le_sqrt hsq
  have hB_bdd : ∀ T : ℝ, 0 ≤ T → burstSize X T ≤ Real.sqrt 6 := fun T hT ↦
    burstSize_le_of_forall hT fun t ht ↦ (energy_le_norm X t).trans (hX_bdd t ht.1)
  refine ⟨hwr, hv_norm, hsymm_quad.ge, hsusc, hX_sol, hX_bdd, hB_bdd, ?_⟩
  intro γ c₁ c₂ hγ hc₁
  let M : ℝ := max 1 ((Real.sqrt 6 + |c₂| + 1) / c₁)
  let τ : ℝ := M / γ
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ_pos : 0 < τ := div_pos hM_pos hγ
  refine ⟨τ, hτ_pos, ?_⟩
  have hγτ : M = γ * τ := by
    dsimp [τ]
    field_simp [hγ.ne']
  have hexp_ge : 1 + M ≤ Real.exp (γ * τ) := by
    rw [← hγτ]
    linarith [Real.add_one_le_exp M]
  have hM_ge : (Real.sqrt 6 + |c₂| + 1) / c₁ ≤ M := le_max_right _ _
  have hc₁_exp : Real.sqrt 6 + |c₂| + 1 ≤ c₁ * Real.exp (γ * τ) := by
    have h1 : Real.sqrt 6 + |c₂| + 1 ≤ M * c₁ := (div_le_iff₀ hc₁).mp hM_ge
    nlinarith [mul_comm M c₁]
  calc ‖X τ‖
    _ ≤ Real.sqrt 6 := hX_bdd τ hτ_pos.le
    _ < Real.sqrt 6 + |c₂| + 1 - c₂ := by linarith [le_abs_self c₂]
    _ ≤ c₁ * Real.exp (γ * τ) - c₂ := sub_le_sub_right hc₁_exp c₂

end Section3Counterexample

/-! ### 3. Counterexamples to Lemma 2 Without `γ_U` Redefinition and Step 2 `c₁ < 1` -/

section Lemma2AndStep2Counterexamples

/-- **Counterexample to Lemma 2 (`\label{lem:cone_projected_growth}`, `\eqref{eq:zeta_cone_ineq}`)
without redefining `γ_U` to `γ_U^cone`**:
For `n = 1, K = 1`, `A_U^(0) = [[-1, 4], [1, -1]]`, `μ_2(A_U^(0)) = 3/2 > 0` attained at
`v_U = (1/√2, 1/√2)^T`, cone parameter `α = 1/√2`, `X₀ = (1, 0)^T`, and constant forcing
`f(t) ≡ 1` (`c_f = 1/√2`), there exists `τ > 0` such that `ConeAlignedOn v_U α X 0 τ` holds on
`[0, τ]` while `deriv (fun s ↦ ⟪v_U, X s⟫_ℝ) t < susceptibility A_U * ⟪v_U, X t⟫_ℝ + c_f` for
all `t ∈ [0, τ]`. -/
theorem counterexample_cone_ineq_without_redefinition :
    let B_U : Matrix (Fin 1) (Fin 1) ℝ := (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let w : Fin 1 → ℝ := fun _ ↦ 4
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A_U : Matrix (LiftedIdx 1 1) (LiftedIdx 1 1) ℝ := soeNominalMatrix B_U w r
    let v_U : EuclideanSpace ℝ (LiftedIdx 1 1) := (1 / Real.sqrt 2) • vecOneOne 1 1
    let α : ℝ := 1 / Real.sqrt 2
    let c_f : ℝ := 1 / Real.sqrt 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let X₀ : EuclideanSpace ℝ (LiftedIdx 1 1) := vecOneOne 1 0
    ∃ (X : ℝ → EuclideanSpace ℝ (LiftedIdx 1 1)) (τ : ℝ),
      0 < τ ∧ τ ≤ 1 ∧
      ‖v_U‖ = 1 ∧
      ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U ∧
      susceptibility A_U = 3 / 2 ∧
      0 < α ∧ α ≤ 1 ∧
      IsLiftedODESol (fun _ ↦ A_U) f 1 X₀ X ∧
      ConeAlignedOn v_U α X 0 τ ∧
      ForcingInConeOn v_U f τ c_f ∧
      ∀ t ∈ Icc 0 τ,
        deriv (fun s ↦ ⟪v_U, X s⟫_ℝ) t < susceptibility A_U * ⟪v_U, X t⟫_ℝ + c_f := by
  intro B_U w r A_U v_U α c_f f X₀
  have hv_norm : ‖v_U‖ = 1 := diagonal_unit_vecOneOne
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hAv_raw : Matrix.toLpCLM 2 A_U (vecOneOne 1 1) = vecOneOne 3 0 := by
    have h1 := toLpCLM_soeOneOne (-1) 4 1 1 1
    have h2' : (-1 : ℝ) * 1 + 4 * 1 = 3 := by norm_num
    have h3' : (1 : ℝ) - 1 * 1 = 0 := by norm_num
    rw [h2', h3'] at h1
    simpa [A_U, B_U, w, r] using h1
  have hquad_v : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = 3 / 2 := by
    dsimp [v_U]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAv_raw, inner_vecOneOne]
    field_simp [h2]
    linarith
  have hsusc_le : susceptibility A_U ≤ 3 / 2 := by
    rw [susceptibility_def, Matrix.lpLogNorm_def,
      ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    refine csSup_le ⟨⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ, v_U, mem_sphere_zero_iff_norm.mpr hv_norm,
      rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    let u₀ : ℝ := stateBlock u 0
    let u₁ : ℝ := memoryBlock u 0 0
    have hu_vec : u = vecOneOne u₀ u₁ := by
      ext p
      rcases p with i | ⟨k, i⟩
      · fin_cases i; simp [u₀, vecOneOne]
      · fin_cases k; fin_cases i; simp [u₁, vecOneOne]
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rwa [hu_vec, norm_sq_vecOneOne] at h1
    have hAu : Matrix.toLpCLM 2 A_U u = vecOneOne (-u₀ + 4 * u₁) (u₀ - u₁) := by
      rw [hu_vec]
      simpa [A_U, B_U, w, r] using toLpCLM_soeOneOne (-1) 4 1 u₀ u₁
    dsimp only
    rw [hAu, hu_vec, inner_vecOneOne]
    nlinarith [sq_nonneg (u₀ - u₁)]
  have hsusc_ge : 3 / 2 ≤ susceptibility A_U := by
    have h1 := inner_le_susceptibility_mul_norm_sq A_U v_U
    rw [hquad_v, hv_norm, one_pow, mul_one] at h1
    exact h1
  have hsusc_eq : susceptibility A_U = 3 / 2 := le_antisymm hsusc_le hsusc_ge
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  let eqPt : EuclideanSpace ℝ (LiftedIdx 1 1) := vecOneOne (-1 / 3) (-1 / 3)
  let X : ℝ → EuclideanSpace ℝ (LiftedIdx 1 1) :=
    fun t ↦ eqPt + NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt)
  have heqPt : Matrix.toLpCLM 2 A_U eqPt + embedState (K := 1) (f 0) = 0 := by
    dsimp [eqPt]
    have hmul : Matrix.toLpCLM 2 A_U (vecOneOne (-1 / 3) (-1 / 3)) = vecOneOne (-1) 0 := by
      have h1 := toLpCLM_soeOneOne (-1) 4 1 (-1 / 3) (-1 / 3)
      have h2' : -1 * (-1 / 3 : ℝ) + 4 * (-1 / 3 : ℝ) = -1 := by norm_num
      have h3' : (-1 / 3 : ℝ) - 1 * (-1 / 3 : ℝ) = 0 := by norm_num
      rw [h2', h3'] at h1
      simpa [A_U, B_U, w, r] using h1
    rw [hmul]
    ext p
    rcases p with i | ⟨k, i⟩
    · fin_cases i; simp [f, vecOneOne]
    · fin_cases k; fin_cases i; simp [f, vecOneOne]
  have hX_deriv : ∀ t : ℝ,
      HasDerivAt X (Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)) t := by
    intro t
    have hd := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (LiftedIdx 1 1))
      (X₀ - eqPt)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (Matrix.toLpCLM 2 A_U) t)
    have h1 : HasDerivAt X
        (Matrix.toLpCLM 2 A_U (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt))) t := by
      have hcomm : Commute (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U)) (Matrix.toLpCLM 2 A_U) :=
        (Commute.smul_left (Commute.refl (Matrix.toLpCLM 2 A_U)) t).exp_left
      refine (hd.const_add eqPt).congr_deriv ?_
      change (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) * Matrix.toLpCLM 2 A_U) (X₀ - eqPt) = _
      rw [hcomm.eq]
      rfl
    refine h1.congr_deriv ?_
    have hrhs_eq : Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t) =
        Matrix.toLpCLM 2 A_U (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt)) := by
      have hf_eq : f t = f 0 := rfl
      calc Matrix.toLpCLM 2 A_U (eqPt + NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt)) +
            embedState (K := 1) (f t)
        _ = Matrix.toLpCLM 2 A_U (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt)) +
              (Matrix.toLpCLM 2 A_U eqPt + embedState (K := 1) (f 0)) := by
            rw [map_add, hf_eq]; abel
        _ = Matrix.toLpCLM 2 A_U (NormedSpace.exp (t • Matrix.toLpCLM 2 A_U) (X₀ - eqPt)) := by
            rw [heqPt, add_zero]
    exact hrhs_eq.symm
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hX_deriv t).continuousAt
  have hrhs_cont :
      Continuous (fun t ↦ Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)) :=
    ((Matrix.toLpCLM 2 A_U).continuous.comp hX_cont).add
      (continuous_const (y := embedState (K := 1) (f 0)))
  have hX_sol : IsLiftedODESol (fun _ ↦ A_U) f 1 X₀ X :=
    hasDerivAt_isLiftedODESol zero_le_one (by simp [X, NormedSpace.exp_zero]) hX_deriv hrhs_cont
  let x : ℝ → ℝ := fun t ↦ stateBlock (X t) 0
  let y : ℝ → ℝ := fun t ↦ memoryBlock (X t) 0 0
  let ζ : ℝ → ℝ := fun t ↦ ⟪v_U, X t⟫_ℝ
  have hX_vec : ∀ t : ℝ, X t = vecOneOne (x t) (y t) := fun t ↦ by
    ext p
    rcases p with i | ⟨k, i⟩
    · fin_cases i; simp [x, vecOneOne]
    · fin_cases k; fin_cases i; simp [y, vecOneOne]
  have hy_eq : y = fun t ↦ coordCLM (Sum.inr (0, 0)) (X t) := by
    ext t
    change memoryBlock (X t) 0 0 = (X t).ofLp (Sum.inr (0, 0))
    rw [memoryBlock_apply]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (x t - y t) t := fun t ↦ by
    have hd := (coordCLM (Sum.inr (0, 0))).hasFDerivAt.comp_hasDerivAt t (hX_deriv t)
    have hrhs_y : coordCLM (Sum.inr (0, 0))
        (Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)) = x t - y t := by
      change (Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)).ofLp (Sum.inr (0, 0)) =
        x t - y t
      rw [PiLp.add_apply, hX_vec t]
      have hmul : Matrix.toLpCLM 2 A_U (vecOneOne (x t) (y t)) =
          vecOneOne (-x t + 4 * y t) (x t - y t) := by
        simpa [A_U, B_U, w, r] using toLpCLM_soeOneOne (-1) 4 1 (x t) (y t)
      rw [hmul]
      simp [vecOneOne_def]
    rw [← hrhs_y, hy_eq]
    exact hd
  have hζ_deriv : ∀ t : ℝ,
      HasDerivAt ζ ⟪v_U, Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)⟫_ℝ t := fun t ↦
    (innerWithCLM v_U).hasFDerivAt.comp_hasDerivAt t (hX_deriv t)
  let g : ℝ → ℝ := fun t ↦
    ⟪v_U, Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)⟫_ℝ - ((3 / 2 : ℝ) * ζ t + c_f)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun t ↦
        ⟪v_U, Matrix.toLpCLM 2 A_U (X t) + embedState (K := 1) (f t)⟫_ℝ) :=
      (innerWithCLM v_U).continuous.comp hrhs_cont
    have h2 : Continuous ζ := (innerWithCLM v_U).continuous.comp hX_cont
    exact h1.sub ((continuous_const.mul h2).add continuous_const)
  have hx0 : x 0 = 1 := by
    change stateBlock (X 0) 0 = 1
    rw [hX_sol.initial]
    exact stateBlock_vecOneOne 1 0
  have hy0 : y 0 = 0 := by
    change memoryBlock (X 0) 0 0 = 0
    rw [hX_sol.initial]
    exact memoryBlock_vecOneOne 1 0
  have hg0 : g 0 < 0 := by
    have hX0_eq : X 0 = vecOneOne 1 0 := hX_sol.initial
    have hrhs0 : Matrix.toLpCLM 2 A_U (X 0) + embedState (K := 1) (f 0) = vecOneOne 0 1 := by
      rw [hX0_eq]
      have hmul : Matrix.toLpCLM 2 A_U (vecOneOne 1 0) = vecOneOne (-1) 1 := by
        simpa [A_U, B_U, w, r] using toLpCLM_soeOneOne (-1) 4 1 1 0
      rw [hmul]
      ext p
      rcases p with i | ⟨k, i⟩
      · fin_cases i; simp [f, vecOneOne_def]
      · fin_cases k; fin_cases i; simp [f, vecOneOne_def]
    have hvrhs0 : ⟪v_U, Matrix.toLpCLM 2 A_U (X 0) + embedState (K := 1) (f 0)⟫_ℝ =
        1 / Real.sqrt 2 := by
      rw [hrhs0]
      dsimp [v_U]
      rw [real_inner_smul_left, inner_vecOneOne]
      ring
    have hζ0 : ζ 0 = 1 / Real.sqrt 2 := by
      dsimp [ζ, v_U]
      rw [hX0_eq, real_inner_smul_left, inner_vecOneOne]
      ring
    dsimp [g, c_f]
    rw [hvrhs0, hζ0]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  have hx_eq : x = fun t ↦ coordCLM (Sum.inl 0) (X t) := by
    ext t
    change stateBlock (X t) 0 = (X t).ofLp (Sum.inl 0)
    rw [stateBlock_apply]
  have hxy_cont : Continuous (fun t ↦ x t - y t) := by
    rw [hx_eq, hy_eq]
    exact ((coordCLM (Sum.inl 0)).continuous.comp hX_cont).sub
      ((coordCLM (Sum.inr (0, 0))).continuous.comp hX_cont)
  have hxy0 : 0 < x 0 - y 0 := by rw [hx0, hy0]; norm_num
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hg_cont 0 (-g 0 / 2) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp hxy_cont 0 (1 / 2) (by norm_num)
  let τ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hxy_pos : ∀ s ∈ Icc 0 τ, 0 < x s - y s := by
    intro s hs
    have hdist : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have h1 : τ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hs.2]
    have hdiff := hδ₂ s hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  have hy_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ y t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hy0]
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ x s - y s) ht_pos
        (continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt).continuousOn
        fun s _ ↦ hy_deriv s
      have hxy_c : 0 < x c - y c := hxy_pos c ⟨hc.1.le, hc.2.le.trans ht.2⟩
      rw [hy0, sub_zero, sub_zero] at hmv
      have hyt : y t = (x c - y c) * t := (div_eq_iff ht_pos.ne').mp hmv.symm
      rw [hyt]
      exact mul_nonneg hxy_c.le ht.1
  have hx_pos : ∀ t ∈ Icc 0 τ, 0 < x t := fun t ht ↦ by
    linarith [hxy_pos t ht, hy_nonneg t ht]
  have hcone : ConeAlignedOn v_U α X 0 τ := by
    rw [coneAlignedOn_iff]
    intro t ht
    rw [zero_add] at ht
    have hxt : 0 < x t := hx_pos t ht
    have hyt : 0 ≤ y t := hy_nonneg t ht
    have hζt : ⟪v_U, X t⟫_ℝ = (x t + y t) / Real.sqrt 2 := by
      dsimp [v_U]
      rw [hX_vec t, real_inner_smul_left, inner_vecOneOne]
      ring
    have hsq : ‖X t‖ ^ 2 ≤ (x t + y t) ^ 2 := by
      rw [hX_vec t, norm_sq_vecOneOne]
      nlinarith
    have hnorm_le : ‖X t‖ ≤ x t + y t := by
      calc ‖X t‖
        _ = Real.sqrt (‖X t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((x t + y t) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = x t + y t := Real.sqrt_sq (by linarith)
    dsimp [α]
    rw [hζt, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hnorm_le (Real.sqrt_nonneg 2)
  have hforcing : ForcingInConeOn v_U f τ c_f := by
    rw [forcingInConeOn_iff]
    filter_upwards with t
    have h1 : ⟪v_U, embedState (K := 1) (f t)⟫_ℝ = c_f := by
      dsimp [v_U, c_f]
      rw [real_inner_smul_left, inner_embedState]
      simp [f, vecOneOne_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact h1.ge
  refine ⟨X, τ, hτ_pos, hτ_le1, hv_norm, hquad_v.trans hsusc_eq.symm, hsusc_eq, hα0, hα1,
    hX_sol, hcone, hforcing, ?_⟩
  intro t ht
  have hdist : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have h1 : τ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.2]
  have hdiff := hδ₁ t hdist
  rw [Real.dist_eq, abs_lt] at hdiff
  have hgt_neg : g t < 0 := by linarith
  rw [(hζ_deriv t).deriv, hsusc_eq]
  dsimp [g] at hgt_neg
  linarith

/-- **Boundary witness for Step 2 of Theorem 2 (`\label{thm:poly_tail_cone}`,
`\label{eq:log_condition_cone}`)**:
when `0 < c₁ < 1`, `0 ≤ c₂`, `0 < γ_U`, and `1 < b`, we have
`(1 / γ_U) log b < (1 / γ_U) log((b + c₂) / c₁)`, so `(1 / γ_U) log b ≤ T₀` alone does not
guarantee `τ_b ≤ T₀` without the explicit `c₁` lower-bound hypothesis in
`polynomial_tail_lower_bound`. -/
theorem counterexample_poly_tail_step2_c1_small {γ_U c₁ c₂ b : ℝ}
    (hγ : 0 < γ_U) (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂ : 0 ≤ c₂) (hb : 1 < b) :
    (1 / γ_U) * Real.log b < (1 / γ_U) * Real.log ((b + c₂) / c₁) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlt : b < (b + c₂) / c₁ := by
    rw [lt_div_iff₀ hc₁0]
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hb_pos hlt) (one_div_pos.mpr hγ)

end Lemma2AndStep2Counterexamples

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness**:
Constructs a `1`-node, `1`-memory-mode, 2-regime (`Bool`: `true = U`, `false = S`), 3-mode
(`ControlMode`) SOE switched ODE system on the probability space `Ω := Bool × ℝ` equipped with
`P := bernoulliMeasure true false (1/2) ⊗ Exp(1)` that simultaneously satisfies:
1. `UniformOpNormBound A A_star` (with `0 ≤ A_star`) and
   `annealed_boundedness_of_uniformOpNormBound`;
2. `SusceptibilityPos (A true .normal)`, `0 < gammaUCone (A true .normal) (99 / 100)`,
   `ForcingInConeOn v_U f 1 (99 / 100)`, `P.real {ω | z ω 0 = true} = 1 / 2 > 0`, and
   `HasLaw Prod.snd (ProbabilityTheory.expMeasure 1) (P[|{ω | z ω 0 = true}])`;
3. `MitigationSusceptibilityContraction (A true .mitigate) 9`,
   `StrictMitigationContraction (A true .mitigate) 1 9 1`, and
   `tail_index_improvement_of_reduced_growth`. -/
theorem joint_intended_domain_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ_bool : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
    let P : Measure (Bool × ℝ) := μ_bool.prod (ProbabilityTheory.expMeasure 1)
    let B : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ if i then (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        else (-5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let A : Bool → ControlMode → Matrix (LiftedIdx 1 1) (LiftedIdx 1 1) ℝ := fun i m ↦
      match m with
      | .normal => soeNominalMatrix (B i) w r
      | .verify => verifyBlockMatrix (B i) (fun k ↦ w k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) r (1 / 2)
      | .mitigate =>
          mitigateBlockMatrix (B i) (fun k ↦ w k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) r 20 20
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let v_U : EuclideanSpace ℝ (LiftedIdx 1 1) := embedState (K := 1) (f 0)
    let z : (Bool × ℝ) → ℝ → Bool := fun ω t ↦ ω.1 && decide (t < ω.2)
    IsProbabilityMeasure P ∧
    (∃ A_star : ℝ, 0 ≤ A_star ∧ UniformOpNormBound A A_star) ∧
    SusceptibilityPos (A true .normal) ∧
    0 < gammaUCone (A true .normal) (99 / 100) ∧
    ForcingInConeOn v_U f 1 (99 / 100) ∧
    P.real {ω | z ω 0 = true} = 1 / 2 ∧
    HasLaw (fun ω : Bool × ℝ ↦ ω.2) (ProbabilityTheory.expMeasure 1)
      (P[|{ω | z ω 0 = true}]) ∧
    MitigationSusceptibilityContraction (A true .mitigate) 9 ∧
    StrictMitigationContraction (A true .mitigate) 1 9 1 ∧
    (1 / gammaUCone (A true .normal) (99 / 100) < 1 / 2) := by
  intro p μ_bool P B w r A f v_U z
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hP_prob : IsProbabilityMeasure P := by infer_instance
  let A_star : ℝ := 35
  have hA_star_nn : 0 ≤ A_star := by norm_num
  have hA_unif : UniformOpNormBound A A_star := by
    rw [uniformOpNormBound_iff]
    intro i m
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    let u₀ : ℝ := stateBlock u 0
    let u₁ : ℝ := memoryBlock u 0 0
    have hu_vec : u = vecOneOne u₀ u₁ := by
      ext q
      rcases q with j | ⟨k, j⟩
      · fin_cases j; simp [u₀, vecOneOne_def]
      · fin_cases k; fin_cases j; simp [u₁, vecOneOne_def]
    have hcases : ∃ b w0 r0 : ℝ, |b| ≤ 25 ∧ |w0| ≤ 1 ∧ |r0| ≤ 21 ∧
        A i m = soeNominalMatrix (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ w0) (fun _ ↦ r0) := by
      cases i <;> cases m
      · refine ⟨-5, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases j; fin_cases k'; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l; simp [soeNominalMatrix_def]
      · refine ⟨-5, 1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases j; fin_cases k'; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l
          simp [verifyBlockMatrix_def, soeNominalMatrix_def]
      · refine ⟨-25, 1, 21, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]; norm_num
        · fin_cases j; fin_cases k'; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]; norm_num
      · refine ⟨10, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases j; fin_cases k'; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l; simp [soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l; simp [soeNominalMatrix_def]
      · refine ⟨10, 1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases j; fin_cases k'; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l; simp [verifyBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l
          simp [verifyBlockMatrix_def, soeNominalMatrix_def]
      · refine ⟨-10, 1, 21, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [A, B, w, r]
        ext q₁ q₂; rcases q₁ with j | ⟨k, j⟩ <;> rcases q₂ with l | ⟨k', l⟩
        · fin_cases j; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]; norm_num
        · fin_cases j; fin_cases k'; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases j; fin_cases k'; fin_cases l
          simp [mitigateBlockMatrix_def, soeNominalMatrix_def]; norm_num
    obtain ⟨b, w0, r0, hb, hw0, hr0, hA_eq⟩ := hcases
    have hAu : Matrix.toLpCLM 2 (A i m) u = vecOneOne (b * u₀ + w0 * u₁) (u₀ - r0 * u₁) := by
      rw [hA_eq, hu_vec]
      exact toLpCLM_soeOneOne b w0 r0 u₀ u₁
    have hb_sq : b ^ 2 ≤ 625 := by nlinarith [abs_le.mp hb]
    have hw_sq : w0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw0]
    have hr_sq : r0 ^ 2 ≤ 441 := by nlinarith [abs_le.mp hr0]
    have hsq : ‖Matrix.toLpCLM 2 (A i m) u‖ ^ 2 ≤ (A_star * ‖u‖) ^ 2 := by
      rw [hAu, norm_sq_vecOneOne, mul_pow, hu_vec, norm_sq_vecOneOne]
      dsimp [A_star]
      nlinarith [sq_nonneg (b * u₁ - w0 * u₀), sq_nonneg (r0 * u₀ + u₁),
        sq_nonneg u₀, sq_nonneg u₁]
    calc ‖Matrix.toLpCLM 2 (A i m) u‖
      _ = Real.sqrt (‖Matrix.toLpCLM 2 (A i m) u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((A_star * ‖u‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = A_star * ‖u‖ := Real.sqrt_sq (by positivity)
  have hv_vec : v_U = vecOneOne 1 0 := by
    ext q
    rcases q with i | ⟨k, i⟩
    · fin_cases i; simp [v_U, f, vecOneOne]
    · fin_cases k; fin_cases i; simp [v_U, f, vecOneOne]
  have hv_norm : ‖v_U‖ = 1 := by
    have h1 : ‖v_U‖ ^ 2 = 1 := by
      rw [hv_vec, norm_sq_vecOneOne]; norm_num
    nlinarith [norm_nonneg v_U]
  have hAv_U : Matrix.toLpCLM 2 (A true .normal) v_U = vecOneOne 10 1 := by
    rw [hv_vec]
    simpa [A, B, w, r] using toLpCLM_soeOneOne 10 1 1 1 0
  have hsusc_ge10 : 10 ≤ susceptibility (A true .normal) := by
    have h1 := inner_le_susceptibility_mul_norm_sq (A true .normal) v_U
    rw [hAv_U, hv_vec, inner_vecOneOne, ← hv_vec, hv_norm, one_pow, mul_one] at h1
    linarith
  have hsusc_pos : SusceptibilityPos (A true .normal) := by
    rw [susceptibilityPos_iff]
    linarith
  have hopnorm_le : ‖Matrix.toLpCLM 2 (A true .normal)‖ ≤ 12 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    let u₀ : ℝ := stateBlock u 0
    let u₁ : ℝ := memoryBlock u 0 0
    have hu_vec : u = vecOneOne u₀ u₁ := by
      ext q
      rcases q with i | ⟨k, i⟩
      · fin_cases i; simp [u₀, vecOneOne_def]
      · fin_cases k; fin_cases i; simp [u₁, vecOneOne_def]
    have hAu : Matrix.toLpCLM 2 (A true .normal) u = vecOneOne (10 * u₀ + u₁) (u₀ - u₁) := by
      rw [hu_vec]
      simpa [A, B, w, r] using toLpCLM_soeOneOne 10 1 1 u₀ u₁
    have hsq : ‖Matrix.toLpCLM 2 (A true .normal) u‖ ^ 2 ≤ (12 * ‖u‖) ^ 2 := by
      rw [hAu, norm_sq_vecOneOne, mul_pow, hu_vec, norm_sq_vecOneOne]
      nlinarith [sq_nonneg (u₀ - u₁), sq_nonneg (u₀ + u₁)]
    calc ‖Matrix.toLpCLM 2 (A true .normal) u‖
      _ = Real.sqrt (‖Matrix.toLpCLM 2 (A true .normal) u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((12 * ‖u‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 12 * ‖u‖ := Real.sqrt_sq (by positivity)
  have hsqrt_le : Real.sqrt (1 - (99 / 100 : ℝ) ^ 2) ≤ 1 / 5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hgamma_ge : 7 ≤ gammaUCone (A true .normal) (99 / 100) := by
    rw [gammaUCone_def]
    have hprod : ‖Matrix.toLpCLM 2 (A true .normal)‖ *
        (Real.sqrt (1 - (99 / 100 : ℝ) ^ 2) / (99 / 100 : ℝ)) ≤ 12 * ((1 / 5 : ℝ) / (99 / 100)) :=
      mul_le_mul hopnorm_le (div_le_div_of_nonneg_right hsqrt_le (by norm_num))
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    linarith
  have hgamma_pos : 0 < gammaUCone (A true .normal) (99 / 100) := by linarith
  have hforcing : ForcingInConeOn v_U f 1 (99 / 100) := by
    rw [forcingInConeOn_iff]
    filter_upwards with t
    have h1 : ⟪v_U, embedState (K := 1) (f t)⟫_ℝ = 1 := by
      dsimp [v_U, f]
      rw [inner_embedState]
      simp [stateBlock_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    linarith
  have hset_eq : {ω : Bool × ℝ | z ω 0 = true} = ({true} : Set Bool) ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨b, τ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi, z,
      Bool.and_eq_true, decide_eq_true_eq]
  have hS_meas : MeasurableSet {ω : Bool × ℝ | z ω 0 = true} := by
    rw [hset_eq]
    exact (measurableSet_singleton true).prod measurableSet_Ioi
  have hμ_true : μ_bool {true} = (1 / 2 : ℝ≥0∞) := by
    dsimp [μ_bool]
    rw [ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, ↓reduceIte]
    have hnn : unitInterval.toNNReal p = (2 : ℝ≥0)⁻¹ := by
      ext
      simp [p]
    rw [hnn, ENNReal.coe_inv two_ne_zero]
    simp
  have hexp_Ioi0 : ProbabilityTheory.expMeasure 1 (Set.Ioi (0 : ℝ)) = 1 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0]
    simp
  have hP_S : P {ω : Bool × ℝ | z ω 0 = true} = (1 / 2 : ℝ≥0∞) := by
    rw [hset_eq, Measure.prod_prod, hμ_true, hexp_Ioi0, mul_one]
  have hP_real_S : P.real {ω : Bool × ℝ | z ω 0 = true} = 1 / 2 := by
    rw [measureReal_def, hP_S]
    norm_num
  have hlaw_snd : HasLaw (fun ω : Bool × ℝ ↦ ω.2) (ProbabilityTheory.expMeasure 1)
      (P[|{ω | z ω 0 = true}]) := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    ext E hE
    rw [Measure.map_apply measurable_snd hE,
      ProbabilityTheory.cond_apply hS_meas P (Prod.snd ⁻¹' E), hP_S]
    have hinter : {ω : Bool × ℝ | z ω 0 = true} ∩ (Prod.snd ⁻¹' E) =
        ({true} : Set Bool) ×ˢ (Set.Ioi (0 : ℝ) ∩ E) := by
      rw [hset_eq]
      ext ⟨b, τ⟩
      simp [and_assoc]
    have hexp_inter : ProbabilityTheory.expMeasure 1 (Set.Ioi (0 : ℝ) ∩ E) =
        ProbabilityTheory.expMeasure 1 E := by
      refine measure_congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x (hx : 0 < x)
      simp [hx]
    have hinv2 : ((1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
      rw [one_div, inv_inv]
    have h2half : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by simp [ENNReal.mul_inv_cancel]
    rw [hinter, Measure.prod_prod, hμ_true, hexp_inter, hinv2, ← mul_assoc, h2half, one_mul]
  have hmit_susc : MitigationSusceptibilityContraction (A true .mitigate) 9 := by
    rw [mitigationSusceptibilityContraction_iff]
    refine ⟨by norm_num, ?_⟩
    rw [susceptibility_def, Matrix.lpLogNorm_def,
      ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    have hv₀_mem : v_U ∈ Metric.sphere (0 : EuclideanSpace ℝ (LiftedIdx 1 1)) 1 :=
      mem_sphere_zero_iff_norm.mpr hv_norm
    refine csSup_le ⟨⟪v_U, Matrix.toLpCLM 2 (A true .mitigate) v_U⟫_ℝ, v_U, hv₀_mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    let u₀ : ℝ := stateBlock u 0
    let u₁ : ℝ := memoryBlock u 0 0
    have hu_vec : u = vecOneOne u₀ u₁ := by
      ext q
      rcases q with i | ⟨k, i⟩
      · fin_cases i; simp [u₀, vecOneOne]
      · fin_cases k; fin_cases i; simp [u₁, vecOneOne]
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rwa [hu_vec, norm_sq_vecOneOne] at h1
    have hAu : Matrix.toLpCLM 2 (A true .mitigate) u =
        vecOneOne (-10 * u₀ + u₁) (u₀ - 21 * u₁) := by
      have hmit_eq : A true .mitigate =
          soeNominalMatrix ((-10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ 1) (fun _ ↦ 21) := by
        ext q₁ q₂
        rcases q₁ with i | ⟨k, i⟩ <;> rcases q₂ with j | ⟨l, j⟩
        · fin_cases i; fin_cases j
          simp [A, B, w, r, mitigateBlockMatrix_def, soeNominalMatrix_def]
          norm_num
        · fin_cases i; fin_cases l; fin_cases j
          simp [A, B, w, r, mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases i; fin_cases j
          simp [A, B, w, r, mitigateBlockMatrix_def, soeNominalMatrix_def]
        · fin_cases k; fin_cases i; fin_cases l; fin_cases j
          simp [A, B, w, r, mitigateBlockMatrix_def, soeNominalMatrix_def]
          norm_num
      rw [hmit_eq, hu_vec]
      simpa using toLpCLM_soeOneOne (-10) 1 21 u₀ u₁
    dsimp only
    rw [hAu, hu_vec, inner_vecOneOne]
    nlinarith [sq_nonneg (u₀ - u₁), sq_nonneg u₁]
  have hstrict : StrictMitigationContraction (A true .mitigate) 1 9 1 :=
    strictMitigationContraction_of_susceptibility hmit_susc zero_lt_one
  have hexp_imp : 1 / gammaUCone (A true .normal) (99 / 100) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  exact ⟨hP_prob, ⟨A_star, hA_star_nn, hA_unif⟩, hsusc_pos, hgamma_pos, hforcing,
    hP_real_S, hlaw_snd, hmit_susc, hstrict, hexp_imp⟩

end JointWitness

end Papers.arxiv_2605_00750
