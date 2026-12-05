module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeBayes
public import Papers.arxiv_2608_10777.AnalyticalBenchmarks
public import Papers.arxiv_2608_10777.ControlledDiffusionFrom
public import Papers.arxiv_2608_10777.OffPolicyDynamics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Feynman–Kac Representation, Proposition 3.1 Recursions, and Girsanov Unbiasedness

This module formalizes the Cole–Hopf Feynman–Kac representation (`eq:path_integral_form_of_v`,
`eq:FK_rep`) and Proposition 3.1 recursive unbiasedness equations (`prop:value_recursion`,
`eq:key_recursive_value`, `appendix:unbiasedness_properties`, `eq:functional_2`) for
`arXiv:2608.10777v1` under standard Lean axioms, formulated natively on post-`t₀` diffusions
`IsControlledDiffusionFrom prob t₀ hB u X` (`t₀ ≤ t ≤ s ≤ 1`):

1. **Cole–Hopf Feynman–Kac representation** (`eq:path_integral_form_of_v`, `eq:FK_rep`):
   * `condExp_pathBoltzmannWeight_eq_of_isHJBSolution`: along an uncontrolled diffusion
     `IsControlledDiffusionFrom prob t₀ hB0 0 X` (`t₀ ≤ t ≤ 1`),
     `P0[exp(-𝒲(X, t)) | ℱ t] =ᵐ[P0] exp(-V(X_t, t))` both under `‖u*‖² ≤ κ` and
     `exp(-V(X_t, t)) ∈ L²(P0)` and when `V` is bounded below.
   * `condPathIntegralValue_eq_of_isHJBSolution` and `pathIntegralValue_eq_of_isHJBSolution`:
     recovery of `condPathIntegralValue prob P0 ℱ X t =ᵐ[P0] fun ω ↦ V (X t ω) (t : ℝ)` and the
     Markovian formula `pathIntegralValue prob P0_xt X_xt x t = V x t` for `X_xt x t` starting at
     time `t` (`IsControlledDiffusionFrom prob t hB0 0 (X_xt x t)`).
   * `exists_pathIntegralValue_interior_wiener_witness`: non-vacuous strict interior witness at
     `t = 1 / 2 > 0`, `x = e₀ ≠ 0` on `MultiWienerSpace (Fin 2)`.
2. **Proposition 3.1 & Appendix A unbiasedness properties** (`prop:value_recursion`,
   `eq:key_recursive_value`, `appendix:unbiasedness_properties`, `eq:functional_2`):
   * `coleHopfTransform_eq_condExp_base_recursion` and `_bddBelow`: the `ℙ^0` tower recursion
     `exp(-V(X_t, t)) =ᵐ[P0] P0[exp(-V(X_s, s) - Ŵ(X_{[t, s]})) | ℱ t]`.
   * `condExp_base_recursion_eq_condExp_offPolicyPathEstimator`: the Girsanov / `SpaceTimeBayes`
     conditional Radon–Nikodym change-of-measure identity equating
     `Q[exp(-V(X_s, s) - Ŵ(X_{[t, s]})) | ℱ t]` with `P_u[ℳ(X_{[t, s]}) | ℱ t]` both `P_u`-a.e.
     and `Q`-a.e., where `Q = girsanovMeasure P_u (multiStochasticExpGen hBu (-u)) 1`.
   * `coleHopfTransform_eq_condExp_offPolicy_recursion`: the off-policy recursive relation
     `exp(-V(X_t, t)) =ᵐ[P_u] P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t]`.
   * `coleHopfTransform_eq_condExp_offPolicy_via_base`: deriving the off-policy recursive relation
     directly from the `ℙ^0` recursion via `SpaceTimeBayes` Girsanov change-of-measure when `X`
     solves the uncontrolled post-`t₀` SDE under `Q`.

## Main declarations

* `Papers.arxiv_2608_10777.condExp_pathBoltzmannWeight_eq_of_isHJBSolution`
* `Papers.arxiv_2608_10777.condExp_pathBoltzmannWeight_eq_of_isHJBSolution_bddBelow`
* `Papers.arxiv_2608_10777.condPathIntegralValue_eq_of_isHJBSolution`
* `Papers.arxiv_2608_10777.pathIntegralValue_eq_of_isHJBSolution`
* `Papers.arxiv_2608_10777.exists_pathIntegralValue_interior_wiener_witness`
* `Papers.arxiv_2608_10777.coleHopfTransform_eq_condExp_base_recursion`
* `Papers.arxiv_2608_10777.coleHopfTransform_eq_condExp_base_recursion_bddBelow`
* `Papers.arxiv_2608_10777.condExp_base_recursion_eq_condExp_offPolicyPathEstimator`
* `Papers.arxiv_2608_10777.coleHopfTransform_eq_condExp_offPolicy_recursion`
* `Papers.arxiv_2608_10777.coleHopfTransform_eq_condExp_offPolicy_via_base`

## Source correspondence

* `chapters/2_preliminaries.tex`.
* `chapters/3_method.tex`.
* `chapters/5_appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Matrix

namespace Papers.arxiv_2608_10777

/-!
### Section 1: Cole–Hopf Feynman–Kac Representation (`eq:path_integral_form_of_v`, `eq:FK_rep`)
-/

section FeynmanKac

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P0 : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B0 : Fin m → ℝ≥0 → Ω → ℝ}

private lemma offPolicyPathEstimator_zero_one_ae_eq (prob : LQOptimalControl d m)
    (hB0 : IsFilteredIndepPreBrownian ℱ B0 P0)
    (hcB0 : ∀ r : Fin m, ∀ᵐ ω ∂P0, Continuous (fun τ ↦ B0 r τ ω))
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht1 : t ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume) :
    offPolicyPathEstimator prob hB0 V 0 X t 1 =ᵐ[P0] pathBoltzmannWeight prob X t := by
  filter_upwards [girsanovActionFunctional_zero hB0 hcB0 X t 1, hf_path] with ω hS0 hfω
  have hS0' : girsanovActionFunctional hB0 0 X t 1 ω = 0 := hS0
  rw [offPolicyPathEstimator_apply, pathBoltzmannWeight_apply, NNReal.coe_one,
    hV.terminal (X 1 ω), hS0', sub_zero]
  congr 1
  have hadd := segmentWork_add_workFunctional prob X ht1 le_rfl ω hfω
  have h1 : workFunctional prob X 1 ω = prob.g (X 1 ω) := by simp [workFunctional_apply]
  rw [h1] at hadd
  linarith

/-- **Feynman–Kac Representation (`eq:FK_rep`, Appendix A L48–49)**:
along an uncontrolled post-`t₀` diffusion `IsControlledDiffusionFrom prob t₀ hB0 0 X`, if `V` solves
the HJB PDE (`IsHJBSolution prob V`), `t₀ ≤ t ≤ 1`, `‖u*‖² ≤ κ` on `ℝ^d × [0, 1]`, and
`exp(-V(X_t, t)) ∈ L²(P0)`, then
`P0[pathBoltzmannWeight prob X t | ℱ t] =ᵐ[P0] fun ω ↦ exp(-V(X_t ω, t))`. -/
theorem condExp_pathBoltzmannWeight_eq_of_isHJBSolution {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t : ℝ≥0} (ht0t : t₀ ≤ t) (ht1 : t ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ : ℝ} (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P0) :
    P0[pathBoltzmannWeight prob X t | ℱ t] =ᵐ[P0] fun ω ↦ Real.exp (-V (X t ω) (t : ℝ)) := by
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB0 0 X).mp hX0).2.1
  have h0_pred : ∀ k : Fin m, IsStronglyPredictable ℱ
      (fun τ ω ↦ ((0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
        (X τ ω) (τ : ℝ)) k) :=
    fun _ ↦ stronglyMeasurable_const
  have hκ_nn : 0 ≤ κ := (sq_nonneg _).trans (hu_opt_bd 0 0 ⟨le_rfl, zero_le_one⟩)
  have hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ -
        (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) x τ‖ ^ 2 ≤ κ := by
    intro x τ hτ; simpa using hu_opt_bd x τ hτ
  have hce := condExp_offPolicyPathEstimator_eq hX0 hV ht0t ht1 le_rfl h0_pred hf_path hκ_nn
    hu_err hV_L2
  exact (condExp_congr_ae (offPolicyPathEstimator_zero_one_ae_eq prob hB0 hcB hV X ht1
    hf_path).symm).trans hce

/-- **Feynman–Kac Representation under Lower-Bounded Value Function**: eliminates the `MemLp`
hypothesis whenever `V_inf ≤ V(x, t)` for all `x ∈ ℝ^d`. -/
theorem condExp_pathBoltzmannWeight_eq_of_isHJBSolution_bddBelow {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t : ℝ≥0} (ht0t : t₀ ≤ t) (ht1 : t ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, V_inf ≤ V x (t : ℝ)) :
    P0[pathBoltzmannWeight prob X t | ℱ t] =ᵐ[P0] fun ω ↦ Real.exp (-V (X t ω) (t : ℝ)) := by
  have := hB0.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hB0 0 X).mp hX0
  have hξ_sm : StronglyMeasurable (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_neg.comp
      (hV.isSpaceTimeC12.continuous.comp
        ((continuous_const (y := (t : ℝ))).prodMk continuous_id)))).comp_stronglyMeasurable
      (hX_iff.2.2.1.stronglyAdapted t)).mono (ℱ.le t)
  have hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P0 :=
    MemLp.of_bound hξ_sm.aestronglyMeasurable (Real.exp (-V_inf)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact hV_lb (X t ω))
  exact condExp_pathBoltzmannWeight_eq_of_isHJBSolution hX0 hV ht0t ht1 hf_path hu_opt_bd hV_L2

/-- **Filtered Path-Integral Value Formula (`eq:path_integral_form_of_v`)**:
taking `-Real.log` of the Feynman–Kac conditional expectation yields
`condPathIntegralValue prob P0 ℱ X t =ᵐ[P0] fun ω ↦ V (X t ω) (t : ℝ)`. -/
theorem condPathIntegralValue_eq_of_isHJBSolution {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t : ℝ≥0} (ht0t : t₀ ≤ t) (ht1 : t ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ : ℝ} (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P0) :
    condPathIntegralValue prob P0 ℱ X t =ᵐ[P0] fun ω ↦ V (X t ω) (t : ℝ) := by
  filter_upwards [condExp_pathBoltzmannWeight_eq_of_isHJBSolution hX0 hV ht0t ht1 hf_path hu_opt_bd
    hV_L2] with ω hω
  rw [condPathIntegralValue_apply, hω, Real.log_exp, neg_neg]

/-- **Markovian Path-Integral Value Formula (`eq:path_integral_form_of_v`, `X_t = x`)**:
when the post-`t` uncontrolled diffusion starts deterministically at `X_xt x t t =ᵐ[P0_xt x t] x`,
the Markovian path integral recovers `pathIntegralValue prob P0_xt X_xt x t = V x t`. -/
theorem pathIntegralValue_eq_of_isHJBSolution {prob : LQOptimalControl d m}
    {P0_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω}
    {ℱ_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Filtration ℝ≥0 mΩ}
    {B0_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Fin m → ℝ≥0 → Ω → ℝ}
    {X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht1 : t ≤ 1)
    (hB0 : IsFilteredIndepPreBrownian (ℱ_xt x t) (B0_xt x t) (P0_xt x t))
    (hX0 : IsControlledDiffusionFrom prob t hB0 0 (X_xt x t))
    (hinit : X_xt x t t =ᵐ[P0_xt x t] fun _ ↦ x)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_path : ∀ᵐ ω ∂(P0_xt x t),
      IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ : ℝ} (hu_opt_bd : ∀ y, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V y τ‖ ^ 2 ≤ κ) :
    pathIntegralValue prob P0_xt X_xt x t = V x t := by
  have := hB0.isProbabilityMeasure
  have hV_eq : (fun ω ↦ Real.exp (-V (X_xt x t t ω) (t : ℝ))) =ᵐ[P0_xt x t]
      fun _ ↦ Real.exp (-V x (t : ℝ)) :=
    hinit.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X_xt x t t ω) (t : ℝ))) 2 (P0_xt x t) :=
    (memLp_const (Real.exp (-V x (t : ℝ)))).ae_eq hV_eq.symm
  have hce := condExp_pathBoltzmannWeight_eq_of_isHJBSolution hX0 hV le_rfl ht1 hf_path hu_opt_bd
    hV_L2
  have hInt : ∫ ω, pathBoltzmannWeight prob (X_xt x t) t ω ∂(P0_xt x t) =
      Real.exp (-V x (t : ℝ)) := by
    calc ∫ ω, pathBoltzmannWeight prob (X_xt x t) t ω ∂(P0_xt x t)
        = ∫ ω, (P0_xt x t)[pathBoltzmannWeight prob (X_xt x t) t | (ℱ_xt x t) t] ω
            ∂(P0_xt x t) := (integral_condExp ((ℱ_xt x t).le t)).symm
      _ = ∫ ω, Real.exp (-V (X_xt x t t ω) (t : ℝ)) ∂(P0_xt x t) := integral_congr_ae hce
      _ = ∫ _, Real.exp (-V x (t : ℝ)) ∂(P0_xt x t) := integral_congr_ae hV_eq
      _ = Real.exp (-V x (t : ℝ)) := by simp
  rw [pathIntegralValue_apply, hInt, Real.log_exp, neg_neg]

/-- **Strict Interior Non-Vacuity Witness for `pathIntegralValue_eq_of_isHJBSolution`**:
on `MultiWienerSpace (Fin 2)` with `b = 0`, `σ = I`, and `γ = e₀ ≠ 0`, at strict interior time
`t = 1 / 2 > 0` and nonzero `x = e₀ ≠ 0`, the shifted Wiener trajectory genuinely satisfies
`IsControlledDiffusionFrom`, `X x (1 / 2) (1 / 2) = x`, and `pathIntegralValue = V x (1 / 2)`. -/
theorem exists_pathIntegralValue_interior_wiener_witness :
    let Ω := MultiWienerSpace (Fin 2)
    let P0_xt : EuclideanSpace ℝ (Fin 2) → ℝ≥0 → Measure Ω :=
      fun _ _ ↦ multiWienerMeasure (Fin 2)
    let X_xt : EuclideanSpace ℝ (Fin 2) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
      fun x t r ω ↦ x + WithLp.toLp 2 (fun i : Fin 2 ↦
        multiWienerCoord i (max r t) ω - multiWienerCoord i t ω)
    let γ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let prob : LQOptimalControl 2 2 :=
      linearOUControl 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) γ
    let V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      linearOUValue (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) γ
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let t₀ : ℝ≥0 := 1 / 2
    (0 : ℝ≥0) < t₀ ∧ t₀ < 1 ∧ x₀ ≠ 0 ∧
    IsHJBSolution prob V ∧
    IsControlledDiffusionFrom prob t₀ (isFilteredIndepPreBrownian_multiWiener 2) 0 (X_xt x₀ t₀) ∧
    (X_xt x₀ t₀ t₀ =ᵐ[P0_xt x₀ t₀] fun _ ↦ x₀) ∧
    pathIntegralValue prob P0_xt X_xt x₀ t₀ = V x₀ (t₀ : ℝ) := by
  intro Ω P0_xt X_xt γ prob V x₀ t₀
  have ht0_pos : (0 : ℝ≥0) < t₀ := by norm_num [t₀]
  have ht0_lt1 : t₀ < 1 := by norm_num [t₀]
  have hx0_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x₀] at h0
  have hV : IsHJBSolution prob V := isHJBSolution_linearOUValue 0 1 γ
  have hX0 : IsControlledDiffusionFrom prob t₀
      (isFilteredIndepPreBrownian_multiWiener 2) 0 (X_xt x₀ t₀) :=
    isControlledDiffusionFrom_multiWiener_zero_shift
      (show prob.b = 0 by ext x r i; simp [prob, linearOUControl_b, diffusionAction_apply])
      (show prob.σ = fun _ ↦ 1 by ext r i j; simp [prob, linearOUControl_σ]) ht0_lt1.le x₀
  have hinit : X_xt x₀ t₀ t₀ =ᵐ[P0_xt x₀ t₀] fun _ ↦ x₀ := .of_forall fun ω ↦ by
    ext i; simp [X_xt]
  have hf_path : ∀ᵐ ω ∂(P0_xt x₀ t₀),
      IntegrableOn (fun τ ↦ prob.f (X_xt x₀ t₀ τ ω) (τ : ℝ)) (Set.Ioc t₀ 1) nnvolume :=
    .of_forall fun ω ↦ by simp [prob, linearOUControl_f]
  have hu_opt_bd : ∀ y, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V y τ‖ ^ 2 ≤ (1 : ℝ) := by
    intro y τ _
    rw [linearOU_optimalControl_eq]
    have hpsi : linearOUPsi (0 : Matrix (Fin 2) (Fin 2) ℝ) γ τ = γ := by
      simp only [linearOUPsi_apply]; ext i; simp [Matrix.one_apply]
    rw [hpsi]
    have hadj : diffusionAdjointAction (1 : Matrix (Fin 2) (Fin 2) ℝ) γ = γ := by
      ext i; simp [Matrix.one_apply]
    rw [hadj, norm_neg]; simp [γ]
  have hfk := pathIntegralValue_eq_of_isHJBSolution
    (ℱ_xt := fun _ _ ↦ multiWienerFiltration (Fin 2))
    (B0_xt := fun _ _ k ↦ multiWienerCoord k) x₀ ht0_lt1.le
    (isFilteredIndepPreBrownian_multiWiener 2) hX0 hinit hV hf_path hu_opt_bd
  exact ⟨ht0_pos, ht0_lt1, hx0_ne, hV, hX0, hinit, hfk⟩

end FeynmanKac

/-! ### Section 2: Proposition 3.1 & Appendix A Unbiased Recursive Equations -/

section ValueRecursion

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P0 P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B0 B_u : Fin m → ℝ≥0 → Ω → ℝ}

private lemma integrable_pathBoltzmannWeight_of_isHJBSolution {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t : ℝ≥0} (ht0t : t₀ ≤ t) (ht1 : t ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ : ℝ} (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P0) :
    Integrable (pathBoltzmannWeight prob X t) P0 := by
  have := hB0.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB0 0 X).mp hX0).2.1
  have h0_pred : ∀ k : Fin m, IsStronglyPredictable ℱ
      (fun τ ω ↦ ((0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
        (X τ ω) (τ : ℝ)) k) :=
    fun _ ↦ stronglyMeasurable_const
  have hκ_nn : 0 ≤ κ := (sq_nonneg _).trans (hu_opt_bd 0 0 ⟨le_rfl, zero_le_one⟩)
  have hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ -
        (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) x τ‖ ^ 2 ≤ κ := by
    intro x τ hτ; simpa using hu_opt_bd x τ hτ
  obtain ⟨_, hM_L2, _, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX0 hV ht1 le_rfl
    h0_pred hκ_nn hu_err hV_L2
  have h0_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P0
      (fun τ ω ↦ (Set.Ioc t 1).indicator (fun _ ↦
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
          (X τ ω) (τ : ℝ)) k) τ) :=
    (controlDiscrepancy_bdd_and_quadVar_le hX0 hV ht1 le_rfl h0_pred hκ_nn hu_err).2.2.1
  have hfac := offPolicyPathEstimator_eq_exp_mul_stochasticExp hX0 hV ht0t ht1 le_rfl h0_loc
    hf_path
  have hM_int : Integrable (offPolicyPathEstimator prob hB0 V 0 X t 1) P0 :=
    ((hM_L2 1).integrable one_le_two).congr hfac.symm
  exact hM_int.congr (offPolicyPathEstimator_zero_one_ae_eq prob hB0 hcB hV X ht1 hf_path)

/-- **Proposition 3.1 (`coleHopfTransform_eq_condExp_base_recursion`, `eq:key_recursive_value`)**:
along a post-`t₀` uncontrolled diffusion `IsControlledDiffusionFrom prob t₀ hB0 0 X`, for any
`t₀ ≤ t ≤ s ≤ 1`, if `prob.f` is jointly continuous, `V` is an HJB solution with `‖u*‖² ≤ κ`,
and `exp(-V(X_r, r)) ∈ L²(P0)` at `r ∈ {t, s}`, then
`exp(-V(X_t, t)) =ᵐ[P0] P0[exp(-V(X_s, s) - Ŵ(X_{[t, s]})) | ℱ t]`. -/
theorem coleHopfTransform_eq_condExp_base_recursion {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ : ℝ} (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hVt_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P0)
    (hVs_L2 : MemLp (fun ω ↦ Real.exp (-V (X s ω) (s : ℝ))) 2 P0) :
    (fun ω ↦ coleHopfTransform V (X t ω) (t : ℝ)) =ᵐ[P0]
      P0[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω) | ℱ t] := by
  have := hB0.isProbabilityMeasure
  have ht1 : t ≤ 1 := hts.trans hs1
  have ht0s : t₀ ≤ s := ht0t.trans hts
  have hf_s : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc s 1) nnvolume :=
    hf_path.mono fun _ hω ↦ hω.mono_set (Set.Ioc_subset_Ioc_left hts)
  have hFK_t := condExp_pathBoltzmannWeight_eq_of_isHJBSolution hX0 hV ht0t ht1 hf_path hu_opt_bd
    hVt_L2
  have hFK_s := condExp_pathBoltzmannWeight_eq_of_isHJBSolution hX0 hV ht0s hs1 hf_s hu_opt_bd
    hVs_L2
  have hZt_int : Integrable (pathBoltzmannWeight prob X t) P0 :=
    integrable_pathBoltzmannWeight_of_isHJBSolution hX0 hV ht0t ht1 hf_path hu_opt_bd hVt_L2
  have hZs_int : Integrable (pathBoltzmannWeight prob X s) P0 :=
    integrable_pathBoltzmannWeight_of_isHJBSolution hX0 hV ht0s hs1 hf_s hu_opt_bd hVs_L2
  have hseg_sm : StronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-segmentWork prob X t s ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_segmentWork_of_isControlledDiffusionFrom prob hX0 hf_cont).neg
  have hsplit : pathBoltzmannWeight prob X t =ᵐ[P0]
      fun ω ↦ pathBoltzmannWeight prob X s ω * Real.exp (-segmentWork prob X t s ω) :=
    hf_path.mono fun ω hω ↦ pathBoltzmannWeight_eq_mul_exp_neg_segmentWork prob X hts hs1 ω hω
  have hprod_int : Integrable (fun ω ↦
      pathBoltzmannWeight prob X s ω * Real.exp (-segmentWork prob X t s ω)) P0 :=
    hZt_int.congr hsplit
  have htower : P0[pathBoltzmannWeight prob X t | ℱ t] =ᵐ[P0]
      P0[P0[fun ω ↦ pathBoltzmannWeight prob X s ω *
        Real.exp (-segmentWork prob X t s ω) | ℱ s] | ℱ t] :=
    (condExp_congr_ae hsplit).trans (condExp_condExp_of_le (ℱ.mono hts) (ℱ.le s)).symm
  have hpull := condExp_mul_of_stronglyMeasurable_right hseg_sm hprod_int hZs_int
  have hinner : P0[fun ω ↦ pathBoltzmannWeight prob X s ω *
        Real.exp (-segmentWork prob X t s ω) | ℱ s] =ᵐ[P0]
      fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω) := by
    filter_upwards [hpull, hFK_s] with ω h1 h2
    change P0[pathBoltzmannWeight prob X s *
        (fun ω' ↦ Real.exp (-segmentWork prob X t s ω')) | ℱ s] ω = _
    rw [h1, Pi.mul_apply, h2, ← Real.exp_add]
    congr 1
  have houter := htower.trans (condExp_congr_ae hinner)
  filter_upwards [hFK_t, houter] with ω h1 h2
  rw [coleHopfTransform_apply, ← h1, h2]

/-- **Proposition 3.1 (`ℙ^0` Recursion) under Lower-Bounded `V`**: removes the `MemLp`
hypotheses whenever `V_inf ≤ V x (t : ℝ)` and `V_inf ≤ V x (s : ℝ)`. -/
theorem coleHopfTransform_eq_condExp_base_recursion_bddBelow {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB0 : IsFilteredIndepPreBrownian ℱ B0 P0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : IsControlledDiffusionFrom prob t₀ hB0 0 X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hVt_lb : ∀ x, V_inf ≤ V x (t : ℝ)) (hVs_lb : ∀ x, V_inf ≤ V x (s : ℝ)) :
    (fun ω ↦ coleHopfTransform V (X t ω) (t : ℝ)) =ᵐ[P0]
      P0[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω) | ℱ t] := by
  have := hB0.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hB0 0 X).mp hX0
  have mk_memLp (r : ℝ≥0) (hV_lb : ∀ x, V_inf ≤ V x (r : ℝ)) :
      MemLp (fun ω ↦ Real.exp (-V (X r ω) (r : ℝ))) 2 P0 := by
    have hsm : StronglyMeasurable (fun ω ↦ Real.exp (-V (X r ω) (r : ℝ))) :=
      ((Real.continuous_exp.comp (continuous_neg.comp
        (hV.isSpaceTimeC12.continuous.comp
          ((continuous_const (y := (r : ℝ))).prodMk continuous_id)))).comp_stronglyMeasurable
        (hX_iff.2.2.1.stronglyAdapted r)).mono (ℱ.le r)
    exact MemLp.of_bound hsm.aestronglyMeasurable (Real.exp (-V_inf)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact hV_lb (X r ω))
  exact coleHopfTransform_eq_condExp_base_recursion hX0 hV hf_cont ht0t hts hs1 hf_path hu_opt_bd
    (mk_memLp t hVt_lb) (mk_memLp s hVs_lb)

private lemma indicator_Ioc_locallyBrownianIntegrable {G : ℝ≥0 → Ω → ℝ}
    (hG : LocallyBrownianIntegrable ℱ P_u G) {t s : ℝ≥0} (hts : t ≤ s) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ G τ ω) τ) := by
  have heq : (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ G τ ω) τ) =
      (fun τ ω ↦ if τ ≤ s then G τ ω else 0) - (fun τ ω ↦ if τ ≤ t then G τ ω else 0) := by
    ext τ ω; dsimp only [Pi.sub_apply]
    by_cases h1 : τ ≤ t
    · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h1.not_gt h.1),
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd (h1.trans hts) h,
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ t) ↦ absurd h1 h, sub_self]
    · by_cases h2 : τ ≤ s
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t s from ⟨lt_of_not_ge h1, h2⟩),
          ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun (h : τ ≤ t) ↦ absurd h h1, sub_zero]
      · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h2 h.2),
          ite_eq_right_iff.mpr fun (h : τ ≤ s) ↦ absurd h h2,
          ite_eq_right_iff.mpr fun (h : τ ≤ t) ↦ absurd h h1, sub_self]
  rw [heq]; exact (hG.ite_le_const s).sub (hG.ite_le_const t)

/-- **Girsanov Conditional Change-of-Measure Identity (`appendix:unbiasedness_properties`,
`eq:functional_2`)**: under `P_u` and the Girsanov base measure
`Q = girsanovMeasure P_u (multiStochasticExpGen hBu (fun k τ ω ↦ -u(X_τ ω, τ)_k)) 1`, if
`u` is locally Brownian-integrable and `t ↦ Z (min t 1)` is a `(ℱ, P_u)`-martingale, then for
any `t₀ ≤ t ≤ s ≤ 1`, `Q[exp(-V(X_s, s) - Ŵ(X_{[t, s]})) | ℱ t]` agrees with
`P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t]` both `P_u`-a.e. and `Q`-a.e. -/
theorem condExp_base_recursion_eq_condExp_offPolicyPathEstimator
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hBu : IsFilteredIndepPreBrownian ℱ B_u P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hBu u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hZ_mart : Martingale (fun r ↦ multiStochasticExpGen hBu
      (fun k τ ω ↦ -u (X τ ω) (τ : ℝ) k) (min r 1)) ℱ P_u)
    (hY_int : Integrable (fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω))
      (girsanovMeasure P_u (multiStochasticExpGen hBu (fun k τ ω ↦ -u (X τ ω) (τ : ℝ) k)) 1))
    (hM_int : Integrable (offPolicyPathEstimator prob hBu V u X t s) P_u) :
    let H : Fin m → ℝ≥0 → Ω → ℝ := fun k τ ω ↦ -u (X τ ω) (τ : ℝ) k
    let Q := girsanovMeasure P_u (multiStochasticExpGen hBu H) 1
    Q[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω) | ℱ t] =ᵐ[P_u]
      P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t] ∧
    Q[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω) | ℱ t] =ᵐ[Q]
      P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t] := by
  intro H Q
  have := hBu.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hBu u X).mp hX
  let u_coord : Fin m → ℝ≥0 → Ω → ℝ := fun k τ ω ↦ u (X τ ω) (τ : ℝ) k
  let H_ind : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H k τ ω') τ
  let u_ind : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ u_coord k τ ω') τ
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω)
  have hH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (H k) := (hu_loc k).neg
  have hu_ind_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (u_ind k) :=
    indicator_Ioc_locallyBrownianIntegrable (hu_loc k) hts
  have hY_sm : StronglyMeasurable[ℱ s] Y := by
    have hV_sm : StronglyMeasurable[ℱ s] (fun ω ↦ V (X s ω) (s : ℝ)) :=
      (hV.isSpaceTimeC12.continuous.comp
        ((continuous_const (y := (s : ℝ))).prodMk continuous_id)).comp_stronglyMeasurable
        (hX_iff.2.2.1.stronglyAdapted s)
    have hW_sm : StronglyMeasurable[ℱ s] (segmentWork prob X t s) :=
      stronglyMeasurable_segmentWork_of_isControlledDiffusionFrom prob hX hf_cont
    exact Real.continuous_exp.comp_stronglyMeasurable (hV_sm.neg.sub hW_sm)
  have hneg_ind : H_ind = fun k τ ω' ↦ (-1 : ℝ) * u_ind k τ ω' := by
    ext k τ ω'; dsimp only [H_ind, u_ind, H, u_coord]
    by_cases hm : τ ∈ Set.Ioc t s <;> simp [hm]
  have hito_neg :=
    (hBu.multiLocalItoIntegral_const_mul_indist hX_iff.2.1 (-1) hu_ind_loc).ae_eq_eval s
  have hY_exp_ae :
      (fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hBu H_ind s ω -
        (1 / 2) * ∑ r : Fin m, ∫ τ in Set.Ioc t s, (H r τ ω) ^ 2 ∂nnvolume)) =ᵐ[P_u]
      offPolicyPathEstimator prob hBu V u X t s := by
    filter_upwards [hito_neg, ae_all_iff.mpr fun r ↦ (hH_loc r).ae_integrableOn_sq]
      with ω hito hsq
    have hito' : multiLocalItoIntegral hBu H_ind s ω = -multiLocalItoIntegral hBu u_ind s ω := by
      have hh : multiLocalItoIntegral hBu H_ind s ω =
          multiLocalItoIntegral hBu (fun k τ ω' ↦ (-1 : ℝ) * u_ind k τ ω') s ω := by
        rw [hneg_ind]
      rw [hh, hito]; ring
    have hnorm : ∑ r : Fin m, ∫ τ in Set.Ioc t s, (H r τ ω) ^ 2 ∂nnvolume =
        ∫ τ in Set.Ioc t s, ‖u (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
      have hint (r : Fin m) :
          IntegrableOn (fun τ : ℝ≥0 ↦ (H r τ ω) ^ 2) (Set.Ioc t s) nnvolume :=
        (hsq r s).mono_set (Set.Ioc_subset_Ioc_left bot_le)
      rw [← integral_finsetSum Finset.univ fun r _ ↦ hint r]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [H]; rw [Real.norm_eq_abs, sq_abs, neg_sq]
    rw [offPolicyPathEstimator_apply, girsanovActionFunctional_apply]
    dsimp only [Y]; rw [← Real.exp_add, hito', hnorm]
    congr 1; ring
  have hY_exp_int : Integrable (fun ω ↦ Y ω * Real.exp (multiLocalItoIntegral hBu H_ind s ω -
      (1 / 2) * ∑ r : Fin m, ∫ τ in Set.Ioc t s, (H r τ ω) ^ 2 ∂nnvolume)) P_u :=
    hM_int.congr hY_exp_ae.symm
  obtain ⟨hP_eq, hQ_eq⟩ := condExp_multiStochasticExpGen_girsanovMeasure_eq_indicator hBu
    hX_iff.2.1 hH_loc hZ_mart hts hs1 hY_sm.aestronglyMeasurable hY_int hY_exp_int
  have hce_congr := condExp_congr_ae (m := ℱ t) hY_exp_ae
  exact ⟨hP_eq.trans hce_congr, hQ_eq.trans ((girsanovMeasure_absolutelyContinuous P_u _ 1).ae_eq
    hce_congr)⟩

/-- **Proposition 3.1 (`coleHopfTransform_eq_condExp_offPolicy_recursion`, `eq:key_recursive_value`
& Appendix A)**: along a post-`t₀` controlled diffusion `IsControlledDiffusionFrom prob t₀ hBu u X`,
if `V` solves the HJB PDE (`IsHJBSolution prob V`), `t₀ ≤ t ≤ s ≤ 1`, `‖u* - u‖² ≤ κ` on `[0, 1]`,
and `exp(-V(X_t, t)) ∈ L²(P_u)`, then
`exp(-V(X_t, t)) =ᵐ[P_u] P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t]`. -/
theorem coleHopfTransform_eq_condExp_offPolicy_recursion {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hBu : IsFilteredIndepPreBrownian ℱ B_u P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hBu u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ : ℝ} (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hVt_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    (fun ω ↦ coleHopfTransform V (X t ω) (t : ℝ)) =ᵐ[P_u]
      P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t] := by
  have hκ_nn : 0 ≤ κ := (sq_nonneg _).trans (hu_err 0 0 ⟨le_rfl, zero_le_one⟩)
  have hce := condExp_offPolicyPathEstimator_eq hX hV ht0t hts hs1 hu_pred hf_path hκ_nn hu_err
    hVt_L2
  filter_upwards [hce] with ω hω
  rw [coleHopfTransform_apply, hω]

/-- **Proposition 3.1 (Girsanov Derivation of Off-Policy Recursion from Base Recursion)**:
derives `exp(-V(X_t, t)) =ᵐ[P_u] P_u[ℳ(X_{[t, s]}) | ℱ t]` directly from
`coleHopfTransform_eq_condExp_base_recursion` under the Girsanov base measure
`Q = girsanovMeasure P_u (multiStochasticExpGen hBu (fun k τ ω ↦ -u(X_τ ω, τ)_k)) 1` via
`condExp_base_recursion_eq_condExp_offPolicyPathEstimator`. -/
theorem coleHopfTransform_eq_condExp_offPolicy_via_base {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hBu : IsFilteredIndepPreBrownian ℱ B_u P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hBu u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    {K_u : ℝ} (hu_bdd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖u x τ‖ ≤ K_u)
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    {κ f_inf V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (hVs_lb : ∀ x, V_inf ≤ V x (s : ℝ)) (hVt_lb : ∀ x, V_inf ≤ V x (t : ℝ))
    (hM_int : Integrable (offPolicyPathEstimator prob hBu V u X t s) P_u)
    {hBQ : IsFilteredIndepPreBrownian ℱ
      (fun r ↦ girsanovDrift (B_u r) (fun τ ω ↦ -u (X τ ω) (τ : ℝ) r) 1)
      (girsanovMeasure P_u
        (multiStochasticExpGen hBu (fun k τ ω ↦ -u (X τ ω) (τ : ℝ) k)) 1)}
    (hX0 : IsControlledDiffusionFrom prob t₀ hBQ 0 X) :
    (fun ω ↦ coleHopfTransform V (X t ω) (t : ℝ)) =ᵐ[P_u]
      P_u[offPolicyPathEstimator prob hBu V u X t s | ℱ t] := by
  have := hBu.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hBu u X).mp hX
  let H : Fin m → ℝ≥0 → Ω → ℝ := fun k τ ω ↦ -u (X τ ω) (τ : ℝ) k
  have hH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (H k) := (hu_loc k).neg
  have hH_bdd : ∀ k : Fin m, ∀ τ ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω : Ω, |H k τ ω| ≤ K_u := by
    intro k τ hτ ω
    change |-(u (X τ ω) (τ : ℝ) k)| ≤ K_u
    rw [abs_neg]
    exact (PiLp.norm_apply_le (u (X τ ω) (τ : ℝ)) k).trans
      (hu_bdd (X τ ω) (τ : ℝ) ⟨τ.coe_nonneg, NNReal.coe_le_coe.mpr hτ.2⟩)
  obtain ⟨hQ_prob, hQP, hPQ, _, _⟩ :=
    hBu.isFilteredIndepPreBrownian_multiGirsanov_of_bdd_on_Ioc hX_iff.2.1 hH_loc hH_bdd
  have hZ_mart :=
    (hBu.martingale_multiStochasticExpGen_of_bdd_on_Ioc hX_iff.2.1 hH_loc 1 hH_bdd).2.2
  let Q := girsanovMeasure P_u (multiStochasticExpGen hBu H) 1
  have hbase_Q := coleHopfTransform_eq_condExp_base_recursion_bddBelow hX0 hV hf_cont ht0t hts hs1
    (hQP hf_path) hu_opt_bd hVt_lb hVs_lb
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) - segmentWork prob X t s ω)
  have hY_sm : StronglyMeasurable Y := by
    have hV_sm : StronglyMeasurable (fun ω ↦ V (X s ω) (s : ℝ)) :=
      ((hV.isSpaceTimeC12.continuous.comp
        ((continuous_const (y := (s : ℝ))).prodMk continuous_id)).comp_stronglyMeasurable
        (hX_iff.2.2.1.stronglyAdapted s)).mono (ℱ.le s)
    have hW_sm : StronglyMeasurable (segmentWork prob X t s) :=
      (stronglyMeasurable_segmentWork_of_isControlledDiffusionFrom prob hX hf_cont).mono (ℱ.le s)
    exact Real.continuous_exp.comp_stronglyMeasurable (hV_sm.neg.sub hW_sm)
  have hY_bd :
      ∀ᵐ ω ∂Q, ‖Y ω‖ ≤ Real.exp (-V_inf - f_inf * ((s : ℝ) - (t : ℝ))) := by
    filter_upwards [hQP hf_path] with ω hω
    dsimp only [Y]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hf_const : IntegrableOn (fun _ : ℝ≥0 ↦ f_inf) (Set.Ioc t s) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t s)) :=
        isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
      exact integrable_const f_inf
    have hval : ∫ _ in Set.Ioc t s, f_inf ∂nnvolume = f_inf * ((s : ℝ) - (t : ℝ)) := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hts (fun _ ↦ f_inf),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hseg : f_inf * ((s : ℝ) - (t : ℝ)) ≤ segmentWork prob X t s ω := by
      rw [← hval, segmentWork_apply]
      exact setIntegral_mono_on hf_const (hω.mono_set (Set.Ioc_subset_Ioc_right hs1))
        measurableSet_Ioc fun r hr ↦ hf_lb (X r ω) (r : ℝ)
          ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans hs1)⟩
    linarith [hVs_lb (X s ω)]
  have hY_int : Integrable Y Q := Integrable.of_bound hY_sm.aestronglyMeasurable _ hY_bd
  obtain ⟨hP_eq, _⟩ := condExp_base_recursion_eq_condExp_offPolicyPathEstimator hX hV hf_cont hts
    hs1 hu_loc hZ_mart hY_int hM_int
  exact (hPQ.ae_eq hbase_Q).trans hP_eq

end ValueRecursion

end Papers.arxiv_2608_10777
end
