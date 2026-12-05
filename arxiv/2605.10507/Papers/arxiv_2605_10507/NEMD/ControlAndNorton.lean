module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.NEMD.ErrorAndSynthetic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Static/Coupled Control Variates and Stochastic Norton Dynamics (§4.3–§4.4)

This module formalizes Sections 4.3–4.4 (`\label{sec:noneq_control_variates}`,
`\label{sec:NEMD_Norton}`, lines 1130–1248) of `arXiv:2605.10507`:

1. **Static and coupled control variates (§4.3)**: static CV estimator `nemdStaticCvEstimator`,
   zero-variance principle (`zvpControlVariate`, `variance_sub_zvpControlVariate_eq_zero`),
   stationary unbiasedness (`nemdStaticCvEstimator_unbiased_of_stationary`), coupled estimator
   `nemdCoupledEstimator`, synchronous coupling Grönwall contraction
   (`synchronousCoupling_sqNorm_le`), uniform-in-`η` variance bound
   (`nemdCoupledEstimator_variance_le`), and strong-convexity sufficiency
   (`strongConvexity_implies_globalContractivity`).
2. **Stochastic Norton dynamics (§4.4)**: oblique projection `nortonProj`, Lagrange multipliers
   `nortonDriftMultiplier` / `nortonDiffMultiplier`, generator annihilation
   `nortonGenerator_apply_constraint_eq_zero`, Itô constraint preservation
   (`norton_constraint_preserved`, `norton_linear_constraint_preserved`), trajectory average
   `nortonTrajectoryAvg`, martingale control-variate unbiasedness
   (`nortonLambdaProcess_expectation_eq`), and dual linear response `nortonLinearResponse`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2605_10507

/-! ### 4. Static and Coupling-Based Control Variates (§4.3) -/

section ControlVariates

/-- Static control-variate NEMD estimator `(η * t)⁻¹ ∫₀ᵗ (R(x_s) - φ(x_s)) ds`. -/
noncomputable def nemdStaticCvEstimator {d : ℕ} (R φ : (Fin d → ℝ) → ℝ) (η t : ℝ)
    (x : ℝ → Fin d → ℝ) : ℝ :=
  (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - φ (x s))

lemma nemdStaticCvEstimator_def {d : ℕ} (R φ : (Fin d → ℝ) → ℝ) (η t : ℝ) :
    nemdStaticCvEstimator R φ η t =
      fun x ↦ (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - φ (x s)) := rfl

@[simp, grind =]
lemma nemdStaticCvEstimator_apply {d : ℕ} (R φ : (Fin d → ℝ) → ℝ) (η t : ℝ)
    (x : ℝ → Fin d → ℝ) :
    nemdStaticCvEstimator R φ η t x = (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - φ (x s)) := rfl

/-- Zero-variance principle optimal control variate `φ_{ZVP,η}(x) = R(x) - ∫ R dπ_η`. -/
noncomputable def zvpControlVariate {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  R x - ∫ y, R y ∂π_η

lemma zvpControlVariate_def {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ) :
    zvpControlVariate π_η R = fun x ↦ R x - ∫ y, R y ∂π_η := rfl

@[simp, grind =]
lemma zvpControlVariate_apply {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    zvpControlVariate π_η R x = R x - ∫ y, R y ∂π_η := rfl

/-- **Zero-variance principle**: `Var_{π_η}(R - φ_{ZVP,η}) = 0`. -/
theorem variance_sub_zvpControlVariate_eq_zero {d : ℕ} (π_η : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π_η] (R : (Fin d → ℝ) → ℝ) :
    variance (fun x ↦ R x - zvpControlVariate π_η R x) π_η = 0 ∧
      (∫ x, (R x - zvpControlVariate π_η R x) ^ 2 ∂π_η) -
        (∫ x, (R x - zvpControlVariate π_η R x) ∂π_η) ^ 2 = 0 := by
  have hconst : (fun x ↦ R x - zvpControlVariate π_η R x) = fun _ ↦ ∫ y, R y ∂π_η := by
    ext x; rw [zvpControlVariate_apply]; ring
  rw [hconst, variance_eq_integral aemeasurable_const]
  simp [integral_const, probReal_univ]

/-- Poisson equation identification `-L_η R_η = zvpControlVariate π_η R`. -/
theorem zvpControlVariate_eq_neg_generator {d : ℕ} (π_η : Measure (Fin d → ℝ))
    (L_η : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) {R R_η : (Fin d → ℝ) → ℝ}
    (hpoisson : ∀ x, -L_η R_η x = R x - ∫ y, R y ∂π_η) :
    (fun x ↦ -L_η R_η x) = zvpControlVariate π_η R := funext hpoisson

/-- Stationary unbiasedness of `nemdStaticCvEstimator` for `π_η`-mean-zero control variates. -/
theorem nemdStaticCvEstimator_unbiased_of_stationary {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π_η : Measure (Fin d → ℝ)}
    {x : ℝ → Ω → Fin d → ℝ} {R φ : (Fin d → ℝ) → ℝ} {η t : ℝ} (ht : 0 ≤ t)
    (hxR : Integrable (Function.uncurry fun s ω ↦ R (x s ω))
      ((volume.restrict (Set.Ioc 0 t)).prod P))
    (hxφ : Integrable (Function.uncurry fun s ω ↦ φ (x s ω))
      ((volume.restrict (Set.Ioc 0 t)).prod P))
    (hmean_φ : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∫ ω, φ (x s ω) ∂P = ∫ y, φ y ∂π_η)
    (hzero : ∫ y, φ y ∂π_η = 0) :
    ∫ ω, nemdStaticCvEstimator R φ η t (fun s ↦ x s ω) ∂P =
      ∫ ω, nemdEstimator R η t (fun s ↦ x s ω) ∂P := by
  have heq_sub : (fun ω ↦ nemdStaticCvEstimator R φ η t (fun s ↦ x s ω)) =ᵐ[P]
      fun ω ↦ nemdEstimator R η t (fun s ↦ x s ω) - (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, φ (x s ω) := by
    filter_upwards [hxR.prod_left_ae, hxφ.prod_left_ae] with ω hR hφ
    rw [nemdStaticCvEstimator_apply, nemdEstimator_apply,
      intervalIntegral.integral_sub (f := fun s ↦ R (x s ω)) (g := fun s ↦ φ (x s ω))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hR)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hφ), mul_sub]
  have hφ_omega : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, φ (x s ω)) P := by
    simp_rw [intervalIntegral.integral_of_le ht]; exact hxφ.integral_prod_right
  have hR_omega : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, R (x s ω)) P := by
    simp_rw [intervalIntegral.integral_of_le ht]; exact hxR.integral_prod_right
  have hφ_int0 : ∫ ω, ((η * t)⁻¹ * ∫ s in (0 : ℝ)..t, φ (x s ω)) ∂P = 0 := by
    rw [integral_const_mul (μ := P)]; simp_rw [intervalIntegral.integral_of_le ht]
    have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, φ (x s ω)) ∂P =
        ∫ s in Set.Ioc 0 t, (∫ ω, φ (x s ω) ∂P) :=
      (integral_prod_symm _ hxφ).symm.trans (integral_prod _ hxφ)
    rw [hfub]
    have hzero_s : ∫ s in Set.Ioc 0 t, (∫ ω, φ (x s ω) ∂P) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hmean_φ s hs, hzero]
    rw [hzero_s, mul_zero]
  rw [integral_congr_ae heq_sub,
    integral_sub (f := fun ω ↦ nemdEstimator R η t (fun s ↦ x s ω))
      (g := fun ω ↦ (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, φ (x s ω))
      (by simpa only [nemdEstimator_apply] using hR_omega.const_mul (η * t)⁻¹)
      (hφ_omega.const_mul _),
    hφ_int0, sub_zero]

/-- Coupled NEMD estimator `(η * t)⁻¹ ∫₀ᵗ (R(x_s^η) - R(y_s^0)) ds`. -/
noncomputable def nemdCoupledEstimator {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ)
    (x y : ℝ → Fin d → ℝ) : ℝ :=
  (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - R (y s))

lemma nemdCoupledEstimator_def {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ) :
    nemdCoupledEstimator R η t =
      fun x y ↦ (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - R (y s)) := rfl

@[simp, grind =]
lemma nemdCoupledEstimator_apply {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ)
    (x y : ℝ → Fin d → ℝ) :
    nemdCoupledEstimator R η t x y = (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, (R (x s) - R (y s)) := rfl

/-- **Synchronous coupling Grönwall contraction**: under `m`-strong contractivity of `b_0` and
uniform forcing bound `‖b_η - b_0‖₂ ≤ C |η|`,
`‖x(t) - y(t)‖² ≤ e^{-m t} ‖x(0) - y(0)‖² + (C² η² / m²) (1 - e^{-m t})`. -/
theorem synchronousCoupling_sqNorm_le {d : ℕ} {b_η b_0 : (Fin d → ℝ) → Fin d → ℝ}
    {x y : ℝ → Fin d → ℝ} {m C η : ℝ} (hm : 0 < m)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ x r - y r) (b_η (x s) - b_0 (y s)) (Set.Ici 0) s)
    (hcontr : ∀ u v : Fin d → ℝ, dotProduct (u - v) (b_0 u - b_0 v) ≤ -m * nemdSqNorm (u - v))
    (hforce : ∀ u : Fin d → ℝ, nemdSqNorm (b_η u - b_0 u) ≤ (C * |η|) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    nemdSqNorm (x t - y t) ≤
      Real.exp (-m * t) * nemdSqNorm (x 0 - y 0) +
        (C ^ 2 * η ^ 2 / m ^ 2) * (1 - Real.exp (-m * t)) := by
  let a : ℝ := C ^ 2 * η ^ 2 / m ^ 2
  let g : ℝ → ℝ := fun r ↦ nemdSqNorm (x r - y r) - a
  let g' : ℝ → ℝ := fun r ↦ 2 * dotProduct (x r - y r) (b_η (x r) - b_0 (y r))
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.pow
      (fun s hs ↦ (continuous_apply i).continuousAt.comp_continuousWithinAt
        (hderiv s hs).continuousWithinAt) 2).sub continuousOn_const
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' s) (Set.Ici 0) s := fun s hs ↦ by
    have hcoord (i : Fin d) :
        HasDerivWithinAt (fun r ↦ (x r i - y r i) ^ 2)
          (2 * (x s i - y s i) * (b_η (x s) i - b_0 (y s) i)) (Set.Ici 0) s := by
      have hi : HasDerivWithinAt (fun r ↦ x r i - y r i) (b_η (x s) i - b_0 (y s) i)
          (Set.Ici 0) s :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
          |>.comp_hasDerivWithinAt s (hderiv s hs)
      convert hi.fun_pow 2 using 1; norm_num
    have hsum := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i).sub_const a
    dsimp only [g]; simp_rw [nemdSqNorm_apply, Pi.sub_apply]
    convert hsum using 1
    simp only [g', dotProduct, Finset.mul_sum, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg_ineq : ∀ s ∈ Set.Ici (0 : ℝ), g' s ≤ -m * g s := fun s _ ↦ by
    have hsplit : b_η (x s) - b_0 (y s) = (b_0 (x s) - b_0 (y s)) + (b_η (x s) - b_0 (x s)) := by
      ext i; simp
    have h1 := hcontr (x s) (y s)
    have h2 := dotProduct_le_mul_sqNorm hm (x s - y s) (b_η (x s) - b_0 (x s))
    have h3 : nemdSqNorm (b_η (x s) - b_0 (x s)) ≤ C ^ 2 * η ^ 2 := by
      simpa only [mul_pow, sq_abs] using hforce (x s)
    dsimp only [g', g, a]; rw [hsplit, dotProduct_add, mul_add]
    have hm_ne : m ≠ 0 := hm.ne'
    have hinv : m⁻¹ * (C ^ 2 * η ^ 2) = m * (C ^ 2 * η ^ 2 / m ^ 2) := by field_simp
    have h2' : 2 * dotProduct (x s - y s) (b_η (x s) - b_0 (x s)) ≤
        m * nemdSqNorm (x s - y s) + m⁻¹ * (C ^ 2 * η ^ 2) :=
      h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm.le)))
    nlinarith
  have hgron : g t ≤ g 0 * Real.exp (-m * t) := by
    have h := le_gronwallBound_of_liminf_deriv_right_le (f := g) (f' := g') (δ := g 0) (K := -m)
      (ε := 0) (a := 0) (b := t) (hg_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs r hr ↦ ((hg_deriv s (Set.Ico_subset_Ici_self hs)).mono
        (Set.Ici_subset_Ici.mpr hs.1)).liminf_right_slope_le hr)
      le_rfl (fun s hs ↦ by linarith [hg_ineq s (Set.Ico_subset_Ici_self hs)]) t ⟨ht, le_rfl⟩
    simpa only [gronwallBound_ε0, sub_zero, neg_mul] using h
  dsimp only [g, a] at hgron; linarith

/-- **Synchronous coupling `IsMultiItoProcess` bridge**: when `x^η` and `y^0` are
`IsMultiItoProcess` with identical state-independent diffusion `σ₀`, identical Brownian terms cancel
a.s. and yield the synchronous Grönwall exponential contraction simultaneously for all `t ≥ 0`. -/
theorem synchronousCoupling_isMultiItoProcess_diff {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X Y : ℝ≥0 → Ω → Fin d → ℝ} {b_η b_0 : (Fin d → ℝ) → Fin d → ℝ}
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) {C_m C_f η : ℝ} (hm : 0 < C_m)
    (hbη_cont : Continuous b_η) (hb0_cont : Continuous b_0)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hX_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW
      (fun s ω ↦ X s ω i) (fun ω ↦ X 0 ω i) (fun s ω ↦ b_η (X s ω) i) (fun k _ _ ↦ σ₀ i k))
    (hY_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW
      (fun s ω ↦ Y s ω i) (fun ω ↦ Y 0 ω i) (fun s ω ↦ b_0 (Y s ω) i) (fun k _ _ ↦ σ₀ i k))
    (hcontr : ∀ u v : Fin d → ℝ,
      dotProduct (u - v) (b_0 u - b_0 v) ≤ -C_m * nemdSqNorm (u - v))
    (hforce : ∀ u : Fin d → ℝ, nemdSqNorm (b_η u - b_0 u) ≤ (C_f * |η|) ^ 2) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      nemdSqNorm (X t.toNNReal ω - Y t.toNNReal ω) ≤
        Real.exp (-C_m * t) * nemdSqNorm (X 0 ω - Y 0 ω) +
          (C_f ^ 2 * η ^ 2 / C_m ^ 2) * (1 - Real.exp (-C_m * t)) := by
  have hae_rat : ∀ q : ℚ, 0 ≤ q → ∀ i : Fin d, ∀ᵐ ω ∂P,
      X (Real.toNNReal q) ω i - Y (Real.toNNReal q) ω i = (X 0 ω i - Y 0 ω i) +
        ∫ s in Set.Ioc 0 (Real.toNNReal q), (b_η (X s ω) i - b_0 (Y s ω) i) ∂nnvolume := by
    intro q _ i
    have hX_d := ((hX_ito i).brownianIntegrable_drift.memLp_timeMeasure
      (Real.toNNReal q)).integrable one_le_two |>.prod_left_ae
    have hY_d := ((hY_ito i).brownianIntegrable_drift.memLp_timeMeasure
      (Real.toNNReal q)).integrable one_le_two |>.prod_left_ae
    filter_upwards [(hX_ito i).ae_eq (Real.toNNReal q), (hY_ito i).ae_eq (Real.toNNReal q),
      hX_d, hY_d] with ω hX hY hXd hYd
    have hsub : (∫ s in Set.Ioc 0 (Real.toNNReal q), (b_η (X s ω) i - b_0 (Y s ω) i) ∂nnvolume) =
        (∫ s in Set.Ioc 0 (Real.toNNReal q), b_η (X s ω) i ∂nnvolume) -
          (∫ s in Set.Ioc 0 (Real.toNNReal q), b_0 (Y s ω) i ∂nnvolume) := by
      rw [← timeMeasure_eq_nnvolume_restrict]; exact integral_sub hXd hYd
    rw [hX, hY, hsub]; ring
  have hrat_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q → ∀ i : Fin d,
      X (Real.toNNReal q) ω i - Y (Real.toNNReal q) ω i = (X 0 ω i - Y 0 ω i) +
        ∫ s in Set.Ioc 0 (Real.toNNReal q), (b_η (X s ω) i - b_0 (Y s ω) i) ∂nnvolume := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ q
    · exact (ae_all_iff.mpr fun i ↦ hae_rat q hq i).mono fun ω hω _ ↦ hω
    · exact .of_forall fun _ hq' ↦ absurd hq' hq
  filter_upwards [hX_cont, hY_cont, hrat_all] with ω hXc hYc hrat
  have hcont_diff : Continuous (fun r : ℝ ↦ b_η (X r.toNNReal ω) - b_0 (Y r.toNNReal ω)) :=
    (hbη_cont.comp (hXc.comp continuous_real_toNNReal)).sub
      (hb0_cont.comp (hYc.comp continuous_real_toNNReal))
  have hint_eq (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
      X t.toNNReal ω i - Y t.toNNReal ω i = (X 0 ω i - Y 0 ω i) +
        ∫ s in (0 : ℝ)..t, (b_η (X s.toNNReal ω) i - b_0 (Y s.toNNReal ω) i) := by
    let LHS : ℝ → ℝ := fun r ↦ X r.toNNReal ω i - Y r.toNNReal ω i
    let RHS : ℝ → ℝ := fun r ↦ (X 0 ω i - Y 0 ω i) +
      ∫ s in (0 : ℝ)..r, (b_η (X s.toNNReal ω) i - b_0 (Y s.toNNReal ω) i)
    have hL_cont : Continuous LHS :=
      ((continuous_apply i).comp (hXc.comp continuous_real_toNNReal)).sub
        ((continuous_apply i).comp (hYc.comp continuous_real_toNNReal))
    have hR_cont : Continuous RHS := continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ ((continuous_apply i).comp hcont_diff).intervalIntegrable a b) 0)
    have hagree (q : ℚ) (hq : 0 ≤ q) : LHS q = RHS q := by
      dsimp only [LHS, RHS]
      rw [hrat q hq i, integral_Ioc_nnvolume_eq_intervalIntegral (Rat.cast_nonneg.mpr hq)]
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((hL_cont.sub hR_cont).continuousAt (x := t))
      (|LHS t - RHS t| / 2) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast (ht.trans hq1.le)
    have hlt := hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply, sub_eq_zero.mpr (hagree q hq_nn),
      zero_sub, abs_neg] at hlt
    linarith [abs_nonneg (LHS t - RHS t)]
  have hderiv (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt (fun r ↦ X r.toNNReal ω - Y r.toNNReal ω)
        (b_η (X s.toNNReal ω) - b_0 (Y s.toNNReal ω)) (Set.Ici 0) s := by
    rw [hasDerivWithinAt_pi]; intro i
    have hi_fun : (fun r ↦ X r.toNNReal ω i - Y r.toNNReal ω i) =ᶠ[𝓝[Set.Ici 0] s]
        fun r ↦ (X 0 ω i - Y 0 ω i) +
          ∫ u in (0 : ℝ)..r, (b_η (X u.toNNReal ω) i - b_0 (Y u.toNNReal ω) i) := by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact hint_eq r hr i
    have hftc := (((continuous_apply i).comp hcont_diff).integral_hasStrictDerivAt 0 s).hasDerivAt
      |>.const_add (X 0 ω i - Y 0 ω i)
    exact hftc.hasDerivWithinAt.congr_of_eventuallyEq hi_fun (hint_eq s hs i)
  intro t ht
  simpa only [Real.toNNReal_zero] using synchronousCoupling_sqNorm_le hm hderiv hcontr hforce ht

/-- **`O(1)`-in-`η` uniform pathwise and variance bound for synchronous coupling**. -/
theorem nemdCoupledEstimator_variance_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : (Fin d → ℝ) → ℝ}
    {x y : Ω → ℝ → Fin d → ℝ} {η t m C L_R : ℝ}
    (hη : η ≠ 0) (ht : 0 < t) (hm : 0 < m) (hC : 0 ≤ C) (hLR : 0 ≤ L_R)
    (hLip : ∀ u v : Fin d → ℝ, |R u - R v| ^ 2 ≤ L_R ^ 2 * nemdSqNorm (u - v))
    (hmeas : AEStronglyMeasurable (fun ω ↦ nemdCoupledEstimator R η t (x ω) (y ω)) P)
    (hbd_ae : ∀ᵐ ω ∂P, (∀ s ∈ Set.Icc (0 : ℝ) t,
      nemdSqNorm (x ω s - y ω s) ≤ (C ^ 2 * η ^ 2 / m ^ 2) * (1 - Real.exp (-m * s))) ∧
      IntervalIntegrable (fun s ↦ R (x ω s) - R (y ω s)) volume 0 t) :
    (∀ᵐ ω ∂P, |nemdCoupledEstimator R η t (x ω) (y ω)| ≤ L_R * C / m) ∧
      variance (fun ω ↦ nemdCoupledEstimator R η t (x ω) (y ω)) P ≤ (L_R * C / m) ^ 2 := by
  have hpt : ∀ᵐ ω ∂P, |nemdCoupledEstimator R η t (x ω) (y ω)| ≤ L_R * C / m := by
    filter_upwards [hbd_ae] with ω ⟨hsq, _⟩
    rw [nemdCoupledEstimator_apply, abs_mul, abs_inv, abs_mul, abs_of_pos ht]
    have hconst_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
        ‖R (x ω s) - R (y ω s)‖ ≤ L_R * C * |η| / m := by
      have hexp : 1 - Real.exp (-m * s) ≤ 1 := by linarith [Real.exp_pos (-m * s)]
      have hsq_s : nemdSqNorm (x ω s - y ω s) ≤ (C * |η| / m) ^ 2 :=
        (hsq s hs).trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
          (by rw [mul_one, div_pow, mul_pow, sq_abs]))
      have hRsq : |R (x ω s) - R (y ω s)| ^ 2 ≤ (L_R * C * |η| / m) ^ 2 :=
        (hLip _ _).trans ((mul_le_mul_of_nonneg_left hsq_s (sq_nonneg L_R)).trans_eq (by ring))
      rw [Real.norm_eq_abs]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hRsq
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := L_R * C * |η| / m) fun s hs ↦
      hconst_bound s (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le ht.le] at hs))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht] at hnorm
    calc (|η| * t)⁻¹ * |∫ s in (0 : ℝ)..t, (R (x ω s) - R (y ω s))|
        ≤ (|η| * t)⁻¹ * ((L_R * C * |η| / m) * t) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = L_R * C / m := by field_simp [abs_ne_zero.mpr hη, ht.ne', hm.ne']
  have hmem : MemLp (fun ω ↦ nemdCoupledEstimator R η t (x ω) (y ω)) 2 P :=
    MemLp.of_bound hmeas (L_R * C / m)
      (hpt.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hvar_le : variance (fun ω ↦ nemdCoupledEstimator R η t (x ω) (y ω)) P ≤
      ∫ ω, (nemdCoupledEstimator R η t (x ω) (y ω)) ^ 2 ∂P := by
    rw [variance_eq_sub hmem]
    dsimp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω, nemdCoupledEstimator R η t (x ω) (y ω) ∂P)]
  have hint_le : ∫ ω, (nemdCoupledEstimator R η t (x ω) (y ω)) ^ 2 ∂P ≤ (L_R * C / m) ^ 2 := by
    calc ∫ ω, (nemdCoupledEstimator R η t (x ω) (y ω)) ^ 2 ∂P
        ≤ ∫ _ω, (L_R * C / m) ^ 2 ∂P := integral_mono_ae hmem.integrable_sq (integrable_const _)
          (hpt.mono fun ω hω ↦ by
            dsimp only
            rw [← sq_abs (nemdCoupledEstimator R η t (x ω) (y ω))]
            exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      _ = (L_R * C / m) ^ 2 := by simp [integral_const, probReal_univ]
  exact ⟨hpt, hvar_le.trans hint_le⟩

/-- **Strong convexity implies global contractivity (L1184)**. -/
theorem strongConvexity_implies_globalContractivity {d : ℕ}
    {gradV F : (Fin d → ℝ) → Fin d → ℝ} {m C : ℝ}
    (hconv : ∀ u v : Fin d → ℝ, m * nemdSqNorm (u - v) ≤ dotProduct (u - v) (gradV u - gradV v))
    (hF : ∀ u : Fin d → ℝ, nemdSqNorm (F u) ≤ C ^ 2) (η : ℝ) :
    (∀ u v : Fin d → ℝ,
      dotProduct (u - v) ((-gradV u) - (-gradV v)) ≤ -m * nemdSqNorm (u - v)) ∧
      (∀ u : Fin d → ℝ,
        nemdSqNorm ((-gradV u - η • F u) - (-gradV u)) ≤ (C * |η|) ^ 2) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hrew : (-gradV u) - (-gradV v) = -(gradV u - gradV v) := by ext i; simp; ring
    rw [hrew, dotProduct_neg]; linarith [hconv u v]
  · have hrew : (-gradV u - η • F u) - (-gradV u) = -(η • F u) := by ext i; simp; ring
    have hsq : ∑ k : Fin d, ((-(η • F u)) k) ^ 2 = η ^ 2 * nemdSqNorm (F u) := by
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, nemdSqNorm_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, nemdSqNorm_apply, hsq, mul_pow, sq_abs]
    calc η ^ 2 * nemdSqNorm (F u) ≤ η ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left (hF u) (sq_nonneg η)
      _ = C ^ 2 * η ^ 2 := by ring

end ControlVariates

/-! ### 5. Stochastic Norton Dynamics and Dual Linear Response (§4.4) -/

section NortonDynamics

/-- Oblique projection matrix `P̄_{F, ∇R} = Id - (F ⬝ᵥ ∇R)⁻¹ F (∇R)ᵀ`. -/
noncomputable def nortonProj {d : ℕ} (F gradR : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (dotProduct F gradR)⁻¹ • Matrix.of (fun i j ↦ F i * gradR j)

lemma nortonProj_def {d : ℕ} (F gradR : Fin d → ℝ) :
    nortonProj F gradR = 1 - (dotProduct F gradR)⁻¹ • Matrix.of (fun i j ↦ F i * gradR j) := rfl

@[simp, grind =]
lemma nortonProj_apply {d : ℕ} (F gradR : Fin d → ℝ) (i j : Fin d) :
    nortonProj F gradR i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - (dotProduct F gradR)⁻¹ * (F i * gradR j) := rfl

/-- Annihilation of `F` on the right: `P̄_{F, ∇R} F = 0` whenever `F ⬝ᵥ ∇R ≠ 0`. -/
theorem nortonProj_mulVec_left {d : ℕ} {F gradR : Fin d → ℝ} (h : dotProduct F gradR ≠ 0) :
    (nortonProj F gradR).mulVec F = 0 := by
  ext i
  dsimp only [Matrix.mulVec]
  rw [dotProduct]
  simp only [nortonProj_apply, Matrix.one_apply, Pi.zero_apply]
  have h1 : (∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) -
      (dotProduct F gradR)⁻¹ * (F i * gradR j)) * F j) =
      F i - (dotProduct F gradR)⁻¹ * F i * ∑ j : Fin d, gradR j * F j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : (∑ j : Fin d, gradR j * F j) = dotProduct F gradR :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, hdot]; field_simp; ring

/-- Annihilation of `∇R` under transpose: `P̄_{F, ∇R}ᵀ ∇R = 0`. -/
theorem nortonProj_transpose_mulVec_right {d : ℕ} {F gradR : Fin d → ℝ}
    (h : dotProduct F gradR ≠ 0) :
    (nortonProj F gradR)ᵀ.mulVec gradR = 0 := by
  ext j
  dsimp only [Matrix.mulVec]
  rw [dotProduct]
  simp only [Matrix.transpose_apply, nortonProj_apply, Matrix.one_apply, Pi.zero_apply]
  have h1 : (∑ i : Fin d, ((if i = j then (1 : ℝ) else 0) -
      (dotProduct F gradR)⁻¹ * (F i * gradR j)) * gradR i) =
      gradR j - (dotProduct F gradR)⁻¹ * gradR j * ∑ i : Fin d, F i * gradR i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot : (∑ i : Fin d, F i * gradR i) = dotProduct F gradR := rfl
  rw [h1, hdot]; field_simp; ring

/-- Fixity on `ker(∇Rᵀ)`: if `∇R ⬝ᵥ v = 0`, then `P̄_{F, ∇R} v = v`. -/
theorem nortonProj_mulVec_of_dotProduct_eq_zero {d : ℕ} (F gradR v : Fin d → ℝ)
    (hv : dotProduct gradR v = 0) :
    (nortonProj F gradR).mulVec v = v := by
  ext i
  dsimp only [Matrix.mulVec]
  rw [dotProduct]
  simp only [nortonProj_apply, Matrix.one_apply]
  have h1 : (∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) -
      (dotProduct F gradR)⁻¹ * (F i * gradR j)) * v j) =
      v i - (dotProduct F gradR)⁻¹ * F i * ∑ j : Fin d, gradR j * v j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, show (∑ j : Fin d, gradR j * v j) = 0 from hv, mul_zero, sub_zero]

/-- Idempotence of the oblique projection: `P̄_{F, ∇R}^2 = P̄_{F, ∇R}`. -/
theorem nortonProj_mul_self {d : ℕ} {F gradR : Fin d → ℝ} (h : dotProduct F gradR ≠ 0) :
    nortonProj F gradR * nortonProj F gradR = nortonProj F gradR := by
  ext i k; simp only [Matrix.mul_apply, nortonProj_apply, Matrix.one_apply]
  have hsplit : (∑ j : Fin d,
      ((if i = j then (1 : ℝ) else 0) - (dotProduct F gradR)⁻¹ * (F i * gradR j)) *
      ((if j = k then (1 : ℝ) else 0) - (dotProduct F gradR)⁻¹ * (F j * gradR k))) =
      (if i = k then (1 : ℝ) else 0) -
        (dotProduct F gradR)⁻¹ * (F i * gradR k) -
        (dotProduct F gradR)⁻¹ * (F i * gradR k) +
        (dotProduct F gradR)⁻¹ * (dotProduct F gradR)⁻¹ * (F i * gradR k) *
          ∑ j : Fin d, gradR j * F j := by
    have hterm (j : Fin d) :
        ((if i = j then (1 : ℝ) else 0) - (dotProduct F gradR)⁻¹ * (F i * gradR j)) *
        ((if j = k then (1 : ℝ) else 0) - (dotProduct F gradR)⁻¹ * (F j * gradR k)) =
        (if i = j then (if j = k then (1 : ℝ) else 0) else 0) -
          (if i = j then (dotProduct F gradR)⁻¹ * (F j * gradR k) else 0) -
          (if j = k then (dotProduct F gradR)⁻¹ * (F i * gradR j) else 0) +
          (dotProduct F gradR)⁻¹ * (dotProduct F gradR)⁻¹ * (F i * gradR k) *
            (gradR j * F j) := by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have hdot : (∑ j : Fin d, gradR j * F j) = dotProduct F gradR :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsplit, hdot]; field_simp; ring

/-- Norton Lagrange drift multiplier
`λ(x) = -(F(x) ⬝ᵥ ∇R(x))⁻¹ (b(x) ⬝ᵥ ∇R(x) + ½ Tr(σ(x)ᵀ P̄ᵀ (∇²R(x)) P̄ σ(x)))`. -/
noncomputable def nortonDriftMultiplier {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  let P := nortonProj (F x) (nemdGrad R x);
  -(dotProduct (F x) (nemdGrad R x))⁻¹ *
    (dotProduct (b x) (nemdGrad R x) +
      (1 / 2 : ℝ) * Matrix.trace ((σ x)ᵀ * (P)ᵀ * nemdHessian R x * P * σ x))

lemma nortonDriftMultiplier_def {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) :
    nortonDriftMultiplier b σ F R = fun x ↦
      let P := nortonProj (F x) (nemdGrad R x);
      -(dotProduct (F x) (nemdGrad R x))⁻¹ *
        (dotProduct (b x) (nemdGrad R x) +
          (1 / 2 : ℝ) * Matrix.trace ((σ x)ᵀ * (P)ᵀ * nemdHessian R x * P * σ x)) := rfl

@[simp, grind =]
lemma nortonDriftMultiplier_apply {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    nortonDriftMultiplier b σ F R x =
      -(dotProduct (F x) (nemdGrad R x))⁻¹ *
        (dotProduct (b x) (nemdGrad R x) +
          (1 / 2 : ℝ) * Matrix.trace ((σ x)ᵀ * (nortonProj (F x) (nemdGrad R x))ᵀ *
            nemdHessian R x * nortonProj (F x) (nemdGrad R x) * σ x)) := rfl

/-- Norton martingale Lagrange multiplier `λ̃(x) = -(F(x) ⬝ᵥ ∇R(x))⁻¹ (σ(x)ᵀ ∇R(x))`. -/
noncomputable def nortonDiffMultiplier {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin m → ℝ :=
  -(dotProduct (F x) (nemdGrad R x))⁻¹ • ((σ x)ᵀ.mulVec (nemdGrad R x))

lemma nortonDiffMultiplier_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) :
    nortonDiffMultiplier σ F R = fun x ↦
      -(dotProduct (F x) (nemdGrad R x))⁻¹ • ((σ x)ᵀ.mulVec (nemdGrad R x)) := rfl

@[simp, grind =]
lemma nortonDiffMultiplier_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (k : Fin m) :
    nortonDiffMultiplier σ F R x k =
      -(dotProduct (F x) (nemdGrad R x))⁻¹ * ((σ x)ᵀ.mulVec (nemdGrad R x) k) := rfl

/-- Effective drift `b_norton(x) = b(x) + λ(x) F(x)` of stochastic Norton dynamics. -/
noncomputable def nortonEffDrift {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  b x + nortonDriftMultiplier b σ F R x • F x

lemma nortonEffDrift_def {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) :
    nortonEffDrift b σ F R = fun x ↦ b x + nortonDriftMultiplier b σ F R x • F x := rfl

@[simp, grind =]
lemma nortonEffDrift_apply {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    nortonEffDrift b σ F R x i = b x i + nortonDriftMultiplier b σ F R x * F x i := rfl

/-- Effective diffusion matrix `σ_norton(x) = σ(x) + F(x) λ̃(x)` of stochastic Norton dynamics. -/
noncomputable def nortonEffSigma {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  σ x + Matrix.of (fun i k ↦ F x i * nortonDiffMultiplier σ F R x k)

lemma nortonEffSigma_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) :
    nortonEffSigma σ F R = fun x ↦
      σ x + Matrix.of (fun i k ↦ F x i * nortonDiffMultiplier σ F R x k) := rfl

@[simp, grind =]
lemma nortonEffSigma_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) (k : Fin m) :
    nortonEffSigma σ F R x i k = σ x i k + F x i * nortonDiffMultiplier σ F R x k := rfl

/-- `σ_norton(x) = P̄_{F, ∇R}(x) σ(x)`. -/
theorem nortonEffSigma_eq_proj_mul {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    nortonEffSigma σ F R x = nortonProj (F x) (nemdGrad R x) * σ x := by
  ext i k
  simp only [nortonEffSigma_apply, nortonDiffMultiplier_apply, Matrix.mul_apply,
    nortonProj_apply, Matrix.one_apply]
  have h1 : (∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) -
      (dotProduct (F x) (nemdGrad R x))⁻¹ * (F x i * nemdGrad R x j)) * σ x j k) =
      σ x i k - (dotProduct (F x) (nemdGrad R x))⁻¹ * F x i *
        ∑ j : Fin d, nemdGrad R x j * σ x j k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    refine congrArg (σ x i k - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have h2 : (σ x)ᵀ.mulVec (nemdGrad R x) k = ∑ j : Fin d, nemdGrad R x j * σ x j k := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, h2]; ring

/-- Vanishing of Norton diffusion along `∇R`: `σ_norton(x)ᵀ ∇R(x) = 0`. -/
theorem nortonEffSigma_transpose_mulVec_coordGrad {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hctrl : dotProduct (F x) (nemdGrad R x) ≠ 0) :
    (nortonEffSigma σ F R x)ᵀ.mulVec (nemdGrad R x) = 0 := by
  rw [nortonEffSigma_eq_proj_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    nortonProj_transpose_mulVec_right hctrl, Matrix.mulVec_zero]

/-- **Generator annihilation (`L_norton R = 0`)** wherever `F ⬝ᵥ ∇R ≠ 0`. -/
theorem nortonGenerator_apply_constraint_eq_zero {d m : ℕ}
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (F : (Fin d → ℝ) → Fin d → ℝ) (R : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hctrl : dotProduct (F x) (nemdGrad R x) ≠ 0) :
    multivariateDiffusionGenerator (nortonEffDrift b σ F R)
      (nemdDiffusionCov (nortonEffSigma σ F R)) R x = 0 := by
  let P := nortonProj (F x) (nemdGrad R x)
  let S := nortonEffSigma σ F R x
  have hS : S = P * σ x := nortonEffSigma_eq_proj_mul σ F R x
  have htr : Matrix.trace ((σ x)ᵀ * Pᵀ * nemdHessian R x * P * σ x) =
      ∑ i : Fin d, ∑ j : Fin d, nemdDiffusionCov (nortonEffSigma σ F R) x i j *
        coordPartial i (coordPartial j R) x := by
    have hmat : (σ x)ᵀ * Pᵀ * nemdHessian R x * P * σ x = Sᵀ * nemdHessian R x * S := by
      rw [hS, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, nemdHessian_apply,
      nemdDiffusionCov_apply]
    calc ∑ k : Fin m, ∑ j : Fin d, (∑ i : Fin d, S i k * coordPartial i (coordPartial j R) x) *
          S j k
        = ∑ k : Fin m, ∑ j : Fin d, ∑ i : Fin d,
            S i k * S j k * coordPartial i (coordPartial j R) x :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d,
            S i k * S j k * coordPartial i (coordPartial j R) x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d,
            S i k * S j k * coordPartial i (coordPartial j R) x := Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m,
            S i k * S j k * coordPartial i (coordPartial j R) x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin m, S i k * S j k) *
            coordPartial i (coordPartial j R) x :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  rw [multivariateDiffusionGenerator_apply]
  have hdrift : (∑ i : Fin d, nortonEffDrift b σ F R x i * coordPartial i R x) =
      dotProduct (b x) (nemdGrad R x) +
        nortonDriftMultiplier b σ F R x * dotProduct (F x) (nemdGrad R x) := by
    simp only [nortonEffDrift_apply, dotProduct, nemdGrad_apply, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hdrift, nortonDriftMultiplier_apply, htr]; field_simp [hctrl]; ring

/-- **Itô constraint preservation**: `R(y_t) = r` a.s. simultaneously for all `t ≥ 0`. -/
theorem norton_constraint_preserved {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {y : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    {R : (Fin d → ℝ) → ℝ} (r : ℝ)
    (hinit : (fun ω ↦ R (y 0 ω)) =ᵐ[P] fun _ ↦ r)
    (hctrl : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, dotProduct (F (y s ω)) (nemdGrad R (y s ω)) ≠ 0)
    (hR_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ R (y s ω)) (fun ω ↦ R (y 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator (nortonEffDrift b σ F R)
        (nemdDiffusionCov (nortonEffSigma σ F R)) R (y s ω))
      (fun k s ω ↦ ((nortonEffSigma σ F R (y s ω))ᵀ.mulVec (nemdGrad R (y s ω))) k)) :
    (fun s ω ↦ R (y s ω) - r) ≡ᵐ[P] 0 := by
  let a : ℝ≥0 → Ω → ℝ := fun s ω ↦ multivariateDiffusionGenerator (nortonEffDrift b σ F R)
    (nemdDiffusionCov (nortonEffSigma σ F R)) R (y s ω)
  let b' : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    ((nortonEffSigma σ F R (y s ω))ᵀ.mulVec (nemdGrad R (y s ω))) k
  have hX : IsMultiItoProcess ℱ W P hW (fun s ω ↦ R (y s ω) - r) (fun ω ↦ R (y 0 ω) - r) a b' :=
    isMultiItoProcess_iff.mpr
      ⟨hR_ito.stronglyMeasurable_init.sub stronglyMeasurable_const,
        hR_ito.memLp_init.sub (memLp_const r),
        hR_ito.isStronglyPredictable_X.sub stronglyMeasurable_const,
        hR_ito.ae_continuous_X.mono fun _ hω ↦ hω.sub continuous_const,
        fun s ↦ (hR_ito.memLp_X s).sub (memLp_const r),
        hR_ito.brownianIntegrable_drift, hR_ito.brownianIntegrable_diff,
        fun s ↦ (hR_ito.ae_eq s).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring⟩
  have ha0 (s : ℝ≥0) : a s =ᵐ[P] 0 :=
    hctrl.mono fun ω hω ↦ nortonGenerator_apply_constraint_eq_zero b σ F R (hω s)
  have hb0 (k : Fin m) (s : ℝ≥0) : b' k s =ᵐ[P] 0 :=
    hctrl.mono fun ω hω ↦ by
      simp only [b', Pi.zero_apply, nortonEffSigma_transpose_mulVec_coordGrad σ F R (hω s)]
  refine hX.indist_zero_of_coeff_sq_le hW_cont
    (hinit.mono fun ω hω ↦ by simp [hω]) fun T ↦ ⟨0, le_rfl, fun s _ ↦ ?_⟩
  have hIa : ∫ ω, (a s ω) ^ 2 ∂P = 0 := by
    have hsq : (fun ω ↦ (a s ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (ha0 s).mono fun ω hω ↦ by dsimp only; rw [hω]; norm_num
    rw [integral_congr_ae hsq, integral_zero]
  have hIb (k : Fin m) : ∫ ω, (b' k s ω) ^ 2 ∂P = 0 := by
    have hsq : (fun ω ↦ (b' k s ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (hb0 k s).mono fun ω hω ↦ by dsimp only; rw [hω]; norm_num
    rw [integral_congr_ae hsq, integral_zero]
  simp [hIa, hIb]

private lemma isMultiItoProcess_zero {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsMultiItoProcess ℱ W P hW (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  have h0_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have h0_ae (t : ℝ≥0) (k : ι) :
      (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [((hW k).itoIntegral_const_mul_indist (hW_cont k) h0_bi 0).ae_eq_eval t]
      with ω hω
    simpa only [zero_mul] using hω
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, stronglyMeasurable_zero,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, h0_bi, fun _ ↦ h0_bi, fun t ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr (h0_ae t)] with ω hω
  have hsum : ∑ k : ι, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hω k
  simp [hsum]

private lemma isMultiItoProcess_const_mul {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * a t ω) (fun k t ω ↦ c * b k t ω) := by
  refine isMultiItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init.const_mul _,
    hX.memLp_init.const_mul _, hX.isStronglyPredictable_X.const_mul _,
    hX.ae_continuous_X.mono fun _ hω ↦ continuous_const.mul hω,
    fun t ↦ (hX.memLp_X t).const_mul _, hX.brownianIntegrable_drift.const_mul _,
    fun k ↦ (hX.brownianIntegrable_diff k).const_mul _, fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, ae_all_iff.mpr fun k ↦
    ((hW k).itoIntegral_const_mul_indist (hW_cont k) (hX.brownianIntegrable_diff k)
      c).ae_eq_eval t] with ω h1 h2
  have hsum_k : (∑ k : ι, (hW k).itoIntegral (fun u ω' ↦ c * b k u ω') t ω) =
      c * ∑ k : ι, (hW k).itoIntegral (b k) t ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
  rw [h1, integral_const_mul, hsum_k]; ring

private lemma isMultiItoProcess_add {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ} {b₁ b₂ : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a₁ b₁)
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ a₂ b₂) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω + Y t ω) (fun ω ↦ X₀ ω + Y₀ ω)
      (fun t ω ↦ a₁ t ω + a₂ t ω) (fun k t ω ↦ b₁ k t ω + b₂ k t ω) := by
  refine isMultiItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init.add hY.stronglyMeasurable_init,
    hX.memLp_init.add hY.memLp_init,
    hX.isStronglyPredictable_X.add hY.isStronglyPredictable_X,
    hX.ae_continuous_X.mp (hY.ae_continuous_X.mono fun _ h2 h1 ↦ h1.add h2),
    fun t ↦ (hX.memLp_X t).add (hY.memLp_X t),
    hX.brownianIntegrable_drift.add hY.brownianIntegrable_drift,
    fun k ↦ (hX.brownianIntegrable_diff k).add (hY.brownianIntegrable_diff k), fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, hY.ae_eq t, ae_all_iff.mpr fun k ↦
    ((hW k).itoIntegral_add_indist (hW_cont k) (hX.brownianIntegrable_diff k)
      (hY.brownianIntegrable_diff k)).ae_eq_eval t,
    (hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two |>.prod_left_ae,
    (hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two |>.prod_left_ae]
    with ω h1 h2 h3 ha1 ha2
  have hint : (∫ u in Set.Ioc 0 t, (a₁ u ω + a₂ u ω) ∂nnvolume) =
      (∫ u in Set.Ioc 0 t, a₁ u ω ∂nnvolume) + ∫ u in Set.Ioc 0 t, a₂ u ω ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact integral_add (f := fun u ↦ a₁ u ω) (g := fun u ↦ a₂ u ω) ha1 ha2
  have hsum_k : (∑ k : ι, (hW k).itoIntegral (fun u ω' ↦ b₁ k u ω' + b₂ k u ω') t ω) =
      (∑ k : ι, (hW k).itoIntegral (b₁ k) t ω) + ∑ k : ι, (hW k).itoIntegral (b₂ k) t ω := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h3 k
  rw [h1, h2, hint, hsum_k]; ring

/-- **Linear-observable Norton constraint preservation** directly from coordinate SDEs. -/
theorem norton_linear_constraint_preserved {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {y : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (w : Fin d → ℝ) (r : ℝ)
    (hinit : (fun ω ↦ dotProduct w (y 0 ω)) =ᵐ[P] fun _ ↦ r)
    (hctrl : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, dotProduct (F (y s ω)) w ≠ 0)
    (hy_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW
      (fun s ω ↦ y s ω i) (fun ω ↦ y 0 ω i)
      (fun s ω ↦ nortonEffDrift b σ F (fun x ↦ dotProduct w x) (y s ω) i)
      (fun k s ω ↦ nortonEffSigma σ F (fun x ↦ dotProduct w x) (y s ω) i k)) :
    (fun s ω ↦ dotProduct w (y s ω) - r) ≡ᵐ[P] 0 := by
  let R : (Fin d → ℝ) → ℝ := fun x ↦ dotProduct w x
  have hgrad (x : Fin d → ℝ) : nemdGrad R x = w := by
    ext i; rw [nemdGrad_apply, coordPartial_eq_deriv_update]
    have hlin : (fun t : ℝ ↦ R (Function.update x i t)) =
        fun t ↦ w i * t + ∑ j ∈ Finset.univ.erase i, w j * x j := by
      ext t; simp only [R, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j * Function.update x i t j)
        (Finset.mem_univ i), Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hlin]; simp
  have hhess (x : Fin d → ℝ) : nemdHessian R x = 0 := by
    ext i j; rw [nemdHessian_apply]
    rw [show coordPartial j R = fun _ ↦ w j from funext fun z ↦ congrFun (hgrad z) j,
      coordPartial_const]; rfl
  have hsum_ito : ∀ s : Finset (Fin d),
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ ∑ i ∈ s, w i * y t ω i)
        (fun ω ↦ ∑ i ∈ s, w i * y 0 ω i)
        (fun t ω ↦ ∑ i ∈ s, w i * nortonEffDrift b σ F R (y t ω) i)
        (fun k t ω ↦ ∑ i ∈ s, w i * nortonEffSigma σ F R (y t ω) i k) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using isMultiItoProcess_zero hW_cont
    | @insert i s hi ih =>
      have hi_sm := isMultiItoProcess_const_mul hW_cont (hy_ito i) (w i)
      have hadd := isMultiItoProcess_add hW_cont hi_sm ih
      simpa only [Finset.sum_insert hi] using hadd
  have huniv := hsum_ito Finset.univ
  have ha_eq : (fun t ω ↦ ∑ i : Fin d, w i * nortonEffDrift b σ F R (y t ω) i) =
      fun t ω ↦ multivariateDiffusionGenerator (nortonEffDrift b σ F R)
        (nemdDiffusionCov (nortonEffSigma σ F R)) R (y t ω) := by
    ext t ω; rw [multivariateDiffusionGenerator_apply]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, nemdDiffusionCov (nortonEffSigma σ F R) (y t ω) i j *
        coordPartial i (coordPartial j R) (y t ω) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [show coordPartial i (coordPartial j R) (y t ω) = 0 by
          simpa [nemdHessian_apply] using congrFun (congrFun (hhess (y t ω)) i) j, mul_zero]
    rw [h2, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show coordPartial i R (y t ω) = w i from congrFun (hgrad (y t ω)) i, mul_comm]
  have hb_eq : (fun k t ω ↦ ∑ i : Fin d, w i * nortonEffSigma σ F R (y t ω) i k) =
      fun k t ω ↦ ((nortonEffSigma σ F R (y t ω))ᵀ.mulVec (nemdGrad R (y t ω))) k := by
    ext k t ω; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, hgrad (y t ω)]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [show (fun t ω ↦ ∑ i : Fin d, w i * y t ω i) = fun t ω ↦ R (y t ω) from rfl,
    show (fun ω ↦ ∑ i : Fin d, w i * y 0 ω i) = fun ω ↦ R (y 0 ω) from rfl, ha_eq, hb_eq] at huniv
  have hctrl' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, dotProduct (F (y s ω)) (nemdGrad R (y s ω)) ≠ 0 :=
    hctrl.mono fun ω hω s ↦ by rw [hgrad (y s ω)]; exact hω s
  exact norton_constraint_preserved hW_cont r hinit hctrl' huniv

/-- Norton trajectory estimator `T⁻¹ ∫₀ᵀ λ(y_t^r) dt`. -/
noncomputable def nortonTrajectoryAvg {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (T : ℝ) (y : ℝ → Fin d → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, nortonDriftMultiplier b σ F R (y t)

lemma nortonTrajectoryAvg_def {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (T : ℝ) :
    nortonTrajectoryAvg b σ F R T =
      fun y ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, nortonDriftMultiplier b σ F R (y t) := rfl

@[simp, grind =]
lemma nortonTrajectoryAvg_apply {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (R : (Fin d → ℝ) → ℝ) (T : ℝ) (y : ℝ → Fin d → ℝ) :
    nortonTrajectoryAvg b σ F R T y =
      T⁻¹ * ∫ t in (0 : ℝ)..T, nortonDriftMultiplier b σ F R (y t) := rfl

/-- **Norton martingale control-variate unbiasedness (L1234)**:
`E[T⁻¹ Λ_T^r] = E[T⁻¹ ∫₀ᵀ λ(y_s^r) ds]`. -/
theorem nortonLambdaProcess_expectation_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {y : ℝ≥0 → Ω → Fin d → ℝ} {Λ : ℝ≥0 → Ω → ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} {R : (Fin d → ℝ) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hΛ : IsMultiItoProcess ℱ W P hW Λ 0
      (fun s ω ↦ nortonDriftMultiplier b σ F R (y s ω))
      (fun k s ω ↦ nortonDiffMultiplier σ F R (y s ω) k)) :
    ∫ ω, T⁻¹ * Λ T.toNNReal ω ∂P =
      ∫ ω, nortonTrajectoryAvg b σ F R T (fun s ↦ y s.toNNReal ω) ∂P := by
  have hprod : Integrable (Function.uncurry fun s ω ↦ nortonDriftMultiplier b σ F R (y s ω))
      ((timeMeasure T.toNNReal).prod P) :=
    (hΛ.brownianIntegrable_drift.memLp_timeMeasure T.toNNReal).integrable one_le_two
  have hfub : ∫ ω, (∫ s in Set.Ioc 0 T.toNNReal,
        nortonDriftMultiplier b σ F R (y s ω) ∂nnvolume) ∂P =
      ∫ s in Set.Ioc 0 T.toNNReal,
        (∫ ω, nortonDriftMultiplier b σ F R (y s ω) ∂P) ∂nnvolume := by
    have h1 := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using h1
  have hieq := hΛ.integral_eq hW_cont T.toNNReal
  simp only [Pi.zero_apply, integral_zero, zero_add] at hieq
  have hrew : (fun ω ↦ nortonTrajectoryAvg b σ F R T (fun s ↦ y s.toNNReal ω)) =
      fun ω ↦ T⁻¹ * ∫ s in Set.Ioc 0 T.toNNReal,
        nortonDriftMultiplier b σ F R (y s ω) ∂nnvolume := by
    ext ω; rw [nortonTrajectoryAvg_apply, integral_Ioc_nnvolume_eq_intervalIntegral hT]
  rw [integral_const_mul, hieq, ← hfub, hrew, integral_const_mul]

/-- Mean Norton forcing `E_{π^r}[λ]` under an invariant measure `π^r`. -/
noncomputable def nortonMeanForcing {d m : ℕ} (π_r : Measure (Fin d → ℝ))
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (F : (Fin d → ℝ) → Fin d → ℝ) (R : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, nortonDriftMultiplier b σ F R x ∂π_r

lemma nortonMeanForcing_def {d m : ℕ} (π_r : Measure (Fin d → ℝ))
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    nortonMeanForcing π_r b σ =
      fun F R ↦ ∫ x, nortonDriftMultiplier b σ F R x ∂π_r := rfl

@[simp, grind =]
lemma nortonMeanForcing_apply {d m : ℕ} (π_r : Measure (Fin d → ℝ))
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (F : (Fin d → ℝ) → Fin d → ℝ) (R : (Fin d → ℝ) → ℝ) :
    nortonMeanForcing π_r b σ F R = ∫ x, nortonDriftMultiplier b σ F R x ∂π_r := rfl

/-- Dual Norton linear response coefficient `α* = lim_{r → 0+} r / E_{π^r}[λ]`. -/
noncomputable def nortonLinearResponse {d m : ℕ} (π_fam : ℝ → Measure (Fin d → ℝ))
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (F : (Fin d → ℝ) → Fin d → ℝ) (R : (Fin d → ℝ) → ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun r ↦ r / nortonMeanForcing (π_fam r) b σ F R

lemma nortonLinearResponse_eq_of_tendsto {d m : ℕ} {π_fam : ℝ → Measure (Fin d → ℝ)}
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} {R : (Fin d → ℝ) → ℝ} {αStar : ℝ}
    (hlim : Tendsto (fun r ↦ r / nortonMeanForcing (π_fam r) b σ F R)
      (𝓝[>] (0 : ℝ)) (𝓝 αStar)) :
    nortonLinearResponse π_fam b σ F R = αStar :=
  hlim.limUnder_eq

/-- **Norton–NEMD linear-response duality**: if `E_{π^r}[λ] / r → α⁻¹` (`α ≠ 0`), then `α* = α`. -/
theorem nortonLinearResponse_dual_eq {d m : ℕ} {π_fam : ℝ → Measure (Fin d → ℝ)}
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} {R : (Fin d → ℝ) → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hlim : Tendsto (fun r ↦ nortonMeanForcing (π_fam r) b σ F R / r)
      (𝓝[>] (0 : ℝ)) (𝓝 α⁻¹)) :
    nortonLinearResponse π_fam b σ F R = α := by
  refine nortonLinearResponse_eq_of_tendsto ?_
  have hinv := hlim.inv₀ (inv_ne_zero hα)
  rw [inv_inv] at hinv
  exact hinv.congr fun r ↦ inv_div _ _

end NortonDynamics

end Papers.arxiv_2605_10507
