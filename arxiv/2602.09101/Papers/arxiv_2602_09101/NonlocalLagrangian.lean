module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2602_09101.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Lagrangian Formulation of Inertial Adam-Like Dynamics

Time-nonlocal calculus of variations on smooth trajectory space, nonlocal Euler-Lagrange
stationarity, the weighted-reciprocity Adam-type nonlocal Lagrangian, the finite-dimensional
Poincaré homotopy lemma, a nonlinear nonlocal Adam-inspired force satisfying weighted reciprocity,
and the causal reciprocity obstruction for strict continuous-time Adam (`arXiv:2602.09101v1`).

## Main declarations

- `timeTranslate`, `KinematicSpace`, `ExtendedKinematicSpace`, `finiteNonlocalAction`,
  `adamMoment1_eq_timeTranslate_conv`, `adamMoment2_eq_timeTranslate_conv`.
- `integral_inner_testFun_eq_zero_iff`, `nonlocalELPsi`, `tendsto_deriv_finiteNonlocalAction`,
  `nonlocalEulerLagrange_iff_psi_eq_zero`, `nonlocalELBigPsi`, `nonlocalELBigPsi_eq_zero_iff`.
- `reciprocityWeight`, `adamLocalLagrangian`, `adamNonlocalTerm`, `adamNonlocalLagrangian`,
  `HasFunctionalDerivKernel`, `IsWeightedReciprocal`,
  `isWeightedReciprocal_iff_coord`, `weighted_reciprocity_rescaled`,
  `hasDerivAt_homotopy_force`, `nonlocal_homotopy_collapse`, `firstVariation_adamLocalLagrangian`,
  `tendsto_deriv_adamNonlocalAction`, `adamNonlocalLagrangian_stationarity_iff`.
- `poincarePotential`, `fderiv_poincarePotential_apply`, `gradient_poincarePotential`.
- `evenBump`, `mSym`, `uNorm`, `uNormDeriv`, `adamLikeWeight`, `adamLikeReciprocalForce`,
  `adamLikeReciprocalKernel`, `isWeightedReciprocal_adamLikeReciprocalKernel`,
  `hasFunctionalDerivKernel_adamLikeReciprocalForce`, `exists_nonlinear_adamLike_reciprocal_force`,
  `adamNormalizedForce_eq_of_eqOn_Icc`, `hasDerivAt_adamNormalizedForce_future_zero`,
  `strict_adam_causal_asymmetry`.

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`):
- Section 4: Definitions 1–2 (`\label{eq:translation-operator}`, lines 1067–1114) and
  Propositions 3–4 (`\label{chap31-EOMS}`, lines 1116–1147).
- Section 4.2 & Appendix C (`\label{prop:nonlocal-lagrangian}`, lines 1158–1307, 1973–2104):
  Proposition 5 and homotopy collapse.
- Section 4.2 (`\label{eq:poincare}`,
  lines 1310–1382): Poincaré homotopy lemma, nonlinear reciprocal force witness, and strict-Adam
  causal asymmetry.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09101

open Filter Function InnerProductSpace MeasureTheory Metric Optimization Real Set
open scoped ContDiff Interval RealInnerProductSpace Topology

local notation "Vec " d:max => EuclideanSpace ℝ (Fin d)
local notation "Traj " d:max => ℝ → EuclideanSpace ℝ (Fin d)
local notation "Op " d:max => EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)

/-! ### 1. Time-Translation Operator, Kinematic Spaces, and Finite Nonlocal Action -/

/-- Time-translation operator `(T_t θ)(τ) = θ(t + τ)` on trajectories `ℝ → ℝ^d`. -/
def timeTranslate {d : ℕ} (t : ℝ) (θ : Traj d) : Traj d := fun τ ↦ θ (t + τ)

/-- Unfolding equation for `timeTranslate`. -/
theorem timeTranslate_def {d : ℕ} (t : ℝ) (θ : Traj d) :
    timeTranslate t θ = fun τ ↦ θ (t + τ) := rfl

@[simp, grind =] theorem timeTranslate_apply {d : ℕ} (t : ℝ) (θ : Traj d) (τ : ℝ) :
    timeTranslate t θ τ = θ (t + τ) := rfl

@[simp] theorem timeTranslate_zero {d : ℕ} (θ : Traj d) : timeTranslate 0 θ = θ := by
  funext τ; simp

/-- Additive semigroup law `T_s (T_t θ) = T_{t + s} θ` for time translation. -/
theorem timeTranslate_timeTranslate {d : ℕ} (s t : ℝ) (θ : Traj d) :
    timeTranslate s (timeTranslate t θ) = timeTranslate (t + s) θ := by funext τ; simp [add_assoc]

/-- Pointwise additivity of `timeTranslate`. -/
theorem timeTranslate_add {d : ℕ} (t : ℝ) (θ₁ θ₂ : Traj d) :
    timeTranslate t (θ₁ + θ₂) = timeTranslate t θ₁ + timeTranslate t θ₂ := rfl

/-- Scalar homogeneity of `timeTranslate`. -/
theorem timeTranslate_smul {d : ℕ} (t c : ℝ) (θ : Traj d) :
    timeTranslate t (c • θ) = c • timeTranslate t θ := rfl

/-- Preservation of `C^n` smoothness under `timeTranslate`. -/
theorem contDiff_timeTranslate {d : ℕ} {n : WithTop ℕ∞} (t : ℝ) {θ : Traj d} (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ n (timeTranslate t θ) := hθ.comp (contDiff_const.add contDiff_id)

/-- Commutation of differentiation with `timeTranslate`. -/
theorem deriv_timeTranslate {d : ℕ} (t : ℝ) (θ : Traj d) (τ : ℝ) :
    deriv (timeTranslate t θ) τ = deriv θ (t + τ) := deriv_comp_const_add θ t τ

/-- Evaluation of the derivative of `timeTranslate t θ` at `0` recovers `deriv θ t`. -/
theorem deriv_timeTranslate_zero {d : ℕ} (t : ℝ) (θ : Traj d) :
    deriv (timeTranslate t θ) 0 = deriv θ t := by simpa using deriv_timeTranslate t θ 0

/-- Representation of `adamMoment1` as a causal convolution against `timeTranslate t θ (-τ)`. -/
theorem adamMoment1_eq_timeTranslate_conv {d : ℕ} (cfg : AdamParams) (f : Vec d → ℝ) (θ : Traj d)
    (t : ℝ) : adamMoment1 cfg f θ t = ∫ τ in (0 : ℝ)..t,
      secondOrderKernel cfg.lr cfg.beta1 τ • gradient f (timeTranslate t θ (-τ)) := by
  simpa only [timeTranslate_apply, sub_eq_add_neg] using adamMoment1_eq_sub_conv cfg f θ t

/-- Representation of `adamMoment2` as a causal convolution against `timeTranslate t θ (-τ)`. -/
theorem adamMoment2_eq_timeTranslate_conv {d : ℕ} (cfg : AdamParams) (f : Vec d → ℝ) (θ : Traj d)
    (t : ℝ) : adamMoment2 cfg f θ t = ∫ τ in (0 : ℝ)..t,
      secondOrderKernel cfg.lr cfg.beta2 τ * ‖gradient f (timeTranslate t θ (-τ))‖ ^ 2 := by
  simpa only [timeTranslate_apply, sub_eq_add_neg] using adamMoment2_eq_sub_conv cfg f θ t

/-- Smooth kinematic trajectory space `K = C^∞(ℝ, ℝ^d)`. -/
def KinematicSpace (d : ℕ) : Set (Traj d) := {θ | ContDiff ℝ ∞ θ}

/-- Unfolding equation for `KinematicSpace`. -/
theorem kinematicSpace_def (d : ℕ) : KinematicSpace d = {θ | ContDiff ℝ ∞ θ} := rfl

@[simp, grind =] theorem mem_kinematicSpace_iff {d : ℕ} {θ : Traj d} :
    θ ∈ KinematicSpace d ↔ ContDiff ℝ ∞ θ := Iff.rfl

/-- Extended kinematic space `K' = K × ℝ` for explicitly time-dependent nonlocal Lagrangians. -/
def ExtendedKinematicSpace (d : ℕ) : Set (Traj d × ℝ) := KinematicSpace d ×ˢ univ

/-- Unfolding equation for `ExtendedKinematicSpace`. -/
theorem extendedKinematicSpace_def (d : ℕ) : ExtendedKinematicSpace d = KinematicSpace d ×ˢ univ :=
  rfl

@[simp, grind =] theorem mem_extendedKinematicSpace_iff {d : ℕ} {p : Traj d × ℝ} :
    p ∈ ExtendedKinematicSpace d ↔ p.1 ∈ KinematicSpace d := by simp [ExtendedKinematicSpace]

/-- Truncated finite-horizon nonlocal action integral `S(θ; R) = ∫_{-R}^R L(T_t θ, t) dt`. -/
def finiteNonlocalAction {d : ℕ} (L : Traj d → ℝ → ℝ) (θ : Traj d) (R : ℝ) : ℝ :=
  ∫ t in (-R)..R, L (timeTranslate t θ) t

/-- Unfolding equation for `finiteNonlocalAction`. -/
theorem finiteNonlocalAction_def {d : ℕ} (L : Traj d → ℝ → ℝ) (θ : Traj d) (R : ℝ) :
    finiteNonlocalAction L θ R = ∫ t in (-R)..R, L (timeTranslate t θ) t := rfl

@[simp, grind =] theorem finiteNonlocalAction_zero {d : ℕ} (L : Traj d → ℝ → ℝ) (θ : Traj d) :
    finiteNonlocalAction L θ 0 = 0 := by simp [finiteNonlocalAction]

/-! ### 2. Fundamental Lemma of Calculus of Variations and Nonlocal Euler-Lagrange Equations -/

private lemma int_inner_r {d : ℕ} {f : Traj d} (hf : Integrable f volume) (v : Vec d) :
    ∫ t : ℝ, ⟪f t, v⟫ = ⟪∫ t : ℝ, f t, v⟫ := by
  simpa [real_inner_comm] using (innerSL ℝ v).integral_comp_comm hf

private lemma iint_inner_r {d : ℕ} {f : Traj d} {a b : ℝ} (hf : Continuous f) (v : Vec d) :
    ∫ t in a..b, ⟪f t, v⟫ = ⟪∫ t in a..b, f t, v⟫ := by
  simpa [real_inner_comm] using (innerSL ℝ v).intervalIntegral_comp_comm (hf.intervalIntegrable a b)

private lemma iint_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    ∫ t in a..b, (f t + g t) = (∫ t in a..b, f t) + ∫ t in a..b, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma iint_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ} (hd : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf'.intervalIntegrable a b)

private lemma eval_iint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : ℝ → E →L[ℝ] F}
    (hL : Continuous L) (v : E) (a b : ℝ) : (∫ t in a..b, L t) v = ∫ t in a..b, L t v :=
  ((ContinuousLinearMap.apply ℝ F v).intervalIntegral_comp_comm (hL.intervalIntegrable a b)).symm

private lemma int_cut_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (h0 : ∀ x : ℝ, x ∉ Ioo a b → f x = 0) :
    ∫ x : ℝ, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ h0 x fun hxoo ↦ hx (Ioo_subset_Ioc_self hxoo)).symm

private lemma int_cut_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {r : ℝ} (hr : 0 < r) (h0 : ∀ x : ℝ, r ≤ |x| → f x = 0) : ∫ x : ℝ, f x = ∫ x in (-r)..r, f x :=
  int_cut_Ioo (by linarith) fun x hx ↦ h0 x (not_lt.mp fun hlt ↦ hx (abs_lt.mp hlt))

private lemma hasDerivAt_iint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → ℝ → E} {a b x₀ : ℝ} (hg : Continuous g.uncurry) (hg' : Continuous g'.uncurry)
    (hd : ∀ t ∈ Ι a b, ∀ x ∈ ball x₀ 1, HasDerivAt (fun x' ↦ g x' t) (g' x t) x) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in a..b, g x t) (∫ t in a..b, g' x₀ t) x₀ := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hg'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball x₀ 1)
    (bound := fun _ ↦ B) (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ (hg.uncurry_left x).aestronglyMeasurable)
    ((hg.uncurry_left x₀).intervalIntegrable a b) (hg'.uncurry_left x₀).aestronglyMeasurable
    (ae_of_all _ fun t ht x hx ↦ hB (x, t) ⟨ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ hd)).2

/-- Fundamental lemma of the calculus of variations on `ℝ` against smooth compactly supported
vector-valued test functions. -/
theorem integral_inner_testFun_eq_zero_iff {d : ℕ} {ψ : Traj d} (hψ : Continuous ψ) :
    (∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η → ∫ σ : ℝ, ⟪ψ σ, η σ⟫ = 0) ↔
      ∀ σ : ℝ, ψ σ = 0 := by
  refine ⟨fun h σ₀ ↦ ?_, fun h η _ _ ↦ by simp [h]⟩; by_contra hne
  have hv : 0 < ⟪ψ σ₀, ψ σ₀⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨r, hr, hball⟩ := continuousAt_iff.mp
    (hψ.inner (𝕜 := ℝ) (continuous_const (y := ψ σ₀))).continuousAt _ (half_pos hv)
  let φ : ContDiffBump σ₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hη : ContDiff ℝ ∞ (fun σ : ℝ ↦ φ σ • ψ σ₀) := φ.contDiff.smul contDiff_const
  have h0 := h _ hη φ.hasCompactSupport.smul_right
  have hpos : 0 < ∫ σ : ℝ, ⟪ψ σ, φ σ • ψ σ₀⟫ :=
    (hψ.inner (𝕜 := ℝ) hη.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := σ₀)
      (φ.hasCompactSupport.mono (support_subset_iff'.mpr fun σ hσ ↦ by simp [notMem_support.mp hσ]))
      (fun σ ↦ by
        change 0 ≤ ⟪ψ σ, φ σ • ψ σ₀⟫; rw [inner_smul_right]
        by_cases hb : σ ∈ ball σ₀ r
        · have hd := hball hb; rw [Real.dist_eq] at hd
          exact mul_nonneg φ.nonneg (by linarith [(abs_lt.mp hd).1])
        · simp [φ.zero_of_le_dist (not_lt.mp (by simpa [φ] using hb))])
      (by
        rw [φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), one_smul]
        exact hv.ne')
  linarith

/-- Nonlocal Euler-Lagrange functional `ψ(θ, σ) = ∫_ℝ λ(θ, t, σ) dt`. -/
def nonlocalELPsi {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) (σ : ℝ) : Vec d :=
  ∫ t : ℝ, lam θ t σ

/-- Unfolding equation for `nonlocalELPsi`. -/
theorem nonlocalELPsi_def {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) (σ : ℝ) :
    nonlocalELPsi lam θ σ = ∫ t : ℝ, lam θ t σ := rfl

/-- Limiting variation of `finiteNonlocalAction L (θ + ε • η) R` as `R → ∞` via Fubini swap. -/
theorem tendsto_deriv_finiteNonlocalAction {d : ℕ} (L : Traj d → ℝ → ℝ)
    (lam : Traj d → ℝ → ℝ → Vec d) (θ η : Traj d)
    (hL_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ L (timeTranslate p.2 (θ + p.1 • η)) p.2))
    (hL_deriv : ∀ t : ℝ,
      HasDerivAt (fun ε : ℝ ↦ L (timeTranslate t (θ + ε • η)) t) (∫ σ : ℝ, ⟪lam θ t σ, η σ⟫) 0)
    (hlam_int_t : ∀ σ : ℝ, Integrable (fun t : ℝ ↦ lam θ t σ) volume)
    (hlam_prod : Integrable (fun p : ℝ × ℝ ↦ ⟪lam θ p.1 p.2, η p.2⟫) (volume.prod volume)) :
    Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦ finiteNonlocalAction L (θ + ε • η) R) 0)
      atTop (𝓝 (∫ σ : ℝ, ⟪nonlocalELPsi lam θ σ, η σ⟫)) := by
  let g (ε t : ℝ) := L (timeTranslate t (θ + ε • η)) t
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ (g · t) 0) :=
    (ContDiff.fderiv (n := 0) (f := fun t x ↦ g x t) (g := fun _ ↦ (0 : ℝ))
      (hL_smooth.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const
      (zero_add (1 : WithTop ℕ∞)).le).continuous
  have hR_eq : ∀ R : ℝ, deriv (fun ε : ℝ ↦ finiteNonlocalAction L (θ + ε • η) R) 0 =
      ∫ t in (-R)..R, ∫ σ : ℝ, ⟪lam θ t σ, η σ⟫ := fun R ↦ by
    have hf := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := g) (x₀ := 0)
      (a := -R) (b := R) univ_mem hL_smooth.contDiffOn
    change deriv (fun ε ↦ ∫ t in (-R)..R, g ε t) 0 = _
    rw [hf.hasDerivAt.deriv, eval_iint hc 1 (-R) R]
    exact intervalIntegral.integral_congr fun t _ ↦ by simpa [g] using (hL_deriv t).deriv
  simp_rw [hR_eq]; have ht := intervalIntegral_tendsto_integral hlam_prod.integral_prod_left
    tendsto_neg_atTop_atBot tendsto_id
  rwa [integral_integral_swap hlam_prod, integral_congr_ae (Eventually.of_forall fun σ ↦
    int_inner_r (hlam_int_t σ) (η σ))] at ht

/-- Nonlocal Euler-Lagrange stationarity equivalence: the infinite-horizon action variation vanishes
for all smooth compactly supported `η` if and only if `nonlocalELPsi lam θ` vanishes identically. -/
theorem nonlocalEulerLagrange_iff_psi_eq_zero {d : ℕ} (L : Traj d → ℝ → ℝ)
    (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) (hψ_cont : Continuous (nonlocalELPsi lam θ))
    (hL_smooth : ∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ L (timeTranslate p.2 (θ + p.1 • η)) p.2))
    (hL_deriv : ∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ t : ℝ,
      HasDerivAt (fun ε : ℝ ↦ L (timeTranslate t (θ + ε • η)) t) (∫ σ : ℝ, ⟪lam θ t σ, η σ⟫) 0)
    (hlam_int_t : ∀ σ : ℝ, Integrable (fun t : ℝ ↦ lam θ t σ) volume)
    (hlam_prod : ∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
      Integrable (fun p : ℝ × ℝ ↦ ⟪lam θ p.1 p.2, η p.2⟫) (volume.prod volume)) :
    (∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
        Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦ finiteNonlocalAction L (θ + ε • η) R) 0)
          atTop (𝓝 0)) ↔ ∀ σ : ℝ, nonlocalELPsi lam θ σ = 0 := by
  rw [← integral_inner_testFun_eq_zero_iff hψ_cont]; refine forall₃_congr fun η hη_sm hη_sp ↦ ?_
  have ht := tendsto_deriv_finiteNonlocalAction L lam θ η (hL_smooth η hη_sm hη_sp)
    (hL_deriv η hη_sm hη_sp) hlam_int_t (hlam_prod η hη_sm hη_sp)
  exact ⟨fun h0 ↦ tendsto_nhds_unique ht h0, fun h0 ↦ h0 ▸ ht⟩

/-- Reference-shifted nonlocal Euler-Lagrange operator `Ψ(θ, t, σ) = ψ(θ, t + σ)`. -/
def nonlocalELBigPsi {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) (t σ : ℝ) : Vec d :=
  nonlocalELPsi lam θ (t + σ)

/-- Unfolding equation for `nonlocalELBigPsi`. -/
theorem nonlocalELBigPsi_def {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) (t σ : ℝ) :
    nonlocalELBigPsi lam θ t σ = nonlocalELPsi lam θ (t + σ) := rfl

@[simp, grind =] theorem nonlocalELBigPsi_zero {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d)
    (σ : ℝ) : nonlocalELBigPsi lam θ 0 σ = nonlocalELPsi lam θ σ := by simp [nonlocalELBigPsi]

/-- Equivalence between `Ψ(θ, t, σ) = 0` on `ℝ × ℝ` and `ψ(θ, σ) = 0` on `ℝ`. -/
theorem nonlocalELBigPsi_eq_zero_iff {d : ℕ} (lam : Traj d → ℝ → ℝ → Vec d) (θ : Traj d) :
    (∀ t σ : ℝ, nonlocalELBigPsi lam θ t σ = 0) ↔ ∀ σ : ℝ, nonlocalELPsi lam θ σ = 0 :=
  ⟨fun h σ ↦ by simpa using h 0 σ, fun h t σ ↦ h (t + σ)⟩

/-! ### 3. Adam-Type Nonlocal Lagrangian, Weighted Reciprocity, and Stationarity -/

/-- Exponential-damping reciprocity weight `W(t) = exp(2 * t / α) * a(t)`. -/
def reciprocityWeight (α : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := rexp (2 * t / α) * a t

/-- Unfolding equation for `reciprocityWeight`. -/
theorem reciprocityWeight_def (α : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    reciprocityWeight α a t = rexp (2 * t / α) * a t := rfl

/-- Local inertial-damping part `L_L(φ, t)` of the Adam-type Lagrangian. -/
def adamLocalLagrangian {d : ℕ} (α : ℝ) (φ : Traj d) (t : ℝ) : ℝ :=
  (rexp (2 * t / α) / 4) * (α * ‖deriv φ 0‖ ^ 2 + 2 * ⟪φ 0, deriv φ 0⟫ + (2 / α) * ‖φ 0‖ ^ 2)

/-- Unfolding equation for `adamLocalLagrangian`. -/
theorem adamLocalLagrangian_def {d : ℕ} (α : ℝ) (φ : Traj d) (t : ℝ) :
    adamLocalLagrangian α φ t = (rexp (2 * t / α) / 4) *
      (α * ‖deriv φ 0‖ ^ 2 + 2 * ⟪φ 0, deriv φ 0⟫ + (2 / α) * ‖φ 0‖ ^ 2) := rfl

/-- Evaluation of `adamLocalLagrangian` along the translated trajectory `timeTranslate t θ`. -/
theorem adamLocalLagrangian_timeTranslate {d : ℕ} (α : ℝ) (θ : Traj d) (t : ℝ) :
    adamLocalLagrangian α (timeTranslate t θ) t = (rexp (2 * t / α) / 4) *
      (α * ‖deriv θ t‖ ^ 2 + 2 * ⟪θ t, deriv θ t⟫ + (2 / α) * ‖θ t‖ ^ 2) := by
  simp [adamLocalLagrangian, deriv_timeTranslate_zero]

/-- Homotopy-integrated nonlocal interaction term `L_{NL}(φ, t)`. -/
def adamNonlocalTerm {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d) (φ : Traj d) (t : ℝ) :
    ℝ := -reciprocityWeight α a t * ⟪φ 0, ∫ τ in (0 : ℝ)..1, F (τ • φ) t⟫

/-- Unfolding equation for `adamNonlocalTerm`. -/
theorem adamNonlocalTerm_def {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d) (φ : Traj d)
    (t : ℝ) : adamNonlocalTerm α a F φ t =
      -reciprocityWeight α a t * ⟪φ 0, ∫ τ in (0 : ℝ)..1, F (τ • φ) t⟫ := rfl

/-- Full Adam-type nonlocal Lagrangian generating second-order damped nonlocal dynamics. -/
def adamNonlocalLagrangian {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d) (φ : Traj d)
    (t : ℝ) : ℝ :=
  (rexp (2 * t / α) / 4) * (α * ‖deriv φ 0‖ ^ 2 + 2 * ⟪φ 0, deriv φ 0⟫ +
    (2 / α) * ‖φ 0‖ ^ 2 - 4 * a t * ⟪φ 0, ∫ τ in (0 : ℝ)..1, F (τ • φ) t⟫)

/-- Unfolding equation for `adamNonlocalLagrangian`. -/
theorem adamNonlocalLagrangian_def {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d)
    (φ : Traj d) (t : ℝ) : adamNonlocalLagrangian α a F φ t = (rexp (2 * t / α) / 4) *
      (α * ‖deriv φ 0‖ ^ 2 + 2 * ⟪φ 0, deriv φ 0⟫ + (2 / α) * ‖φ 0‖ ^ 2 -
        4 * a t * ⟪φ 0, ∫ τ in (0 : ℝ)..1, F (τ • φ) t⟫) := rfl

/-- Decomposition of `adamNonlocalLagrangian` into local kinetic-damping and nonlocal terms. -/
theorem adamNonlocalLagrangian_eq_add {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d)
    (φ : Traj d) (t : ℝ) : adamNonlocalLagrangian α a F φ t =
      adamLocalLagrangian α φ t + adamNonlocalTerm α a F φ t := by
  simp only [adamNonlocalLagrangian, adamLocalLagrangian, adamNonlocalTerm, reciprocityWeight]; ring

/-- Evaluation of `adamNonlocalLagrangian` along the translated trajectory `timeTranslate t θ`. -/
theorem adamNonlocalLagrangian_timeTranslate {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d)
    (θ : Traj d) (t : ℝ) : adamNonlocalLagrangian α a F (timeTranslate t θ) t =
      (rexp (2 * t / α) / 4) * (α * ‖deriv θ t‖ ^ 2 + 2 * ⟪θ t, deriv θ t⟫ +
        (2 / α) * ‖θ t‖ ^ 2 - 4 * a t * ⟪θ t, ∫ τ in (0 : ℝ)..1, F (τ • timeTranslate t θ) t⟫) := by
  simp [adamNonlocalLagrangian, deriv_timeTranslate_zero]

/-- Functional differentiability of `F` with continuous finite-horizon operator kernel `DF`. -/
def HasFunctionalDerivKernel {d : ℕ} (F : Traj d → ℝ → Vec d)
    (DF : Traj d → ℝ → ℝ → Op d) : Prop :=
  (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d,
      Continuous (fun p : ℝ × ℝ × ℝ ↦ F (timeTranslate p.2.2 (p.1 • φ + p.2.1 • ψ)) p.2.2)) ∧
    (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d,
      Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ DF (q.1 • φ + q.2.1 • ψ) q.2.2.1 q.2.2.2)) ∧
    (∃ M > 0, ∀ φ ∈ KinematicSpace d, ∀ ξ σ : ℝ, M < |σ - ξ| → DF φ ξ σ = 0) ∧
    (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d, ∀ ξ : ℝ,
      HasDerivAt (fun ε : ℝ ↦ F (timeTranslate ξ (φ + ε • ψ)) ξ) (∫ σ : ℝ, DF φ ξ σ (ψ σ)) 0)

@[simp, grind =]
theorem hasFunctionalDerivKernel_iff {d : ℕ} {F : Traj d → ℝ → Vec d}
    {DF : Traj d → ℝ → ℝ → Op d} :
    HasFunctionalDerivKernel F DF ↔
      (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d,
          Continuous (fun p : ℝ × ℝ × ℝ ↦ F (timeTranslate p.2.2 (p.1 • φ + p.2.1 • ψ)) p.2.2)) ∧
        (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d,
          Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ DF (q.1 • φ + q.2.1 • ψ) q.2.2.1 q.2.2.2)) ∧
        (∃ M > 0, ∀ φ ∈ KinematicSpace d, ∀ ξ σ : ℝ, M < |σ - ξ| → DF φ ξ σ = 0) ∧
        (∀ φ ∈ KinematicSpace d, ∀ ψ ∈ KinematicSpace d, ∀ ξ : ℝ,
          HasDerivAt (fun ε : ℝ ↦ F (timeTranslate ξ (φ + ε • ψ)) ξ)
            (∫ σ : ℝ, DF φ ξ σ (ψ σ)) 0) := Iff.rfl

/-- Weighted reciprocity symmetry `W(ξ) ⟪u, DF θ ξ σ v⟫ = W(σ) ⟪v, DF θ σ ξ u⟫`. -/
def IsWeightedReciprocal {d : ℕ} (α : ℝ) (a : ℝ → ℝ) (DF : Traj d → ℝ → ℝ → Op d) : Prop :=
  ∀ θ ∈ KinematicSpace d, ∀ ξ σ : ℝ, ∀ u v : Vec d,
    reciprocityWeight α a ξ * ⟪u, DF θ ξ σ v⟫ = reciprocityWeight α a σ * ⟪v, DF θ σ ξ u⟫

@[simp, grind =]
theorem isWeightedReciprocal_iff {d : ℕ} {α : ℝ} {a : ℝ → ℝ} {DF : Traj d → ℝ → ℝ → Op d} :
    IsWeightedReciprocal α a DF ↔
      ∀ θ ∈ KinematicSpace d, ∀ ξ σ : ℝ, ∀ u v : Vec d,
        reciprocityWeight α a ξ * ⟪u, DF θ ξ σ v⟫ =
          reciprocityWeight α a σ * ⟪v, DF θ σ ξ u⟫ := Iff.rfl

/-- Coordinatewise characterization of `IsWeightedReciprocal` on `Fin d` basis vectors. -/
theorem isWeightedReciprocal_iff_coord {d : ℕ} {α : ℝ} {a : ℝ → ℝ}
    {DF : Traj d → ℝ → ℝ → Op d} :
    IsWeightedReciprocal α a DF ↔ ∀ θ ∈ KinematicSpace d, ∀ ξ σ : ℝ, ∀ i j : Fin d,
      reciprocityWeight α a ξ * ⟪EuclideanSpace.single i 1, DF θ ξ σ (EuclideanSpace.single j 1)⟫ =
        reciprocityWeight α a σ *
          ⟪EuclideanSpace.single j 1, DF θ σ ξ (EuclideanSpace.single i 1)⟫ := by
  refine ⟨fun h θ hθ ξ σ i j ↦ h θ hθ ξ σ _ _, fun h θ hθ ξ σ u v ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb := EuclideanSpace.basisFun_apply (Fin d) ℝ
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr v, ← b.sum_repr u]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji := h θ hθ ξ σ j i; rw [← hb j, ← hb i] at hji
  linear_combination (b.repr v) i * (b.repr u) j * hji

private lemma ks_cont {d : ℕ} {θ : Traj d} (hθ : θ ∈ KinematicSpace d) : Continuous θ :=
  (mem_kinematicSpace_iff.mp hθ).continuous
private lemma mem_ks_smul {d : ℕ} (c : ℝ) {θ : Traj d} (hθ : θ ∈ KinematicSpace d) :
    c • θ ∈ KinematicSpace d := contDiff_const.smul (mem_kinematicSpace_iff.mp hθ)
private lemma mem_ks_add {d : ℕ} {θ ψ : Traj d} (hθ : θ ∈ KinematicSpace d)
    (hψ : ψ ∈ KinematicSpace d) : θ + ψ ∈ KinematicSpace d :=
  (mem_kinematicSpace_iff.mp hθ).add (mem_kinematicSpace_iff.mp hψ)
private lemma mem_ks_zero (d : ℕ) : (0 : Traj d) ∈ KinematicSpace d :=
  mem_kinematicSpace_iff.mpr contDiff_const
private lemma mem_ks_deriv {d : ℕ} {θ : Traj d} (hθ : θ ∈ KinematicSpace d) :
    deriv θ ∈ KinematicSpace d :=
  mem_kinematicSpace_iff.mpr (contDiff_infty_iff_deriv.mp (mem_kinematicSpace_iff.mp hθ)).2

private lemma cont_force {X : Type*} [TopologicalSpace X] {d : ℕ} {F : Traj d → ℝ → Vec d}
    {DF : Traj d → ℝ → ℝ → Op d} (hDF : HasFunctionalDerivKernel F DF) {θ η : Traj d}
    (hθ : θ ∈ KinematicSpace d) (hη : η ∈ KinematicSpace d) {c₁ c₂ t : X → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (ht : Continuous t) :
    Continuous (fun x : X ↦ F (c₂ x • timeTranslate (t x) (θ + c₁ x • η)) (t x)) := by
  have heq : (fun x : X ↦ F (c₂ x • timeTranslate (t x) (θ + c₁ x • η)) (t x)) =
      (fun q : ℝ × ℝ × ℝ ↦ F (timeTranslate q.2.2 (q.1 • θ + q.2.1 • η)) q.2.2) ∘
        fun x : X ↦ (c₂ x, c₂ x * c₁ x, t x) := by
    funext x; dsimp; congr 1; funext u; simp [smul_add, mul_smul]
  rw [heq]; exact (hDF.1 θ hθ η hη).comp (hc₂.prodMk ((hc₂.mul hc₁).prodMk ht))

private lemma cont_df {X : Type*} [TopologicalSpace X] {d : ℕ} {F : Traj d → ℝ → Vec d}
    {DF : Traj d → ℝ → ℝ → Op d} (hDF : HasFunctionalDerivKernel F DF) {θ η : Traj d}
    (hθ : θ ∈ KinematicSpace d) (hη : η ∈ KinematicSpace d) {c₁ c₂ s₁ s₂ : X → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hs₁ : Continuous s₁) (hs₂ : Continuous s₂) :
    Continuous (fun x : X ↦ DF (c₁ x • θ + c₂ x • η) (s₁ x) (s₂ x)) :=
  (hDF.2.1 θ hθ η hη).comp (hc₁.prodMk (hc₂.prodMk (hs₁.prodMk hs₂)))

private lemma cont_df0 {X : Type*} [TopologicalSpace X] {d : ℕ} {F : Traj d → ℝ → Vec d}
    {DF : Traj d → ℝ → ℝ → Op d} (hDF : HasFunctionalDerivKernel F DF) {θ : Traj d}
    (hθ : θ ∈ KinematicSpace d) {c s₁ s₂ : X → ℝ} (hc : Continuous c) (hs₁ : Continuous s₁)
    (hs₂ : Continuous s₂) : Continuous (fun x : X ↦ DF (c x • θ) (s₁ x) (s₂ x)) := by
  simpa [zero_smul] using cont_df hDF hθ hθ hc (c₂ := fun _ ↦ 0) continuous_const hs₁ hs₂

/-- Rescaled-trajectory reciprocity identity along `τ • θ` at time arguments `ξ` and `σ + t`. -/
theorem weighted_reciprocity_rescaled {d : ℕ} {α : ℝ} {a : ℝ → ℝ} {DF : Traj d → ℝ → ℝ → Op d}
    (hrec : IsWeightedReciprocal α a DF) {θ : Traj d} (hθ : θ ∈ KinematicSpace d)
    (τ t σ ξ : ℝ) (u v : Vec d) :
    reciprocityWeight α a ξ * ⟪u, DF (τ • θ) ξ (σ + t) v⟫ =
      reciprocityWeight α a (σ + t) * ⟪v, DF (τ • θ) (σ + t) ξ u⟫ :=
  hrec (τ • θ) (mem_ks_smul τ hθ) ξ (σ + t) u v

private lemma hasDerivAt_shifted {d : ℕ} {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d}
    (hDF : HasFunctionalDerivKernel F DF) {φ ψ : Traj d} (hφ : φ ∈ KinematicSpace d)
    (hψ : ψ ∈ KinematicSpace d) (ξ ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ F (timeTranslate ξ (φ + ε • ψ)) ξ)
      (∫ σ : ℝ, DF (φ + ε₀ • ψ) ξ σ (ψ σ)) ε₀ := by
  have hbase := hDF.2.2.2 (φ + ε₀ • ψ) (mem_ks_add hφ (mem_ks_smul ε₀ hψ)) ψ hψ ξ
  have hfn : (fun s : ℝ ↦ F (timeTranslate ξ ((φ + ε₀ • ψ) + s • ψ)) ξ) =
      fun s : ℝ ↦ F (timeTranslate ξ (φ + (ε₀ + s) • ψ)) ξ := by
    funext s; congr 1; funext u; simp [add_smul, add_assoc]
  rw [hfn, hasDerivAt_iff_isLittleO_nhds_zero] at hbase
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; simpa [add_zero] using hbase

/-- Functional chain rule along the straight-line homotopy `τ ↦ τ • timeTranslate s θ`. -/
theorem hasDerivAt_homotopy_force {d : ℕ} {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d}
    (hDF : HasFunctionalDerivKernel F DF) {θ : Traj d} (hθ : θ ∈ KinematicSpace d) (s τ : ℝ) :
    HasDerivAt (fun τ' : ℝ ↦ F (τ' • timeTranslate s θ) s) (∫ ξ : ℝ, DF (τ • θ) s ξ (θ ξ)) τ := by
  simpa [zero_add, timeTranslate_smul] using hasDerivAt_shifted hDF (mem_ks_zero d) hθ s τ

private lemma iint_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℝ → ℝ → E)
    {a b c d : ℝ} (hH : Continuous (fun p : ℝ × ℝ ↦ H p.1 p.2)) :
    ∫ x in a..b, ∫ y in c..d, H x y = ∫ y in c..d, ∫ x in a..b, H x y :=
  intervalIntegral_intervalIntegral_swap
    ((hH.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

private lemma cont_param_int {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → ℝ → E} (hf : Continuous f.uncurry) (a b : ℝ) :
    Continuous (fun x : X ↦ ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf a b

/-- Homotopy collapse identity for a functionally differentiable nonlocal force field. -/
theorem nonlocal_homotopy_collapse {d : ℕ} {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d}
    (hDF : HasFunctionalDerivKernel F DF) {θ : Traj d} (hθ : θ ∈ KinematicSpace d) (s : ℝ) :
    ∫ τ in (0 : ℝ)..1, (F (τ • timeTranslate s θ) s + τ • ∫ ξ : ℝ, DF (τ • θ) s ξ (θ ξ)) =
      F (timeTranslate s θ) s := by
  obtain ⟨M, _, hM⟩ := hDF.2.2.1
  let g (τ : ℝ) := τ • F (τ • timeTranslate s θ) s
  let g' (τ : ℝ) := F (τ • timeTranslate s θ) s + τ • ∫ ξ : ℝ, DF (τ • θ) s ξ (θ ξ)
  have hgd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ _ ↦
    ((hasDerivAt_id τ).smul (hasDerivAt_homotopy_force hDF hθ s τ)).congr_deriv
      (by dsimp [g']; rw [one_smul, add_comm])
  have hFc : Continuous (fun τ : ℝ ↦ F (τ • timeTranslate s θ) s) := by
    simpa [zero_smul] using cont_force hDF hθ (mem_ks_zero d) (c₁ := fun _ ↦ 0)
      continuous_const continuous_id continuous_const
  have hDFeq : ∀ τ : ℝ, ∫ ξ : ℝ, DF (τ • θ) s ξ (θ ξ) =
      ∫ ξ in (s - (M + 1))..(s + (M + 1)), DF (τ • θ) s ξ (θ ξ) := fun τ ↦
    int_cut_Ioo (by linarith) fun ξ hξ ↦ by
      have hge : M + 1 ≤ |ξ - s| := not_lt.mp fun hlt ↦
        hξ ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      rw [hM (τ • θ) (mem_ks_smul τ hθ) s ξ (by linarith), zero_apply]
  have hDFc : Continuous (fun τ : ℝ ↦ ∫ ξ : ℝ, DF (τ • θ) s ξ (θ ξ)) := by
    simp_rw [hDFeq]; exact cont_param_int ((cont_df0 hDF hθ continuous_fst continuous_const
      continuous_snd).clm_apply ((ks_cont hθ).comp continuous_snd)) _ _
  rw [iint_ftc hgd (hFc.add (continuous_id.smul hDFc))]; simp [g]

private lemma hasDerivAt_lin_sq {d : ℕ} (u v : Vec d) (ε : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖ ^ 2) (2 * ⟪u + ε • v, v⟫) ε := by
  have hd : HasDerivAt (fun s : ℝ ↦ u + s • v) v ε := by
    simpa using ((hasDerivAt_id ε).smul_const v).const_add u
  simp_rw [← real_inner_self_eq_norm_sq]; exact (hd.inner ℝ hd).congr_deriv (by
    rw [real_inner_comm v]; ring)

/-- First variation of the local inertial-damping action via integration by parts on `(-R, R)`. -/
theorem firstVariation_adamLocalLagrangian {d : ℕ} {α : ℝ} (hα : α ≠ 0) {θ η : Traj d}
    (hθ : θ ∈ KinematicSpace d) (hη : ContDiff ℝ ∞ η) {R : ℝ} (hR : 0 < R)
    (hsupp : support η ⊆ Ioo (-R) R) :
    HasDerivAt (fun ε : ℝ ↦ finiteNonlocalAction (adamLocalLagrangian α) (θ + ε • η) R)
      (∫ σ : ℝ, ⟪-rexp (2 * σ / α) • ((α / 2) • deriv (deriv θ) σ + deriv θ σ), η σ⟫) 0 := by
  have ⟨hθ_d, hθ1⟩ := contDiff_infty_iff_deriv.mp (mem_kinematicSpace_iff.mp hθ)
  have ⟨hθ1_d, hθ2⟩ := contDiff_infty_iff_deriv.mp hθ1
  have ⟨hη_d, hη1⟩ := contDiff_infty_iff_deriv.mp hη
  have hθ_c := ks_cont hθ; have hη_c := hη.continuous
  have hθ1_c := hθ1.continuous; have hθ2_c := hθ2.continuous; have hη1_c := hη1.continuous
  let g (ε t : ℝ) := (rexp (2 * t / α) / 4) * (α * ‖deriv θ t + ε • deriv η t‖ ^ 2 +
    2 * ⟪θ t + ε • η t, deriv θ t + ε • deriv η t⟫ + (2 / α) * ‖θ t + ε • η t‖ ^ 2)
  let g' (ε t : ℝ) := (rexp (2 * t / α) / 4) *
    (α * (2 * ⟪deriv θ t + ε • deriv η t, deriv η t⟫) +
      2 * (⟪θ t + ε • η t, deriv η t⟫ + ⟪η t, deriv θ t + ε • deriv η t⟫) +
      (2 / α) * (2 * ⟪θ t + ε • η t, η t⟫))
  have hact : ∀ ε : ℝ,
      finiteNonlocalAction (adamLocalLagrangian α) (θ + ε • η) R = ∫ t in (-R)..R, g ε t :=
    fun ε ↦ intervalIntegral.integral_congr fun t _ ↦ by
      simp [adamLocalLagrangian_timeTranslate, g, (deriv_add (hθ_d t) ((hη_d t).const_smul ε)).trans
        (by rw [deriv_const_smul ε (hη_d t)])]
  have hgd : ∀ t ∈ Ι (-R) R, ∀ ε ∈ ball (0 : ℝ) 1, HasDerivAt (g · t) (g' ε t) ε := fun t _ ε _ ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ θ t + s • η t) (η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (θ t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ deriv θ t + s • deriv η t) (deriv η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (deriv η t)).const_add (deriv θ t)
    exact ((((hasDerivAt_lin_sq _ _ ε).const_mul α).add ((hd0.inner ℝ hd1).const_mul 2)).add
      ((hasDerivAt_lin_sq _ _ ε).const_mul (2 / α))).const_mul _
  simp_rw [hact]; have hmain := hasDerivAt_iint (g := g) (g' := g')
    (by dsimp [g, uncurry]; fun_prop) (by dsimp [g', uncurry]; fun_prop) hgd
  suffices heq : ∫ t in (-R)..R, g' 0 t =
      ∫ σ : ℝ, ⟪-rexp (2 * σ / α) • ((α / 2) • deriv (deriv θ) σ + deriv θ σ), η σ⟫ by
    rwa [heq] at hmain
  let u (t : ℝ) := rexp (2 * t / α) • ((α / 2) • deriv θ t + (1 / 2 : ℝ) • θ t)
  let u' (t : ℝ) := ((2 / α) * rexp (2 * t / α)) • ((α / 2) • deriv θ t + (1 / 2 : ℝ) • θ t) +
    rexp (2 * t / α) • ((α / 2) • deriv (deriv θ) t + (1 / 2 : ℝ) • deriv θ t)
  let el (t : ℝ) := -rexp (2 * t / α) • ((α / 2) • deriv (deriv θ) t + deriv θ t)
  have hpd : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun s : ℝ ↦ ⟪u s, η s⟫) (⟪u t, deriv η t⟫ + ⟪u' t, η t⟫) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ rexp (2 * s / α)) ((2 / α) * rexp (2 * t / α)) t := by
      simpa [mul_comm, mul_one] using (((hasDerivAt_id t).const_mul (2 : ℝ)).div_const α).exp
    exact ((hexp.smul (((hθ1_d t).hasDerivAt.const_smul (α / 2)).add
      ((hθ_d t).hasDerivAt.const_smul (1 / 2 : ℝ)))).inner ℝ (hη_d t).hasDerivAt).congr_deriv
        (by dsimp [u']; rw [add_comm ((2 / α * _) • _)])
  have hint1 : Continuous (fun t ↦ ⟪u t, deriv η t⟫ + ⟪u' t, η t⟫) := by dsimp [u, u']; fun_prop
  have hint2 : Continuous (fun t ↦ ⟪el t, η t⟫) := by dsimp [el]; fun_prop
  have hftc : ∫ t in (-R)..R, (⟪u t, deriv η t⟫ + ⟪u' t, η t⟫) = 0 := by
    rw [iint_ftc hpd hint1]; simp [notMem_support.mp fun hm ↦ (hsupp hm).2.false,
      notMem_support.mp fun hm ↦ (hsupp hm).1.false]
  have hpt : ∀ t : ℝ, g' 0 t = (⟪u t, deriv η t⟫ + ⟪u' t, η t⟫) + ⟪el t, η t⟫ := fun t ↦ by
    have h1 : (2 / α) * (α / 2) = 1 := by field_simp
    have h2 : (2 / α) * (1 / 2 : ℝ) = α⁻¹ := by field_simp
    have halg : u' t + el t = rexp (2 * t / α) • ((1 / 2 : ℝ) • deriv θ t + α⁻¹ • θ t) := by
      ext i; simp only [u', el, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (rexp (2 * t / α) * deriv θ t i) * h1 + (rexp (2 * t / α) * θ t i) * h2
    rw [add_assoc, ← inner_add_left, halg]
    simp only [g', u, zero_smul, add_zero, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (η t) (deriv θ t), div_eq_mul_inv]; ring
  simp_rw [hpt]; rw [iint_add hint1 hint2, hftc, zero_add]
  exact (int_cut_Ioo (by linarith) fun σ hσ ↦ by
    simp [notMem_support.mp fun hm ↦ hσ (hsupp hm)]).symm

private lemma firstVariation_adamNonlocalTerm {d : ℕ} {α : ℝ} {a : ℝ → ℝ} (ha : Continuous a)
    {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d} (hDF : HasFunctionalDerivKernel F DF)
    (hrec : IsWeightedReciprocal α a DF) {θ η : Traj d} (hθ : θ ∈ KinematicSpace d)
    (hη : ContDiff ℝ ∞ η) {R₀ M R : ℝ} (hR₀ : 0 < R₀) (hsupp : support η ⊆ Ioo (-R₀) R₀)
    (hM_pos : 0 < M) (hM : ∀ φ ∈ KinematicSpace d, ∀ ξ σ : ℝ, M < |σ - ξ| → DF φ ξ σ = 0)
    (hR : R₀ + M + 1 ≤ R) :
    HasDerivAt (fun ε : ℝ ↦ finiteNonlocalAction (adamNonlocalTerm α a F) (θ + ε • η) R)
      (∫ σ : ℝ, ⟪-rexp (2 * σ / α) • (a σ • F (timeTranslate σ θ) σ), η σ⟫) 0 := by
  have hR_pos : 0 < R := by linarith
  have hθ_c := ks_cont hθ; have hη_c := hη.continuous
  have hη_ks : η ∈ KinematicSpace d := mem_kinematicSpace_iff.mpr hη
  have hW_c : Continuous (reciprocityWeight α a) := by
    rw [funext (reciprocityWeight_def α a)]; fun_prop
  have hsupp_R : support η ⊆ Ioo (-R) R :=
    fun σ hσ ↦ ⟨by linarith [(hsupp hσ).1], by linarith [(hsupp hσ).2]⟩
  let dF (ε τ ξ : ℝ) := ∫ σ : ℝ, DF (τ • θ + (τ * ε) • η) ξ σ (τ • η σ)
  have hdF_eq : ∀ ε τ ξ : ℝ, dF ε τ ξ = ∫ σ in (-R)..R, DF (τ • θ + (τ * ε) • η) ξ σ (τ • η σ) :=
    fun _ _ _ ↦ int_cut_Ioo (by linarith) fun σ hσ ↦ by
      simp [notMem_support.mp fun hm ↦ hσ (hsupp_R hm)]
  have hdF_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ dF p.1 p.2.1 p.2.2) := by
    simp_rw [hdF_eq]; exact cont_param_int (f := fun p : ℝ × ℝ × ℝ ↦ fun σ ↦
      DF (p.2.1 • θ + (p.2.1 * p.1) • η) p.2.2 σ (p.2.1 • η σ))
      ((cont_df hDF hθ hη_ks (by fun_prop) (by fun_prop) (by fun_prop) continuous_snd).clm_apply
        (by fun_prop)) (-R) R
  let I (ε ξ : ℝ) := ∫ τ in (0 : ℝ)..1, F (τ • timeTranslate ξ (θ + ε • η)) ξ
  let I' (ε ξ : ℝ) := ∫ τ in (0 : ℝ)..1, dF ε τ ξ
  have hI_c : Continuous I.uncurry := cont_param_int
    (f := fun p : ℝ × ℝ ↦ fun τ ↦ F (τ • timeTranslate p.2 (θ + p.1 • η)) p.2)
    (cont_force hDF hθ hη_ks (by fun_prop) continuous_snd (by fun_prop)) 0 1
  have hI'_c : Continuous I'.uncurry := cont_param_int (f := fun p : ℝ × ℝ ↦ fun τ ↦ dF p.1 τ p.2)
    (hdF_c.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))) 0 1
  have hI_d : ∀ ξ ε : ℝ, HasDerivAt (I · ξ) (I' ε ξ) ε := fun ξ ε ↦ by
    refine hasDerivAt_iint (g := fun ε' τ ↦ F (τ • timeTranslate ξ (θ + ε' • η)) ξ)
      (g' := fun ε' τ ↦ dF ε' τ ξ)
      (cont_force hDF hθ hη_ks continuous_fst continuous_snd continuous_const)
      (hdF_c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      fun τ _ ε₁ _ ↦ ?_
    have hsh := hasDerivAt_shifted hDF (mem_ks_smul τ hθ) (mem_ks_smul τ hη_ks) ξ ε₁
    have hfn : (fun ε' : ℝ ↦ F (τ • timeTranslate ξ (θ + ε' • η)) ξ) =
        fun ε' : ℝ ↦ F (timeTranslate ξ (τ • θ + ε' • (τ • η))) ξ := by
      funext ε'; congr 1; funext u; simp [smul_add, smul_smul, mul_comm]
    rw [hfn]; exact hsh.congr_deriv (integral_congr_ae (Eventually.of_forall fun σ ↦ by
      simp [smul_smul, mul_comm]))
  let J (ε ξ : ℝ) := -reciprocityWeight α a ξ * ⟪θ ξ + ε • η ξ, I ε ξ⟫
  let J' (ε ξ : ℝ) := -reciprocityWeight α a ξ * (⟪θ ξ + ε • η ξ, I' ε ξ⟫ + ⟪η ξ, I ε ξ⟫)
  have hlin_c : Continuous (fun p : ℝ × ℝ ↦ θ p.2 + p.1 • η p.2) :=
    (hθ_c.comp continuous_snd).add (continuous_fst.smul (hη_c.comp continuous_snd))
  have hmain := hasDerivAt_iint (g := J) (g' := J') (a := -R) (b := R) (x₀ := 0)
    ((hW_c.neg.comp continuous_snd).mul (hlin_c.inner (𝕜 := ℝ) hI_c))
    ((hW_c.neg.comp continuous_snd).mul
      ((hlin_c.inner (𝕜 := ℝ) hI'_c).add ((hη_c.comp continuous_snd).inner (𝕜 := ℝ) hI_c)))
    fun ξ _ ε _ ↦ (((hasDerivAt_id ε).smul_const (η ξ)).const_add (θ ξ) |>.congr_deriv (by simp)
      |>.inner ℝ (hI_d ξ ε)).const_mul (-reciprocityWeight α a ξ)
  suffices heq : ∫ ξ in (-R)..R, J' 0 ξ =
      ∫ σ : ℝ, ⟪-rexp (2 * σ / α) • (a σ • F (timeTranslate σ θ) σ), η σ⟫ by
    simpa [finiteNonlocalAction, adamNonlocalTerm, J, heq] using hmain
  let V (τ ξ σ : ℝ) : Vec d := τ • DF (τ • θ) σ ξ (θ ξ)
  have hV_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) :=
    continuous_fst.smul ((cont_df0 hDF hθ continuous_fst continuous_snd.snd
      continuous_snd.fst).clm_apply (hθ_c.comp continuous_snd.fst))
  have hV_τ := cont_param_int (f := fun p : ℝ × ℝ ↦ fun τ ↦ V τ p.1 p.2)
    (hV_c.comp (continuous_snd.prodMk continuous_fst)) 0 1
  let H (ξ σ : ℝ) := -reciprocityWeight α a σ * ⟪∫ τ in (0 : ℝ)..1, V τ ξ σ, η σ⟫
  have hH_c : Continuous H.uncurry :=
    (hW_c.neg.comp continuous_snd).mul (hV_τ.inner (𝕜 := ℝ) (hη_c.comp continuous_snd))
  have hJ'0 : ∀ ξ : ℝ, J' 0 ξ =
      (∫ σ in (-R)..R, H ξ σ) + (-reciprocityWeight α a ξ * ⟪I 0 ξ, η ξ⟫) := fun ξ ↦ by
    simp only [J', zero_smul, add_zero, mul_add, real_inner_comm (η ξ) (I 0 ξ)]; congr 1
    simp only [I', hdF_eq, mul_zero, zero_smul, add_zero]
    have hc_p : Continuous (fun p : ℝ × ℝ ↦ DF (p.1 • θ) ξ p.2 (p.1 • η p.2)) :=
      (cont_df0 hDF hθ continuous_fst continuous_const continuous_snd).clm_apply
        (continuous_fst.smul (hη_c.comp continuous_snd))
    have hc_σ := cont_param_int (f := fun σ τ ↦ DF (τ • θ) ξ σ (τ • η σ))
      (hc_p.comp (continuous_snd.prodMk continuous_fst)) 0 1
    rw [iint_swap _ hc_p, real_inner_comm, ← iint_inner_r hc_σ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hc_τ1 : Continuous (fun τ : ℝ ↦ DF (τ • θ) ξ σ (τ • η σ)) :=
      hc_p.comp (continuous_id.prodMk continuous_const)
    have hc_τ2 : Continuous (fun τ : ℝ ↦ V τ ξ σ) :=
      hV_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    rw [← iint_inner_r hc_τ1, ← intervalIntegral.integral_const_mul]
    simp only [H, ← iint_inner_r hc_τ2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [V, map_smul, inner_smul_left, RCLike.conj_to_real]
    have hr := hrec (τ • θ) (mem_ks_smul τ hθ) ξ σ (θ ξ) (η σ)
    rw [real_inner_comm _ (θ ξ), real_inner_comm _ (η σ)] at hr; linear_combination -τ * hr
  have ht2_c := cont_param_int (f := fun ξ σ ↦ H ξ σ) hH_c (-R) R
  have ht2'_c := cont_param_int (f := fun σ ξ ↦ H ξ σ)
    (hH_c.comp (continuous_snd.prodMk continuous_fst)) (-R) R
  have ht1_c : Continuous (fun ξ ↦ -reciprocityWeight α a ξ * ⟪I 0 ξ, η ξ⟫) :=
    hW_c.neg.mul (Continuous.inner (𝕜 := ℝ) (hI_c.uncurry_left 0) hη_c)
  simp_rw [hJ'0]; rw [iint_add ht2_c ht1_c, iint_swap H hH_c, ← iint_add ht2'_c ht1_c]
  have hcoll : ∀ σ ∈ uIcc (-R) R,
      (∫ ξ in (-R)..R, H ξ σ) + (-reciprocityWeight α a σ * ⟪I 0 σ, η σ⟫) =
        ⟪-rexp (2 * σ / α) • (a σ • F (timeTranslate σ θ) σ), η σ⟫ := fun σ _ ↦ by
    by_cases hσ_in : σ ∈ support η
    · have hσ_abs : |σ| < R₀ := abs_lt.mpr (hsupp hσ_in)
      have hc_ξ : Continuous (fun ξ : ℝ ↦ ∫ τ in (0 : ℝ)..1, V τ ξ σ) :=
        hV_τ.comp (continuous_id.prodMk continuous_const)
      have hH_int : ∫ ξ in (-R)..R, H ξ σ =
          -reciprocityWeight α a σ * ⟪∫ τ in (0 : ℝ)..1, ∫ ξ in (-R)..R, V τ ξ σ, η σ⟫ := by
        rw [show (∫ ξ in (-R)..R, H ξ σ) = -reciprocityWeight α a σ *
          ∫ ξ in (-R)..R, ⟪∫ τ in (0 : ℝ)..1, V τ ξ σ, η σ⟫ from
            intervalIntegral.integral_const_mul _ _, iint_inner_r hc_ξ,
          iint_swap (fun ξ τ ↦ V τ ξ σ)
            (hV_c.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))]
      have hcut : ∀ τ : ℝ, ∫ ξ in (-R)..R, V τ ξ σ = τ • ∫ ξ : ℝ, DF (τ • θ) σ ξ (θ ξ) := fun τ ↦ by
        simp only [V, intervalIntegral.integral_smul]; congr 1
        exact (int_cut_zero hR_pos fun ξ hξ ↦ by
          have htri : |ξ| ≤ |ξ - σ| + |σ| := by simpa using abs_sub_le ξ σ 0
          rw [hM (τ • θ) (mem_ks_smul τ hθ) σ ξ (by linarith), zero_apply]).symm
      have hFc : Continuous (fun τ : ℝ ↦ F (τ • timeTranslate σ θ) σ) := by
        simpa [zero_smul] using cont_force hDF hθ hη_ks (c₁ := fun _ ↦ 0)
          continuous_const continuous_id continuous_const
      have hVc := cont_param_int (f := fun τ ξ ↦ V τ ξ σ)
        (hV_c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) (-R) R
      have hI0 : I 0 σ = ∫ τ in (0 : ℝ)..1, F (τ • timeTranslate σ θ) σ := by
        simp [I, zero_smul]
      rw [hH_int, hI0, ← mul_add, ← inner_add_left, add_comm (∫ τ in (0 : ℝ)..1, _),
        ← iint_add hFc hVc]
      have hsum : (∫ τ in (0 : ℝ)..1, (F (τ • timeTranslate σ θ) σ + ∫ ξ in (-R)..R, V τ ξ σ)) =
          F (timeTranslate σ θ) σ :=
        (intervalIntegral.integral_congr fun τ _ ↦ by rw [hcut τ]).trans
          (nonlocal_homotopy_collapse hDF hθ σ)
      rw [hsum]; simp only [reciprocityWeight, inner_smul_left, RCLike.conj_to_real]; ring
    · simp [H, notMem_support.mp hσ_in]
  rw [intervalIntegral.integral_congr hcoll]
  exact (int_cut_Ioo (by linarith) fun σ hσ ↦ by
    simp [notMem_support.mp fun hm ↦ hσ (hsupp_R hm)]).symm

/-- Exact limiting first variation of the full Adam-type nonlocal action as `R → ∞`. -/
theorem tendsto_deriv_adamNonlocalAction {d : ℕ} {α : ℝ} (hα : 0 < α) {a : ℝ → ℝ}
    (ha : Continuous a) {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d}
    (hDF : HasFunctionalDerivKernel F DF) (hrec : IsWeightedReciprocal α a DF)
    {θ η : Traj d} (hθ : θ ∈ KinematicSpace d) (hη_smooth : ContDiff ℝ ∞ η)
    (hη_supp : HasCompactSupport η) :
    Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦
        finiteNonlocalAction (adamNonlocalLagrangian α a F) (θ + ε • η) R) 0) atTop
      (𝓝 (∫ σ : ℝ, ⟪-rexp (2 * σ / α) •
        ((α / 2) • deriv (deriv θ) σ + deriv θ σ + a σ • F (timeTranslate σ θ) σ), η σ⟫)) := by
  obtain ⟨M, hM_pos, hM⟩ := hDF.2.2.1; obtain ⟨K, hK⟩ := hη_supp.isBounded.subset_ball (0 : ℝ)
  set R₀ := max K 1; have hR₀_pos : 0 < R₀ := lt_max_of_lt_right zero_lt_one
  have hsupp : support η ⊆ Ioo (-R₀) R₀ := fun σ hσ ↦ by
    have hb := ball_subset_ball (le_max_left K 1) (hK (subset_tsupport η hσ))
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at hb
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (R₀ + M + 1)] with R hR
  have hsupp_R : support η ⊆ Ioo (-R) R :=
    fun σ hσ ↦ ⟨by linarith [(hsupp hσ).1], by linarith [(hsupp hσ).2]⟩
  have hloc := firstVariation_adamLocalLagrangian hα.ne' hθ hη_smooth (by linarith) hsupp_R
  have hnl := firstVariation_adamNonlocalTerm ha hDF hrec hθ hη_smooth hR₀_pos hsupp hM_pos hM hR
  have hsplit : (fun ε : ℝ ↦ finiteNonlocalAction (adamNonlocalLagrangian α a F) (θ + ε • η) R) =
      (fun ε : ℝ ↦ finiteNonlocalAction (adamLocalLagrangian α) (θ + ε • η) R) +
        fun ε : ℝ ↦ finiteNonlocalAction (adamNonlocalTerm α a F) (θ + ε • η) R := by
    funext ε; simp only [Pi.add_apply, finiteNonlocalAction_def, adamNonlocalLagrangian_eq_add]
    have hφ := mem_ks_add hθ (mem_ks_smul ε (mem_kinematicSpace_iff.mpr hη_smooth))
    have hφ_c := ks_cont hφ; have hφ1_c := ks_cont (mem_ks_deriv hφ)
    have hFp : Continuous (fun p : ℝ × ℝ ↦ F (p.2 • timeTranslate p.1 (θ + ε • η)) p.1) := by
      simpa [zero_smul] using cont_force hDF hφ (mem_ks_zero d)
        (c₁ := fun _ ↦ 0) continuous_const continuous_snd continuous_fst
    have hLc : Continuous (fun t : ℝ ↦ adamLocalLagrangian α (timeTranslate t (θ + ε • η)) t) := by
      simp_rw [adamLocalLagrangian_timeTranslate]; fun_prop
    have hi := cont_param_int (f := fun t τ ↦ F (τ • timeTranslate t (θ + ε • η)) t) hFp 0 1
    have hWc : Continuous (reciprocityWeight α a) := by
      rw [funext (reciprocityWeight_def α a)]; fun_prop
    exact iint_add hLc (hWc.neg.mul ((hφ_c.comp (continuous_id.add
      (continuous_const (y := (0 : ℝ))))).inner (𝕜 := ℝ) hi)) (-R) R
  rw [hsplit, (hloc.add hnl).deriv]
  set v1 := deriv θ; set v2 := deriv (deriv θ); set v3 := fun σ : ℝ ↦ F (timeTranslate σ θ) σ
  have hv1 := ks_cont (mem_ks_deriv hθ); have hv2 := ks_cont (mem_ks_deriv (mem_ks_deriv hθ))
  have hη_c := hη_smooth.continuous
  have hv3 : Continuous v3 := by
    simpa [v3, zero_smul, one_smul] using cont_force hDF hθ (mem_ks_zero d)
      (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ 1) continuous_const continuous_const continuous_id
  let f1 (σ : ℝ) := ⟪-rexp (2 * σ / α) • ((α / 2) • v2 σ + v1 σ), η σ⟫
  let f2 (σ : ℝ) := ⟪-rexp (2 * σ / α) • (a σ • v3 σ), η σ⟫
  have hf1 : Integrable f1 volume := (by dsimp [f1]; fun_prop : Continuous f1)
    |>.integrable_of_hasCompactSupport (hη_supp.mono (support_subset_iff'.mpr fun σ h0 ↦ by
      dsimp only [f1]; simp [notMem_support.mp h0]))
  have hf2 : Integrable f2 volume := (by dsimp [f2]; fun_prop : Continuous f2)
    |>.integrable_of_hasCompactSupport (hη_supp.mono (support_subset_iff'.mpr fun σ h0 ↦ by
      dsimp only [f2]; simp [notMem_support.mp h0]))
  symm; rw [← integral_add hf1 hf2]; exact integral_congr_ae (Eventually.of_forall fun σ ↦ by
    simp only [f1, f2, v1, v2, v3, ← inner_add_left, smul_add, neg_smul])

/-- Variational generation of the second-order damped nonlocal equation from
`adamNonlocalLagrangian` under weighted reciprocity. -/
theorem adamNonlocalLagrangian_stationarity_iff {d : ℕ} {α : ℝ} (hα : 0 < α) {a : ℝ → ℝ}
    (ha : Continuous a) {F : Traj d → ℝ → Vec d} {DF : Traj d → ℝ → ℝ → Op d}
    (hDF : HasFunctionalDerivKernel F DF) (hrec : IsWeightedReciprocal α a DF)
    {θ : Traj d} (hθ : θ ∈ KinematicSpace d) :
    (∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
        Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦
          finiteNonlocalAction (adamNonlocalLagrangian α a F) (θ + ε • η) R) 0) atTop (𝓝 0)) ↔
      ∀ t : ℝ, (α / 2) • deriv (deriv θ) t + deriv θ t + a t • F (timeTranslate t θ) t = 0 := by
  set v1 := deriv θ; set v2 := deriv (deriv θ); set v3 := fun σ : ℝ ↦ F (timeTranslate σ θ) σ
  let ψ : Traj d := fun σ ↦ -rexp (2 * σ / α) • ((α / 2) • v2 σ + v1 σ + a σ • v3 σ)
  have hv1 := ks_cont (mem_ks_deriv hθ); have hv2 := ks_cont (mem_ks_deriv (mem_ks_deriv hθ))
  have hv3 : Continuous v3 := by
    simpa [v3, zero_smul, one_smul] using cont_force hDF hθ (mem_ks_zero d)
      (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ 1) continuous_const continuous_const continuous_id
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hiff : (∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
        Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦
          finiteNonlocalAction (adamNonlocalLagrangian α a F) (θ + ε • η) R) 0) atTop (𝓝 0)) ↔
      ∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η → ∫ σ : ℝ, ⟪ψ σ, η σ⟫ = 0 :=
    forall₃_congr fun η hη_sm hη_sp ↦ by
      have ht := tendsto_deriv_adamNonlocalAction hα ha hDF hrec hθ hη_sm hη_sp
      exact ⟨fun h0 ↦ tendsto_nhds_unique ht h0, fun h0 ↦ h0 ▸ ht⟩
  rw [hiff, integral_inner_testFun_eq_zero_iff hψ_cont]
  exact forall_congr' fun t ↦ smul_eq_zero_iff_right (neg_ne_zero.mpr (exp_ne_zero _))

/-! ### 4. Finite-Dimensional Poincaré Homotopy Lemma -/

/-- Straight-line Poincaré homotopy potential `f(x) = ∫_0^1 ⟪x, Λ(τ • x)⟫ dτ`. -/
def poincarePotential {d : ℕ} (Λ : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ⟪x, Λ (τ • x)⟫

/-- Unfolding equation for `poincarePotential`. -/
theorem poincarePotential_def {d : ℕ} (Λ : Vec d → Vec d) (x : Vec d) :
    poincarePotential Λ x = ∫ τ in (0 : ℝ)..1, ⟪x, Λ (τ • x)⟫ := rfl

@[simp, grind =] theorem poincarePotential_zero {d : ℕ} (Λ : Vec d → Vec d) :
    poincarePotential Λ 0 = 0 := by simp [poincarePotential]

private lemma hasFDerivAt_poincare {d : ℕ} {Λ : Vec d → Vec d} (hΛ : ContDiff ℝ 1 Λ) (x : Vec d) :
    HasFDerivAt (poincarePotential Λ)
      (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun y ↦ ⟪y, Λ (τ • y)⟫) x) x :=
  intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun y τ ↦ ⟪y, Λ (τ • y)⟫) (x₀ := x) (a := 0) (b := 1) univ_mem
    (contDiff_fst.inner ℝ (hΛ.comp (contDiff_snd.smul contDiff_fst))).contDiffOn

/-- Directional Fréchet derivative decomposition of `poincarePotential Λ`. -/
theorem fderiv_poincarePotential_apply {d : ℕ} {Λ : Vec d → Vec d} (hΛ : ContDiff ℝ 1 Λ)
    (x v : Vec d) : fderiv ℝ (poincarePotential Λ) x v =
      (∫ τ in (0 : ℝ)..1, ⟪v, Λ (τ • x)⟫) + ∫ τ in (0 : ℝ)..1, τ * ⟪x, fderiv ℝ Λ (τ • x) v⟫ := by
  let g (y : Vec d) (τ : ℝ) := ⟪y, Λ (τ • y)⟫
  have hg_sm : ContDiff ℝ 1 g.uncurry :=
    contDiff_fst.inner ℝ (hΛ.comp (contDiff_snd.smul contDiff_fst))
  have hc : Continuous (fun τ : ℝ ↦ fderiv ℝ (g · τ) x) :=
    (ContDiff.fderiv (n := 0) (f := fun τ y ↦ g y τ) (g := fun _ ↦ x)
      (hg_sm.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const
      (zero_add (1 : WithTop ℕ∞)).le).continuous
  rw [(hasFDerivAt_poincare hΛ x).fderiv, eval_iint hc v 0 1]
  have hpt : ∀ τ : ℝ, fderiv ℝ (g · τ) x v = ⟪v, Λ (τ • x)⟫ + τ * ⟪x, fderiv ℝ Λ (τ • x) v⟫ :=
    fun τ ↦ by
      have hd := (hΛ.differentiable one_ne_zero (τ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul τ)
      have hg_fd : HasFDerivAt (g · τ) _ x := (hasFDerivAt_id x).inner ℝ hd
      rw [hg_fd.fderiv]; simp [fderivInnerCLM_apply, inner_smul_right]; ring
  simp_rw [hpt]; have hΛ_c := hΛ.continuous; have hdf_c := hΛ.continuous_fderiv one_ne_zero
  exact iint_add (by fun_prop) (by fun_prop) 0 1

/-- Finite-dimensional Poincaré lemma: a `C^1` vector field with symmetric Fréchet derivative is the
Riesz gradient of `poincarePotential Λ`. -/
theorem gradient_poincarePotential {d : ℕ} {Λ : Vec d → Vec d} (hΛ : ContDiff ℝ 1 Λ)
    (hsym : ∀ y u v : Vec d, ⟪u, fderiv ℝ Λ y v⟫ = ⟪v, fderiv ℝ Λ y u⟫) (x : Vec d) :
    gradient (poincarePotential Λ) x = Λ x := by
  apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_poincare hΛ x).differentiableAt.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [toDual_apply_apply, fderiv_poincarePotential_apply hΛ x v]
  have hΛ_c := hΛ.continuous; have hdf_c := hΛ.continuous_fderiv one_ne_zero
  have hc1 : Continuous (fun τ : ℝ ↦ ⟪v, Λ (τ • x)⟫) := by fun_prop
  have hc2 : Continuous (fun τ : ℝ ↦ τ * ⟪x, fderiv ℝ Λ (τ • x) v⟫) := by fun_prop
  rw [← iint_add hc1 hc2 0 1]
  have hhd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * ⟪Λ (s • x), v⟫)
      (⟪v, Λ (τ • x)⟫ + τ * ⟪x, fderiv ℝ Λ (τ • x) v⟫) τ := fun τ _ ↦ by
    have hdc : HasDerivAt (fun s : ℝ ↦ s • x) x τ := by simpa using (hasDerivAt_id τ).smul_const x
    have hdΛ := (hΛ.differentiable one_ne_zero (τ • x)).hasFDerivAt.comp_hasDerivAt τ hdc
    refine ((hasDerivAt_id τ).mul (hdΛ.inner ℝ (hasDerivAt_const τ v))).congr_deriv ?_
    rw [hsym (τ • x) x v, real_inner_comm (Λ (τ • x)) v, real_inner_comm v (fderiv ℝ Λ (τ • x) x)]
    simp
  rw [iint_ftc hhd (hc1.add hc2)]; simp

/-! ### 5. Nonlinear Adam-Like Reciprocity Witness and Strict-Adam Causal Obstruction -/

/-- Canonical smooth even bump function `χ : ℝ → ℝ` equal to `1` on `[-1, 1]` and supported in
`(-2, 2)`. -/
def evenBump : ℝ → ℝ := (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ))

theorem evenBump_def : evenBump = (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) := rfl

/-- Smoothness (`C^∞`) of `evenBump`. -/
theorem contDiff_evenBump : ContDiff ℝ ∞ evenBump := ContDiffBump.contDiff _

/-- Compact support of `evenBump`. -/
theorem hasCompactSupport_evenBump : HasCompactSupport evenBump := ContDiffBump.hasCompactSupport _

/-- Even symmetry `evenBump (-u) = evenBump u`. -/
theorem evenBump_neg (u : ℝ) : evenBump (-u) = evenBump u := ContDiffBump.neg _ u

/-- Strict positivity of the total mass `∫ u, evenBump u`. -/
theorem integral_evenBump_pos : 0 < ∫ u : ℝ, evenBump u :=
  contDiff_evenBump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_evenBump (fun _ ↦ ContDiffBump.nonneg _) (by
      let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
      change b 0 ≠ 0; rw [b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]; norm_num)

/-- Symmetric smoothed trajectory moment `mSym χ φ = ∫ u : ℝ, χ(u) • φ(-u)`. -/
def mSym {d : ℕ} (χ : ℝ → ℝ) (φ : Traj d) : Vec d := ∫ u : ℝ, χ u • φ (-u)

theorem mSym_def {d : ℕ} (χ : ℝ → ℝ) (φ : Traj d) : mSym χ φ = ∫ u : ℝ, χ u • φ (-u) := rfl

/-- Smooth adaptive normalization map `uNorm ε z = (√(‖z‖^2 + ε^2))⁻¹ • z` (`ε > 0`). -/
def uNorm {d : ℕ} (ε : ℝ) (z : Vec d) : Vec d := (sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • z

theorem uNorm_def {d : ℕ} (ε : ℝ) (z : Vec d) : uNorm ε z = (sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • z := rfl

/-- Explicit symmetric Fréchet derivative operator of `uNorm ε` at `z`. -/
def uNormDeriv {d : ℕ} (ε : ℝ) (z : Vec d) : Op d :=
  (sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (Vec d) -
    (((sqrt (‖z‖ ^ 2 + ε ^ 2)) ^ 3)⁻¹ • innerSL ℝ z).smulRight z

theorem uNormDeriv_def {d : ℕ} (ε : ℝ) (z : Vec d) : uNormDeriv ε z =
    (sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (Vec d) -
      (((sqrt (‖z‖ ^ 2 + ε ^ 2)) ^ 3)⁻¹ • innerSL ℝ z).smulRight z := rfl

private lemma sqrt_norm_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Vec d) :
    0 < sqrt (‖z‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr (by positivity)

private lemma uNormDeriv_apply {d : ℕ} (ε : ℝ) (z v : Vec d) :
    uNormDeriv ε z v = (sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • v -
      (((sqrt (‖z‖ ^ 2 + ε ^ 2)) ^ 3)⁻¹ * ⟪z, v⟫) • z := by simp [uNormDeriv]

private lemma hasFDerivAt_uNorm {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Vec d) :
    HasFDerivAt (uNorm ε) (uNormDeriv ε z) z := by
  have hr := sqrt_norm_pos hε z
  have hsqrt := (hasDerivAt_sqrt (by positivity : ‖z‖ ^ 2 + ε ^ 2 ≠ 0)).comp_hasFDerivAt z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2))
  refine (((hasDerivAt_inv hr.ne').comp_hasFDerivAt z hsqrt).smul (hasFDerivAt_id z)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; rw [uNormDeriv_apply]; dsimp only [Function.comp_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, id_eq]
  have hne := hr.ne'; field_simp [hne]; ring

private lemma uNormDeriv_symm {d : ℕ} (ε : ℝ) (z u v : Vec d) :
    ⟪u, uNormDeriv ε z v⟫ = ⟪v, uNormDeriv ε z u⟫ := by
  rw [uNormDeriv_apply, uNormDeriv_apply]; simp only [inner_sub_right, inner_smul_right]
  rw [real_inner_comm u v, real_inner_comm z v, real_inner_comm u z]; ring

private lemma continuous_uNorm {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (uNorm ε : Vec d → Vec d) :=
  ((by fun_prop : Continuous fun z : Vec d ↦ sqrt (‖z‖ ^ 2 + ε ^ 2)).inv₀
    fun z ↦ (sqrt_norm_pos hε z).ne').smul continuous_id

private lemma continuous_uNormDeriv {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (uNormDeriv ε : Vec d → Op d) := by
  have hr : Continuous (fun z : Vec d ↦ sqrt (‖z‖ ^ 2 + ε ^ 2)) := by fun_prop
  have hne : ∀ z : Vec d, sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := fun z ↦ (sqrt_norm_pos hε z).ne'
  have hf := ((hr.pow 3).inv₀ fun z ↦ pow_ne_zero 3 (hne z)).smul
    (innerSL ℝ (E := Vec d)).continuous
  exact ((hr.inv₀ hne).smul continuous_const).sub
    (((ContinuousLinearMap.smulRightL ℝ (Vec d) (Vec d)).continuous.comp hf).clm_apply
      continuous_id)

/-- Strictly positive damping-compensating modulation `a(t) = exp(-2 * t / α)`. -/
def adamLikeWeight (α t : ℝ) : ℝ := rexp (-2 * t / α)

theorem adamLikeWeight_def (α t : ℝ) : adamLikeWeight α t = rexp (-2 * t / α) := rfl

@[simp] private lemma rw_adamLike (α t : ℝ) : reciprocityWeight α (adamLikeWeight α) t = 1 := by
  simp only [reciprocityWeight, adamLikeWeight, ← exp_add]; ring_nf; exact exp_zero

private lemma eb_zero (u : ℝ) (hu : 2 ≤ |u|) : evenBump u = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq] using hu)

/-- Nonlinear, genuinely nonlocal Adam-inspired force field built from temporal smoothing by
`evenBump` and adaptive moment normalization `uNorm 1`. -/
def adamLikeReciprocalForce {d : ℕ} (α : ℝ) (φ : Traj d) (t : ℝ) : Vec d :=
  (reciprocityWeight α (adamLikeWeight α) t)⁻¹ •
    ∫ w : ℝ, evenBump w • uNorm 1 (mSym evenBump (timeTranslate w φ))

theorem adamLikeReciprocalForce_def {d : ℕ} (α : ℝ) (φ : Traj d) (t : ℝ) :
    adamLikeReciprocalForce α φ t = (reciprocityWeight α (adamLikeWeight α) t)⁻¹ •
      ∫ w : ℝ, evenBump w • uNorm 1 (mSym evenBump (timeTranslate w φ)) := rfl

/-- Functional-derivative operator kernel of `adamLikeReciprocalForce`. -/
def adamLikeReciprocalKernel {d : ℕ} (α : ℝ) (φ : Traj d) (ξ σ : ℝ) : Op d :=
  (reciprocityWeight α (adamLikeWeight α) ξ)⁻¹ • ∫ s : ℝ,
    (evenBump (s - ξ) * evenBump (s - σ)) • uNormDeriv 1 (mSym evenBump (timeTranslate s φ))

/-- Unfolding equation for `adamLikeReciprocalKernel`. -/
theorem adamLikeReciprocalKernel_def {d : ℕ} (α : ℝ) (φ : Traj d) (ξ σ : ℝ) :
    adamLikeReciprocalKernel α φ ξ σ =
      (reciprocityWeight α (adamLikeWeight α) ξ)⁻¹ • ∫ s : ℝ,
        (evenBump (s - ξ) * evenBump (s - σ)) • uNormDeriv 1 (mSym evenBump (timeTranslate s φ)) :=
  rfl

/-- Weighted reciprocity holds for `adamLikeReciprocalKernel`. -/
theorem isWeightedReciprocal_adamLikeReciprocalKernel {d : ℕ} (α : ℝ) :
    IsWeightedReciprocal α (adamLikeWeight α) (adamLikeReciprocalKernel (d := d) α) := by
  intro θ _ ξ σ u v; simp only [adamLikeReciprocalKernel, rw_adamLike, inv_one, one_smul, one_mul]
  have hfn : (fun s : ℝ ↦ (evenBump (s - σ) * evenBump (s - ξ)) •
      uNormDeriv 1 (mSym evenBump (timeTranslate s θ))) = fun s : ℝ ↦
        (evenBump (s - ξ) * evenBump (s - σ)) •
          uNormDeriv 1 (mSym evenBump (timeTranslate s θ)) := by funext s; rw [mul_comm]
  rw [hfn]; set L : ℝ → Op d := fun s ↦
    (evenBump (s - ξ) * evenBump (s - σ)) • uNormDeriv 1 (mSym evenBump (timeTranslate s θ))
  by_cases hint : Integrable L volume
  · have hev : ∀ x y : Vec d, ⟪x, (∫ s : ℝ, L s) y⟫ = ∫ s : ℝ, ⟪x, L s y⟫ := fun x y ↦ by
      have h1 := ((ContinuousLinearMap.apply ℝ (Vec d) y).integral_comp_comm hint).symm
      change ⟪x, (ContinuousLinearMap.apply ℝ _ y) (∫ s, L s)⟫ = _
      rw [h1, real_inner_comm, ← int_inner_r
        ((ContinuousLinearMap.apply ℝ (Vec d) y).integrable_comp hint) x]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hev u v, hev v u]; exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp only [L, smul_apply, inner_smul_right, uNormDeriv_symm])
  · simp [integral_undef hint]

/-- Functional differentiability `HasFunctionalDerivKernel` for `adamLikeReciprocalForce`. -/
theorem hasFunctionalDerivKernel_adamLikeReciprocalForce {d : ℕ} (α : ℝ) :
    HasFunctionalDerivKernel (adamLikeReciprocalForce (d := d) α)
      (adamLikeReciprocalKernel (d := d) α) := by
  have hχ_c := contDiff_evenBump.continuous
  have hχ_prod : ∀ ξ σ s : ℝ, 4 < |σ - ξ| → evenBump (s - ξ) * evenBump (s - σ) = 0 :=
    fun ξ σ s hgt ↦ by
      have htri := abs_sub_le σ s ξ; rw [abs_sub_comm σ s] at htri
      by_cases h1 : 2 ≤ |s - ξ|; · simp [eb_zero (s - ξ) h1]
      · simp [eb_zero (s - σ) (by linarith)]
  have hm_eq : ∀ ψ : Traj d, mSym evenBump ψ = ∫ u in (-2 : ℝ)..2, evenBump u • ψ (-u) :=
    fun ψ ↦ int_cut_zero two_pos fun u hu ↦ by simp [eb_zero u hu]
  have hm1 : ∀ {φ : Traj d}, φ ∈ KinematicSpace d →
      Continuous (fun s : ℝ ↦ mSym evenBump (timeTranslate s φ)) := fun hφ ↦ by
    have hφ_c := ks_cont hφ; simp_rw [hm_eq, timeTranslate_apply]
    exact cont_param_int (f := fun s u ↦ evenBump u • _) (by fun_prop) (-2) 2
  have hm_lin : ∀ {φ ψ : Traj d}, φ ∈ KinematicSpace d → ψ ∈ KinematicSpace d → ∀ c₁ c₂ s : ℝ,
      mSym evenBump (timeTranslate s (c₁ • φ + c₂ • ψ)) =
        c₁ • mSym evenBump (timeTranslate s φ) + c₂ • mSym evenBump (timeTranslate s ψ) :=
    fun hφ hψ c₁ c₂ s ↦ by
      have hφ_c := ks_cont hφ; have hψ_c := ks_cont hψ
      simp only [hm_eq, timeTranslate_add, timeTranslate_smul, Pi.add_apply, Pi.smul_apply,
        timeTranslate_apply, smul_add]
      rw [iint_add (by fun_prop) (by fun_prop), ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_smul]
      congr 1 <;> exact intervalIntegral.integral_congr fun _ _ ↦ smul_comm _ _ _
  have hm_c : ∀ {X : Type} [TopologicalSpace X] {φ ψ : Traj d} {c₁ c₂ t : X → ℝ},
      φ ∈ KinematicSpace d → ψ ∈ KinematicSpace d → Continuous c₁ → Continuous c₂ → Continuous t →
      Continuous (fun x : X ↦ mSym evenBump (timeTranslate (t x) (c₁ x • φ + c₂ x • ψ))) :=
    fun hφ hψ hc₁ hc₂ ht ↦ by
      simp_rw [hm_lin hφ hψ]; exact (hc₁.smul ((hm1 hφ).comp ht)).add (hc₂.smul ((hm1 hψ).comp ht))
  have hF_cut : ∀ (ψ : Traj d) (ξ : ℝ), adamLikeReciprocalForce α (timeTranslate ξ ψ) ξ =
      ∫ w in (-2 : ℝ)..2, evenBump w • uNorm 1 (mSym evenBump (timeTranslate (ξ + w) ψ)) :=
    fun ψ ξ ↦ by
      simp only [adamLikeReciprocalForce, rw_adamLike, inv_one, one_smul,
        timeTranslate_timeTranslate]
      exact int_cut_zero two_pos fun w hw ↦ by simp [eb_zero w hw]
  have hK_cut : ∀ (ψ : Traj d) (ξ σ : ℝ), adamLikeReciprocalKernel α ψ ξ σ = ∫ w in (-2 : ℝ)..2,
      (evenBump w * evenBump (ξ + w - σ)) •
        uNormDeriv 1 (mSym evenBump (timeTranslate (ξ + w) ψ)) := fun ψ ξ σ ↦ by
    simp only [adamLikeReciprocalKernel, rw_adamLike, inv_one, one_smul]
    rw [← integral_add_left_eq_self (μ := volume) _ ξ]; simp only [add_sub_cancel_left]
    exact int_cut_zero two_pos fun w hw ↦ by simp [eb_zero w hw]
  have huN_c := continuous_uNorm (d := d) zero_lt_one
  have huND_c := continuous_uNormDeriv (d := d) zero_lt_one
  refine ⟨fun φ hφ ψ hψ ↦ ?_, fun φ hφ ψ hψ ↦ ?_, ⟨4, by norm_num, fun _ _ ξ σ hgt ↦
    by simp [adamLikeReciprocalKernel, hχ_prod ξ σ _ hgt]⟩, fun φ hφ ψ hψ ξ ↦ ?_⟩
  · simp_rw [hF_cut]; exact cont_param_int (f := fun p : ℝ × ℝ × ℝ ↦ fun w ↦
      evenBump w • uNorm 1 (mSym evenBump (timeTranslate (p.2.2 + w) (p.1 • φ + p.2.1 • ψ))))
      ((hχ_c.comp continuous_snd).smul
        (huN_c.comp (hm_c hφ hψ (by fun_prop) (by fun_prop) (by fun_prop)))) (-2) 2
  · simp_rw [hK_cut]; exact cont_param_int (f := fun q : ℝ × ℝ × ℝ × ℝ ↦ fun w ↦
      (evenBump w * evenBump (q.2.2.1 + w - q.2.2.2)) •
        uNormDeriv 1 (mSym evenBump (timeTranslate (q.2.2.1 + w) (q.1 • φ + q.2.1 • ψ))))
      (((hχ_c.comp continuous_snd).mul (hχ_c.comp (by fun_prop))).smul
        (huND_c.comp (hm_c hφ hψ (by fun_prop) (by fun_prop) (by fun_prop)))) (-2) 2
  · have hψ_c := ks_cont hψ
    have hm0_c := (hm1 hφ).comp ((continuous_const (y := ξ)).add continuous_id)
    have hm1_c := (hm1 hψ).comp ((continuous_const (y := ξ)).add continuous_id)
    have hm_add : ∀ s δ : ℝ, mSym evenBump (timeTranslate s (φ + δ • ψ)) =
        mSym evenBump (timeTranslate s φ) + δ • mSym evenBump (timeTranslate s ψ) := fun s δ ↦ by
      simpa [one_smul] using hm_lin hφ hψ 1 δ s
    let g (δ w : ℝ) := evenBump w • uNorm 1
      (mSym evenBump (timeTranslate (ξ + w) φ) + δ • mSym evenBump (timeTranslate (ξ + w) ψ))
    let g' (δ w : ℝ) := evenBump w • uNormDeriv 1
      (mSym evenBump (timeTranslate (ξ + w) φ) + δ • mSym evenBump (timeTranslate (ξ + w) ψ))
        (mSym evenBump (timeTranslate (ξ + w) ψ))
    have hlin_c : Continuous (fun p : ℝ × ℝ ↦ mSym evenBump (timeTranslate (ξ + p.2) φ) +
        p.1 • mSym evenBump (timeTranslate (ξ + p.2) ψ)) :=
      (hm0_c.comp continuous_snd).add (continuous_fst.smul (hm1_c.comp continuous_snd))
    simp_rw [hF_cut, hm_add]
    refine (hasDerivAt_iint (g := g) (g' := g')
      ((hχ_c.comp continuous_snd).smul (huN_c.comp hlin_c))
      ((hχ_c.comp continuous_snd).smul ((huND_c.comp hlin_c).clm_apply
        (hm1_c.comp continuous_snd))) fun w _ δ _ ↦
      ((hasFDerivAt_uNorm zero_lt_one _).comp_hasDerivAt δ
        (((hasDerivAt_id δ).smul_const _).const_add _ |>.congr_deriv (by simp))).const_smul
          (evenBump w)).congr_deriv ?_
    set R₁ := |ξ| + 5 with hR₁_def; have hR₁_pos : 0 < R₁ := by positivity
    have hm1_conv : ∀ w ∈ uIcc (-2 : ℝ) 2, mSym evenBump (timeTranslate (ξ + w) ψ) =
        ∫ σ in (-R₁)..R₁, evenBump (ξ + w - σ) • ψ σ := fun w hw ↦ by
      rw [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hw; have hw_abs := abs_le.mpr hw
      have hsub := integral_sub_left_eq_self (fun u : ℝ ↦ evenBump ((ξ + w) - u) • ψ u) volume
        (ξ + w)
      simp only [sub_sub_cancel] at hsub
      change (∫ u : ℝ, evenBump u • ψ ((ξ + w) + -u)) = _; simp_rw [← sub_eq_add_neg]; rw [hsub]
      refine int_cut_zero hR₁_pos fun σ hσ ↦ ?_
      have h1 := abs_sub_le σ (ξ + w) 0; rw [sub_zero, sub_zero, abs_sub_comm σ (ξ + w)] at h1
      simp [eb_zero (ξ + w - σ) (by linarith [hR₁_def, abs_add_le ξ w])]
    have hg'0 : ∫ w in (-2 : ℝ)..2, g' 0 w = ∫ w in (-2 : ℝ)..2, ∫ σ in (-R₁)..R₁,
        (evenBump w * evenBump (ξ + w - σ)) •
          uNormDeriv 1 (mSym evenBump (timeTranslate (ξ + w) φ)) (ψ σ) :=
      intervalIntegral.integral_congr fun w hw ↦ by
        simp only [g', zero_smul, add_zero, hm1_conv w hw]
        rw [← (uNormDeriv 1 (mSym evenBump (timeTranslate (ξ + w) φ))).intervalIntegral_comp_comm
          ((by fun_prop : Continuous _).intervalIntegrable (-R₁) R₁),
          ← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun σ _ ↦ by simp [map_smul, smul_smul]
    rw [hg'0, iint_swap (fun w σ ↦ (evenBump w * evenBump (ξ + w - σ)) •
      uNormDeriv 1 (mSym evenBump (timeTranslate (ξ + w) φ)) (ψ σ))
      (((hχ_c.comp continuous_fst).mul (hχ_c.comp (by fun_prop))).smul
        ((huND_c.comp (hm0_c.comp continuous_fst)).clm_apply (hψ_c.comp continuous_snd)))]
    symm; rw [int_cut_Ioo (by linarith : -R₁ ≤ R₁)]
    · refine intervalIntegral.integral_congr fun σ _ ↦ ?_; rw [hK_cut φ ξ σ]
      exact eval_iint ((hχ_c.mul (hχ_c.comp (by fun_prop))).smul (huND_c.comp hm0_c)) (ψ σ) (-2) 2
    · intro σ hσ; have hσ_abs : R₁ ≤ |σ| := not_lt.mp fun hlt ↦ hσ (abs_lt.mp hlt)
      have h0 := abs_sub_le σ ξ 0; rw [sub_zero, sub_zero] at h0
      simp [adamLikeReciprocalKernel, hχ_prod ξ σ _ (by linarith [hR₁_def])]

/-- Non-vacuity witness for the variational Adam-type class (`0 < d`, `0 < α`), exhibiting a smooth
positive modulation `a` and a genuinely nonlinear, nonlocal Adam-like force `F` satisfying
`HasFunctionalDerivKernel`, `IsWeightedReciprocal`, and variational stationarity. -/
theorem exists_nonlinear_adamLike_reciprocal_force {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) :
    ∃ (a : ℝ → ℝ) (F : Traj d → ℝ → Vec d) (DF : Traj d → ℝ → ℝ → Op d),
      Continuous a ∧ (∀ t : ℝ, 0 < a t) ∧
        HasFunctionalDerivKernel F DF ∧ IsWeightedReciprocal α a DF ∧
        (∃ θ ∈ KinematicSpace d,
          F (timeTranslate 0 ((2 : ℝ) • θ)) 0 ≠ (2 : ℝ) • F (timeTranslate 0 θ) 0) ∧
        ∀ θ ∈ KinematicSpace d,
          (∀ η : Traj d, ContDiff ℝ ∞ η → HasCompactSupport η →
            Tendsto (fun R : ℝ ↦ deriv (fun ε : ℝ ↦
              finiteNonlocalAction (adamNonlocalLagrangian α a F) (θ + ε • η) R) 0) atTop (𝓝 0)) ↔
          ∀ t : ℝ, (α / 2) • deriv (deriv θ) t + deriv θ t + a t • F (timeTranslate t θ) t = 0 := by
  have ha : Continuous (adamLikeWeight α) := by rw [funext (adamLikeWeight_def α)]; fun_prop
  have hDF := hasFunctionalDerivKernel_adamLikeReciprocalForce (d := d) α
  have hrec := isWeightedReciprocal_adamLikeReciprocalKernel (d := d) α
  refine ⟨adamLikeWeight α, adamLikeReciprocalForce α, adamLikeReciprocalKernel α, ha,
    fun _ ↦ exp_pos _, hDF, hrec, ?_, fun θ hθ ↦
      adamNonlocalLagrangian_stationarity_iff hα ha hDF hrec hθ⟩
  let e₀ : Vec d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_n : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_n; norm_num at he₀_n
  refine ⟨fun _ ↦ e₀, mem_kinematicSpace_iff.mpr contDiff_const, ?_⟩
  set M := ∫ u : ℝ, evenBump u; have hM : 0 < M := integral_evenBump_pos
  have hm : ∀ c w : ℝ, mSym evenBump (timeTranslate w (c • fun _ : ℝ ↦ e₀)) = (c * M) • e₀ :=
    fun c w ↦ by simp only [mSym, timeTranslate_apply, Pi.smul_apply, ← mul_smul,
      integral_smul_const, mul_comm _ c, integral_const_mul, M]
  have hval : ∀ c : ℝ, adamLikeReciprocalForce α (timeTranslate 0 (c • fun _ ↦ e₀)) 0 =
      (M * (c * M) / sqrt ((c * M) ^ 2 + 1)) • e₀ := fun c ↦ by
    simp only [adamLikeReciprocalForce, rw_adamLike, inv_one, timeTranslate_zero, hm, uNorm,
      norm_smul, Real.norm_eq_abs, he₀_n, mul_one, sq_abs, one_pow, smul_smul, integral_smul_const,
      integral_mul_const, M]; congr 1; ring
  have h1 : adamLikeReciprocalForce α (timeTranslate 0 fun _ ↦ e₀) 0 =
      (M ^ 2 / sqrt (M ^ 2 + 1)) • e₀ := by simpa [one_smul, sq] using hval 1
  rw [hval 2, h1, smul_smul]; intro heq; have hsc := smul_left_injective ℝ he₀_ne heq
  have hs1 : 0 < sqrt (M ^ 2 + 1) := sqrt_pos.mpr (by positivity)
  have hs2 : 0 < sqrt ((2 * M) ^ 2 + 1) := sqrt_pos.mpr (by positivity)
  have hlt := sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hM] :
    M ^ 2 + 1 < (2 * M) ^ 2 + 1)
  rw [div_eq_iff hs2.ne'] at hsc
  have hmul : 2 * (M ^ 2 / sqrt (M ^ 2 + 1)) * sqrt (M ^ 2 + 1) = 2 * M ^ 2 := by
    field_simp [hs1.ne']
  nlinarith [div_pos (sq_pos_of_pos hM) hs1]

/-- Causality of `adamNormalizedForce` on `[0, t]`: trajectories agreeing on `[0, t]` produce
identical normalized moment vectors at time `t`. -/
theorem adamNormalizedForce_eq_of_eqOn_Icc {d : ℕ} (cfg : AdamParams) (f : Vec d → ℝ)
    {θ₁ θ₂ : Traj d} {t : ℝ} (ht : 0 ≤ t) (heq : EqOn θ₁ θ₂ (Icc 0 t)) :
    adamNormalizedForce cfg f θ₁ t = adamNormalizedForce cfg f θ₂ t := by
  have hm1 : adamMoment1 cfg f θ₁ t = adamMoment1 cfg f θ₂ t := by
    rw [adamMoment1_def, adamMoment1_def]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [heq (by rwa [uIcc_of_le ht] at hτ)]
  have hm2 : adamMoment2 cfg f θ₁ t = adamMoment2 cfg f θ₂ t := by
    rw [adamMoment2_def, adamMoment2_def]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [heq (by rwa [uIcc_of_le ht] at hτ)]
  rw [adamNormalizedForce_def, adamNormalizedForce_def, hm1, hm2]

/-- Vanishing of future functional variations for strict continuous-time Adam (`σ > t`). -/
theorem hasDerivAt_adamNormalizedForce_future_zero {d : ℕ} (cfg : AdamParams) (f : Vec d → ℝ)
    (θ η : Traj d) {t : ℝ} (ht : 0 ≤ t) (hfuture : ∀ τ ≤ t, η τ = 0) :
    HasDerivAt (fun s : ℝ ↦ adamNormalizedForce cfg f (θ + s • η) t) 0 0 := by
  have hconst : (fun s : ℝ ↦ adamNormalizedForce cfg f (θ + s • η) t) =
      fun _ : ℝ ↦ adamNormalizedForce cfg f θ t := funext fun s ↦
    adamNormalizedForce_eq_of_eqOn_Icc cfg f ht fun τ hτ ↦ by simp [hfuture τ hτ.2]
  rw [hconst]; exact hasDerivAt_const 0 _

/-- Causal reciprocity obstruction for strict continuous-time Adam: for quadratic objective
`f(x) = ‖x‖^2 / 2` and `adamDefaultParams` around `θ = 0`, future perturbations around `σ = 2`
leave the force at `t = 1` invariant while past perturbations around `t = 1` produce a nonzero
variation at `σ = 2`. -/
theorem strict_adam_causal_asymmetry {d : ℕ} (hd : 0 < d) :
    let f : Vec d → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ∃ η_future η_past : Traj d,
      ContDiff ℝ ∞ η_future ∧ HasCompactSupport η_future ∧
        support η_future = Ioo (3 / 2 : ℝ) (5 / 2) ∧
        ContDiff ℝ ∞ η_past ∧ HasCompactSupport η_past ∧
        support η_past = Ioo (1 / 2 : ℝ) (3 / 2) ∧
        deriv (fun s : ℝ ↦ adamNormalizedForce adamDefaultParams f (0 + s • η_future) 1) 0 = 0 ∧
        deriv (fun s : ℝ ↦ adamNormalizedForce adamDefaultParams f (0 + s • η_past) 2) 0 ≠ 0 := by
  intro f
  have hgrad : ∀ x : Vec d, gradient f x = x := fun x ↦ by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
    have hf_eq : f = fun y ↦ ‖y‖ ^ 2 * (2⁻¹ : ℝ) := by funext y; simp [f, div_eq_mul_inv]
    rw [hf_eq]; exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [toDual_apply_apply])
  let e₀ : Vec d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_n : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_n; norm_num at he₀_n
  let bump (c : ℝ) : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η_fut : Traj d := fun τ ↦ bump 2 τ • e₀; let η_pst : Traj d := fun τ ↦ bump 1 τ • e₀
  have hsupp_b : ∀ c : ℝ, support (fun τ : ℝ ↦ bump c τ • e₀) = Ioo (c - 1 / 2) (c + 1 / 2) :=
    fun c ↦ by
      ext τ; rw [mem_support, smul_ne_zero_iff, ← mem_support, (bump c).support_eq,
        Real.ball_eq_Ioo]; exact and_iff_left he₀_ne
  have hfut_s : support η_fut = Ioo (3 / 2 : ℝ) (5 / 2) := (hsupp_b 2).trans (by norm_num)
  have hpst_s : support η_pst = Ioo (1 / 2 : ℝ) (3 / 2) := (hsupp_b 1).trans (by norm_num)
  refine ⟨η_fut, η_pst, (bump 2).contDiff.smul contDiff_const,
    (bump 2).hasCompactSupport.smul_right, hfut_s, (bump 1).contDiff.smul contDiff_const,
    (bump 1).hasCompactSupport.smul_right, hpst_s,
    (hasDerivAt_adamNormalizedForce_future_zero adamDefaultParams f 0 η_fut zero_le_one fun τ hτ ↦
      notMem_support.mp fun hm ↦ by rw [hfut_s] at hm; linarith [hm.1]).deriv, ?_⟩
  set cfg := adamDefaultParams; set M₁ := adamMoment1 cfg f η_pst 2
  set V₂ := adamMoment2 cfg f η_pst 2; set ε₂ := adamEps cfg 2
  have hε₂ : 0 < ε₂ := by
    simp only [ε₂, adamEps_def, cfg, adamDefaultParams_eps, adamDefaultParams_beta2,
      adamDefaultParams_lr]
    exact mul_pos (by norm_num) (sqrt_pos.mpr
      (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) (by norm_num))))
  have hfs : ∀ s : ℝ, adamNormalizedForce cfg f (0 + s • η_pst) 2 =
      (s / (|s| * sqrt V₂ + ε₂)) • M₁ := fun s ↦ by
    have hm1 : adamMoment1 cfg f (0 + s • η_pst) 2 = s • M₁ := by
      simp only [adamMoment1_def, M₁, zero_add, Pi.smul_apply, hgrad, smul_comm _ s,
        intervalIntegral.integral_smul]
    have hm2 : adamMoment2 cfg f (0 + s • η_pst) 2 = s ^ 2 * V₂ := by
      simp only [adamMoment2_def, V₂, zero_add, Pi.smul_apply, hgrad, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      simp_rw [← mul_assoc, mul_comm _ (s ^ 2), mul_assoc, intervalIntegral.integral_const_mul]
      ring
    rw [adamNormalizedForce_def, hm1, hm2, sqrt_mul (sq_nonneg s), sqrt_sq_eq_abs, smul_smul,
      inv_mul_eq_div]
  have hdp : HasDerivAt (fun s : ℝ ↦ adamNormalizedForce cfg f (0 + s • η_pst) 2)
      (ε₂⁻¹ • M₁) 0 := by
    simp_rw [hfs]; refine HasDerivAt.smul_const ?_ M₁; rw [hasDerivAt_iff_tendsto_slope]
    have hcd : ContinuousAt (fun s : ℝ ↦ (|s| * sqrt V₂ + ε₂)⁻¹) 0 :=
      (((continuous_abs.mul continuous_const).add continuous_const).continuousAt).inv₀
        (by simpa using hε₂.ne')
    refine ((by simpa using hcd.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ ↦ (|s| * sqrt V₂ + ε₂)⁻¹) (𝓝[≠] 0) (𝓝 ε₂⁻¹))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mem_compl_singleton_iff] at hs; simp only [slope_def_field, sub_zero, zero_div]
    field_simp [hs]
  rw [hdp.deriv]; have hβ : (1 / 2 : ℝ) < cfg.beta1 := by simp [cfg]; norm_num
  have hlr : (0 : ℝ) < cfg.lr := by simp [cfg]
  have hκ : 0 < overdampedKappa cfg.beta1 := sqrt_pos.mpr (by simp [cfg]; norm_num)
  have hrate : 0 < momentRate cfg.lr cfg.beta1 := momentRate_pos hlr (by simp [cfg]; norm_num)
  let g (τ : ℝ) := adamKernel cfg.lr cfg.beta1 (2 - τ) * bump 1 τ
  have hM₁_eq : M₁ = (momentRate cfg.lr cfg.beta1 * ∫ τ in (0 : ℝ)..2, g τ) • e₀ := by
    simp only [M₁, adamMoment1_def, η_pst, hgrad, ← mul_smul, intervalIntegral.integral_smul_const,
      g]
  have hg_c : Continuous g := by
    have hk : g = fun τ ↦ (2 / overdampedKappa cfg.beta1) * rexp (-(2 - τ) / cfg.lr) *
        sinh (overdampedKappa cfg.beta1 * (2 - τ) / cfg.lr) * bump 1 τ := by
      funext τ; simp [g, adamKernel_of_gt_half hβ]
    rw [hk]; have hbc := (bump 1).continuous; fun_prop
  have hbs : support (bump 1 : ℝ → ℝ) = Ioo (1 / 2 : ℝ) (3 / 2) := by
    rw [(bump 1).support_eq, Real.ball_eq_Ioo]; dsimp [bump]; norm_num
  have hg_eq : ∫ τ in (0 : ℝ)..2, g τ = ∫ τ : ℝ, g τ :=
    (int_cut_Ioo (by norm_num) fun τ hτ ↦ by
      have hn : (bump 1 : ℝ → ℝ) τ = 0 := notMem_support.mp fun hm ↦ by
        rw [hbs] at hm; exact hτ ⟨by linarith [hm.1], by linarith [hm.2]⟩
      simp [g, hn]).symm
  have hsh : ∀ x : ℝ, 0 < x → 0 < sinh x := fun x hx ↦ by
    rw [sinh_eq]; linarith [exp_lt_exp.mpr (by linarith : -x < x)]
  have hpos : 0 < ∫ τ : ℝ, g τ :=
    hg_c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
      ((bump 1).hasCompactSupport.mono (support_subset_iff'.mpr fun τ h0 ↦
        by simp [g, notMem_support.mp h0]))
      (fun τ ↦ by
        by_cases hm : τ ∈ support (bump 1 : ℝ → ℝ)
        · rw [hbs] at hm; simp only [g, adamKernel_of_gt_half hβ]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le)
            (hsh _ (div_pos (mul_pos hκ (by linarith [hm.2])) hlr)).le) (bump 1).nonneg
        · simp [g, notMem_support.mp hm])
      (by
        have h1 : bump 1 1 = 1 :=
          (bump 1).one_of_mem_closedBall (mem_closedBall_self (by dsimp [bump]; norm_num))
        simp only [g, adamKernel_of_gt_half hβ, h1, mul_one]
        exact (mul_pos (mul_pos (by positivity) (exp_pos _))
          (hsh _ (div_pos (mul_pos hκ (by norm_num)) hlr))).ne')
  rw [hM₁_eq, hg_eq]
  exact smul_ne_zero (inv_ne_zero hε₂.ne') (smul_ne_zero (mul_pos hrate hpos).ne' he₀_ne)

end Papers.arxiv_2602_09101
