module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_08798.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Scalar Logistic Self-Activation Vector Fields and Cusp Bistability

Formalization of the scalar open-loop and proportional-feedback logistic self-activation ODEs and
the exact dimensionless cusp bistability characterization from Ismail Belgacem,
*State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability* (`arXiv:2606.08798`),
covering:

1. **Scalar self-activation open-loop and closed-loop ODE vector fields**:
   `LogisticGRN.selfActOpenLoopField`, `LogisticGRN.selfActClosedLoopField`, derivatives, uniform
   slope upper bound, affine state-shift reduction to open-loop form, global Lipschitz
   well-posedness, and forward invariance of `[0, ∞)`.
2. **Dimensionless cusp bifurcation curves and unconditional open-loop bistability**:
   `LogisticGRN.cuspProbMinus`, `LogisticGRN.cuspProbPlus`, `LogisticGRN.cuspPhiFun`,
   `LogisticGRN.cuspPhiMinus`, `LogisticGRN.cuspPhiPlus`, cusp-point evaluations at `η = 4`,
   monotonicity on `(0, p₋]`, `[p₋, p₊]`, `[p₊, 1)`, boundary limits at `0⁺` and `1⁻`, and the
   exact iff characterization of three equilibria
   (`LogisticGRN.selfActOpenLoop_hasThreeEquilibria_iff`,
   `LogisticGRN.isScalarBistable_selfActOpenLoopField_iff`,
   `LogisticGRN.selfActOpenLoop_exists_three_roots_iff`).

## Main declarations

* `LogisticGRN.selfActOpenLoopField`, `LogisticGRN.selfActOpenLoopField_def`,
  `LogisticGRN.hasDerivAt_selfActOpenLoopField`, `LogisticGRN.deriv_selfActOpenLoopField`,
  `LogisticGRN.selfActOpenLoopField_eq_zero_mem_Ioo`.
* `LogisticGRN.selfActClosedLoopField`, `LogisticGRN.selfActClosedLoopField_def`,
  `LogisticGRN.selfActClosedLoopField_zero_gain`, `LogisticGRN.hasDerivAt_selfActClosedLoopField`,
  `LogisticGRN.deriv_selfActClosedLoopField`, `LogisticGRN.selfActClosedLoopField_deriv_le`,
  `LogisticGRN.selfActClosedLoopField_shift`, `LogisticGRN.selfActClosedLoopField_eq_zero_mem_Ioo`,
  `LogisticGRN.lipschitzWith_selfActClosedLoopField`,
  `LogisticGRN.selfActClosedLoop_nonneg_of_nonneg`,
  `LogisticGRN.existsUnique_selfActClosedLoop_globalSol`.
* `LogisticGRN.cuspProbMinus`, `LogisticGRN.cuspProbPlus`, `LogisticGRN.cuspPhiFun`,
  `LogisticGRN.cuspPhiMinus`, `LogisticGRN.cuspPhiPlus`, `LogisticGRN.cuspProbMinus_four`,
  `LogisticGRN.cuspProbPlus_four`, `LogisticGRN.cuspPhiMinus_four`,
  `LogisticGRN.cuspPhiPlus_four`, `LogisticGRN.cuspProb_Ioo_bounds`,
  `LogisticGRN.cuspPhiMinus_pos`, `LogisticGRN.cuspPhiMinus_lt_cuspPhiPlus`,
  `LogisticGRN.cuspPhiMinus_add_cuspPhiPlus`.
* `LogisticGRN.IsScalarBistable`, `LogisticGRN.isScalarBistable_def`,
  `LogisticGRN.isScalarBistable_selfActOpenLoopField_iff`,
  `LogisticGRN.selfActOpenLoop_hasThreeEquilibria_iff`,
  `LogisticGRN.selfActOpenLoop_exists_three_roots_iff`.

## Source correspondence

- Source: `Paper_StateFeedback_arxiv.tex`.
- `\label{eq:self_activation_scalar}`: `LogisticGRN.selfActOpenLoopField`,
  `LogisticGRN.cuspProbMinus`, `LogisticGRN.cuspProbPlus`, `LogisticGRN.cuspPhiFun`,
  `LogisticGRN.cuspPhiMinus`, `LogisticGRN.cuspPhiPlus`, `LogisticGRN.IsScalarBistable`,
  `LogisticGRN.isScalarBistable_selfActOpenLoopField_iff`,
  `LogisticGRN.selfActOpenLoop_hasThreeEquilibria_iff`,
  `LogisticGRN.selfActOpenLoop_exists_three_roots_iff`.
- `\label{eq:bistable_pfb}`: `LogisticGRN.selfActClosedLoopField`,
  `LogisticGRN.selfActClosedLoopField_zero_gain`, `LogisticGRN.hasDerivAt_selfActClosedLoopField`,
  `LogisticGRN.selfActClosedLoopField_deriv_le`, `LogisticGRN.selfActClosedLoopField_shift`,
  `LogisticGRN.selfActClosedLoop_nonneg_of_nonneg`,
  `LogisticGRN.existsUnique_selfActClosedLoop_globalSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Set
open scoped Topology NNReal

/-! ### Scalar self-activation open-loop and closed-loop ODE vector fields -/

section ScalarSelfActivation

/-- Open-loop scalar logistic self-activation vector field
`g(x) = κ * logisticAct θ lam x - γ * x`. -/
noncomputable def selfActOpenLoopField (κ γ θ lam x : ℝ) : ℝ :=
  κ * logisticAct θ lam x - γ * x

/-- Unfolding identity for `LogisticGRN.selfActOpenLoopField`. -/
theorem selfActOpenLoopField_def (κ γ θ lam x : ℝ) :
    selfActOpenLoopField κ γ θ lam x = κ * logisticAct θ lam x - γ * x :=
  rfl

/-- Derivative of `LogisticGRN.selfActOpenLoopField` at `x`. -/
theorem hasDerivAt_selfActOpenLoopField (κ γ θ lam x : ℝ) :
    HasDerivAt (selfActOpenLoopField κ γ θ lam)
      (κ * lam * logisticAct θ lam x * (1 - logisticAct θ lam x) - γ) x := by
  have hf := (hasDerivAt_logisticAct θ lam x).const_mul κ
  have hlin : HasDerivAt (fun y ↦ γ * y) γ x := by
    simpa using (hasDerivAt_id' x).const_mul γ
  rw [show selfActOpenLoopField κ γ θ lam = fun y ↦ κ * logisticAct θ lam y - γ * y from
    funext (selfActOpenLoopField_def κ γ θ lam)]
  refine (hf.sub hlin).congr_deriv ?_
  ring

/-- `deriv` evaluation for `LogisticGRN.selfActOpenLoopField`. -/
@[simp, grind =]
theorem deriv_selfActOpenLoopField (κ γ θ lam x : ℝ) :
    deriv (selfActOpenLoopField κ γ θ lam) x =
      κ * lam * logisticAct θ lam x * (1 - logisticAct θ lam x) - γ :=
  (hasDerivAt_selfActOpenLoopField κ γ θ lam x).deriv

/-- Every equilibrium of `LogisticGRN.selfActOpenLoopField` for `0 < κ` and `0 < γ` lies strictly
inside `(0, κ / γ)`. -/
theorem selfActOpenLoopField_eq_zero_mem_Ioo {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (θ lam : ℝ) {x : ℝ} (hx : selfActOpenLoopField κ γ θ lam x = 0) :
    x ∈ Ioo 0 (κ / γ) := by
  rw [selfActOpenLoopField_def] at hx
  have heq : γ * x = κ * logisticAct θ lam x := by linarith
  have hpos : 0 < γ * x := by
    rw [heq]
    exact mul_pos hκ (logisticAct_pos θ lam x)
  have hlt : γ * x < κ := by
    rw [heq]
    exact mul_lt_of_lt_one_right hκ (logisticAct_lt_one θ lam x)
  exact ⟨pos_of_mul_pos_right hpos hγ.le, (lt_div_iff₀' hγ).mpr hlt⟩

/-- Closed-loop scalar logistic self-activation vector field under proportional feedback
`u = -K * (x - xd)`: `g_K(x) = κ * logisticAct θ lam x - (γ + K) * x + K * xd`. -/
noncomputable def selfActClosedLoopField (κ γ θ lam K xd x : ℝ) : ℝ :=
  κ * logisticAct θ lam x - (γ + K) * x + K * xd

/-- Unfolding identity for `LogisticGRN.selfActClosedLoopField`. -/
theorem selfActClosedLoopField_def (κ γ θ lam K xd x : ℝ) :
    selfActClosedLoopField κ γ θ lam K xd x =
      κ * logisticAct θ lam x - (γ + K) * x + K * xd :=
  rfl

/-- At zero feedback gain `K = 0`, `LogisticGRN.selfActClosedLoopField` reduces to
`LogisticGRN.selfActOpenLoopField`. -/
@[simp, grind =]
theorem selfActClosedLoopField_zero_gain (κ γ θ lam xd x : ℝ) :
    selfActClosedLoopField κ γ θ lam 0 xd x = selfActOpenLoopField κ γ θ lam x := by
  rw [selfActClosedLoopField_def, selfActOpenLoopField_def]
  ring

/-- Derivative of `LogisticGRN.selfActClosedLoopField` at `x`. -/
theorem hasDerivAt_selfActClosedLoopField (κ γ θ lam K xd x : ℝ) :
    HasDerivAt (selfActClosedLoopField κ γ θ lam K xd)
      (κ * lam * logisticAct θ lam x * (1 - logisticAct θ lam x) - (γ + K)) x := by
  have hf := (hasDerivAt_logisticAct θ lam x).const_mul κ
  have hlin : HasDerivAt (fun y ↦ (γ + K) * y) (γ + K) x := by
    simpa using (hasDerivAt_id' x).const_mul (γ + K)
  rw [show selfActClosedLoopField κ γ θ lam K xd =
      fun y ↦ κ * logisticAct θ lam y - (γ + K) * y + K * xd from
    funext (selfActClosedLoopField_def κ γ θ lam K xd)]
  refine ((hf.sub hlin).add_const (K * xd)).congr_deriv ?_
  ring

/-- `deriv` evaluation for `LogisticGRN.selfActClosedLoopField`. -/
@[simp, grind =]
theorem deriv_selfActClosedLoopField (κ γ θ lam K xd x : ℝ) :
    deriv (selfActClosedLoopField κ γ θ lam K xd) x =
      κ * lam * logisticAct θ lam x * (1 - logisticAct θ lam x) - (γ + K) :=
  (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).deriv

/-- Uniform global upper bound
`deriv (selfActClosedLoopField κ γ θ lam K xd) x ≤ κ * lam / 4 - (γ + K)`
for `0 ≤ κ` and `0 ≤ lam`. -/
theorem selfActClosedLoopField_deriv_le {κ : ℝ} (hκ : 0 ≤ κ) (γ θ : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (K xd x : ℝ) :
    deriv (selfActClosedLoopField κ γ θ lam K xd) x ≤ κ * lam / 4 - (γ + K) := by
  rw [deriv_selfActClosedLoopField]
  have hslope : κ * (lam * logisticAct θ lam x * (1 - logisticAct θ lam x)) ≤ κ * (lam / 4) :=
    mul_le_mul_of_nonneg_left (logisticAct_deriv_le_quarter θ hlam x) hκ
  linarith

/-- Affine state-shift conjugacy transforming `LogisticGRN.selfActClosedLoopField` into
`LogisticGRN.selfActOpenLoopField` with effective decay `γ + K` and shifted threshold
`θ - K * xd / (γ + K)`. -/
theorem selfActClosedLoopField_shift {γ K : ℝ} (hγK : γ + K ≠ 0)
    (κ θ lam xd y : ℝ) :
    selfActClosedLoopField κ γ θ lam K xd (y + K * xd / (γ + K)) =
      selfActOpenLoopField κ (γ + K) (θ - K * xd / (γ + K)) lam y := by
  rw [selfActClosedLoopField_def, selfActOpenLoopField_def, logisticAct_shift]
  field_simp [hγK]
  ring

/-- Every equilibrium of `LogisticGRN.selfActClosedLoopField` for `0 < κ` and `0 < γ + K` lies in
`Set.Ioo (K * xd / (γ + K)) ((K * xd + κ) / (γ + K))`. -/
theorem selfActClosedLoopField_eq_zero_mem_Ioo {κ γ K xd : ℝ}
    (hκ : 0 < κ) (hγK : 0 < γ + K) (θ lam : ℝ) {x : ℝ}
    (hx : selfActClosedLoopField κ γ θ lam K xd x = 0) :
    x ∈ Ioo (K * xd / (γ + K)) ((K * xd + κ) / (γ + K)) := by
  set c := K * xd / (γ + K)
  have hy : selfActOpenLoopField κ (γ + K) (θ - c) lam (x - c) = 0 := by
    rw [← selfActClosedLoopField_shift hγK.ne', sub_add_cancel]
    exact hx
  have hmem := selfActOpenLoopField_eq_zero_mem_Ioo hκ hγK (θ - c) lam hy
  refine ⟨by linarith [hmem.1], ?_⟩
  have hsum : c + κ / (γ + K) = (K * xd + κ) / (γ + K) := by
    dsimp [c]
    ring
  linarith [hmem.2, hsum]

/-- Global Lipschitz continuity of `LogisticGRN.selfActClosedLoopField` for `0 ≤ κ`, `0 ≤ lam`,
and `0 ≤ γ + K`. -/
theorem lipschitzWith_selfActClosedLoopField {κ : ℝ} (hκ : 0 ≤ κ) (γ θ : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (K xd : ℝ) (hγK : 0 ≤ γ + K) :
    LipschitzWith (Real.toNNReal (κ * lam / 4 + (γ + K)))
      (selfActClosedLoopField κ γ θ lam K xd) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rw [selfActClosedLoopField_def, selfActClosedLoopField_def]
  have hdiff : (κ * logisticAct θ lam x - (γ + K) * x + K * xd) -
      (κ * logisticAct θ lam y - (γ + K) * y + K * xd) =
      κ * (logisticAct θ lam x - logisticAct θ lam y) - (γ + K) * (x - y) := by ring
  rw [hdiff]
  have htri := abs_sub (κ * (logisticAct θ lam x - logisticAct θ lam y)) ((γ + K) * (x - y))
  rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg hγK] at htri
  have hact := mul_le_mul_of_nonneg_left (abs_logisticAct_sub_le θ hlam x y) hκ
  linarith

/-- Forward invariance of `[0, ∞)` along any continuous right-differentiable trajectory of
`LogisticGRN.selfActClosedLoopField` when `0 < κ`, `0 < γ`, `0 ≤ K`, and `0 ≤ xd`. -/
theorem selfActClosedLoop_nonneg_of_nonneg {κ γ K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hK0 : 0 ≤ K) (hxd : 0 ≤ xd) (θ lam : ℝ)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici t) t)
    (hx0 : 0 ≤ x 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x t := by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ x s}
  have hS_closed : IsClosed S :=
    (hx_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sSup S
  have hmem : tstar ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hx0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ioc tstar t, x s < 0 := fun s hs ↦ by
    by_contra hge
    push Not at hge
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have hx_le : ∀ s ∈ Ico tstar t, x s ≤ 0 := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hgt
    · have hcont : ContinuousWithinAt x (Ioc tstar t) tstar :=
        (hx_cont tstar hmem.1.1).mono fun u hu ↦ hmem.1.1.trans hu.1.le
      have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
        infer_instance
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu ↦ (hneg u hu).le)
    · exact (hneg s ⟨hgt, hs.2.le⟩).le
  have hsub : Icc tstar t ⊆ Ici 0 := fun _ hs ↦ hmem.1.1.trans hs.1
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -x s)
    (V' := fun s ↦ -selfActClosedLoopField κ γ θ lam K xd (x s)) (lam := 0)
    (hx_cont.mono hsub).neg (fun s hs ↦ (hx_deriv s (hmem.1.1.trans hs.1)).neg)
    (fun s hs ↦ by
      rw [selfActClosedLoopField_def]
      have h1 : 0 < κ * logisticAct θ lam (x s) := mul_pos hκ (logisticAct_pos θ lam (x s))
      have h2 : (γ + K) * x s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (hx_le s hs)
      have h3 : 0 ≤ K * xd := mul_nonneg hK0 hxd
      simp only [zero_mul, neg_zero]
      linarith)
    ⟨hlt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgr
  linarith [hmem.2]

/-- Global existence, uniqueness, and forward nonnegativity of solutions to the closed-loop scalar
ODE `x'(t) = selfActClosedLoopField κ γ θ lam K xd (x t)` from any `x₀ ≥ 0`. -/
theorem existsUnique_selfActClosedLoop_globalSol {κ γ lam K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hK0 : 0 ≤ K) (hxd : 0 ≤ xd) (θ : ℝ)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    ∃! x : ℝ → ℝ, x 0 = x₀ ∧
      (∀ t, HasDerivAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) t) ∧
      ∀ t ≥ 0, 0 ≤ x t := by
  have hlip := lipschitzWith_selfActClosedLoopField hκ.le γ θ hlam K xd (by linarith)
  let sol : ℝ → ℝ := fun t ↦ TauCeti.flowOfLipschitz _ hlip t x₀
  have hsol0 : sol 0 = x₀ := Flow.map_zero_apply _ x₀
  have hsold : ∀ t, HasDerivAt sol (selfActClosedLoopField κ γ θ lam K xd (sol t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ t
  have hsol_cont : ContinuousOn sol (Ici 0) :=
    fun t _ ↦ (hsold t).continuousAt.continuousWithinAt
  have hsol_nn : ∀ t ≥ 0, 0 ≤ sol t := fun t ht ↦
    selfActClosedLoop_nonneg_of_nonneg hκ hγ hK0 hxd θ lam hsol_cont
      (fun s _ ↦ (hsold s).hasDerivWithinAt) (hsol0.symm ▸ hx₀) ht
  refine ⟨sol, ⟨hsol0, hsold, hsol_nn⟩, fun y ⟨hy0, hyd, _⟩ ↦ funext fun t ↦ ?_⟩
  have heq := TauCeti.eq_flowOfLipschitz hlip hyd t
  rwa [hy0] at heq

end ScalarSelfActivation

/-! ### Dimensionless cusp curves and open-loop bistability characterization -/

section CuspBistability

/-- Lower saddle-node sigmoid activation level `p₋(η) = (1 - √(1 - 4 / η)) / 2` for `η ≥ 4`. -/
noncomputable def cuspProbMinus (η : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 / η)) / 2

/-- Upper saddle-node sigmoid activation level `p₊(η) = (1 + √(1 - 4 / η)) / 2` for `η ≥ 4`. -/
noncomputable def cuspProbPlus (η : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 / η)) / 2

/-- Dimensionless threshold-equilibrium function `Φ(η, p) = η * p - log (p / (1 - p))` on
`p ∈ (0, 1)`. -/
noncomputable def cuspPhiFun (η p : ℝ) : ℝ :=
  η * p - Real.log (p / (1 - p))

/-- Lower cusp boundary curve `φ₋(η) = Φ(η, p₋(η))`. -/
noncomputable def cuspPhiMinus (η : ℝ) : ℝ :=
  cuspPhiFun η (cuspProbMinus η)

/-- Upper cusp boundary curve `φ₊(η) = Φ(η, p₊(η))`. -/
noncomputable def cuspPhiPlus (η : ℝ) : ℝ :=
  cuspPhiFun η (cuspProbPlus η)

/-- Unfolding identity for `LogisticGRN.cuspProbMinus`. -/
theorem cuspProbMinus_def (η : ℝ) :
    cuspProbMinus η = (1 - Real.sqrt (1 - 4 / η)) / 2 :=
  rfl

/-- Unfolding identity for `LogisticGRN.cuspProbPlus`. -/
theorem cuspProbPlus_def (η : ℝ) :
    cuspProbPlus η = (1 + Real.sqrt (1 - 4 / η)) / 2 :=
  rfl

/-- Unfolding identity for `LogisticGRN.cuspPhiFun`. -/
theorem cuspPhiFun_def (η p : ℝ) :
    cuspPhiFun η p = η * p - Real.log (p / (1 - p)) :=
  rfl

/-- Unfolding identity for `LogisticGRN.cuspPhiMinus`. -/
theorem cuspPhiMinus_def (η : ℝ) :
    cuspPhiMinus η = cuspPhiFun η (cuspProbMinus η) :=
  rfl

/-- Unfolding identity for `LogisticGRN.cuspPhiPlus`. -/
theorem cuspPhiPlus_def (η : ℝ) :
    cuspPhiPlus η = cuspPhiFun η (cuspProbPlus η) :=
  rfl

/-- Evaluation of `LogisticGRN.cuspProbMinus` at the cusp `η = 4`. -/
@[simp, grind =]
theorem cuspProbMinus_four : cuspProbMinus 4 = 1 / 2 := by
  rw [cuspProbMinus_def]
  norm_num

/-- Evaluation of `LogisticGRN.cuspProbPlus` at the cusp `η = 4`. -/
@[simp, grind =]
theorem cuspProbPlus_four : cuspProbPlus 4 = 1 / 2 := by
  rw [cuspProbPlus_def]
  norm_num

/-- Evaluation of `LogisticGRN.cuspPhiMinus` at the cusp `η = 4`. -/
@[simp, grind =]
theorem cuspPhiMinus_four : cuspPhiMinus 4 = 2 := by
  rw [cuspPhiMinus_def, cuspProbMinus_four, cuspPhiFun_def]
  norm_num

/-- Evaluation of `LogisticGRN.cuspPhiPlus` at the cusp `η = 4`. -/
@[simp, grind =]
theorem cuspPhiPlus_four : cuspPhiPlus 4 = 2 := by
  rw [cuspPhiPlus_def, cuspProbPlus_four, cuspPhiFun_def]
  norm_num

/-- Reflection symmetry `p₋(η) + p₊(η) = 1`. -/
@[simp, grind =]
theorem cuspProbMinus_add_cuspProbPlus (η : ℝ) :
    cuspProbMinus η + cuspProbPlus η = 1 := by
  rw [cuspProbMinus_def, cuspProbPlus_def]
  ring

/-- Product identity `p₋(η) * p₊(η) = 1 / η` for `4 ≤ η`. -/
theorem cuspProbMinus_mul_cuspProbPlus {η : ℝ} (hη : 4 ≤ η) :
    cuspProbMinus η * cuspProbPlus η = 1 / η := by
  have hη0 : 0 < η := by linarith
  have hrad : 0 ≤ 1 - 4 / η := by
    rw [sub_nonneg, div_le_one hη0]
    exact hη
  rw [cuspProbMinus_def, cuspProbPlus_def]
  have hsq : Real.sqrt (1 - 4 / η) * Real.sqrt (1 - 4 / η) = 1 - 4 / η :=
    Real.mul_self_sqrt hrad
  calc
    (1 - Real.sqrt (1 - 4 / η)) / 2 * ((1 + Real.sqrt (1 - 4 / η)) / 2)
      = (1 - Real.sqrt (1 - 4 / η) * Real.sqrt (1 - 4 / η)) / 4 := by ring
    _ = (1 - (1 - 4 / η)) / 4 := by rw [hsq]
    _ = 1 / η := by ring

/-- Strict positivity `0 < cuspProbMinus η` for `4 < η`. -/
theorem cuspProbMinus_pos {η : ℝ} (hη : 4 < η) : 0 < cuspProbMinus η := by
  have hη0 : 0 < η := by linarith
  have hlt1 : 1 - 4 / η < 1 := sub_lt_self 1 (div_pos (by norm_num) hη0)
  have hsqrt : Real.sqrt (1 - 4 / η) < 1 := by
    simpa using Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hη0).mpr hη.le)) hlt1
  rw [cuspProbMinus_def]
  linarith

/-- Strict upper bound `cuspProbMinus η < 1 / 2` for `4 < η`. -/
theorem cuspProbMinus_lt_half {η : ℝ} (hη : 4 < η) : cuspProbMinus η < 1 / 2 := by
  have hη0 : 0 < η := by linarith
  have hrad : 0 < 1 - 4 / η := sub_pos.mpr ((div_lt_one hη0).mpr hη)
  have hsqrt : 0 < Real.sqrt (1 - 4 / η) := Real.sqrt_pos.mpr hrad
  rw [cuspProbMinus_def]
  linarith

/-- Strict lower bound `1 / 2 < cuspProbPlus η` for `4 < η`. -/
theorem half_lt_cuspProbPlus {η : ℝ} (hη : 4 < η) : 1 / 2 < cuspProbPlus η := by
  linarith [cuspProbMinus_add_cuspProbPlus η, cuspProbMinus_lt_half hη]

/-- Strict upper bound `cuspProbPlus η < 1` for `4 < η`. -/
theorem cuspProbPlus_lt_one {η : ℝ} (hη : 4 < η) : cuspProbPlus η < 1 := by
  linarith [cuspProbMinus_add_cuspProbPlus η, cuspProbMinus_pos hη]

/-- Combined ordering `0 < p₋(η) < 1 / 2 < p₊(η) < 1` for `4 < η`. -/
theorem cuspProb_Ioo_bounds {η : ℝ} (hη : 4 < η) :
    0 < cuspProbMinus η ∧ cuspProbMinus η < 1 / 2 ∧
      1 / 2 < cuspProbPlus η ∧ cuspProbPlus η < 1 :=
  ⟨cuspProbMinus_pos hη, cuspProbMinus_lt_half hη,
    half_lt_cuspProbPlus hη, cuspProbPlus_lt_one hη⟩

/-- Derivative of `LogisticGRN.cuspPhiFun η` on `(0, 1)`:
`d/dp Φ(η, p) = η - 1 / (p * (1 - p))`. -/
theorem hasDerivAt_cuspPhiFun (η : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (cuspPhiFun η) (η - 1 / (p * (1 - p))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p) using 1
    norm_num
  have hdiv : HasDerivAt (fun q : ℝ ↦ q / (1 - q)) (1 / (1 - p) ^ 2) p := by
    convert (hasDerivAt_id' p).div hsub h1p.ne' using 1
    ring
  have hlog : HasDerivAt (fun q : ℝ ↦ Real.log (q / (1 - q))) (1 / (p * (1 - p))) p := by
    refine (hdiv.log (div_pos hp0 h1p).ne').congr_deriv ?_
    field_simp [hp0.ne', h1p.ne']
  have hlin : HasDerivAt (fun q : ℝ ↦ η * q) η p := by
    simpa using (hasDerivAt_id' p).const_mul η
  rw [show cuspPhiFun η = fun q ↦ η * q - Real.log (q / (1 - q)) from funext (cuspPhiFun_def η)]
  exact hlin.sub hlog

private lemma cuspPhiFun_deriv_factor {η p : ℝ} (hη : 4 ≤ η) (hp0 : 0 < p) (hp1 : p < 1) :
    η - 1 / (p * (1 - p)) =
      η * (p - cuspProbMinus η) * (cuspProbPlus η - p) / (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hη0 : 0 < η := by linarith
  have hsum := cuspProbMinus_add_cuspProbPlus η
  have hprod : η * (cuspProbMinus η * cuspProbPlus η) = 1 := by
    rw [cuspProbMinus_mul_cuspProbPlus hη]
    field_simp [hη0.ne']
  have hnum : η * p * (1 - p) - 1 = η * (p - cuspProbMinus η) * (cuspProbPlus η - p) := by
    calc
      η * p * (1 - p) - 1
        = η * p * (1 - p) - η * (cuspProbMinus η * cuspProbPlus η) := by rw [hprod]
      _ = η * (-p ^ 2 + (cuspProbMinus η + cuspProbPlus η) * p -
            cuspProbMinus η * cuspProbPlus η) := by rw [hsum]; ring
      _ = η * (p - cuspProbMinus η) * (cuspProbPlus η - p) := by ring
  field_simp [hp0.ne', h1p.ne']
  linarith

/-- For `η ≤ 4`, `LogisticGRN.cuspPhiFun η` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_cuspPhiFun_of_le_four {η : ℝ} (hη : η ≤ 4) :
    StrictAntiOn (cuspPhiFun η) (Ioo 0 1) := by
  have hneg_ne : ∀ p ∈ Ioo (0 : ℝ) 1, p ≠ 1 / 2 → η - 1 / (p * (1 - p)) < 0 := by
    intro p hp hne
    have hlt : p * (1 - p) < 1 / 4 :=
      lt_of_le_of_ne (mul_one_sub_le_quarter p) fun heq ↦
        hne ((mul_one_sub_eq_quarter_iff p).mp heq)
    have hpos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hgt : 4 < 1 / (p * (1 - p)) := by
      rw [lt_div_iff₀ hpos]
      linarith
    linarith
  have hleft : StrictAntiOn (cuspPhiFun η) (Ioc 0 (1 / 2)) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (1 / 2))
    · intro p hp
      exact (hasDerivAt_cuspPhiFun η hp.1 (by linarith [hp.2])).continuousAt.continuousWithinAt
    · intro p hp
      rw [interior_Ioc] at hp
      exact (hasDerivAt_cuspPhiFun η hp.1 (by linarith [hp.2])).hasDerivWithinAt
    · intro p hp
      rw [interior_Ioc] at hp
      exact hneg_ne p ⟨hp.1, by linarith [hp.2]⟩ hp.2.ne
  have hright : StrictAntiOn (cuspPhiFun η) (Ico (1 / 2) 1) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico (1 / 2) 1)
    · intro p hp
      exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1]) hp.2).continuousAt.continuousWithinAt
    · intro p hp
      rw [interior_Ico] at hp
      exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1]) hp.2).hasDerivWithinAt
    · intro p hp
      rw [interior_Ico] at hp
      exact hneg_ne p ⟨by linarith [hp.1], hp.2⟩ hp.1.ne'
  intro p hp q hq hpq
  rcases le_total q (1 / 2) with hq_half | hq_half
  · exact hleft ⟨hp.1, hpq.le.trans hq_half⟩ ⟨hq.1, hq_half⟩ hpq
  · rcases le_total (1 / 2) p with hp_half | hp_half
    · exact hright ⟨hp_half, hp.2⟩ ⟨hp_half.trans hpq.le, hq.2⟩ hpq
    · rcases hp_half.eq_or_lt with rfl | hp_lt
      · exact hright ⟨le_rfl, by norm_num⟩ ⟨hq_half, hq.2⟩ hpq
      · rcases hq_half.eq_or_lt with rfl | hq_gt
        · exact hleft ⟨hp.1, hp_lt.le⟩ ⟨by norm_num, le_rfl⟩ hpq
        · exact (hright ⟨le_rfl, by norm_num⟩ ⟨hq_half, hq.2⟩ hq_gt).trans
            (hleft ⟨hp.1, hp_lt.le⟩ ⟨by norm_num, le_rfl⟩ hp_lt)

/-- For `4 < η`, `LogisticGRN.cuspPhiFun η` is strictly decreasing on `(0, p₋(η)]`. -/
theorem strictAntiOn_cuspPhiFun_left {η : ℝ} (hη : 4 < η) :
    StrictAntiOn (cuspPhiFun η) (Ioc 0 (cuspProbMinus η)) := by
  obtain ⟨_, hp_lt_half, hp_gt_half, _⟩ := cuspProb_Ioo_bounds hη
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (cuspProbMinus η))
  · intro p hp
    exact (hasDerivAt_cuspPhiFun η hp.1 (by linarith [hp.2])).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioc] at hp
    exact (hasDerivAt_cuspPhiFun η hp.1 (by linarith [hp.2])).hasDerivWithinAt
  · intro p hp
    rw [interior_Ioc] at hp
    have hp1 : p < 1 := by linarith [hp.2]
    rw [cuspPhiFun_deriv_factor hη.le hp.1 hp1]
    have hden : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp1)
    have hnum : η * (p - cuspProbMinus η) * (cuspProbPlus η - p) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hp.2))
        (by linarith [hp.2])
    exact div_neg_of_neg_of_pos hnum hden

/-- For `4 < η`, `LogisticGRN.cuspPhiFun η` is strictly increasing on `[p₋(η), p₊(η)]`. -/
theorem strictMonoOn_cuspPhiFun_mid {η : ℝ} (hη : 4 < η) :
    StrictMonoOn (cuspPhiFun η) (Icc (cuspProbMinus η) (cuspProbPlus η)) := by
  obtain ⟨hp_pos, _, _, hp_lt_one⟩ := cuspProb_Ioo_bounds hη
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (cuspProbMinus η) (cuspProbPlus η))
  · intro p hp
    exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1])
      (by linarith [hp.2])).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1]) (by linarith [hp.2])).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hp0 : 0 < p := by linarith [hp.1]
    have hp1 : p < 1 := by linarith [hp.2]
    rw [cuspPhiFun_deriv_factor hη.le hp0 hp1]
    have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hnum : 0 < η * (p - cuspProbMinus η) * (cuspProbPlus η - p) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hp.1)) (sub_pos.mpr hp.2)
    exact div_pos hnum hden

/-- For `4 < η`, `LogisticGRN.cuspPhiFun η` is strictly decreasing on `[p₊(η), 1)`. -/
theorem strictAntiOn_cuspPhiFun_right {η : ℝ} (hη : 4 < η) :
    StrictAntiOn (cuspPhiFun η) (Ico (cuspProbPlus η) 1) := by
  obtain ⟨_, hp_lt_half, hp_gt_half, _⟩ := cuspProb_Ioo_bounds hη
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico (cuspProbPlus η) 1)
  · intro p hp
    exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1]) hp.2).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ico] at hp
    exact (hasDerivAt_cuspPhiFun η (by linarith [hp.1]) hp.2).hasDerivWithinAt
  · intro p hp
    rw [interior_Ico] at hp
    have hp0 : 0 < p := by linarith [hp.1]
    rw [cuspPhiFun_deriv_factor hη.le hp0 hp.2]
    have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
    have hnum : η * (p - cuspProbMinus η) * (cuspProbPlus η - p) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith) (by linarith [hp.1]))
        (sub_neg.mpr hp.1)
    exact div_neg_of_neg_of_pos hnum hden

/-- Strict positivity `0 < cuspPhiMinus η` for `4 < η`. -/
theorem cuspPhiMinus_pos {η : ℝ} (hη : 4 < η) : 0 < cuspPhiMinus η := by
  obtain ⟨hp0, hp_half, _, _⟩ := cuspProb_Ioo_bounds hη
  have h1p : 0 < 1 - cuspProbMinus η := by linarith
  have hdiv_lt : cuspProbMinus η / (1 - cuspProbMinus η) < 1 :=
    (div_lt_one h1p).mpr (by linarith)
  have hlog_neg : Real.log (cuspProbMinus η / (1 - cuspProbMinus η)) < 0 :=
    Real.log_neg (div_pos hp0 h1p) hdiv_lt
  have hmul_pos : 0 < η * cuspProbMinus η := mul_pos (by linarith) hp0
  rw [cuspPhiMinus_def, cuspPhiFun_def]
  linarith

/-- Strict cusp-width positivity `cuspPhiMinus η < cuspPhiPlus η` for `4 < η`. -/
theorem cuspPhiMinus_lt_cuspPhiPlus {η : ℝ} (hη : 4 < η) :
    cuspPhiMinus η < cuspPhiPlus η := by
  obtain ⟨_, hp_lt_half, hp_gt_half, _⟩ := cuspProb_Ioo_bounds hη
  have hlt : cuspProbMinus η < cuspProbPlus η := by linarith
  exact strictMonoOn_cuspPhiFun_mid hη ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- Symmetry identity `cuspPhiMinus η + cuspPhiPlus η = η` for `4 ≤ η`. -/
theorem cuspPhiMinus_add_cuspPhiPlus {η : ℝ} (hη : 4 ≤ η) :
    cuspPhiMinus η + cuspPhiPlus η = η := by
  rcases hη.eq_or_lt with rfl | hgt
  · rw [cuspPhiMinus_four, cuspPhiPlus_four]
    norm_num
  · obtain ⟨hp0, _, _, _⟩ := cuspProb_Ioo_bounds hgt
    have hsum := cuspProbMinus_add_cuspProbPlus η
    have h1m : 1 - cuspProbMinus η = cuspProbPlus η := by linarith
    have h1p : 1 - cuspProbPlus η = cuspProbMinus η := by linarith
    have hp_plus_pos : 0 < cuspProbPlus η := by linarith [half_lt_cuspProbPlus hgt]
    rw [cuspPhiMinus_def, cuspPhiPlus_def, cuspPhiFun_def, cuspPhiFun_def, h1m, h1p]
    have hlog : Real.log (cuspProbMinus η / cuspProbPlus η) +
        Real.log (cuspProbPlus η / cuspProbMinus η) = 0 := by
      rw [← Real.log_mul (div_pos hp0 hp_plus_pos).ne' (div_pos hp_plus_pos hp0).ne',
        div_mul_div_cancel₀ hp_plus_pos.ne', div_self hp0.ne', Real.log_one]
    calc
      (η * cuspProbMinus η - Real.log (cuspProbMinus η / cuspProbPlus η)) +
          (η * cuspProbPlus η - Real.log (cuspProbPlus η / cuspProbMinus η))
        = η * (cuspProbMinus η + cuspProbPlus η) -
            (Real.log (cuspProbMinus η / cuspProbPlus η) +
              Real.log (cuspProbPlus η / cuspProbMinus η)) := by ring
      _ = η := by rw [hsum, hlog]; ring

/-- Right-hand boundary limit `cuspPhiFun η p → +∞` as `p → 0⁺`. -/
theorem tendsto_cuspPhiFun_nhdsGT_zero (η : ℝ) :
    Tendsto (cuspPhiFun η) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun p : ℝ ↦ p⁻¹ + (-1)) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun p : ℝ ↦ Real.log (p⁻¹ + (-1))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hlin : Tendsto (fun p : ℝ ↦ η * p) (𝓝[>] 0) (𝓝 (η * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id').tendsto 0)
  have hsum : Tendsto (fun p : ℝ ↦ η * p + Real.log (p⁻¹ + (-1))) (𝓝[>] 0) atTop :=
    hlin.add_atTop hlog
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [cuspPhiFun_def]
  have hratio : p⁻¹ + (-1) = (p / (1 - p))⁻¹ := by
    field_simp [hp.1.ne', h1p.ne']
    ring
  rw [hratio, Real.log_inv]
  ring

/-- Left-hand boundary limit `cuspPhiFun η p → -∞` as `p → 1⁻`. -/
theorem tendsto_cuspPhiFun_nhdsLT_one (η : ℝ) :
    Tendsto (cuspPhiFun η) (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun p : ℝ ↦ 1 - p := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 1)
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p < 1)
      exact sub_pos.mpr hp
  have hinv : Tendsto (fun p : ℝ ↦ (1 - p)⁻¹ + (-1)) (𝓝[<] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub).atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun p : ℝ ↦ Real.log ((1 - p)⁻¹ + (-1))) (𝓝[<] 1) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hlin : Tendsto (fun p : ℝ ↦ η * p) (𝓝[<] 1) (𝓝 (η * 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id').tendsto 1)
  have hdiff : Tendsto (fun p : ℝ ↦ η * p + -Real.log ((1 - p)⁻¹ + (-1))) (𝓝[<] 1) atBot :=
    hlin.add_atBot (tendsto_neg_atTop_atBot.comp hlog)
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [cuspPhiFun_def]
  have hratio : (1 - p)⁻¹ + (-1) = p / (1 - p) := by
    field_simp [h1p.ne']
    ring
  rw [hratio]
  ring

/-- Exact dimensionless identity relating `LogisticGRN.selfActOpenLoopField` at `x` to
`LogisticGRN.cuspPhiFun` at `p = logisticAct θ lam x`. -/
theorem selfActOpenLoopField_mul_eq_cuspPhiFun {γ : ℝ} (hγ : γ ≠ 0) (κ θ lam x : ℝ) :
    (lam / γ) * selfActOpenLoopField κ γ θ lam x =
      cuspPhiFun (κ * lam / γ) (logisticAct θ lam x) - lam * θ := by
  have hlogit : Real.log (logisticAct θ lam x / (1 - logisticAct θ lam x)) = lam * (x - θ) := by
    rw [logisticAct_def, Real.log_sigmoid_div_one_sub]
  rw [selfActOpenLoopField_def, cuspPhiFun_def, hlogit]
  field_simp [hγ]
  ring

/-- A scalar vector field `g : ℝ → ℝ` is bistable on `[0, ∞)` if it has exactly three equilibria
`0 < x₁ < x₂ < x₃` with `deriv g x₁ < 0`, `0 < deriv g x₂`, and `deriv g x₃ < 0` (two locally
exponentially stable equilibria separated by one unstable equilibrium). -/
def IsScalarBistable (g : ℝ → ℝ) : Prop :=
  ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
    (∀ x, g x = 0 ↔ x = x₁ ∨ x = x₂ ∨ x = x₃) ∧
    deriv g x₁ < 0 ∧ 0 < deriv g x₂ ∧ deriv g x₃ < 0

/-- Unfolding identity for `LogisticGRN.IsScalarBistable`. -/
theorem isScalarBistable_def (g : ℝ → ℝ) :
    IsScalarBistable g ↔
      ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        (∀ x, g x = 0 ↔ x = x₁ ∨ x = x₂ ∨ x = x₃) ∧
        deriv g x₁ < 0 ∧ 0 < deriv g x₂ ∧ deriv g x₃ < 0 :=
  Iff.rfl

private lemma cuspWindow_imp_isScalarBistable {κ γ lam : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (θ : ℝ)
    (hcusp : 4 < κ * lam / γ ∧
      cuspPhiMinus (κ * lam / γ) < lam * θ ∧
      lam * θ < cuspPhiPlus (κ * lam / γ)) :
    IsScalarBistable (selfActOpenLoopField κ γ θ lam) := by
  set η := κ * lam / γ
  set φ := lam * θ
  obtain ⟨hη, hφ_lo, hφ_hi⟩ := hcusp
  obtain ⟨hp_pos, hp_lt_half, hp_gt_half, hp_lt_one⟩ := cuspProb_Ioo_bounds hη
  have hp_lt : cuspProbMinus η < cuspProbPlus η := by linarith
  have hcont : ∀ p ∈ Ioo (0 : ℝ) 1, ContinuousAt (cuspPhiFun η) p :=
    fun p hp ↦ (hasDerivAt_cuspPhiFun η hp.1 hp.2).continuousAt
  have hev_lo : ∀ᶠ p in 𝓝[>] 0, φ < cuspPhiFun η p :=
    (tendsto_cuspPhiFun_nhdsGT_zero η).eventually_gt_atTop φ
  obtain ⟨a, ha_gt, ha_mem⟩ := (hev_lo.and (Ioo_mem_nhdsGT hp_pos)).exists
  have hcont1 : ContinuousOn (cuspPhiFun η) (Icc a (cuspProbMinus η)) :=
    fun p hp ↦ (hcont p ⟨ha_mem.1.trans_le hp.1, by linarith [hp.2]⟩).continuousWithinAt
  obtain ⟨p₁, hp₁_Icc, hp₁_eq⟩ := intermediate_value_Icc' ha_mem.2.le hcont1
    ⟨hφ_lo.le, ha_gt.le⟩
  have hp₁_ne_m : p₁ ≠ cuspProbMinus η := by
    intro h; rw [h, ← cuspPhiMinus_def] at hp₁_eq; exact hφ_lo.ne hp₁_eq
  have hp₁_mem : p₁ ∈ Ioo 0 (cuspProbMinus η) :=
    ⟨ha_mem.1.trans_le hp₁_Icc.1, lt_of_le_of_ne hp₁_Icc.2 hp₁_ne_m⟩
  have hcont2 : ContinuousOn (cuspPhiFun η) (Icc (cuspProbMinus η) (cuspProbPlus η)) :=
    fun p hp ↦ (hcont p ⟨by linarith [hp.1], by linarith [hp.2]⟩).continuousWithinAt
  obtain ⟨p₂, hp₂_Icc, hp₂_eq⟩ := intermediate_value_Icc hp_lt.le hcont2 ⟨hφ_lo.le, hφ_hi.le⟩
  have hp₂_mem : p₂ ∈ Ioo (cuspProbMinus η) (cuspProbPlus η) :=
    ⟨lt_of_le_of_ne hp₂_Icc.1 (by
       intro h; rw [← h, ← cuspPhiMinus_def] at hp₂_eq; exact hφ_lo.ne hp₂_eq),
     lt_of_le_of_ne hp₂_Icc.2 (by
       intro h; rw [h, ← cuspPhiPlus_def] at hp₂_eq; exact hφ_hi.ne hp₂_eq.symm)⟩
  have hev_hi : ∀ᶠ p in 𝓝[<] 1, cuspPhiFun η p < φ :=
    (tendsto_cuspPhiFun_nhdsLT_one η).eventually_lt_atBot φ
  obtain ⟨b, hb_lt, hb_mem⟩ := (hev_hi.and (Ioo_mem_nhdsLT hp_lt_one)).exists
  have hcont3 : ContinuousOn (cuspPhiFun η) (Icc (cuspProbPlus η) b) :=
    fun p hp ↦ (hcont p ⟨by linarith [hp.1], hp.2.trans_lt hb_mem.2⟩).continuousWithinAt
  obtain ⟨p₃, hp₃_Icc, hp₃_eq⟩ := intermediate_value_Icc' hb_mem.1.le hcont3
    ⟨hb_lt.le, hφ_hi.le⟩
  have hp₃_mem : p₃ ∈ Ioo (cuspProbPlus η) 1 :=
    ⟨lt_of_le_of_ne hp₃_Icc.1 (by
       intro h; rw [← h, ← cuspPhiPlus_def] at hp₃_eq; exact hφ_hi.ne hp₃_eq.symm),
     hp₃_Icc.2.trans_lt hb_mem.2⟩
  let X : ℝ → ℝ := fun p ↦ θ + Real.log (p / (1 - p)) / lam
  have hPX : ∀ p ∈ Ioo (0 : ℝ) 1, logisticAct θ lam (X p) = p := by
    intro p hp
    rw [logisticAct_def]
    have harg : lam * (X p - θ) = Real.log (p / (1 - p)) := by
      dsimp [X]
      field_simp [hlam.ne']
      ring
    rw [harg]
    exact Real.sigmoid_log_div_one_sub hp.1 hp.2
  have hXP : ∀ x : ℝ, X (logisticAct θ lam x) = x := by
    intro x
    dsimp [X]
    rw [logisticAct_def, Real.log_sigmoid_div_one_sub]
    field_simp [hlam.ne']
    ring
  have hp₁_01 : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨hp₁_mem.1, by linarith [hp₁_mem.2]⟩
  have hp₂_01 : p₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp₂_mem.1], by linarith [hp₂_mem.2]⟩
  have hp₃_01 : p₃ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp₃_mem.1], hp₃_mem.2⟩
  let x₁ := X p₁
  let x₂ := X p₂
  let x₃ := X p₃
  have hroot_iff : ∀ x, selfActOpenLoopField κ γ θ lam x = 0 ↔
      cuspPhiFun η (logisticAct θ lam x) = φ := by
    intro x
    have hid := selfActOpenLoopField_mul_eq_cuspPhiFun hγ.ne' κ θ lam x
    have hlg : lam / γ ≠ 0 := (div_pos hlam hγ).ne'
    constructor
    · intro hx0
      rw [hx0, mul_zero] at hid
      linarith
    · intro hφ0
      rw [hφ0, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hlg
  have hx₁_zero : selfActOpenLoopField κ γ θ lam x₁ = 0 := by
    rw [hroot_iff, hPX p₁ hp₁_01]
    exact hp₁_eq
  have hx₂_zero : selfActOpenLoopField κ γ θ lam x₂ = 0 := by
    rw [hroot_iff, hPX p₂ hp₂_01]
    exact hp₂_eq
  have hx₃_zero : selfActOpenLoopField κ γ θ lam x₃ = 0 := by
    rw [hroot_iff, hPX p₃ hp₃_01]
    exact hp₃_eq
  have hx₁_pos : 0 < x₁ := (selfActOpenLoopField_eq_zero_mem_Ioo hκ hγ θ lam hx₁_zero).1
  have hx₁₂ : x₁ < x₂ := by
    by_contra hnot
    push Not at hnot
    have hmono := (logisticAct_strictMono θ hlam).monotone hnot
    rw [hPX p₁ hp₁_01, hPX p₂ hp₂_01] at hmono
    linarith [hp₁_mem.2, hp₂_mem.1]
  have hx₂₃ : x₂ < x₃ := by
    by_contra hnot
    push Not at hnot
    have hmono := (logisticAct_strictMono θ hlam).monotone hnot
    rw [hPX p₂ hp₂_01, hPX p₃ hp₃_01] at hmono
    linarith [hp₂_mem.2, hp₃_mem.1]
  have hunique_p : ∀ p ∈ Ioo (0 : ℝ) 1, cuspPhiFun η p = φ → p = p₁ ∨ p = p₂ ∨ p = p₃ := by
    intro p hp heq
    rcases le_or_gt p (cuspProbMinus η) with hpm | hpm
    · left
      exact (strictAntiOn_cuspPhiFun_left hη).injOn ⟨hp.1, hpm⟩ ⟨hp₁_mem.1, hp₁_mem.2.le⟩
        (heq.trans hp₁_eq.symm)
    · rcases le_or_gt p (cuspProbPlus η) with hpp | hpp
      · right; left
        exact (strictMonoOn_cuspPhiFun_mid hη).injOn ⟨hpm.le, hpp⟩ ⟨hp₂_mem.1.le, hp₂_mem.2.le⟩
          (heq.trans hp₂_eq.symm)
      · right; right
        exact (strictAntiOn_cuspPhiFun_right hη).injOn ⟨hpp.le, hp.2⟩ ⟨hp₃_mem.1.le, hp₃_mem.2⟩
          (heq.trans hp₃_eq.symm)
  have hderiv_rel : ∀ x : ℝ, deriv (selfActOpenLoopField κ γ θ lam) x =
      γ * (logisticAct θ lam x * (1 - logisticAct θ lam x)) *
        (η - 1 / (logisticAct θ lam x * (1 - logisticAct θ lam x))) := by
    intro x
    have hp0' := logisticAct_pos θ lam x
    have h1p' := sub_pos.mpr (logisticAct_lt_one θ lam x)
    rw [deriv_selfActOpenLoopField]
    dsimp [η]
    field_simp [hγ.ne', hp0'.ne', h1p'.ne']
  refine ⟨x₁, x₂, x₃, hx₁_pos, hx₁₂, hx₂₃, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hp := hunique_p (logisticAct θ lam x)
        ⟨logisticAct_pos θ lam x, logisticAct_lt_one θ lam x⟩ ((hroot_iff x).mp hx)
      rcases hp with hp | hp | hp
      · left; rw [← hXP x, hp]
      · right; left; rw [← hXP x, hp]
      · right; right; rw [← hXP x, hp]
    · rintro (rfl | rfl | rfl)
      · exact hx₁_zero
      · exact hx₂_zero
      · exact hx₃_zero
  · rw [hderiv_rel x₁, hPX p₁ hp₁_01, cuspPhiFun_deriv_factor hη.le hp₁_01.1 hp₁_01.2]
    have hpos_prod : 0 < p₁ * (1 - p₁) := mul_pos hp₁_01.1 (sub_pos.mpr hp₁_01.2)
    have hneg_num : η * (p₁ - cuspProbMinus η) * (cuspProbPlus η - p₁) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hp₁_mem.2))
        (by linarith [hp₁_mem.2])
    exact mul_neg_of_pos_of_neg (mul_pos hγ hpos_prod) (div_neg_of_neg_of_pos hneg_num hpos_prod)
  · rw [hderiv_rel x₂, hPX p₂ hp₂_01, cuspPhiFun_deriv_factor hη.le hp₂_01.1 hp₂_01.2]
    have hpos_prod : 0 < p₂ * (1 - p₂) := mul_pos hp₂_01.1 (sub_pos.mpr hp₂_01.2)
    have hpos_num : 0 < η * (p₂ - cuspProbMinus η) * (cuspProbPlus η - p₂) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hp₂_mem.1)) (sub_pos.mpr hp₂_mem.2)
    exact mul_pos (mul_pos hγ hpos_prod) (div_pos hpos_num hpos_prod)
  · rw [hderiv_rel x₃, hPX p₃ hp₃_01, cuspPhiFun_deriv_factor hη.le hp₃_01.1 hp₃_01.2]
    have hpos_prod : 0 < p₃ * (1 - p₃) := mul_pos hp₃_01.1 (sub_pos.mpr hp₃_01.2)
    have hneg_num : η * (p₃ - cuspProbMinus η) * (cuspProbPlus η - p₃) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith) (by linarith [hp₃_mem.1]))
        (sub_neg.mpr hp₃_mem.1)
    exact mul_neg_of_pos_of_neg (mul_pos hγ hpos_prod) (div_neg_of_neg_of_pos hneg_num hpos_prod)

private lemma three_roots_imp_cuspWindow {κ γ lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (θ : ℝ)
    (hroots : ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      selfActOpenLoopField κ γ θ lam x₁ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₂ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₃ = 0) :
    4 < κ * lam / γ ∧
      cuspPhiMinus (κ * lam / γ) < lam * θ ∧
      lam * θ < cuspPhiPlus (κ * lam / γ) := by
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hr₁, hr₂, hr₃⟩ := hroots
  set η := κ * lam / γ
  set φ := lam * θ
  let p₁ := logisticAct θ lam x₁
  let p₂ := logisticAct θ lam x₂
  let p₃ := logisticAct θ lam x₃
  have hp₁₂ : p₁ < p₂ := logisticAct_strictMono θ hlam hx₁₂
  have hp₂₃ : p₂ < p₃ := logisticAct_strictMono θ hlam hx₂₃
  have hp₁_01 : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨logisticAct_pos θ lam x₁, logisticAct_lt_one θ lam x₁⟩
  have hp₂_01 : p₂ ∈ Ioo (0 : ℝ) 1 := ⟨logisticAct_pos θ lam x₂, logisticAct_lt_one θ lam x₂⟩
  have hp₃_01 : p₃ ∈ Ioo (0 : ℝ) 1 := ⟨logisticAct_pos θ lam x₃, logisticAct_lt_one θ lam x₃⟩
  have hφ_eq : ∀ {x : ℝ}, selfActOpenLoopField κ γ θ lam x = 0 →
      cuspPhiFun η (logisticAct θ lam x) = φ := by
    intro x hx
    have hid := selfActOpenLoopField_mul_eq_cuspPhiFun hγ.ne' κ θ lam x
    rw [hx, mul_zero] at hid
    linarith
  have heq₁ : cuspPhiFun η p₁ = φ := hφ_eq hr₁
  have heq₂ : cuspPhiFun η p₂ = φ := hφ_eq hr₂
  have heq₃ : cuspPhiFun η p₃ = φ := hφ_eq hr₃
  have hη : 4 < η := by
    by_contra hle
    push Not at hle
    exact hp₁₂.ne ((strictAntiOn_cuspPhiFun_of_le_four hle).injOn hp₁_01 hp₂_01
      (heq₁.trans heq₂.symm))
  obtain ⟨_, hp_lt_half, hp_gt_half, _⟩ := cuspProb_Ioo_bounds hη
  have hpm_lt_pp : cuspProbMinus η < cuspProbPlus η := by linarith
  refine ⟨hη, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h_le_pp : ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → p ≤ cuspProbPlus η →
        cuspPhiFun η p = φ → p = cuspProbMinus η := by
      intro p hp hupp heq
      rcases lt_trichotomy p (cuspProbMinus η) with hlt | rfl | hgt
      · have hgt_phi := strictAntiOn_cuspPhiFun_left hη ⟨hp.1, hlt.le⟩
          ⟨by linarith [hp.1, hlt], le_rfl⟩ hlt
        rw [heq, ← cuspPhiMinus_def] at hgt_phi
        linarith
      · rfl
      · have hgt_phi := strictMonoOn_cuspPhiFun_mid hη ⟨le_rfl, hpm_lt_pp.le⟩
          ⟨hgt.le, hupp⟩ hgt
        rw [heq, ← cuspPhiMinus_def] at hgt_phi
        linarith
    rcases le_or_gt p₂ (cuspProbPlus η) with hp₂_le | hp₂_gt
    · have hp₁_eq := h_le_pp hp₁_01 (hp₁₂.le.trans hp₂_le) heq₁
      have hp₂_eq := h_le_pp hp₂_01 hp₂_le heq₂
      exact hp₁₂.ne (hp₁_eq.trans hp₂_eq.symm)
    · exact hp₂₃.ne ((strictAntiOn_cuspPhiFun_right hη).injOn
        ⟨hp₂_gt.le, hp₂_01.2⟩ ⟨(hp₂_gt.trans hp₂₃).le, hp₃_01.2⟩ (heq₂.trans heq₃.symm))
  · by_contra hge
    push Not at hge
    have h_ge_pm : ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) 1 → cuspProbMinus η ≤ p →
        cuspPhiFun η p = φ → p = cuspProbPlus η := by
      intro p hp hlow heq
      rcases lt_trichotomy p (cuspProbPlus η) with hlt | rfl | hgt
      · have hlt_phi := strictMonoOn_cuspPhiFun_mid hη ⟨hlow, hlt.le⟩
          ⟨hpm_lt_pp.le, le_rfl⟩ hlt
        rw [heq, ← cuspPhiPlus_def] at hlt_phi
        linarith
      · rfl
      · have hlt_phi := strictAntiOn_cuspPhiFun_right hη ⟨le_rfl, by linarith [hp.2, hgt]⟩
          ⟨hgt.le, hp.2⟩ hgt
        rw [heq, ← cuspPhiPlus_def] at hlt_phi
        linarith
    rcases le_or_gt (cuspProbMinus η) p₂ with hp₂_ge | hp₂_lt
    · have hp₂_eq := h_ge_pm hp₂_01 hp₂_ge heq₂
      have hp₃_eq := h_ge_pm hp₃_01 (hp₂_ge.trans hp₂₃.le) heq₃
      exact hp₂₃.ne (hp₂_eq.trans hp₃_eq.symm)
    · exact hp₁₂.ne ((strictAntiOn_cuspPhiFun_left hη).injOn
        ⟨hp₁_01.1, (hp₁₂.trans hp₂_lt).le⟩ ⟨hp₂_01.1, hp₂_lt.le⟩ (heq₁.trans heq₂.symm))

/-- **Open-loop cusp bistability theorem** (`IsScalarBistable` form): for `0 < κ`, `0 < γ`,
`0 < lam`, and any `θ : ℝ`, `selfActOpenLoopField κ γ θ lam` is bistable if and only if
`(η, φ) = (κ * lam / γ, lam * θ)` lies strictly inside the cusp region
`4 < η ∧ cuspPhiMinus η < φ ∧ φ < cuspPhiPlus η`. -/
theorem isScalarBistable_selfActOpenLoopField_iff {κ γ lam : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (θ : ℝ) :
    IsScalarBistable (selfActOpenLoopField κ γ θ lam) ↔
      4 < κ * lam / γ ∧
        cuspPhiMinus (κ * lam / γ) < lam * θ ∧
        lam * θ < cuspPhiPlus (κ * lam / γ) := by
  refine ⟨fun h ↦ ?_, cuspWindow_imp_isScalarBistable hκ hγ hlam θ⟩
  obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hzeros, _, _, _⟩ := h
  exact three_roots_imp_cuspWindow hγ hlam θ
    ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, (hzeros x₁).mpr (Or.inl rfl),
      (hzeros x₂).mpr (Or.inr (Or.inl rfl)), (hzeros x₃).mpr (Or.inr (Or.inr rfl))⟩

/-- **Exact open-loop cusp bistability theorem** (three hyperbolic equilibria `0 < x₁ < x₂ < x₃`
with alternating derivative signs `< 0`, `> 0`, `< 0`): holds for `0 < κ`, `0 < γ`, `0 < lam`, and
any `θ : ℝ` if and only if `4 < κ * lam / γ` and
`cuspPhiMinus (κ * lam / γ) < lam * θ < cuspPhiPlus (κ * lam / γ)`. -/
theorem selfActOpenLoop_hasThreeEquilibria_iff {κ γ lam : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (θ : ℝ) :
    (∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      selfActOpenLoopField κ γ θ lam x₁ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₂ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₃ = 0 ∧
      deriv (selfActOpenLoopField κ γ θ lam) x₁ < 0 ∧
      0 < deriv (selfActOpenLoopField κ γ θ lam) x₂ ∧
      deriv (selfActOpenLoopField κ γ θ lam) x₃ < 0) ↔
      4 < κ * lam / γ ∧
        cuspPhiMinus (κ * lam / γ) < lam * θ ∧
        lam * θ < cuspPhiPlus (κ * lam / γ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hr₁, hr₂, hr₃, _, _, _⟩ := h
    exact three_roots_imp_cuspWindow hγ hlam θ ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hr₁, hr₂, hr₃⟩
  · obtain ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hzeros, hd₁, hd₂, hd₃⟩ :=
      cuspWindow_imp_isScalarBistable hκ hγ hlam θ h
    exact ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃,
      (hzeros x₁).mpr (Or.inl rfl), (hzeros x₂).mpr (Or.inr (Or.inl rfl)),
      (hzeros x₃).mpr (Or.inr (Or.inr rfl)), hd₁, hd₂, hd₃⟩

/-- Minimal-assumption three-equilibrium characterization for `LogisticGRN.selfActOpenLoopField`:
mere existence of three distinct roots `x₁ < x₂ < x₃` on `ℝ` is equivalent to the strict cusp
inequalities. -/
theorem selfActOpenLoop_exists_three_roots_iff {κ γ lam : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (θ : ℝ) :
    (∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      selfActOpenLoopField κ γ θ lam x₁ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₂ = 0 ∧
      selfActOpenLoopField κ γ θ lam x₃ = 0) ↔
      4 < κ * lam / γ ∧
        cuspPhiMinus (κ * lam / γ) < lam * θ ∧
        lam * θ < cuspPhiPlus (κ * lam / γ) := by
  refine ⟨three_roots_imp_cuspWindow hγ hlam θ, fun h ↦ ?_⟩
  obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hr₁, hr₂, hr₃, _, _, _⟩ :=
    (selfActOpenLoop_hasThreeEquilibria_iff hκ hγ hlam θ).mpr h
  exact ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hr₁, hr₂, hr₃⟩

end CuspBistability

end LogisticGRN

end Papers.arxiv_2606_08798

end
