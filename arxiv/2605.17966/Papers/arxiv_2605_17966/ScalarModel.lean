module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_17966.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Closed-Loop Model, Confounding at Zero Dither, and Residual Input Variance

Formalizes the scalar closed-loop system, deterministic confounding invariance at $\epsilon = 0$,
and population/empirical residual input variance ($\mathbb{E}[u_\perp^2] = \epsilon^2$) from
Section 5 of Yue Wu, *"Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data"*
(`arXiv:2605.17966`).

## Main declarations

- `Papers.arxiv_2605_17966.ScalarLatent`, `scalarState`, `scalarInput`, `scalarTrajectory`:
  scalar dynamics $x_{k+1} = a x_k + b u_k + e_k$ under $u_k = \kappa x_k + \epsilon v_k$.
- `Papers.arxiv_2605_17966.scalarTrajectory_confound_shift`,
  `Papers.arxiv_2605_17966.scalarStep_counterfactual_diff`,
  `Papers.arxiv_2605_17966.scalarTrajLaw_eq_of_dither_zero`,
  `Papers.arxiv_2605_17966.not_identifiable_of_dither_zero`: confounding invariance along
  $(a - \kappa t, b + t)$, counterfactual divergence, and non-identifiability when $\epsilon = 0$.
- `Papers.arxiv_2605_17966.scalarTrajectoryEquiv`: measurable equivalence between latent noise
  `(x₀, v, e)` and trajectories `(x, u)` when $\epsilon \ne 0$.
- `Papers.arxiv_2605_17966.integral_residual_mul_state_eq_zero`,
  `Papers.arxiv_2605_17966.integral_residual_sq_eq_dither_sq`,
  `Papers.arxiv_2605_17966.integral_scalarTraj_residual_sq`,
  `Papers.arxiv_2605_17966.cint_scalar_dither`,
  `Papers.arxiv_2605_17966.cint_unit_eq_mean_sq_of_orthog`: $\mathbb{E}[u_\perp^2] = \epsilon^2$
  and 1D certificate scaling $C_{\mathrm{int}} \propto \epsilon^2$.

## Source correspondence

- `main.tex`, Section 5 (lines 241–258).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Scalar Closed-Loop Model and Confounding at $\epsilon = 0$ -/

section ScalarModel

/-- Latent probability space `(x₀, v, e)` of initial state, dither, and transition noise. -/
abbrev ScalarLatent (N : ℕ) : Type := ℝ × (Fin N → ℝ) × (Fin N → ℝ)

/-- State trajectory $x_0, \dots, x_N$ of $x_{k+1} = a x_k + b u_k + e_k$ under feedback
$u_k = \kappa x_k + \epsilon v_k$. -/
def scalarState (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.induction x₀ (fun k xk ↦ a * xk + b * (κ * xk + ε * v k) + e k)

lemma scalarState_def (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    scalarState a b κ ε N x₀ v e =
      Fin.induction x₀ (fun k xk ↦ a * xk + b * (κ * xk + ε * v k) + e k) := by
  rfl

@[simp]
theorem scalarState_zero (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    scalarState a b κ ε N x₀ v e 0 = x₀ := by
  rw [scalarState_def]; exact Fin.induction_zero _ _

@[simp]
theorem scalarState_succ (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) (k : Fin N) :
    scalarState a b κ ε N x₀ v e k.succ =
      a * scalarState a b κ ε N x₀ v e k.castSucc +
        b * (κ * scalarState a b κ ε N x₀ v e k.castSucc + ε * v k) + e k := by
  rw [scalarState_def]; exact Fin.induction_succ _ _ k

/-- Control input sequence $u_k = \kappa x_k + \epsilon v_k$ for $k = 0, \dots, N-1$. -/
def scalarInput (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) (k : Fin N) : ℝ :=
  κ * scalarState a b κ ε N x₀ v e k.castSucc + ε * v k

lemma scalarInput_def (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    scalarInput a b κ ε N x₀ v e =
      fun k ↦ κ * scalarState a b κ ε N x₀ v e k.castSucc + ε * v k := by rfl

@[simp]
theorem scalarInput_apply (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) (k : Fin N) :
    scalarInput a b κ ε N x₀ v e k =
      κ * scalarState a b κ ε N x₀ v e k.castSucc + ε * v k := by rfl

/-- Full closed-loop trajectory $(x, u) \in \mathbb{R}^{N+1} \times \mathbb{R}^N$. -/
def scalarTrajectory (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    (Fin (N + 1) → ℝ) × (Fin N → ℝ) :=
  (scalarState a b κ ε N x₀ v e, scalarInput a b κ ε N x₀ v e)

lemma scalarTrajectory_def (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    scalarTrajectory a b κ ε N x₀ v e =
      (scalarState a b κ ε N x₀ v e, scalarInput a b κ ε N x₀ v e) := by rfl

@[simp]
theorem scalarTrajectory_fst (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    (scalarTrajectory a b κ ε N x₀ v e).1 = scalarState a b κ ε N x₀ v e := by rfl

@[simp]
theorem scalarTrajectory_snd (a b κ ε : ℝ) (N : ℕ) (x₀ : ℝ) (v e : Fin N → ℝ) :
    (scalarTrajectory a b κ ε N x₀ v e).2 = scalarInput a b κ ε N x₀ v e := by rfl

theorem continuous_scalarState (a b κ ε : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    Continuous (fun ω : ScalarLatent N ↦ scalarState a b κ ε N ω.1 ω.2.1 ω.2.2 i) := by
  induction i using Fin.induction with
  | zero => simp_rw [scalarState_zero]; exact continuous_fst
  | succ k ih =>
      simp_rw [scalarState_succ]
      have hv : Continuous (fun ω : ScalarLatent N ↦ ω.2.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp continuous_snd)
      have he : Continuous (fun ω : ScalarLatent N ↦ ω.2.2 k) :=
        (continuous_apply k).comp (continuous_snd.comp continuous_snd)
      fun_prop

theorem continuous_scalarTrajectory (a b κ ε : ℝ) (N : ℕ) :
    Continuous (fun ω : ScalarLatent N ↦ scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2) := by
  have hx : Continuous (fun ω : ScalarLatent N ↦ scalarState a b κ ε N ω.1 ω.2.1 ω.2.2) :=
    continuous_pi (continuous_scalarState a b κ ε N)
  have hu : Continuous (fun ω : ScalarLatent N ↦ scalarInput a b κ ε N ω.1 ω.2.1 ω.2.2) := by
    refine continuous_pi fun k ↦ ?_
    simp_rw [scalarInput_apply]
    have hx_k := continuous_scalarState a b κ ε N k.castSucc
    have hv_k : Continuous (fun ω : ScalarLatent N ↦ ω.2.1 k) :=
      (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    fun_prop
  exact hx.prodMk hu

theorem measurable_scalarTrajectory (a b κ ε : ℝ) (N : ℕ) :
    Measurable (fun ω : ScalarLatent N ↦ scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2) :=
  (continuous_scalarTrajectory a b κ ε N).measurable

/-- **Confounding shift identity**: shifting `(a, b)` along `(a - κ t, b + t)` leaves the
closed-loop trajectory identical to shifting the transition noise `e k` by `t * ε * v k`. -/
theorem scalarTrajectory_confound_shift (a b κ ε t : ℝ) (N : ℕ) (x₀ : ℝ)
    (v e : Fin N → ℝ) :
    scalarTrajectory (a - κ * t) (b + t) κ ε N x₀ v e =
      scalarTrajectory a b κ ε N x₀ v (fun k ↦ e k + t * ε * v k) := by
  have hx : scalarState (a - κ * t) (b + t) κ ε N x₀ v e =
      scalarState a b κ ε N x₀ v (fun k ↦ e k + t * ε * v k) := by
    ext i
    induction i using Fin.induction with
    | zero => rw [scalarState_zero, scalarState_zero]
    | succ k ih => rw [scalarState_succ, scalarState_succ, ih]; ring
  refine Prod.ext hx ?_
  ext k
  simp only [scalarTrajectory_snd, scalarInput_apply, hx]

/-- At zero dither (`ε = 0`), every parameter pair `(a + κ (b - b'), b')` generates the exact
same trajectory as `(a, b)`. -/
theorem scalarTrajectory_eq_of_dither_zero (a b b' κ : ℝ) (N : ℕ) (x₀ : ℝ)
    (v e : Fin N → ℝ) :
    scalarTrajectory (a + κ * (b - b')) b' κ 0 N x₀ v e =
      scalarTrajectory a b κ 0 N x₀ v e := by
  have h := scalarTrajectory_confound_shift a b κ 0 (b' - b) N x₀ v e
  have ha : a - κ * (b' - b) = a + κ * (b - b') := by ring
  have hb : b + (b' - b) = b' := by ring
  have he : (fun k ↦ e k + (b' - b) * 0 * v k) = e := by ext k; ring
  rwa [ha, hb, he] at h

/-- On a counterfactual input `u ≠ κ x`, confounded parameters `(a + κ (b - b'), b')` and
`(a, b)` yield distinct next-step predictions `(b' - b) * (u - κ * x)` when `b' ≠ b`. -/
theorem scalarStep_counterfactual_diff (a b b' κ x u : ℝ) :
    ((a + κ * (b - b')) * x + b' * u) - (a * x + b * u) = (b' - b) * (u - κ * x) := by
  ring

/-- Inverse map recovering latent `(x₀, v, e)` from trajectory `(x, u)` when `ε ≠ 0`. -/
def scalarTrajectoryInv (a b κ ε : ℝ) (N : ℕ)
    (p : (Fin (N + 1) → ℝ) × (Fin N → ℝ)) : ScalarLatent N :=
  (p.1 0, fun k ↦ (p.2 k - κ * p.1 k.castSucc) / ε,
    fun k ↦ p.1 k.succ - a * p.1 k.castSucc - b * p.2 k)

lemma scalarTrajectoryInv_def (a b κ ε : ℝ) (N : ℕ)
    (p : (Fin (N + 1) → ℝ) × (Fin N → ℝ)) :
    scalarTrajectoryInv a b κ ε N p =
      (p.1 0, fun k ↦ (p.2 k - κ * p.1 k.castSucc) / ε,
        fun k ↦ p.1 k.succ - a * p.1 k.castSucc - b * p.2 k) := by rfl

theorem continuous_scalarTrajectoryInv (a b κ ε : ℝ) (N : ℕ) :
    Continuous (scalarTrajectoryInv a b κ ε N) := by
  have h1 : Continuous (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have h2 : Continuous (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) ↦
      fun k ↦ (p.2 k - κ * p.1 k.castSucc) / ε) := continuous_pi fun k ↦ by fun_prop
  have h3 : Continuous (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) ↦
      fun k ↦ p.1 k.succ - a * p.1 k.castSucc - b * p.2 k) := continuous_pi fun k ↦ by fun_prop
  exact h1.prodMk (h2.prodMk h3)

theorem scalarTrajectoryInv_leftInverse (a b κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (ω : ScalarLatent N) :
    scalarTrajectoryInv a b κ ε N (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2) = ω := by
  rcases ω with ⟨x₀, v, e⟩
  refine Prod.ext (scalarState_zero a b κ ε N x₀ v e) (Prod.ext ?_ ?_)
  · ext k
    simp only [scalarTrajectoryInv_def, scalarTrajectory_fst, scalarTrajectory_snd,
      scalarInput_apply]
    field_simp [hε]; ring
  · ext k
    simp only [scalarTrajectoryInv_def, scalarTrajectory_fst, scalarTrajectory_snd,
      scalarState_succ, scalarInput_apply]
    ring

theorem scalarTrajectoryInv_rightInverse (a b κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (p : (Fin (N + 1) → ℝ) × (Fin N → ℝ)) :
    scalarTrajectory a b κ ε N (scalarTrajectoryInv a b κ ε N p).1
      (scalarTrajectoryInv a b κ ε N p).2.1 (scalarTrajectoryInv a b κ ε N p).2.2 = p := by
  rcases p with ⟨x, u⟩
  have hx : scalarState a b κ ε N (scalarTrajectoryInv a b κ ε N (x, u)).1
      (scalarTrajectoryInv a b κ ε N (x, u)).2.1
      (scalarTrajectoryInv a b κ ε N (x, u)).2.2 = x := by
    ext i
    induction i using Fin.induction with
    | zero => exact scalarState_zero _ _ _ _ _ _ _ _
    | succ k ih =>
        rw [scalarState_succ, ih]; simp only [scalarTrajectoryInv_def]; field_simp [hε]; ring
  refine Prod.ext hx ?_
  ext k
  rw [scalarTrajectory_snd, scalarInput_apply, hx]
  simp only [scalarTrajectoryInv_def]; field_simp [hε]; ring

/-- When `ε ≠ 0`, `scalarTrajectory` is a measurable equivalence between latent `(x₀, v, e)`
and observed closed-loop trajectories `(x, u)`. -/
def scalarTrajectoryEquiv (a b κ ε : ℝ) (hε : ε ≠ 0) (N : ℕ) :
    ScalarLatent N ≃ᵐ (Fin (N + 1) → ℝ) × (Fin N → ℝ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun ω ↦ scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2
      invFun := scalarTrajectoryInv a b κ ε N
      left_inv := scalarTrajectoryInv_leftInverse a b κ hε N
      right_inv := scalarTrajectoryInv_rightInverse a b κ hε N
      continuous_toFun := continuous_scalarTrajectory a b κ ε N
      continuous_invFun := continuous_scalarTrajectoryInv a b κ ε N }

@[simp]
theorem scalarTrajectoryEquiv_apply (a b κ ε : ℝ) (hε : ε ≠ 0) (N : ℕ)
    (ω : ScalarLatent N) :
    scalarTrajectoryEquiv a b κ ε hε N ω = scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2 := by rfl

/-- Product probability measure on `ScalarLatent N` with initial state distribution `μ₀`,
i.i.d. dither law `ν`, and i.i.d. Gaussian transition noise `N(0, σ²)`. -/
def scalarLatentMeasure (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    Measure (ScalarLatent N) :=
  μ₀.prod ((Measure.pi fun _ : Fin N ↦ ν).prod
    (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 (σ ^ 2)))

lemma scalarLatentMeasure_def (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    scalarLatentMeasure N μ₀ ν σ =
      μ₀.prod ((Measure.pi fun _ : Fin N ↦ ν).prod
        (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 (σ ^ 2))) := by
  rfl

theorem isProbabilityMeasure_scalarLatentMeasure (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (scalarLatentMeasure N μ₀ ν σ) := by
  rw [scalarLatentMeasure_def]
  infer_instance

lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Trajectory distribution on `(Fin (N + 1) → ℝ) × (Fin N → ℝ)` under `(a, b, κ, ε)`. -/
def scalarTrajLaw (a b κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    Measure ((Fin (N + 1) → ℝ) × (Fin N → ℝ)) :=
  (scalarLatentMeasure N μ₀ ν σ).map
    (fun ω : ScalarLatent N ↦ scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2)

lemma scalarTrajLaw_def (a b κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    scalarTrajLaw a b κ ε N μ₀ ν σ =
      (scalarLatentMeasure N μ₀ ν σ).map
        (fun ω : ScalarLatent N ↦ scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2) := by
  rfl

theorem isProbabilityMeasure_scalarTrajLaw (a b κ ε : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (scalarTrajLaw a b κ ε N μ₀ ν σ) := by
  rw [scalarTrajLaw_def]
  have : IsProbabilityMeasure (scalarLatentMeasure N μ₀ ν σ) :=
    isProbabilityMeasure_scalarLatentMeasure N μ₀ ν σ
  exact isProbabilityMeasure_map_of_measurable (measurable_scalarTrajectory a b κ ε N)

/-- 1D confounded submodel `b ↦ scalarTrajLaw (a_cl - κ * b) b κ ε N μ₀ ν σ` keeping the
closed-loop coefficient `a + κ * b = a_cl` invariant. -/
def scalarConfoundedLaw (a_cl κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) (b : ℝ) :
    Measure ((Fin (N + 1) → ℝ) × (Fin N → ℝ)) :=
  scalarTrajLaw (a_cl - κ * b) b κ ε N μ₀ ν σ

lemma scalarConfoundedLaw_def (a_cl κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) (b : ℝ) :
    scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b =
      scalarTrajLaw (a_cl - κ * b) b κ ε N μ₀ ν σ := by
  rfl

theorem scalarConfoundedLaw_self (a b κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    scalarConfoundedLaw (a + κ * b) κ ε N μ₀ ν σ b =
      scalarTrajLaw a b κ ε N μ₀ ν σ := by
  rw [scalarConfoundedLaw_def]
  ring_nf

theorem isProbabilityMeasure_scalarConfoundedLaw (a_cl κ ε : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) (b : ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b) :=
  isProbabilityMeasure_scalarTrajLaw (a_cl - κ * b) b κ ε N μ₀ ν σ

/-- When `ε = 0`, every confounded parameter pair `(a + κ (b - b'), b')` induces the exact
same trajectory law as `(a, b)`. -/
theorem scalarTrajLaw_eq_of_dither_zero (a b b' κ : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) :
    scalarTrajLaw (a + κ * (b - b')) b' κ 0 N μ₀ ν σ =
      scalarTrajLaw a b κ 0 N μ₀ ν σ := by
  simp only [scalarTrajLaw_def]
  congr 1
  ext ω : 1
  exact scalarTrajectory_eq_of_dither_zero a b b' κ N ω.1 ω.2.1 ω.2.2

/-- **Non-identifiability at $\epsilon = 0$** (`prop:scaling`): for any `(a, b, κ)` there
exists a distinct control coefficient `b' ≠ b` and matching `a'` yielding the identical
closed-loop trajectory distribution. -/
theorem not_identifiable_of_dither_zero (a b κ : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) :
    ∃ a' b' : ℝ, b' ≠ b ∧
      scalarTrajLaw a' b' κ 0 N μ₀ ν σ = scalarTrajLaw a b κ 0 N μ₀ ν σ :=
  ⟨a + κ * (b - (b + 1)), b + 1, by linarith,
    scalarTrajLaw_eq_of_dither_zero a b (b + 1) κ N μ₀ ν σ⟩

end ScalarModel

/-! ### 2. Population Residual Input Variance $\mathbb{E}[u_\perp^2] = \epsilon^2$ & Bridge -/

section ResidualVariance

/-- Regression orthogonality of residualized dither `u - κ x = ε v` against state `x` when
`v` is zero-mean and independent of `x` (Section 5, L250–256). -/
theorem integral_residual_mul_state_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x v : Ω → ℝ} (κ ε : ℝ) (hInd : IndepFun v x P) (hv_meas : AEStronglyMeasurable v P)
    (hx_meas : AEStronglyMeasurable x P) (hv_mean : ∫ ω, v ω ∂P = 0) :
    ∫ ω, ((κ * x ω + ε * v ω) - κ * x ω) * x ω ∂P = 0 := by
  have hsimp : (fun ω ↦ ((κ * x ω + ε * v ω) - κ * x ω) * x ω) =
      fun ω ↦ ε * (v ω * x ω) := by
    ext ω; ring
  rw [hsimp, integral_const_mul, hInd.integral_fun_mul_eq_mul_integral hv_meas hx_meas,
    hv_mean, zero_mul, mul_zero]

/-- **Population residual input variance** (`L255`): under `u = κ x + ε v` with
unit-variance dither `E[v^2] = 1`, the residual input variance equals `ε^2`. -/
theorem integral_residual_sq_eq_dither_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x v : Ω → ℝ} (κ ε : ℝ) (hv_var : ∫ ω, v ω ^ 2 ∂P = 1) :
    ∫ ω, ((κ * x ω + ε * v ω) - κ * x ω) ^ 2 ∂P = ε ^ 2 := by
  have hsimp : (fun ω ↦ ((κ * x ω + ε * v ω) - κ * x ω) ^ 2) = fun ω ↦ ε ^ 2 * v ω ^ 2 := by
    ext ω; ring
  rw [hsimp, integral_const_mul, hv_var, mul_one]

/-- Trajectory-model residual input variance at every step `k : Fin N`:
`E[(u_k - κ x_k)^2] = ε^2` whenever `E[v^2] = 1`. -/
theorem integral_scalarTraj_residual_sq (a b κ ε : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv_var : ∫ v, v ^ 2 ∂ν = 1) (k : Fin N) :
    ∫ ω : ScalarLatent N,
      ((scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).2 k -
        κ * (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc) ^ 2
        ∂(scalarLatentMeasure N μ₀ ν σ) = ε ^ 2 := by
  have hres : ∀ ω : ScalarLatent N,
      ((scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).2 k -
        κ * (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc) ^ 2 =
      ε ^ 2 * (ω.2.1 k) ^ 2 := fun ω ↦ by
    simp only [scalarTrajectory_fst, scalarTrajectory_snd, scalarInput_apply]
    ring
  simp_rw [hres, integral_const_mul]
  let πv : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν
  have hmp : MeasurePreserving (fun ω : ScalarLatent N ↦ ω.2.1 k)
      (scalarLatentMeasure N μ₀ ν σ) ν := by
    have h₁ : MeasurePreserving (fun ω : ScalarLatent N ↦ ω.2.1)
        (scalarLatentMeasure N μ₀ ν σ) πv := by
      rw [scalarLatentMeasure_def]
      exact measurePreserving_fst.comp measurePreserving_snd
    exact (measurePreserving_eval (fun _ : Fin N ↦ ν) k).comp h₁
  have hint : ∫ y : ℝ, y ^ 2 ∂((scalarLatentMeasure N μ₀ ν σ).map (fun ω ↦ ω.2.1 k)) =
      ∫ ω, (ω.2.1 k) ^ 2 ∂(scalarLatentMeasure N μ₀ ν σ) :=
    integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) ν))
  rw [hmp.map_eq, hv_var] at hint
  rw [← hint, mul_one]

private lemma scalarState_eq_of_eq_lt {N : ℕ} {a b κ ε x₀ : ℝ} {v₁ v₂ e₁ e₂ : Fin N → ℝ} :
    ∀ (i : Fin (N + 1)), (∀ j : Fin N, j.1 < i.1 → v₁ j = v₂ j) →
      (∀ j : Fin N, j.1 < i.1 → e₁ j = e₂ j) →
      scalarState a b κ ε N x₀ v₁ e₁ i = scalarState a b κ ε N x₀ v₂ e₂ i := by
  intro i
  induction i using Fin.induction with
  | zero => intro _ _; simp [scalarState_zero]
  | succ k ih =>
      intro hv he
      rw [scalarState_succ, scalarState_succ]
      have hk_lt : k.1 < k.succ.1 := Nat.lt_succ_self k.1
      have hih := ih (fun j hj ↦ hv j (Nat.lt_trans hj hk_lt))
        (fun j hj ↦ he j (Nat.lt_trans hj hk_lt))
      rw [hih, hv k hk_lt, he k hk_lt]

private lemma memLp_scalarState (a b κ ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hμ₀ : MemLp id 2 μ₀) (hν : MemLp id 2 ν) (i : Fin (N + 1)) :
    MemLp (fun ω : ScalarLatent N ↦ scalarState a b κ ε N ω.1 ω.2.1 ω.2.2 i)
      2 (scalarLatentMeasure N μ₀ ν σ) := by
  have : IsProbabilityMeasure (scalarLatentMeasure N μ₀ ν σ) :=
    isProbabilityMeasure_scalarLatentMeasure N μ₀ ν σ
  induction i using Fin.induction with
  | zero =>
      simp_rw [scalarState_zero]
      rw [scalarLatentMeasure_def]
      exact hμ₀.comp_measurePreserving measurePreserving_fst
  | succ k ih =>
      simp_rw [scalarState_succ]
      have hv : MemLp (fun ω : ScalarLatent N ↦ ω.2.1 k)
          2 (scalarLatentMeasure N μ₀ ν σ) := by
        rw [scalarLatentMeasure_def]
        exact hν.comp_measurePreserving
          ((measurePreserving_eval (fun _ ↦ ν) k).comp
            (measurePreserving_fst.comp measurePreserving_snd))
      have he : MemLp (fun ω : ScalarLatent N ↦ ω.2.2 k)
          2 (scalarLatentMeasure N μ₀ ν σ) := by
        rw [scalarLatentMeasure_def]
        exact (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
          ((measurePreserving_eval (fun _ ↦ gaussianReal 0 (σ ^ 2)) k).comp
            (measurePreserving_snd.comp measurePreserving_snd))
      exact ((ih.const_mul a).add (((ih.const_mul κ).add (hv.const_mul ε)).const_mul b)).add he

/-- Trajectory-model regression orthogonality at every step `k : Fin N`:
`E[(u_k - κ x_k) * x_k] = 0` whenever `E[v] = 0`. -/
theorem integral_scalarTraj_residual_mul_state_eq_zero (a b κ ε : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hμ₀ : MemLp id 2 μ₀) (hν : MemLp id 2 ν) (hv_mean : ∫ v, v ∂ν = 0) (k : Fin N) :
    ∫ ω : ScalarLatent N,
      ((scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).2 k -
        κ * (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc) *
        (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc
        ∂(scalarLatentMeasure N μ₀ ν σ) = 0 := by
  have : IsProbabilityMeasure (scalarLatentMeasure N μ₀ ν σ) :=
    isProbabilityMeasure_scalarLatentMeasure N μ₀ ν σ
  have hx_lp := memLp_scalarState a b κ ε N μ₀ ν σ hμ₀ hν k.castSucc
  let πv : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν
  let πe : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2)
  have hv_lp : MemLp (fun ω : ScalarLatent N ↦ ω.2.1 k) 2 (scalarLatentMeasure N μ₀ ν σ) := by
    rw [scalarLatentMeasure_def]
    exact hν.comp_measurePreserving
      ((measurePreserving_eval (fun _ : Fin N ↦ ν) k).comp
        (measurePreserving_fst.comp measurePreserving_snd))
  have hprod_int : Integrable (fun ω : ScalarLatent N ↦
      ω.2.1 k * scalarState a b κ ε N ω.1 ω.2.1 ω.2.2 k.castSucc)
      (scalarLatentMeasure N μ₀ ν σ) :=
    hv_lp.integrable_mul hx_lp
  have hsimp : (fun ω : ScalarLatent N ↦
      ((scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).2 k -
        κ * (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc) *
        (scalarTrajectory a b κ ε N ω.1 ω.2.1 ω.2.2).1 k.castSucc) =
      fun ω ↦ ε * (ω.2.1 k * scalarState a b κ ε N ω.1 ω.2.1 ω.2.2 k.castSucc) := by
    ext ω; simp only [scalarTrajectory_fst, scalarTrajectory_snd, scalarInput_apply]; ring
  rw [hsimp, integral_const_mul]
  rcases N with _ | M
  · exact k.elim0
  rw [scalarLatentMeasure_def, integral_prod _ hprod_int]
  have hinner_zero : ∀ᵐ x₀ ∂μ₀,
      ∫ ve : (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ),
        ve.1 k * scalarState a b κ ε (M + 1) x₀ ve.1 ve.2 k.castSucc ∂(πv.prod πe) = 0 := by
    filter_upwards [hprod_int.prod_right_ae] with x₀ hx₀
    rw [integral_prod_symm _ hx₀]
    refine integral_eq_zero_of_ae ?_
    let p_succ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) k
    have hp_succ : MeasurePreserving p_succ πv (ν.prod (Measure.pi fun _ : Fin M ↦ ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ν) k
    filter_upwards [hx₀.prod_left_ae] with e _
    have hind : ∀ v : Fin (M + 1) → ℝ,
        v k * scalarState a b κ ε (M + 1) x₀ v e k.castSucc =
          (fun z : ℝ × (Fin M → ℝ) ↦
            z.1 * scalarState a b κ ε (M + 1) x₀ (p_succ.symm (0, z.2)) e k.castSucc)
            (p_succ v) := fun v ↦ by
      dsimp only [p_succ]
      congr 1
      refine scalarState_eq_of_eq_lt k.castSucc (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      have hj_ne : j ≠ k := fun hjk ↦ by subst hjk; exact Nat.lt_irrefl _ hj
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj_ne
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      rw [Fin.insertNth_apply_succAbove]; rfl
    dsimp only [πv] at hp_succ
    rw [integral_congr_ae (ae_of_all _ hind),
      hp_succ.integral_comp' (fun z : ℝ × (Fin M → ℝ) ↦
        z.1 * scalarState a b κ ε (M + 1) x₀ (p_succ.symm (0, z.2)) e k.castSucc),
      integral_prod_mul (fun z₁ : ℝ ↦ z₁)
        (fun z₂ : Fin M → ℝ ↦
          scalarState a b κ ε (M + 1) x₀ (p_succ.symm (0, z₂)) e k.castSucc),
      hv_mean, zero_mul, Pi.zero_apply]
  rw [integral_congr_ae hinner_zero, integral_zero, mul_zero]

/-- **1D `Defs.lean` residual input bridge**: under `U = K * Z + ε • V`, the residualized
input satisfies `residualInput Z U = ε • residualInput Z V`. -/
theorem residualInput_scalar_dither {ιZ ιU ιN : Type*} [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (V : Matrix ιU ιN ℝ) (K : Matrix ιU ιZ ℝ) (ε : ℝ) :
    residualInput Z (K * Z + ε • V) = ε • residualInput Z V := by
  rw [residualInput_def, residualInput_def, Matrix.add_mul, Matrix.mul_assoc,
    mul_stateProjCompl_eq_zero, Matrix.mul_zero, zero_add, Matrix.smul_mul]

/-- **1D `Defs.lean` certificate bridge**: `cint Z (K * Z + ε • V) = ε ^ 2 * cint Z V`. -/
theorem cint_scalar_dither {ιZ ιU ιN : Type*} [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (V : Matrix ιU ιN ℝ) (K : Matrix ιU ιZ ℝ) (ε : ℝ) :
    cint Z (K * Z + ε • V) = ε ^ 2 * cint Z V := by
  rw [cint_def, cint_def, residualInput_scalar_dither]
  have hmul : (ε • residualInput Z V) * (ε • residualInput Z V)ᵀ =
      (ε ^ 2) • (residualInput Z V * (residualInput Z V)ᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  rw [hmul, smul_comm]
  have hsymm : (((Fintype.card ιN : ℝ)⁻¹) •
      (residualInput Z V * (residualInput Z V)ᵀ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (residualInput_mul_transpose_isSymm Z V).eq]
  exact lambdaMin_smul_nonneg hsymm (sq_nonneg ε)

private lemma lambdaMin_unit_eq (A : Matrix Unit Unit ℝ) (hA : A.IsHermitian) :
    A.lambdaMin = A () () := by
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMin
  have hvec := hA.eigenvalues_eq i
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hsq : (hA.eigenvectorBasis i).ofLp () ^ 2 = 1 := by
    have hnorm_sq : ‖hA.eigenvectorBasis i‖ ^ 2 = (hA.eigenvectorBasis i).ofLp () ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, one_pow] at hnorm_sq
    exact hnorm_sq.symm
  rw [← hi, hvec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, PUnit.default_eq_unit, star_trivial,
    RCLike.re_to_real]
  calc
    (hA.eigenvectorBasis i).ofLp () * (A () () * (hA.eigenvectorBasis i).ofLp ())
        = (hA.eigenvectorBasis i).ofLp () ^ 2 * A () () := by ring
    _ = A () () := by rw [hsq, one_mul]

/-- In the scalar `Unit × Fin N` case with `u = κ • Z + ε • V`, the conditional intervention
certificate satisfies `cint Z U ≤ ε^2 * N⁻¹ * ∑ k, V () k ^ 2`. -/
theorem cint_unit_le_mean_sq {N : ℕ} (Z V : Matrix Unit (Fin N) ℝ) (κ ε : ℝ) :
    cint Z (κ • Z + ε • V) ≤ ε ^ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, V () k ^ 2) := by
  have hsmul : κ • Z + ε • V = (Matrix.of fun (_ _ : Unit) ↦ κ) * Z + ε • V := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsmul, cint_scalar_dither, cint_def]
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hsymm : (((N : ℝ)⁻¹) • (residualInput Z V * (residualInput Z V)ᵀ)).IsHermitian := by
    rw [← hcard]; exact (empResidualCov_posSemidef Z V).isHermitian
  rw [hcard, lambdaMin_unit_eq _ hsymm]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg ε)
  rw [residualInput_mul_transpose_eq, stateProjCompl_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.sub_apply]
  let w : Fin N → ℝ := fun k ↦ V () k
  have hquad : (V * stateProj Z * Vᵀ) () () = ∑ k : Fin N, (stateProj Z *ᵥ w) k ^ 2 := by
    have h1 : (V * stateProj Z * Vᵀ) () () = w ⬝ᵥ (stateProj Z *ᵥ w) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(stateProj_isSymm Z).apply j k]
      ring
    have h2 : w ⬝ᵥ (stateProj Z *ᵥ w) = (stateProj Z *ᵥ w) ⬝ᵥ (stateProj Z *ᵥ w) := by
      calc
        w ⬝ᵥ (stateProj Z *ᵥ w)
            = w ⬝ᵥ ((stateProj Z * stateProj Z) *ᵥ w) := by rw [stateProj_mul_self]
        _ = w ⬝ᵥ (stateProj Z *ᵥ (stateProj Z *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
        _ = ((stateProj Z)ᵀ *ᵥ w) ⬝ᵥ (stateProj Z *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (stateProj Z *ᵥ w) ⬝ᵥ (stateProj Z *ᵥ w) := by rw [(stateProj_isSymm Z).eq]
    rw [h1, h2]
    simp only [dotProduct, sq]
  have hnonneg : 0 ≤ (V * stateProj Z * Vᵀ) () () := by
    rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiag : (V * Vᵀ) () () = ∑ k : Fin N, V () k ^ 2 := by simp [Matrix.mul_apply, sq]
  rw [← hdiag]
  linarith

/-- When the dither vector `V` is empirically orthogonal to the state `Z` (`Z * Vᵀ = 0`),
`cint Z (κ • Z + ε • V)` attains exact equality `ε ^ 2 * (N⁻¹ * ∑ k, V () k ^ 2)`. -/
theorem cint_unit_eq_mean_sq_of_orthog {N : ℕ} (Z V : Matrix Unit (Fin N) ℝ) (κ ε : ℝ)
    (horth : Z * Vᵀ = 0) :
    cint Z (κ • Z + ε • V) = ε ^ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, V () k ^ 2) := by
  have hsmul : κ • Z + ε • V = (Matrix.of fun (_ _ : Unit) ↦ κ) * Z + ε • V := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsmul, cint_scalar_dither, cint_def]
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hsymm : (((N : ℝ)⁻¹) • (residualInput Z V * (residualInput Z V)ᵀ)).IsHermitian := by
    rw [← hcard]; exact (empResidualCov_posSemidef Z V).isHermitian
  rw [hcard, lambdaMin_unit_eq _ hsymm]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hVT : (stateProj Z) * Vᵀ = 0 := by
    rw [stateProj_def, Matrix.mul_assoc, Matrix.mul_assoc, horth, Matrix.mul_zero,
      Matrix.mul_zero]
  have hres : residualInput Z V * (residualInput Z V)ᵀ = V * Vᵀ := by
    rw [residualInput_mul_transpose_eq, stateProjCompl_def, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc, hVT, Matrix.mul_zero, sub_zero]
  rw [hres]
  simp [Matrix.mul_apply, sq]

end ResidualVariance

end Papers.arxiv_2605_17966
