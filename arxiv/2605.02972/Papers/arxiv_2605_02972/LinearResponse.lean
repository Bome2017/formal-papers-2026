module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Erez, "Non-Monotone Response Modules
   and Cascades from the EML Operator for Reduced Models of Biological Dynamics",
   arXiv:2605.02972, https://arxiv.org/abs/2605.02972. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02972.EMLModule
public import Papers.arxiv_2605_02972.SymbolicGrammar
public import Papers.arxiv_2605_02972.RelaxationCascade
public import Papers.arxiv_2605_02972.ToyNetwork
public import PaperLib.Analysis.LaplaceTransform.Quadrant.GreenIdentity
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cascade Linear Response, Laplace Transfer Functions, and Reservoir Enclosure

Formalizes the linear-response theory, unilateral Laplace transfer-function factorization, and
global reservoir enclosure bounds for centered EML cascades from Amir Erez (arXiv:2605.02972).

## Main declarations

- `cascadeGain`, `hasDerivAt_gateParam_eval`, `hasDerivAt_uncenteredGate`,
  `gateParam_centering_baseline`, `gateParam_eval_isLittleO`, `cascadeDrive_linearization_eq`,
  `hasDerivWithinAt_perturbation_of_isRelaxationSol`, `linearCascadeSol`,
  `isRelaxationSol_linearCascadeSol`, `eqOn_linearCascadeSol_of_isRelaxationSol`: first-order
  linearization around a working point, derivative invariance under baseline centering, Taylor
  error bounds, and well-posedness of the linearized cascade ODEs.
- `cascadeTransferFn`, `realCascadeTransferFn`, `cascadeTransferFn_ofReal`,
  `laplaceTransform_deriv_Ioi`, `mul_laplaceTransform_linearRelaxation`,
  `laplaceTransform_linearRelaxation_eq`, `laplaceTransform_linearCascade`,
  `laplaceTransform_linearCascadeSol_of_bounded`,
  `realLaplaceTransform_linearCascadeSol_of_bounded`, `laplaceTransform_unitRecruitment`: complex
  and real unilateral Laplace integration by parts on `(0, ∞)` and the multi-layer product
  transfer function $H_K(s) = \prod_{k=1}^K g_k / (1 + s \tau_k)$.
- `toyCascadeSol_mem_Icc`, `toyCascadeSol_arg_pos`, `toyCascadeSol_eml_gate_eq`,
  `toyCascadeSol_wellPosed`, `toyCascadeSol_zero_enclosure`, `toyCascadeReadout_bound`,
  `toyCascade_K6_witness`: global `[0, ∞)` enclosure bounds, EML logarithm well-definedness,
  vector ODE well-posedness, linear readout bounds, and a non-vacuous `K = 6` benchmark witness.

## Source correspondence

From `main.tex`:

- Section 2.5 Eq. (25) and Appendix E: `cascadeGain`,
  centering-constant derivative invariance, Taylor linearization, and `linearCascadeSol`.
- Section 2.5 Eq. (26) and Appendix E: `cascadeTransferFn`,
  `realCascadeTransferFn`, `laplaceTransform_deriv_Ioi`, `laplaceTransform_linearCascade`, and
  `laplaceTransform_linearCascadeSol_of_bounded`.
- Sections 2.4--2.5 and Appendix G: global enclosure bounds and
  well-posedness for the deterministic reservoir cascade `toyCascadeGate`, `toyCascadeTau`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2605_02972

/-! ### 1. Cascade Linearization Around a Working Point -/

/-- Linearized differential gain `g_k = a * (c + zPrev) ^ (a - 1) - b` of a centered EML gate
around a working point `zPrev`. -/
noncomputable def cascadeGain (g : GateParam) (zPrev : ℝ) : ℝ :=
  g.a * (g.c + zPrev) ^ (g.a - 1) - g.b

/-- Defining equality for `cascadeGain`. -/
theorem cascadeGain_def (g : GateParam) (zPrev : ℝ) :
    cascadeGain g zPrev = g.a * (g.c + zPrev) ^ (g.a - 1) - g.b :=
  rfl

/-- Pointwise evaluation formula for `cascadeGain`. -/
@[simp, grind =]
theorem cascadeGain_apply (g : GateParam) (zPrev : ℝ) :
    cascadeGain g zPrev = g.a * (g.c + zPrev) ^ (g.a - 1) - g.b :=
  rfl

/-- Derivative of `g.eval` at any `z` satisfying `0 < g.c + z`. -/
theorem hasDerivAt_gateParam_eval (g : GateParam) {z : ℝ} (hcz : 0 < g.c + z) :
    HasDerivAt g.eval (cascadeGain g z) z := by
  refine (hasDerivAt_centeredGate g.a g.b g.c hcz).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ (GateParam.eval_eq_centeredGate g x).symm

/-- `deriv` evaluation for `g.eval` when `0 < g.c + z`. -/
theorem deriv_gateParam_eval (g : GateParam) {z : ℝ} (hcz : 0 < g.c + z) :
    deriv g.eval z = cascadeGain g z :=
  (hasDerivAt_gateParam_eval g hcz).deriv

/-- Derivative of the uncentered EML gate `x ↦ (g.c + x) ^ g.a - g.b * x`, showing that the
centering constant `-g.c ^ g.a` does not affect the derivative. -/
theorem hasDerivAt_uncenteredGate (g : GateParam) {z : ℝ} (hcz : 0 < g.c + z) :
    HasDerivAt (fun x : ℝ ↦ (g.c + x) ^ g.a - g.b * x) (cascadeGain g z) z := by
  refine ((hasDerivAt_gateParam_eval g hcz).add_const (g.c ^ g.a)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    rw [GateParam.eval_def]
    ring

/-- The centered and uncentered EML gates share the same derivative at `0 < g.c + z`. -/
theorem deriv_gateParam_eval_eq_uncentered (g : GateParam) {z : ℝ} (hcz : 0 < g.c + z) :
    deriv g.eval z = deriv (fun x : ℝ ↦ (g.c + x) ^ g.a - g.b * x) z := by
  rw [deriv_gateParam_eval g hcz, (hasDerivAt_uncenteredGate g hcz).deriv]

/-- Baseline contrast: centering sets `g.eval 0 = 0`, whereas the uncentered gate evaluates to
`g.c ^ g.a ≠ 0` when `0 < g.c`. -/
theorem gateParam_centering_baseline (g : GateParam) (hc : 0 < g.c) :
    g.eval 0 = 0 ∧ (g.c + (0 : ℝ)) ^ g.a - g.b * 0 = g.c ^ g.a ∧
      (g.c + (0 : ℝ)) ^ g.a - g.b * 0 ≠ 0 := by
  refine ⟨GateParam.eval_zero g, by simp, ?_⟩
  simp only [add_zero, mul_zero, sub_zero]
  exact (Real.rpow_pos_of_pos hc g.a).ne'

/-- First-order Taylor remainder of `g.eval` around `zPrevStar` is `o(zPrev - zPrevStar)`. -/
theorem gateParam_eval_isLittleO (g : GateParam) {zPrevStar : ℝ} (hcz : 0 < g.c + zPrevStar) :
    (fun zPrev ↦ g.eval zPrev - g.eval zPrevStar - cascadeGain g zPrevStar * (zPrev - zPrevStar))
      =o[𝓝 zPrevStar] (fun zPrev ↦ zPrev - zPrevStar) := by
  have ho := (hasDerivAt_gateParam_eval g hcz).isLittleO
  refine ho.congr_left fun zPrev ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- First-order Taylor remainder of `g.eval (zPrevStar + δ)` in the perturbation `δ → 0`. -/
theorem gateParam_eval_perturbation_isLittleO (g : GateParam) {zPrevStar : ℝ}
    (hcz : 0 < g.c + zPrevStar) :
    (fun δ : ℝ ↦ g.eval (zPrevStar + δ) - g.eval zPrevStar - cascadeGain g zPrevStar * δ)
      =o[𝓝 (0 : ℝ)] id := by
  have htend : Tendsto (fun δ : ℝ ↦ zPrevStar + δ) (𝓝 (0 : ℝ)) (𝓝 zPrevStar) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := zPrevStar)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hcomp := (gateParam_eval_isLittleO g hcz).comp_tendsto htend
  refine hcomp.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
  · simp [Function.comp_apply]
  · simp [Function.comp_apply]

/-- Linearization remainder of the scalar cascade drive `(-z + g.eval zPrev) / τ`. -/
noncomputable def cascadeDriveRemainder (g : GateParam) (τ zPrevStar zPrev : ℝ) : ℝ :=
  (g.eval zPrev - g.eval zPrevStar - cascadeGain g zPrevStar * (zPrev - zPrevStar)) / τ

/-- Defining equality for `cascadeDriveRemainder`. -/
theorem cascadeDriveRemainder_def (g : GateParam) (τ zPrevStar zPrev : ℝ) :
    cascadeDriveRemainder g τ zPrevStar zPrev =
      (g.eval zPrev - g.eval zPrevStar - cascadeGain g zPrevStar * (zPrev - zPrevStar)) / τ :=
  rfl

/-- Pointwise evaluation formula for `cascadeDriveRemainder`. -/
@[simp, grind =]
theorem cascadeDriveRemainder_apply (g : GateParam) (τ zPrevStar zPrev : ℝ) :
    cascadeDriveRemainder g τ zPrevStar zPrev =
      (g.eval zPrev - g.eval zPrevStar - cascadeGain g zPrevStar * (zPrev - zPrevStar)) / τ :=
  rfl

/-- Exact algebraic decomposition of the nonlinear cascade drive `(-z + g.eval zPrev) / τ` into its
working-point offset, linearized drive, and remainder `cascadeDriveRemainder`. -/
theorem cascadeDrive_linearization_eq (g : GateParam) (τ zPrev z zPrevStar zStar : ℝ) :
    (-z + g.eval zPrev) / τ =
      (-zStar + g.eval zPrevStar) / τ +
        (-(z - zStar) + cascadeGain g zPrevStar * (zPrev - zPrevStar)) / τ +
        cascadeDriveRemainder g τ zPrevStar zPrev := by
  rw [cascadeDriveRemainder_def]
  ring

/-- The drive remainder is `o(zPrev - zPrevStar)` as `zPrev → zPrevStar`. -/
theorem cascadeDriveRemainder_isLittleO (g : GateParam) (τ : ℝ) {zPrevStar : ℝ}
    (hcz : 0 < g.c + zPrevStar) :
    cascadeDriveRemainder g τ zPrevStar =o[𝓝 zPrevStar] (fun zPrev ↦ zPrev - zPrevStar) := by
  have hmul := (gateParam_eval_isLittleO g hcz).const_mul_left (1 / τ)
  refine hmul.congr_left fun zPrev ↦ ?_
  rw [cascadeDriveRemainder_def, one_div_mul_eq_div]

/-- Transport of the `o`-bound along any trajectory `u` converging to `zPrevStar` along filter
`F`. -/
theorem cascadeDriveRemainder_comp_isLittleO (g : GateParam) (τ : ℝ) {zPrevStar : ℝ}
    (hcz : 0 < g.c + zPrevStar) {α : Type*} {F : Filter α} {u : α → ℝ}
    (hu : Tendsto u F (𝓝 zPrevStar)) :
    (fun t ↦ cascadeDriveRemainder g τ zPrevStar (u t)) =o[F] (fun t ↦ u t - zPrevStar) :=
  (cascadeDriveRemainder_isLittleO g τ hcz).comp_tendsto hu

/-- Explicit `ε`-`δ` small-perturbation bound for `cascadeDriveRemainder`. -/
theorem cascadeDriveRemainder_bound (g : GateParam) (τ : ℝ) {zPrevStar : ℝ}
    (hcz : 0 < g.c + zPrevStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ zPrev : ℝ, |zPrev - zPrevStar| < η →
      |cascadeDriveRemainder g τ zPrevStar zPrev| ≤ ε * |zPrev - zPrevStar| := by
  have hev := (cascadeDriveRemainder_isLittleO g τ hcz).bound hε
  rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hη, hball⟩
  refine ⟨η, hη, fun zPrev hz ↦ ?_⟩
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hball hz

/-- Exact perturbation ODE along a nonlinear cascade solution `z` around an equilibrium working
point `zStar k = (gates k).eval (zStar (k - 1))` on `[0, ∞)`. -/
theorem hasDerivWithinAt_perturbation_of_isRelaxationSol (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ)
    {z : ℕ → ℝ → ℝ} {zStar : ℕ → ℝ} {k : ℕ}
    (hz : IsRelaxationSol (τ k) (fun s ↦ (gates k).eval (z (k - 1) s)) (zInit k) (z k))
    (heq : zStar k = (gates k).eval (zStar (k - 1))) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ z k s - zStar k)
      ((-(z k t - zStar k) + cascadeGain (gates k) (zStar (k - 1)) * (z (k - 1) t - zStar (k - 1)))
        / τ k + cascadeDriveRemainder (gates k) (τ k) (zStar (k - 1)) (z (k - 1) t))
      (Ici 0) t := by
  have hd := (hz.hasDerivWithinAt ht).sub_const (zStar k)
  refine hd.congr_deriv ?_
  rw [cascadeDrive_linearization_eq (gates k) (τ k) (z (k - 1) t) (z k t) (zStar (k - 1))
    (zStar k), ← heq, neg_add_cancel, zero_div, zero_add]

/-- Recursive exact convolution solution of the linearized cascade
`τ_k δz_k' = -δz_k + g_k δz_{k-1}` on `[0, ∞)`. -/
noncomputable def linearCascadeSol (δz₀ : ℝ → ℝ) (g τ δzInit : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => δz₀
  | k + 1 =>
      relaxationConv (τ (k + 1)) (fun s ↦ g (k + 1) * linearCascadeSol δz₀ g τ δzInit k s)
        (δzInit (k + 1))

/-- Base layer `k = 0` of `linearCascadeSol`. -/
@[simp, grind =]
theorem linearCascadeSol_zero (δz₀ : ℝ → ℝ) (g τ δzInit : ℕ → ℝ) :
    linearCascadeSol δz₀ g τ δzInit 0 = δz₀ :=
  rfl

/-- Inductive step `k + 1` of `linearCascadeSol`. -/
theorem linearCascadeSol_succ (δz₀ : ℝ → ℝ) (g τ δzInit : ℕ → ℝ) (k : ℕ) :
    linearCascadeSol δz₀ g τ δzInit (k + 1) =
      relaxationConv (τ (k + 1)) (fun s ↦ g (k + 1) * linearCascadeSol δz₀ g τ δzInit k s)
        (δzInit (k + 1)) :=
  rfl

/-- Initial value at `t = 0` for positive linearized cascade layers `1 ≤ k`. -/
@[simp, grind =]
theorem linearCascadeSol_apply_zero (δz₀ : ℝ → ℝ) (g τ δzInit : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    linearCascadeSol δz₀ g τ δzInit k 0 = δzInit k := by
  cases k with
  | zero => omega
  | succ m =>
      rw [linearCascadeSol_succ, relaxationConv_zero]

/-- Continuity and sequential relaxation ODE solvability on `[0, ∞)` for `linearCascadeSol`. -/
theorem isRelaxationSol_linearCascadeSol {δz₀ : ℝ → ℝ} (hδ : ContinuousOn δz₀ (Ici 0))
    (g τ δzInit : ℕ → ℝ) {K : ℕ} (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) :
    (∀ k ≤ K, ContinuousOn (linearCascadeSol δz₀ g τ δzInit k) (Ici 0)) ∧
      (∀ k ∈ Finset.Icc 1 K,
        IsRelaxationSol (τ k)
          (fun s ↦ g k * linearCascadeSol δz₀ g τ δzInit (k - 1) s)
          (δzInit k) (linearCascadeSol δz₀ g τ δzInit k)) := by
  have hcont : ∀ k ≤ K, ContinuousOn (linearCascadeSol δz₀ g τ δzInit k) (Ici 0) := by
    intro k hk
    induction k with
    | zero => exact hδ
    | succ m ih =>
        have hτm : 0 < τ (m + 1) := hτ (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩)
        have hdrive : ContinuousOn
            (fun s ↦ g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s) (Ici 0) :=
          continuousOn_const.mul (ih (Nat.le_of_succ_le hk))
        rw [linearCascadeSol_succ]
        exact (isRelaxationSol_relaxationConv hτm hdrive (δzInit (m + 1))).continuousOn
  refine ⟨hcont, fun k hk ↦ ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hτm : 0 < τ (m + 1) := hτ (m + 1) hk
  have hdrive : ContinuousOn
      (fun s ↦ g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s) (Ici 0) :=
    continuousOn_const.mul (hcont m (Nat.le_of_succ_le hkK))
  rw [Nat.succ_sub_one, linearCascadeSol_succ]
  exact isRelaxationSol_relaxationConv hτm hdrive (δzInit (m + 1))

/-- Sequential uniqueness on `[0, ∞)` for the linearized cascade ODEs. -/
theorem eqOn_linearCascadeSol_of_isRelaxationSol {δz₀ : ℝ → ℝ} (hδ : ContinuousOn δz₀ (Ici 0))
    (g τ δzInit : ℕ → ℝ) {K : ℕ} (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) {δz : ℕ → ℝ → ℝ}
    (h0 : EqOn (δz 0) δz₀ (Ici 0)) (hsol : ∀ k ∈ Finset.Icc 1 K,
      IsRelaxationSol (τ k) (fun s ↦ g k * δz (k - 1) s) (δzInit k) (δz k)) :
    ∀ k ≤ K, EqOn (δz k) (linearCascadeSol δz₀ g τ δzInit k) (Ici 0) := by
  have hcont := (isRelaxationSol_linearCascadeSol hδ g τ δzInit hτ).1
  intro k hk
  induction k with
  | zero => exact h0
  | succ m ih =>
      have hmK : m ≤ K := Nat.le_of_succ_le hk
      have hmem : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩
      have hτm : 0 < τ (m + 1) := hτ (m + 1) hmem
      have hdrive : ContinuousOn
          (fun s ↦ g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s) (Ici 0) :=
        continuousOn_const.mul (hcont m hmK)
      rw [linearCascadeSol_succ]
      exact eqOn_relaxationConv_of_isRelaxationSol hτm hdrive
        ((hsol (m + 1) hmem).congr_drive fun s hs ↦ congrArg (g (m + 1) * ·) (ih hmK hs))

/-! ### 2. Laplace Transform and Transfer Function `H_K(s)` -/

/-- Complex multi-layer cascade transfer function `H_K(s) = ∏_{k=1}^K g_k / (1 + s * τ_k)`. -/
noncomputable def cascadeTransferFn (g τ : ℕ → ℝ) (K : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 K, (g k : ℂ) / (1 + s * (τ k : ℂ))

/-- Defining equality for `cascadeTransferFn`. -/
theorem cascadeTransferFn_def (g τ : ℕ → ℝ) (K : ℕ) (s : ℂ) :
    cascadeTransferFn g τ K s = ∏ k ∈ Finset.Icc 1 K, (g k : ℂ) / (1 + s * (τ k : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `cascadeTransferFn`. -/
@[grind =]
theorem cascadeTransferFn_apply (g τ : ℕ → ℝ) (K : ℕ) (s : ℂ) :
    cascadeTransferFn g τ K s = ∏ k ∈ Finset.Icc 1 K, (g k : ℂ) / (1 + s * (τ k : ℂ)) :=
  rfl

/-- Empty-product value `cascadeTransferFn g τ 0 s = 1`. -/
@[simp, grind =]
theorem cascadeTransferFn_zero (g τ : ℕ → ℝ) (s : ℂ) : cascadeTransferFn g τ 0 s = 1 := by
  rw [cascadeTransferFn_def]
  simp

/-- Inductive factorization of `cascadeTransferFn` from depth `K` to `K + 1`. -/
theorem cascadeTransferFn_succ (g τ : ℕ → ℝ) (K : ℕ) (s : ℂ) :
    cascadeTransferFn g τ (K + 1) s =
      cascadeTransferFn g τ K s * ((g (K + 1) : ℂ) / (1 + s * (τ (K + 1) : ℂ))) := by
  rw [cascadeTransferFn_def, cascadeTransferFn_def, Finset.prod_Icc_succ_top (Nat.succ_pos K)]

/-- Real-axis cascade transfer function `H_K(σ) = ∏_{k=1}^K g_k / (1 + σ * τ_k)`. -/
noncomputable def realCascadeTransferFn (g τ : ℕ → ℝ) (K : ℕ) (σ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 K, g k / (1 + σ * τ k)

/-- Defining equality for `realCascadeTransferFn`. -/
theorem realCascadeTransferFn_def (g τ : ℕ → ℝ) (K : ℕ) (σ : ℝ) :
    realCascadeTransferFn g τ K σ = ∏ k ∈ Finset.Icc 1 K, g k / (1 + σ * τ k) :=
  rfl

/-- Pointwise evaluation formula for `realCascadeTransferFn`. -/
@[grind =]
theorem realCascadeTransferFn_apply (g τ : ℕ → ℝ) (K : ℕ) (σ : ℝ) :
    realCascadeTransferFn g τ K σ = ∏ k ∈ Finset.Icc 1 K, g k / (1 + σ * τ k) :=
  rfl

/-- Empty-product value `realCascadeTransferFn g τ 0 σ = 1`. -/
@[simp, grind =]
theorem realCascadeTransferFn_zero (g τ : ℕ → ℝ) (σ : ℝ) :
    realCascadeTransferFn g τ 0 σ = 1 := by
  rw [realCascadeTransferFn_def]
  simp

/-- Inductive factorization of `realCascadeTransferFn` from depth `K` to `K + 1`. -/
theorem realCascadeTransferFn_succ (g τ : ℕ → ℝ) (K : ℕ) (σ : ℝ) :
    realCascadeTransferFn g τ (K + 1) σ =
      realCascadeTransferFn g τ K σ * (g (K + 1) / (1 + σ * τ (K + 1))) := by
  rw [realCascadeTransferFn_def, realCascadeTransferFn_def,
    Finset.prod_Icc_succ_top (Nat.succ_pos K)]

/-- At real frequencies `σ : ℝ`, `cascadeTransferFn g τ K σ` coincides with the coercion of
`realCascadeTransferFn g τ K σ`. -/
theorem cascadeTransferFn_ofReal (g τ : ℕ → ℝ) (K : ℕ) (σ : ℝ) :
    cascadeTransferFn g τ K (σ : ℂ) = (realCascadeTransferFn g τ K σ : ℂ) := by
  rw [cascadeTransferFn_def, realCascadeTransferFn_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- Complex unilateral Laplace integration by parts on `(0, ∞)` without an explicit limit-at-`∞`
assumption, derived from `integral_exp_neg_mul_deriv_Ioi`. -/
theorem laplaceTransform_deriv_Ioi {f f' : ℝ → ℝ} {s : ℂ}
    (hcont : ContinuousWithinAt f (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform f' s =
      s * LaplaceTransform.laplaceTransform f s - (f 0 : ℂ) := by
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)
  let ψ' : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ) -
    s * (Complex.exp (-s * (t : ℂ)) * (f t : ℂ))
  have hψ_cont : ContinuousWithinAt ψ (Ici 0) 0 := by
    have hexp_cont : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) := by fun_prop
    exact hexp_cont.continuousAt.continuousWithinAt.mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hcont)
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hof : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)))
        (Complex.exp (-s * (t : ℂ)) * (-s)) t := by
      simpa only [mul_one] using (hof.const_mul (-s)).cexp
    have hprod := hexp.mul (hderiv t ht).ofReal_comp
    refine hprod.congr_deriv ?_
    dsimp only [ψ']
    ring
  have hψ_int0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(0 * t)) • ψ t) (Ioi 0) := by
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_smul] using hf_int
  have hψ'_int0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(0 * t)) • ψ' t) (Ioi 0) := by
    rw [show (fun t : ℝ ↦ Real.exp (-(0 * t)) • ψ' t) =
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) -
          (fun t : ℝ ↦ s * (Complex.exp (-s * (t : ℂ)) * (f t : ℂ))) from
      funext fun t ↦ by simp [ψ']]
    exact hf'_int.sub (hf_int.const_mul s)
  have hibp := integral_exp_neg_mul_deriv_Ioi hψ_cont hψ_deriv hψ_int0 hψ'_int0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, zero_smul, zero_sub] at hibp
  have hsplit : ∫ t in Ioi (0 : ℝ), ψ' t =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) -
        s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ) := by
    dsimp only [ψ']
    rw [integral_sub hf'_int (hf_int.const_mul s), integral_const_mul]
  have hψ0 : ψ 0 = (f 0 : ℂ) := by simp [ψ]
  rw [hsplit, hψ0, ← LaplaceTransform.laplaceTransform_def,
    ← LaplaceTransform.laplaceTransform_def] at hibp
  linear_combination hibp

/-- Complex Laplace functional relation `(1 + s * τ) * L{y}(s) = τ * yInit + g * L{u}(s)` for
a linear relaxation layer `τ * y' = -y + g * u` with `0 < τ` and initial condition `yInit`,
requiring Laplace integrability only for `y` and `u`. -/
theorem mul_laplaceTransform_linearRelaxation {τ g yInit : ℝ} (hτ : 0 < τ) {u y : ℝ → ℝ}
    (hy : IsRelaxationSol τ (fun t ↦ g * u t) yInit y) {s : ℂ}
    (hy_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) (Ioi 0))
    (hu_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u t : ℂ)) (Ioi 0)) :
    (1 + s * (τ : ℂ)) * LaplaceTransform.laplaceTransform y s =
      (τ : ℂ) * (yInit : ℂ) + (g : ℂ) * LaplaceTransform.laplaceTransform u s := by
  let y' : ℝ → ℝ := fun t ↦ (-y t + g * u t) / τ
  have hpt : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) * (y' t : ℂ) =
      (-(1 / τ : ℂ)) * (Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) +
        (g / τ : ℂ) * (Complex.exp (-s * (t : ℂ)) * (u t : ℂ)) := fun t ↦ by
    dsimp only [y']
    push_cast
    ring
  have hy'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (y' t : ℂ)) (Ioi 0) := by
    rw [show (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (y' t : ℂ)) =
        (fun t : ℝ ↦ (-(1 / τ : ℂ)) * (Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) +
          (g / τ : ℂ) * (Complex.exp (-s * (t : ℂ)) * (u t : ℂ))) from funext hpt]
    exact (hy_int.const_mul (-(1 / τ : ℂ))).add (hu_int.const_mul (g / τ : ℂ))
  have hibp := laplaceTransform_deriv_Ioi (hy.continuousOn 0 (mem_Ici.mpr le_rfl))
    (fun t ht ↦ hy.hasDerivAt ht) hy_int hy'_int
  have hlhs : LaplaceTransform.laplaceTransform y' s =
      (-(1 / τ : ℂ)) * LaplaceTransform.laplaceTransform y s +
        (g / τ : ℂ) * LaplaceTransform.laplaceTransform u s := by
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      LaplaceTransform.laplaceTransform_def]
    calc ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (y' t : ℂ)
      _ = ∫ t in Ioi (0 : ℝ),
            (-(1 / τ : ℂ)) * (Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) +
              (g / τ : ℂ) * (Complex.exp (-s * (t : ℂ)) * (u t : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t
      _ = (-(1 / τ : ℂ)) * (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) +
            (g / τ : ℂ) * (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (u t : ℂ)) := by
          rw [integral_add (hy_int.const_mul _) (hu_int.const_mul _), integral_const_mul,
            integral_const_mul]
  rw [hy.apply_zero, hlhs] at hibp
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1 := congrArg ((τ : ℂ) * ·) hibp
  calc (1 + s * (τ : ℂ)) * LaplaceTransform.laplaceTransform y s
    _ = (τ : ℂ) * (s * LaplaceTransform.laplaceTransform y s - (yInit : ℂ)) -
          (τ : ℂ) * (-(1 / τ : ℂ) * LaplaceTransform.laplaceTransform y s +
            (g / τ : ℂ) * LaplaceTransform.laplaceTransform u s) +
          ((τ : ℂ) * (yInit : ℂ) + (g : ℂ) * LaplaceTransform.laplaceTransform u s) := by
        field_simp [hτc]
        ring
    _ = (τ : ℂ) * (yInit : ℂ) + (g : ℂ) * LaplaceTransform.laplaceTransform u s := by
        rw [← h1]
        ring

/-- Single-layer complex transfer relation `L{y}(s) = (g / (1 + s * τ)) * L{u}(s)` for a
zero-initialized linear relaxation layer. -/
theorem laplaceTransform_linearRelaxation_eq {τ g : ℝ} (hτ : 0 < τ) {u y : ℝ → ℝ}
    (hy : IsRelaxationSol τ (fun t ↦ g * u t) 0 y) {s : ℂ} (hs : 1 + s * (τ : ℂ) ≠ 0)
    (hy_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (y t : ℂ)) (Ioi 0))
    (hu_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform y s =
      ((g : ℂ) / (1 + s * (τ : ℂ))) * LaplaceTransform.laplaceTransform u s := by
  have hmul := mul_laplaceTransform_linearRelaxation hτ hy hy_int hu_int
  simp only [Complex.ofReal_zero, mul_zero, zero_add] at hmul
  calc LaplaceTransform.laplaceTransform y s
    _ = ((1 + s * (τ : ℂ)) * LaplaceTransform.laplaceTransform y s) / (1 + s * (τ : ℂ)) := by
        field_simp [hs]
    _ = ((g : ℂ) * LaplaceTransform.laplaceTransform u s) / (1 + s * (τ : ℂ)) := by rw [hmul]
    _ = ((g : ℂ) / (1 + s * (τ : ℂ))) * LaplaceTransform.laplaceTransform u s := by ring

/-- **Multi-layer transfer function theorem**: for any zero-initialized solution family of the
linearized cascade, `L{δz_K}(s) = H_K(s) * L{δz_0}(s)`. -/
theorem laplaceTransform_linearCascade {g τ : ℕ → ℝ} {K : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) {δz : ℕ → ℝ → ℝ}
    (hsol : ∀ k ∈ Finset.Icc 1 K, IsRelaxationSol (τ k) (fun t ↦ g k * δz (k - 1) t) 0 (δz k))
    {s : ℂ} (hs : ∀ k ∈ Finset.Icc 1 K, 1 + s * (τ k : ℂ) ≠ 0)
    (hint : ∀ k ≤ K,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (δz k t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform (δz K) s =
      cascadeTransferFn g τ K s * LaplaceTransform.laplaceTransform (δz 0) s := by
  induction K with
  | zero =>
      rw [cascadeTransferFn_zero, one_mul]
  | succ m ih =>
      have hm_τ : ∀ k ∈ Finset.Icc 1 m, 0 < τ k := fun k hk ↦
        hτ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
      have hm_sol : ∀ k ∈ Finset.Icc 1 m,
          IsRelaxationSol (τ k) (fun t ↦ g k * δz (k - 1) t) 0 (δz k) := fun k hk ↦
        hsol k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
      have hm_s : ∀ k ∈ Finset.Icc 1 m, 1 + s * (τ k : ℂ) ≠ 0 := fun k hk ↦
        hs k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
      have hm_int : ∀ k ≤ m,
          IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (δz k t : ℂ)) (Ioi 0) :=
        fun k hk ↦ hint k (hk.trans (Nat.le_succ m))
      have ihm := ih hm_τ hm_sol hm_s hm_int
      have htop : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩
      have hstep := laplaceTransform_linearRelaxation_eq (hτ (m + 1) htop)
        (by simpa only [Nat.add_sub_cancel] using hsol (m + 1) htop) (hs (m + 1) htop)
        (hint (m + 1) le_rfl) (hint m (Nat.le_succ m))
      rw [hstep, ihm, cascadeTransferFn_succ]
      ring

/-- Uniform global boundedness of every layer of `linearCascadeSol` on `[0, ∞)` whenever the
input `δz₀` is continuous and bounded on `[0, ∞)`. -/
theorem linearCascadeSol_bound {δz₀ : ℝ → ℝ} (hδ : ContinuousOn δz₀ (Ici 0)) {M₀ : ℝ}
    (hM₀ : ∀ t ∈ Ici (0 : ℝ), |δz₀ t| ≤ M₀) (g τ δzInit : ℕ → ℝ) {K : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) :
    ∀ k ≤ K, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t ∈ Ici (0 : ℝ), |linearCascadeSol δz₀ g τ δzInit k t| ≤ Mk := by
  have hcont := (isRelaxationSol_linearCascadeSol hδ g τ δzInit hτ).1
  intro k hk
  induction k with
  | zero =>
      refine ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
      exact (hM₀ t ht).trans (le_max_left _ _)
  | succ m ih =>
      obtain ⟨Mm, hMm_nn, hMm⟩ := ih (Nat.le_of_succ_le hk)
      let Mnext : ℝ := max |δzInit (m + 1)| (|g (m + 1)| * Mm)
      have hMnext_nn : 0 ≤ Mnext := le_trans (abs_nonneg _) (le_max_left _ _)
      refine ⟨Mnext, hMnext_nn, fun t ht ↦ ?_⟩
      have hτm : 0 < τ (m + 1) := hτ (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩)
      have hdrive_cont : ContinuousOn
          (fun s ↦ g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s) (Ici 0) :=
        continuousOn_const.mul (hcont m (Nat.le_of_succ_le hk))
      have hdrive_bdd : ∀ s ∈ Ici (0 : ℝ),
          -Mnext ≤ g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s ∧
            g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s ≤ Mnext := fun s hs ↦ by
        have habs : |g (m + 1) * linearCascadeSol δz₀ g τ δzInit m s| ≤ Mnext := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hMm s hs) (abs_nonneg _)).trans (le_max_right _ _)
        exact abs_le.mp habs
      have hinit : -Mnext ≤ δzInit (m + 1) ∧ δzInit (m + 1) ≤ Mnext :=
        abs_le.mp (le_max_left _ _)
      rw [linearCascadeSol_succ]
      exact abs_le.mpr (relaxationConv_mem_Icc hτm hdrive_cont hdrive_bdd hinit t ht)

private lemma integrableOn_laplace_of_continuousOn_bounded {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) {M : ℝ} (hf_bdd : ∀ t ∈ Ici (0 : ℝ), |f t| ≤ M)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-s.re * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul M
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) := by
    have hcont_f : ContinuousOn (fun t : ℝ ↦ (f t : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn (hf_cont.mono Ioi_subset_Ici_self)
    have hcont_exp : ContinuousOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) (Ioi 0) :=
      Continuous.continuousOn (by fun_prop)
    exact (hcont_exp.mul hcont_f).aestronglyMeasurable measurableSet_Ioi
  refine hexp_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_pos _).le

private lemma one_add_mul_tau_ne_zero {s : ℂ} (hs : 0 < s.re) {τ : ℝ} (hτ : 0 < τ) :
    1 + s * (τ : ℂ) ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re] at hre
  nlinarith

/-- **Unconditional right-half-plane transfer function theorem** for bounded continuous
perturbations: when `0 < s.re` and `δz₀` is continuous and bounded on `[0, ∞)`, all hidden-layer
Laplace integrals converge automatically and
`L{linearCascadeSol δz₀ g τ 0 K}(s) = H_K(s) * L{δz₀}(s)`. -/
theorem laplaceTransform_linearCascadeSol_of_bounded {δz₀ : ℝ → ℝ} (hδ : ContinuousOn δz₀ (Ici 0))
    {M₀ : ℝ} (hM₀ : ∀ t ∈ Ici (0 : ℝ), |δz₀ t| ≤ M₀) (g τ : ℕ → ℝ) {K : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.laplaceTransform (linearCascadeSol δz₀ g τ (fun _ ↦ 0) K) s =
      cascadeTransferFn g τ K s * LaplaceTransform.laplaceTransform δz₀ s := by
  have hsol := isRelaxationSol_linearCascadeSol hδ g τ (fun _ ↦ 0) hτ
  have hbdd := linearCascadeSol_bound hδ hM₀ g τ (fun _ ↦ 0) hτ
  have hint : ∀ k ≤ K, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (linearCascadeSol δz₀ g τ (fun _ ↦ 0) k t : ℂ))
      (Ioi 0) := fun k hk ↦ by
    obtain ⟨Mk, _, hMk⟩ := hbdd k hk
    exact integrableOn_laplace_of_continuousOn_bounded (hsol.1 k hk) hMk hs
  have hs_ne : ∀ k ∈ Finset.Icc 1 K, 1 + s * (τ k : ℂ) ≠ 0 := fun k hk ↦
    one_add_mul_tau_ne_zero hs (hτ k hk)
  simpa only [linearCascadeSol_zero] using
    laplaceTransform_linearCascade hτ hsol.2 hs_ne hint

/-- **Real-axis specialization** of the cascade transfer function identity for `0 < σ`. -/
theorem realLaplaceTransform_linearCascadeSol_of_bounded {δz₀ : ℝ → ℝ}
    (hδ : ContinuousOn δz₀ (Ici 0)) {M₀ : ℝ} (hM₀ : ∀ t ∈ Ici (0 : ℝ), |δz₀ t| ≤ M₀)
    (g τ : ℕ → ℝ) {K : ℕ} (hτ : ∀ k ∈ Finset.Icc 1 K, 0 < τ k) {σ : ℝ} (hσ : 0 < σ) :
    LaplaceTransform.realLaplaceTransform (linearCascadeSol δz₀ g τ (fun _ ↦ 0) K) σ =
      realCascadeTransferFn g τ K σ * LaplaceTransform.realLaplaceTransform δz₀ σ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← LaplaceTransform.laplaceTransform_ofReal,
    ← LaplaceTransform.laplaceTransform_ofReal, ← cascadeTransferFn_ofReal]
  exact laplaceTransform_linearCascadeSol_of_bounded hδ hM₀ g τ hτ
    (by simpa only [Complex.ofReal_re] using hσ)

/-- Unilateral complex Laplace transform of the constant function `1` for `0 < s.re`. -/
theorem laplaceTransform_const_one {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.laplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s = 1 / s := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_continuousOn_bounded continuousOn_const
      (M := (1 : ℝ)) (fun _ _ ↦ by norm_num) hs
  have hint0 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((0 : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_continuousOn_bounded continuousOn_const
      (M := (0 : ℝ)) (fun _ _ ↦ by norm_num) hs
  have hibp := laplaceTransform_deriv_Ioi continuousWithinAt_const
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) hint1 hint0
  have hzero : LaplaceTransform.laplaceTransform (fun _ : ℝ ↦ (0 : ℝ)) s = 0 :=
    LaplaceTransform.laplaceTransform_zero s
  rw [hzero] at hibp
  simp only [Complex.ofReal_one] at hibp
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hmul : s * LaplaceTransform.laplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s = 1 := by
    linear_combination -hibp
  exact (eq_div_iff_mul_eq hs_ne).mpr (by rw [mul_comm, hmul])

/-- Unilateral complex Laplace transform of `unitRecruitment kR` for `0 ≤ kR` and `0 < s.re`. -/
theorem laplaceTransform_unitRecruitment {kR : ℝ} (hkR : 0 ≤ kR) {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.laplaceTransform (unitRecruitment kR) s =
      (kR : ℂ) / (s * (s + (kR : ℂ))) := by
  have hcont : ContinuousOn (unitRecruitment kR) (Ici 0) := by
    rw [show unitRecruitment kR = fun t ↦ 1 - Real.exp (-kR * t) from
      funext (unitRecruitment_apply kR)]
    exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hbdd : ∀ t ∈ Ici (0 : ℝ), |unitRecruitment kR t| ≤ 1 := fun t ht ↦ by
    rw [abs_of_nonneg (unitRecruitment_nonneg hkR ht)]
    exact (unitRecruitment_lt_one kR t).le
  have hintR : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (unitRecruitment kR t : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_continuousOn_bounded hcont hbdd hs
  have hint1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_continuousOn_bounded continuousOn_const
      (M := (1 : ℝ)) (fun _ _ ↦ by norm_num) hs
  let f' : ℝ → ℝ := fun t ↦ kR * (1 - unitRecruitment kR t)
  have hpt : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) * (f' t : ℂ) =
      (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) -
        (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * (unitRecruitment kR t : ℂ)) := fun t ↦ by
    dsimp only [f']
    push_cast
    ring
  have hintf' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) (Ioi 0) := by
    rw [show (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) =
        (fun t : ℝ ↦ (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) -
          (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * (unitRecruitment kR t : ℂ))) from funext hpt]
    exact (hint1.const_mul (kR : ℂ)).sub (hintR.const_mul (kR : ℂ))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (unitRecruitment kR) (f' t) t := fun t _ ↦ by
    have hd : HasDerivAt (recruitmentInput 1 kR) (1 * kR * Real.exp (-kR * t)) t :=
      hasDerivAt_recruitmentInput 1 kR t
    have hfun : unitRecruitment kR = recruitmentInput 1 kR := funext (unitRecruitment_def kR)
    rw [hfun]
    refine hd.congr_deriv ?_
    dsimp only [f']
    rw [unitRecruitment_apply]
    ring
  have hibp := laplaceTransform_deriv_Ioi (hcont 0 (mem_Ici.mpr le_rfl)) hderiv hintR hintf'
  have hlhs : LaplaceTransform.laplaceTransform f' s =
      (kR : ℂ) * LaplaceTransform.laplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s -
        (kR : ℂ) * LaplaceTransform.laplaceTransform (unitRecruitment kR) s := by
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      LaplaceTransform.laplaceTransform_def]
    calc ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)
      _ = ∫ t in Ioi (0 : ℝ),
            (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) -
              (kR : ℂ) * (Complex.exp (-s * (t : ℂ)) * (unitRecruitment kR t : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t
      _ = (kR : ℂ) * (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * ((1 : ℝ) : ℂ)) -
            (kR : ℂ) *
              (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (unitRecruitment kR t : ℂ)) := by
          rw [integral_sub (hint1.const_mul _) (hintR.const_mul _), integral_const_mul,
            integral_const_mul]
  rw [hlhs, laplaceTransform_const_one hs, unitRecruitment_zero] at hibp
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsk_ne : s + (kR : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hmul : (s + (kR : ℂ)) * LaplaceTransform.laplaceTransform (unitRecruitment kR) s =
      (kR : ℂ) * (1 / s) := by
    simp only [Complex.ofReal_zero, sub_zero] at hibp
    linear_combination -hibp
  calc LaplaceTransform.laplaceTransform (unitRecruitment kR) s
    _ = ((s + (kR : ℂ)) * LaplaceTransform.laplaceTransform (unitRecruitment kR) s) /
          (s + (kR : ℂ)) := by field_simp [hsk_ne]
    _ = ((kR : ℂ) * (1 / s)) / (s + (kR : ℂ)) := by rw [hmul]
    _ = (kR : ℂ) / (s * (s + (kR : ℂ))) := by field_simp [hs_ne, hsk_ne]

/-! ### 3. Global Reservoir EML Cascade Enclosure & Well-Posedness -/

/-- Explicit upper bound `toyDelta 10 < 1` (`19683 / 256000 < 1`). -/
theorem toyDelta_ten_lt_one : toyDelta 10 < 1 := by
  rw [toyDelta_apply]
  norm_num

/-- Every reservoir overshoot tolerance for `k ≤ 10` is bounded by `1`. -/
theorem toyDelta_le_one {k : ℕ} (hk : k ≤ 10) : toyDelta k ≤ 1 :=
  (toyDelta_mono hk).trans toyDelta_ten_lt_one.le

private lemma continuousOn_unitRecruitment (kFit : ℝ) :
    ContinuousOn (unitRecruitment kFit) (Ici 0) := by
  rw [show unitRecruitment kFit = fun t ↦ 1 - Real.exp (-kFit * t) from
    funext (unitRecruitment_apply kFit)]
  exact (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousOn

private lemma toyCascade_hpar {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : ℕ) :
    ∀ k ∈ Finset.Icc 1 K, 0 < toyCascadeTau τ₀ k ∧ 0 ≤ (toyCascadeGate k).a := fun k _ ↦ by
  rw [toyCascadeGate_a]
  exact ⟨toyCascadeTau_pos hτ₀ k, (toyCascadeA_pos k).le⟩

private lemma continuous_toyCascadeGate_eval (k : ℕ) : Continuous (toyCascadeGate k).eval := by
  have hfun : (toyCascadeGate k).eval = fun x : ℝ ↦
      oneGateM (toyCascadeGate k).a (toyCascadeGate k).b ((toyCascadeGate k).c + x) +
        ((toyCascadeGate k).b * (toyCascadeGate k).c -
          (toyCascadeGate k).c ^ (toyCascadeGate k).a) :=
    funext fun x ↦ by rw [GateParam.eval_eq_centeredGate, centeredGate_eq_oneGateM]
  rw [hfun, toyCascadeGate_a]
  exact ((continuous_oneGateM (toyCascadeA_pos k).le _).comp
    (continuous_const.add continuous_id)).add continuous_const

/-- **Global reservoir enclosure** for `1 ≤ K ≤ 10`: under `0 < τ₀`, `0 ≤ kFit`, and initial
values `zInit k ∈ [-toyDelta k, 1]`, the input remains in `[0, 1)` and every reservoir layer
`1 ≤ k ≤ K` stays enclosed in `[-toyDelta k, 1]` globally for all `t ≥ 0`. -/
theorem toyCascadeSol_mem_Icc {K : ℕ} (hK : K ≤ 10) {τ₀ kFit : ℝ} (hτ₀ : 0 < τ₀) (hkFit : 0 ≤ kFit)
    {zInit : ℕ → ℝ} (hzInit : ∀ k ∈ Finset.Icc 1 K, -toyDelta k ≤ zInit k ∧ zInit k ≤ 1) :
    (∀ t ∈ Ici (0 : ℝ),
      0 ≤ emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit 0 t ∧
        emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit 0 t < 1) ∧
    (∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Ici (0 : ℝ),
      -toyDelta k ≤
          emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit k t ∧
        emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit k t ≤ 1) := by
  let z := emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit
  have hsol := isRelaxationSol_emlCascadeSol (continuousOn_unitRecruitment kFit)
    toyCascadeGate (toyCascadeTau τ₀) zInit (toyCascade_hpar hτ₀ K)
  have hz0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ z 0 t ∧ z 0 t < 1 := fun t ht ↦ by
    dsimp only [z]
    rw [emlCascadeSol_zero]
    exact ⟨unitRecruitment_nonneg hkFit ht, unitRecruitment_lt_one kFit t⟩
  have hzk : ∀ k ≤ K, 1 ≤ k → ∀ t ∈ Ici (0 : ℝ), -toyDelta k ≤ z k t ∧ z k t ≤ 1 := by
    intro k hkK hk1
    induction k with
    | zero => omega
    | succ m ih =>
        have hmem_succ : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hkK⟩
        have hτm : 0 < toyCascadeTau τ₀ (m + 1) := toyCascadeTau_pos hτ₀ (m + 1)
        have hc_m : ContinuousOn (z m) (Ici 0) := hsol.1 m (Nat.le_of_succ_le hkK)
        have hdrive_cont : ContinuousOn
            (fun s ↦ (toyCascadeGate (m + 1)).eval (z m s)) (Ici 0) :=
          (continuous_toyCascadeGate_eval (m + 1)).continuousOn.comp hc_m (mapsTo_univ _ _)
        rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
        · subst hm0
          have hdrive_mem : ∀ s ∈ Ici (0 : ℝ),
              -toyDelta 1 ≤ (toyCascadeGate 1).eval (z 0 s) ∧
                (toyCascadeGate 1).eval (z 0 s) ≤ 1 := fun s hs ↦
            toyCascadeGate_one_mem_Icc ⟨(hz0 s hs).1, (hz0 s hs).2.le⟩
          exact fun t ht ↦ by
            simpa only [z, emlCascadeSol_succ] using
              relaxationConv_mem_Icc hτm hdrive_cont hdrive_mem (hzInit 1 hmem_succ) t ht
        · have ihm := ih (Nat.le_of_succ_le hkK) hm_pos
          have hmem_m1 : m + 1 ∈ Finset.Icc 2 10 :=
            Finset.mem_Icc.mpr ⟨Nat.succ_le_succ hm_pos, hkK.trans hK⟩
          have hdrive_mem : ∀ s ∈ Ici (0 : ℝ),
              -toyDelta (m + 1) ≤ (toyCascadeGate (m + 1)).eval (z m s) ∧
                (toyCascadeGate (m + 1)).eval (z m s) ≤ 1 := fun s hs ↦
            toyCascadeGate_mem_Icc hmem_m1
              (mem_Icc.mpr (by simpa only [Nat.add_sub_cancel] using ihm s hs))
          exact fun t ht ↦ by
            simpa only [z, emlCascadeSol_succ] using
              relaxationConv_mem_Icc hτm hdrive_cont hdrive_mem (hzInit (m + 1) hmem_succ) t ht
  exact ⟨hz0, fun k hk t ht ↦ hzk k (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1 t ht⟩

/-- **Strict positivity of all EML gate log-arguments** along the reservoir cascade for
`K ≤ 10` and all `t ≥ 0`. -/
theorem toyCascadeSol_arg_pos {K : ℕ} (hK : K ≤ 10) {τ₀ kFit : ℝ} (hτ₀ : 0 < τ₀) (hkFit : 0 ≤ kFit)
    {zInit : ℕ → ℝ} (hzInit : ∀ k ∈ Finset.Icc 1 K, -toyDelta k ≤ zInit k ∧ zInit k ≤ 1) :
    ∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Ici (0 : ℝ),
      0 < (toyCascadeGate k).c +
        emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit (k - 1) t := by
  have henc := toyCascadeSol_mem_Icc hK hτ₀ hkFit hzInit
  intro k hk t ht
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [Nat.sub_self]
    exact toyCascadeGate_one_arg_pos ⟨(henc.1 t ht).1, (henc.1 t ht).2.le⟩
  · have hm_mem : k - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact toyCascadeGate_arg_pos hk2 (hkK.trans hK) (henc.2 (k - 1) hm_mem t ht)

/-- **Exact EML operator identity** on `[0, ∞)` for every reservoir gate along the enclosed
trajectory (`K ≤ 10`). -/
theorem toyCascadeSol_eml_gate_eq {K : ℕ} (hK : K ≤ 10) {τ₀ kFit : ℝ} (hτ₀ : 0 < τ₀)
    (hkFit : 0 ≤ kFit) {zInit : ℕ → ℝ}
    (hzInit : ∀ k ∈ Finset.Icc 1 K, -toyDelta k ≤ zInit k ∧ zInit k ≤ 1) :
    ∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Ici (0 : ℝ),
      let z := emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit
      (toyCascadeGate k).eval (z (k - 1) t) =
        eml ((toyCascadeGate k).a * Real.log ((toyCascadeGate k).c + z (k - 1) t))
          (Real.exp ((toyCascadeGate k).b * z (k - 1) t)) -
          (toyCascadeGate k).c ^ (toyCascadeGate k).a := by
  have harg := toyCascadeSol_arg_pos hK hτ₀ hkFit hzInit
  intro k hk t ht
  dsimp only
  rw [GateParam.eval_eq_centeredGate, ← eml_centeredGate (harg k hk t ht)]

/-- **Global well-posedness and uniqueness** on `[0, ∞)` for the reservoir EML cascade (both
layerwise scalar relaxation ODEs and coupled `EuclideanSpace ℝ (Fin K)` vector ODE) for every
depth `K`, `0 < τ₀`, and arbitrary initial condition `zInit`. -/
theorem toyCascadeSol_wellPosed (K : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (kFit : ℝ) (zInit : ℕ → ℝ) :
    let R := unitRecruitment kFit
    let z := emlCascadeSol R toyCascadeGate (toyCascadeTau τ₀) zInit
    (∀ k ≤ K, ContinuousOn (z k) (Ici 0)) ∧
    (∀ k ∈ Finset.Icc 1 K,
      IsRelaxationSol (toyCascadeTau τ₀ k)
        (fun s ↦ (toyCascadeGate k).eval (z (k - 1) s)) (zInit k) (z k)) ∧
    ODE.IsGlobalODESolutionIci (emlCascadeVectorField R toyCascadeGate (toyCascadeTau τ₀) K)
      (emlCascadeInitVec zInit K)
      (emlCascadeVecSol R toyCascadeGate (toyCascadeTau τ₀) zInit K) ∧
    (∀ u : ℝ → EuclideanSpace ℝ (Fin K),
      ODE.IsGlobalODESolutionIci (emlCascadeVectorField R toyCascadeGate (toyCascadeTau τ₀) K)
        (emlCascadeInitVec zInit K) u →
      EqOn u (emlCascadeVecSol R toyCascadeGate (toyCascadeTau τ₀) zInit K) (Ici 0)) := by
  have hR := continuousOn_unitRecruitment kFit
  have hpar := toyCascade_hpar hτ₀ K
  have hseq := isRelaxationSol_emlCascadeSol hR toyCascadeGate (toyCascadeTau τ₀) zInit hpar
  refine ⟨hseq.1, hseq.2, isGlobalODESolutionIci_emlCascadeVecSol hR toyCascadeGate
    (toyCascadeTau τ₀) zInit hpar, fun u hu ↦
      eqOn_emlCascadeVecSol_of_isGlobalODESolutionIci hR toyCascadeGate (toyCascadeTau τ₀)
        zInit hpar hu⟩

/-- **Boundedness and regularity of the reservoir linear readout** for `K ≤ 10`:
`emlCascadeReadout β₀ β K z` is continuous, forward differentiable on `[0, ∞)`, and satisfies
`|y_K(t) - β₀| ≤ ∑_{j=1}^K |β_j|` globally for all `t ≥ 0`. -/
theorem toyCascadeReadout_bound {K : ℕ} (hK : K ≤ 10) {τ₀ kFit : ℝ} (hτ₀ : 0 < τ₀)
    (hkFit : 0 ≤ kFit) {zInit : ℕ → ℝ}
    (hzInit : ∀ k ∈ Finset.Icc 1 K, -toyDelta k ≤ zInit k ∧ zInit k ≤ 1)
    (β₀ : ℝ) (β : ℕ → ℝ) :
    let z := emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) zInit
    ContinuousOn (emlCascadeReadout β₀ β K z) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (emlCascadeReadout β₀ β K z)
      (∑ j ∈ Finset.Icc 1 K, β j *
        ((-z j t + (toyCascadeGate j).eval (z (j - 1) t)) / toyCascadeTau τ₀ j))
      (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), |emlCascadeReadout β₀ β K z t - β₀| ≤ ∑ j ∈ Finset.Icc 1 K, |β j|) := by
  have hR := continuousOn_unitRecruitment kFit
  have hpar := toyCascade_hpar hτ₀ K
  have henc := toyCascadeSol_mem_Icc hK hτ₀ hkFit hzInit
  refine ⟨continuousOn_emlCascadeReadout hR toyCascadeGate (toyCascadeTau τ₀) zInit β₀ β hpar,
    fun t ht ↦ hasDerivWithinAt_emlCascadeReadout hR toyCascadeGate (toyCascadeTau τ₀) zInit
      β₀ β hpar ht,
    fun t ht ↦ ?_⟩
  rw [emlCascadeReadout_def, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_enc := henc.2 j hj t ht
  have hj10 : j ≤ 10 := (Finset.mem_Icc.mp hj).2.trans hK
  have hdelta : -1 ≤ -(toyDelta j) := neg_le_neg (toyDelta_le_one hj10)
  have habs_z : |emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀)
      zInit j t| ≤ 1 := abs_le.mpr ⟨hdelta.trans hj_enc.1, hj_enc.2⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) habs_z

/-- Specialization of global enclosure, strict log-argument positivity, well-posedness, and
readout boundedness to the standard zero-initialized reservoir (`zInit = fun _ ↦ 0`). -/
theorem toyCascadeSol_zero_enclosure {K : ℕ} (hK : K ≤ 10) {τ₀ kFit : ℝ} (hτ₀ : 0 < τ₀)
    (hkFit : 0 ≤ kFit) (β₀ : ℝ) (β : ℕ → ℝ) :
    let z := emlCascadeSol (unitRecruitment kFit) toyCascadeGate (toyCascadeTau τ₀) (fun _ ↦ 0)
    (∀ k ∈ Finset.Icc 1 K, z k 0 = 0) ∧
    (∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Ici (0 : ℝ), |z k t| ≤ 1) ∧
    (∀ k ∈ Finset.Icc 1 K, ∀ t ∈ Ici (0 : ℝ), 0 < (toyCascadeGate k).c + z (k - 1) t) ∧
    (∀ t ∈ Ici (0 : ℝ), |emlCascadeReadout β₀ β K z t - β₀| ≤ ∑ j ∈ Finset.Icc 1 K, |β j|) := by
  have hzInit : ∀ k ∈ Finset.Icc 1 K, -toyDelta k ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := fun k _ ↦
    ⟨neg_nonpos.mpr (toyDelta_pos k).le, zero_le_one⟩
  have henc := toyCascadeSol_mem_Icc hK hτ₀ hkFit hzInit
  have harg := toyCascadeSol_arg_pos hK hτ₀ hkFit hzInit
  have hread := toyCascadeReadout_bound hK hτ₀ hkFit hzInit β₀ β
  refine ⟨fun k hk ↦ emlCascadeSol_apply_zero _ _ _ _ (Finset.mem_Icc.mp hk).1,
    fun k hk t ht ↦ ?_, harg, hread.2.2⟩
  have hj10 : k ≤ 10 := (Finset.mem_Icc.mp hk).2.trans hK
  exact abs_le.mpr ⟨(neg_le_neg (toyDelta_le_one hj10)).trans (henc.2 k hk t ht).1,
    (henc.2 k hk t ht).2⟩

/-! ### 4. Working-Point Gain Sign and Optimal Depth `K = 6` Witness -/

/-- At the zero working point `zStar = 0`, every reservoir layer `1 ≤ k ≤ 10` has strictly
positive linearized gain `0 < cascadeGain (toyCascadeGate k) 0`. -/
theorem toyCascadeGain_zero_pos {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    0 < cascadeGain (toyCascadeGate k) 0 := by
  rw [cascadeGain_apply, toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c, add_zero]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [toyCascadeA_apply, toyCascadeB_one, toyCascadeC_one]
    norm_num only
    have hpow : (1000 : ℝ) ≤ (1 / 1000000 : ℝ) ^ (-(11 / 20 : ℝ)) := by
      have h1 : (1 / 1000000 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 1000000 : ℝ) ^ (-(11 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h2 : (1 / 1000000 : ℝ) ^ (-(1 / 2 : ℝ)) = 1000 := by
        rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  · have ha_lo : 45 / 100 ≤ toyCascadeA k := (toyCascadeA_mem_Icc hk10).1
    have ha_lt : toyCascadeA k < 1 := toyCascadeA_lt_one hk10
    have hb_hi : toyCascadeB k ≤ 405 / 1000 := (toyCascadeB_mem_Icc hk2 hk10).2
    have hc_eq : toyCascadeC k = 8 / 100 := toyCascadeC_ge_two hk2
    rw [hc_eq]
    have hpow : (1 : ℝ) < (8 / 100 : ℝ) ^ (toyCascadeA k - 1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (sub_neg.mpr ha_lt)
    nlinarith

/-- At full normalized input `zPrev = 1`, the first reservoir gate enters the suppression regime
with strictly negative linearized gain `cascadeGain (toyCascadeGate 1) 1 < 0`. -/
theorem toyCascadeGain_one_at_one_neg : cascadeGain (toyCascadeGate 1) 1 < 0 := by
  rw [cascadeGain_apply, toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c,
    toyCascadeA_apply, toyCascadeB_one, toyCascadeC_one]
  norm_num only
  have hpow : (1 / 1000000 + 1 : ℝ) ^ (-(11 / 20 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  linarith

/-- Non-vacuous `K = 6` benchmark witness uniting global nonlinear reservoir enclosure, vector ODE
well-posedness, strictly positive working-point gains at `zStar = 0`, and the nonzero complex
Laplace transfer-function identity at `s = 1 + Complex.I`. -/
theorem toyCascade_K6_witness :
    let kFit : ℝ := 45 / 100
    let τ₀ : ℝ := 1
    let R := unitRecruitment kFit
    let z := emlCascadeSol R toyCascadeGate (toyCascadeTau τ₀) (fun _ ↦ 0)
    let zStar : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ := fun k ↦ cascadeGain (toyCascadeGate k) (zStar (k - 1))
    let δz := linearCascadeSol R g (toyCascadeTau τ₀) (fun _ ↦ 0)
    let s : ℂ := 1 + Complex.I
    ODE.IsGlobalODESolutionIci (emlCascadeVectorField R toyCascadeGate (toyCascadeTau τ₀) 6)
      (emlCascadeInitVec (fun _ ↦ 0) 6)
      (emlCascadeVecSol R toyCascadeGate (toyCascadeTau τ₀) (fun _ ↦ 0) 6) ∧
    (∀ k ∈ Finset.Icc 1 6, ∀ t ∈ Ici (0 : ℝ),
      |z k t| ≤ 1 ∧ 0 < (toyCascadeGate k).c + z (k - 1) t) ∧
    (∀ k ∈ Finset.Icc 1 6, zStar k = (toyCascadeGate k).eval (zStar (k - 1)) ∧ 0 < g k) ∧
    (LaplaceTransform.laplaceTransform (δz 6) s =
      cascadeTransferFn g (toyCascadeTau τ₀) 6 s * LaplaceTransform.laplaceTransform R s ∧
      cascadeTransferFn g (toyCascadeTau τ₀) 6 s ≠ 0 ∧
      LaplaceTransform.laplaceTransform R s ≠ 0 ∧
      LaplaceTransform.laplaceTransform (δz 6) s ≠ 0) := by
  intro kFit τ₀ R z zStar g δz s
  have hτ₀ : (0 : ℝ) < τ₀ := by norm_num [τ₀]
  have hkFit : (0 : ℝ) ≤ kFit := by norm_num [kFit]
  have hwp := toyCascadeSol_wellPosed 6 hτ₀ kFit (fun _ ↦ 0)
  have henc := toyCascadeSol_zero_enclosure (by norm_num : 6 ≤ 10) hτ₀ hkFit 0 (fun _ ↦ 0)
  have hg_pos : ∀ k ∈ Finset.Icc 1 6, 0 < g k := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk6⟩
    exact toyCascadeGain_zero_pos hk1 (hk6.trans (by norm_num))
  have hs_re : 0 < s.re := by simp [s]
  have hbddR : ∀ t ∈ Ici (0 : ℝ), |R t| ≤ 1 := fun t ht ↦ by
    rw [abs_of_nonneg (unitRecruitment_nonneg hkFit ht)]
    exact (unitRecruitment_lt_one kFit t).le
  have hτ_pos : ∀ k ∈ Finset.Icc 1 6, 0 < toyCascadeTau τ₀ k := fun k _ ↦
    toyCascadeTau_pos hτ₀ k
  have htf_eq := laplaceTransform_linearCascadeSol_of_bounded (continuousOn_unitRecruitment kFit)
    hbddR g (toyCascadeTau τ₀) hτ_pos hs_re
  have htf_ne : cascadeTransferFn g (toyCascadeTau τ₀) 6 s ≠ 0 := by
    rw [cascadeTransferFn_def, Finset.prod_ne_zero_iff]
    intro k hk
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (hg_pos k hk).ne')
      (one_add_mul_tau_ne_zero hs_re (hτ_pos k hk))
  have hR_ne : LaplaceTransform.laplaceTransform R s ≠ 0 := by
    rw [laplaceTransform_unitRecruitment hkFit hs_re]
    have hk_ne : (kFit : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [kFit])
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
    have hsk_ne : s + (kFit : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    exact div_ne_zero hk_ne (mul_ne_zero hs_ne hsk_ne)
  have hδ_ne : LaplaceTransform.laplaceTransform (δz 6) s ≠ 0 := by
    rw [htf_eq]
    exact mul_ne_zero htf_ne hR_ne
  refine ⟨hwp.2.2.1, fun k hk t ht ↦ ⟨henc.2.1 k hk t ht, henc.2.2.1 k hk t ht⟩,
    fun k hk ↦ ⟨(GateParam.eval_zero (toyCascadeGate k)).symm, hg_pos k hk⟩,
    htf_eq, htf_ne, hR_ne, hδ_ne⟩

end Papers.arxiv_2605_02972
