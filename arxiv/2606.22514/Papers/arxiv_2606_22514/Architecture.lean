module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# PI-DOSnet Architecture, Operator-Splitting Rollouts, and Automatic Differentiation

This module formalizes the operator-splitting preliminaries, Deep Operator-Splitting Network
(DOSnet) Autoflow, second-order Taylor linear operator layer, automatic-differentiation
time-derivative identities, and complex real–imaginary linear decomposition of Physics-Informed
Deep Operator-Splitting Networks (PI-DOSnet) from Sections 2.1–2.2, 3.1, and 4.4 of Jizu Huang,
Yue Qian, and Tao Zhou, *"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for
Evolution Partial Differential Equations"* (`arXiv:2606.22514v1`).

## Main declarations

- **Multi-interval operator splitting (Section 2.1)**:
  `evolutionOp`, `lieTrotterRollout`, `strangRollout`,
  `lieTrotterRollout_eq_self_of_zero_steps`, `strangRollout_eq_self_of_zero_steps`,
  `lieTrotterRollout_replicate_eq_lieTrotterStep_pow`,
  `lieTrotterRollout_swap_replicate_eq_lieTrotterStep_pow`,
  `strangRollout_replicate_eq_strangStep_pow`.
- **Deep Operator-Splitting Network / DOSnet (Section 2.2)**:
  `dosnetBlock`, `dosnetBlock_singleton`, `dosnetBlock_map_eq_lieTrotterRollout`,
  `dosnetAutoflow`, `dosnetAutoflow_append`, `dosnetDataLoss`, `dosnetDataLoss_nonneg`,
  `dosnetDataLoss_eq_zero_iff`.
- **PI-DOSnet architecture, initial condition, AD time derivative, and complex layer
  (Sections 3.1 and 4.4)**:
  `taylorLinearLayer`, `firstOrderLinearLayer`, `hasDerivAt_firstOrderLinearLayer`,
  `hasDerivAt_taylorLinearLayer`, `hasDerivAt_taylorLinearLayer_zero`,
  `pidosnetBlock`, `pidosnetMap`, `pidosnetBlock_zero`, `pidosnetMap_zero`,
  `hasDerivAt_pidosnetBlock_zero`, `hasDerivAt_pidosnetMap_zero`,
  `hasDerivAt_pidosnetMap_replicate_zero`,
  `hasDerivAt_pidosnetMap_expLinearReactionFlow_zero`,
  `exists_pidosnetMap_nonvacuous_euclidTwo`,
  `complexPairLinearOp`, `complexRealImagLayer`,
  `complexRealImagLayer_expanded_eq`, `complexRealImagLayer_eq_taylorLinearLayer_complex`.

## Source correspondence

From `pidosnet.tex` (`arXiv:2606.22514v1`):

- Section 2.1:
  `evolutionOp`, `lieTrotterRollout`, `strangRollout`, and `C₀`-semigroup splitting bridges.
- Section 2.2 (`\label{eq:ith long}` and Autoflow / $L^2$ data loss):
  `dosnetBlock`, `dosnetAutoflow`, `dosnetDataLoss`.
- Section 3.1 and Section 4.4 (complex
  real–imaginary linear decomposition):
  `taylorLinearLayer`, `firstOrderLinearLayer`, `pidosnetBlock`, `pidosnetMap`,
  `pidosnetBlock_zero`, `pidosnetMap_zero`, `hasDerivAt_pidosnetBlock_zero`,
  `hasDerivAt_pidosnetMap_zero`, `hasDerivAt_pidosnetMap_replicate_zero`,
  `complexPairLinearOp`, `complexRealImagLayer`.
-/

@[expose] public section

namespace Papers.arxiv_2606_22514

/-! ### Section 2.1: Multi-Interval Operator Splitting -/

section OperatorSplitting

/-- Autonomous additive evolution operator `F u = L u + N u` decomposing the governing right-hand
side into a linear part `L` and a nonlinear part `N`. -/
def evolutionOp {X Y : Type*} [Add Y] (L N : X → Y) (u : X) : Y :=
  L u + N u

/-- Definitional unfolding of `evolutionOp`. -/
lemma evolutionOp_def {X Y : Type*} [Add Y] (L N : X → Y) :
    evolutionOp L N = fun u ↦ L u + N u := rfl

@[simp, grind =]
lemma evolutionOp_apply {X Y : Type*} [Add Y] (L N : X → Y) (u : X) :
    evolutionOp L N u = L u + N u := rfl

/-- Variable-step Lie–Trotter operator-splitting rollout across a list of sub-interval lengths
`steps = [τ₁, ..., τ_K]`, advancing `u ↦ expN τ (expL τ u)` sequentially from `u₀`. -/
def lieTrotterRollout {X : Type*} (expL expN : ℝ → X → X) (steps : List ℝ) (u₀ : X) : X :=
  steps.foldl (fun u τ ↦ expN τ (expL τ u)) u₀

/-- Definitional unfolding of `lieTrotterRollout`. -/
lemma lieTrotterRollout_def {X : Type*} (expL expN : ℝ → X → X) (steps : List ℝ) (u₀ : X) :
    lieTrotterRollout expL expN steps u₀ = steps.foldl (fun u τ ↦ expN τ (expL τ u)) u₀ := rfl

@[simp, grind =]
lemma lieTrotterRollout_nil {X : Type*} (expL expN : ℝ → X → X) (u₀ : X) :
    lieTrotterRollout expL expN [] u₀ = u₀ := rfl

@[simp, grind =]
lemma lieTrotterRollout_cons {X : Type*} (expL expN : ℝ → X → X) (τ : ℝ) (ts : List ℝ) (u₀ : X) :
    lieTrotterRollout expL expN (τ :: ts) u₀ =
      lieTrotterRollout expL expN ts (expN τ (expL τ u₀)) := rfl

@[simp, grind =]
theorem lieTrotterRollout_append {X : Type*} (expL expN : ℝ → X → X)
    (steps steps' : List ℝ) (u₀ : X) :
    lieTrotterRollout expL expN (steps ++ steps') u₀ =
      lieTrotterRollout expL expN steps' (lieTrotterRollout expL expN steps u₀) :=
  List.foldl_append

/-- Single-step evaluation of `lieTrotterRollout`. -/
lemma lieTrotterRollout_singleton {X : Type*} (expL expN : ℝ → X → X) (τ : ℝ) (u₀ : X) :
    lieTrotterRollout expL expN [τ] u₀ = expN τ (expL τ u₀) := rfl

/-- If both sub-flows reduce to the identity at step size `0`, then a `lieTrotterRollout` over a
list of zero time steps acts as the identity. -/
theorem lieTrotterRollout_eq_self_of_zero_steps {X : Type*} {expL expN : ℝ → X → X}
    (hL : expL 0 = id) (hN : expN 0 = id) {steps : List ℝ} (hsteps : ∀ τ ∈ steps, τ = 0)
    (u₀ : X) :
    lieTrotterRollout expL expN steps u₀ = u₀ := by
  induction steps generalizing u₀ with
  | nil => rfl
  | cons τ ts ih =>
    have hτ : τ = 0 := hsteps τ List.mem_cons_self
    rw [lieTrotterRollout_cons, hτ, hL, hN, id_eq, id_eq]
    exact ih (fun s hs ↦ hsteps s (List.mem_cons_of_mem τ hs)) u₀

/-- `K` zero-length Lie–Trotter steps preserve `u₀` whenever `expL 0 = id` and `expN 0 = id`. -/
theorem lieTrotterRollout_replicate_zero {X : Type*} {expL expN : ℝ → X → X}
    (hL : expL 0 = id) (hN : expN 0 = id) (K : ℕ) (u₀ : X) :
    lieTrotterRollout expL expN (List.replicate K 0) u₀ = u₀ :=
  lieTrotterRollout_eq_self_of_zero_steps hL hN
    (fun _ hτ ↦ List.eq_of_mem_replicate hτ) u₀

/-- Uniform `K`-step `lieTrotterRollout` coincides with the `K`-fold iterate of the single-step
propagator `u ↦ expN dt (expL dt u)`. -/
theorem lieTrotterRollout_replicate {X : Type*} (expL expN : ℝ → X → X)
    (K : ℕ) (dt : ℝ) (u₀ : X) :
    lieTrotterRollout expL expN (List.replicate K dt) u₀ =
      (fun u ↦ expN dt (expL dt u))^[K] u₀ := by
  induction K generalizing u₀ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, lieTrotterRollout_cons, ih, Function.iterate_succ_apply]

/-- Variable-step Strang symmetric operator-splitting rollout across `steps = [τ₁, ..., τ_K]`,
advancing `u ↦ expL (τ / 2) (expN τ (expL (τ / 2) u))` sequentially from `u₀`. -/
noncomputable def strangRollout {X : Type*} (expL expN : ℝ → X → X)
    (steps : List ℝ) (u₀ : X) : X :=
  steps.foldl (fun u τ ↦ expL (τ / 2) (expN τ (expL (τ / 2) u))) u₀

/-- Definitional unfolding of `strangRollout`. -/
lemma strangRollout_def {X : Type*} (expL expN : ℝ → X → X) (steps : List ℝ) (u₀ : X) :
    strangRollout expL expN steps u₀ =
      steps.foldl (fun u τ ↦ expL (τ / 2) (expN τ (expL (τ / 2) u))) u₀ := rfl

@[simp, grind =]
lemma strangRollout_nil {X : Type*} (expL expN : ℝ → X → X) (u₀ : X) :
    strangRollout expL expN [] u₀ = u₀ := rfl

@[simp, grind =]
lemma strangRollout_cons {X : Type*} (expL expN : ℝ → X → X) (τ : ℝ) (ts : List ℝ) (u₀ : X) :
    strangRollout expL expN (τ :: ts) u₀ =
      strangRollout expL expN ts (expL (τ / 2) (expN τ (expL (τ / 2) u₀))) := rfl

@[simp, grind =]
theorem strangRollout_append {X : Type*} (expL expN : ℝ → X → X)
    (steps steps' : List ℝ) (u₀ : X) :
    strangRollout expL expN (steps ++ steps') u₀ =
      strangRollout expL expN steps' (strangRollout expL expN steps u₀) :=
  List.foldl_append

/-- Single-step evaluation of `strangRollout`. -/
lemma strangRollout_singleton {X : Type*} (expL expN : ℝ → X → X) (τ : ℝ) (u₀ : X) :
    strangRollout expL expN [τ] u₀ = expL (τ / 2) (expN τ (expL (τ / 2) u₀)) := rfl

/-- If both sub-flows reduce to the identity at step size `0`, then a `strangRollout` over a list
of zero time steps acts as the identity. -/
theorem strangRollout_eq_self_of_zero_steps {X : Type*} {expL expN : ℝ → X → X}
    (hL : expL 0 = id) (hN : expN 0 = id) {steps : List ℝ} (hsteps : ∀ τ ∈ steps, τ = 0)
    (u₀ : X) :
    strangRollout expL expN steps u₀ = u₀ := by
  induction steps generalizing u₀ with
  | nil => rfl
  | cons τ ts ih =>
    have hτ : τ = 0 := hsteps τ List.mem_cons_self
    rw [strangRollout_cons, hτ, zero_div, hL, hN, id_eq, id_eq, id_eq]
    exact ih (fun s hs ↦ hsteps s (List.mem_cons_of_mem τ hs)) u₀

/-- `K` zero-length Strang steps preserve `u₀` whenever `expL 0 = id` and `expN 0 = id`. -/
theorem strangRollout_replicate_zero {X : Type*} {expL expN : ℝ → X → X}
    (hL : expL 0 = id) (hN : expN 0 = id) (K : ℕ) (u₀ : X) :
    strangRollout expL expN (List.replicate K 0) u₀ = u₀ :=
  strangRollout_eq_self_of_zero_steps hL hN
    (fun _ hτ ↦ List.eq_of_mem_replicate hτ) u₀

/-- Uniform `K`-step `strangRollout` coincides with the `K`-fold iterate of the single-step
propagator `u ↦ expL (dt / 2) (expN dt (expL (dt / 2) u))`. -/
theorem strangRollout_replicate {X : Type*} (expL expN : ℝ → X → X)
    (K : ℕ) (dt : ℝ) (u₀ : X) :
    strangRollout expL expN (List.replicate K dt) u₀ =
      (fun u ↦ expL (dt / 2) (expN dt (expL (dt / 2) u)))^[K] u₀ := by
  induction K generalizing u₀ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, strangRollout_cons, ih, Function.iterate_succ_apply]

section SemigroupBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma clm_iterate_eq_pow_apply (Φ : X →L[ℝ] X) (K : ℕ) (u₀ : X) :
    (fun u ↦ Φ u)^[K] u₀ = (Φ ^ K) u₀ := by
  induction K generalizing u₀ with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

/-- Uniform `K`-step `lieTrotterRollout` for `C₀`-semigroups `E_L` and `E_N` (applying `E_L` then
`E_N` at each step) equals `((E_N.lieTrotterStep E_L dt) ^ K) u₀`. -/
theorem lieTrotterRollout_replicate_eq_lieTrotterStep_pow
    (E_L E_N : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (K : ℕ) (dt : ℝ) (u₀ : X) :
    lieTrotterRollout (fun τ u ↦ E_L.realOperator τ u) (fun τ u ↦ E_N.realOperator τ u)
      (List.replicate K dt) u₀ = ((E_N.lieTrotterStep E_L dt) ^ K) u₀ := by
  rw [lieTrotterRollout_replicate, ← clm_iterate_eq_pow_apply]
  rfl

/-- Uniform `K`-step `lieTrotterRollout` with `E_N` followed by `E_L` at each step equals
`((E_L.lieTrotterStep E_N dt) ^ K) u₀`. -/
theorem lieTrotterRollout_swap_replicate_eq_lieTrotterStep_pow
    (E_L E_N : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (K : ℕ) (dt : ℝ) (u₀ : X) :
    lieTrotterRollout (fun τ u ↦ E_N.realOperator τ u) (fun τ u ↦ E_L.realOperator τ u)
      (List.replicate K dt) u₀ = ((E_L.lieTrotterStep E_N dt) ^ K) u₀ :=
  lieTrotterRollout_replicate_eq_lieTrotterStep_pow E_N E_L K dt u₀

/-- Uniform `K`-step `strangRollout` for `C₀`-semigroups `E_L` and `E_N` equals
`((E_L.strangStep E_N dt) ^ K) u₀`. -/
theorem strangRollout_replicate_eq_strangStep_pow
    (E_L E_N : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (K : ℕ) (dt : ℝ) (u₀ : X) :
    strangRollout (fun τ u ↦ E_L.realOperator τ u) (fun τ u ↦ E_N.realOperator τ u)
      (List.replicate K dt) u₀ = ((E_L.strangStep E_N dt) ^ K) u₀ := by
  rw [strangRollout_replicate, ← clm_iterate_eq_pow_apply]
  rfl

end SemigroupBridge

end OperatorSplitting

/-! ### Section 2.2: Deep Operator-Splitting Network (DOSnet) -/

section DOSnet

/-- A single DOSnet Operator Splitting Block (OSB) composed of `M` alternating linear-layer maps
`linLayers` and nonlinear evolution-flow activations `nonlinFlows`. -/
def dosnetBlock {X : Type*} (linLayers nonlinFlows : List (X → X)) (u : X) : X :=
  (List.zipWith (fun lin nl ↦ nl ∘ lin) linLayers nonlinFlows).foldl (fun v f ↦ f v) u

/-- Definitional unfolding of `dosnetBlock`. -/
lemma dosnetBlock_def {X : Type*} (linLayers nonlinFlows : List (X → X)) (u : X) :
    dosnetBlock linLayers nonlinFlows u =
      (List.zipWith (fun lin nl ↦ nl ∘ lin) linLayers nonlinFlows).foldl (fun v f ↦ f v) u := rfl

@[simp, grind =]
lemma dosnetBlock_nil_left {X : Type*} (nonlinFlows : List (X → X)) (u : X) :
    dosnetBlock [] nonlinFlows u = u := rfl

@[simp, grind =]
lemma dosnetBlock_nil_right {X : Type*} (linLayers : List (X → X)) (u : X) :
    dosnetBlock linLayers [] u = u := by
  simp [dosnetBlock_def]

@[simp, grind =]
lemma dosnetBlock_cons_cons {X : Type*} (φL : X → X) (linRest : List (X → X))
    (φN : X → X) (nlRest : List (X → X)) (u : X) :
    dosnetBlock (φL :: linRest) (φN :: nlRest) u = dosnetBlock linRest nlRest (φN (φL u)) := rfl

/-- Single-pair (`M = 1`) reduction of a DOSnet Operator Splitting Block:
`dosnetBlock [φL] [φN] u = φN (φL u)`. -/
theorem dosnetBlock_singleton {X : Type*} (φL φN : X → X) (u : X) :
    dosnetBlock [φL] [φN] u = φN (φL u) := rfl

/-- When the linear and nonlinear layer lists are generated by exact sub-flows `expL` and `expN`
along `steps`, `dosnetBlock` reproduces `lieTrotterRollout`. -/
theorem dosnetBlock_map_eq_lieTrotterRollout {X : Type*} (expL expN : ℝ → X → X)
    (steps : List ℝ) (u₀ : X) :
    dosnetBlock (steps.map expL) (steps.map expN) u₀ = lieTrotterRollout expL expN steps u₀ := by
  induction steps generalizing u₀ with
  | nil => rfl
  | cons τ ts ih =>
    simp only [List.map_cons, dosnetBlock_cons_cons, lieTrotterRollout_cons]
    exact ih (expN τ (expL τ u₀))

/-- Full DOSnet Autonomous Flow (`Autoflow`) composing a sequence of Operator Splitting Blocks
`blocks = [ψ₁, ..., ψ_K]` on a state space `X`. -/
def dosnetAutoflow {X : Type*} (blocks : List (X → X)) (u₀ : X) : X :=
  blocks.foldl (fun v ψ ↦ ψ v) u₀

/-- Definitional unfolding of `dosnetAutoflow`. -/
lemma dosnetAutoflow_def {X : Type*} (blocks : List (X → X)) (u₀ : X) :
    dosnetAutoflow blocks u₀ = blocks.foldl (fun v ψ ↦ ψ v) u₀ := rfl

@[simp, grind =]
lemma dosnetAutoflow_nil {X : Type*} (u₀ : X) :
    dosnetAutoflow [] u₀ = u₀ := rfl

@[simp, grind =]
lemma dosnetAutoflow_cons {X : Type*} (ψ : X → X) (blocks : List (X → X)) (u₀ : X) :
    dosnetAutoflow (ψ :: blocks) u₀ = dosnetAutoflow blocks (ψ u₀) := rfl

@[simp, grind =]
theorem dosnetAutoflow_append {X : Type*} (blocks₁ blocks₂ : List (X → X)) (u₀ : X) :
    dosnetAutoflow (blocks₁ ++ blocks₂) u₀ =
      dosnetAutoflow blocks₂ (dosnetAutoflow blocks₁ u₀) :=
  List.foldl_append

/-- Single-block evaluation of `dosnetAutoflow`. -/
lemma dosnetAutoflow_singleton {X : Type*} (ψ : X → X) (u₀ : X) :
    dosnetAutoflow [ψ] u₀ = ψ u₀ := rfl

/-- Supervised DOSnet data-driven empirical loss `(∑ n, ‖ψ (u₀ n) - uRef n‖) / N` over `N` paired
initial-terminal states in a normed space `X` (for instance `MeasureTheory.Lp ℝ 2 μ`).
When `N = 0`, real division totalizes this quantity to `0`. -/
noncomputable def dosnetDataLoss {X : Type*} [NormedAddCommGroup X] {N : ℕ}
    (ψ : X → X) (u₀ uRef : Fin N → X) : ℝ :=
  (∑ n : Fin N, ‖ψ (u₀ n) - uRef n‖) / (N : ℝ)

/-- Definitional unfolding of `dosnetDataLoss`. -/
lemma dosnetDataLoss_def {X : Type*} [NormedAddCommGroup X] {N : ℕ}
    (ψ : X → X) (u₀ uRef : Fin N → X) :
    dosnetDataLoss ψ u₀ uRef = (∑ n : Fin N, ‖ψ (u₀ n) - uRef n‖) / (N : ℝ) := rfl

/-- `dosnetDataLoss` is always nonnegative. -/
theorem dosnetDataLoss_nonneg {X : Type*} [NormedAddCommGroup X] {N : ℕ}
    (ψ : X → X) (u₀ uRef : Fin N → X) :
    0 ≤ dosnetDataLoss ψ u₀ uRef :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg N)

/-- Degenerate empty-sample behavior: when `N = 0`, `dosnetDataLoss` totalizes to `0`. -/
theorem dosnetDataLoss_eq_zero_of_zero {X : Type*} [NormedAddCommGroup X]
    (ψ : X → X) (u₀ uRef : Fin 0 → X) :
    dosnetDataLoss ψ u₀ uRef = 0 := by
  simp [dosnetDataLoss_def]

/-- For a nonempty training set (`[NeZero N]`), `dosnetDataLoss` vanishes if and only if `ψ`
matches every reference terminal state `uRef n`. -/
theorem dosnetDataLoss_eq_zero_iff {X : Type*} [NormedAddCommGroup X] {N : ℕ} [NeZero N]
    (ψ : X → X) (u₀ uRef : Fin N → X) :
    dosnetDataLoss ψ u₀ uRef = 0 ↔ ∀ n : Fin N, ψ (u₀ n) = uRef n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dosnetDataLoss_def, div_eq_zero_iff, or_iff_left hN,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, forall_const, norm_sub_eq_zero_iff]

end DOSnet

/-! ### Section 3.1 & Section 4.4: PI-DOSnet Architecture, AD Time Derivative, and Complex Layer -/

section TaylorLinearLayers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Second-order Taylor linear operator layer `I + dt • L + (dt ^ 2 / 2) • (L.comp L)`
approximating the linear evolution semigroup `exp(dt L)` in PI-DOSnet. -/
noncomputable def taylorLinearLayer (L : X →L[𝕜] X) (dt : 𝕜) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X + dt • L + (dt ^ 2 / 2) • (L.comp L)

/-- Definitional unfolding of `taylorLinearLayer`. -/
lemma taylorLinearLayer_def (L : X →L[𝕜] X) (dt : 𝕜) :
    taylorLinearLayer L dt =
      ContinuousLinearMap.id 𝕜 X + dt • L + (dt ^ 2 / 2) • (L.comp L) := rfl

@[simp, grind =]
lemma taylorLinearLayer_apply (L : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    taylorLinearLayer L dt u = u + dt • L u + (dt ^ 2 / 2) • L (L u) := rfl

@[simp, grind =]
theorem taylorLinearLayer_zero (L : X →L[𝕜] X) :
    taylorLinearLayer L (0 : 𝕜) = ContinuousLinearMap.id 𝕜 X := by
  ext u
  simp

/-- First-order Taylor (forward-Euler) linear operator layer `I + dt • L`. -/
def firstOrderLinearLayer (L : X →L[𝕜] X) (dt : 𝕜) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X + dt • L

/-- Definitional unfolding of `firstOrderLinearLayer`. -/
lemma firstOrderLinearLayer_def (L : X →L[𝕜] X) (dt : 𝕜) :
    firstOrderLinearLayer L dt = ContinuousLinearMap.id 𝕜 X + dt • L := rfl

@[simp, grind =]
lemma firstOrderLinearLayer_apply (L : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    firstOrderLinearLayer L dt u = u + dt • L u := rfl

@[simp, grind =]
theorem firstOrderLinearLayer_zero (L : X →L[𝕜] X) :
    firstOrderLinearLayer L (0 : 𝕜) = ContinuousLinearMap.id 𝕜 X := by
  ext u
  simp

/-- Decomposition of `taylorLinearLayer` into `firstOrderLinearLayer` plus the quadratic term
`(dt ^ 2 / 2) • (L.comp L)`. -/
lemma taylorLinearLayer_eq_firstOrderLinearLayer_add (L : X →L[𝕜] X) (dt : 𝕜) :
    taylorLinearLayer L dt = firstOrderLinearLayer L dt + (dt ^ 2 / 2) • (L.comp L) := rfl

end TaylorLinearLayers

section PIDOSnetArchitecture

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact time derivative of `firstOrderLinearLayer`: `s ↦ firstOrderLinearLayer L s u` has
derivative `L u` at every `dt : ℝ`. -/
theorem hasDerivAt_firstOrderLinearLayer (L : X →L[ℝ] X) (u : X) (dt : ℝ) :
    HasDerivAt (fun s : ℝ ↦ firstOrderLinearLayer L s u) (L u) dt := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • L u) ((1 : ℝ) • L u) dt :=
    (hasDerivAt_id dt).smul_const (L u)
  have hsum := (hasDerivAt_const dt u).add h1
  rw [zero_add, one_smul] at hsum
  exact hsum

/-- Exact time derivative of `taylorLinearLayer`: `s ↦ taylorLinearLayer L s u` has derivative
`L u + dt • L (L u)` at every `dt : ℝ`. -/
theorem hasDerivAt_taylorLinearLayer (L : X →L[ℝ] X) (u : X) (dt : ℝ) :
    HasDerivAt (fun s : ℝ ↦ taylorLinearLayer L s u) (L u + dt • L (L u)) dt := by
  have hquad_scalar : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) dt dt := by
    convert ((hasDerivAt_pow 2 dt).div_const (2 : ℝ)) using 1
    ring
  have hquad : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • L (L u)) (dt • L (L u)) dt :=
    hquad_scalar.smul_const (L (L u))
  exact (hasDerivAt_firstOrderLinearLayer L u dt).add hquad

/-- At `dt = 0`, the time derivative of `taylorLinearLayer L s u` recovers the exact linear
generator evaluation `L u`. -/
theorem hasDerivAt_taylorLinearLayer_zero (L : X →L[ℝ] X) (u : X) :
    HasDerivAt (fun s : ℝ ↦ taylorLinearLayer L s u) (L u) 0 := by
  simpa using hasDerivAt_taylorLinearLayer L u 0

/-- Single PI-DOSnet block `ψ_{θ, dt}(u) = flowN dt (taylorLinearLayer Lθ dt u)` combining the
explicit second-order Taylor linear layer with the nonlinear flow `flowN`. -/
noncomputable def pidosnetBlock (flowN : ℝ → X → X) (Lθ : X →L[ℝ] X) (dt : ℝ) (u : X) : X :=
  flowN dt (taylorLinearLayer Lθ dt u)

/-- Definitional unfolding of `pidosnetBlock`. -/
lemma pidosnetBlock_def (flowN : ℝ → X → X) (Lθ : X →L[ℝ] X) (dt : ℝ) (u : X) :
    pidosnetBlock flowN Lθ dt u = flowN dt (taylorLinearLayer Lθ dt u) := rfl

/-- Complete `K`-block PI-DOSnet operator mapping `(u₀, t) ↦ Φ_{θ_T}(u₀, t)`, folding `layers`
with shared time-step parameter `dt = t / layers.length`. -/
noncomputable def pidosnetMap (flowN : ℝ → X → X) (layers : List (X →L[ℝ] X))
    (u₀ : X) (t : ℝ) : X :=
  layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ (t / (layers.length : ℝ)) v) u₀

/-- Definitional unfolding of `pidosnetMap`. -/
lemma pidosnetMap_def (flowN : ℝ → X → X) (layers : List (X →L[ℝ] X)) (u₀ : X) (t : ℝ) :
    pidosnetMap flowN layers u₀ t =
      layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ (t / (layers.length : ℝ)) v) u₀ := rfl

@[simp, grind =]
lemma pidosnetMap_nil (flowN : ℝ → X → X) (u₀ : X) (t : ℝ) :
    pidosnetMap flowN [] u₀ t = u₀ := rfl

/-- A single-block `pidosnetMap` coincides with `pidosnetBlock` at full time `t`. -/
theorem pidosnetMap_singleton (flowN : ℝ → X → X) (Lθ : X →L[ℝ] X) (u₀ : X) (t : ℝ) :
    pidosnetMap flowN [Lθ] u₀ t = pidosnetBlock flowN Lθ t u₀ := by
  simp [pidosnetMap_def]

/-- Exact initial-condition property of a PI-DOSnet block: if `flowN 0` fixes every vector, then
`pidosnetBlock flowN Lθ 0 u = u`. -/
theorem pidosnetBlock_zero {flowN : ℝ → X → X} (hflow : ∀ v, flowN 0 v = v)
    (Lθ : X →L[ℝ] X) (u : X) :
    pidosnetBlock flowN Lθ 0 u = u := by
  rw [pidosnetBlock_def, taylorLinearLayer_zero, ContinuousLinearMap.id_apply, hflow]

private lemma foldl_pidosnetBlock_zero_at_point {flowN : ℝ → X → X} {u₀ : X}
    (hflow₀ : flowN 0 u₀ = u₀) (layers : List (X →L[ℝ] X)) :
    layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ 0 v) u₀ = u₀ := by
  induction layers with
  | nil => rfl
  | cons Lθ rest ih =>
    rw [List.foldl_cons, pidosnetBlock_def, taylorLinearLayer_zero,
      ContinuousLinearMap.id_apply, hflow₀]
    exact ih

/-- Exact automatic initial-condition satisfaction of `pidosnetMap`: if `flowN 0` is the identity
on `X`, then `pidosnetMap flowN layers u₀ 0 = u₀` for every block list `layers` and initial
state `u₀` without an initial-condition penalty term. -/
theorem pidosnetMap_zero {flowN : ℝ → X → X} (hflow : ∀ v, flowN 0 v = v)
    (layers : List (X →L[ℝ] X)) (u₀ : X) :
    pidosnetMap flowN layers u₀ 0 = u₀ := by
  rw [pidosnetMap_def, zero_div]
  exact foldl_pidosnetBlock_zero_at_point (hflow u₀) layers

/-- Automatic-differentiation time derivative of a single PI-DOSnet block at `dt = 0`: if
`Function.uncurry flowN` has Fréchet derivative `(dt, w) ↦ dt • N u + w` at `(0, u)`, then
`dt ↦ pidosnetBlock flowN Lθ dt u` is differentiable at `0` with derivative `Lθ u + N u`. -/
theorem hasDerivAt_pidosnetBlock_zero {flowN : ℝ → X → X} {N : X → X}
    (Lθ : X →L[ℝ] X) {u : X}
    (hf : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u)) :
    HasDerivAt (fun dt : ℝ ↦ pidosnetBlock flowN Lθ dt u) (Lθ u + N u) 0 := by
  have hg : HasDerivAt (fun dt : ℝ ↦ (dt, taylorLinearLayer Lθ dt u)) (1, Lθ u) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_taylorLinearLayer_zero Lθ u)
  have hf' : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, taylorLinearLayer Lθ 0 u) := by
    simpa using hf
  have hcomp := hf'.comp_hasDerivAt 0 hg
  have hval : ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u) + ContinuousLinearMap.snd ℝ ℝ X)
      (1, Lθ u) = Lθ u + N u := by
    change (1 : ℝ) • N u + Lθ u = Lθ u + N u
    rw [one_smul, add_comm]
  rw [hval] at hcomp
  exact hcomp

private lemma hasDerivAt_pidosnetBlock_comp_zero {flowN : ℝ → X → X} {N : X → X} {u₀ : X}
    (hf : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u₀))
    (Lθ : X →L[ℝ] X) (c : ℝ) {g : ℝ → X} {V : X}
    (hg₀ : g 0 = u₀) (hg' : HasDerivAt g V 0) :
    HasDerivAt (fun t : ℝ ↦ pidosnetBlock flowN Lθ (c * t) (g t))
      (V + c • (Lθ u₀ + N u₀)) 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hLg : HasDerivAt (fun t : ℝ ↦ Lθ (g t)) (Lθ V) 0 :=
    Lθ.hasFDerivAt.comp_hasDerivAt 0 hg'
  have hLLg : HasDerivAt (fun t : ℝ ↦ Lθ (Lθ (g t))) (Lθ (Lθ V)) 0 :=
    Lθ.hasFDerivAt.comp_hasDerivAt 0 hLg
  have hlin : HasDerivAt (fun t : ℝ ↦ (c * t) • Lθ (g t)) (c • Lθ u₀) 0 := by
    have h := hc.smul hLg
    rw [mul_zero, zero_smul, zero_add, hg₀] at h
    exact h
  have hquad_s : HasDerivAt (fun t : ℝ ↦ (c * t) ^ 2 / 2) 0 0 := by
    have hpow := (hc.pow 2).div_const (2 : ℝ)
    simpa using hpow
  have hquad : HasDerivAt (fun t : ℝ ↦ ((c * t) ^ 2 / 2) • Lθ (Lθ (g t))) 0 0 := by
    have h := hquad_s.smul hLLg
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_smul, add_zero] at h
    exact h
  have htaylor : HasDerivAt (fun t : ℝ ↦ taylorLinearLayer Lθ (c * t) (g t))
      (V + c • Lθ u₀) 0 := by
    have h := (hg'.add hlin).add hquad
    rw [add_zero] at h
    exact h
  have hpair : HasDerivAt (fun t : ℝ ↦ (c * t, taylorLinearLayer Lθ (c * t) (g t)))
      (c, V + c • Lθ u₀) 0 := hc.prodMk htaylor
  have hf' : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (c * (0 : ℝ), taylorLinearLayer Lθ (c * 0) (g 0)) := by
    simpa [hg₀] using hf
  have hcomp := hf'.comp_hasDerivAt 0 hpair
  have hval : ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (c, V + c • Lθ u₀) = V + c • (Lθ u₀ + N u₀) := by
    change c • N u₀ + (V + c • Lθ u₀) = V + c • (Lθ u₀ + N u₀)
    rw [smul_add]
    abel_nf
  rw [hval] at hcomp
  exact hcomp

private lemma foldl_pidosnetBlock_val_and_hasDerivAt_zero {flowN : ℝ → X → X} {N : X → X}
    {u₀ : X} (hflow₀ : flowN 0 u₀ = u₀)
    (hf : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u₀))
    (c : ℝ) (layers : List (X →L[ℝ] X)) :
    layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ (c * 0) v) u₀ = u₀ ∧
      HasDerivAt
        (fun t : ℝ ↦ layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ (c * t) v) u₀)
        (c • (layers.map fun Lθ ↦ Lθ u₀ + N u₀).sum) 0 := by
  induction layers using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, smul_zero, true_and]
    exact hasDerivAt_const (0 : ℝ) u₀
  | append_singleton ls Lθ ih =>
    rcases ih with ⟨hval, hderiv⟩
    refine ⟨?_, ?_⟩
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hval, mul_zero,
        pidosnetBlock_def, taylorLinearLayer_zero, ContinuousLinearMap.id_apply, hflow₀]
    · rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, smul_add]
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
        hasDerivAt_pidosnetBlock_comp_zero hf Lθ c hval hderiv

/-- Automatic-differentiation time derivative of a general `K`-block `pidosnetMap` at `t = 0`:
if `flowN 0 u₀ = u₀` and `Function.uncurry flowN` has Fréchet derivative
`(dt, w) ↦ dt • N u₀ + w` at `(0, u₀)`, then `t ↦ pidosnetMap flowN layers u₀ t` has derivative
`(1 / layers.length) • ∑_{Lθ ∈ layers} (Lθ u₀ + N u₀)` at `t = 0`. -/
theorem hasDerivAt_pidosnetMap_zero {flowN : ℝ → X → X} {N : X → X}
    (layers : List (X →L[ℝ] X)) {u₀ : X} (hflow₀ : flowN 0 u₀ = u₀)
    (hf : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u₀)) :
    HasDerivAt (fun t : ℝ ↦ pidosnetMap flowN layers u₀ t)
      ((1 / (layers.length : ℝ)) • (layers.map fun Lθ ↦ Lθ u₀ + N u₀).sum) 0 := by
  have hfun : (fun t : ℝ ↦ pidosnetMap flowN layers u₀ t) =
      fun t : ℝ ↦
        layers.foldl (fun v Lθ ↦ pidosnetBlock flowN Lθ ((1 / (layers.length : ℝ)) * t) v) u₀ := by
    ext t
    simp [pidosnetMap_def, div_eq_inv_mul]
  rw [hfun]
  exact (foldl_pidosnetBlock_val_and_hasDerivAt_zero hflow₀ hf (1 / (layers.length : ℝ)) layers).2

/-- Automatic-differentiation consistency of a `K`-block `pidosnetMap` (`0 < K`) with identical
block operator `L`: when `flowN 0 = id` and `Function.uncurry flowN` has Fréchet derivative
`(dt, w) ↦ dt • N u₀ + w` at `(0, u₀)`, `t ↦ pidosnetMap flowN (List.replicate K L) u₀ t` has
exact time derivative `L u₀ + N u₀` at `t = 0`. -/
theorem hasDerivAt_pidosnetMap_replicate_zero {flowN : ℝ → X → X} {N : X → X}
    (L : X →L[ℝ] X) {K : ℕ} (hK : 0 < K) (u₀ : X) (hflow₀ : flowN 0 = id)
    (hf : HasFDerivAt (Function.uncurry flowN)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (N u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u₀)) :
    HasDerivAt (fun t : ℝ ↦ pidosnetMap flowN (List.replicate K L) u₀ t) (L u₀ + N u₀) 0 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hraw := hasDerivAt_pidosnetMap_zero (List.replicate K L) (congrFun hflow₀ u₀) hf
  convert hraw using 1
  rw [List.length_replicate, List.map_replicate, List.sum_replicate,
    ← Nat.cast_smul_eq_nsmul ℝ K (L u₀ + N u₀), smul_smul, one_div, inv_mul_cancel₀ hK_ne,
    one_smul]

/-- Joint Fréchet differentiability at `(0, u₀)` of the exponential linear-reaction flow
`flowN dt u = Real.exp (a * dt) • u` on any real normed space `X`. -/
theorem hasFDerivAt_expLinearReactionFlow (a : ℝ) (u₀ : X) :
    HasFDerivAt (Function.uncurry fun (dt : ℝ) (u : X) ↦ Real.exp (a * dt) • u)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (a • u₀) + ContinuousLinearMap.snd ℝ ℝ X)
      (0, u₀) := by
  have hlin : HasFDerivAt (fun p : ℝ × X ↦ a * p.1)
      (a • ContinuousLinearMap.fst ℝ ℝ X) (0, u₀) := by
    simpa using (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.const_mul a
  have h0 : HasDerivAt Real.exp 1 (a * (0, u₀).1) := by
    simpa using Real.hasDerivAt_exp 0
  have hexp_comp := h0.comp_hasFDerivAt (0, u₀) hlin
  rw [one_smul] at hexp_comp
  have hsnd : HasFDerivAt (fun p : ℝ × X ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ X) (0, u₀) :=
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  have hsmul := hexp_comp.smul hsnd
  have hderiv_eq : (Real.exp ∘ fun p : ℝ × X ↦ a * p.1) (0, u₀) • ContinuousLinearMap.snd ℝ ℝ X +
      (a • ContinuousLinearMap.fst ℝ ℝ X).smulRight u₀ =
      (ContinuousLinearMap.fst ℝ ℝ X).smulRight (a • u₀) + ContinuousLinearMap.snd ℝ ℝ X := by
    refine ContinuousLinearMap.ext fun ⟨dt, w⟩ ↦ ?_
    change Real.exp (a * 0) • w + (a * dt) • u₀ = dt • a • u₀ + w
    simp [smul_smul, mul_comm, add_comm]
  rw [hderiv_eq] at hsmul
  exact hsmul

/-- Concrete instantiation of `hasDerivAt_pidosnetMap_replicate_zero` for the exponential reaction
flow `flowN dt u = Real.exp (a * dt) • u` on any real normed space `X`. -/
theorem hasDerivAt_pidosnetMap_expLinearReactionFlow_zero
    (L : X →L[ℝ] X) (a : ℝ) {K : ℕ} (hK : 0 < K) (u₀ : X) :
    HasDerivAt
      (fun t : ℝ ↦ pidosnetMap (fun dt u ↦ Real.exp (a * dt) • u) (List.replicate K L) u₀ t)
      (L u₀ + a • u₀) 0 := by
  refine hasDerivAt_pidosnetMap_replicate_zero (N := fun u ↦ a • u) L hK u₀ ?_
    (hasFDerivAt_expLinearReactionFlow a u₀)
  ext u
  simp

end PIDOSnetArchitecture

section NonVacuityWitness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `K = 2` blocks, non-zero
coupled linear operator `L`, and reaction rate `a = 3`: `pidosnetMap` satisfies the exact initial
condition at `t = 0` and has non-zero automatic-differentiation time derivative `L u₀ + 3 • u₀`
at `t = 0`. -/
theorem exists_pidosnetMap_nonvacuous_euclidTwo :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u₀ : EuclideanSpace ℝ (Fin 2)),
      pidosnetMap (fun dt u ↦ Real.exp (3 * dt) • u) (List.replicate 2 L) u₀ 0 = u₀ ∧
      HasDerivAt
        (fun t : ℝ ↦ pidosnetMap (fun dt u ↦ Real.exp (3 * dt) • u) (List.replicate 2 L) u₀ t)
        (L u₀ + (3 : ℝ) • u₀) 0 ∧
      L u₀ + (3 : ℝ) • u₀ ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  refine ⟨L, u₀, ?_, ?_, ?_⟩
  · exact pidosnetMap_zero (fun v ↦ by simp) (List.replicate 2 L) u₀
  · exact hasDerivAt_pidosnetMap_expLinearReactionFlow_zero L 3 (by decide) u₀
  · intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero
    simp [L, u₀] at h0
    norm_num at h0

end NonVacuityWitness

section ComplexDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real block-operator representation `(ur, ui) ↦ (Lr ur - Li ui, Lr ui + Li ur)` of a complex
linear operator `Lr + i Li` acting on real and imaginary state pairs in `E × E`. -/
def complexPairLinearOp (Lr Li : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (Lr.comp (ContinuousLinearMap.fst ℝ E E) - Li.comp (ContinuousLinearMap.snd ℝ E E)).prod
    (Lr.comp (ContinuousLinearMap.snd ℝ E E) + Li.comp (ContinuousLinearMap.fst ℝ E E))

/-- Definitional unfolding of `complexPairLinearOp`. -/
lemma complexPairLinearOp_def (Lr Li : E →L[ℝ] E) :
    complexPairLinearOp Lr Li =
      (Lr.comp (ContinuousLinearMap.fst ℝ E E) - Li.comp (ContinuousLinearMap.snd ℝ E E)).prod
        (Lr.comp (ContinuousLinearMap.snd ℝ E E) + Li.comp (ContinuousLinearMap.fst ℝ E E)) := rfl

@[simp, grind =]
lemma complexPairLinearOp_apply (Lr Li : E →L[ℝ] E) (u : E × E) :
    complexPairLinearOp Lr Li u = (Lr u.1 - Li u.2, Lr u.2 + Li u.1) := rfl

/-- Real–imaginary two-channel second-order Taylor linear layer on `E × E` evaluating the real and
imaginary parts of `(I + dt (Lr + i Li) + (dt ^ 2 / 2) (Lr + i Li) ^ 2) (ur + i ui)` using purely
real continuous linear operators `Lr` and `Li`. -/
noncomputable def complexRealImagLayer (Lr Li : E →L[ℝ] E) (dt : ℝ) : (E × E) →L[ℝ] (E × E) :=
  taylorLinearLayer (complexPairLinearOp Lr Li) dt

/-- Definitional unfolding of `complexRealImagLayer`. -/
lemma complexRealImagLayer_def (Lr Li : E →L[ℝ] E) (dt : ℝ) :
    complexRealImagLayer Lr Li dt = taylorLinearLayer (complexPairLinearOp Lr Li) dt := rfl

@[simp, grind =]
lemma complexRealImagLayer_zero (Lr Li : E →L[ℝ] E) :
    complexRealImagLayer Lr Li 0 = ContinuousLinearMap.id ℝ (E × E) :=
  taylorLinearLayer_zero (complexPairLinearOp Lr Li)

@[simp, grind =]
lemma complexRealImagLayer_apply_fst (Lr Li : E →L[ℝ] E) (dt : ℝ) (u : E × E) :
    (complexRealImagLayer Lr Li dt u).1 =
      u.1 + dt • (Lr u.1 - Li u.2) +
        (dt ^ 2 / 2) • (Lr (Lr u.1 - Li u.2) - Li (Lr u.2 + Li u.1)) := rfl

@[simp, grind =]
lemma complexRealImagLayer_apply_snd (Lr Li : E →L[ℝ] E) (dt : ℝ) (u : E × E) :
    (complexRealImagLayer Lr Li dt u).2 =
      u.2 + dt • (Lr u.2 + Li u.1) +
        (dt ^ 2 / 2) • (Lr (Lr u.2 + Li u.1) + Li (Lr u.1 - Li u.2)) := rfl

/-- Fully expanded real and imaginary component formula of `complexRealImagLayer` without assuming
commutativity of `Lr` and `Li`. -/
theorem complexRealImagLayer_expanded_eq (Lr Li : E →L[ℝ] E) (dt : ℝ) (ur ui : E) :
    complexRealImagLayer Lr Li dt (ur, ui) =
      (ur + dt • (Lr ur - Li ui) +
          (dt ^ 2 / 2) • (Lr (Lr ur) - Li (Li ur) - Lr (Li ui) - Li (Lr ui)),
        ui + dt • (Lr ui + Li ur) +
          (dt ^ 2 / 2) • (Lr (Lr ui) - Li (Li ui) + Lr (Li ur) + Li (Lr ur))) := by
  ext
  · simp only [complexRealImagLayer_apply_fst, map_sub, map_add]
    abel_nf
  · simp only [complexRealImagLayer_apply_snd, map_sub, map_add]
    abel_nf

/-- Exact compatibility between `complexRealImagLayer` on `ℝ × ℝ` and `taylorLinearLayer` over `ℂ`
for every `ℂ`-linear operator `L : ℂ →L[ℂ] ℂ`, real step `dt : ℝ`, and `z : ℂ`. -/
theorem complexRealImagLayer_eq_taylorLinearLayer_complex
    (L : ℂ →L[ℂ] ℂ) (dt : ℝ) (z : ℂ) :
    complexRealImagLayer ((L 1).re • ContinuousLinearMap.id ℝ ℝ)
      ((L 1).im • ContinuousLinearMap.id ℝ ℝ) dt (z.re, z.im) =
      ((taylorLinearLayer L (dt : ℂ) z).re, (taylorLinearLayer L (dt : ℂ) z).im) := by
  set c : ℂ := L 1
  have hLz : ∀ w : ℂ, L w = w * c := fun w ↦ by
    simpa [c, Algebra.smul_def] using L.map_smul w (1 : ℂ)
  have hdt2 : (((dt : ℂ) ^ 2 / 2).re) = dt ^ 2 / 2 ∧ (((dt : ℂ) ^ 2 / 2).im) = 0 := by
    constructor <;> norm_cast
  have htaylor_c : taylorLinearLayer L (dt : ℂ) z =
      z + (dt : ℂ) • (z * c) + ((dt : ℂ) ^ 2 / 2) • (z * c * c) := by
    rw [taylorLinearLayer_apply, hLz z, hLz (z * c)]
  ext
  · simp only [complexRealImagLayer_apply_fst, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, htaylor_c,
      Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hdt2.1, hdt2.2]
    ring
  · simp only [complexRealImagLayer_apply_snd, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, htaylor_c,
      Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hdt2.1, hdt2.2]
    ring

end ComplexDecomposition

end Papers.arxiv_2606_22514
end
