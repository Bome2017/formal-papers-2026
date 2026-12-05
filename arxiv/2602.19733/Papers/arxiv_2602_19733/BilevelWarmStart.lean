module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2602_19733.FixedPointIFT

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2602_19733.ConvergenceBounds

/-!
# Bilevel Hypergradients, Inner Stopping Criteria, and Warm-Started Unrolling

Formalization of bilevel optimization objectives, inner fixed-point stopping rules, reverse-mode
vector-Jacobian sweeps, and warm-started bilevel outer iterations from `arXiv:2602.19733v1`
(*Understanding the Curse of Unrolling*), proved under standard Lean axioms.

## Source correspondence

- `prob:outer:min` (`main.tex:68-70`): `bilevelOuterObj`, `bilevelOuterObj_def`,
  `bilevelOuterObj_apply`, `contDiff_bilevelOuterObj`.
- `prob:bilevel` (`main.tex:515-521`): `bilevelReducedObj`, `bilevelReducedObj_def`,
  `bilevelReducedObj_apply`, `contDiff_bilevelReducedObj`, `gradient_bilevelReducedObj`.
- `sec:warm:start` (`main.tex:420-432`) and `sec:bilevel:app` (`main.tex:512-551`): warm-starting
  in sequences of parametric inner problems and bilevel optimization.
- `alg:bilevel` (`main.tex:524-551`):
  - Inner stopping criterion (`main.tex:532-537`): `fpiStepDiff_le`, `exists_fpiIter_stop`,
    `bilevelStopIter`, `bilevelStopIter_def`, `one_le_bilevelStopIter`,
    `fpiIter_sub_le_at_bilevelStopIter`, `bilevelStopIter_le_of_pow_le`,
    `bilevelStopIter_le_of_init_err`, `itrErr_bilevelStopIter_le`.
  - Reverse-mode hypergradient sweep (`main.tex:538-544`): `bilevelRevSweep`,
    `bilevelRevSweep_def`, `bilevelRevSweep_zero`, `bilevelRevSweep_snd_eq_adjoint_revJacPrm`,
    `bilevelRevSweep_eq_gradient_unrolled`, `inner_fwdJacLate_eq_adjoint_revJacPrm`,
    `norm_revJacPrm_le`, `norm_bilevelRevSweep_snd_le`, `bilevelRevSweepLiteral`,
    `bilevelRevSweepLiteral_def`, `bilevelRevSweepLiteral_zero`,
    `errata_alg1_literal_sweep_ne_gradient`.
  - Warm-started outer loop (`main.tex:530-549`): `bilevelWarmStartRun`,
    `bilevelWarmStartRun_zero`, `bilevelWarmStartRun_succ`,
    `norm_bilevelWarmStartRun_snd_sub_fixedPointMap_le`, `bilevelWarmStartRun_next_init_err_le`,
    `bilevelWarmStartRun_next_init_err_le_step`.

## Formalization notes

In the reverse-mode loop of `alg:bilevel` (`main.tex:540-543`), the pseudocode updates
`\bar x_K^{(k)}` and then references `\bar x_K^{(k)}` (rather than the pre-update adjoint
`\bar x_K^{(k+1)}` from the reverse recursion) on the right-hand side of both lines. Here
`bilevelRevSweep` follows the pre-update state adjoint convention at each step, and
`bilevelRevSweep_eq_gradient_unrolled` proves that it recovers the exact unrolled gradient
`∇(ℓ ∘ x^{(K)})(u)`. For comparison, `bilevelRevSweepLiteral` records the sequential post-update
reading, and `errata_alg1_literal_sweep_ne_gradient` shows on `X = U = ℝ` with
`A(x, u) = (1/2) x + u` and `ℓ(x) = x` that at `K = 1, u = 0` the pre-update sweep gives the
exact unrolled gradient `1` while the sequential post-update sweep gives `1/2 ≠ 1`.
-/

public section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2602_19733

section BilevelObjectives

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- General outer bilevel objective `u ↦ ℓ(x^*(u), u)` along `fixedPointMap A ρ hA`. -/
noncomputable def bilevelOuterObj (ell : X → U → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (u : U) : ℝ := ell (fixedPointMap A ρ hA u) u

/-- Function-level unfolding of `bilevelOuterObj`. -/
theorem bilevelOuterObj_def (ell : X → U → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) :
    bilevelOuterObj ell A ρ hA = fun u ↦ ell (fixedPointMap A ρ hA u) u := by rfl

/-- Pointwise evaluation of `bilevelOuterObj`. -/
@[simp] theorem bilevelOuterObj_apply (ell : X → U → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (u : U) :
    bilevelOuterObj ell A ρ hA u = ell (fixedPointMap A ρ hA u) u := by rfl

/-- Reduced outer bilevel objective `u ↦ ℓ(x^*(u))`. -/
noncomputable def bilevelReducedObj (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (u : U) : ℝ := ell (fixedPointMap A ρ hA u)

/-- Function-level unfolding of `bilevelReducedObj`. -/
theorem bilevelReducedObj_def (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) :
    bilevelReducedObj ell A ρ hA = fun u ↦ ell (fixedPointMap A ρ hA u) := by rfl

/-- Pointwise evaluation of `bilevelReducedObj`. -/
@[simp] theorem bilevelReducedObj_apply (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (u : U) :
    bilevelReducedObj ell A ρ hA u = ell (fixedPointMap A ρ hA u) := by rfl

section CompleteOuter

variable [CompleteSpace U]

/-- `C^1`-smoothness of the general outer bilevel objective `bilevelOuterObj`. -/
theorem contDiff_bilevelOuterObj {ell : X → U → ℝ} {A : X → U → X} {ρ : U → ℝ}
    (hell : ContDiff ℝ 1 (Function.uncurry ell)) (hA : IsC1Contraction A ρ) :
    ContDiff ℝ 1 (bilevelOuterObj ell A ρ hA) :=
  hell.comp ((contDiff_fixedPointMap hA).prodMk contDiff_id)

/-- `C^1`-smoothness of the reduced outer bilevel objective `bilevelReducedObj`. -/
theorem contDiff_bilevelReducedObj {ell : X → ℝ} {A : X → U → X} {ρ : U → ℝ}
    (hell : ContDiff ℝ 1 ell) (hA : IsC1Contraction A ρ) :
    ContDiff ℝ 1 (bilevelReducedObj ell A ρ hA) :=
  hell.comp (contDiff_fixedPointMap hA)

end CompleteOuter

end BilevelObjectives

section StoppingCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma fpiStepDiff_succ_le {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (m : ℕ) (u : U) :
    ‖fpiIter A x₀ (m + 1) u - fpiIter A x₀ m u‖ ≤ (ρ u) ^ m * ‖fpiIter A x₀ 1 u - x₀ u‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ‖fpiIter A x₀ (m + 2) u - fpiIter A x₀ (m + 1) u‖
        = ‖A (fpiIter A x₀ (m + 1) u) u - A (fpiIter A x₀ m u) u‖ := by
            rw [fpiIter_succ, fpiIter_succ]
      _ ≤ ρ u * ‖fpiIter A x₀ (m + 1) u - fpiIter A x₀ m u‖ :=
          hA.lipschitz u (fpiIter A x₀ (m + 1) u) (fpiIter A x₀ m u)
      _ ≤ ρ u * ((ρ u) ^ m * ‖fpiIter A x₀ 1 u - x₀ u‖) :=
          mul_le_mul_of_nonneg_left ih (hA.nonneg u)
      _ = (ρ u) ^ (m + 1) * ‖fpiIter A x₀ 1 u - x₀ u‖ := by ring

/-- Geometric decay of successive fixed-point step residuals for `1 ≤ k`. -/
theorem fpiStepDiff_le {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) {k : ℕ} (hk : 1 ≤ k) (u : U) :
    ‖fpiIter A x₀ k u - fpiIter A x₀ (k - 1) u‖ ≤ (ρ u) ^ (k - 1) * ‖fpiIter A x₀ 1 u - x₀ u‖ := by
  simpa only [Nat.sub_add_cancel hk] using fpiStepDiff_succ_le x₀ hA (k - 1) u

/-- Finite termination of the inner fixed-point loop for any positive tolerance `ε > 0`. -/
theorem exists_fpiIter_stop {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) {ε : ℝ} (hε : 0 < ε) (u : U) :
    ∃ k : ℕ, 1 ≤ k ∧ ‖fpiIter A x₀ k u - fpiIter A x₀ (k - 1) u‖ ≤ ε := by
  have hpow : Tendsto (fun m : ℕ ↦ (ρ u) ^ m * ‖fpiIter A x₀ 1 u - x₀ u‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hA.nonneg u) (hA.lt_one u)).mul_const
      ‖fpiIter A x₀ 1 u - x₀ u‖
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hpow).2 ε hε).exists
  exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m),
    by simpa only [Nat.add_sub_cancel] using (fpiStepDiff_succ_le x₀ hA m u).trans hm.le⟩

/-- First stopping iteration `K_r ≥ 1` at which `‖x^{(K_r)}(u) - x^{(K_r - 1)}(u)‖ ≤ ε`. -/
noncomputable def bilevelStopIter (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_fpiIter_stop x₀ hA hε u)

/-- Definitional unfolding of `bilevelStopIter`. -/
theorem bilevelStopIter_def (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) :
    bilevelStopIter A x₀ ρ hA ε hε u =
      @Nat.find _ (Classical.decPred _) (exists_fpiIter_stop x₀ hA hε u) := by rfl

/-- The inner stopping index `bilevelStopIter` always executes at least one fixed-point step. -/
theorem one_le_bilevelStopIter (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) :
    1 ≤ bilevelStopIter A x₀ ρ hA ε hε u := by
  rw [bilevelStopIter_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_fpiIter_stop x₀ hA hε u)).1

/-- At `k = bilevelStopIter`, the successive iterate residual is at most `ε`. -/
theorem fpiIter_sub_le_at_bilevelStopIter (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) :
    ‖fpiIter A x₀ (bilevelStopIter A x₀ ρ hA ε hε u) u -
        fpiIter A x₀ (bilevelStopIter A x₀ ρ hA ε hε u - 1) u‖ ≤ ε := by
  rw [bilevelStopIter_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_fpiIter_stop x₀ hA hε u)).2

/-- Upper bound on the stopping iteration `bilevelStopIter` from geometric residual decay. -/
theorem bilevelStopIter_le_of_pow_le (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) {K : ℕ} (hK : 1 ≤ K)
    (hpow : (ρ u) ^ (K - 1) * ‖fpiIter A x₀ 1 u - x₀ u‖ ≤ ε) :
    bilevelStopIter A x₀ ρ hA ε hε u ≤ K := by
  rw [bilevelStopIter_def]
  exact @Nat.find_le K _ (Classical.decPred _) (exists_fpiIter_stop x₀ hA hε u)
    ⟨hK, (fpiStepDiff_le x₀ hA hK u).trans hpow⟩

section CompleteState

variable [CompleteSpace X]

/-- Warm-start upper bound on `bilevelStopIter` in terms of the initial fixed-point error
`itrErr A x₀ ρ hA 0 u = ‖x₀ u - x^*(u)‖`. -/
theorem bilevelStopIter_le_of_init_err (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) {K : ℕ} (hK : 1 ≤ K)
    (herr : (ρ u) ^ (K - 1) * ((1 + ρ u) * itrErr A x₀ ρ hA 0 u) ≤ ε) :
    bilevelStopIter A x₀ ρ hA ε hε u ≤ K := by
  refine bilevelStopIter_le_of_pow_le A x₀ ρ hA ε hε u hK ?_
  have h1 : ‖fpiIter A x₀ 1 u - x₀ u‖ ≤ (1 + ρ u) * itrErr A x₀ ρ hA 0 u := by
    have htri : ‖fpiIter A x₀ 1 u - x₀ u‖ ≤ itrErr A x₀ ρ hA 1 u + itrErr A x₀ ρ hA 0 u := by
      rw [itrErr_def, itrErr_def, fpiIter_zero, norm_sub_rev (x₀ u) (fixedPointMap A ρ hA u)]
      simpa only [sub_add_sub_cancel] using norm_add_le
        (fpiIter A x₀ 1 u - fixedPointMap A ρ hA u) (fixedPointMap A ρ hA u - x₀ u)
    linarith [itrErr_succ_le x₀ hA 0 u]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (hA.nonneg u) (K - 1))).trans herr

/-- Banach a posteriori fixed-point accuracy at the stopping index `bilevelStopIter`. -/
theorem itrErr_bilevelStopIter_le (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (u : U) :
    itrErr A x₀ ρ hA (bilevelStopIter A x₀ ρ hA ε hε u) u ≤ ρ u / (1 - ρ u) * ε := by
  set K := bilevelStopIter A x₀ ρ hA ε hε u
  have hK1 : 1 ≤ K := one_le_bilevelStopIter A x₀ ρ hA ε hε u
  have hstep : itrErr A x₀ ρ hA K u ≤ ρ u * itrErr A x₀ ρ hA (K - 1) u := by
    simpa only [Nat.sub_add_cancel hK1] using itrErr_succ_le x₀ hA (K - 1) u
  have htri : itrErr A x₀ ρ hA (K - 1) u ≤
      ‖fpiIter A x₀ K u - fpiIter A x₀ (K - 1) u‖ + itrErr A x₀ ρ hA K u := by
    rw [itrErr_def, itrErr_def, norm_sub_rev (fpiIter A x₀ K u) (fpiIter A x₀ (K - 1) u)]
    simpa only [sub_add_sub_cancel] using norm_add_le (fpiIter A x₀ (K - 1) u - fpiIter A x₀ K u)
      (fpiIter A x₀ K u - fixedPointMap A ρ hA u)
  have hmul := hstep.trans (mul_le_mul_of_nonneg_left htri (hA.nonneg u))
  have hap : itrErr A x₀ ρ hA K u ≤
      ρ u / (1 - ρ u) * ‖fpiIter A x₀ K u - fpiIter A x₀ (K - 1) u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hA.one_sub_pos u)]; linarith
  exact hap.trans (mul_le_mul_of_nonneg_left
    (fpiIter_sub_le_at_bilevelStopIter A x₀ ρ hA ε hε u)
    (div_nonneg (hA.nonneg u) (hA.one_sub_pos u).le))

end CompleteState

end StoppingCriterion

section BilevelHypergradientAndWarmStart

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma hasGradientAt_comp_clm {φ : U → X} {T : U →L[ℝ] X} {ell : X → ℝ} {g : X} {u : U}
    (hφ : HasFDerivAt φ T u) (hell : HasGradientAt ell g (φ u)) :
    HasGradientAt (fun u' ↦ ell (φ u')) (T.adjoint g) u := by
  rw [hasGradientAt_iff_hasFDerivAt] at hell ⊢
  refine (hell.comp u hφ).congr_fderiv ?_
  ext du; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Exact hypergradient formula for the reduced bilevel objective:
`∇(ℓ ∘ x^*)(u) = (D x^*(u))^* (∇ ℓ(x^*(u)))`. -/
theorem gradient_bilevelReducedObj {ell : X → ℝ} {A : X → U → X} {ρ : U → ℝ}
    (hell : ContDiff ℝ 1 ell) (hA : IsC1Contraction A ρ) (u : U) :
    gradient (bilevelReducedObj ell A ρ hA) u =
      (fderiv ℝ (fixedPointMap A ρ hA) u).adjoint (gradient ell (fixedPointMap A ρ hA u)) := by
  have hx : HasFDerivAt (fixedPointMap A ρ hA) (fderiv ℝ (fixedPointMap A ρ hA) u) u := by
    rw [fderiv_fixedPointMap hA u]; exact (hasStrictFDerivAt_fixedPointMap hA u).hasFDerivAt
  exact (hasGradientAt_comp_clm hx
    (hell.contDiffAt.differentiableAt (by norm_num)).hasGradientAt).gradient

private noncomputable def bilevelRevSweepAux (A : X → U → X) (xInit : X) (K : ℕ) (u : U)
    (gOut : X) : ℕ → X × U :=
  Nat.rec (motive := fun _ ↦ X × U) (gOut, 0) fun m prev ↦
    let idx := K - (m + 1)
    ((iterJacobianX A (fun _ ↦ xInit) idx u).adjoint prev.1,
      prev.2 + (iterJacobianU A (fun _ ↦ xInit) idx u).adjoint prev.1)

/-- Reverse-mode vector-Jacobian sweep computing `(\bar x^{(0)}, \bar u^{(0)})` from `(gOut, 0)`
at `k = K` down to `k = 0` using the pre-update state adjoint in each parameter step. -/
noncomputable def bilevelRevSweep (A : X → U → X) (xInit : X) (K : ℕ) (u : U) (gOut : X) :
    X × U := bilevelRevSweepAux A xInit K u gOut K

/-- Definitional unfolding of `bilevelRevSweep`. -/
theorem bilevelRevSweep_def (A : X → U → X) (xInit : X) (K : ℕ) (u : U) (gOut : X) :
    bilevelRevSweep A xInit K u gOut =
      Nat.rec (motive := fun _ ↦ X × U) (gOut, 0)
        (fun m prev ↦
          let idx := K - (m + 1)
          ((iterJacobianX A (fun _ ↦ xInit) idx u).adjoint prev.1,
            prev.2 + (iterJacobianU A (fun _ ↦ xInit) idx u).adjoint prev.1))
        K := by rfl

/-- Base case `K = 0` of `bilevelRevSweep`. -/
@[simp] theorem bilevelRevSweep_zero (A : X → U → X) (xInit : X) (u : U) (gOut : X) :
    bilevelRevSweep A xInit 0 u gOut = (gOut, 0) := by rfl

private lemma bilevelRevSweepAux_succ (A : X → U → X) (xInit : X) (K : ℕ) (u : U) (gOut : X)
    (m : ℕ) :
    bilevelRevSweepAux A xInit K u gOut (m + 1) =
      let prev := bilevelRevSweepAux A xInit K u gOut m
      let idx := K - (m + 1)
      ((iterJacobianX A (fun _ ↦ xInit) idx u).adjoint prev.1,
        prev.2 + (iterJacobianU A (fun _ ↦ xInit) idx u).adjoint prev.1) := by rfl

private lemma bilevelRevSweepAux_eq_adjoint (A : X → U → X) (xInit : X) (K : ℕ) (u : U)
    (gOut : X) : ∀ {m : ℕ}, m ≤ K →
      (bilevelRevSweepAux A xInit K u gOut m).1 =
        (revJacVar A (fun _ ↦ xInit) K (K - m) u).adjoint gOut ∧
      (bilevelRevSweepAux A xInit K u gOut m).2 =
        (revJacPrm A (fun _ ↦ xInit) K (K - m) u).adjoint gOut
  | 0, _ => by simp [bilevelRevSweepAux, ContinuousLinearMap.adjoint_id]
  | m + 1, hm => by
      obtain ⟨ih1, ih2⟩ := bilevelRevSweepAux_eq_adjoint A xInit K u gOut (Nat.le_of_succ_le hm)
      have hidx_lt : K - (m + 1) < K := by omega
      have hidx_succ : K - (m + 1) + 1 = K - m := by omega
      refine ⟨?_, ?_⟩
      · rw [bilevelRevSweepAux_succ]
        dsimp only
        rw [ih1, revJacVar_step hidx_lt u, hidx_succ, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.comp_apply]
      · rw [bilevelRevSweepAux_succ]
        dsimp only
        rw [ih1, ih2, revJacPrm_step hidx_lt u, hidx_succ, map_add, add_apply,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

/-- The parameter output `(bilevelRevSweep A xInit K u gOut).2` equals the adjoint of
`revJacPrm A (fun _ ↦ xInit) K 0 u` applied to `gOut`. -/
theorem bilevelRevSweep_snd_eq_adjoint_revJacPrm (A : X → U → X) (xInit : X) (K : ℕ) (u : U)
    (gOut : X) : (bilevelRevSweep A xInit K u gOut).2 =
      (revJacPrm A (fun _ ↦ xInit) K 0 u).adjoint gOut := by
  dsimp only [bilevelRevSweep]
  simpa only [Nat.sub_self] using (bilevelRevSweepAux_eq_adjoint A xInit K u gOut le_rfl).2

omit [CompleteSpace X] [CompleteSpace U] in
private lemma hasFDerivAt_fpiIter_const {A : X → U → X}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (xInit : X) (k : ℕ) (u : U) :
    HasFDerivAt (fun u' ↦ fpiIter A (fun _ ↦ xInit) k u')
      (fwdJac A (fun _ ↦ xInit) (fun _ ↦ 0) k u) u := by
  induction k with
  | zero => simpa only [fpiIter_zero, fwdJac_zero] using hasFDerivAt_const xInit u
  | succ k ih =>
    have hstep := HasFDerivAt.comp (g := Function.uncurry A)
      (f := fun u' ↦ (fpiIter A (fun _ ↦ xInit) k u', u')) u
      (hasFDerivAt_uncurry_of_contDiff hA (fpiIter A (fun _ ↦ xInit) k u) u)
      (ih.prodMk (hasFDerivAt_id u))
    rw [show (fun u' ↦ fpiIter A (fun _ ↦ xInit) (k + 1) u') =
      (Function.uncurry A) ∘ fun u' ↦ (fpiIter A (fun _ ↦ xInit) k u', u') from by ext; simp]
    refine hstep.congr_fderiv ?_
    ext du; simp [fwdJac_succ, iterJacobianX_def, iterJacobianU_def]

omit [CompleteSpace X] [CompleteSpace U] in
private lemma revJacPrm_zero_eq_fwdJac_zero_init (A : X → U → X) (x₀ : U → X) (K : ℕ) (u : U) :
    revJacPrm A x₀ K 0 u = fwdJac A x₀ (fun _ ↦ 0) K u := by
  let Φ : ℕ → (U →L[ℝ] X) := fun k ↦
    (revJacVar A x₀ K k u).comp (fwdJac A x₀ (fun _ ↦ 0) k u) + revJacPrm A x₀ K k u
  have hinv : ∀ m : ℕ, m ≤ K → Φ (K - m) = Φ K := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk_lt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      have hstep : Φ (K - (m + 1)) = Φ (K - m) := by
        dsimp only [Φ]; rw [revJacVar_step hk_lt u, revJacPrm_step hk_lt u, hsucc, ← hsucc,
          fwdJac_succ]; ext du
        simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hsucc]; abel
      exact hstep.trans (ih (Nat.le_of_succ_le hm))
  simpa only [Nat.sub_self, Φ, fwdJac_zero, ContinuousLinearMap.comp_zero, zero_add,
    revJacVar_self, ContinuousLinearMap.id_comp, revJacPrm_self, add_zero] using hinv K le_rfl

/-- Reverse-mode VJP exactness: for `C^1` maps `A` and `ell`, `bilevelRevSweep` seeded with
`∇ ℓ(x^{(K)}(u))` outputs the exact gradient of the unrolled objective `u' ↦ ℓ(x^{(K)}(u'))`. -/
theorem bilevelRevSweep_eq_gradient_unrolled {A : X → U → X} {ell : X → ℝ}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (hell : ContDiff ℝ 1 ell)
    (xInit : X) (K : ℕ) (u : U) :
    (bilevelRevSweep A xInit K u (gradient ell (fpiIter A (fun _ ↦ xInit) K u))).2 =
      gradient (fun u' ↦ ell (fpiIter A (fun _ ↦ xInit) K u')) u := by
  rw [bilevelRevSweep_snd_eq_adjoint_revJacPrm, revJacPrm_zero_eq_fwdJac_zero_init]
  exact (hasGradientAt_comp_clm (hasFDerivAt_fpiIter_const hA xInit K u)
    (hell.contDiffAt.differentiableAt (by norm_num)).hasGradientAt).gradient.symm

/-- Inner-product duality between late-started forward-mode Jacobian-vector products and
truncated reverse-mode vector-Jacobian products:
`⟨w, \dot X_{T'}^{(K' - T')}(u) v⟩ =
  ⟨(\bar U_{K'}^{(T')}(u))^* w, v⟩ + ⟨(\bar X_{K'}^{(T')}(u))^* w, \dot X_0(u) v⟩`. -/
theorem inner_fwdJacLate_eq_adjoint_revJacPrm (A : X → U → X) (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {T' K' : ℕ} (hTK : T' ≤ K') (u : U) (v : U) (w : X) :
    ⟪w, fwdJacLate A x₀ Xdot₀ T' (K' - T') u v⟫_ℝ =
      ⟪(revJacPrm A x₀ K' T' u).adjoint w, v⟫_ℝ +
        ⟪(revJacVar A x₀ K' T' u).adjoint w, Xdot₀ u v⟫_ℝ := by
  rw [fwdJacLate_eq_revJacPrm_add_comp A x₀ Xdot₀ hTK u, add_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace X] [CompleteSpace U] in
private lemma norm_fwdJacLate_zero_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (T' m : ℕ) (u : U) :
    ‖fwdJacLate A x₀ (fun _ ↦ 0) T' m u‖ ≤ (∑ i ∈ Finset.range m, (ρ u) ^ i) * κ u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fwdJacLate_succ]
    have hB : ‖iterJacobianX A x₀ (m + T') u‖ ≤ ρ u := by
      rw [iterJacobianX_def]
      exact norm_partialFDerivX_le_of_isC1Contraction hA _ u
    have hC : ‖iterJacobianU A x₀ (m + T') u‖ ≤ κ u := by
      rw [iterJacobianU_def]
      exact hL.bound_u u _
    have hsum : ρ u * ((∑ i ∈ Finset.range m, (ρ u) ^ i) * κ u) + κ u =
        (∑ i ∈ Finset.range (m + 1), (ρ u) ^ i) * κ u := by
      rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.mul_sum]
      simp_rw [← mul_assoc, ← pow_succ']
    calc ‖(iterJacobianX A x₀ (m + T') u).comp (fwdJacLate A x₀ (fun _ ↦ 0) T' m u) +
            iterJacobianU A x₀ (m + T') u‖
        ≤ ‖(iterJacobianX A x₀ (m + T') u).comp (fwdJacLate A x₀ (fun _ ↦ 0) T' m u)‖ +
            ‖iterJacobianU A x₀ (m + T') u‖ := norm_add_le _ _
      _ ≤ ‖iterJacobianX A x₀ (m + T') u‖ * ‖fwdJacLate A x₀ (fun _ ↦ 0) T' m u‖ +
            ‖iterJacobianU A x₀ (m + T') u‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
      _ ≤ ρ u * ((∑ i ∈ Finset.range m, (ρ u) ^ i) * κ u) + κ u :=
          add_le_add (mul_le_mul hB ih (norm_nonneg _) (hA.nonneg u)) hC
      _ = (∑ i ∈ Finset.range (m + 1), (ρ u) ^ i) * κ u := hsum

private lemma geom_sum_mul_one_sub_le_one {r : ℝ} (hr0 : 0 ≤ r) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ i) * (1 - r) ≤ 1 := by
  have heq : (∑ i ∈ Finset.range m, r ^ i) * (1 - r) = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [heq]
  linarith [pow_nonneg hr0 m]

omit [CompleteSpace X] [CompleteSpace U] in
/-- Uniform operator-norm bound `‖\bar U_K^{(k)}(u)‖ ≤ κ(u) / (1 - ρ(u))` on the reverse-mode
parameter Jacobian for all `k ≤ K`. -/
theorem norm_revJacPrm_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    {k K : ℕ} (hk : k ≤ K) (u : U) :
    ‖revJacPrm A x₀ K k u‖ ≤ κ u / (1 - ρ u) := by
  rw [← fwdJacLate_eq_revJacPrm_of_zero A x₀ (Xdot₀ := fun _ ↦ 0) hk rfl]
  have hsum_le : ∑ i ∈ Finset.range (K - k), (ρ u) ^ i ≤ 1 / (1 - ρ u) :=
    (le_div_iff₀ (hA.one_sub_pos u)).mpr (geom_sum_mul_one_sub_le_one (hA.nonneg u) (K - k))
  calc ‖fwdJacLate A x₀ (fun _ ↦ 0) k (K - k) u‖
      ≤ (∑ i ∈ Finset.range (K - k), (ρ u) ^ i) * κ u :=
        norm_fwdJacLate_zero_le x₀ hA hL k (K - k) u
    _ ≤ (1 / (1 - ρ u)) * κ u :=
        mul_le_mul_of_nonneg_right hsum_le (hL.kappa_nonneg u)
    _ = κ u / (1 - ρ u) := one_div_mul_eq_div (1 - ρ u) (κ u)

/-- Operator-norm bound `‖(bilevelRevSweep A xInit K u gOut).2‖ ≤ (κ(u) / (1 - ρ(u))) * ‖gOut‖`
on the reverse-mode parameter sensitivity output. -/
theorem norm_bilevelRevSweep_snd_le {A : X → U → X} {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (xInit : X) (K : ℕ) (u : U) (gOut : X) :
    ‖(bilevelRevSweep A xInit K u gOut).2‖ ≤ (κ u / (1 - ρ u)) * ‖gOut‖ := by
  rw [bilevelRevSweep_snd_eq_adjoint_revJacPrm]
  have hadj : ‖(revJacPrm A (fun _ ↦ xInit) K 0 u).adjoint‖ ≤ κ u / (1 - ρ u) := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_revJacPrm_le (fun _ ↦ xInit) hA hL (Nat.zero_le K) u
  exact ((revJacPrm A (fun _ ↦ xInit) K 0 u).adjoint.le_opNorm gOut).trans
    (mul_le_mul_of_nonneg_right hadj (norm_nonneg gOut))

/-- Outer warm-started bilevel optimization loop tracking `(u^{(r)}, x_{\mathrm{init}}^{(r)})`. -/
noncomputable def bilevelWarmStartRun (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ) (x₀ : X) (u₀ : U) :
    ℕ → U × X
  | 0 => (u₀, x₀)
  | r + 1 =>
      let prev := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ r
      let Kr := bilevelStopIter A (fun _ ↦ prev.2) ρ hA ε hε prev.1
      let xFinal := fpiIter A (fun _ ↦ prev.2) Kr prev.1
      let dr := (bilevelRevSweep A prev.2 Kr prev.1 (gradient ell xFinal)).2
      (prev.1 - τ r • dr, xFinal)

/-- Initial state `(u₀, x₀)` of `bilevelWarmStartRun` at `r = 0`. -/
@[simp] theorem bilevelWarmStartRun_zero (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ) (x₀ : X) (u₀ : U) :
    bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ 0 = (u₀, x₀) := by rfl

/-- Outer-step unfolding of `bilevelWarmStartRun` at `r + 1`. -/
@[simp] theorem bilevelWarmStartRun_succ (ell : X → ℝ) (A : X → U → X) (ρ : U → ℝ)
    (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ) (x₀ : X) (u₀ : U) (r : ℕ) :
    bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ (r + 1) =
      let prev := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ r
      let Kr := bilevelStopIter A (fun _ ↦ prev.2) ρ hA ε hε prev.1
      let xFinal := fpiIter A (fun _ ↦ prev.2) Kr prev.1
      let dr := (bilevelRevSweep A prev.2 Kr prev.1 (gradient ell xFinal)).2
      (prev.1 - τ r • dr, xFinal) := by rfl

/-- Warm-start accuracy guarantee along `bilevelWarmStartRun`. -/
theorem norm_bilevelWarmStartRun_snd_sub_fixedPointMap_le (ell : X → ℝ) (A : X → U → X)
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ)
    (x₀ : X) (u₀ : U) (r : ℕ) :
    let prev := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ r
    ‖(bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ (r + 1)).2 - fixedPointMap A ρ hA prev.1‖ ≤
      ρ prev.1 / (1 - ρ prev.1) * ε := by
  intro prev
  simpa only [bilevelWarmStartRun_succ, itrErr_def] using
    itrErr_bilevelStopIter_le A (fun _ ↦ prev.2) ρ hA ε hε prev.1

/-- Next-outer-iterate initialization error bound along `bilevelWarmStartRun` combining the
inner stopping residual bound at step `r` with the Lipschitz shift of `x^*`. -/
theorem bilevelWarmStartRun_next_init_err_le (ell : X → ℝ) (A : X → U → X) (ρ Mx Mu κ : U → ℝ)
    {ρMax κMax : ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (hρMax : ρMax < 1) (hρ : ∀ u : U, ρ u ≤ ρMax) (hκ : ∀ u : U, κ u ≤ κMax)
    (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ) (x₀ : X) (u₀ : U) (r : ℕ) :
    let prev := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ r
    let next := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ (r + 1)
    ‖next.2 - fixedPointMap A ρ hA next.1‖ ≤
      ρ prev.1 / (1 - ρ prev.1) * ε + κMax / (1 - ρMax) * ‖next.1 - prev.1‖ := by
  intro prev next
  have hterm1 : ‖next.2 - fixedPointMap A ρ hA prev.1‖ ≤
      ρ prev.1 / (1 - ρ prev.1) * ε :=
    norm_bilevelWarmStartRun_snd_sub_fixedPointMap_le ell A ρ hA ε hε τ x₀ u₀ r
  have hratio : ∀ u : U, κ u / (1 - ρ u) ≤ κMax / (1 - ρMax) := fun u ↦
    div_le_div₀ ((hL.kappa_nonneg u).trans (hκ u)) (hκ u)
      (sub_pos.mpr hρMax) (sub_le_sub_left (hρ u) 1)
  have hcd := contDiff_fixedPointMap hA
  have hlip : ‖fixedPointMap A ρ hA prev.1 - fixedPointMap A ρ hA next.1‖ ≤
      κMax / (1 - ρMax) * ‖next.1 - prev.1‖ := by
    rw [norm_sub_rev next.1 prev.1]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hcd.contDiffAt.differentiableAt (by simp))
      (fun u _ ↦ (norm_fderiv_fixedPointMap_le hA hL u).trans (hratio u))
      convex_univ (Set.mem_univ next.1) (Set.mem_univ prev.1)
  have htri : ‖next.2 - fixedPointMap A ρ hA next.1‖ ≤
      ‖next.2 - fixedPointMap A ρ hA prev.1‖ +
        ‖fixedPointMap A ρ hA prev.1 - fixedPointMap A ρ hA next.1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (next.2 - fixedPointMap A ρ hA prev.1)
      (fixedPointMap A ρ hA prev.1 - fixedPointMap A ρ hA next.1)
  exact htri.trans (add_le_add hterm1 hlip)

/-- One-step initialization error recursion along `bilevelWarmStartRun` in terms of the inner
stopping tolerance `ε` and the outer gradient norm `‖∇ ℓ(x_{\mathrm{init}}^{(r+1)})‖`. -/
theorem bilevelWarmStartRun_next_init_err_le_step (ell : X → ℝ) (A : X → U → X)
    (ρ Mx Mu κ : U → ℝ) {ρMax κMax : ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (hρMax : ρMax < 1)
    (hρ : ∀ u : U, ρ u ≤ ρMax) (hκ : ∀ u : U, κ u ≤ κMax)
    (ε : ℝ) (hε : 0 < ε) (τ : ℕ → ℝ) (x₀ : X) (u₀ : U) (r : ℕ) :
    let prev := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ r
    let next := bilevelWarmStartRun ell A ρ hA ε hε τ x₀ u₀ (r + 1)
    ‖next.2 - fixedPointMap A ρ hA next.1‖ ≤
      ρ prev.1 / (1 - ρ prev.1) * ε +
        |τ r| * (κMax / (1 - ρMax)) ^ 2 * ‖gradient ell next.2‖ := by
  intro prev next
  set Kr := bilevelStopIter A (fun _ ↦ prev.2) ρ hA ε hε prev.1
  set dr := (bilevelRevSweep A prev.2 Kr prev.1 (gradient ell next.2)).2
  have hbase := bilevelWarmStartRun_next_init_err_le ell A ρ Mx Mu κ hA hL hρMax hρ hκ
    ε hε τ x₀ u₀ r
  have hratio : κ prev.1 / (1 - ρ prev.1) ≤ κMax / (1 - ρMax) :=
    div_le_div₀ ((hL.kappa_nonneg prev.1).trans (hκ prev.1)) (hκ prev.1)
      (sub_pos.mpr hρMax) (sub_le_sub_left (hρ prev.1) 1)
  have hκMax_nonneg : 0 ≤ κMax / (1 - ρMax) :=
    (div_nonneg (hL.kappa_nonneg prev.1) (hA.one_sub_pos prev.1).le).trans hratio
  have hdr : ‖dr‖ ≤ κMax / (1 - ρMax) * ‖gradient ell next.2‖ :=
    (norm_bilevelRevSweep_snd_le hA hL prev.2 Kr prev.1 (gradient ell next.2)).trans
      (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  have hstep : ‖next.1 - prev.1‖ ≤
      |τ r| * (κMax / (1 - ρMax) * ‖gradient ell next.2‖) := by
    have hdiff : next.1 - prev.1 = -(τ r • dr) := by
      dsimp only [next, bilevelWarmStartRun]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hdr (abs_nonneg (τ r))
  have hterm2 : κMax / (1 - ρMax) * ‖next.1 - prev.1‖ ≤
      |τ r| * (κMax / (1 - ρMax)) ^ 2 * ‖gradient ell next.2‖ := by
    calc κMax / (1 - ρMax) * ‖next.1 - prev.1‖
        ≤ κMax / (1 - ρMax) * (|τ r| * (κMax / (1 - ρMax) * ‖gradient ell next.2‖)) :=
          mul_le_mul_of_nonneg_left hstep hκMax_nonneg
      _ = |τ r| * (κMax / (1 - ρMax)) ^ 2 * ‖gradient ell next.2‖ := by ring
  exact hbase.trans (add_le_add le_rfl hterm2)

/-- Literal sequential reverse-mode sweep in which the parameter-adjoint update uses the
already-updated state adjoint `xBar'` rather than the pre-update state adjoint. -/
noncomputable def bilevelRevSweepLiteral (A : X → U → X) (xInit : X) (K : ℕ) (u : U) (gOut : X) :
    X × U :=
  Nat.rec (motive := fun _ ↦ X × U) (gOut, 0)
    (fun m prev ↦
      let idx := K - (m + 1)
      let xBar' := (iterJacobianX A (fun _ ↦ xInit) idx u).adjoint prev.1
      (xBar', prev.2 + (iterJacobianU A (fun _ ↦ xInit) idx u).adjoint xBar'))
    K

/-- Definitional unfolding of `bilevelRevSweepLiteral`. -/
theorem bilevelRevSweepLiteral_def (A : X → U → X) (xInit : X) (K : ℕ) (u : U) (gOut : X) :
    bilevelRevSweepLiteral A xInit K u gOut =
      Nat.rec (motive := fun _ ↦ X × U) (gOut, 0)
        (fun m prev ↦
          let idx := K - (m + 1)
          let xBar' := (iterJacobianX A (fun _ ↦ xInit) idx u).adjoint prev.1
          (xBar', prev.2 + (iterJacobianU A (fun _ ↦ xInit) idx u).adjoint xBar'))
        K := by rfl

/-- Base case `K = 0` of `bilevelRevSweepLiteral`. -/
@[simp] theorem bilevelRevSweepLiteral_zero (A : X → U → X) (xInit : X) (u : U) (gOut : X) :
    bilevelRevSweepLiteral A xInit 0 u gOut = (gOut, 0) := by rfl

/-- Counterexample on `X = U = ℝ` showing that while `A(x, u) = (1/2) x + u` and `ℓ(x) = x`
satisfy `IsC1Contraction`, `IsLipschitzDeriv`, and `ContDiff ℝ 1`, the corrected pre-update sweep
`bilevelRevSweep` equals the exact unrolled gradient `1` at `K = 1, u = 0`, whereas the literal
post-update sequential sweep `bilevelRevSweepLiteral` evaluates to `1/2 ≠ 1`. -/
theorem errata_alg1_literal_sweep_ne_gradient :
    let A : ℝ → ℝ → ℝ := fun x u ↦ (1 / 2 : ℝ) * x + u
    let ell : ℝ → ℝ := fun x ↦ x
    IsC1Contraction A (fun _ ↦ (1 / 2 : ℝ)) ∧
      IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧ ContDiff ℝ 1 ell ∧
      (bilevelRevSweep A 0 1 0 (gradient ell (fpiIter A (fun _ ↦ 0) 1 0))).2 =
        gradient (fun u' ↦ ell (fpiIter A (fun _ ↦ 0) 1 u')) 0 ∧
      (bilevelRevSweepLiteral A 0 1 0 (gradient ell (fpiIter A (fun _ ↦ 0) 1 0))).2 ≠
        gradient (fun u' ↦ ell (fpiIter A (fun _ ↦ 0) 1 u')) 0 := by
  intro A ell
  have hA_cd : ContDiff ℝ 1 (Function.uncurry A) :=
    (contDiff_const.mul contDiff_fst).add contDiff_snd
  have hA_contr : IsC1Contraction A (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [isC1Contraction_iff]
    refine ⟨hA_cd, fun u ↦ ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    rw [show A x u - A y u = (1 / 2 : ℝ) * (x - y) by dsimp only [A]; ring,
      norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hAx : ∀ x u : ℝ, partialFDerivX A x u = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    intro x u; rw [partialFDerivX_def]
    have hd : HasFDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) • x' + u)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
      ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).add_const u
    simpa only [smul_eq_mul] using hd.fderiv
  have hAu : ∀ x u : ℝ, partialFDerivU A x u = ContinuousLinearMap.id ℝ ℝ := fun x u ↦ by
    rw [partialFDerivU_def]; exact ((hasFDerivAt_id u).const_add ((1 / 2 : ℝ) * x)).fderiv
  have hA_lip : IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [isLipschitzDeriv_iff]
    refine fun _ ↦ ⟨le_rfl, le_rfl, zero_le_one, fun _ _ ↦ by simp [hAx],
      fun _ _ ↦ by simp [hAu], fun x ↦ by rw [hAu]; exact ContinuousLinearMap.norm_id_le⟩
  have hgrad_id : ∀ z : ℝ, gradient (fun t : ℝ ↦ t) z = 1 := fun z ↦
    ((hasDerivAt_id z).hasGradientAt').gradient
  have hunrolled : gradient (fun u' ↦ ell (fpiIter A (fun _ ↦ 0) 1 u')) 0 = 1 := by
    rw [show (fun u' : ℝ ↦ ell (fpiIter A (fun _ ↦ 0) 1 u')) = fun u' : ℝ ↦ u' from
      by ext u'; simp [A, ell], hgrad_id]
  have hlit : (bilevelRevSweepLiteral A 0 1 0 1).2 = (1 / 2 : ℝ) := by
    simp [bilevelRevSweepLiteral, iterJacobianX_def, iterJacobianU_def, hAx, hAu,
      ContinuousLinearMap.adjoint_id]
  refine ⟨hA_contr, hA_lip, contDiff_id,
    bilevelRevSweep_eq_gradient_unrolled hA_cd contDiff_id 0 1 0, ?_⟩
  rw [show gradient ell (fpiIter A (fun _ ↦ 0) 1 0) = 1 from hgrad_id _, hlit, hunrolled]
  norm_num

end BilevelHypergradientAndWarmStart

end Papers.arxiv_2602_19733
