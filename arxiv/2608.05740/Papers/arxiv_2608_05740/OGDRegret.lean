module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.OCOLowerBound
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2608_05740.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tight Regret Analysis for Projected Online Gradient Descent on Quantum States

Formalizes Algorithm 1 (`alg:ogd`), Section 3.2 (`prop:lipschitz_gradient_bound`,
`fact:ogdBounds`, `theorem:PGDRegret`), Theorem 2.1 (`thm:regretBoundviaOGD`), and the
single-qubit `Ω(L √T)` lower bound from Section 4 (Discussion) of Bansal and Liu,
*Online learning of quantum states under structure* (`arXiv:2608.05740`).

## Main definitions

* `Papers.arxiv_2608_05740.quantumGrad`: the round-`t` subgradient
  `∇_t = ℓ'_t(Re(tr(E_t ω))) • E_t`.
* `Papers.arxiv_2608_05740.quantumOGD`: Algorithm 1 (Projected Online Gradient Descent on
  `D(X)`), defined via `Cslib.MachineLearning.OnlineLearning.OCO.ogd`.

## Main results

* `Papers.arxiv_2608_05740.opNorm_fderiv_le_of_lipschitzOn` and
  `Papers.arxiv_2608_05740.opNorm_subgradient_le_of_lipschitzOn`
  (`prop:lipschitz_gradient_bound`): an `L`-Lipschitz function on an open subset of a normed
  vector space has dual-norm gradient / subgradient bounded by `L`.
* `Papers.arxiv_2608_05740.ogd_one_step_bound` (`fact:ogdBounds`): one-step OGD progress
  inequality via `Cslib.MachineLearning.OnlineLearning.OCO.ogd_two_mul_inner_le`.
* `Papers.arxiv_2608_05740.pgd_regret_bound` (`theorem:PGDRegret`): for convex `L`-Lipschitz
  losses and effects with `‖E_t‖_F ≤ B`, Projected OGD with `η = D / (L B √T)` achieves regret
  `≤ D L B √T` against every `U ∈ D(X)` (via `ogd_regret_le_fixed`), specializing to
  `√2 L B √T` (`pgd_regret_bound_diam_sqrt_two`) and `2 L B √T` (`pgd_regret_bound_diam_two`,
  `thm:regretBoundviaOGD`).
* `Papers.arxiv_2608_05740.single_qubit_ogd_regret_lower_bound` (Discussion): single-qubit
  rank-1 `Ω(L √T)` minimax regret lower bound via `exists_oco_regret_ge`.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib Cslib.Quantum Cslib.MachineLearning.OnlineLearning.OCO
open scoped Matrix.Norms.Frobenius ComplexOrder RealInnerProductSpace

section LipschitzGradientBound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Proposition `prop:lipschitz_gradient_bound` (generalized, Fréchet derivative form)**:
If `S ⊆ V` is open, `f : V → ℝ` is `L`-Lipschitz on `S` (`0 ≤ L`), and `f` has Fréchet
derivative `f' : V →L[ℝ] ℝ` at `X ∈ S`, then the dual (operator) norm satisfies `‖f'‖ ≤ L`.
Convexity is not required for Fréchet derivatives, generalizing the paper's statement. -/
theorem opNorm_fderiv_le_of_lipschitzOn {S : Set V} (hS : IsOpen S) {f : V → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ X ∈ S, ∀ Y ∈ S, |f X - f Y| ≤ L * ‖X - Y‖)
    {X : V} (hX : X ∈ S) {f' : V →L[ℝ] ℝ} (hf' : HasFDerivAt f f' X) :
    ‖f'‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound f' hL fun Z ↦ ?_
  by_cases hZ : Z = 0
  · subst hZ; simp
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hS X hX
  let φ : ℝ → ℝ := fun t ↦ f (X + t • Z)
  have hφderiv : HasDerivAt φ (f' Z) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ X + t • Z) Z (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • Z) ((1 : ℝ) • Z) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const Z
      rw [one_smul] at h1
      exact h1.const_add X
    have hf'0 : HasFDerivAt f f' (X + (0 : ℝ) • Z) := by simpa using hf'
    exact hf'0.comp_hasDerivAt (0 : ℝ) hline
  have htend : Filter.Tendsto (fun t : ℝ ↦ ‖slope φ 0 t‖) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ‖f' Z‖) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hφderiv).mono_left
      (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    exact (continuous_norm.tendsto (f' Z)).comp hslope
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖slope φ 0 t‖ ≤ L * ‖Z‖ := by
    have hmem : Set.Ioo (0 : ℝ) (ε / ‖Z‖) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (div_pos hεpos hZpos)
    refine Filter.mem_of_superset hmem fun t ht ↦ ?_
    have htpos : 0 < t := ht.1
    have hmemS : X + t • Z ∈ S := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos.le]
      exact (lt_div_iff₀ hZpos).mp ht.2
    have hbound := hLip (X + t • Z) hmemS X hX
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] at hbound
    change ‖slope φ 0 t‖ ≤ L * ‖Z‖
    rw [slope_def_field, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos htpos]
    dsimp only [φ]
    rw [zero_smul, add_zero, div_le_iff₀ htpos]
    linarith
  exact le_of_tendsto htend hev

/-- **Proposition `prop:lipschitz_gradient_bound` (subgradient form)**:
If `S ⊆ V` is open, `f : V → ℝ` is `L`-Lipschitz on `S` (`0 ≤ L`), and `g : V →L[ℝ] ℝ` is a
subgradient of `f` at `X ∈ S` (i.e., `f X + g (Y - X) ≤ f Y` for all `Y ∈ S`), then `‖g‖ ≤ L`. -/
theorem opNorm_subgradient_le_of_lipschitzOn {S : Set V} (hS : IsOpen S) {f : V → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ X ∈ S, ∀ Y ∈ S, |f X - f Y| ≤ L * ‖X - Y‖)
    {X : V} (hX : X ∈ S) {g : V →L[ℝ] ℝ} (hg : ∀ Y ∈ S, f X + g (Y - X) ≤ f Y) :
    ‖g‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound g hL fun Z ↦ ?_
  by_cases hZ : Z = 0
  · subst hZ; simp
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hS X hX
  set α : ℝ := ε / 2 with hαdef
  have hαpos : 0 < α := half_pos hεpos
  set W : V := (α / ‖Z‖) • Z
  have hWnorm : ‖W‖ = α := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hαpos hZpos).le, div_mul_cancel₀ _ hZpos.ne']
  have hplusS : X + W ∈ S := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hWnorm, hαdef]
    linarith
  have hminusS : X - W ∈ S := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hWnorm, hαdef]
    linarith
  have h1 : g W ≤ L * α := by
    have hsub := hg (X + W) hplusS
    rw [add_sub_cancel_left] at hsub
    have hlip := hLip (X + W) hplusS X hX
    rw [add_sub_cancel_left, hWnorm] at hlip
    linarith [(abs_le.mp hlip).2]
  have h2 : -g W ≤ L * α := by
    have hsub := hg (X - W) hminusS
    rw [sub_sub_cancel_left, map_neg] at hsub
    have hlip := hLip (X - W) hminusS X hX
    rw [sub_sub_cancel_left, norm_neg, hWnorm] at hlip
    linarith [(abs_le.mp hlip).2]
  have hWabs : |g W| ≤ L * α := abs_le.mpr ⟨by linarith, h1⟩
  have hscale : |g W| = (α / ‖Z‖) * |g Z| := by
    rw [show W = (α / ‖Z‖) • Z from rfl, map_smul, smul_eq_mul, abs_mul,
      abs_of_pos (div_pos hαpos hZpos)]
  rw [hscale] at hWabs
  rw [Real.norm_eq_abs]
  have hmul : α * |g Z| ≤ α * (L * ‖Z‖) := by
    have := mul_le_mul_of_nonneg_right hWabs hZpos.le
    rw [mul_comm (α / ‖Z‖) |g Z|, mul_assoc, div_mul_cancel₀ _ hZpos.ne'] at this
    linarith
  exact le_of_mul_le_mul_left hmul hαpos

end LipschitzGradientBound

section QuantumOGD

variable {ι : Type*} [Fintype ι]

/-- Round-`t` subgradient `∇_t = ℓ'_t(Re(tr(E_t ω))) • E_t` in Algorithm 1 (`alg:ogd`). -/
noncomputable def quantumGrad (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ) (t : ℕ)
    (ω : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (ℓ' t (E t * ω).trace.re : ℝ) • E t

/-- The subgradient lifted to `FrobMatrix ι`. -/
noncomputable def frobQuantumGrad (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ) (t : ℕ)
    (ω : FrobMatrix ι) : FrobMatrix ι :=
  ⟨quantumGrad E ℓ' t ω.val⟩

/-- Algorithm 1 (`alg:ogd`): Projected Online Gradient Descent on `D(X)` starting from the
maximally mixed state `ω_0 = 1 / |ι|` with constant step size `η`. -/
noncomputable def quantumOGD [DecidableEq ι] (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ)
    (η : ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  (ogd (metricProjection (frobDensitySet ι)) (fun _ ↦ η) (frobQuantumGrad E ℓ')
    ⟨maximallyMixed ι⟩ t).val

/-- Base step of Algorithm 1: `ω_0 = 1 / |ι|`. -/
@[simp] theorem quantumOGD_zero [DecidableEq ι] (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ) (η : ℝ) :
    quantumOGD E ℓ' η 0 = maximallyMixed ι := by
  rw [quantumOGD, ogd_zero]

/-- Update rule of Algorithm 1 (`eq:pogd:projection`):
`ω_{t+1} = Π_{D(X)}(ω_t - η ∇_t)`. -/
theorem quantumOGD_succ [DecidableEq ι] (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ) (η : ℝ) (t : ℕ) :
    quantumOGD E ℓ' η (t + 1) =
      stateProj ι (quantumOGD E ℓ' η t - η • quantumGrad E ℓ' t (quantumOGD E ℓ' η t)) := by
  rw [quantumOGD, ogd_succ]
  exact val_metricProjection_frobDensitySet _

/-- Every iterate of Algorithm 1 is a valid density matrix. -/
theorem quantumOGD_isDensityMatrix [DecidableEq ι] [Nonempty ι] (E : ℕ → Matrix ι ι ℂ)
    (ℓ' : ℕ → ℝ → ℝ) (η : ℝ) (t : ℕ) :
    IsDensityMatrix (quantumOGD E ℓ' η t) :=
  ogd_mem isPythagoreanProjection_frobStateProj isDensityMatrix_maximallyMixed t

/-- `quantumGrad E ℓ' t ω` is Hermitian whenever `E t` is Hermitian. -/
theorem isHermitian_quantumGrad {E : ℕ → Matrix ι ι ℂ} {ℓ' : ℕ → ℝ → ℝ} {t : ℕ}
    (hE : (E t).IsHermitian) (ω : Matrix ι ι ℂ) :
    (quantumGrad E ℓ' t ω).IsHermitian := by
  rw [quantumGrad, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hE.eq]

/-- Frobenius norm of `quantumGrad E ℓ' t ω`: `‖∇_t‖_F = |ℓ'_t(Re(tr(E_t ω)))| · ‖E_t‖_F`. -/
theorem norm_quantumGrad (E : ℕ → Matrix ι ι ℂ) (ℓ' : ℕ → ℝ → ℝ) (t : ℕ) (ω : Matrix ι ι ℂ) :
    ‖quantumGrad E ℓ' t ω‖ = |ℓ' t (E t * ω).trace.re| * ‖E t‖ := by
  rw [quantumGrad, norm_smul, Real.norm_eq_abs]

/-- **Claim `fact:ogdBounds`**: For any round `t`, Hermitian measurement operator `E_t`,
subderivative `ℓ'_t` of `ℓ_t` at `Re(tr(E_t ω_t))`, step size `η > 0`, and comparator state
`U ∈ D(X)`:
`η (ℓ_t(Re(tr(E_t ω_t))) - ℓ_t(Re(tr(E_t U)))) ≤ η Re(tr(∇_t (ω_t - U)))` and
`η Re(tr(∇_t (ω_t - U))) ≤ (1/2) ‖ω_t - U‖_F^2 - (1/2) ‖ω_{t+1} - U‖_F^2 + (η^2 / 2) ‖∇_t‖_F^2`. -/
theorem ogd_one_step_bound [DecidableEq ι] [Nonempty ι]
    {E : ℕ → Matrix ι ι ℂ} {ℓ : ℕ → ℝ → ℝ} {ℓ' : ℕ → ℝ → ℝ} {η : ℝ} (hη : 0 < η) (t : ℕ)
    (hE : (E t).IsHermitian)
    (hsub : IsSubderiv (ℓ t) ((E t * quantumOGD E ℓ' η t).trace.re)
      (ℓ' t (E t * quantumOGD E ℓ' η t).trace.re))
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    let ω := quantumOGD E ℓ' η
    let grad := quantumGrad E ℓ' t (ω t)
    η * (ℓ t (E t * ω t).trace.re - ℓ t (E t * U).trace.re) ≤
        η * (grad * (ω t - U)).trace.re ∧
      η * (grad * (ω t - U)).trace.re ≤
        (1 / 2 : ℝ) * ‖ω t - U‖ ^ 2 - (1 / 2 : ℝ) * ‖ω (t + 1) - U‖ ^ 2 +
          η ^ 2 / 2 * ‖grad‖ ^ 2 := by
  intro ω grad
  have hinner_eq : (grad * (ω t - U)).trace.re =
      ℓ' t (E t * ω t).trace.re * ((E t * ω t).trace.re - (E t * U).trace.re) := by
    simp only [grad, quantumGrad, Matrix.smul_mul, Matrix.mul_sub, Matrix.trace_smul,
      Matrix.trace_sub, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    ring
  constructor
  · have hstep := hsub.le (E t * U).trace.re
    rw [hinner_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  · have hoco := ogd_two_mul_inner_le
      (x₀ := (⟨maximallyMixed ι⟩ : FrobMatrix ι)) (grad := frobQuantumGrad E ℓ')
      (η := fun _ ↦ η) isPythagoreanProjection_frobStateProj (u := ⟨U⟩) hU t hη
    have hgrad_inner : ⟪frobQuantumGrad E ℓ' t
        (ogd (metricProjection (frobDensitySet ι)) (fun _ ↦ η) (frobQuantumGrad E ℓ')
          ⟨maximallyMixed ι⟩ t),
        ogd (metricProjection (frobDensitySet ι)) (fun _ ↦ η) (frobQuantumGrad E ℓ')
          ⟨maximallyMixed ι⟩ t - ⟨U⟩⟫ = (grad * (ω t - U)).trace.re := by
      change ((grad)ᴴ * (ω t - U)).trace.re = _
      rw [(isHermitian_quantumGrad hE (ω t)).eq]
    rw [hgrad_inner] at hoco
    change 2 * (grad * (ω t - U)).trace.re ≤
      (‖ω t - U‖ ^ 2 - ‖ω (t + 1) - U‖ ^ 2) / η + η * ‖grad‖ ^ 2 at hoco
    have hmul := mul_le_mul_of_nonneg_left hoco (show (0 : ℝ) ≤ η / 2 by positivity)
    have hrhs : η / 2 * ((‖ω t - U‖ ^ 2 - ‖ω (t + 1) - U‖ ^ 2) / η + η * ‖grad‖ ^ 2) =
        (1 / 2 : ℝ) * ‖ω t - U‖ ^ 2 - (1 / 2 : ℝ) * ‖ω (t + 1) - U‖ ^ 2 +
          η ^ 2 / 2 * ‖grad‖ ^ 2 := by
      field_simp [hη.ne']
    linarith

/-- **Theorem `theorem:PGDRegret` (general diameter `D`)**:
Suppose each round loss is `ℓ_t(Re(tr(E_t ω)))` where `ℓ_t : ℝ → ℝ` is `L`-Lipschitz (`L > 0`)
with subderivative oracle `ℓ'_t`, each `E_t` is Hermitian with `‖E_t‖_F ≤ B` (`B > 0`), and `D > 0`
bounds the Frobenius diameter of `D(X)`. Then for any horizon `T > 0`, Projected OGD with step
size `η = D / (L * B * √T)` satisfies
`∑_{t < T} (ℓ_t(Re(tr(E_t ω_t))) - ℓ_t(Re(tr(E_t U)))) ≤ D * L * B * √T`
against every fixed quantum state `U ∈ D(X)`. -/
theorem pgd_regret_bound [DecidableEq ι] [Nonempty ι]
    {E : ℕ → Matrix ι ι ℂ} {ℓ : ℕ → ℝ → ℝ} {ℓ' : ℕ → ℝ → ℝ}
    {D L B : ℝ} (hD0 : 0 < D) (hL0 : 0 < L) (hB0 : 0 < B)
    (hD : ∀ ρ ∈ densityMatrixSet ι, ∀ σ ∈ densityMatrixSet ι, ‖ρ - σ‖ ≤ D)
    (hE_herm : ∀ t, (E t).IsHermitian)
    (hE_norm : ∀ t, ‖E t‖ ≤ B)
    (hLip : ∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|)
    (hsub : ∀ t, ∀ x : ℝ, IsSubderiv (ℓ t) x (ℓ' t x))
    {T : ℕ} (hT : 0 < T) {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    let η := D / (L * B * Real.sqrt (T : ℝ))
    ∑ t ∈ Finset.range T,
        (ℓ t (E t * quantumOGD E ℓ' η t).trace.re - ℓ t (E t * U).trace.re) ≤
      D * L * B * Real.sqrt (T : ℝ) := by
  intro η
  let f : ℕ → FrobMatrix ι → ℝ := fun t ω ↦ ℓ t (E t * ω.val).trace.re
  have hG0 : 0 < L * B := mul_pos hL0 hB0
  have hDfrob : ∀ x ∈ frobDensitySet ι, ∀ y ∈ frobDensitySet ι, ‖x - y‖ ≤ D :=
    fun x hx y hy ↦ hD x.val hx y.val hy
  have hG : ∀ t, ∀ x ∈ frobDensitySet ι, ‖frobQuantumGrad E ℓ' t x‖ ≤ L * B := fun t x _ ↦ by
    change ‖quantumGrad E ℓ' t x.val‖ ≤ L * B
    rw [norm_quantumGrad]
    have hsub_le : |ℓ' t (E t * x.val).trace.re| ≤ L :=
      abs_le_of_isSubderiv_of_lipschitz (hLip t) (hsub t _)
    exact mul_le_mul hsub_le (hE_norm t) (norm_nonneg _) hL0.le
  have hsub_frob : ∀ t, ∀ x ∈ frobDensitySet ι, ∀ y ∈ frobDensitySet ι,
      f t x + ⟪frobQuantumGrad E ℓ' t x, y - x⟫ ≤ f t y := fun t x _ y _ ↦ by
    have hinner : ⟪frobQuantumGrad E ℓ' t x, y - x⟫ =
        ℓ' t (E t * x.val).trace.re * ((E t * y.val).trace.re - (E t * x.val).trace.re) := by
      change ((quantumGrad E ℓ' t x.val)ᴴ * (y.val - x.val)).trace.re = _
      rw [(isHermitian_quantumGrad (hE_herm t) x.val).eq]
      simp only [quantumGrad, Matrix.smul_mul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re]
      ring
    rw [hinner]
    exact (hsub t (E t * x.val).trace.re).le (E t * y.val).trace.re
  have hreg := ogd_regret_le_fixed (f := f) (K := frobDensitySet ι)
    (proj := metricProjection (frobDensitySet ι)) (grad := frobQuantumGrad E ℓ')
    (x₀ := ⟨maximallyMixed ι⟩) isPythagoreanProjection_frobStateProj
    isDensityMatrix_maximallyMixed hD0 hG0 hDfrob hG hsub_frob (u := ⟨U⟩) hU hT
  have hstep_eq : D / (L * B * Real.sqrt (T : ℝ)) = η := rfl
  have hrhs_eq : L * B * D * Real.sqrt (T : ℝ) = D * L * B * Real.sqrt (T : ℝ) := by ring
  simpa only [f, quantumOGD, hrhs_eq] using hreg

/-- Sharp diameter specialization (`D = √2`) of Theorem `theorem:PGDRegret`:
`R_T(U) ≤ √2 * L * B * √T`. -/
theorem pgd_regret_bound_diam_sqrt_two [DecidableEq ι] [Nonempty ι]
    {E : ℕ → Matrix ι ι ℂ} {ℓ : ℕ → ℝ → ℝ} {ℓ' : ℕ → ℝ → ℝ}
    {L B : ℝ} (hL0 : 0 < L) (hB0 : 0 < B)
    (hE_herm : ∀ t, (E t).IsHermitian)
    (hE_norm : ∀ t, ‖E t‖ ≤ B)
    (hLip : ∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|)
    (hsub : ∀ t, ∀ x : ℝ, IsSubderiv (ℓ t) x (ℓ' t x))
    {T : ℕ} (hT : 0 < T) {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    let η := Real.sqrt 2 / (L * B * Real.sqrt (T : ℝ))
    ∑ t ∈ Finset.range T,
        (ℓ t (E t * quantumOGD E ℓ' η t).trace.re - ℓ t (E t * U).trace.re) ≤
      Real.sqrt 2 * L * B * Real.sqrt (T : ℝ) :=
  pgd_regret_bound (Real.sqrt_pos.mpr (by norm_num)) hL0 hB0
    (fun _ hρ _ hσ ↦ frobenius_norm_sub_le_sqrt_two hρ hσ)
    hE_herm hE_norm hLip hsub hT hU

/-- **Theorem `theorem:PGDRegret` (simplified `D = 2` form, line 472) and Theorem 2.1
(`thm:regretBoundviaOGD`)**: Since `D(X)` has Frobenius diameter at most `2`, Projected OGD
achieves regret `≤ 2 * L * B * √T` against every fixed quantum state `U ∈ D(X)`. -/
theorem pgd_regret_bound_diam_two [DecidableEq ι] [Nonempty ι]
    {E : ℕ → Matrix ι ι ℂ} {ℓ : ℕ → ℝ → ℝ} {ℓ' : ℕ → ℝ → ℝ}
    {L B : ℝ} (hL0 : 0 < L) (hB0 : 0 < B)
    (hE_herm : ∀ t, (E t).IsHermitian)
    (hE_norm : ∀ t, ‖E t‖ ≤ B)
    (hLip : ∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|)
    (hsub : ∀ t, ∀ x : ℝ, IsSubderiv (ℓ t) x (ℓ' t x))
    {T : ℕ} (hT : 0 < T) {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    let η := 2 / (L * B * Real.sqrt (T : ℝ))
    ∑ t ∈ Finset.range T,
        (ℓ t (E t * quantumOGD E ℓ' η t).trace.re - ℓ t (E t * U).trace.re) ≤
      2 * L * B * Real.sqrt (T : ℝ) :=
  pgd_regret_bound (by norm_num) hL0 hB0
    (fun _ hρ _ hσ ↦ frobenius_norm_sub_le_two hρ hσ)
    hE_herm hE_norm hLip hsub hT hU

/-- Strictly causal Projected OGD online learner: at round `t`, outputs a quantum state
`ω_t ∈ D(X)` depending solely on past rounds `(E_0, ℓ_0), …, (E_{t-1}, ℓ_{t-1})`. -/
noncomputable def causalOGD [DecidableEq ι] (η : ℝ) :
    (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ
  | 0, _ => maximallyMixed ι
  | t + 1, hist =>
      let prev := causalOGD η t fun s ↦ hist s.castSucc
      let Et := (hist (Fin.last t)).1
      let ℓt := (hist (Fin.last t)).2
      stateProj ι (prev - η • (canonSubderiv ℓt (Et * prev).trace.re • Et))

/-- Every output of `causalOGD` is a valid density matrix. -/
theorem causalOGD_isDensityMatrix [DecidableEq ι] [Nonempty ι] (η : ℝ) :
    ∀ (t : ℕ) (hist : Fin t → Matrix ι ι ℂ × (ℝ → ℝ)), IsDensityMatrix (causalOGD η t hist)
  | 0, _ => isDensityMatrix_maximallyMixed
  | _ + 1, _ => stateProj_mem _

/-- On any measurement/loss stream `(E, ℓ)`, `causalOGD` coincides with `quantumOGD` using the
canonical subderivative selector `canonSubderiv`. -/
theorem causalOGD_eq_quantumOGD [DecidableEq ι] (η : ℝ)
    (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ) (t : ℕ) :
    causalOGD η t (fun s : Fin t ↦ (E s.1, ℓ s.1)) =
      quantumOGD E (fun s ↦ canonSubderiv (ℓ s)) η t := by
  induction t with
  | zero => simp [causalOGD]
  | succ t ih =>
    simp only [causalOGD, Fin.val_castSucc, Fin.val_last, ih, quantumOGD_succ, quantumGrad]

/-- Unconditional manifestly causal form of Theorem `theorem:PGDRegret` covering all nonnegative
`L, B ≥ 0` and all horizons `T : ℕ` (including degenerate `L = 0`, `B = 0`, or `T = 0`): there
exists a strictly causal online learner `A` (whose round-`t` density matrix depends only on
`(E_0, ℓ_0), …, (E_{t-1}, ℓ_{t-1})`) achieving regret `≤ √2 * L * B * √T` uniformly over all
Hermitian measurement streams with `‖E_t‖_F ≤ B`, all convex `L`-Lipschitz losses, and all
fixed comparator states `U ∈ D(X)`. -/
theorem exists_pgd_regret_bound [DecidableEq ι] [Nonempty ι]
    {L B : ℝ} (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, (E t).IsHermitian) →
        (∀ t, ‖E t‖ ≤ B) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * B * Real.sqrt (T : ℝ) := by
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  by_cases hL : L = 0
  · subst hL
    refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun E ℓ _ _ _ hLip U _ ↦ ?_⟩
    have hzero : ∀ t ∈ Finset.range T,
        ℓ t (E t * maximallyMixed ι).trace.re - ℓ t (E t * U).trace.re = 0 := fun t _ ↦ by
      have h := hLip t (E t * maximallyMixed ι).trace.re (E t * U).trace.re
      rw [zero_mul] at h
      exact abs_nonpos_iff.mp h
    rw [Finset.sum_eq_zero hzero]
    simp
  by_cases hB : B = 0
  · subst hB
    refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun E ℓ _ hE_norm _ _ U _ ↦ ?_⟩
    have hzero : ∀ t ∈ Finset.range T,
        ℓ t (E t * maximallyMixed ι).trace.re - ℓ t (E t * U).trace.re = 0 := fun t _ ↦ by
      have hEt : E t = 0 := norm_le_zero_iff.mp (hE_norm t)
      simp [hEt]
    rw [Finset.sum_eq_zero hzero]
    simp
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  let η := Real.sqrt 2 / (L * B * Real.sqrt (T : ℝ))
  refine ⟨causalOGD η, causalOGD_isDensityMatrix η,
    fun E ℓ hE_herm hE_norm hconv hLip U hU ↦ ?_⟩
  have hEq : ∑ t ∈ Finset.range T,
      (ℓ t (E t * causalOGD η t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
        ℓ t (E t * U).trace.re) =
      ∑ t ∈ Finset.range T,
        (ℓ t (E t * quantumOGD E (fun s ↦ canonSubderiv (ℓ s)) η t).trace.re -
          ℓ t (E t * U).trace.re) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [causalOGD_eq_quantumOGD]
  rw [hEq]
  exact pgd_regret_bound_diam_sqrt_two hLpos hBpos hE_herm hE_norm hLip
    (fun t x ↦ isSubderiv_canonSubderiv (hconv t) x) hT hU

/-- Exact `sInf` regret form (matching Eq. (1), `eq:regretStateLearning`, line 215) of Theorem
`theorem:PGDRegret`: the cumulative loss of Projected OGD minus the infimum over all
`U ∈ D(X)` is at most `D * L * B * √T`. -/
theorem pgd_regret_sInf_bound [DecidableEq ι] [Nonempty ι]
    {E : ℕ → Matrix ι ι ℂ} {ℓ : ℕ → ℝ → ℝ} {ℓ' : ℕ → ℝ → ℝ}
    {D L B : ℝ} (hD0 : 0 < D) (hL0 : 0 < L) (hB0 : 0 < B)
    (hD : ∀ ρ ∈ densityMatrixSet ι, ∀ σ ∈ densityMatrixSet ι, ‖ρ - σ‖ ≤ D)
    (hE_herm : ∀ t, (E t).IsHermitian)
    (hE_norm : ∀ t, ‖E t‖ ≤ B)
    (hLip : ∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|)
    (hsub : ∀ t, ∀ x : ℝ, IsSubderiv (ℓ t) x (ℓ' t x))
    {T : ℕ} (hT : 0 < T) :
    let η := D / (L * B * Real.sqrt (T : ℝ))
    (∑ t ∈ Finset.range T, ℓ t (E t * quantumOGD E ℓ' η t).trace.re) -
        sInf ((fun U : Matrix ι ι ℂ ↦
          ∑ t ∈ Finset.range T, ℓ t (E t * U).trace.re) '' densityMatrixSet ι) ≤
      D * L * B * Real.sqrt (T : ℝ) := by
  intro η
  have hne : ((fun U : Matrix ι ι ℂ ↦
      ∑ t ∈ Finset.range T, ℓ t (E t * U).trace.re) '' densityMatrixSet ι).Nonempty :=
    densityMatrixSet_nonempty.image _
  have hle : (∑ t ∈ Finset.range T, ℓ t (E t * quantumOGD E ℓ' η t).trace.re) -
      D * L * B * Real.sqrt (T : ℝ) ≤
      sInf ((fun U : Matrix ι ι ℂ ↦
        ∑ t ∈ Finset.range T, ℓ t (E t * U).trace.re) '' densityMatrixSet ι) := by
    refine le_csInf hne ?_
    rintro _ ⟨U, hU, rfl⟩
    have hpt : ∑ t ∈ Finset.range T,
        (ℓ t (E t * quantumOGD E ℓ' η t).trace.re - ℓ t (E t * U).trace.re) ≤
        D * L * B * Real.sqrt (T : ℝ) :=
      pgd_regret_bound hD0 hL0 hB0 hD hE_herm hE_norm hLip hsub hT hU
    rw [Finset.sum_sub_distrib] at hpt
    linarith
  linarith

end QuantumOGD

section LowerBoundDiscussion

/-- The single-qubit computational-basis rank-1 projector `|0⟩⟨0| = diag(1, 0)`. -/
def qubitZeroProj : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i ↦ if i = 0 then 1 else 0

/-- `qubitZeroProj` is a valid measurement effect `0 ≼ |0⟩⟨0| ≼ 1`. -/
theorem isEffect_qubitZeroProj : IsEffect qubitZeroProj where
  posSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  one_sub_posSemidef := by
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitZeroProj =
        diagonal fun i ↦ if i = 0 then 0 else 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qubitZeroProj]
    rw [hsub]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp

/-- `qubitZeroProj` has Frobenius norm `1`. -/
theorem norm_qubitZeroProj : ‖qubitZeroProj‖ = 1 := by
  have hsq : ‖qubitZeroProj‖ ^ 2 = 1 := by
    rw [FrobMatrix.norm_sq_eq_sum_sq, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, qubitZeroProj]
  nlinarith [norm_nonneg qubitZeroProj]

/-- `qubitZeroProj` has rank `1`. -/
theorem rank_qubitZeroProj : qubitZeroProj.rank = 1 := by
  rw [qubitZeroProj, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 2 // (if i = 0 then (1 : ℂ) else 0) ≠ 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  exact hcard

/-- **Discussion (Section 4) single-qubit rank-1 `Ω(L √T)` lower bound**:
Even for a single qubit (`Fin 2`), the fixed rank-1 effect `E = |0⟩⟨0|` (`‖E‖_F = 1`), and convex
`L`-Lipschitz linear losses `ℓ_t(z) = σ_t · L · z` (`σ_t ∈ {±1}`), every causal online learner
playing in `D(ℂ^2)` suffers worst-case regret at least `(L / 2) √(T / 3)` against some fixed
quantum state `U ∈ D(ℂ^2)`. Proved via
`Cslib.MachineLearning.OnlineLearning.OCO.exists_oco_regret_ge`. -/
theorem single_qubit_ogd_regret_lower_bound {L : ℝ} (hL : 0 ≤ L) (T : ℕ)
    (A : CausalLearner (frobDensitySet (Fin 2)) T) :
    ∃ (σ : Fin T → Bool) (U : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix U ∧
        (L / 2) * Real.sqrt ((T : ℝ) / 3) ≤
          ∑ t : Fin T,
            (Cslib.BitString.signVal (σ t) * L *
                (qubitZeroProj * (A.eval σ t).val).trace.re -
              Cslib.BitString.signVal (σ t) * L * (qubitZeroProj * U).trace.re) := by
  let A1 : CausalLearner (Set.Icc (0 : ℝ) 1) T :=
    { play := fun t hist ↦ (qubitZeroProj * (A.play t hist).val).trace.re
      mem := fun t hist ↦
        re_trace_effect_mul_mem_Icc isEffect_qubitZeroProj (A.mem t hist) }
  have hplus : (1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hminus : (1 / 2 : ℝ) - (1 / 2 : ℝ) • (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨σ, u, hu, hreg⟩ := exists_oco_regret_ge (K := Set.Icc (0 : ℝ) 1) (x₀ := (1 / 2 : ℝ))
    (e := (1 : ℝ)) (D := 1) (G := L) (by norm_num) hL (by norm_num) hplus hminus T A1
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    diagonal fun i ↦ if i = 0 then (u : ℂ) else ((1 - u : ℝ) : ℂ)
  have hU_dens : IsDensityMatrix U := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact Complex.nonneg_iff.mpr ⟨by simp [hu.1], by simp⟩
      · exact Complex.nonneg_iff.mpr ⟨by simp; linarith [hu.2], by simp⟩
    · rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
  have hU_tr : (qubitZeroProj * U).trace.re = u := by
    rw [qubitZeroProj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp
  refine ⟨σ, U, hU_dens, ?_⟩
  have hsum_eq : ∑ t : Fin T,
      (Cslib.BitString.signVal (σ t) * L * (qubitZeroProj * (A.eval σ t).val).trace.re -
        Cslib.BitString.signVal (σ t) * L * (qubitZeroProj * U).trace.re) =
      ∑ t : Fin T,
        (rademacherLinear (1 : ℝ) L (σ t) (A1.eval σ t) -
          rademacherLinear (1 : ℝ) L (σ t) u) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [rademacherLinear, hU_tr, A1, CausalLearner.eval, RCLike.inner_apply, conj_trivial,
      mul_one]
  rw [hsum_eq]
  have hscale : (L / 2) * Real.sqrt ((T : ℝ) / 3) =
      1 * L * Real.sqrt (T : ℝ) / (2 * Real.sqrt 3) := by
    rw [Real.sqrt_div (Nat.cast_nonneg T)]
    ring
  rw [hscale]
  exact hreg

end LowerBoundDiscussion

end Papers.arxiv_2608_05740
