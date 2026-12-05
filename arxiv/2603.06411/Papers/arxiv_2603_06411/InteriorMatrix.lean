module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.LyapunovNorm
public import Papers.arxiv_2603_06411.SteadyState

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interior Dissipation Matrix `D(x)`, `ϕ(μ, γ)`, and Determinant Factorization

This module defines the unperturbed and perturbed interior dissipation matrices `D(x)` and
`ϕ(μ, γ) = γ Q + D` from Section 4.1 of Hayat and Lichtlé
(`arXiv:2603.06411v1`) and establishes the steady-state derivative identities, exact matrix
entries of `D(x)`, and exact determinant factorization used in Proposition 4.2.

## Main declarations

* `interiorMatrixD`, `interiorMatrixD_def`: unperturbed interior dissipation matrix
  `D = -(Q C + (Q C)ᵀ) - Q_{xx} A + (Q B)_x` (Equation (39)).
* `interiorMatrixPhi`, `interiorMatrixPhi_def`, `interiorMatrixPhi_eq_smul_add_D`: perturbed
  interior dissipation matrix `ϕ(μ, γ) = γ Q + D` (Proposition 4.2).
* `interiorMatrixD_raw_entries`, `interiorMatrixD_det_exact_formula`: exact entry formulas and
  determinant factorization of `D(x)` along steady states (Equations (40)–(47)).

## Source correspondence

* Section 4, Proposition 4.2 and Section 4.1,
  Equations (29)–(47): `interiorMatrixD`, `interiorMatrixPhi`, `interiorMatrixD_raw_entries`,
  `interiorMatrixD_det_exact_formula`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Interval Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_06411

/-! ## Definitions of `D(x)` and `ϕ(μ, γ)` -/

/-- The unperturbed interior dissipation matrix
`D(x) = -(Q C + (Q C)ᵀ) - Q_{xx} A + (Q B)_x` (Section 4.1, Equation (39)). -/
def interiorMatrixD (g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x +
      (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
    deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x * linMatrixA μ +
    deriv (fun t ↦ lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) x

/-- Unfolding lemma for `interiorMatrixD`. -/
theorem interiorMatrixD_def (g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    interiorMatrixD g κ μ Hstar Vstar x =
      -(lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x +
          (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
        deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x * linMatrixA μ +
        deriv (fun t ↦ lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) x :=
  rfl

/-- The perturbed interior dissipation matrix
`ϕ(μ, γ) = γ Q - (Q C + (Q C)ᵀ) - Q_{xx} A + (Q B)_x` (Proposition 4.2). -/
def interiorMatrixPhi (g κ μ γ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  γ • lyapWeightQ g μ Hstar Vstar x -
    (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x +
      (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
    deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x * linMatrixA μ +
    deriv (fun t ↦ lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) x

/-- Unfolding lemma for `interiorMatrixPhi`. -/
theorem interiorMatrixPhi_def (g κ μ γ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    interiorMatrixPhi g κ μ γ Hstar Vstar x =
      γ • lyapWeightQ g μ Hstar Vstar x -
        (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x +
          (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
        deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x * linMatrixA μ +
        deriv (fun t ↦ lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) x :=
  rfl

/-- Decomposition `ϕ(μ, γ) = γ Q + D`. -/
theorem interiorMatrixPhi_eq_smul_add_D (g κ μ γ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    interiorMatrixPhi g κ μ γ Hstar Vstar x =
      γ • lyapWeightQ g μ Hstar Vstar x + interiorMatrixD g κ μ Hstar Vstar x := by
  simp only [interiorMatrixPhi_def, interiorMatrixD_def]; abel

/-! ## Matrix Calculus Helpers and Steady-State Identities -/

/-- Continuous linear projection onto the `(i, j)` entry of a `2 × 2` real matrix. -/
def matProj (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)

lemma deriv_eq_of_eqOn_Icc {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {L : ℝ} (hL : 0 < L) {f g : ℝ → α}
    (heq : EqOn f g (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x = deriv g x := by
  have h1 : HasDerivWithinAt f (deriv f x) (Icc 0 L) x := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f (deriv g x) (Icc 0 L) x :=
    hg.hasDerivAt.hasDerivWithinAt.congr heq (heq hx)
  exact (h1.derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
    (h2.derivWithin (uniqueDiffOn_Icc hL x hx))

lemma deriv_mat_apply {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (i j : Fin 2) :
    (deriv f x) i j = deriv (fun t ↦ f t i j) x :=
  ((matProj i j).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv.symm

lemma differentiableAt_mat_of_entries {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (h00 : DifferentiableAt ℝ (fun t ↦ f t 0 0) x)
    (h01 : DifferentiableAt ℝ (fun t ↦ f t 0 1) x)
    (h10 : DifferentiableAt ℝ (fun t ↦ f t 1 0) x)
    (h11 : DifferentiableAt ℝ (fun t ↦ f t 1 1) x) :
    DifferentiableAt ℝ f x := by
  have hmat : f = fun t ↦
      (f t 0 0) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      (f t 0 1) • !![0, 1; 0, 0] +
      (f t 1 0) • !![0, 0; 1, 0] +
      (f t 1 1) • !![0, 0; 0, 1] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat]
  exact (((h00.smul_const _).add (h01.smul_const _)).add (h10.smul_const _)).add
    (h11.smul_const _)

lemma differentiableAt_lyapWeightQ {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hHx : Hstar x ≠ 0) :
    DifferentiableAt ℝ (lyapWeightQ g μ Hstar Vstar) x := by
  have hdV1 := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  refine differentiableAt_mat_of_entries ?_ ?_ ?_ ?_
  · have : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t) 0 0) =
        fun t ↦ g + μ * (g - 4 * (1 + μ) * deriv Vstar t / Hstar t) := by
      ext t; simp [lyapWeightQ_def, lyapTildeQ1_def]
    rw [this]
    exact (differentiableAt_const g).add ((differentiableAt_const μ).mul
      ((differentiableAt_const g).sub (((hdV1.differentiable one_ne_zero x).const_mul
        (4 * (1 + μ))).div (hH.differentiable two_ne_zero x) hHx)))
  · have : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t) 0 1) = fun _ ↦ 0 := by
      ext t; simp [lyapWeightQ_def]
    rw [this]; exact differentiableAt_const 0
  · have : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t) 1 0) = fun _ ↦ 0 := by
      ext t; simp [lyapWeightQ_def]
    rw [this]; exact differentiableAt_const 0
  · have : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t) 1 1) = fun t ↦ Hstar t + μ * Hstar t := by
      ext t; simp [lyapWeightQ_def, lyapTildeQ2_def]
    rw [this]
    exact (hH.differentiable two_ne_zero x).add ((hH.differentiable two_ne_zero x).const_mul μ)

lemma differentiableAt_linMatrixB {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hHx : Hstar x ≠ 0) :
    DifferentiableAt ℝ (linMatrixB g μ Hstar Vstar) x := by
  have hdV1 := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  have hdH1 := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
  refine differentiableAt_mat_of_entries (hV.differentiable two_ne_zero x)
    (hH.differentiable two_ne_zero x) ?_ ?_
  · have : (fun t ↦ (linMatrixB g μ Hstar Vstar t) 1 0) =
        fun t ↦ g - 4 * μ * deriv Vstar t / Hstar t := by ext t; simp [linMatrixB_def]
    rw [this]
    exact (differentiableAt_const g).sub (((hdV1.differentiable one_ne_zero x).const_mul
      (4 * μ)).div (hH.differentiable two_ne_zero x) hHx)
  · have : (fun t ↦ (linMatrixB g μ Hstar Vstar t) 1 1) =
        fun t ↦ Vstar t - 4 * μ * deriv Hstar t / Hstar t := by ext t; simp [linMatrixB_def]
    rw [this]
    exact (hV.differentiable two_ne_zero x).sub (((hdH1.differentiable one_ne_zero x).const_mul
      (4 * μ)).div (hH.differentiable two_ne_zero x) hHx)

lemma deriv2_lyapWeightQ_zero_one (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    (deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x) 0 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (deriv (lyapWeightQ g μ Hstar Vstar)) x
  · rw [deriv_mat_apply hdiff 0 1]
    have hzero : (fun t ↦ (deriv (lyapWeightQ g μ Hstar Vstar) t) 0 1) = fun _ ↦ 0 := by
      ext t
      by_cases hdt : DifferentiableAt ℝ (lyapWeightQ g μ Hstar Vstar) t
      · rw [deriv_mat_apply hdt 0 1]
        have h0 : (fun s ↦ (lyapWeightQ g μ Hstar Vstar s) 0 1) = fun _ ↦ 0 := by
          ext s; simp [lyapWeightQ_def]
        rw [h0]; simp
      · simp [deriv_zero_of_not_differentiableAt hdt]
    rw [hzero]; simp
  · simp [deriv_zero_of_not_differentiableAt hdiff]

lemma steadyState_deriv_H_eq {L H₀ V₀ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc 0 L, Hstar x * Vstar x = H₀ * V₀)
    {x : ℝ} (hx : x ∈ Icc 0 L) (hVx : Vstar x ≠ 0) :
    deriv Hstar x = -Hstar x * deriv Vstar x / Vstar x := by
  have hprod : deriv (Hstar * Vstar) x = 0 := by
    rw [show Hstar * Vstar = fun t ↦ Hstar t * Vstar t from rfl,
      deriv_eq_of_eqOn_Icc hL hHV hx
        ((hH.differentiable two_ne_zero x).mul (hV.differentiable two_ne_zero x))
        (differentiableAt_const (H₀ * V₀))]
    simp
  have hleib := (((hH.differentiable two_ne_zero x).hasDerivAt).mul
    ((hV.differentiable two_ne_zero x).hasDerivAt)).deriv
  field_simp [hVx]; linarith only [hprod, hleib]

lemma steadyState_second_deriv_H_eq {L H₀ V₀ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hQ₀ : H₀ * V₀ ≠ 0) (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc 0 L, Hstar x * Vstar x = H₀ * V₀)
    {x : ℝ} (hx : x ∈ Icc 0 L) (hVx : Vstar x ≠ 0) :
    deriv (deriv Hstar) x =
      -(H₀ * V₀) * deriv (deriv Vstar) x / Vstar x ^ 2 +
        2 * (H₀ * V₀) * deriv Vstar x ^ 2 / Vstar x ^ 3 := by
  have hdH_on :
      EqOn (deriv Hstar) (fun t ↦ -(H₀ * V₀) * deriv Vstar t / Vstar t ^ 2) (Icc 0 L) := by
    intro t ht
    have hVt : Vstar t ≠ 0 := fun h0 ↦ by
      have := hHV t ht; rw [h0, mul_zero] at this; exact hQ₀ this.symm
    have hd := steadyState_deriv_H_eq hL hH hV hHV ht hVt
    have hH_eq : Hstar t = (H₀ * V₀) / Vstar t := by
      have := hHV t ht; field_simp [hVt]; linarith only [this]
    rw [hd, hH_eq]; field_simp [hVt]
  let g_rhs : ℝ → ℝ := fun t ↦ -(H₀ * V₀) * deriv Vstar t / Vstar t ^ 2
  have hdg : HasDerivAt g_rhs
      (-(H₀ * V₀) * deriv (deriv Vstar) x / Vstar x ^ 2 +
        2 * (H₀ * V₀) * deriv Vstar x ^ 2 / Vstar x ^ 3) x := by
    have hd1 := (((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2.differentiable
      one_ne_zero x).hasDerivAt
    have hd0 := (hV.differentiable two_ne_zero x).hasDerivAt
    have hd0_sq : HasDerivAt (fun t ↦ Vstar t ^ 2) (2 * Vstar x * deriv Vstar x) x := by
      convert hd0.mul hd0 using 1
      · ext t; simp [sq]
      · ring
    convert HasDerivAt.div (hd1.const_mul (-(H₀ * V₀))) hd0_sq (pow_ne_zero 2 hVx) using 1
    field_simp [hVx]; ring
  rw [deriv_eq_of_eqOn_Icc hL hdH_on hx
    (((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2.differentiable one_ne_zero x)
    hdg.differentiableAt]
  exact hdg.deriv

lemma steadyState_second_deriv_V_eq {L g κ μ H₀ V₀ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (_hμ : 0 < μ) (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hHV : ∀ x ∈ Icc 0 L, Hstar x * Vstar x = H₀ * V₀)
    {x : ℝ} (hx : x ∈ Icc 0 L) (hsub : g * Hstar x - Vstar x ^ 2 ≠ 0) :
    4 * μ * deriv (deriv Vstar) x =
      ((g * Hstar x - Vstar x ^ 2) / Vstar x) *
        (Vstar x * frictionTerm κ μ (Hstar x) (Vstar x) /
            (Hstar x * (g * Hstar x - Vstar x ^ 2)) - deriv Vstar x) +
      4 * μ * deriv Vstar x ^ 2 / Vstar x := by
  obtain ⟨hH, hV, hpos, _, hmom⟩ := hSteady
  obtain ⟨hHx_pos, hVx_pos⟩ := hpos x hx
  have hdH := steadyState_deriv_H_eq hL hH hV hHV hx hVx_pos.ne'
  have hHVd := (((hH.differentiable two_ne_zero x).hasDerivAt).mul
    ((((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2.differentiable
      one_ne_zero x).hasDerivAt)).deriv
  have hm := hmom x hx
  rw [show (fun s ↦ Hstar s * deriv Vstar s) = Hstar * deriv Vstar from rfl, hHVd, hdH] at hm
  field_simp [hHx_pos.ne', hVx_pos.ne', hsub] at hm ⊢; linarith only [hm]

private lemma outerSlopeDeriv_sub_div_pos {g κ Q₀ μ y : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hμ : 0 < μ) (hy : 0 < y)
    (hsub : y ^ 3 < g * Q₀) :
    0 < outerSlopeDeriv g κ Q₀ μ y - outerSlope g κ Q₀ μ y / y := by
  have hden_f : 0 < 3 * μ * y + κ * Q₀ := by positivity
  have hsub_pos : 0 < g * Q₀ - y ^ 3 := sub_pos.mpr hsub
  have hΓ_eq : steadyStateDamping g Q₀ y = (g * Q₀ - y ^ 3) / y ^ 2 := by
    rw [steadyStateDamping_def]; field_simp [hy.ne']
  rw [outerSlopeDeriv_def, outerSlope_def, reducedFriction_def]
  simp only [hΓ_eq]
  have hid :
      (3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
            (3 * μ * y + κ * Q₀) ^ 2 * (Q₀ * ((g * Q₀ - y ^ 3) / y ^ 2)) -
          3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))) /
        (Q₀ * ((g * Q₀ - y ^ 3) / y ^ 2)) ^ 2 -
      3 * μ * (y ^ 2 * κ / (3 * μ * y + κ * Q₀)) * y / (Q₀ * ((g * Q₀ - y ^ 3) / y ^ 2)) / y =
      3 * μ * κ * y ^ 4 *
        ((3 * μ * y + κ * Q₀) * (3 * (g * Q₀ - y ^ 3) + 2 * y ^ 3) +
          κ * Q₀ * (g * Q₀) + 3 * μ * y ^ 4) /
        (Q₀ * (3 * μ * y + κ * Q₀) ^ 2 * (g * Q₀ - y ^ 3) ^ 2) := by
    field_simp [hy.ne', hden_f.ne', hsub_pos.ne', hQ₀.ne']; ring
  rw [hid]; positivity

lemma steadyState_residual_nonneg {L g κ μ H₀ V₀ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hμ : 0 < μ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : IsSubcritical g H₀ V₀)
    (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hsub : ∀ x ∈ Icc 0 L, IsSubcritical g (Hstar x) (Vstar x))
    (hH0 : Hstar 0 = H₀) (hV0 : Vstar 0 = V₀) (hdV0 : deriv Vstar 0 = 0)
    (hHV : ∀ x ∈ Icc 0 L, Hstar x * Vstar x = H₀ * V₀) :
    ∀ x ∈ Icc 0 L,
      0 ≤ Vstar x * frictionTerm κ μ (Hstar x) (Vstar x) /
        (Hstar x * (g * Hstar x - Vstar x ^ 2)) - deriv Vstar x := by
  let Q₀ := H₀ * V₀
  have hQ₀ : 0 < Q₀ := mul_pos hH₀ hV₀
  have hV_cd2 := hSteady.2.1
  have hcub_Icc : ∀ x ∈ Icc 0 L, 0 < Vstar x ∧ Vstar x ^ 3 < g * Q₀ := fun x hx ↦ by
    obtain ⟨_, hVx⟩ := hSteady.2.2.1 x hx
    have hsub_pos := sub_pos.mpr (hsub x hx)
    have hH_eq : Hstar x = Q₀ / Vstar x := by
      have := hHV x hx; dsimp [Q₀]; field_simp [hVx.ne']; linarith only [this]
    rw [hH_eq] at hsub_pos
    have h1 : (g * Q₀ - Vstar x ^ 3) / Vstar x = g * (Q₀ / Vstar x) - Vstar x ^ 2 := by
      field_simp [hVx.ne']
    have h2 := mul_pos (h1.symm ▸ hsub_pos) hVx
    rw [div_mul_cancel₀ _ hVx.ne'] at h2
    exact ⟨hVx, by linarith only [h2]⟩
  obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    ((isOpen_Ioi.preimage hV_cd2.continuous).inter
      (isOpen_Iio.preimage (hV_cd2.continuous.pow 3)))
    hcub_Icc
  let r := min (L / 2) (δ / 3)
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump (L / 2) :=
    ⟨L / 2 + r, L / 2 + 2 * r, by positivity, by linarith only [hr_pos]⟩
  let V_ext : ℝ → ℝ := fun t ↦ V₀ + χ t * (Vstar t - V₀)
  have hV_ext_cd2 : ContDiff ℝ 2 V_ext :=
    contDiff_const.add ((χ.contDiff (n := 2)).mul (hV_cd2.sub contDiff_const))
  have hV_ext_eq : EqOn V_ext Vstar (Icc 0 L) := fun x hx ↦ by
    have hx_ball : x ∈ Metric.closedBall (L / 2) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [χ]; constructor <;> linarith [hx.1, hx.2]
    simp [V_ext, χ.one_of_mem_closedBall hx_ball]
  have hV_ext_U : ∀ t : ℝ, 0 < V_ext t ∧ V_ext t ^ 3 < g * Q₀ := by
    intro t
    have hV₀_cub : V₀ ^ 3 < g * Q₀ := by
      dsimp [Q₀]; nlinarith only [hV₀, show V₀ ^ 2 < g * H₀ from hsub₀]
    by_cases ht_supp : t ∈ Metric.ball (L / 2) χ.rOut
    · have ht_thick : t ∈ Metric.thickening δ (Icc 0 L) := by
        rw [Metric.mem_thickening_iff]
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_supp
        dsimp [χ] at ht_supp
        have h2r : 2 * r < δ := by have : r ≤ δ / 3 := min_le_right _ _; linarith
        rcases le_total t 0 with ht0 | ht0
        · exact ⟨0, ⟨le_rfl, hL.le⟩, by rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]; linarith⟩
        · rcases le_total t L with htL | htL
          · exact ⟨t, ⟨ht0, htL⟩, by simpa using hδ_pos⟩
          · exact ⟨L, ⟨hL.le, le_rfl⟩,
              by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htL)]; linarith⟩
      obtain ⟨hVt_pos_mem, hVt_cub_mem⟩ := hthick ht_thick
      have hVt_pos : 0 < Vstar t := hVt_pos_mem
      have hVt_cub : Vstar t ^ 3 < g * Q₀ := hVt_cub_mem
      have hχ0 : 0 ≤ χ t := χ.nonneg
      have hχ1 : χ t ≤ 1 := χ.le_one
      have hχ1' : 0 ≤ 1 - χ t := by linarith only [hχ1]
      have hconv : V_ext t = (1 - χ t) * V₀ + χ t * Vstar t := by dsimp [V_ext]; ring
      have hV_pos : 0 < V_ext t := by
        rw [hconv]
        by_cases hχz : χ t = 0
        · rw [hχz]; linarith only [hV₀]
        · have hχ_pos : 0 < χ t := lt_of_le_of_ne hχ0 (Ne.symm hχz)
          linarith only [mul_nonneg hχ1' hV₀.le, mul_pos hχ_pos hVt_pos]
      have hV_le_max : V_ext t ≤ max V₀ (Vstar t) := by
        rw [hconv]; nlinarith only [le_max_left V₀ (Vstar t), le_max_right V₀ (Vstar t), hχ0, hχ1']
      refine ⟨hV_pos, lt_of_le_of_lt (pow_le_pow_left₀ hV_pos.le hV_le_max 3) ?_⟩
      rcases le_total V₀ (Vstar t) with hle | hle
      · rw [max_eq_right hle]; exact hVt_cub
      · rw [max_eq_left hle]; exact hV₀_cub
    · have hχ0 : χ t = 0 := χ.zero_of_le_dist (not_lt.mp ht_supp)
      rw [show V_ext t = V₀ by dsimp [V_ext]; rw [hχ0]; ring]
      exact ⟨hV₀, hV₀_cub⟩
  let S_ext : ℝ → ℝ := fun t ↦ outerSlope g κ Q₀ μ (V_ext t) - deriv V_ext t
  have hS_ext_cd1 : ContDiff ℝ 1 S_ext := by
    have hV_ext_cd1 := hV_ext_cd2.of_le one_le_two
    have houter_cd1 : ContDiff ℝ 1 (fun t ↦ outerSlope g κ Q₀ μ (V_ext t)) := by
      have heq : (fun t ↦ outerSlope g κ Q₀ μ (V_ext t)) =
          fun t ↦ 3 * μ * κ * V_ext t ^ 5 /
            (Q₀ * (3 * μ * V_ext t + κ * Q₀) * (g * Q₀ - V_ext t ^ 3)) := by
        ext t; obtain ⟨hVt_pos, hVt_cub⟩ := hV_ext_U t
        rw [outerSlope_def, reducedFriction_def, steadyStateDamping_def]
        field_simp [hVt_pos.ne', hQ₀.ne', (sub_pos.mpr hVt_cub).ne']
      rw [heq]
      refine (contDiff_const.mul (hV_ext_cd1.pow 5)).div
        ((contDiff_const.mul ((contDiff_const.mul hV_ext_cd1).add contDiff_const)).mul
          (contDiff_const.sub (hV_ext_cd1.pow 3))) fun t ↦ ?_
      obtain ⟨hVt_pos, hVt_cub⟩ := hV_ext_U t
      have hsub_pos := sub_pos.mpr hVt_cub; positivity
    exact houter_cd1.sub ((contDiff_succ_iff_deriv (n := 1)).mp hV_ext_cd2).2.2
  have hdV_on : EqOn (deriv V_ext) (deriv Vstar) (Icc 0 L) := fun x hx ↦
    deriv_eq_of_eqOn_Icc hL hV_ext_eq hx
      (hV_ext_cd2.differentiable two_ne_zero x) (hV_cd2.differentiable two_ne_zero x)
  have hS_ext_Icc : ∀ x ∈ Icc 0 L,
      S_ext x = Vstar x * frictionTerm κ μ (Hstar x) (Vstar x) /
        (Hstar x * (g * Hstar x - Vstar x ^ 2)) - deriv Vstar x := by
    intro x hx; dsimp [S_ext]; rw [hV_ext_eq hx, hdV_on hx]
    obtain ⟨_, hVx⟩ := hSteady.2.2.1 x hx
    have hsub_pos := sub_pos.mpr (hsub x hx)
    have hH_eq : Hstar x = Q₀ / Vstar x := by
      have := hHV x hx; dsimp [Q₀]; field_simp [hVx.ne']; linarith only [this]
    rw [hH_eq, frictionTerm_div_eq_mul_reducedFriction (κ := κ) (Q₀ := Q₀) (y := Vstar x)
      hμ.ne' hVx.ne', outerSlope_def, steadyStateDamping_def]
    field_simp [hVx.ne', hQ₀.ne', hsub_pos.ne']
  have hS_ext_0 : 0 < S_ext 0 := by
    rw [hS_ext_Icc 0 ⟨le_rfl, hL.le⟩, hH0, hV0, hdV0, sub_zero]
    have hf0 := frictionTerm_pos hκ hμ hH₀ hV₀
    have hsub0 := sub_pos.mpr hsub₀; positivity
  by_contra hnot; push Not at hnot
  obtain ⟨x₁, hx₁, hSx₁⟩ := hnot
  have hx₁_pos : 0 < x₁ := by
    rcases eq_or_lt_of_le hx₁.1 with rfl | hpos
    · linarith only [hS_ext_0, hS_ext_Icc 0 ⟨le_rfl, hL.le⟩, hSx₁]
    · exact hpos
  let Z : Set ℝ := {x ∈ Icc 0 x₁ | S_ext x ≤ 0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_le hS_ext_cd1.continuous (continuous_const (y := (0 : ℝ))))
  have hZ_bdd : BddBelow Z := ⟨0, fun x hx ↦ hx.1.1⟩
  have hZ_ne : Z.Nonempty := ⟨x₁, ⟨hx₁_pos.le, le_rfl⟩, by rw [hS_ext_Icc x₁ hx₁]; exact hSx₁.le⟩
  let x₂ := sInf Z
  have hx₂_mem := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hx₂_pos : 0 < x₂ := by
    rcases eq_or_lt_of_le hx₂_mem.1.1 with h_eq | hpos
    · exfalso
      have h0_mem : S_ext 0 ≤ 0 := by
        have hm := hx₂_mem.2
        rwa [← h_eq] at hm
      linarith only [hS_ext_0, h0_mem]
    · exact hpos
  have hS_pos_Ico : ∀ t ∈ Ico 0 x₂, 0 < S_ext t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨ht.1, le_trans ht.2.le hx₂_mem.1.2⟩, hle⟩) ht.2
  have hSx₂ : S_ext x₂ = 0 := le_antisymm hx₂_mem.2
    (ge_of_tendsto (hS_ext_cd1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hx₂_pos] with t ht
          exact (hS_pos_Ico t ⟨ht.1.le, ht.2⟩).le))
  have hx₂_Icc : x₂ ∈ Icc 0 L := ⟨hx₂_pos.le, le_trans hx₂_mem.1.2 hx₁.2⟩
  have hddV_x₂ : deriv (deriv V_ext) x₂ = deriv (deriv Vstar) x₂ :=
    deriv_eq_of_eqOn_Icc hL hdV_on hx₂_Icc
      (((contDiff_succ_iff_deriv (n := 1)).mp hV_ext_cd2).2.2.differentiable one_ne_zero x₂)
      (((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2.differentiable one_ne_zero x₂)
  have hdS_x₂ : 0 < deriv S_ext x₂ := by
    obtain ⟨hVt_pos, hVt_cub⟩ := hV_ext_U x₂
    have hΓ_eq : steadyStateDamping g Q₀ (V_ext x₂) =
        (g * Q₀ - V_ext x₂ ^ 3) / V_ext x₂ ^ 2 := by
      rw [steadyStateDamping_def]; field_simp [hVt_pos.ne']
    have hΓ_ne : steadyStateDamping g Q₀ (V_ext x₂) ≠ 0 := by
      rw [hΓ_eq]; exact div_ne_zero (sub_pos.mpr hVt_cub).ne' (pow_ne_zero 2 hVt_pos.ne')
    have hd_outer := (hasDerivAt_outerSlope hQ₀.ne' hVt_pos.ne'
      (by positivity : 3 * μ * V_ext x₂ + κ * Q₀ ≠ 0) hΓ_ne).comp x₂
      (hV_ext_cd2.differentiable two_ne_zero x₂).hasDerivAt
    have hd_dv := (((contDiff_succ_iff_deriv (n := 1)).mp hV_ext_cd2).2.2.differentiable
      one_ne_zero x₂).hasDerivAt
    have hS_deriv : deriv S_ext x₂ =
        outerSlopeDeriv g κ Q₀ μ (V_ext x₂) * deriv V_ext x₂ - deriv (deriv V_ext) x₂ :=
      (hd_outer.sub hd_dv).deriv
    rw [hS_deriv, hV_ext_eq hx₂_Icc, hdV_on hx₂_Icc, hddV_x₂]
    have hdV_eq : deriv Vstar x₂ = outerSlope g κ Q₀ μ (Vstar x₂) := by
      have h0 : S_ext x₂ = 0 := hSx₂; dsimp [S_ext] at h0
      rw [hV_ext_eq hx₂_Icc, hdV_on hx₂_Icc] at h0; linarith only [h0]
    have hddV_eq : deriv (deriv Vstar) x₂ = deriv Vstar x₂ ^ 2 / Vstar x₂ := by
      have hode := steadyState_second_deriv_V_eq hL hμ hSteady hHV hx₂_Icc
        (sub_pos.mpr (hsub x₂ hx₂_Icc)).ne'
      rw [← hS_ext_Icc x₂ hx₂_Icc, hSx₂, mul_zero, zero_add, mul_div_assoc] at hode
      exact mul_left_cancel₀ (by positivity : 4 * μ ≠ 0) hode
    obtain ⟨hVx_pos, hVx_cub⟩ := hcub_Icc x₂ hx₂_Icc
    have hΓ_pos2 : 0 < steadyStateDamping g Q₀ (Vstar x₂) := by
      have : steadyStateDamping g Q₀ (Vstar x₂) = (g * Q₀ - Vstar x₂ ^ 3) / Vstar x₂ ^ 2 := by
        rw [steadyStateDamping_def]; field_simp [hVx_pos.ne']
      rw [this]; exact div_pos (sub_pos.mpr hVx_cub) (sq_pos_of_pos hVx_pos)
    have houter_pos : 0 < outerSlope g κ Q₀ μ (Vstar x₂) := by
      rw [outerSlope_def, reducedFriction_def]; positivity
    rw [hddV_eq, hdV_eq, show outerSlopeDeriv g κ Q₀ μ (Vstar x₂) * outerSlope g κ Q₀ μ (Vstar x₂) -
        outerSlope g κ Q₀ μ (Vstar x₂) ^ 2 / Vstar x₂ =
        (outerSlopeDeriv g κ Q₀ μ (Vstar x₂) - outerSlope g κ Q₀ μ (Vstar x₂) / Vstar x₂) *
          outerSlope g κ Q₀ μ (Vstar x₂) by ring]
    exact mul_pos (outerSlopeDeriv_sub_div_pos hg hκ hQ₀ hμ hVx_pos hVx_cub) houter_pos
  have htx₂ := ((hasDerivAt_iff_tendsto_slope.mp
    ((hS_ext_cd1.differentiable one_ne_zero x₂).hasDerivAt))).mono_left
      (nhdsWithin_mono x₂ fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
  obtain ⟨t, ht_ioo, ht_slope⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hx₂_pos) (htx₂.eventually (lt_mem_nhds hdS_x₂))).exists
  rw [slope_def_field, hSx₂, sub_zero] at ht_slope
  have hneg_sub : t - x₂ < 0 := sub_neg.mpr ht_ioo.2
  have hSt_neg : S_ext t < 0 := by
    have hmul := mul_neg_of_neg_of_pos hneg_sub ht_slope
    rwa [mul_div_cancel₀ _ hneg_sub.ne] at hmul
  linarith only [hS_pos_Ico t ⟨ht_ioo.1.le, ht_ioo.2⟩, hSt_neg]

/-! ## Exact Matrix Entries and Determinant Factorization of `D` -/

private lemma deriv_lyapTildeQ1_eq {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hHx : Hstar x ≠ 0) :
    deriv (lyapTildeQ1 g μ Hstar Vstar) x =
      -4 * (1 + μ) * deriv (deriv Vstar) x / Hstar x +
        4 * (1 + μ) * deriv Vstar x * deriv Hstar x / Hstar x ^ 2 := by
  have hd1 := (((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2.differentiable
    one_ne_zero x).hasDerivAt
  have hdH := (hH.differentiable two_ne_zero x).hasDerivAt
  have hfun : lyapTildeQ1 g μ Hstar Vstar = fun t ↦ g - 4 * (1 + μ) * deriv Vstar t / Hstar t :=
    funext fun t ↦ lyapTildeQ1_def g μ Hstar Vstar t
  rw [hfun]
  exact ((hasDerivAt_const x g).sub ((hd1.const_mul (4 * (1 + μ))).div hdH hHx)).deriv.trans
    (by field_simp [hHx]; ring)

lemma interiorMatrixD_raw_entries {L g κ μ H₀ V₀ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (_hg : 0 < g) (hκ : 0 < κ) (hμ : 0 < μ)
    (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hHV : ∀ x ∈ Icc 0 L, Hstar x * Vstar x = H₀ * V₀)
    (hH_pos_all : ∀ t : ℝ, 0 < Hstar t)
    {x : ℝ} (hx : x ∈ Icc 0 L) (hsub : g * Hstar x - Vstar x ^ 2 ≠ 0) :
    let H := Hstar x
    let V := Vstar x
    let A₁ := deriv Vstar x / μ
    let S := V * frictionTerm κ μ H V / (H * (g * H - V ^ 2)) - deriv Vstar x
    let A₂ := S / μ
    let Ftilde := frictionTerm κ μ H V / μ
    let rf := 3 * μ / (3 * μ + κ * H)
    let D := interiorMatrixD g κ μ Hstar Vstar x
    D 0 0 = -μ * (1 + μ) * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H) ∧
      D 0 1 = μ * (1 + μ) *
        (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) ∧
      D 1 0 = D 0 1 ∧
      D 1 1 = -2 * μ * (1 + μ) * (H * A₁ + Ftilde / V) -
        4 * μ * (1 + μ) * deriv (deriv Hstar) x +
        4 * μ * (deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x) 1 1 := by
  dsimp only
  have hddV_eq := steadyState_second_deriv_V_eq hL hμ hSteady hHV hx hsub
  obtain ⟨hH, hV, hpos, _, _⟩ := hSteady
  obtain ⟨hHx_pos, hVx_pos⟩ := hpos x hx
  have hdH_eq := steadyState_deriv_H_eq hL hH hV hHV hx hVx_pos.ne'
  have hdq1 := deriv_lyapTildeQ1_eq (g := g) (μ := μ) hH hV hHx_pos.ne'
  have hμdq1 : μ * deriv (lyapTildeQ1 g μ Hstar Vstar) x =
      -(1 + μ) * ((g * Hstar x - Vstar x ^ 2) / (Hstar x * Vstar x)) *
        (Vstar x * frictionTerm κ μ (Hstar x) (Vstar x) /
          (Hstar x * (g * Hstar x - Vstar x ^ 2)) - deriv Vstar x) -
      8 * μ * (1 + μ) * deriv Vstar x ^ 2 / (Hstar x * Vstar x) := by
    have h1 : μ * deriv (lyapTildeQ1 g μ Hstar Vstar) x =
        -(1 + μ) * (4 * μ * deriv (deriv Vstar) x) / Hstar x +
          4 * μ * (1 + μ) * deriv Vstar x * deriv Hstar x / Hstar x ^ 2 := by rw [hdq1]; ring
    rw [h1, hddV_eq, hdH_eq]; field_simp [hHx_pos.ne', hVx_pos.ne']; ring
  have hf1_div : frictionDerivH κ μ (Hstar x) (Vstar x) / Hstar x =
      -(frictionTerm κ μ (Hstar x) (Vstar x) / Hstar x ^ 2) *
        (2 - 3 * μ / (3 * μ + κ * Hstar x)) := by
    rw [frictionDerivH_def]
    have hden1 : 3 * μ * Hstar x + κ * Hstar x ^ 2 = Hstar x * (3 * μ + κ * Hstar x) := by ring
    rw [hden1]; field_simp [hHx_pos.ne', (by positivity : 3 * μ + κ * Hstar x ≠ 0)]; ring
  have hC10 : (linMatrixC κ μ Hstar Vstar x) 1 0 =
      frictionDerivH κ μ (Hstar x) (Vstar x) / Hstar x +
        4 * μ * deriv Hstar x * deriv Vstar x / Hstar x ^ 2 := by
    have hfd := frictionDerivH_div_eq (κ := κ) (μ := μ) (H := Hstar x) (V := Vstar x)
      hμ.ne' hHx_pos.ne' hVx_pos.ne' (by positivity)
    simp only [linMatrixC_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hfd]; ring
  let q1 : ℝ → ℝ := fun t ↦ g + μ * lyapTildeQ1 g μ Hstar Vstar t
  have hdq1_all : Differentiable ℝ (lyapTildeQ1 g μ Hstar Vstar) :=
    (contDiff_const.sub ((contDiff_const.mul ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2).div
      (hH.of_le one_le_two) fun t ↦ (hH_pos_all t).ne')).differentiable one_ne_zero
  have hq1_diff : DifferentiableAt ℝ q1 x :=
    (differentiableAt_const g).add ((hdq1_all x).const_mul μ)
  have hdq1_val : deriv q1 x = μ * deriv (lyapTildeQ1 g μ Hstar Vstar) x := by
    have hd := ((hasDerivAt_const x g).add ((hdq1_all x).hasDerivAt.const_mul μ)).deriv
    simp only [zero_add] at hd
    exact hd
  have hQB00_eq : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 0 0) =
      fun t ↦ q1 t * Vstar t := by ext t; simp [q1, lyapWeightQ_def, linMatrixB_def]
  have hQB01_eq : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 0 1) =
      fun t ↦ q1 t * Hstar t := by ext t; simp [q1, lyapWeightQ_def, linMatrixB_def]
  have hQB10_eq : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 1 0) =
      fun t ↦ q1 t * Hstar t := by
    ext t
    have hsym := lyapTildeQ_symmetry_relation (g := g) (μ := μ) (Hstar := Hstar) (Vstar := Vstar)
      (hH_pos_all t).ne'
    simp only [q1, lyapWeightQ_def, linMatrixB_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    rw [mul_comm (Hstar t) _] at hsym; exact hsym.symm
  have hQB11_eq : (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 1 1) =
      fun t ↦ (1 + μ) * (Hstar t * Vstar t - 4 * μ * deriv Hstar t) := by
    ext t
    simp only [lyapWeightQ_def, lyapTildeQ2_def, linMatrixB_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    field_simp [(hH_pos_all t).ne']
  have hdQB00 :
      deriv (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 0 0) x =
        deriv q1 x * Vstar x + q1 x * deriv Vstar x := by
    rw [hQB00_eq]
    exact (hq1_diff.hasDerivAt.mul (hV.differentiable two_ne_zero x).hasDerivAt).deriv
  have hdQB01 :
      deriv (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 0 1) x =
        deriv q1 x * Hstar x + q1 x * deriv Hstar x := by
    rw [hQB01_eq]
    exact (hq1_diff.hasDerivAt.mul (hH.differentiable two_ne_zero x).hasDerivAt).deriv
  have hdQB11 :
      deriv (fun t ↦ (lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) 1 1) x =
        -4 * μ * (1 + μ) * deriv (deriv Hstar) x := by
    rw [hQB11_eq]
    have hdH1 := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
    have hprod_on : EqOn (fun t ↦ (1 + μ) * (Hstar t * Vstar t - 4 * μ * deriv Hstar t))
        (fun t ↦ (1 + μ) * (H₀ * V₀ - 4 * μ * deriv Hstar t)) (Icc 0 L) := fun t ht ↦ by
      dsimp only; rw [hHV t ht]
    have hd_rhs : HasDerivAt (fun t ↦ (1 + μ) * (H₀ * V₀ - 4 * μ * deriv Hstar t))
        (-4 * μ * (1 + μ) * deriv (deriv Hstar) x) x := by
      convert ((hasDerivAt_const x (H₀ * V₀)).sub
        ((hdH1.differentiable one_ne_zero x).hasDerivAt.const_mul (4 * μ))).const_mul (1 + μ)
        using 1
      ring
    rw [deriv_eq_of_eqOn_Icc hL hprod_on hx
      ((((hH.differentiable two_ne_zero x).mul (hV.differentiable two_ne_zero x)).sub
        ((hdH1.differentiable one_ne_zero x).const_mul (4 * μ))).const_mul (1 + μ))
      hd_rhs.differentiableAt]
    exact hd_rhs.deriv
  have hQB_diff : DifferentiableAt ℝ
      (fun t ↦ lyapWeightQ g μ Hstar Vstar t * linMatrixB g μ Hstar Vstar t) x := by
    have hdH1 := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
    refine differentiableAt_mat_of_entries ?_ ?_ ?_ ?_
    · rw [hQB00_eq]; exact hq1_diff.mul (hV.differentiable two_ne_zero x)
    · rw [hQB01_eq]; exact hq1_diff.mul (hH.differentiable two_ne_zero x)
    · rw [hQB10_eq]; exact hq1_diff.mul (hH.differentiable two_ne_zero x)
    · rw [hQB11_eq]
      exact (((hH.differentiable two_ne_zero x).mul (hV.differentiable two_ne_zero x)).sub
        ((hdH1.differentiable one_ne_zero x).const_mul (4 * μ))).const_mul (1 + μ)
  have hddQ01 := deriv2_lyapWeightQ_zero_one g μ Hstar Vstar x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    rw [deriv_mat_apply hQB_diff 0 0, hdQB00, hdq1_val, hμdq1]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def,
      linMatrixC_def, lyapWeightQ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, mul_zero]
    dsimp [q1, lyapTildeQ1_def]
    field_simp [hμ.ne', hHx_pos.ne', hVx_pos.ne']; ring
  · simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    rw [deriv_mat_apply hQB_diff 0 1, hdQB01, hdq1_val, hμdq1]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def,
      linMatrixC_def, lyapWeightQ_def, lyapTildeQ2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, hddQ01]
    have hC10' : (4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
        Hstar x ^ 2 - frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x) =
        frictionDerivH κ μ (Hstar x) (Vstar x) / Hstar x +
          4 * μ * deriv Hstar x * deriv Vstar x / Hstar x ^ 2 := by
      simpa [linMatrixC_def] using hC10
    rw [hC10', hf1_div, hdH_eq]; dsimp [q1]
    have hden_ne : 3 * μ + κ * Hstar x ≠ 0 := by positivity
    field_simp [hμ.ne', hHx_pos.ne', hVx_pos.ne', hden_ne]; ring
  · simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    rw [deriv_mat_apply hQB_diff 1 0, deriv_mat_apply hQB_diff 0 1, hQB10_eq, ← hQB01_eq]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def,
      linMatrixC_def, lyapWeightQ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_zero, hddQ01]
    ring
  · simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    rw [deriv_mat_apply hQB_diff 1 1, hdQB11]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def,
      linMatrixC_def, lyapWeightQ_def, lyapTildeQ2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
    field_simp [hμ.ne', hHx_pos.ne', hVx_pos.ne']; ring

lemma interiorMatrixD_det_exact_formula
    (g μ H V A₁ A₂ Ftilde rf : ℝ) (hH : H ≠ 0) (hV : V ≠ 0)
    (hsum : A₁ + A₂ = V * Ftilde / (H * (g * H - V ^ 2))) (hsub : g * H - V ^ 2 ≠ 0) :
    let X₀ := g * A₁ + ((g * H - V ^ 2) / H) * A₂
    let δX := 4 * μ ^ 2 * A₁ ^ 2 / H
    let Y := 2 * (H * A₁ + Ftilde / V)
    let Z₀ := -((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H
    let δZ := rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V
    let u := g * H / V ^ 2
    (-μ * (1 + μ) * (X₀ + δX)) * (-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)) -
      (μ * (1 + μ) * (Z₀ - δZ)) ^ 2 =
    μ ^ 2 * (1 + μ) ^ 2 *
      (V ^ 2 * ((-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 + 4 * (u - 1) * A₁ * A₂ +
        (u - 1) ^ 2 * A₂ ^ 2) +
        (δX * Y + (2 * Z₀ - δZ) * δZ)) := by
  dsimp only
  have hF_eq : Ftilde = (H * (g * H - V ^ 2) / V) * (A₁ + A₂) := by
    rw [hsum]; symm
    calc (H * (g * H - V ^ 2) / V) * (V * Ftilde / (H * (g * H - V ^ 2)))
        = Ftilde * (H * (g * H - V ^ 2)) / (H * (g * H - V ^ 2)) := by
          field_simp [hH, hV, hsub]
      _ = Ftilde := mul_div_cancel_right₀ Ftilde (mul_ne_zero hH hsub)
  rw [hF_eq]; field_simp [hH, hV]; ring

lemma poly_pos_on_subcritical_interval {u u_max : ℝ}
    (hu_lo : 1 ≤ u) (hu_hi : u ≤ u_max) (hu_max : u_max < 2 + Real.sqrt 2) :
    let c_poly := min 2 (-2 * u_max ^ 2 + 8 * u_max - 4)
    0 < c_poly ∧ c_poly ≤ -2 * u ^ 2 + 8 * u - 4 := by
  dsimp only
  have hsq_max : (u_max - 2) ^ 2 < 2 := by
    rcases le_total u_max 2 with hle | hge
    · nlinarith only [hu_lo, hu_hi, hle]
    · have hpos : 0 ≤ u_max - 2 := by linarith only [hge]
      have hlt : u_max - 2 < Real.sqrt 2 := by linarith only [hu_max]
      have hsq : (u_max - 2) ^ 2 < (Real.sqrt 2) ^ 2 :=
        by nlinarith only [hpos, hlt, Real.sqrt_nonneg 2]
      rwa [Real.sq_sqrt (by norm_num)] at hsq
  have hc_max_pos : 0 < -2 * u_max ^ 2 + 8 * u_max - 4 := by
    have : -2 * u_max ^ 2 + 8 * u_max - 4 = 2 * (2 - (u_max - 2) ^ 2) := by ring
    linarith only [this, hsq_max]
  refine ⟨lt_min (by norm_num) hc_max_pos, ?_⟩
  rcases le_total u 2 with hle | hge
  · exact le_trans (min_le_left _ _) (by nlinarith only [hu_lo, hle])
  · exact le_trans (min_le_right _ _) (by nlinarith only [hge, hu_hi])

lemma negDef_of_topLeft_neg_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 1 0 = M 0 1) (h00 : M 0 0 < 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (w : Fin 2 → ℝ) :
    dotProduct w (M.mulVec w) ≤ 0 ∧ (w ≠ 0 → dotProduct w (M.mulVec w) < 0) := by
  have hquad : dotProduct w (M.mulVec w) =
      M 0 0 * w 0 ^ 2 + 2 * M 0 1 * w 0 * w 1 + M 1 1 * w 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
  have hsq_id : M 0 0 * (M 0 0 * w 0 ^ 2 + 2 * M 0 1 * w 0 * w 1 + M 1 1 * w 1 ^ 2) =
      (M 0 0 * w 0 + M 0 1 * w 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * w 1 ^ 2 := by ring
  have hrhs_nn : 0 ≤ (M 0 0 * w 0 + M 0 1 * w 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * w 1 ^ 2 := by
    have h1 := sq_nonneg (M 0 0 * w 0 + M 0 1 * w 1)
    have h2 := mul_nonneg hdet.le (sq_nonneg (w 1))
    linarith only [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [hquad]; by_contra hpos; push Not at hpos
    linarith only [hsq_id, hrhs_nn, mul_neg_of_neg_of_pos h00 hpos]
  · intro hw_ne; rw [hquad]
    have hw_or : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hw_ne; ext i; fin_cases i <;> simp [hboth.1, hboth.2]
    have hrhs_pos :
        0 < (M 0 0 * w 0 + M 0 1 * w 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * w 1 ^ 2 := by
      by_cases hw1 : w 1 = 0
      · rcases hw_or with hw0 | hw1'
        · simp only [hw1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact sq_pos_of_ne_zero (mul_ne_zero h00.ne hw0)
        · exact absurd hw1 hw1'
      · have h1 := sq_nonneg (M 0 0 * w 0 + M 0 1 * w 1)
        have h2 := mul_pos hdet (sq_pos_of_ne_zero hw1)
        linarith only [h1, h2]
    by_contra hge; push Not at hge
    linarith only [hsq_id, hrhs_pos, mul_nonpos_of_nonpos_of_nonneg h00.le hge]

lemma differentiableAt_deriv_lyapWeightQ_of_mem_Ioo {L g κ μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (_hL : 0 < L) (hμ : 0 < μ) (hκ : 0 < κ) (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hH_pos : ∀ t : ℝ, 0 < Hstar t) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    DifferentiableAt ℝ (deriv (lyapWeightQ g μ Hstar Vstar)) x := by
  obtain ⟨hH, hV, _, _, hmom⟩ := hSteady
  let rhs : ℝ → ℝ := fun t ↦
    (1 / (4 * μ)) *
      (Vstar t * deriv Vstar t + g * deriv Hstar t +
        frictionTerm κ μ (Hstar t) (Vstar t) / Hstar t) -
      deriv Hstar t * deriv Vstar t / Hstar t
  have heq_Ioo : EqOn (deriv (deriv Vstar)) rhs (Ioo 0 L) := fun t ht ↦ by
    have hm := hmom t (Ioo_subset_Icc_self ht)
    have hHVd := (((hH.differentiable two_ne_zero t).hasDerivAt).mul
      ((((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2.differentiable
        one_ne_zero t).hasDerivAt)).deriv
    rw [show (fun s ↦ Hstar s * deriv Vstar s) = Hstar * deriv Vstar from rfl, hHVd] at hm
    dsimp [rhs]; field_simp [hμ.ne', (hH_pos t).ne'] at hm ⊢; linarith only [hm]
  have hdH_cd1 : ContDiff ℝ 1 (deriv Hstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
  have hdV_cd1 : ContDiff ℝ 1 (deriv Vstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  have hrhs_cd1 : ContDiffAt ℝ 1 rhs x := by
    have hH1 : ContDiffAt ℝ 1 Hstar x := hH.contDiffAt.of_le one_le_two
    have hV1 : ContDiffAt ℝ 1 Vstar x := hV.contDiffAt.of_le one_le_two
    have hdH1 : ContDiffAt ℝ 1 (deriv Hstar) x := hdH_cd1.contDiffAt
    have hdV1 : ContDiffAt ℝ 1 (deriv Vstar) x := hdV_cd1.contDiffAt
    have hf1 : ContDiffAt ℝ 1 (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t)) x := by
      have hfeq : (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t)) =
          fun t ↦ κ * Vstar t / (1 + κ * Hstar t / (3 * μ)) := by
        ext t; exact frictionTerm_def κ μ (Hstar t) (Vstar t)
      rw [hfeq]
      have hHx_pos := hH_pos x
      have h3μ : (3 * μ : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hμ.ne'
      have hden_pos : 0 < 1 + κ * Hstar x / (3 * μ) := by positivity
      exact (contDiffAt_const.mul hV1).div
        (contDiffAt_const.add ((contDiffAt_const.mul hH1).div contDiffAt_const h3μ))
        hden_pos.ne'
    dsimp [rhs]
    exact (contDiffAt_const.mul
      (((hV1.mul hdV1).add (contDiffAt_const.mul hdH1)).add
        (hf1.div hH1 (hH_pos x).ne'))).sub ((hdH1.mul hdV1).div hH1 (hH_pos x).ne')
  have hddV_cd1 : ContDiffAt ℝ 1 (deriv (deriv Vstar)) x :=
    hrhs_cd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heq_Ioo)
  have hdq1_all : Differentiable ℝ (lyapTildeQ1 g μ Hstar Vstar) :=
    (contDiff_const.sub ((contDiff_const.mul ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2).div
      (hH.of_le one_le_two) fun t ↦ (hH_pos t).ne')).differentiable one_ne_zero
  have hmat : lyapWeightQ g μ Hstar Vstar = fun s ↦
      (g + μ * lyapTildeQ1 g μ Hstar Vstar s) •
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 + μ) * Hstar s) • !![0, 0; 0, 1] := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp [lyapWeightQ_def, lyapTildeQ2_def]; ring
  rw [hmat]
  have hdQ_formula : deriv (fun s ↦
      (g + μ * lyapTildeQ1 g μ Hstar Vstar s) •
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 + μ) * Hstar s) • !![0, 0; 0, 1]) = fun t ↦
      (-4 * μ * (1 + μ) * (deriv (deriv Vstar) t * Hstar t - deriv Vstar t * deriv Hstar t) /
        Hstar t ^ 2) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 + μ) * deriv Hstar t) • !![0, 0; 0, 1] := by
    funext t
    have hq1_d : HasDerivAt (fun s ↦ g + μ * lyapTildeQ1 g μ Hstar Vstar s)
        (μ * deriv (lyapTildeQ1 g μ Hstar Vstar) t) t := by
      convert (hasDerivAt_const t g).add ((hdq1_all t).hasDerivAt.const_mul μ) using 1
      ring
    have hq2_d : HasDerivAt (fun s ↦ (1 + μ) * Hstar s) ((1 + μ) * deriv Hstar t) t :=
      (hH.differentiable two_ne_zero t).hasDerivAt.const_mul (1 + μ)
    have hderiv_eq : deriv (fun s ↦
        (g + μ * lyapTildeQ1 g μ Hstar Vstar s) •
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        ((1 + μ) * Hstar s) • !![0, 0; 0, 1]) t =
        (μ * deriv (lyapTildeQ1 g μ Hstar Vstar) t) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        ((1 + μ) * deriv Hstar t) • !![0, 0; 0, 1] :=
      ((hq1_d.smul_const (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)).add
        (hq2_d.smul_const (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ))).deriv
    rw [hderiv_eq, deriv_lyapTildeQ1_eq (g := g) (μ := μ) hH hV (hH_pos t).ne']
    congr 1; congr 1
    field_simp [(hH_pos t).ne']; ring
  rw [hdQ_formula]
  have hddV_diff : DifferentiableAt ℝ (deriv (deriv Vstar)) x :=
    hddV_cd1.differentiableAt one_ne_zero
  have hdV_diff : DifferentiableAt ℝ (deriv Vstar) x := hdV_cd1.differentiable one_ne_zero x
  have hdH_diff : DifferentiableAt ℝ (deriv Hstar) x := hdH_cd1.differentiable one_ne_zero x
  have hH_diff : DifferentiableAt ℝ Hstar x := hH.differentiable two_ne_zero x
  exact ((((hddV_diff.mul hH_diff).sub (hdV_diff.mul hdH_diff)).const_mul
    (-4 * μ * (1 + μ))).div (hH_diff.pow 2) (pow_ne_zero 2 (hH_pos x).ne')).smul_const _
    |>.add ((hdH_diff.const_mul (1 + μ)).smul_const _)

end Papers.arxiv_2603_06411

end
