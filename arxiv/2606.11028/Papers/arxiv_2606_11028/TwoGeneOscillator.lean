module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11028.LogisticDefs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Two-Gene Logistic Oscillator: Global Stability and Absence of Hopf Bifurcation

This module formalizes the two-gene negative-feedback logistic oscillator from Ismail Belgacem,
*Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill Functions*
(`arXiv:2606.11028`), establishing its standard-sigmoid representation, Jacobian eigenstructure,
absence of Hopf bifurcations, forward invariance and finite-time entry into the bounding box
$[0, \kappa_1/\gamma_1] \times [0, \kappa_2/\gamma_2]$, and global asymptotic stability via an
explicit convex Bregman–Lyapunov functional, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set MeasureTheory
open scoped Topology

/-! ### Parameters, Vector Field, and Standard Sigmoid Form -/

/-- Positive biological parameters for the two-gene negative-feedback logistic oscillator. -/
structure OscillatorParams where
  /-- Maximal production rate of gene 1. -/
  κ₁ : ℝ
  /-- Maximal production rate of gene 2. -/
  κ₂ : ℝ
  /-- Degradation rate of gene 1. -/
  γ₁ : ℝ
  /-- Degradation rate of gene 2. -/
  γ₂ : ℝ
  /-- Common logistic steepness parameter. -/
  lam : ℝ
  /-- Activation threshold of gene 1 on gene 2. -/
  θ₁ : ℝ
  /-- Repression threshold of gene 2 on gene 1. -/
  θ₂ : ℝ
  /-- Positivity of `κ₁`. -/
  hκ₁ : 0 < κ₁
  /-- Positivity of `κ₂`. -/
  hκ₂ : 0 < κ₂
  /-- Positivity of `γ₁`. -/
  hγ₁ : 0 < γ₁
  /-- Positivity of `γ₂`. -/
  hγ₂ : 0 < γ₂
  /-- Positivity of `lam`. -/
  hlam : 0 < lam
  /-- Positivity of `θ₁`. -/
  hθ₁ : 0 < θ₁
  /-- Positivity of `θ₂`. -/
  hθ₂ : 0 < θ₂

/-- Vector field of the two-gene logistic negative-feedback oscillator on $\mathbb{R}^2$. -/
noncomputable def oscillatorField (p : OscillatorParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1,
   p.κ₂ * logisticPos x.1 p.θ₁ p.lam - p.γ₂ * x.2)

theorem oscillatorField_def (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorField p x =
      (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1,
       p.κ₂ * logisticPos x.1 p.θ₁ p.lam - p.γ₂ * x.2) := by
  rfl

@[simp]
theorem oscillatorField_fst (p : OscillatorParams) (x : ℝ × ℝ) :
    (oscillatorField p x).1 = p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1 := by
  rfl

@[simp]
theorem oscillatorField_snd (p : OscillatorParams) (x : ℝ × ℝ) :
    (oscillatorField p x).2 = p.κ₂ * logisticPos x.1 p.θ₁ p.lam - p.γ₂ * x.2 := by
  rfl

/-- Scalar fixed-point map $T(x_1) = (\kappa_1/\gamma_1) f^-((\kappa_2/\gamma_2) f^+(x_1))$
obtained by eliminating $x_2$ from the steady-state equations. -/
noncomputable def oscillatorMap (p : OscillatorParams) (x₁ : ℝ) : ℝ :=
  (p.κ₁ / p.γ₁) * logisticNeg ((p.κ₂ / p.γ₂) * logisticPos x₁ p.θ₁ p.lam) p.θ₂ p.lam

theorem oscillatorMap_def (p : OscillatorParams) (x₁ : ℝ) :
    oscillatorMap p x₁ =
      (p.κ₁ / p.γ₁) * logisticNeg ((p.κ₂ / p.γ₂) * logisticPos x₁ p.θ₁ p.lam) p.θ₂ p.lam := by
  rfl

/-- Reduction of the two-gene oscillator vector field to the parameter-free standard sigmoid
`Real.sigmoid` with affine arguments $\lambda(\theta_2 - x_2)$ and $\lambda(x_1 - \theta_1)$. -/
theorem oscillatorField_eq_standard_sigmoid (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorField p x =
      (p.κ₁ * Real.sigmoid (p.lam * (p.θ₂ - x.2)) - p.γ₁ * x.1,
       p.κ₂ * Real.sigmoid (p.lam * (x.1 - p.θ₁)) - p.γ₂ * x.2) := by
  rw [oscillatorField_def, logisticNeg_def, logisticPos_def]

/-! ### Existence and Uniqueness of the Positive Equilibrium -/

/-- The reduced scalar steady-state map `oscillatorMap p` is strictly decreasing on $\mathbb{R}$. -/
theorem oscillatorMap_strictAnti (p : OscillatorParams) : StrictAnti (oscillatorMap p) := by
  intro a b hab
  rw [oscillatorMap_def, oscillatorMap_def]
  have h1 := logisticPos_strictMono (θ := p.θ₁) p.hlam hab
  have h2 := mul_lt_mul_of_pos_left h1 (div_pos p.hκ₂ p.hγ₂)
  have h3 := logisticNeg_strictAnti (θ := p.θ₂) p.hlam h2
  exact mul_lt_mul_of_pos_left h3 (div_pos p.hκ₁ p.hγ₁)

/-- Characterization of equilibria of the two-gene oscillator in terms of `oscillatorMap`. -/
theorem oscillatorField_eq_zero_iff (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorField p x = 0 ↔
      x.1 = oscillatorMap p x.1 ∧ x.2 = (p.κ₂ / p.γ₂) * logisticPos x.1 p.θ₁ p.lam := by
  rw [oscillatorField_def, Prod.mk_eq_zero, oscillatorMap_def]
  have hγ₁ : p.γ₁ ≠ 0 := ne_of_gt p.hγ₁
  have hγ₂ : p.γ₂ ≠ 0 := ne_of_gt p.hγ₂
  constructor
  · rintro ⟨h1, h2⟩
    have hx₂ : x.2 = (p.κ₂ / p.γ₂) * logisticPos x.1 p.θ₁ p.lam := by
      rw [div_mul_eq_mul_div, eq_div_iff hγ₂]
      linarith
    refine ⟨?_, hx₂⟩
    rw [hx₂] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hγ₁]
    linarith
  · rintro ⟨hx₁, hx₂⟩
    constructor
    · rw [hx₁, hx₂, ← mul_assoc, mul_div_cancel₀ _ hγ₁, sub_self]
    · rw [hx₂, ← mul_assoc, mul_div_cancel₀ _ hγ₂, sub_self]

/-- The two-gene logistic oscillator possesses a unique equilibrium in $\mathbb{R}^2$. -/
theorem existsUnique_oscillatorEquilibrium (p : OscillatorParams) :
    ∃! x : ℝ × ℝ, oscillatorField p x = 0 := by
  let g : ℝ → ℝ := fun u ↦ oscillatorMap p u - u
  have hg_cont : Continuous g := by
    have hmap : Continuous (oscillatorMap p) :=
      continuous_const.mul ((contDiff_logisticNeg p.θ₂ p.lam).continuous.comp
        (continuous_const.mul (contDiff_logisticPos p.θ₁ p.lam).continuous))
    exact hmap.sub continuous_id
  have hg_anti : StrictAnti g := fun a b hab ↦
    sub_lt_sub (oscillatorMap_strictAnti p hab) hab
  have h0_pos : 0 < g 0 := by
    change 0 < oscillatorMap p 0 - 0
    rw [sub_zero, oscillatorMap_def]
    exact mul_pos (div_pos p.hκ₁ p.hγ₁) (logisticNeg_pos _ _ _)
  have hhi_neg : g (p.κ₁ / p.γ₁) < 0 := by
    change oscillatorMap p (p.κ₁ / p.γ₁) - p.κ₁ / p.γ₁ < 0
    rw [oscillatorMap_def]
    have hlt := logisticNeg_lt_one
      ((p.κ₂ / p.γ₂) * logisticPos (p.κ₁ / p.γ₁) p.θ₁ p.lam) p.θ₂ p.lam
    nlinarith [div_pos p.hκ₁ p.hγ₁]
  have h0_le : (0 : ℝ) ≤ p.κ₁ / p.γ₁ := le_of_lt (div_pos p.hκ₁ p.hγ₁)
  obtain ⟨x₁, _, hx₁⟩ := intermediate_value_Icc' h0_le hg_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (g (p.κ₁ / p.γ₁)) (g 0) from ⟨le_of_lt hhi_neg, le_of_lt h0_pos⟩)
  have hx₁_eq : x₁ = oscillatorMap p x₁ := by
    change oscillatorMap p x₁ - x₁ = 0 at hx₁
    linarith
  let xstar : ℝ × ℝ := (x₁, (p.κ₂ / p.γ₂) * logisticPos x₁ p.θ₁ p.lam)
  refine ⟨xstar, (oscillatorField_eq_zero_iff p xstar).mpr ⟨hx₁_eq, rfl⟩, ?_⟩
  intro y hy
  rcases (oscillatorField_eq_zero_iff p y).mp hy with ⟨hy₁, hy₂⟩
  have hgy : g y.1 = 0 := by
    change oscillatorMap p y.1 - y.1 = 0
    linarith
  have hy₁_eq : y.1 = x₁ := hg_anti.injective (hgy.trans hx₁.symm)
  ext
  · exact hy₁_eq
  · rw [hy₂, hy₁_eq]

/-- The unique equilibrium point $\mathbf{x}^* = (x_1^*, x_2^*)$ of the two-gene oscillator. -/
noncomputable def oscillatorEquilibrium (p : OscillatorParams) : ℝ × ℝ :=
  Classical.choose (existsUnique_oscillatorEquilibrium p)

/-- The equilibrium `oscillatorEquilibrium p` satisfies `oscillatorField p x* = 0`. -/
theorem oscillatorEquilibrium_spec (p : OscillatorParams) :
    oscillatorField p (oscillatorEquilibrium p) = 0 :=
  (Classical.choose_spec (existsUnique_oscillatorEquilibrium p)).1

/-- Any zero of `oscillatorField p` equals `oscillatorEquilibrium p`. -/
theorem eq_oscillatorEquilibrium_of_field_eq_zero {p : OscillatorParams} {x : ℝ × ℝ}
    (hx : oscillatorField p x = 0) : x = oscillatorEquilibrium p :=
  (Classical.choose_spec (existsUnique_oscillatorEquilibrium p)).2 x hx

/-- The unique equilibrium lies strictly in the interior of the bounding box
$(0, \kappa_1/\gamma_1) \times (0, \kappa_2/\gamma_2)$. -/
theorem oscillatorEquilibrium_mem_box_interior (p : OscillatorParams) :
    oscillatorEquilibrium p ∈ Ioo 0 (p.κ₁ / p.γ₁) ×ˢ Ioo 0 (p.κ₂ / p.γ₂) := by
  have hspec := (oscillatorField_eq_zero_iff p (oscillatorEquilibrium p)).mp
    (oscillatorEquilibrium_spec p)
  have hρ₁ : 0 < p.κ₁ / p.γ₁ := div_pos p.hκ₁ p.hγ₁
  have hρ₂ : 0 < p.κ₂ / p.γ₂ := div_pos p.hκ₂ p.hγ₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hspec.1, oscillatorMap_def]; exact mul_pos hρ₁ (logisticNeg_pos _ _ _)
  · rw [hspec.1, oscillatorMap_def]
    nlinarith [logisticNeg_lt_one
      ((p.κ₂ / p.γ₂) * logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam) p.θ₂ p.lam]
  · rw [hspec.2]; exact mul_pos hρ₂ (logisticPos_pos _ _ _)
  · rw [hspec.2]; nlinarith [logisticPos_lt_one (oscillatorEquilibrium p).1 p.θ₁ p.lam]

/-! ### Jacobian Matrix, Fréchet Derivative, Eigenstructure, and Absence of Hopf Bifurcation -/

/-- The $2 \times 2$ Jacobian matrix of the two-gene oscillator at `x`. -/
noncomputable def oscillatorJacobian (p : OscillatorParams) (x : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-p.γ₁, p.κ₁ * deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2],
    ![p.κ₂ * deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1, -p.γ₂]]

theorem oscillatorJacobian_def (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorJacobian p x =
      ![![-p.γ₁, p.κ₁ * deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2],
        ![p.κ₂ * deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1, -p.γ₂]] := by
  rfl

/-- The continuous linear map on $\mathbb{R}^2$ corresponding to `oscillatorJacobian p x`. -/
noncomputable def oscillatorFDeriv (p : OscillatorParams) (x : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((p.κ₁ * deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      p.γ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((p.κ₂ * deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      p.γ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Action of `oscillatorFDeriv p x` expressed directly via the entries of
`oscillatorJacobian p x`. -/
theorem oscillatorFDeriv_apply (p : OscillatorParams) (x v : ℝ × ℝ) :
    oscillatorFDeriv p x v =
      (oscillatorJacobian p x 0 0 * v.1 + oscillatorJacobian p x 0 1 * v.2,
       oscillatorJacobian p x 1 0 * v.1 + oscillatorJacobian p x 1 1 * v.2) := by
  change (p.κ₁ * deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2 * v.2 - p.γ₁ * v.1,
      p.κ₂ * deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1 * v.1 - p.γ₂ * v.2) = _
  rw [oscillatorJacobian_def]
  ext <;> simp <;> ring

/-- The Fréchet derivative of `oscillatorField p` at `x` is `oscillatorFDeriv p x`. -/
theorem hasFDerivAt_oscillatorField (p : OscillatorParams) (x : ℝ × ℝ) :
    HasFDerivAt (oscillatorField p) (oscillatorFDeriv p x) x := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ p.κ₁ * logisticNeg z.2 p.θ₂ p.lam - p.γ₁ * z.1)
      ((p.κ₁ * deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        p.γ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have hneg : HasDerivAt (fun t ↦ logisticNeg t p.θ₂ p.lam)
        (deriv (fun t ↦ logisticNeg t p.θ₂ p.lam) x.2) x.2 := by
      rw [deriv_logisticNeg]; exact hasDerivAt_logisticNeg x.2 p.θ₂ p.lam
    have ha := (hneg.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).const_mul p.κ₁
    have hb := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul p.γ₁
    rw [mul_smul]
    exact ha.fun_sub hb
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ p.κ₂ * logisticPos z.1 p.θ₁ p.lam - p.γ₂ * z.2)
      ((p.κ₂ * deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        p.γ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have hpos : HasDerivAt (fun t ↦ logisticPos t p.θ₁ p.lam)
        (deriv (fun t ↦ logisticPos t p.θ₁ p.lam) x.1) x.1 := by
      rw [deriv_logisticPos]; exact hasDerivAt_logisticPos x.1 p.θ₁ p.lam
    have ha := (hpos.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).const_mul p.κ₂
    have hb := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul p.γ₂
    rw [mul_smul]
    exact ha.fun_sub hb
  exact h1.prodMk h2

/-- The trace of the Jacobian is identically $-(\gamma_1 + \gamma_2)$. -/
theorem trace_oscillatorJacobian (p : OscillatorParams) (x : ℝ × ℝ) :
    Matrix.trace (oscillatorJacobian p x) = -(p.γ₁ + p.γ₂) := by
  rw [Matrix.trace_fin_two, oscillatorJacobian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The trace of the Jacobian is strictly negative everywhere on $\mathbb{R}^2$. -/
theorem trace_oscillatorJacobian_neg (p : OscillatorParams) (x : ℝ × ℝ) :
    Matrix.trace (oscillatorJacobian p x) < 0 := by
  rw [trace_oscillatorJacobian]
  linarith [p.hγ₁, p.hγ₂]

/-- The partial-derivative divergence of `oscillatorField p` equals $-(\gamma_1 + \gamma_2) < 0$
everywhere on $\mathbb{R}^2$. -/
theorem oscillatorField_divergence (p : OscillatorParams) (x : ℝ × ℝ) :
    deriv (fun u ↦ (oscillatorField p (u, x.2)).1) x.1 +
      deriv (fun v ↦ (oscillatorField p (x.1, v)).2) x.2 = -(p.γ₁ + p.γ₂) := by
  have hd1 : HasDerivAt (fun u ↦ p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * u) (-p.γ₁) x.1 := by
    simpa using ((hasDerivAt_id x.1).const_mul p.γ₁).const_sub
      (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam)
  have hd2 : HasDerivAt (fun v ↦ p.κ₂ * logisticPos x.1 p.θ₁ p.lam - p.γ₂ * v) (-p.γ₂) x.2 := by
    simpa using ((hasDerivAt_id x.2).const_mul p.γ₂).const_sub
      (p.κ₂ * logisticPos x.1 p.θ₁ p.lam)
  simp only [oscillatorField_fst, oscillatorField_snd]
  rw [hd1.deriv, hd2.deriv]
  ring

/-- Closed-form expression for the Jacobian determinant using the self-referential logistic
derivatives. -/
theorem det_oscillatorJacobian (p : OscillatorParams) (x : ℝ × ℝ) :
    Matrix.det (oscillatorJacobian p x) =
      p.γ₁ * p.γ₂ +
        p.κ₁ * p.κ₂ * p.lam ^ 2 *
          logisticNeg x.2 p.θ₂ p.lam * (1 - logisticNeg x.2 p.θ₂ p.lam) *
          logisticPos x.1 p.θ₁ p.lam * (1 - logisticPos x.1 p.θ₁ p.lam) := by
  rw [Matrix.det_fin_two, oscillatorJacobian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [deriv_logisticNeg, deriv_logisticPos]
  ring

/-- The Jacobian determinant strictly exceeds $\gamma_1 \gamma_2$. -/
theorem gamma_mul_lt_det_oscillatorJacobian (p : OscillatorParams) (x : ℝ × ℝ) :
    p.γ₁ * p.γ₂ < Matrix.det (oscillatorJacobian p x) := by
  rw [det_oscillatorJacobian]
  have h1 := p.hκ₁; have h2 := p.hκ₂; have h3 : 0 < p.lam ^ 2 := sq_pos_of_pos p.hlam
  have h4 := logisticNeg_pos x.2 p.θ₂ p.lam
  have h5 : 0 < 1 - logisticNeg x.2 p.θ₂ p.lam := sub_pos.mpr (logisticNeg_lt_one _ _ _)
  have h6 := logisticPos_pos x.1 p.θ₁ p.lam
  have h7 : 0 < 1 - logisticPos x.1 p.θ₁ p.lam := sub_pos.mpr (logisticPos_lt_one _ _ _)
  have hprod : 0 < p.κ₁ * p.κ₂ * p.lam ^ 2 *
      logisticNeg x.2 p.θ₂ p.lam * (1 - logisticNeg x.2 p.θ₂ p.lam) *
      logisticPos x.1 p.θ₁ p.lam * (1 - logisticPos x.1 p.θ₁ p.lam) := by positivity
  linarith

/-- The Jacobian determinant is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem det_oscillatorJacobian_pos (p : OscillatorParams) (x : ℝ × ℝ) :
    0 < Matrix.det (oscillatorJacobian p x) :=
  lt_trans (mul_pos p.hγ₁ p.hγ₂) (gamma_mul_lt_det_oscillatorJacobian p x)

private theorem charPoly_re_im (p : OscillatorParams) (x : ℝ × ℝ) {μ : ℂ}
    (hμ : (μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ) = 0) :
    let T : ℝ := Matrix.trace (oscillatorJacobian p x)
    let D : ℝ := Matrix.det (oscillatorJacobian p x)
    μ.re ^ 2 - μ.im ^ 2 - T * μ.re + D = 0 ∧ μ.im * (2 * μ.re - T) = 0 := by
  intro T D
  have hpoly : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 := by
    rw [← hμ]
    change (μ ^ 2 - ((Matrix.trace (oscillatorJacobian p x) : ℝ) : ℂ) * μ +
      ((Matrix.det (oscillatorJacobian p x) : ℝ) : ℂ)) = _
    rw [trace_oscillatorJacobian, det_oscillatorJacobian, oscillatorJacobian_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [deriv_logisticNeg, deriv_logisticPos]
    push_cast
    ring
  constructor
  · have h := congr_arg Complex.re hpoly
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, sq] at h
    linarith
  · have h := congr_arg Complex.im hpoly
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, sq] at h
    linarith

/-- Every complex root of the characteristic polynomial of `oscillatorJacobian p x` has strictly
negative real part (Routh–Hurwitz criterion). -/
theorem oscillator_charPoly_root_re_neg (p : OscillatorParams) (x : ℝ × ℝ) {μ : ℂ}
    (hμ : (μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ) = 0) :
    μ.re < 0 := by
  rcases charPoly_re_im p x hμ with ⟨hre, him⟩
  have hT := trace_oscillatorJacobian_neg p x
  have hD := det_oscillatorJacobian_pos p x
  by_cases hb : μ.im = 0
  · rw [hb] at hre
    by_contra hge
    push Not at hge
    have hTnn : 0 ≤ -Matrix.trace (oscillatorJacobian p x) := by linarith
    nlinarith [sq_nonneg μ.re, mul_nonneg hTnn hge]
  · have h2 := (mul_eq_zero.mp him).resolve_left hb
    linarith

/-- When the discriminant $\Delta = (\mathrm{tr}\,J)^2 - 4 \det J < 0$, every root of the
characteristic polynomial is non-real with real part $-(\gamma_1 + \gamma_2)/2$ (damped
oscillations). -/
theorem oscillator_damped_oscillation_roots (p : OscillatorParams) (x : ℝ × ℝ) {μ : ℂ}
    (hμ : (μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ) = 0)
    (hΔ : (Matrix.trace (oscillatorJacobian p x)) ^ 2 -
      4 * Matrix.det (oscillatorJacobian p x) < 0) :
    μ.re = -(p.γ₁ + p.γ₂) / 2 ∧ μ.im ≠ 0 := by
  rcases charPoly_re_im p x hμ with ⟨hre, him⟩
  have hb : μ.im ≠ 0 := by
    intro hb0
    rw [hb0] at hre
    nlinarith [sq_nonneg (2 * μ.re - Matrix.trace (oscillatorJacobian p x))]
  have h2 := (mul_eq_zero.mp him).resolve_left hb
  refine ⟨?_, hb⟩
  have hTval := trace_oscillatorJacobian p x
  linarith

/-- Every complex eigenvalue of `oscillatorJacobian p x` is a root of its characteristic
polynomial. -/
theorem oscillator_hasEigenvalue_charPoly (p : OscillatorParams) (x : ℝ × ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((oscillatorJacobian p x).map Complex.ofReal)) μ) :
    (μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ) = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eq : Matrix.toLin' ((oscillatorJacobian p x).map Complex.ofReal) v = μ • v :=
    hv.apply_eq_smul
  have h0 : (-(p.γ₁ : ℂ)) * v 0 + (oscillatorJacobian p x 0 1 : ℂ) * v 1 = μ * v 0 := by
    have h := congr_fun hv_eq 0
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    have h00 : oscillatorJacobian p x 0 0 = -p.γ₁ := by rw [oscillatorJacobian_def]; rfl
    rw [h00, Complex.ofReal_neg] at h
    exact h
  have h1 : (oscillatorJacobian p x 1 0 : ℂ) * v 0 + (-(p.γ₂ : ℂ)) * v 1 = μ * v 1 := by
    have h := congr_fun hv_eq 1
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    have h11 : oscillatorJacobian p x 1 1 = -p.γ₂ := by rw [oscillatorJacobian_def]; rfl
    rw [h11, Complex.ofReal_neg] at h
    exact h
  have heq0 : ((μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ)) * v 0 = 0 := by
    linear_combination (μ + p.γ₂) * (-h0) + (oscillatorJacobian p x 0 1 : ℂ) * (-h1)
  have heq1 : ((μ + p.γ₁) * (μ + p.γ₂) -
      (oscillatorJacobian p x 0 1 : ℂ) * (oscillatorJacobian p x 1 0 : ℂ)) * v 1 = 0 := by
    linear_combination (oscillatorJacobian p x 1 0 : ℂ) * (-h0) + (μ + p.γ₁) * (-h1)
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hv_ne; ext i; fin_cases i
      · exact hv0
      · exact hv1
    exact (mul_eq_zero.mp heq1).resolve_right hv1
  · exact (mul_eq_zero.mp heq0).resolve_right hv0

/-- Every complex eigenvalue of `oscillatorJacobian p x` has strictly negative real part. -/
theorem oscillator_eigenvalue_re_neg (p : OscillatorParams) (x : ℝ × ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((oscillatorJacobian p x).map Complex.ofReal)) μ) :
    μ.re < 0 :=
  oscillator_charPoly_root_re_neg p x (oscillator_hasEigenvalue_charPoly p x hμ)

/-- No choice of positive parameters can make the Jacobian trace vanish (ruling out Hopf
bifurcations). -/
theorem oscillator_no_hopf_trace_ne_zero (p : OscillatorParams) (x : ℝ × ℝ) :
    Matrix.trace (oscillatorJacobian p x) ≠ 0 :=
  ne_of_lt (trace_oscillatorJacobian_neg p x)

/-- The Jacobian never possesses a purely imaginary eigenvalue `ω * I`. -/
theorem oscillator_no_purely_imaginary_eigenvalue (p : OscillatorParams) (x : ℝ × ℝ) (ω : ℝ) :
    ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((oscillatorJacobian p x).map Complex.ofReal)) (ω * Complex.I) := by
  intro h
  have hre := oscillator_eigenvalue_re_neg p x h
  simp at hre

/-! ### Global Well-Posedness, Forward Invariance, and Finite-Time Entry -/

/-- Global Lipschitz bound for `oscillatorField p` on $\mathbb{R}^2$. -/
theorem oscillatorField_lipschitz (p : OscillatorParams) :
    ∃ L : ℝ, 0 < L ∧ ∀ u v : ℝ × ℝ,
      ‖oscillatorField p u - oscillatorField p v‖ ≤ L * ‖u - v‖ := by
  let L : ℝ := max (p.γ₁ + p.κ₁ * (p.lam / 4)) (p.γ₂ + p.κ₂ * (p.lam / 4))
  have hL : 0 < L := lt_of_lt_of_le
    (by have h1 := p.hγ₁; have h2 := p.hκ₁; have h3 := p.hlam; positivity) (le_max_left _ _)
  refine ⟨L, hL, fun u v ↦ ?_⟩
  rw [Prod.norm_def]
  have h1 : |u.1 - v.1| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (u - v)
  have h2 : |u.2 - v.2| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (u - v)
  have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
  apply max_le
  · rw [Prod.fst_sub, oscillatorField_fst, oscillatorField_fst, Real.norm_eq_abs]
    have hsplit : p.κ₁ * logisticNeg u.2 p.θ₂ p.lam - p.γ₁ * u.1 -
        (p.κ₁ * logisticNeg v.2 p.θ₂ p.lam - p.γ₁ * v.1) =
        p.κ₁ * (logisticNeg u.2 p.θ₂ p.lam - logisticNeg v.2 p.θ₂ p.lam) -
          p.γ₁ * (u.1 - v.1) := by ring
    rw [hsplit]
    have htri : |p.κ₁ * (logisticNeg u.2 p.θ₂ p.lam - logisticNeg v.2 p.θ₂ p.lam) -
        p.γ₁ * (u.1 - v.1)| ≤
        p.κ₁ * |logisticNeg u.2 p.θ₂ p.lam - logisticNeg v.2 p.θ₂ p.lam| + p.γ₁ * |u.1 - v.1| := by
      simpa [abs_mul, abs_of_pos p.hκ₁, abs_of_pos p.hγ₁] using abs_sub
        (p.κ₁ * (logisticNeg u.2 p.θ₂ p.lam - logisticNeg v.2 p.θ₂ p.lam)) (p.γ₁ * (u.1 - v.1))
    have hneg := abs_logisticNeg_sub_le (θ := p.θ₂) (le_of_lt p.hlam) u.2 v.2
    have hneg' : |logisticNeg u.2 p.θ₂ p.lam - logisticNeg v.2 p.θ₂ p.lam| ≤
        (p.lam / 4) * ‖u - v‖ :=
      le_trans hneg (mul_le_mul_of_nonneg_left h2 (by linarith [p.hlam]))
    have hle : p.γ₁ + p.κ₁ * (p.lam / 4) ≤ L := le_max_left _ _
    nlinarith [p.hκ₁, p.hγ₁]
  · rw [Prod.snd_sub, oscillatorField_snd, oscillatorField_snd, Real.norm_eq_abs]
    have hsplit : p.κ₂ * logisticPos u.1 p.θ₁ p.lam - p.γ₂ * u.2 -
        (p.κ₂ * logisticPos v.1 p.θ₁ p.lam - p.γ₂ * v.2) =
        p.κ₂ * (logisticPos u.1 p.θ₁ p.lam - logisticPos v.1 p.θ₁ p.lam) -
          p.γ₂ * (u.2 - v.2) := by ring
    rw [hsplit]
    have htri : |p.κ₂ * (logisticPos u.1 p.θ₁ p.lam - logisticPos v.1 p.θ₁ p.lam) -
        p.γ₂ * (u.2 - v.2)| ≤
        p.κ₂ * |logisticPos u.1 p.θ₁ p.lam - logisticPos v.1 p.θ₁ p.lam| + p.γ₂ * |u.2 - v.2| := by
      simpa [abs_mul, abs_of_pos p.hκ₂, abs_of_pos p.hγ₂] using abs_sub
        (p.κ₂ * (logisticPos u.1 p.θ₁ p.lam - logisticPos v.1 p.θ₁ p.lam)) (p.γ₂ * (u.2 - v.2))
    have hpos := abs_logisticPos_sub_le (θ := p.θ₁) (le_of_lt p.hlam) u.1 v.1
    have hpos' : |logisticPos u.1 p.θ₁ p.lam - logisticPos v.1 p.θ₁ p.lam| ≤
        (p.lam / 4) * ‖u - v‖ :=
      le_trans hpos (mul_le_mul_of_nonneg_left h1 (by linarith [p.hlam]))
    have hle : p.γ₂ + p.κ₂ * (p.lam / 4) ≤ L := le_max_right _ _
    nlinarith [p.hκ₂, p.hγ₂]

/-- Global existence and uniqueness (on `[0, ∞)`) of solutions to the two-gene oscillator ODE
from any initial state `x₀ : ℝ × ℝ`. -/
theorem oscillator_existsUnique_global_solution (p : OscillatorParams) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ y →
        EqOn y x (Ici 0) := by
  obtain ⟨L, _, hlip⟩ := oscillatorField_lipschitz p
  exact ODE.existsUnique_isGlobalODESolutionIci (f := fun _ ↦ oscillatorField p) (L := fun _ ↦ L)
    continuousOn_const (fun _ ↦ continuousOn_const) (fun _ _ u v ↦ hlip u v) x₀

private theorem hasDerivWithinAt_fst_of_oscillator {p : OscillatorParams} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (x s).1)
      (p.κ₁ * logisticNeg (x t).2 p.θ₂ p.lam - p.γ₁ * (x t).1) (Ici 0) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private theorem hasDerivWithinAt_snd_of_oscillator {p : OscillatorParams} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (x s).2)
      (p.κ₂ * logisticPos (x t).1 p.θ₁ p.lam - p.γ₂ * (x t).2) (Ici 0) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private theorem oscillator_global_bounds {p : OscillatorParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (min x₀.1 0 ≤ (x t).1 ∧ (x t).1 ≤ max x₀.1 (p.κ₁ / p.γ₁)) ∧
    (min x₀.2 0 ≤ (x t).2 ∧ (x t).2 ≤ max x₀.2 (p.κ₂ / p.γ₂)) := by
  have hc1 : ContinuousOn (fun s ↦ logisticNeg (x s).2 p.θ₂ p.lam) (Ici 0) :=
    (contDiff_logisticNeg p.θ₂ p.lam).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn hx.continuousOn)
  have hc2 : ContinuousOn (fun s ↦ logisticPos (x s).1 p.θ₁ p.lam) (Ici 0) :=
    (contDiff_logisticPos p.θ₁ p.lam).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hx.continuousOn)
  have h1 := scalar_ode_global_bounds_and_invariance p.hκ₁ p.hγ₁ hc1
    (fun s hs ↦ hasDerivWithinAt_fst_of_oscillator hx hs)
    (fun s _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩) ht
  have h2 := scalar_ode_global_bounds_and_invariance p.hκ₂ p.hγ₂ hc2
    (fun s hs ↦ hasDerivWithinAt_snd_of_oscillator hx hs)
    (fun s _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩) ht
  rw [hx.apply_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The closed bounding box $[0, \kappa_1/\gamma_1] \times [0, \kappa_2/\gamma_2]$ is forward
invariant under the two-gene oscillator flow. -/
theorem oscillator_box_forward_invariant (p : OscillatorParams) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    (hx₀ : x₀ ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂)) :
    ∀ t ≥ 0, x t ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂) := by
  intro t ht
  obtain ⟨h1, h2⟩ := oscillator_global_bounds hx ht
  rw [min_eq_right hx₀.1.1, max_eq_right hx₀.1.2] at h1
  rw [min_eq_right hx₀.2.1, max_eq_right hx₀.2.2] at h2
  exact ⟨h1, h2⟩

/-- Every trajectory of the two-gene oscillator on $\mathbb{R}^2$ enters the closed box
$[0, \kappa_1/\gamma_1] \times [0, \kappa_2/\gamma_2]$ in finite time and remains inside it. -/
theorem oscillator_finite_time_entry (p : OscillatorParams) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x) :
    ∃ T ≥ 0, ∀ t ≥ T, x t ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂) := by
  have hc1 : ContinuousOn (fun s ↦ logisticNeg (x s).2 p.θ₂ p.lam) (Ici 0) :=
    (contDiff_logisticNeg p.θ₂ p.lam).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn hx.continuousOn)
  have hc2 : ContinuousOn (fun s ↦ logisticPos (x s).1 p.θ₁ p.lam) (Ici 0) :=
    (contDiff_logisticPos p.θ₁ p.lam).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hx.continuousOn)
  obtain ⟨T₁, hT₁0, hT₁⟩ := scalar_ode_finite_time_entry p.hκ₁ p.hγ₁
    (logisticNeg_pos (max x₀.2 (p.κ₂ / p.γ₂)) p.θ₂ p.lam)
    (logisticNeg_lt_one (min x₀.2 0) p.θ₂ p.lam) hc1
    (fun s hs ↦ hasDerivWithinAt_fst_of_oscillator hx hs)
    (fun s hs ↦ (logisticNeg_strictAnti p.hlam).antitone (oscillator_global_bounds hx hs).2.2)
    (fun s hs ↦ (logisticNeg_strictAnti p.hlam).antitone (oscillator_global_bounds hx hs).2.1)
  obtain ⟨T₂, hT₂0, hT₂⟩ := scalar_ode_finite_time_entry p.hκ₂ p.hγ₂
    (logisticPos_pos (min x₀.1 0) p.θ₁ p.lam)
    (logisticPos_lt_one (max x₀.1 (p.κ₁ / p.γ₁)) p.θ₁ p.lam) hc2
    (fun s hs ↦ hasDerivWithinAt_snd_of_oscillator hx hs)
    (fun s hs ↦ (logisticPos_strictMono p.hlam).monotone (oscillator_global_bounds hx hs).1.1)
    (fun s hs ↦ (logisticPos_strictMono p.hlam).monotone (oscillator_global_bounds hx hs).1.2)
  refine ⟨max T₁ T₂, le_trans hT₁0 (le_max_left _ _), fun t ht ↦ ?_⟩
  exact ⟨hT₁ t (le_trans (le_max_left _ _) ht), hT₂ t (le_trans (le_max_right _ _) ht)⟩

/-! ### Convex Bregman–Lyapunov Functional and Global Asymptotic Stability -/

/-- One-dimensional Bregman divergence of the convex antiderivative `logisticPosAntideriv`:
$B_{\theta,\lambda}(u, u_0) = F^+(u) - F^+(u_0) - f^+(u_0)(u - u_0)$. -/
noncomputable def logisticBregman (u u₀ θ lam : ℝ) : ℝ :=
  logisticPosAntideriv u θ lam - logisticPosAntideriv u₀ θ lam -
    logisticPos u₀ θ lam * (u - u₀)

theorem logisticBregman_def (u u₀ θ lam : ℝ) :
    logisticBregman u u₀ θ lam =
      logisticPosAntideriv u θ lam - logisticPosAntideriv u₀ θ lam -
        logisticPos u₀ θ lam * (u - u₀) := by
  rfl

@[simp]
theorem logisticBregman_self (u₀ θ lam : ℝ) : logisticBregman u₀ u₀ θ lam = 0 := by
  rw [logisticBregman_def]; ring

/-- Derivative of `logisticBregman` with respect to its first argument. -/
theorem hasDerivAt_logisticBregman {u u₀ θ lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t ↦ logisticBregman t u₀ θ lam)
      (logisticPos u θ lam - logisticPos u₀ θ lam) u := by
  have hfn : (fun t ↦ logisticBregman t u₀ θ lam) =
      fun t ↦ logisticPosAntideriv t θ lam - logisticPosAntideriv u₀ θ lam -
        logisticPos u₀ θ lam * (t - u₀) :=
    funext fun t ↦ logisticBregman_def t u₀ θ lam
  rw [hfn]
  have h1 := (hasDerivAt_logisticPosAntideriv (x := u) (θ := θ) hlam).sub_const
    (logisticPosAntideriv u₀ θ lam)
  have h2 : HasDerivAt (fun t ↦ logisticPos u₀ θ lam * (t - u₀)) (logisticPos u₀ θ lam) u := by
    simpa using ((hasDerivAt_id u).sub_const u₀).const_mul (logisticPos u₀ θ lam)
  exact h1.sub h2

/-- `logisticBregman u u₀ θ lam` is strictly positive whenever `u ≠ u₀` and `lam > 0`. -/
theorem logisticBregman_pos_of_ne {u u₀ θ lam : ℝ} (hlam : 0 < lam) (hne : u ≠ u₀) :
    0 < logisticBregman u u₀ θ lam := by
  have hdiff : ∀ t, HasDerivAt (fun s ↦ logisticBregman s u₀ θ lam)
      (logisticPos t θ lam - logisticPos u₀ θ lam) t :=
    fun _ ↦ hasDerivAt_logisticBregman (ne_of_gt hlam)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s ↦ logisticBregman s u₀ θ lam)
      (fun s ↦ logisticPos s θ lam - logisticPos u₀ θ lam) hlt
      (fun s _ ↦ (hdiff s).continuousAt.continuousWithinAt) (fun s _ ↦ hdiff s)
    rw [logisticBregman_self, zero_sub] at hmv
    have hval := ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hmv).symm
    nlinarith [sub_pos.mpr hlt, sub_neg.mpr (logisticPos_strictMono (θ := θ) hlam hc.2)]
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s ↦ logisticBregman s u₀ θ lam)
      (fun s ↦ logisticPos s θ lam - logisticPos u₀ θ lam) hgt
      (fun s _ ↦ (hdiff s).continuousAt.continuousWithinAt) (fun s _ ↦ hdiff s)
    rw [logisticBregman_self, sub_zero] at hmv
    have hval := ((eq_div_iff (ne_of_gt (sub_pos.mpr hgt))).mp hmv).symm
    nlinarith [sub_pos.mpr hgt, sub_pos.mpr (logisticPos_strictMono (θ := θ) hlam hc.1)]

/-- `logisticBregman u u₀ θ lam` is non-negative for all `u` when `lam > 0`. -/
theorem logisticBregman_nonneg {u u₀ θ lam : ℝ} (hlam : 0 < lam) :
    0 ≤ logisticBregman u u₀ θ lam := by
  by_cases h : u = u₀
  · rw [h, logisticBregman_self]
  · exact le_of_lt (logisticBregman_pos_of_ne hlam h)

/-- `logisticBregman u u₀ θ lam = 0` if and only if `u = u₀` (for `lam > 0`). -/
theorem logisticBregman_eq_zero_iff {u u₀ θ lam : ℝ} (hlam : 0 < lam) :
    logisticBregman u u₀ θ lam = 0 ↔ u = u₀ := by
  constructor
  · intro h
    by_contra hne
    linarith [logisticBregman_pos_of_ne (θ := θ) hlam hne]
  · rintro rfl
    exact logisticBregman_self u θ lam

private theorem logisticBregman_ge_of_abs_sub_ge {u u₀ θ lam r : ℝ} (hlam : 0 < lam)
    (hr : 0 < r) (h : r ≤ |u - u₀|) :
    min (logisticBregman (u₀ + r) u₀ θ lam) (logisticBregman (u₀ - r) u₀ θ lam) ≤
      logisticBregman u u₀ θ lam := by
  have hlam' : lam ≠ 0 := ne_of_gt hlam
  have hdiff : Differentiable ℝ (fun s ↦ logisticBregman s u₀ θ lam) :=
    fun _ ↦ (hasDerivAt_logisticBregman hlam').differentiableAt
  rcases le_abs.mp h with h1 | h2
  · have hmono : MonotoneOn (fun s ↦ logisticBregman s u₀ θ lam) (Ici u₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici u₀) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro s hs
      rw [(hasDerivAt_logisticBregman hlam').deriv]
      exact sub_nonneg.mpr ((logisticPos_strictMono hlam).monotone
        (le_of_lt (by simpa [interior_Ici] using hs)))
    exact le_trans (min_le_left _ _) (hmono (by simp [le_of_lt hr])
      (show u₀ ≤ u by linarith) (by linarith))
  · have hanti : AntitoneOn (fun s ↦ logisticBregman s u₀ θ lam) (Iic u₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic u₀) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro s hs
      rw [(hasDerivAt_logisticBregman hlam').deriv]
      exact sub_nonpos.mpr ((logisticPos_strictMono hlam).monotone
        (le_of_lt (by simpa [interior_Iic] using hs)))
    exact le_trans (min_le_right _ _) (hanti (show u ≤ u₀ by linarith)
      (by simp [le_of_lt hr]) (by linarith))

/-- Strict convex Bregman–Lyapunov functional centered at `oscillatorEquilibrium p`:
$V(x_1, x_2) = \kappa_1^{-1} B_{\theta_1,\lambda}(x_1, x_1^*) +
\kappa_2^{-1} B_{\theta_2,\lambda}(x_2, x_2^*)$. -/
noncomputable def oscillatorLyapunov (p : OscillatorParams) (x : ℝ × ℝ) : ℝ :=
  p.κ₁⁻¹ * logisticBregman x.1 (oscillatorEquilibrium p).1 p.θ₁ p.lam +
    p.κ₂⁻¹ * logisticBregman x.2 (oscillatorEquilibrium p).2 p.θ₂ p.lam

theorem oscillatorLyapunov_def (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorLyapunov p x =
      p.κ₁⁻¹ * logisticBregman x.1 (oscillatorEquilibrium p).1 p.θ₁ p.lam +
        p.κ₂⁻¹ * logisticBregman x.2 (oscillatorEquilibrium p).2 p.θ₂ p.lam := by
  rfl

@[simp]
theorem oscillatorLyapunov_equilibrium (p : OscillatorParams) :
    oscillatorLyapunov p (oscillatorEquilibrium p) = 0 := by
  rw [oscillatorLyapunov_def, logisticBregman_self, logisticBregman_self]; ring

theorem oscillatorLyapunov_nonneg (p : OscillatorParams) (x : ℝ × ℝ) :
    0 ≤ oscillatorLyapunov p x := by
  rw [oscillatorLyapunov_def]
  have h1 := logisticBregman_nonneg (u := x.1) (u₀ := (oscillatorEquilibrium p).1)
    (θ := p.θ₁) p.hlam
  have h2 := logisticBregman_nonneg (u := x.2) (u₀ := (oscillatorEquilibrium p).2)
    (θ := p.θ₂) p.hlam
  have hk1 := inv_pos.mpr p.hκ₁; have hk2 := inv_pos.mpr p.hκ₂
  positivity

theorem oscillatorLyapunov_eq_zero_iff (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorLyapunov p x = 0 ↔ x = oscillatorEquilibrium p := by
  constructor
  · intro h
    rw [oscillatorLyapunov_def] at h
    have h1 := logisticBregman_nonneg (u := x.1) (u₀ := (oscillatorEquilibrium p).1)
      (θ := p.θ₁) p.hlam
    have h2 := logisticBregman_nonneg (u := x.2) (u₀ := (oscillatorEquilibrium p).2)
      (θ := p.θ₂) p.hlam
    have hk1 := inv_pos.mpr p.hκ₁; have hk2 := inv_pos.mpr p.hκ₂
    have hb1 := (mul_eq_zero.mp (by nlinarith :
      p.κ₁⁻¹ * logisticBregman x.1 (oscillatorEquilibrium p).1 p.θ₁ p.lam = 0)).resolve_left
      (ne_of_gt hk1)
    have hb2 := (mul_eq_zero.mp (by nlinarith :
      p.κ₂⁻¹ * logisticBregman x.2 (oscillatorEquilibrium p).2 p.θ₂ p.lam = 0)).resolve_left
      (ne_of_gt hk2)
    ext
    · exact (logisticBregman_eq_zero_iff p.hlam).mp hb1
    · exact (logisticBregman_eq_zero_iff p.hlam).mp hb2
  · rintro rfl; exact oscillatorLyapunov_equilibrium p

theorem continuous_oscillatorLyapunov (p : OscillatorParams) :
    Continuous (oscillatorLyapunov p) := by
  have hlam' : p.lam ≠ 0 := ne_of_gt p.hlam
  have hc1 : Continuous (fun u ↦ logisticBregman u (oscillatorEquilibrium p).1 p.θ₁ p.lam) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (hasDerivAt_logisticBregman hlam').continuousAt
  have hc2 : Continuous (fun v ↦ logisticBregman v (oscillatorEquilibrium p).2 p.θ₂ p.lam) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (hasDerivAt_logisticBregman hlam').continuousAt
  have hfn : oscillatorLyapunov p = fun x ↦
      p.κ₁⁻¹ * logisticBregman x.1 (oscillatorEquilibrium p).1 p.θ₁ p.lam +
        p.κ₂⁻¹ * logisticBregman x.2 (oscillatorEquilibrium p).2 p.θ₂ p.lam :=
    funext fun x ↦ oscillatorLyapunov_def p x
  rw [hfn]
  exact (continuous_const.mul (hc1.comp continuous_fst)).add
    (continuous_const.mul (hc2.comp continuous_snd))

/-- Non-negative dissipation rate $-\dot{V}(x)$ along trajectories of the two-gene oscillator. -/
noncomputable def oscillatorDissipation (p : OscillatorParams) (x : ℝ × ℝ) : ℝ :=
  (p.γ₁ / p.κ₁) * (x.1 - (oscillatorEquilibrium p).1) *
      (logisticPos x.1 p.θ₁ p.lam - logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam) +
    (p.γ₂ / p.κ₂) * (x.2 - (oscillatorEquilibrium p).2) *
      (logisticPos x.2 p.θ₂ p.lam - logisticPos (oscillatorEquilibrium p).2 p.θ₂ p.lam)

theorem oscillatorDissipation_def (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorDissipation p x =
      (p.γ₁ / p.κ₁) * (x.1 - (oscillatorEquilibrium p).1) *
          (logisticPos x.1 p.θ₁ p.lam - logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam) +
        (p.γ₂ / p.κ₂) * (x.2 - (oscillatorEquilibrium p).2) *
          (logisticPos x.2 p.θ₂ p.lam - logisticPos (oscillatorEquilibrium p).2 p.θ₂ p.lam) := by
  rfl

private theorem mul_sub_logisticPos_nonneg {u u₀ θ lam : ℝ} (hlam : 0 < lam) :
    0 ≤ (u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) := by
  rcases le_total u u₀ with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr ((logisticPos_strictMono hlam).monotone h))
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr ((logisticPos_strictMono hlam).monotone h))

private theorem mul_sub_logisticPos_pos_of_ne {u u₀ θ lam : ℝ} (hlam : 0 < lam) (hne : u ≠ u₀) :
    0 < (u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (logisticPos_strictMono hlam h))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (logisticPos_strictMono hlam h))

theorem oscillatorDissipation_nonneg (p : OscillatorParams) (x : ℝ × ℝ) :
    0 ≤ oscillatorDissipation p x := by
  rw [oscillatorDissipation_def]
  have h1 := mul_sub_logisticPos_nonneg (u := x.1) (u₀ := (oscillatorEquilibrium p).1)
    (θ := p.θ₁) p.hlam
  have h2 := mul_sub_logisticPos_nonneg (u := x.2) (u₀ := (oscillatorEquilibrium p).2)
    (θ := p.θ₂) p.hlam
  nlinarith [div_pos p.hγ₁ p.hκ₁, div_pos p.hγ₂ p.hκ₂]

theorem oscillatorDissipation_eq_zero_iff (p : OscillatorParams) (x : ℝ × ℝ) :
    oscillatorDissipation p x = 0 ↔ x = oscillatorEquilibrium p := by
  constructor
  · intro h
    rw [oscillatorDissipation_def] at h
    have h1 := mul_sub_logisticPos_nonneg (u := x.1) (u₀ := (oscillatorEquilibrium p).1)
      (θ := p.θ₁) p.hlam
    have h2 := mul_sub_logisticPos_nonneg (u := x.2) (u₀ := (oscillatorEquilibrium p).2)
      (θ := p.θ₂) p.hlam
    have hr1 := div_pos p.hγ₁ p.hκ₁; have hr2 := div_pos p.hγ₂ p.hκ₂
    ext
    · by_contra hne; nlinarith [mul_sub_logisticPos_pos_of_ne (θ := p.θ₁) p.hlam hne]
    · by_contra hne; nlinarith [mul_sub_logisticPos_pos_of_ne (θ := p.θ₂) p.hlam hne]
  · rintro rfl; rw [oscillatorDissipation_def]; ring

theorem continuous_oscillatorDissipation (p : OscillatorParams) :
    Continuous (oscillatorDissipation p) := by
  have hfn : oscillatorDissipation p = fun x ↦
      (p.γ₁ / p.κ₁) * (x.1 - (oscillatorEquilibrium p).1) *
          (logisticPos x.1 p.θ₁ p.lam - logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam) +
        (p.γ₂ / p.κ₂) * (x.2 - (oscillatorEquilibrium p).2) *
          (logisticPos x.2 p.θ₂ p.lam - logisticPos (oscillatorEquilibrium p).2 p.θ₂ p.lam) :=
    funext fun x ↦ oscillatorDissipation_def p x
  rw [hfn]
  have hc1 : Continuous (fun x : ℝ × ℝ ↦ logisticPos x.1 p.θ₁ p.lam) :=
    (contDiff_logisticPos p.θ₁ p.lam).continuous.comp continuous_fst
  have hc2 : Continuous (fun x : ℝ × ℝ ↦ logisticPos x.2 p.θ₂ p.lam) :=
    (contDiff_logisticPos p.θ₂ p.lam).continuous.comp continuous_snd
  exact ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (hc1.sub continuous_const)).add
    ((continuous_const.mul (continuous_snd.sub continuous_const)).mul
      (hc2.sub continuous_const))

/-- Exact time derivative of `oscillatorLyapunov` along any solution of the two-gene oscillator:
the skew-symmetric regulatory cross terms cancel identically, leaving
$\frac{d}{dt} V(x(t)) = -D(x(t)) \le 0$. -/
theorem hasDerivWithinAt_oscillatorLyapunov {p : OscillatorParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ oscillatorLyapunov p (x s))
      (-oscillatorDissipation p (x t)) (Ici 0) t := by
  have hfn : (fun s ↦ oscillatorLyapunov p (x s)) = fun s ↦
      p.κ₁⁻¹ * logisticBregman (x s).1 (oscillatorEquilibrium p).1 p.θ₁ p.lam +
        p.κ₂⁻¹ * logisticBregman (x s).2 (oscillatorEquilibrium p).2 p.θ₂ p.lam :=
    funext fun s ↦ oscillatorLyapunov_def p (x s)
  rw [hfn]
  have hlam' : p.lam ≠ 0 := ne_of_gt p.hlam
  have hd1 := ((hasDerivAt_logisticBregman (u := (x t).1) (u₀ := (oscillatorEquilibrium p).1)
      (θ := p.θ₁) hlam').comp_hasDerivWithinAt t
    (hasDerivWithinAt_fst_of_oscillator hx ht)).const_mul p.κ₁⁻¹
  have hd2 := ((hasDerivAt_logisticBregman (u := (x t).2) (u₀ := (oscillatorEquilibrium p).2)
      (θ := p.θ₂) hlam').comp_hasDerivWithinAt t
    (hasDerivWithinAt_snd_of_oscillator hx ht)).const_mul p.κ₂⁻¹
  have hsum := hd1.fun_add hd2
  refine hsum.congr_deriv ?_
  have hEq := oscillatorEquilibrium_spec p
  rw [oscillatorField_def, Prod.mk_eq_zero] at hEq
  have hEq1 : p.κ₁ * (1 - logisticPos (oscillatorEquilibrium p).2 p.θ₂ p.lam) =
      p.γ₁ * (oscillatorEquilibrium p).1 := by
    have h := hEq.1; rw [logisticNeg_eq_one_sub_logisticPos] at h; linarith
  have hEq2 : p.κ₂ * logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam =
      p.γ₂ * (oscillatorEquilibrium p).2 := by linarith [hEq.2]
  rw [oscillatorDissipation_def, logisticNeg_eq_one_sub_logisticPos]
  have hκ₁ : p.κ₁ ≠ 0 := ne_of_gt p.hκ₁
  have hκ₂ : p.κ₂ ≠ 0 := ne_of_gt p.hκ₂
  have hstep1 : p.κ₁ * (1 - logisticPos (x t).2 p.θ₂ p.lam) - p.γ₁ * (x t).1 =
      -(p.κ₁ * (logisticPos (x t).2 p.θ₂ p.lam -
        logisticPos (oscillatorEquilibrium p).2 p.θ₂ p.lam)) -
      p.γ₁ * ((x t).1 - (oscillatorEquilibrium p).1) := by linarith
  have hstep2 : p.κ₂ * logisticPos (x t).1 p.θ₁ p.lam - p.γ₂ * (x t).2 =
      p.κ₂ * (logisticPos (x t).1 p.θ₁ p.lam -
        logisticPos (oscillatorEquilibrium p).1 p.θ₁ p.lam) -
      p.γ₂ * ((x t).2 - (oscillatorEquilibrium p).2) := by linarith
  rw [hstep1, hstep2]
  field_simp [hκ₁, hκ₂]
  ring

/-- Integrated Lyapunov energy balance on `[0, T]`:
$\int_0^T D(x(s))\,ds = V(x_0) - V(x(T))$. -/
theorem oscillatorLyapunov_integral_dissipation {p : OscillatorParams} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, oscillatorDissipation p (x s) =
      oscillatorLyapunov p x₀ - oscillatorLyapunov p (x T) := by
  have hV_cont : ContinuousOn (fun s ↦ oscillatorLyapunov p (x s)) (Icc 0 T) :=
    (continuous_oscillatorLyapunov p).comp_continuousOn (hx.continuousOn_Icc T)
  have hV_deriv : ∀ s ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun u ↦ oscillatorLyapunov p (x u)) (-oscillatorDissipation p (x s)) s :=
    fun s hs ↦ (hasDerivWithinAt_oscillatorLyapunov hx (le_of_lt hs.1)).hasDerivAt
      (Ici_mem_nhds hs.1)
  have hD_int : IntervalIntegrable (fun s ↦ -oscillatorDissipation p (x s)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact ((continuous_oscillatorDissipation p).neg).comp_continuousOn (hx.continuousOn_Icc T)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hV_cont hV_deriv hD_int
  rw [hx.apply_zero, intervalIntegral.integral_neg] at hftc
  linarith

/-- Non-increasing property of `oscillatorLyapunov` along trajectories. -/
theorem oscillatorLyapunov_le_initial {p : OscillatorParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    oscillatorLyapunov p (x t) ≤ oscillatorLyapunov p x₀ := by
  have hbal := oscillatorLyapunov_integral_dissipation hx ht
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, oscillatorDissipation p (x s) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ oscillatorDissipation_nonneg p (x s)
  linarith

/-- Absence of non-constant periodic orbits: any periodic global solution of the two-gene
oscillator is identically equal to `oscillatorEquilibrium p` on `[0, ∞)`. -/
theorem oscillator_no_nonconstant_periodic_orbit (p : OscillatorParams) {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x)
    (hper : ∃ P > 0, ∀ t ≥ 0, x (t + P) = x t) :
    ∀ t ≥ 0, x t = oscillatorEquilibrium p := by
  rcases hper with ⟨P, hP, hper⟩
  have hP0 : x P = x₀ := by simpa [hx.apply_zero] using hper 0 le_rfl
  have hint_zero : ∫ s in (0 : ℝ)..P, oscillatorDissipation p (x s) = 0 := by
    rw [oscillatorLyapunov_integral_dissipation hx (le_of_lt hP), hP0, sub_self]
  have hcontD : ContinuousOn (fun s ↦ oscillatorDissipation p (x s)) (Icc 0 P) :=
    (continuous_oscillatorDissipation p).comp_continuousOn (hx.continuousOn_Icc P)
  have hD_zero_on : ∀ s ∈ Icc (0 : ℝ) P, oscillatorDissipation p (x s) = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < oscillatorDissipation p (x s) :=
      lt_of_le_of_ne (oscillatorDissipation_nonneg p (x s)) (Ne.symm hne)
    have hmem : {u | oscillatorDissipation p (x s) / 2 < oscillatorDissipation p (x u)} ∈
        𝓝[Icc 0 P] s :=
      hcontD s hs (Ioi_mem_nhds (half_lt_self hpos))
    rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hball⟩
    let a : ℝ := max 0 (s - δ / 2)
    let b : ℝ := min P (s + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨hP, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbP : b ≤ P := min_le_left _ _
    have hsub : Icc a b ⊆ Icc 0 P := fun u hu ↦ ⟨le_trans ha0 hu.1, le_trans hu.2 hbP⟩
    have hI0a : IntervalIntegrable (fun u ↦ oscillatorDissipation p (x u)) volume 0 a :=
      (hcontD.mono (by rw [uIcc_of_le ha0]; exact fun u hu ↦
        ⟨hu.1, le_trans hu.2 (le_trans (le_of_lt hab) hbP)⟩)).intervalIntegrable
    have hIab : IntervalIntegrable (fun u ↦ oscillatorDissipation p (x u)) volume a b :=
      (hcontD.mono (by rw [uIcc_of_le (le_of_lt hab)]; exact hsub)).intervalIntegrable
    have hIbP : IntervalIntegrable (fun u ↦ oscillatorDissipation p (x u)) volume b P :=
      (hcontD.mono (by rw [uIcc_of_le hbP]; exact fun u hu ↦
        ⟨le_trans (le_trans ha0 (le_of_lt hab)) hu.1, hu.2⟩)).intervalIntegrable
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI0a hIab
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hI0a.trans hIab) hIbP
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..a, oscillatorDissipation p (x u) :=
      intervalIntegral.integral_nonneg ha0 fun u _ ↦ oscillatorDissipation_nonneg p (x u)
    have hnn3 : 0 ≤ ∫ u in b..P, oscillatorDissipation p (x u) :=
      intervalIntegral.integral_nonneg hbP fun u _ ↦ oscillatorDissipation_nonneg p (x u)
    have hmid : (oscillatorDissipation p (x s) / 2) * (b - a) ≤
        ∫ u in a..b, oscillatorDissipation p (x u) := by
      rw [show (oscillatorDissipation p (x s) / 2) * (b - a) =
        ∫ _ in a..b, (oscillatorDissipation p (x s) / 2) by
          rw [intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]]
      refine intervalIntegral.integral_mono_on (le_of_lt hab) intervalIntegrable_const hIab ?_
      intro u hu
      have hdist : u ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_trans (le_max_right 0 (s - δ / 2)) hu.1],
               by linarith [le_trans hu.2 (min_le_right P (s + δ / 2))]⟩
      exact le_of_lt (show oscillatorDissipation p (x s) / 2 < oscillatorDissipation p (x u) from
        hball ⟨hdist, hsub hu⟩)
    linarith [mul_pos (half_pos hpos) (sub_pos.mpr hab)]
  have hx_on : ∀ s ∈ Icc (0 : ℝ) P, x s = oscillatorEquilibrium p :=
    fun s hs ↦ (oscillatorDissipation_eq_zero_iff p (x s)).mp (hD_zero_on s hs)
  have hper_nat : ∀ n : ℕ, ∀ s ≥ 0, x (s + (n : ℝ) * P) = x s := by
    intro n; induction n with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      rw [show s + ((k + 1 : ℕ) : ℝ) * P = (s + (k : ℝ) * P) + P by push_cast; ring,
        hper _ (by positivity), ih s hs]
  intro t ht
  set n : ℕ := ⌊t / P⌋₊
  have hs0 : 0 ≤ t - (n : ℝ) * P := by
    linarith [(le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht (le_of_lt hP)))]
  have hsP : t - (n : ℝ) * P ≤ P := by
    linarith [(div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (t / P))]
  rw [show t = (t - (n : ℝ) * P) + (n : ℝ) * P by ring, hper_nat n _ hs0]
  exact hx_on _ ⟨hs0, hsP⟩

/-- Lyapunov stability of `oscillatorEquilibrium p` for the two-gene oscillator. -/
theorem oscillator_lyapunov_stable (p : OscillatorParams) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ x,
      ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
      dist x₀ (oscillatorEquilibrium p) < δ →
      ∀ t ≥ 0, dist (x t) (oscillatorEquilibrium p) < ε := by
  intro ε hε
  let xstar := oscillatorEquilibrium p
  let c₁ : ℝ := p.κ₁⁻¹ * min (logisticBregman (xstar.1 + ε) xstar.1 p.θ₁ p.lam)
    (logisticBregman (xstar.1 - ε) xstar.1 p.θ₁ p.lam)
  let c₂ : ℝ := p.κ₂⁻¹ * min (logisticBregman (xstar.2 + ε) xstar.2 p.θ₂ p.lam)
    (logisticBregman (xstar.2 - ε) xstar.2 p.θ₂ p.lam)
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min
    (mul_pos (inv_pos.mpr p.hκ₁) (lt_min (logisticBregman_pos_of_ne p.hlam (by linarith))
      (logisticBregman_pos_of_ne p.hlam (by linarith))))
    (mul_pos (inv_pos.mpr p.hκ₂) (lt_min (logisticBregman_pos_of_ne p.hlam (by linarith))
      (logisticBregman_pos_of_ne p.hlam (by linarith))))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_oscillatorLyapunov p).continuousAt (x := xstar)) c hc
  refine ⟨δ, hδ, fun x₀ x hx hx₀ t ht ↦ ?_⟩
  have hVx₀ : oscillatorLyapunov p x₀ < c := by
    have hdist := hball hx₀
    rwa [oscillatorLyapunov_equilibrium, Real.dist_eq, sub_zero,
      abs_of_nonneg (oscillatorLyapunov_nonneg p x₀)] at hdist
  have hVxt := lt_of_le_of_lt (oscillatorLyapunov_le_initial hx ht) hVx₀
  by_contra hge
  push Not at hge
  rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq] at hge
  have hnn1 : 0 ≤ p.κ₁⁻¹ * logisticBregman (x t).1 xstar.1 p.θ₁ p.lam :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt p.hκ₁)) (logisticBregman_nonneg p.hlam)
  have hnn2 : 0 ≤ p.κ₂⁻¹ * logisticBregman (x t).2 xstar.2 p.θ₂ p.lam :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt p.hκ₂)) (logisticBregman_nonneg p.hlam)
  rw [oscillatorLyapunov_def] at hVxt
  rcases hge with h1 | h2
  · have h1' := mul_le_mul_of_nonneg_left
      (logisticBregman_ge_of_abs_sub_ge (θ := p.θ₁) p.hlam hε h1) (inv_nonneg.mpr (le_of_lt p.hκ₁))
    linarith [min_le_left c₁ c₂]
  · have h2' := mul_le_mul_of_nonneg_left
      (logisticBregman_ge_of_abs_sub_ge (θ := p.θ₂) p.hlam hε h2) (inv_nonneg.mpr (le_of_lt p.hκ₂))
    linarith [min_le_right c₁ c₂]

private theorem mul_sub_logisticPos_lipschitz {u₀ θ lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    {u v : ℝ} (hu : |u - u₀| ≤ R) :
    |(u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) -
      (v - u₀) * (logisticPos v θ lam - logisticPos u₀ θ lam)| ≤
      (1 + R * (lam / 4)) * |u - v| := by
  have hsplit : (u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) -
      (v - u₀) * (logisticPos v θ lam - logisticPos u₀ θ lam) =
      (u - u₀) * (logisticPos u θ lam - logisticPos v θ lam) +
      (u - v) * (logisticPos v θ lam - logisticPos u₀ θ lam) := by ring
  rw [hsplit]
  have hf_diff : |logisticPos v θ lam - logisticPos u₀ θ lam| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [logisticPos_nonneg v θ lam, logisticPos_le_one u₀ θ lam],
           by linarith [logisticPos_le_one v θ lam, logisticPos_nonneg u₀ θ lam]⟩
  have hlip := abs_logisticPos_sub_le (θ := θ) (le_of_lt hlam) u v
  calc |(u - u₀) * (logisticPos u θ lam - logisticPos v θ lam) +
          (u - v) * (logisticPos v θ lam - logisticPos u₀ θ lam)|
      ≤ |u - u₀| * |logisticPos u θ lam - logisticPos v θ lam| +
          |u - v| * |logisticPos v θ lam - logisticPos u₀ θ lam| := by
        simpa [abs_mul] using abs_add_le
          ((u - u₀) * (logisticPos u θ lam - logisticPos v θ lam))
          ((u - v) * (logisticPos v θ lam - logisticPos u₀ θ lam))
    _ ≤ R * ((lam / 4) * |u - v|) + |u - v| * 1 := by gcongr
    _ = (1 + R * (lam / 4)) * |u - v| := by ring

private theorem mul_sub_logisticPos_ge_of_abs_sub_ge {u u₀ θ lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (hdist : ε ≤ |u - u₀|) :
    ε * min (logisticPos (u₀ + ε) θ lam - logisticPos u₀ θ lam)
        (logisticPos u₀ θ lam - logisticPos (u₀ - ε) θ lam) ≤
      (u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) := by
  have hnn1 : 0 ≤ logisticPos (u₀ + ε) θ lam - logisticPos u₀ θ lam :=
    sub_nonneg.mpr ((logisticPos_strictMono hlam).monotone (by linarith))
  have hnn2 : 0 ≤ logisticPos u₀ θ lam - logisticPos (u₀ - ε) θ lam :=
    sub_nonneg.mpr ((logisticPos_strictMono hlam).monotone (by linarith))
  rcases le_abs.mp hdist with hhi | hlo
  · exact mul_le_mul hhi (le_trans (min_le_left _ _)
      (sub_le_sub_right ((logisticPos_strictMono hlam).monotone (by linarith)) _))
      (le_min hnn1 hnn2) (by linarith)
  · have hmul := mul_le_mul (show ε ≤ u₀ - u by linarith) (le_trans (min_le_right _ _)
      (sub_le_sub_left ((logisticPos_strictMono hlam).monotone (show u ≤ u₀ - ε by linarith)) _))
      (le_min hnn1 hnn2) (by linarith)
    linarith [show (u₀ - u) * (logisticPos u₀ θ lam - logisticPos u θ lam) =
      (u - u₀) * (logisticPos u θ lam - logisticPos u₀ θ lam) by ring]

private theorem abs_sub_le_of_hasDerivWithinAt_bound {f : ℝ → ℝ} {f' : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    (hb : ∀ t ∈ Ici (0 : ℝ), |f' t| ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |f s - f t| ≤ M * |s - t| := by
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |f b - f a| ≤ M * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun u hu ↦ (hd u (le_trans ha hu.1)).continuousWithinAt.mono
          (fun v hv ↦ le_trans ha hv.1))
        (fun u hu ↦ (hd u (le_trans ha (le_of_lt hu.1))).hasDerivAt
          (Ici_mem_nhds (lt_of_le_of_lt ha hu.1)))
      have hsub : f b - f a = f' c * (b - a) :=
        ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hmv).symm
      rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hb c (le_trans ha (le_of_lt hc.1)))
        (le_of_lt (sub_pos.mpr hlt))
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm (f s) (f t), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact haux s t hs hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact haux t s ht hts

/-- Global attractivity of `oscillatorEquilibrium p`: every trajectory of the two-gene oscillator
on $\mathbb{R}^2$ converges to `oscillatorEquilibrium p` as $t \to \infty$. -/
theorem oscillator_global_attractivity (p : OscillatorParams) :
    ∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
      Tendsto x atTop (𝓝 (oscillatorEquilibrium p)) := by
  intro x₀ x hx
  let xstar := oscillatorEquilibrium p
  let B₁ : ℝ := max |min x₀.1 0| |max x₀.1 (p.κ₁ / p.γ₁)|
  let B₂ : ℝ := max |min x₀.2 0| |max x₀.2 (p.κ₂ / p.γ₂)|
  have hB₁ : ∀ t ≥ 0, |(x t).1| ≤ B₁ := fun t ht ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le (min x₀.1 0), le_max_left |min x₀.1 0| |max x₀.1 (p.κ₁ / p.γ₁)|,
        (oscillator_global_bounds hx ht).1.1],
     le_trans (oscillator_global_bounds hx ht).1.2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hB₂ : ∀ t ≥ 0, |(x t).2| ≤ B₂ := fun t ht ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le (min x₀.2 0), le_max_left |min x₀.2 0| |max x₀.2 (p.κ₂ / p.γ₂)|,
        (oscillator_global_bounds hx ht).2.1],
     le_trans (oscillator_global_bounds hx ht).2.2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  let M₁ : ℝ := p.κ₁ + p.γ₁ * B₁
  let M₂ : ℝ := p.κ₂ + p.γ₂ * B₂
  have hB₁_nn : 0 ≤ B₁ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hB₂_nn : 0 ≤ B₂ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := by have h1 := p.hκ₁; have h2 := p.hγ₁; positivity
  have hM₂_nn : 0 ≤ M₂ := by have h1 := p.hκ₂; have h2 := p.hγ₂; positivity
  have hlip₁ : ∀ s ≥ 0, ∀ t ≥ 0, |(x s).1 - (x t).1| ≤ M₁ * |s - t| :=
    fun s hs t ht ↦ abs_sub_le_of_hasDerivWithinAt_bound
      (fun u hu ↦ hasDerivWithinAt_fst_of_oscillator hx hu)
      (fun u hu ↦ le_trans (abs_sub _ _) (add_le_add
        (by rw [abs_mul, abs_of_pos p.hκ₁, abs_of_nonneg (logisticNeg_nonneg _ _ _)]
            nlinarith [logisticNeg_le_one (x u).2 p.θ₂ p.lam, p.hκ₁])
        (by rw [abs_mul, abs_of_pos p.hγ₁]
            exact mul_le_mul_of_nonneg_left (hB₁ u hu) (le_of_lt p.hγ₁)))) hs ht
  have hlip₂ : ∀ s ≥ 0, ∀ t ≥ 0, |(x s).2 - (x t).2| ≤ M₂ * |s - t| :=
    fun s hs t ht ↦ abs_sub_le_of_hasDerivWithinAt_bound
      (fun u hu ↦ hasDerivWithinAt_snd_of_oscillator hx hu)
      (fun u hu ↦ le_trans (abs_sub _ _) (add_le_add
        (by rw [abs_mul, abs_of_pos p.hκ₂, abs_of_nonneg (logisticPos_nonneg _ _ _)]
            nlinarith [logisticPos_le_one (x u).1 p.θ₁ p.lam, p.hκ₂])
        (by rw [abs_mul, abs_of_pos p.hγ₂]
            exact mul_le_mul_of_nonneg_left (hB₂ u hu) (le_of_lt p.hγ₂)))) hs ht
  let R₁ : ℝ := B₁ + |xstar.1|
  let R₂ : ℝ := B₂ + |xstar.2|
  let L : ℝ := (p.γ₁ / p.κ₁) * (1 + R₁ * (p.lam / 4)) * M₁ +
      (p.γ₂ / p.κ₂) * (1 + R₂ * (p.lam / 4)) * M₂ + 1
  have hr1 : 0 < p.γ₁ / p.κ₁ := div_pos p.hγ₁ p.hκ₁
  have hr2 : 0 < p.γ₂ / p.κ₂ := div_pos p.hγ₂ p.hκ₂
  have hR₁_nn : 0 ≤ R₁ := add_nonneg hB₁_nn (abs_nonneg _)
  have hR₂_nn : 0 ≤ R₂ := add_nonneg hB₂_nn (abs_nonneg _)
  have hL : 0 < L := by have hlam := p.hlam; positivity
  let d₁ : ℝ → ℝ := fun u ↦
    (u - xstar.1) * (logisticPos u p.θ₁ p.lam - logisticPos xstar.1 p.θ₁ p.lam)
  let d₂ : ℝ → ℝ := fun v ↦
    (v - xstar.2) * (logisticPos v p.θ₂ p.lam - logisticPos xstar.2 p.θ₂ p.lam)
  have hD_lip : ∀ s ≥ 0, ∀ t ≥ 0,
      |oscillatorDissipation p (x s) - oscillatorDissipation p (x t)| ≤ L * |s - t| := by
    intro s hs t ht
    have hsplit : oscillatorDissipation p (x s) - oscillatorDissipation p (x t) =
        (p.γ₁ / p.κ₁) * (d₁ (x s).1 - d₁ (x t).1) + (p.γ₂ / p.κ₂) * (d₂ (x s).2 - d₂ (x t).2) := by
      simp only [oscillatorDissipation_def, d₁, d₂, xstar]; ring
    rw [hsplit]
    have hd1 : |d₁ (x s).1 - d₁ (x t).1| ≤ (1 + R₁ * (p.lam / 4)) * |(x s).1 - (x t).1| :=
      mul_sub_logisticPos_lipschitz (θ := p.θ₁) p.hlam hR₁_nn
        (le_trans (abs_sub _ _) (add_le_add (hB₁ s hs) le_rfl)) (v := (x t).1)
    have hd2 : |d₂ (x s).2 - d₂ (x t).2| ≤ (1 + R₂ * (p.lam / 4)) * |(x s).2 - (x t).2| :=
      mul_sub_logisticPos_lipschitz (θ := p.θ₂) p.hlam hR₂_nn
        (le_trans (abs_sub _ _) (add_le_add (hB₂ s hs) le_rfl)) (v := (x t).2)
    have ht1 : (p.γ₁ / p.κ₁) * |d₁ (x s).1 - d₁ (x t).1| ≤
        (p.γ₁ / p.κ₁) * (1 + R₁ * (p.lam / 4)) * M₁ * |s - t| := by
      have hlam := p.hlam
      calc (p.γ₁ / p.κ₁) * |d₁ (x s).1 - d₁ (x t).1|
          ≤ (p.γ₁ / p.κ₁) * ((1 + R₁ * (p.lam / 4)) * |(x s).1 - (x t).1|) :=
            mul_le_mul_of_nonneg_left hd1 (le_of_lt hr1)
        _ = (p.γ₁ / p.κ₁) * (1 + R₁ * (p.lam / 4)) * |(x s).1 - (x t).1| := by ring
        _ ≤ (p.γ₁ / p.κ₁) * (1 + R₁ * (p.lam / 4)) * (M₁ * |s - t|) :=
            mul_le_mul_of_nonneg_left (hlip₁ s hs t ht) (by positivity)
        _ = (p.γ₁ / p.κ₁) * (1 + R₁ * (p.lam / 4)) * M₁ * |s - t| := by ring
    have ht2 : (p.γ₂ / p.κ₂) * |d₂ (x s).2 - d₂ (x t).2| ≤
        (p.γ₂ / p.κ₂) * (1 + R₂ * (p.lam / 4)) * M₂ * |s - t| := by
      have hlam := p.hlam
      calc (p.γ₂ / p.κ₂) * |d₂ (x s).2 - d₂ (x t).2|
          ≤ (p.γ₂ / p.κ₂) * ((1 + R₂ * (p.lam / 4)) * |(x s).2 - (x t).2|) :=
            mul_le_mul_of_nonneg_left hd2 (le_of_lt hr2)
        _ = (p.γ₂ / p.κ₂) * (1 + R₂ * (p.lam / 4)) * |(x s).2 - (x t).2| := by ring
        _ ≤ (p.γ₂ / p.κ₂) * (1 + R₂ * (p.lam / 4)) * (M₂ * |s - t|) :=
            mul_le_mul_of_nonneg_left (hlip₂ s hs t ht) (by positivity)
        _ = (p.γ₂ / p.κ₂) * (1 + R₂ * (p.lam / 4)) * M₂ * |s - t| := by ring
    calc |(p.γ₁ / p.κ₁) * (d₁ (x s).1 - d₁ (x t).1) + (p.γ₂ / p.κ₂) * (d₂ (x s).2 - d₂ (x t).2)|
        ≤ (p.γ₁ / p.κ₁) * |d₁ (x s).1 - d₁ (x t).1| +
            (p.γ₂ / p.κ₂) * |d₂ (x s).2 - d₂ (x t).2| := by
          simpa [abs_mul, abs_of_pos hr1, abs_of_pos hr2] using abs_add_le
            ((p.γ₁ / p.κ₁) * (d₁ (x s).1 - d₁ (x t).1))
            ((p.γ₂ / p.κ₂) * (d₂ (x s).2 - d₂ (x t).2))
      _ ≤ L * |s - t| := by dsimp only [L]; nlinarith [abs_nonneg (s - t)]
  have hD_tendsto : Tendsto (fun t ↦ oscillatorDissipation p (x t)) atTop (𝓝 0) :=
    barbalat_of_lipschitzOn (M := oscillatorLyapunov p x₀) hL
      (fun t _ ↦ oscillatorDissipation_nonneg p (x t)) hD_lip
      ((continuous_oscillatorDissipation p).comp_continuousOn hx.continuousOn)
      (fun T hT ↦ by
        rw [oscillatorLyapunov_integral_dissipation hx hT]
        linarith [oscillatorLyapunov_nonneg p (x T)])
  rw [Metric.tendsto_atTop]
  intro ε hε
  let m₁ : ℝ := (p.γ₁ / p.κ₁) * (ε * min
    (logisticPos (xstar.1 + ε) p.θ₁ p.lam - logisticPos xstar.1 p.θ₁ p.lam)
    (logisticPos xstar.1 p.θ₁ p.lam - logisticPos (xstar.1 - ε) p.θ₁ p.lam))
  let m₂ : ℝ := (p.γ₂ / p.κ₂) * (ε * min
    (logisticPos (xstar.2 + ε) p.θ₂ p.lam - logisticPos xstar.2 p.θ₂ p.lam)
    (logisticPos xstar.2 p.θ₂ p.lam - logisticPos (xstar.2 - ε) p.θ₂ p.lam))
  have hm : 0 < min m₁ m₂ := lt_min
    (mul_pos hr1 (mul_pos hε (lt_min (sub_pos.mpr (logisticPos_strictMono p.hlam (by linarith)))
      (sub_pos.mpr (logisticPos_strictMono p.hlam (by linarith))))))
    (mul_pos hr2 (mul_pos hε (lt_min (sub_pos.mpr (logisticPos_strictMono p.hlam (by linarith)))
      (sub_pos.mpr (logisticPos_strictMono p.hlam (by linarith))))))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_tendsto (min m₁ m₂) hm
  refine ⟨N, fun t ht ↦ ?_⟩
  have hDlt : oscillatorDissipation p (x t) < min m₁ m₂ := by
    have h := hN t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (oscillatorDissipation_nonneg p (x t))] at h
  by_contra hge
  push Not at hge
  rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq] at hge
  have hnn1 : 0 ≤ (p.γ₁ / p.κ₁) * d₁ (x t).1 :=
    mul_nonneg (le_of_lt hr1) (mul_sub_logisticPos_nonneg p.hlam)
  have hnn2 : 0 ≤ (p.γ₂ / p.κ₂) * d₂ (x t).2 :=
    mul_nonneg (le_of_lt hr2) (mul_sub_logisticPos_nonneg p.hlam)
  have hDeq : oscillatorDissipation p (x t) = (p.γ₁ / p.κ₁) * d₁ (x t).1 +
      (p.γ₂ / p.κ₂) * d₂ (x t).2 := by simp only [oscillatorDissipation_def, d₁, d₂, xstar]; ring
  rw [hDeq] at hDlt
  rcases hge with h1 | h2
  · have hb := mul_le_mul_of_nonneg_left
      (mul_sub_logisticPos_ge_of_abs_sub_ge (θ := p.θ₁) p.hlam hε h1) (le_of_lt hr1)
    linarith [min_le_left m₁ m₂]
  · have hb := mul_le_mul_of_nonneg_left
      (mul_sub_logisticPos_ge_of_abs_sub_ge (θ := p.θ₂) p.hlam hε h2) (le_of_lt hr2)
    linarith [min_le_right m₁ m₂]

/-! ### Headline Theorem: Global Asymptotic Stability and Absence of Hopf Bifurcation -/

/-- Combined statement of global asymptotic stability and absence of Hopf bifurcation for the
two-gene logistic negative-feedback oscillator:
1. Unique equilibrium in the open bounding box
   $(0, \kappa_1/\gamma_1) \times (0, \kappa_2/\gamma_2)$.
2. Negative Jacobian trace $-(\gamma_1 + \gamma_2) < 0$, positive Jacobian determinant, and all
   complex eigenvalues in the open left half-plane.
3. Absence of Hopf bifurcations (non-vanishing trace and no purely imaginary eigenvalues).
4. Forward invariance of $[0, \kappa_1/\gamma_1] \times [0, \kappa_2/\gamma_2]$ and finite-time
   entry for every trajectory on $\mathbb{R}^2$.
5. Constant negative divergence, absence of non-constant periodic orbits, Lyapunov stability, and
   global attractivity of the unique equilibrium on $\mathbb{R}^2$. -/
theorem theorem_no_hopf (p : OscillatorParams) :
    (∃! x : ℝ × ℝ, oscillatorField p x = 0) ∧
    (oscillatorEquilibrium p ∈ Ioo 0 (p.κ₁ / p.γ₁) ×ˢ Ioo 0 (p.κ₂ / p.γ₂)) ∧
    (Matrix.trace (oscillatorJacobian p (oscillatorEquilibrium p)) = -(p.γ₁ + p.γ₂) ∧
      Matrix.trace (oscillatorJacobian p (oscillatorEquilibrium p)) < 0 ∧
      0 < Matrix.det (oscillatorJacobian p (oscillatorEquilibrium p)) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((oscillatorJacobian p (oscillatorEquilibrium p)).map Complex.ofReal)) μ →
        μ.re < 0) ∧
    (∀ x : ℝ × ℝ, Matrix.trace (oscillatorJacobian p x) ≠ 0 ∧
      ∀ ω : ℝ, ¬ Module.End.HasEigenvalue
        (Matrix.toLin' ((oscillatorJacobian p x).map Complex.ofReal)) (ω * Complex.I)) ∧
    ((∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
        x₀ ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂) →
        ∀ t ≥ 0, x t ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂)) ∧
      (∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
        ∃ T ≥ 0, ∀ t ≥ T, x t ∈ Icc 0 (p.κ₁ / p.γ₁) ×ˢ Icc 0 (p.κ₂ / p.γ₂))) ∧
    ((∀ x : ℝ × ℝ, deriv (fun u ↦ (oscillatorField p (u, x.2)).1) x.1 +
        deriv (fun v ↦ (oscillatorField p (x.1, v)).2) x.2 = -(p.γ₁ + p.γ₂)) ∧
      (∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
        (∃ P > 0, ∀ t ≥ 0, x (t + P) = x t) → ∀ t ≥ 0, x t = oscillatorEquilibrium p) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ x,
        ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
        dist x₀ (oscillatorEquilibrium p) < δ →
        ∀ t ≥ 0, dist (x t) (oscillatorEquilibrium p) < ε) ∧
      (∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ oscillatorField p) x₀ x →
        Tendsto x atTop (𝓝 (oscillatorEquilibrium p)))) :=
  ⟨existsUnique_oscillatorEquilibrium p,
   oscillatorEquilibrium_mem_box_interior p,
   ⟨trace_oscillatorJacobian p _, trace_oscillatorJacobian_neg p _,
    det_oscillatorJacobian_pos p _, fun _ hμ ↦ oscillator_eigenvalue_re_neg p _ hμ⟩,
   fun x ↦ ⟨oscillator_no_hopf_trace_ne_zero p x,
     oscillator_no_purely_imaginary_eigenvalue p x⟩,
   ⟨fun _ _ hx hx₀ ↦ oscillator_box_forward_invariant p hx hx₀,
    fun _ _ hx ↦ oscillator_finite_time_entry p hx⟩,
   ⟨oscillatorField_divergence p,
    fun _ _ hx hper ↦ oscillator_no_nonconstant_periodic_orbit p hx hper,
    oscillator_lyapunov_stable p,
    oscillator_global_attractivity p⟩⟩

end Papers.arxiv_2606_11028
