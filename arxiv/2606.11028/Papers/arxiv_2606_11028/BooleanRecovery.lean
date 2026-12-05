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
public import Papers.arxiv_2606_11028.DeMorganAndWellPosedness
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Boolean Fixed-Point Recovery and Local Exponential Stability

This module formalizes Section 4.3 (Theorem 4.3, `thm:boolean_recovery`) and the two-gene toggle
switch application (Section 3.2) of Ismail Belgacem, *Logistic Gene Regulatory Networks: A
Modelling Framework Beyond Hill Functions* (`arXiv:2606.11028`). All proofs use standard Lean
axioms only.

## Main Results

* **Geometry near Boolean vertices**: `boolVertex`, `thresholdMargin`, uniform threshold separation
  and constant discretization on `Metric.closedBall (boolVertex κ γ b) (δ / 2)`, and pairwise
  disjointness of balls centered at distinct Boolean vertices.
* **Contraction and fixed-point recovery (Steps 1–2)**: `boolFixedPointMap` maps the closed ball
  `B_r` into itself and is a `(1 / 2)`-contraction (`ContractingWith`) for sufficiently large
  steepness `λ ≥ λ₀`, yielding a unique equilibrium `x*(λ) ∈ B_r` with exponential accuracy
  `‖x*(λ) - v(b)‖ ≤ C * exp(-(λ * δ / 2))` and convergence `x*(λ) → v(b)` as `λ → ∞`.
* **Jacobian, Gershgorin spectral bound, and nonlinear ODE stability (Step 3)**:
  `booleanSystemJacobian` equals the exact Fréchet derivative of `booleanSystemField`, decomposes
  as `-diag(γ) + E(λ)` with row-sum norm `≤ C' * λ * exp(-(λ * δ / 2))`, has every complex
  eigenvalue satisfying `μ.re ≤ -min_i γ_i + C' * λ * exp(-(λ * δ / 2)) < 0`, and induces
  nonlinear exponential decay `‖x(t) - x*(λ)‖ ≤ ‖x₀ - x*(λ)‖ * exp(-(α * t))` for every ODE
  solution starting in `Metric.closedBall (x*(λ)) (δ / 4)`.
* **Headline Theorem 4.3 (`theorem_boolean_recovery`)** and **Toggle Switch Application
  (`toggle_boolean_recovery`)** recovering both steady states `(κ₀/γ₀, 0)` and `(0, κ₁/γ₁)`.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set PropositionalLogic
open scoped Topology NNReal

/-! ### Private Analytical Helpers -/

private theorem tendsto_exp_neg_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * r))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hr))

private theorem tendsto_mul_exp_neg_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam * Real.exp (-(lam * r))) atTop (𝓝 0) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hdom : Tendsto (fun lam : ℝ ↦ (2 / r) * Real.exp (-(lam * (r / 2)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_zero hr2).const_mul (2 / r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg hlam (le_of_lt (Real.exp_pos _))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    have hexp_ge : lam * (r / 2) ≤ Real.exp (lam * (r / 2)) := by
      linarith [Real.add_one_le_exp (lam * (r / 2))]
    have hsplit : Real.exp (-(lam * r)) =
        Real.exp (-(lam * (r / 2))) * Real.exp (-(lam * (r / 2))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod : lam * Real.exp (-(lam * (r / 2))) ≤ 2 / r := by
      have h1 : lam * (r / 2) * Real.exp (-(lam * (r / 2))) ≤ 1 := by
        calc lam * (r / 2) * Real.exp (-(lam * (r / 2)))
            ≤ Real.exp (lam * (r / 2)) * Real.exp (-(lam * (r / 2))) :=
              mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrne : r ≠ 0 := ne_of_gt hr
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) hr))
      calc lam * Real.exp (-(lam * (r / 2)))
          = (2 / r) * (lam * (r / 2) * Real.exp (-(lam * (r / 2)))) := by field_simp [hrne]
        _ ≤ (2 / r) * 1 := h2
        _ = 2 / r := mul_one _
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos _))

private theorem deriv_nonneg_of_isMaxOn_Icc {h : ℝ → ℝ} {t₁ d : ℝ} (ht₁ : 0 < t₁)
    (hmax : ∀ t ∈ Icc (0 : ℝ) t₁, h t ≤ h t₁) (hd : HasDerivAt h d t₁) : 0 ≤ d := by
  have hslope : Tendsto (slope h t₁) (𝓝[<] t₁) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t₁ (show Iio t₁ ⊆ {t₁}ᶜ from fun _ ht ↦ ne_of_lt ht))
  have : NeBot (𝓝[<] t₁) := nhdsLT_neBot t₁
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁] with t ht
  rw [slope_def_field]
  have hden : t - t₁ < 0 := sub_neg.mpr ht.2
  have hnum : h t - h t₁ ≤ 0 := sub_nonpos.mpr (hmax t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  exact div_nonneg_of_nonpos hnum (le_of_lt hden)

private theorem exists_norm_eq_abs_coord {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    ∃ i : Fin N, |v i| = ‖v‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin N ↦ ‖v j‖₊)
  refine ⟨i, le_antisymm ?_ ?_⟩
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (v i))]
    intro j
    have hle : ‖v j‖₊ ≤ ‖v i‖₊ := by
      rw [← hi]
      exact Finset.le_sup' (fun k : Fin N ↦ ‖v k‖₊) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hle)

/-! ### Section 1: Boolean Vertices, Threshold Margin, Fixed-Point Map, and Jacobian -/

/-- Box vertex `v(b)` corresponding to a Boolean state `b : Fin N → Bool`, with coordinates
`v(b)_i = κ_i / γ_i` if `b_i = true` and `0` if `b_i = false`. -/
noncomputable def boolVertex {N : ℕ} (κ γ : Fin N → ℝ) (b : Fin N → Bool) (i : Fin N) : ℝ :=
  if b i then κ i / γ i else 0

theorem boolVertex_def {N : ℕ} (κ γ : Fin N → ℝ) (b : Fin N → Bool) (i : Fin N) :
    boolVertex κ γ b i = if b i then κ i / γ i else 0 := by rfl

@[simp] theorem boolVertex_apply {N : ℕ} (κ γ : Fin N → ℝ) (b : Fin N → Bool) (i : Fin N) :
    boolVertex κ γ b i = if b i then κ i / γ i else 0 := by rfl

theorem boolVertex_eq_mul_boolIndicator {N : ℕ} (κ γ : Fin N → ℝ) (b : Fin N → Bool)
    (i : Fin N) :
    boolVertex κ γ b i = (κ i / γ i) * boolIndicator (b i) := by
  cases hb : b i <;> simp [boolVertex_apply, hb]

theorem boolVertex_mem_box {N : ℕ} {κ γ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (b : Fin N → Bool) (i : Fin N) :
    boolVertex κ γ b i ∈ Icc (0 : ℝ) (κ i / γ i) := by
  have hpos : 0 ≤ κ i / γ i := le_of_lt (div_pos (hκ i) (hγ i))
  cases hb : b i <;> simp [boolVertex_apply, hb, hpos]

/-- Separation margin `δ = min_j min(θ_j, κ_j / γ_j - θ_j)` of the threshold hyperplanes from
the faces of the invariant box `∏_j [0, κ_j / γ_j]`. -/
noncomputable def thresholdMargin {N : ℕ} [NeZero N] (κ γ θ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (θ j) (κ j / γ j - θ j))

theorem thresholdMargin_def {N : ℕ} [NeZero N] (κ γ θ : Fin N → ℝ) :
    thresholdMargin κ γ θ =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (θ j) (κ j / γ j - θ j)) := by rfl

theorem thresholdMargin_pos {N : ℕ} [NeZero N] {κ γ θ : Fin N → ℝ}
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j) :
    0 < thresholdMargin κ γ θ := by
  rw [thresholdMargin_def, Finset.lt_inf'_iff]
  intro j _
  exact lt_min (hθ j) (sub_pos.mpr (hθ_lt j))

theorem thresholdMargin_le_θ {N : ℕ} [NeZero N] (κ γ θ : Fin N → ℝ) (j : Fin N) :
    thresholdMargin κ γ θ ≤ θ j :=
  le_trans (Finset.inf'_le (fun k ↦ min (θ k) (κ k / γ k - θ k)) (Finset.mem_univ j))
    (min_le_left _ _)

theorem thresholdMargin_le_sub_θ {N : ℕ} [NeZero N] (κ γ θ : Fin N → ℝ) (j : Fin N) :
    thresholdMargin κ γ θ ≤ κ j / γ j - θ j :=
  le_trans (Finset.inf'_le (fun k ↦ min (θ k) (κ k / γ k - θ k)) (Finset.mem_univ j))
    (min_le_right _ _)

/-- Maximal literal count `C₀ = max_i L_i` across the Boolean regulatory rules `φ`. -/
noncomputable def maxLiteralCount {N : ℕ} [NeZero N]
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ (literalCount (φ i) : ℝ))

theorem maxLiteralCount_def {N : ℕ} [NeZero N]
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    maxLiteralCount φ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ (literalCount (φ i) : ℝ)) := by rfl

theorem maxLiteralCount_nonneg {N : ℕ} [NeZero N]
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    0 ≤ maxLiteralCount φ := by
  rw [maxLiteralCount_def]
  exact le_trans (Nat.cast_nonneg _)
    (Finset.le_sup' (fun i : Fin N ↦ (literalCount (φ i) : ℝ)) (Finset.mem_univ (0 : Fin N)))

/-- Recovery error prefactor `C = 2 * (max_i (κ_i / γ_i)) * C₀` (Theorem 4.3(i)). -/
noncomputable def recoveryConst {N : ℕ} [NeZero N] (κ γ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) : ℝ :=
  2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ κ i / γ i) * maxLiteralCount φ

theorem recoveryConst_def {N : ℕ} [NeZero N] (κ γ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    recoveryConst κ γ φ =
      2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ κ i / γ i) *
        maxLiteralCount φ := by rfl

theorem recoveryConst_nonneg {N : ℕ} [NeZero N] {κ γ : Fin N → ℝ}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    0 ≤ recoveryConst κ γ φ := by
  rw [recoveryConst_def]
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ κ i / γ i) :=
    le_trans (le_of_lt (div_pos (hκ 0) (hγ 0)))
      (Finset.le_sup' (fun i : Fin N ↦ κ i / γ i) (Finset.mem_univ (0 : Fin N)))
  have hC0 := maxLiteralCount_nonneg φ
  positivity

/-- Jacobian perturbation prefactor `C' = max_i (κ_i * L_i)` (Theorem 4.3(ii)). -/
noncomputable def perturbationConst {N : ℕ} [NeZero N] (κ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ κ i * (literalCount (φ i) : ℝ))

theorem perturbationConst_def {N : ℕ} [NeZero N] (κ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    perturbationConst κ φ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ κ i * (literalCount (φ i) : ℝ)) := by
  rfl

theorem perturbationConst_nonneg {N : ℕ} [NeZero N] {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) :
    0 ≤ perturbationConst κ φ := by
  rw [perturbationConst_def]
  have h0 : 0 ≤ κ 0 * (literalCount (φ 0) : ℝ) :=
    mul_nonneg (le_of_lt (hκ 0)) (Nat.cast_nonneg _)
  exact le_trans h0
    (Finset.le_sup' (fun i : Fin N ↦ κ i * (literalCount (φ i) : ℝ)) (Finset.mem_univ (0 : Fin N)))

/-- Fixed-point operator `G^λ(x)_i = (κ_i / γ_i) * Φ(φ_i)(x)` whose fixed points coincide with
the equilibria of `booleanSystemField`. -/
noncomputable def boolFixedPointMap {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (κ i / γ i) * deMorganPhi θ lam (φ i) x

theorem boolFixedPointMap_def {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    boolFixedPointMap κ γ θ φ lam x i = (κ i / γ i) * deMorganPhi θ lam (φ i) x := by rfl

@[simp] theorem boolFixedPointMap_apply {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    boolFixedPointMap κ γ θ φ lam x i = (κ i / γ i) * deMorganPhi θ lam (φ i) x := by rfl

/-- Fixed points of `boolFixedPointMap` are exactly equilibria of `booleanSystemField`. -/
theorem boolFixedPointMap_eq_self_iff_field_eq_zero {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ)
    (hγ : ∀ i, γ i ≠ 0) :
    boolFixedPointMap κ γ θ φ lam x = x ↔
      booleanSystemField κ γ θ (fun _ ↦ lam) φ x = 0 := by
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [boolFixedPointMap_apply] at hi
    simp only [booleanSystemField_apply, Pi.zero_apply, ← deMorganPhi_def]
    have hγi := hγ i
    have hmul : κ i * deMorganPhi θ lam (φ i) x = γ i * x i := by
      calc κ i * deMorganPhi θ lam (φ i) x
          = γ i * ((κ i / γ i) * deMorganPhi θ lam (φ i) x) := by field_simp [hγi]
        _ = γ i * x i := by rw [hi]
    linarith
  · have hi := congr_fun h i
    simp only [booleanSystemField_apply, Pi.zero_apply, ← deMorganPhi_def] at hi
    simp only [boolFixedPointMap_apply]
    have hγi := hγ i
    have hmul : κ i * deMorganPhi θ lam (φ i) x = γ i * x i := by linarith
    calc (κ i / γ i) * deMorganPhi θ lam (φ i) x
        = (κ i * deMorganPhi θ lam (φ i) x) / γ i := by ring
      _ = (γ i * x i) / γ i := by rw [hmul]
      _ = x i := mul_div_cancel_left₀ (x i) hγi

/-- Perturbation matrix `E(λ)_{ij} = κ_i * ∂Φ(φ_i)(x)/∂x_j` in the Jacobian decomposition
`J = -diag(γ) + E(λ)`. -/
noncomputable def booleanSystemPerturbation {N : ℕ} (κ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j ↦ κ i * deMorganGrad θ (fun _ ↦ lam) (φ i) x j)

theorem booleanSystemPerturbation_def {N : ℕ} (κ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ) :
    booleanSystemPerturbation κ θ φ lam x =
      Matrix.of (fun i j ↦ κ i * deMorganGrad θ (fun _ ↦ lam) (φ i) x j) := by rfl

@[simp] theorem booleanSystemPerturbation_apply {N : ℕ} (κ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ)
    (i j : Fin N) :
    booleanSystemPerturbation κ θ φ lam x i j =
      κ i * deMorganGrad θ (fun _ ↦ lam) (φ i) x j := by rfl

/-- Jacobian matrix `J = -diag(γ) + E(λ)` of `booleanSystemField κ γ θ (fun _ ↦ lam) φ` at `x`. -/
noncomputable def booleanSystemJacobian {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ -γ i) + booleanSystemPerturbation κ θ φ lam x

theorem booleanSystemJacobian_def {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ) :
    booleanSystemJacobian κ γ θ φ lam x =
      Matrix.diagonal (fun i ↦ -γ i) + booleanSystemPerturbation κ θ φ lam x := by rfl

@[simp] theorem booleanSystemJacobian_apply {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ)
    (i j : Fin N) :
    booleanSystemJacobian κ γ θ φ lam x i j =
      (if i = j then -γ i else 0) + κ i * deMorganGrad θ (fun _ ↦ lam) (φ i) x j := by
  simp [booleanSystemJacobian_def, Matrix.diagonal]

/-- `booleanSystemJacobian` represents the exact Fréchet derivative of `booleanSystemField`. -/
theorem hasFDerivAt_booleanSystemField {N : ℕ} (κ γ θ : Fin N → ℝ)
    (φ : Fin N → PropositionalLogic.PropFormula (Fin N)) (lam : ℝ) (x : Fin N → ℝ) :
    HasFDerivAt (booleanSystemField κ γ θ (fun _ ↦ lam) φ)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (booleanSystemJacobian κ γ θ φ lam x))) x := by
  have hcoord : ∀ i : Fin N,
      HasFDerivAt (fun y ↦ booleanSystemField κ γ θ (fun _ ↦ lam) φ y i)
        ((κ i • ∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) (φ i) x j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) -
          (γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x := by
    intro i
    have hphi : HasFDerivAt (fun y ↦ κ i * deMorganPhi θ lam (φ i) y)
        (κ i • ∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) (φ i) x j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) x :=
      (hasFDerivAt_deMorganPhi θ lam (φ i) x).const_mul (κ i)
    have hlin : HasFDerivAt (fun y : Fin N → ℝ ↦ γ i * y i)
        (γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt.const_mul (γ i)
    have hfun : (fun y ↦ booleanSystemField κ γ θ (fun _ ↦ lam) φ y i) =
        (fun y ↦ κ i * deMorganPhi θ lam (φ i) y) - fun y ↦ γ i * y i :=
      funext fun y ↦ by rw [booleanSystemField_apply, ← deMorganPhi_def]; rfl
    rw [hfun]
    exact hphi.sub hlin
  have hpi : HasFDerivAt (booleanSystemField κ γ θ (fun _ ↦ lam) φ)
      (ContinuousLinearMap.pi fun i ↦
        (κ i • ∑ j : Fin N, deMorganGrad θ (fun _ ↦ lam) (φ i) x j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) -
          (γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x :=
    hasFDerivAt_pi.mpr hcoord
  convert hpi using 1
  ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    booleanSystemJacobian_apply, ContinuousLinearMap.pi_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hdiag : (∑ j : Fin N, (if i = j then -γ i else 0) * v j) = -(γ i * v i) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  rw [hdiag]
  have hsum : (∑ j : Fin N, κ i * deMorganGrad θ (fun _ ↦ lam) (φ i) x j * v j) =
      ∑ j : Fin N, κ i * (deMorganGrad θ (fun _ ↦ lam) (φ i) x j * v j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-! ### Section 2: Separation, Constant Discretization, and Disjointness on Vertex Balls -/

/-- Every state in `Metric.closedBall (boolVertex κ γ b) (δ / 2)` is separated from every threshold
hyperplane by at least `δ / 2`, and has threshold discretization equal to `b`. -/
theorem sep_and_thresholdDisc_of_mem_closedBall_boolVertex {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    (b : Fin N → Bool) {x : Fin N → ℝ}
    (hx : x ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2)) :
    (∀ j : Fin N, thresholdMargin κ γ θ / 2 ≤ |x j - θ j|) ∧ thresholdDisc θ x = b := by
  set δ := thresholdMargin κ γ θ
  have hδ : 0 < δ := thresholdMargin_pos hθ hθ_lt
  have hnorm : ‖x - boolVertex κ γ b‖ ≤ δ / 2 := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have hcoord : ∀ j : Fin N, |x j - boolVertex κ γ b j| ≤ δ / 2 := fun j ↦ by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using le_trans (norm_le_pi_norm (x - boolVertex κ γ b) j)
      hnorm
  have hpair : ∀ j : Fin N, δ / 2 ≤ |x j - θ j| ∧ thresholdDisc θ x j = b j := by
    intro j
    have hcj := abs_le.mp (hcoord j)
    cases hb : b j
    · simp only [boolVertex_apply, hb, Bool.false_eq_true, ↓reduceIte, sub_zero] at hcj
      have hδθ : δ ≤ θ j := thresholdMargin_le_θ κ γ θ j
      have hgap : δ / 2 ≤ θ j - x j := by linarith
      have hlt : x j < θ j := by linarith
      refine ⟨?_, (thresholdDisc_eq_false_iff θ x j).mpr (le_of_lt hlt)⟩
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact hgap
    · simp only [boolVertex_apply, hb, ↓reduceIte] at hcj
      have hδsub : δ ≤ κ j / γ j - θ j := thresholdMargin_le_sub_θ κ γ θ j
      have hgap : δ / 2 ≤ x j - θ j := by linarith
      have hgt : θ j < x j := by linarith
      refine ⟨?_, (thresholdDisc_eq_true_iff θ x j).mpr hgt⟩
      rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hgap
  exact ⟨fun j ↦ (hpair j).1, funext fun j ↦ (hpair j).2⟩

/-- Closed vertex balls of radius `δ / 2` around distinct Boolean states are disjoint. -/
theorem disjoint_closedBall_boolVertex {N : ℕ} [NeZero N] {κ γ θ : Fin N → ℝ}
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    {b₁ b₂ : Fin N → Bool} (hne : b₁ ≠ b₂) :
    Disjoint (Metric.closedBall (boolVertex κ γ b₁) (thresholdMargin κ γ θ / 2))
      (Metric.closedBall (boolVertex κ γ b₂) (thresholdMargin κ γ θ / 2)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b₁ hx₁).2
  have h2 := (sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b₂ hx₂).2
  exact hne (h1.symm.trans h2)

/-! ### Section 3: Contraction on the Vertex Ball and Fixed-Point Recovery (Steps 1–2) -/

/-- Distance bound from `boolFixedPointMap κ γ θ φ lam x` to `boolVertex κ γ b` on the vertex
ball `B_r` (Step 1). -/
theorem norm_boolFixedPointMap_sub_boolVertex_le {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    {b : Fin N → Bool} (hb : ∀ i, PropositionalLogic.eval b (φ i) = b i)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : Fin N → ℝ}
    (hx : x ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2)) :
    ‖boolFixedPointMap κ γ θ φ lam x - boolVertex κ γ b‖ ≤
      (recoveryConst κ γ φ / 2) * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) := by
  set δ := thresholdMargin κ γ θ
  obtain ⟨hsep, hdisc⟩ := sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b hx
  have hC_nonneg : 0 ≤ recoveryConst κ γ φ / 2 :=
    div_nonneg (recoveryConst_nonneg hκ hγ φ) (by norm_num)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nonneg (le_of_lt (Real.exp_pos _)))]
  intro i
  simp only [Pi.sub_apply, boolFixedPointMap_apply, boolVertex_eq_mul_boolIndicator,
    Real.norm_eq_abs, ← mul_sub]
  rw [abs_mul, abs_of_pos (div_pos (hκ i) (hγ i))]
  have heval : PropositionalLogic.eval (thresholdDisc θ x) (φ i) = b i := by
    rw [hdisc, hb i]
  have hphi := abs_deMorganPhi_sub_eval_le θ (φ i) x hlam hsep
  rw [heval] at hphi
  have hratio_le : κ i / γ i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) :=
    Finset.le_sup' (fun k : Fin N ↦ κ k / γ k) (Finset.mem_univ i)
  have hlit_le : (literalCount (φ i) : ℝ) ≤ maxLiteralCount φ :=
    Finset.le_sup' (fun k : Fin N ↦ (literalCount (φ k) : ℝ)) (Finset.mem_univ i)
  have hC_half : recoveryConst κ γ φ / 2 =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) * maxLiteralCount φ := by
    rw [recoveryConst_def]; ring
  rw [hC_half]
  calc (κ i / γ i) * |deMorganPhi θ lam (φ i) x - boolIndicator (b i)|
      ≤ (κ i / γ i) * ((literalCount (φ i) : ℝ) * Real.exp (-(lam * (δ / 2)))) :=
        mul_le_mul_of_nonneg_left hphi (le_of_lt (div_pos (hκ i) (hγ i)))
    _ = ((κ i / γ i) * (literalCount (φ i) : ℝ)) * Real.exp (-(lam * (δ / 2))) := by ring
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) *
          maxLiteralCount φ) * Real.exp (-(lam * (δ / 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul hratio_le hlit_le (Nat.cast_nonneg _)
          (le_trans (le_of_lt (div_pos (hκ i) (hγ i))) hratio_le)

/-- Exponentially small Lipschitz bound for `boolFixedPointMap` on the vertex ball `B_r`
(Step 1). -/
theorem norm_boolFixedPointMap_sub_le_on_ball {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    (b : Fin N → Bool) {lam : ℝ} (hlam : 0 < lam) {x y : Fin N → ℝ}
    (hx : x ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2))
    (hy : y ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2)) :
    ‖boolFixedPointMap κ γ θ φ lam x - boolFixedPointMap κ γ θ φ lam y‖ ≤
      (recoveryConst κ γ φ / 2) * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) *
        ‖x - y‖ := by
  set δ := thresholdMargin κ γ θ
  have hC_nonneg : 0 ≤ recoveryConst κ γ φ / 2 :=
    div_nonneg (recoveryConst_nonneg hκ hγ φ) (by norm_num)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Pi.sub_apply, boolFixedPointMap_apply, Real.norm_eq_abs, ← mul_sub]
  rw [abs_mul, abs_of_pos (div_pos (hκ i) (hγ i))]
  have hphi := abs_deMorganPhi_sub_le_on_convex θ (φ i) (convex_closedBall _ _) hlam
    (fun z hz ↦ (sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b hz).1) hx hy
  have hratio_le : κ i / γ i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) :=
    Finset.le_sup' (fun k : Fin N ↦ κ k / γ k) (Finset.mem_univ i)
  have hlit_le : (literalCount (φ i) : ℝ) ≤ maxLiteralCount φ :=
    Finset.le_sup' (fun k : Fin N ↦ (literalCount (φ k) : ℝ)) (Finset.mem_univ i)
  have hC_half : recoveryConst κ γ φ / 2 =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) * maxLiteralCount φ := by
    rw [recoveryConst_def]; ring
  rw [hC_half]
  calc (κ i / γ i) * |deMorganPhi θ lam (φ i) x - deMorganPhi θ lam (φ i) y|
      ≤ (κ i / γ i) *
          ((literalCount (φ i) : ℝ) * lam * Real.exp (-(lam * (δ / 2))) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hphi (le_of_lt (div_pos (hκ i) (hγ i)))
    _ = ((κ i / γ i) * (literalCount (φ i) : ℝ)) *
          (lam * Real.exp (-(lam * (δ / 2))) * ‖x - y‖) := by ring
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) *
          maxLiteralCount φ) * (lam * Real.exp (-(lam * (δ / 2))) * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hratio_le hlit_le (Nat.cast_nonneg _)
          (le_trans (le_of_lt (div_pos (hκ i) (hγ i))) hratio_le)
    _ = (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ κ k / γ k) *
          maxLiteralCount φ) * lam * Real.exp (-(lam * (δ / 2))) * ‖x - y‖ := by ring

/-- Under the steepness inequalities of Step 1, `boolFixedPointMap` restricts to a `(1 / 2)`-
contraction on the closed vertex ball `B_r`, yielding a unique fixed point (and hence a unique
equilibrium of `booleanSystemField`) inside `B_r` satisfying the exponential accuracy bound. -/
theorem exists_unique_equilibrium_on_ball {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    {b : Fin N → Bool} (hb : ∀ i, PropositionalLogic.eval b (φ i) = b i)
    {lam : ℝ} (hlam : 0 < lam)
    (hself_bound :
      (recoveryConst κ γ φ / 2) * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) ≤
        thresholdMargin κ γ θ / 2)
    (hcontr_bound :
      (recoveryConst κ γ φ / 2) * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) ≤
        1 / 2) :
    ∃ xStar ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2),
      booleanSystemField κ γ θ (fun _ ↦ lam) φ xStar = 0 ∧
      (∀ y ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2),
        booleanSystemField κ γ θ (fun _ ↦ lam) φ y = 0 → y = xStar) ∧
      ‖xStar - boolVertex κ γ b‖ ≤
        recoveryConst κ γ φ * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) := by
  set δ := thresholdMargin κ γ θ
  set B : Set (Fin N → ℝ) := Metric.closedBall (boolVertex κ γ b) (δ / 2)
  have hδ : 0 < δ := thresholdMargin_pos hθ hθ_lt
  have hself : ∀ x ∈ B, boolFixedPointMap κ γ θ φ lam x ∈ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (norm_boolFixedPointMap_sub_boolVertex_le hκ hγ hθ hθ_lt hb (le_of_lt hlam) hx)
      hself_bound
  let g : B → B := fun x ↦ ⟨boolFixedPointMap κ γ θ φ lam x.1, hself x.1 x.2⟩
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (boolFixedPointMap κ γ θ φ lam x.1) (boolFixedPointMap κ γ θ φ lam y.1) ≤
      (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact le_trans (norm_boolFixedPointMap_sub_le_on_ball hκ hγ hθ hθ_lt b hlam x.2 y.2)
      (mul_le_mul_of_nonneg_right hcontr_bound (norm_nonneg _))
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) g := ⟨by norm_num, hlip⟩
  have : CompleteSpace (Fin N → ℝ) := FiniteDimensional.completeSpace ℝ (Fin N → ℝ)
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let v₀ : B := ⟨boolVertex κ γ b, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨xStarSub, hxStar_fix, _, _⟩ := hcontr.exists_fixedPoint v₀ (edist_ne_top v₀ (g v₀))
  refine ⟨xStarSub.1, xStarSub.2, ?_, ?_, ?_⟩
  · have hfix : boolFixedPointMap κ γ θ φ lam xStarSub.1 = xStarSub.1 :=
      congr_arg Subtype.val hxStar_fix
    exact (boolFixedPointMap_eq_self_iff_field_eq_zero κ γ θ φ lam xStarSub.1
      (fun i ↦ ne_of_gt (hγ i))).mp hfix
  · intro y hy hy0
    have hyfix : boolFixedPointMap κ γ θ φ lam y = y :=
      (boolFixedPointMap_eq_self_iff_field_eq_zero κ γ θ φ lam y
        (fun i ↦ ne_of_gt (hγ i))).mpr hy0
    have hxfix : boolFixedPointMap κ γ θ φ lam xStarSub.1 = xStarSub.1 :=
      congr_arg Subtype.val hxStar_fix
    have hle : ‖y - xStarSub.1‖ ≤ (1 / 2) * ‖y - xStarSub.1‖ := by
      calc ‖y - xStarSub.1‖
          = ‖boolFixedPointMap κ γ θ φ lam y - boolFixedPointMap κ γ θ φ lam xStarSub.1‖ := by
            rw [hyfix, hxfix]
        _ ≤ (recoveryConst κ γ φ / 2) * lam * Real.exp (-(lam * (δ / 2))) * ‖y - xStarSub.1‖ :=
            norm_boolFixedPointMap_sub_le_on_ball hκ hγ hθ hθ_lt b hlam hy xStarSub.2
        _ ≤ (1 / 2) * ‖y - xStarSub.1‖ := mul_le_mul_of_nonneg_right hcontr_bound (norm_nonneg _)
    have hzero : ‖y - xStarSub.1‖ = 0 := by linarith [norm_nonneg (y - xStarSub.1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · have hfix : boolFixedPointMap κ γ θ φ lam xStarSub.1 = xStarSub.1 :=
      congr_arg Subtype.val hxStar_fix
    have h1 : ‖xStarSub.1 - boolVertex κ γ b‖ ≤
        (recoveryConst κ γ φ / 2) * Real.exp (-(lam * (δ / 2))) := by
      have h := norm_boolFixedPointMap_sub_boolVertex_le hκ hγ hθ hθ_lt hb (le_of_lt hlam)
        xStarSub.2
      rwa [hfix] at h
    have hC0 := recoveryConst_nonneg hκ hγ φ
    have hexp0 : 0 ≤ Real.exp (-(lam * (δ / 2))) := le_of_lt (Real.exp_pos _)
    nlinarith

/-! ### Section 4: Gershgorin Spectral Bound and Nonlinear ODE Exponential Stability (Step 3) -/

/-- Row-sum bound on the Jacobian perturbation matrix `E(λ)` at any point `x ∈ B_r`. -/
theorem sum_abs_booleanSystemPerturbation_le {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    (b : Fin N → Bool) {lam : ℝ} (hlam : 0 < lam) {x : Fin N → ℝ}
    (hx : x ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2)) (i : Fin N) :
    ∑ j : Fin N, |booleanSystemPerturbation κ θ φ lam x i j| ≤
      perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) := by
  set δ := thresholdMargin κ γ θ
  have hsep := (sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b hx).1
  have hgrad := sum_abs_deMorganGrad_le_of_sep θ (φ i) x hlam hsep
  have hC'_le : κ i * (literalCount (φ i) : ℝ) ≤ perturbationConst κ φ :=
    Finset.le_sup' (fun k : Fin N ↦ κ k * (literalCount (φ k) : ℝ)) (Finset.mem_univ i)
  calc ∑ j : Fin N, |booleanSystemPerturbation κ θ φ lam x i j|
      = ∑ j : Fin N, κ i * |deMorganGrad θ (fun _ ↦ lam) (φ i) x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [booleanSystemPerturbation_apply, abs_mul, abs_of_pos (hκ i)]
    _ = κ i * ∑ j : Fin N, |deMorganGrad θ (fun _ ↦ lam) (φ i) x j| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ κ i * ((literalCount (φ i) : ℝ) * lam * Real.exp (-(lam * (δ / 2)))) :=
        mul_le_mul_of_nonneg_left hgrad (le_of_lt (hκ i))
    _ = (κ i * (literalCount (φ i) : ℝ)) * (lam * Real.exp (-(lam * (δ / 2)))) := by ring
    _ ≤ perturbationConst κ φ * (lam * Real.exp (-(lam * (δ / 2)))) :=
        mul_le_mul_of_nonneg_right hC'_le (by positivity)
    _ = perturbationConst κ φ * lam * Real.exp (-(lam * (δ / 2))) := by ring

/-- Gershgorin localization of complex eigenvalues of `booleanSystemJacobian`: every complex
eigenvalue `μ` lies within `C' * λ * exp(-(λ * δ / 2))` of some `-γ_i`, and therefore satisfies
`μ.re ≤ -min_k γ_k + C' * λ * exp(-(λ * δ / 2))` (Theorem 4.3(ii)). -/
theorem eigenvalue_re_le_of_mem_closedBall_boolVertex {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    (b : Fin N → Bool) {lam : ℝ} (hlam : 0 < lam) {x : Fin N → ℝ}
    (hx : x ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2))
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((booleanSystemJacobian κ γ θ φ lam x).map Complex.ofReal)) μ) :
    (∃ i : Fin N, ‖μ + (γ i : ℂ)‖ ≤
        perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2)))) ∧
      μ.re ≤ -(Finset.univ.inf' Finset.univ_nonempty γ) +
        perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) := by
  set Jc : Matrix (Fin N) (Fin N) ℂ :=
    (booleanSystemJacobian κ γ θ φ lam x).map Complex.ofReal
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinRowDisk_iff] at hi
  have hdiag : Jc i i = (-(γ i : ℂ)) + (booleanSystemPerturbation κ θ φ lam x i i : ℂ) := by
    simp [Jc, booleanSystemJacobian_apply]
  have hoff : Jc.offDiagRowSum i =
      ∑ j ∈ Finset.univ.erase i, |booleanSystemPerturbation κ θ φ lam x i j| := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [Jc, booleanSystemJacobian_apply, hne]
  have hbound_i : ‖μ + (γ i : ℂ)‖ ≤
      perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) := by
    have hsplit : μ + (γ i : ℂ) =
        (μ - Jc i i) + (booleanSystemPerturbation κ θ φ lam x i i : ℂ) := by
      rw [hdiag]; ring
    have hsum_erase :
        (∑ j ∈ Finset.univ.erase i, |booleanSystemPerturbation κ θ φ lam x i j|) +
          |booleanSystemPerturbation κ θ φ lam x i i| =
        ∑ j : Fin N, |booleanSystemPerturbation κ θ φ lam x i j| := by
      rw [add_comm]
      exact Finset.add_sum_erase Finset.univ
        (fun j ↦ |booleanSystemPerturbation κ θ φ lam x i j|) (Finset.mem_univ i)
    calc ‖μ + (γ i : ℂ)‖
        ≤ ‖μ - Jc i i‖ + ‖(booleanSystemPerturbation κ θ φ lam x i i : ℂ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ Jc.offDiagRowSum i + |booleanSystemPerturbation κ θ φ lam x i i| := by
          gcongr
          simp
      _ = ∑ j : Fin N, |booleanSystemPerturbation κ θ φ lam x i j| := by
          rw [hoff, hsum_erase]
      _ ≤ perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))) :=
          sum_abs_booleanSystemPerturbation_le hκ hθ hθ_lt b hlam hx i
  refine ⟨⟨i, hbound_i⟩, ?_⟩
  have hre : μ.re + γ i ≤ ‖μ + (γ i : ℂ)‖ := by
    have h1 := Complex.re_le_norm (μ + (γ i : ℂ))
    simpa using h1
  have hγ_min : Finset.univ.inf' Finset.univ_nonempty γ ≤ γ i :=
    Finset.inf'_le γ (Finset.mem_univ i)
  linarith

/-- Nonlinear local exponential stability in the `ℓ^∞` norm: if `x* ∈ B_r` is an equilibrium and
`Metric.closedBall x* r₁ ⊆ B_r` with `0 < r₀ < r₁` and spectral gap
`α = min_i γ_i - C' * λ * exp(-(λ * δ / 2)) > 0`, then every global ODE solution starting in
`Metric.closedBall x* r₀` decays exponentially to `x*` at rate `α`. -/
theorem booleanSystem_local_exp_stability {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    (b : Fin N → Bool) {lam r₀ r₁ : ℝ} (hlam : 0 < lam) (hr₀₁ : r₀ < r₁)
    {xStar : Fin N → ℝ}
    (hxStar_ball : xStar ∈ Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2))
    (hxStar_eq : booleanSystemField κ γ θ (fun _ ↦ lam) φ xStar = 0)
    (hsub : Metric.closedBall xStar r₁ ⊆
      Metric.closedBall (boolVertex κ γ b) (thresholdMargin κ γ θ / 2))
    (hα_pos : 0 < Finset.univ.inf' Finset.univ_nonempty γ -
      perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2))))
    {x₀ : Fin N → ℝ} {x : ℝ → (Fin N → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ booleanSystemField κ γ θ (fun _ ↦ lam) φ) x₀ x)
    (hx₀ : x₀ ∈ Metric.closedBall xStar r₀) :
    ∀ t ≥ 0, ‖x t - xStar‖ ≤ ‖x₀ - xStar‖ *
      Real.exp (-((Finset.univ.inf' Finset.univ_nonempty γ -
        perturbationConst κ φ * lam * Real.exp (-(lam * (thresholdMargin κ γ θ / 2)))) * t)) := by
  set δ := thresholdMargin κ γ θ
  set γmin := Finset.univ.inf' Finset.univ_nonempty γ
  set M := perturbationConst κ φ * lam * Real.exp (-(lam * (δ / 2)))
  set α := γmin - M
  have hx₀_norm : ‖x₀ - xStar‖ ≤ r₀ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx₀
  have hstrict : ∀ β ∈ Ioo (0 : ℝ) α, ∀ ε ∈ Ioo (0 : ℝ) (r₁ - r₀), ∀ t ≥ 0,
      ‖x t - xStar‖ < (‖x₀ - xStar‖ + ε) * Real.exp (-(β * t)) := by
    intro β hβ ε hε
    let R : ℝ → ℝ := fun t ↦ (‖x₀ - xStar‖ + ε) * Real.exp (-(β * t))
    have hR_pos : ∀ t, 0 < R t := fun t ↦
      mul_pos (by linarith [norm_nonneg (x₀ - xStar), hε.1]) (Real.exp_pos _)
    have hR_le : ∀ t ≥ 0, R t ≤ r₁ := fun t ht ↦ by
      have hexp : Real.exp (-(β * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hβ.1])
      have h1 : R t ≤ ‖x₀ - xStar‖ + ε := by
        simpa [R] using mul_le_mul_of_nonneg_left hexp
          (by linarith [norm_nonneg (x₀ - xStar), hε.1])
      linarith [hε.2]
    have hR_deriv : ∀ t, HasDerivAt R (-(β * R t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(β * s)) (-β) t := by
        simpa using ((hasDerivAt_id t).const_mul β).fun_neg
      convert (h1.exp).const_mul (‖x₀ - xStar‖ + ε) using 1
      simp only [R]; ring
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ R t ≤ ‖x t - xStar‖}
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
    have hS_closed : IsClosed S := by
      have hcont_diff : ContinuousOn (fun t ↦ ‖x t - xStar‖ - R t) (Ici 0) :=
        (hx.continuousOn.sub continuousOn_const).norm.sub
          (continuousOn_const.mul ((continuous_const.mul continuous_id).neg.rexp.continuousOn))
      have heq : S = Ici 0 ∩ (fun t ↦ ‖x t - xStar‖ - R t) ⁻¹' Ici 0 := by
        ext t; simp [S, sub_nonneg]
      rw [heq]
      exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    set t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
      · exfalso
        have h0' := ht₁_mem.2
        rw [← h0, hx.apply_zero] at h0'
        simp only [R, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0'
        linarith [hε.1]
      · exact hpos
    have hlt_before : ∀ t ∈ Ico (0 : ℝ) t₁, ‖x t - xStar‖ < R t := by
      intro t ht
      by_contra hge
      push Not at hge
      exact absurd (csInf_le hS_bdd ⟨ht.1, hge⟩) (not_le_of_gt ht.2)
    have ht₁_eq : ‖x t₁ - xStar‖ = R t₁ := by
      refine le_antisymm ?_ ht₁_mem.2
      have hlim_x : ContinuousWithinAt (fun t ↦ ‖x t - xStar‖) (Icc 0 t₁) t₁ :=
        ((hx.continuousOn.sub continuousOn_const).norm t₁ ht₁_mem.1).mono (fun t ht ↦ ht.1)
      have hlim_R : ContinuousWithinAt R (Icc 0 t₁) t₁ :=
        (continuous_const.mul ((continuous_const.mul continuous_id).neg.rexp)).continuousWithinAt
      have h1 : Tendsto (fun t ↦ ‖x t - xStar‖) (𝓝[Ico 0 t₁] t₁) (𝓝 ‖x t₁ - xStar‖) :=
        hlim_x.tendsto.mono_left (nhdsWithin_mono t₁ Ico_subset_Icc_self)
      have h2 : Tendsto R (𝓝[Ico 0 t₁] t₁) (𝓝 (R t₁)) :=
        hlim_R.tendsto.mono_left (nhdsWithin_mono t₁ Ico_subset_Icc_self)
      have : NeBot (𝓝[Ico 0 t₁] t₁) := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]
        exact nhdsLT_neBot t₁
      exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun t ht ↦
        le_of_lt (hlt_before t ht))
    have hle_Icc : ∀ t ∈ Icc (0 : ℝ) t₁, ‖x t - xStar‖ ≤ R t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact le_of_eq ht₁_eq
      · exact le_of_lt (hlt_before t ⟨ht.1, hlt⟩)
    have hxt₁_in_B : x t₁ ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2) := by
      apply hsub
      rw [Metric.mem_closedBall, dist_eq_norm, ht₁_eq]
      exact hR_le t₁ ht₁_mem.1
    obtain ⟨i, hi_eq⟩ := exists_norm_eq_abs_coord (x t₁ - xStar)
    simp only [Pi.sub_apply, ht₁_eq] at hi_eq
    have hxd : HasDerivAt (fun t ↦ x t i - xStar i)
        (κ i * (deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar) -
          γ i * (x t₁ i - xStar i)) t₁ := by
      have hproj :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt (x := x t₁)
      have hcoord : HasDerivAt (fun t ↦ x t i - xStar i)
          (booleanSystemField κ γ θ (fun _ ↦ lam) φ (x t₁) i) t₁ := by
        simpa [Function.comp_def] using (hproj.comp_hasDerivAt t₁ (hx.hasDerivAt ht₁_pos)).sub_const
          (xStar i)
      have heq0 := congr_fun hxStar_eq i
      simp only [booleanSystemField_apply, Pi.zero_apply, ← deMorganPhi_def] at heq0
      convert hcoord using 1
      rw [booleanSystemField_apply, ← deMorganPhi_def]
      linarith
    have hphi_diff : κ i * |deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar| ≤
        M * R t₁ := by
      have hlip := abs_deMorganPhi_sub_le_on_convex θ (φ i) (convex_closedBall _ _) hlam
        (fun z hz ↦ (sep_and_thresholdDisc_of_mem_closedBall_boolVertex hθ hθ_lt b hz).1)
        hxt₁_in_B hxStar_ball
      have hC'_le : κ i * (literalCount (φ i) : ℝ) ≤ perturbationConst κ φ :=
        Finset.le_sup' (fun k : Fin N ↦ κ k * (literalCount (φ k) : ℝ)) (Finset.mem_univ i)
      calc κ i * |deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar|
          ≤ κ i * ((literalCount (φ i) : ℝ) * lam * Real.exp (-(lam * (δ / 2))) *
              ‖x t₁ - xStar‖) :=
            mul_le_mul_of_nonneg_left hlip (le_of_lt (hκ i))
        _ = (κ i * (literalCount (φ i) : ℝ)) *
              (lam * Real.exp (-(lam * (δ / 2))) * R t₁) := by rw [ht₁_eq]; ring
        _ ≤ perturbationConst κ φ * (lam * Real.exp (-(lam * (δ / 2))) * R t₁) :=
            mul_le_mul_of_nonneg_right hC'_le (by have := hR_pos t₁; positivity)
        _ = M * R t₁ := by simp only [M]; ring
    have hγi : γmin ≤ γ i := Finset.inf'_le γ (Finset.mem_univ i)
    have hRt₁ : 0 < R t₁ := hR_pos t₁
    have hγR : γmin * R t₁ ≤ γ i * R t₁ := mul_le_mul_of_nonneg_right hγi (le_of_lt hRt₁)
    have hβ_lt : β < γmin - M := hβ.2
    rcases abs_cases (x t₁ i - xStar i) with ⟨hsign, _⟩ | ⟨hsign, _⟩
    · have hval : x t₁ i - xStar i = R t₁ := by linarith
      have hmax : ∀ t ∈ Icc (0 : ℝ) t₁, (x t i - xStar i) - R t ≤ (x t₁ i - xStar i) - R t₁ := by
        intro t ht
        have h1 : x t i - xStar i ≤ ‖x t - xStar‖ :=
          le_trans (le_abs_self _)
            (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x t - xStar) i)
        linarith [hle_Icc t ht]
      have hd0 := deriv_nonneg_of_isMaxOn_Icc ht₁_pos hmax (hxd.sub (hR_deriv t₁))
      have hbound : κ i * (deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar) ≤
          M * R t₁ :=
        le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt (hκ i))) hphi_diff
      rw [hval] at hd0
      nlinarith
    · have hval : x t₁ i - xStar i = -R t₁ := by linarith
      have hmax : ∀ t ∈ Icc (0 : ℝ) t₁,
          -(x t i - xStar i) - R t ≤ -(x t₁ i - xStar i) - R t₁ := by
        intro t ht
        have h1 : -(x t i - xStar i) ≤ ‖x t - xStar‖ :=
          le_trans (neg_le_abs _)
            (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x t - xStar) i)
        linarith [hle_Icc t ht]
      have hd0 := deriv_nonneg_of_isMaxOn_Icc ht₁_pos hmax (hxd.neg.sub (hR_deriv t₁))
      have hbound : -(κ i * (deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar)) ≤
          M * R t₁ := by
        have h1 : -(deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar) ≤
            |deMorganPhi θ lam (φ i) (x t₁) - deMorganPhi θ lam (φ i) xStar| := neg_le_abs _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hκ i))
        linarith
      rw [hval] at hd0
      nlinarith
  -- Pass to the limit `ε → 0⁺` and then `β → α⁻`.
  intro t ht
  have hle_beta : ∀ β ∈ Ioo (0 : ℝ) α, ‖x t - xStar‖ ≤ ‖x₀ - xStar‖ * Real.exp (-(β * t)) := by
    intro β hβ
    have htend_eps : Tendsto
        (fun n : ℕ ↦ (‖x₀ - xStar‖ + (r₁ - r₀) / ((n : ℝ) + 2)) * Real.exp (-(β * t)))
        atTop (𝓝 (‖x₀ - xStar‖ * Real.exp (-(β * t)))) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (r₁ - r₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add hdiv).mul_const (Real.exp (-(β * t)))
    refine ge_of_tendsto htend_eps (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε_pos : 0 < (r₁ - r₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr₀₁) hn_pos
    have hε_lt : (r₁ - r₀) / ((n : ℝ) + 2) < r₁ - r₀ := by
      rw [div_lt_iff₀ hn_pos]
      nlinarith [sub_pos.mpr hr₀₁]
    exact le_of_lt (hstrict β hβ _ ⟨hε_pos, hε_lt⟩ t ht)
  have htend_beta : Tendsto
      (fun n : ℕ ↦ ‖x₀ - xStar‖ * Real.exp (-((α - α / ((n : ℝ) + 2)) * t)))
      atTop (𝓝 (‖x₀ - xStar‖ * Real.exp (-(α * t)))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ α / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hβlim : Tendsto (fun n : ℕ ↦ α - α / ((n : ℝ) + 2)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.sub hdiv
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((hβlim.mul_const t).neg)).const_mul ‖x₀ - xStar‖
  refine ge_of_tendsto htend_beta (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hβ_pos : 0 < α - α / ((n : ℝ) + 2) := by
    have : α / ((n : ℝ) + 2) < α := by
      rw [div_lt_iff₀ hn_pos]
      nlinarith [hα_pos]
    linarith
  have hβ_lt : α - α / ((n : ℝ) + 2) < α := by
    linarith [div_pos hα_pos hn_pos]
  exact hle_beta _ ⟨hβ_pos, hβ_lt⟩

/-! ### Section 5: Headline Theorem 4.3 (`thm:boolean_recovery`) -/

/-- **Theorem 4.3 (`thm:boolean_recovery`)**: Every fixed point `b` of the Boolean network is
recovered as a unique equilibrium `x*(λ)` inside the vertex ball `B_r(v(b))` for all sufficiently
large steepnesses `λ ≥ λ₀`, with:
(i) exponential accuracy `‖x*(λ) - v(b)‖ ≤ C * exp(-(λ * δ / 2))` and coordinate convergence
    `x*(λ)_i → v(b)_i` as `λ → ∞`,
(ii) Jacobian decomposition `J = -diag(γ) + E(λ)` with row-sum bound
    `≤ C' * λ * exp(-(λ * δ / 2))`, strictly negative eigenvalue real parts
    `μ.re ≤ -min_i γ_i + C' * λ * exp(-(λ * δ / 2)) < 0`, and nonlinear local exponential decay
    for all ODE trajectories initialized in `Metric.closedBall (x*(λ)) (δ / 4)`. -/
theorem theorem_boolean_recovery {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    {b : Fin N → Bool} (hb : ∀ i, PropositionalLogic.eval b (φ i) = b i) :
    ∃ (lam₀ : ℝ) (xStar : ℝ → (Fin N → ℝ)),
      0 < lam₀ ∧
      (∀ lam ≥ lam₀,
        let δ := thresholdMargin κ γ θ
        let γmin := Finset.univ.inf' Finset.univ_nonempty γ
        let M := perturbationConst κ φ * lam * Real.exp (-(lam * (δ / 2)))
        xStar lam ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2) ∧
        booleanSystemField κ γ θ (fun _ ↦ lam) φ (xStar lam) = 0 ∧
        (∀ y ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2),
          booleanSystemField κ γ θ (fun _ ↦ lam) φ y = 0 → y = xStar lam) ∧
        ‖xStar lam - boolVertex κ γ b‖ ≤ recoveryConst κ γ φ * Real.exp (-(lam * (δ / 2))) ∧
        (∀ i : Fin N, ∑ j : Fin N, |booleanSystemPerturbation κ θ φ lam (xStar lam) i j| ≤ M) ∧
        -γmin + M < 0 ∧
        (∀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin' ((booleanSystemJacobian κ γ θ φ lam (xStar lam)).map Complex.ofReal))
            μ →
          μ.re ≤ -γmin + M) ∧
        (∀ (x₀ : Fin N → ℝ) (x : ℝ → (Fin N → ℝ)),
          ODE.IsGlobalODESolutionIci (fun _ ↦ booleanSystemField κ γ θ (fun _ ↦ lam) φ) x₀ x →
          x₀ ∈ Metric.closedBall (xStar lam) (δ / 4) →
          ∀ t ≥ 0, ‖x t - xStar lam‖ ≤ ‖x₀ - xStar lam‖ * Real.exp (-((γmin - M) * t)))) ∧
      Tendsto xStar atTop (𝓝 (boolVertex κ γ b)) ∧
      (∀ i : Fin N, Tendsto (fun lam ↦ xStar lam i) atTop (𝓝 (boolVertex κ γ b i))) := by
  classical
  set δ := thresholdMargin κ γ θ
  set γmin := Finset.univ.inf' Finset.univ_nonempty γ
  have hδ : 0 < δ := thresholdMargin_pos hθ hθ_lt
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hγmin : 0 < γmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hγ j
  have hlim1 : Tendsto (fun lam : ℝ ↦ recoveryConst κ γ φ * Real.exp (-(lam * (δ / 2))))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_zero hδ2).const_mul (recoveryConst κ γ φ)
  have hlim2 : Tendsto
      (fun lam : ℝ ↦ (recoveryConst κ γ φ / 2) * lam * Real.exp (-(lam * (δ / 2))))
      atTop (𝓝 0) := by
    have h := (tendsto_mul_exp_neg_mul_zero hδ2).const_mul (recoveryConst κ γ φ / 2)
    simpa [mul_assoc] using h
  have hlim3 : Tendsto
      (fun lam : ℝ ↦ perturbationConst κ φ * lam * Real.exp (-(lam * (δ / 2))))
      atTop (𝓝 0) := by
    have h := (tendsto_mul_exp_neg_mul_zero hδ2).const_mul (perturbationConst κ φ)
    simpa [mul_assoc] using h
  have hev1 : ∀ᶠ lam in atTop,
      recoveryConst κ γ φ * Real.exp (-(lam * (δ / 2))) < δ / 6 :=
    hlim1.eventually (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ lam in atTop,
      (recoveryConst κ γ φ / 2) * lam * Real.exp (-(lam * (δ / 2))) < 1 / 2 :=
    hlim2.eventually (Iio_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ lam in atTop,
      perturbationConst κ φ * lam * Real.exp (-(lam * (δ / 2))) < γmin :=
    hlim3.eventually (Iio_mem_nhds hγmin)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  set lam₀ : ℝ := max L 1
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (by norm_num) (le_max_right L 1)
  have hex : ∀ lam : ℝ, lam₀ ≤ lam →
      ∃ xStar ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2),
        booleanSystemField κ γ θ (fun _ ↦ lam) φ xStar = 0 ∧
        (∀ y ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2),
          booleanSystemField κ γ θ (fun _ ↦ lam) φ y = 0 → y = xStar) ∧
        ‖xStar - boolVertex κ γ b‖ ≤ recoveryConst κ γ φ * Real.exp (-(lam * (δ / 2))) := by
    intro lam hlam
    have hlamL : L ≤ lam := le_trans (le_max_left L 1) hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam
    obtain ⟨h1, h2, _⟩ := hL lam hlamL
    have hself : (recoveryConst κ γ φ / 2) * Real.exp (-(lam * (δ / 2))) ≤ δ / 2 := by
      have hC0 := recoveryConst_nonneg hκ hγ φ
      have he0 : 0 ≤ Real.exp (-(lam * (δ / 2))) := le_of_lt (Real.exp_pos _)
      nlinarith
    exact exists_unique_equilibrium_on_ball hκ hγ hθ hθ_lt hb hlam_pos hself (le_of_lt h2)
  let xStar : ℝ → (Fin N → ℝ) := fun lam ↦
    if h : lam₀ ≤ lam then (hex lam h).choose else boolVertex κ γ b
  have hxStar_spec : ∀ lam ≥ lam₀,
      xStar lam ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2) ∧
      booleanSystemField κ γ θ (fun _ ↦ lam) φ (xStar lam) = 0 ∧
      (∀ y ∈ Metric.closedBall (boolVertex κ γ b) (δ / 2),
        booleanSystemField κ γ θ (fun _ ↦ lam) φ y = 0 → y = xStar lam) ∧
      ‖xStar lam - boolVertex κ γ b‖ ≤
        recoveryConst κ γ φ * Real.exp (-(lam * (δ / 2))) := by
    intro lam hlam
    have hdef : xStar lam = (hex lam hlam).choose := by
      dsimp only [xStar]
      split_ifs with h
      · rfl
      · exact absurd hlam h
    rw [hdef]
    exact (hex lam hlam).choose_spec
  have htend : Tendsto xStar atTop (𝓝 (boolVertex κ γ b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
      (Filter.Eventually.of_forall fun lam ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop lam₀] with lam hlam
    exact (hxStar_spec lam hlam).2.2.2
  refine ⟨lam₀, xStar, hlam₀_pos, fun lam hlam ↦ ?_, htend,
    fun i ↦ ((continuous_apply i).tendsto (boolVertex κ γ b)).comp htend⟩
  have hlamL : L ≤ lam := le_trans (le_max_left L 1) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam
  obtain ⟨h1, _, h3⟩ := hL lam hlamL
  obtain ⟨hmem, heq, huniq, hnorm⟩ := hxStar_spec lam hlam
  refine ⟨hmem, heq, huniq, hnorm,
    fun i ↦ sum_abs_booleanSystemPerturbation_le hκ hθ hθ_lt b hlam_pos hmem i,
    by linarith,
    fun μ hμ ↦ (eigenvalue_re_le_of_mem_closedBall_boolVertex hκ hθ hθ_lt b hlam_pos hmem hμ).2,
    ?_⟩
  intro x₀ x hx hx₀
  have hsub : Metric.closedBall (xStar lam) (δ / 3) ⊆
      Metric.closedBall (boolVertex κ γ b) (δ / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - boolVertex κ γ b‖
        = ‖(y - xStar lam) + (xStar lam - boolVertex κ γ b)‖ := by abel_nf
      _ ≤ ‖y - xStar lam‖ + ‖xStar lam - boolVertex κ γ b‖ := norm_add_le _ _
      _ ≤ δ / 3 + δ / 6 := by linarith
      _ = δ / 2 := by ring
  exact booleanSystem_local_exp_stability hκ hθ hθ_lt b hlam_pos (by linarith)
    hmem heq hsub (by linarith) hx hx₀

/-- Distinct Boolean fixed points lift to distinct equilibria for all sufficiently large `λ`
(Section 4.3, remark following Theorem 4.3). -/
theorem distinct_equilibria_of_ne_boolFixedPoint {N : ℕ} [NeZero N]
    {κ γ θ : Fin N → ℝ} {φ : Fin N → PropositionalLogic.PropFormula (Fin N)}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j)
    {b₁ b₂ : Fin N → Bool} (hb₁ : ∀ i, PropositionalLogic.eval b₁ (φ i) = b₁ i)
    (hb₂ : ∀ i, PropositionalLogic.eval b₂ (φ i) = b₂ i) (hne : b₁ ≠ b₂) :
    ∃ (lam₀ : ℝ) (x₁ x₂ : ℝ → (Fin N → ℝ)),
      0 < lam₀ ∧
      (∀ lam ≥ lam₀,
        booleanSystemField κ γ θ (fun _ ↦ lam) φ (x₁ lam) = 0 ∧
        booleanSystemField κ γ θ (fun _ ↦ lam) φ (x₂ lam) = 0 ∧
        x₁ lam ≠ x₂ lam) ∧
      Tendsto x₁ atTop (𝓝 (boolVertex κ γ b₁)) ∧
      Tendsto x₂ atTop (𝓝 (boolVertex κ γ b₂)) := by
  obtain ⟨lam₁, x₁, hlam₁, hspec₁, htend₁, _⟩ := theorem_boolean_recovery hκ hγ hθ hθ_lt hb₁
  obtain ⟨lam₂, x₂, hlam₂, hspec₂, htend₂, _⟩ := theorem_boolean_recovery hκ hγ hθ hθ_lt hb₂
  refine ⟨max lam₁ lam₂, x₁, x₂, lt_of_lt_of_le hlam₁ (le_max_left _ _), fun lam hlam ↦ ?_,
    htend₁, htend₂⟩
  have h1 := hspec₁ lam (le_trans (le_max_left _ _) hlam)
  have h2 := hspec₂ lam (le_trans (le_max_right _ _) hlam)
  refine ⟨h1.2.1, h2.2.1, ?_⟩
  intro heq
  have hdisj := disjoint_closedBall_boolVertex hθ hθ_lt hne
  exact Set.disjoint_left.mp hdisj h1.1 (heq ▸ h2.1)

/-! ### Section 6: Toggle Switch Application (Section 3.2) -/

/-- Two-gene Boolean toggle switch regulatory rules: `φ₀ = ¬x₁`, `φ₁ = ¬x₀`. -/
def toggleBoolRules : Fin 2 → PropositionalLogic.PropFormula (Fin 2) :=
  ![.neg (.var 1), .neg (.var 0)]

theorem toggleBoolRules_def :
    toggleBoolRules = ![.neg (.var 1), .neg (.var 0)] := by rfl

@[simp] theorem toggleBoolRules_zero : toggleBoolRules 0 = .neg (.var 1) := by rfl

@[simp] theorem toggleBoolRules_one : toggleBoolRules 1 = .neg (.var 0) := by rfl

/-- The Boolean toggle switch has exactly two fixed points: `(true, false)` and `(false, true)`. -/
theorem toggleBoolRules_fixedPoint_iff (b : Fin 2 → Bool) :
    (∀ i : Fin 2, PropositionalLogic.eval b (toggleBoolRules i) = b i) ↔
      b = ![true, false] ∨ b = ![false, true] := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [toggleBoolRules_zero, toggleBoolRules_one, PropositionalLogic.eval_neg,
      PropositionalLogic.eval_var] at h0 h1
    cases hb0 : b 0 <;> cases hb1 : b 1
    · rw [hb0, hb1] at h0; exact Bool.noConfusion h0
    · right; ext i; fin_cases i <;> simp [hb0, hb1]
    · left; ext i; fin_cases i <;> simp [hb0, hb1]
    · rw [hb0, hb1] at h0; exact Bool.noConfusion h0
  · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;> rfl

/-- Toggle switch specialization of Theorem 4.3 (Section 3.2): whenever `0 < θ_i < κ_i / γ_i`,
both Boolean steady states `(1, 0)` and `(0, 1)` lift to distinct, locally exponentially stable
equilibria converging to `(κ₀ / γ₀, 0)` and `(0, κ₁ / γ₁)` as `λ → ∞`. -/
theorem toggle_boolean_recovery {κ γ θ : Fin 2 → ℝ}
    (hκ : ∀ j, 0 < κ j) (hγ : ∀ j, 0 < γ j)
    (hθ : ∀ j, 0 < θ j) (hθ_lt : ∀ j, θ j < κ j / γ j) :
    ∃ (lam₀ : ℝ) (x₁ x₂ : ℝ → (Fin 2 → ℝ)),
      0 < lam₀ ∧
      (∀ lam ≥ lam₀,
        let δ := thresholdMargin κ γ θ
        let γmin := Finset.univ.inf' Finset.univ_nonempty γ
        let M := perturbationConst κ toggleBoolRules * lam * Real.exp (-(lam * (δ / 2)))
        booleanSystemField κ γ θ (fun _ ↦ lam) toggleBoolRules (x₁ lam) = 0 ∧
        booleanSystemField κ γ θ (fun _ ↦ lam) toggleBoolRules (x₂ lam) = 0 ∧
        x₁ lam ≠ x₂ lam ∧
        -γmin + M < 0 ∧
        (∀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin'
              ((booleanSystemJacobian κ γ θ toggleBoolRules lam (x₁ lam)).map Complex.ofReal))
            μ →
          μ.re ≤ -γmin + M) ∧
        (∀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin'
              ((booleanSystemJacobian κ γ θ toggleBoolRules lam (x₂ lam)).map Complex.ofReal))
            μ →
          μ.re ≤ -γmin + M) ∧
        (∀ (x₀ : Fin 2 → ℝ) (x : ℝ → (Fin 2 → ℝ)),
          ODE.IsGlobalODESolutionIci
            (fun _ ↦ booleanSystemField κ γ θ (fun _ ↦ lam) toggleBoolRules) x₀ x →
          x₀ ∈ Metric.closedBall (x₁ lam) (δ / 4) →
          ∀ t ≥ 0, ‖x t - x₁ lam‖ ≤ ‖x₀ - x₁ lam‖ * Real.exp (-((γmin - M) * t))) ∧
        (∀ (x₀ : Fin 2 → ℝ) (x : ℝ → (Fin 2 → ℝ)),
          ODE.IsGlobalODESolutionIci
            (fun _ ↦ booleanSystemField κ γ θ (fun _ ↦ lam) toggleBoolRules) x₀ x →
          x₀ ∈ Metric.closedBall (x₂ lam) (δ / 4) →
          ∀ t ≥ 0, ‖x t - x₂ lam‖ ≤ ‖x₀ - x₂ lam‖ * Real.exp (-((γmin - M) * t)))) ∧
      Tendsto x₁ atTop (𝓝 ![κ 0 / γ 0, 0]) ∧
      Tendsto x₂ atTop (𝓝 ![0, κ 1 / γ 1]) := by
  have hb₁ : ∀ i : Fin 2, PropositionalLogic.eval ![true, false] (toggleBoolRules i) =
      (![true, false] : Fin 2 → Bool) i :=
    (toggleBoolRules_fixedPoint_iff ![true, false]).mpr (Or.inl rfl)
  have hb₂ : ∀ i : Fin 2, PropositionalLogic.eval ![false, true] (toggleBoolRules i) =
      (![false, true] : Fin 2 → Bool) i :=
    (toggleBoolRules_fixedPoint_iff ![false, true]).mpr (Or.inr rfl)
  have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h
    have h0 := congr_fun h 0
    exact Bool.noConfusion h0
  obtain ⟨lam₁, x₁, hlam₁, hspec₁, htend₁, _⟩ := theorem_boolean_recovery hκ hγ hθ hθ_lt hb₁
  obtain ⟨lam₂, x₂, hlam₂, hspec₂, htend₂, _⟩ := theorem_boolean_recovery hκ hγ hθ hθ_lt hb₂
  have hv₁ : boolVertex κ γ ![true, false] = ![κ 0 / γ 0, 0] := by
    ext i; fin_cases i <;> simp [boolVertex_apply]
  have hv₂ : boolVertex κ γ ![false, true] = ![0, κ 1 / γ 1] := by
    ext i; fin_cases i <;> simp [boolVertex_apply]
  rw [hv₁] at htend₁
  rw [hv₂] at htend₂
  refine ⟨max lam₁ lam₂, x₁, x₂, lt_of_lt_of_le hlam₁ (le_max_left _ _), fun lam hlam ↦ ?_,
    htend₁, htend₂⟩
  have h1 := hspec₁ lam (le_trans (le_max_left _ _) hlam)
  have h2 := hspec₂ lam (le_trans (le_max_right _ _) hlam)
  have hxne : x₁ lam ≠ x₂ lam := by
    intro heq
    exact Set.disjoint_left.mp (disjoint_closedBall_boolVertex hθ hθ_lt hne) h1.1 (heq ▸ h2.1)
  exact ⟨h1.2.1, h2.2.1, hxne, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2606_11028
