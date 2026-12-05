/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.Operators

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Local Wave Equation Solutions and Failure of Zero Extension

This module formalizes Section 2 (`sec:shortcomings`) of `arXiv:2607.08433`:

1. For `\lambda \in (\overline{k}_1, \overline{k}_2)` and wave speed
   `c = \sqrt{(\lambda - \overline{k}_1)/(\overline{k}_2 - \lambda)} > 0`, the standing wave modes
   `\phi_n(x, y) = \sin(n\pi l^{-1}(x - x_0)) \sin(n\pi c l^{-1}(y - y_0))` (`n \ge 1`) solve the
   hyperbolic wave equation `\phi_{yy} = c^2 \phi_{xx}` with homogeneous Dirichlet boundary
   conditions on `\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c) \subset S`, providing an
   infinite family of orthogonal local generalized eigenfunctions.
2. Extending `\phi_1` by zero outside `\Sigma_l` yields a function `v \in H^1_0(\Omega)` whose
   weak residual against `\psi \in C^\infty_c(\Omega)` equals the non-vanishing boundary flux
   `\int_{\partial\Sigma_l} ((K - \lambda I)\nabla\phi_1 \cdot \mathbf{n})\,\psi\,ds`, proving
   that zero-extended local eigenfunctions do not solve the global weak eigenvalue problem on
   `\Omega`.

## Main declarations

* `Papers.arxiv_2607_08433.waveSpeed`: the characteristic wave speed
  `c = \sqrt{(\lambda - \overline{k}_1)/(\overline{k}_2 - \lambda)}`.
* `Papers.arxiv_2607_08433.localRect`: the aspect-ratio-matched open rectangle
  `\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c)`.
* `Papers.arxiv_2607_08433.localWaveMode`: the local Dirichlet wave eigenmode `\phi_n`.
* `Papers.arxiv_2607_08433.localWaveMode_pde`: classical wave equation
  `(\overline{k}_1 - \lambda)\partial_{xx}\phi_n + (\overline{k}_2 - \lambda)\partial_{yy}\phi_n`
  `= 0`.
* `Papers.arxiv_2607_08433.localWaveMode_is_nonzero_and_weak_local`: `\phi_n` (`n \ge 1`) is a
  nonzero weak solution of the restricted generalized eigenvalue problem on `\Sigma_l`.
* `Papers.arxiv_2607_08433.exists_testFunction_localWaveMode_flux_ne_zero`: explicit
  boundary-flux disproof showing the zero extension of `\phi_1` fails the global weak
  eigenvalue equation `\eqref{eq:weak_eigen}`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Section 2 (`sec:shortcomings`), Equations `\eqref{eq:constant_c}`, `\eqref{eq:local-eigproblem}`,
  `\eqref{B5.1}`, `\eqref{eq:weak_eigen}`, and the boundary integral identity on lines 183--196.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08433

open MeasureTheory TopologicalSpace

/-- Zero-extension of a function in `W^{1,2}_0(U)` to `W^{1,2}_0(\Omega)` for open subsets
`U \le \Omega`. -/
def zeroExtH10 {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (u : TauCeti.W1p0 volume U 2) : TauCeti.W1p0 volume Ω 2 :=
  TauCeti.W1p0.extendByZeroL hsub u

end Papers.arxiv_2607_08433

end

end

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Real Topology

/-- The characteristic wave speed `c = \sqrt{(\lambda - k_1)/(k_2 - \lambda)}` for
`\lambda \in (k_1, k_2)`. -/
def waveSpeed (k₁ k₂ lam : ℝ) : ℝ :=
  Real.sqrt ((lam - k₁) / (k₂ - lam))

theorem waveSpeed_def (k₁ k₂ lam : ℝ) :
    waveSpeed k₁ k₂ lam = Real.sqrt ((lam - k₁) / (k₂ - lam)) := rfl

/-- For `k_1 < \lambda < k_2`, the wave speed `c` is strictly positive. -/
theorem waveSpeed_pos {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) :
    0 < waveSpeed k₁ k₂ lam :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))

/-- Squaring `waveSpeed k₁ k₂ lam` recovers `(\lambda - k_1)/(k_2 - \lambda)`. -/
theorem waveSpeed_sq {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) :
    waveSpeed k₁ k₂ lam ^ 2 = (lam - k₁) / (k₂ - lam) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le))

/-- Algebraic identity `(k_1 - \lambda) + c^2 (k_2 - \lambda) = 0`. -/
theorem sub_add_waveSpeed_sq_mul_sub {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) :
    (k₁ - lam) + waveSpeed k₁ k₂ lam ^ 2 * (k₂ - lam) = 0 := by
  rw [waveSpeed_sq h₁ h₂, div_mul_cancel₀ _ (sub_ne_zero.mpr h₂.ne')]
  ring

/-- The open rectangle `\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c)` in `\mathbb{R}^2`. -/
def localRect (x₀ y₀ l c : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 ∈ Ioo x₀ (x₀ + l) ∧ p 1 ∈ Ioo y₀ (y₀ + l / c)}
  is_open' := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

@[simp]
theorem mem_localRect_iff {x₀ y₀ l c : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ localRect x₀ y₀ l c ↔ p 0 ∈ Ioo x₀ (x₀ + l) ∧ p 1 ∈ Ioo y₀ (y₀ + l / c) :=
  Iff.rfl

/-- `localRect x₀ y₀ l c` is a bounded subset of `\mathbb{R}^2`. -/
theorem isBounded_localRect (x₀ y₀ l c : ℝ) :
    IsBounded (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall 0 (|x₀| + |l| + |y₀| + |l / c| + 1) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp0 : |p 0| ≤ |x₀| + |l| := by
      rcases hp.1 with ⟨h1, h2⟩
      rw [abs_le]
      constructor <;> linarith [neg_abs_le x₀, le_abs_self x₀, neg_abs_le l, le_abs_self l]
    have hp1 : |p 1| ≤ |y₀| + |l / c| := by
      rcases hp.2 with ⟨h1, h2⟩
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le y₀, le_abs_self y₀, neg_abs_le (l / c), le_abs_self (l / c)]
    have hnorm : ‖p‖ ≤ |p 0| + |p 1| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have hsq : |p 0| ^ 2 + |p 1| ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
      calc Real.sqrt (|p 0| ^ 2 + |p 1| ^ 2)
          ≤ Real.sqrt ((|p 0| + |p 1|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |p 0| + |p 1| := Real.sqrt_sq (by positivity)
    linarith
  exact Metric.isBounded_closedBall.subset hsub

/-- The closure of `localRect x₀ y₀ l c` lies inside the closed rectangle
`[x_0, x_0 + l] \times [y_0, y_0 + l/c]`. -/
theorem closure_localRect_subset (x₀ y₀ l c : ℝ) :
    closure (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p | p 0 ∈ Icc x₀ (x₀ + l) ∧ p 1 ∈ Icc y₀ (y₀ + l / c)} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc x₀ (x₀ + l) ∧ p 1 ∈ Icc y₀ (y₀ + l / c)} := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  refine hclosed.closure_subset_iff.mpr fun p hp ↦ ?_
  exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- Every point on the frontier of `localRect x₀ y₀ l c` lies on one of the four boundary
segments. -/
theorem frontier_localRect_subset (x₀ y₀ l c : ℝ) :
    frontier (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p | p 0 = x₀ ∨ p 0 = x₀ + l ∨ p 1 = y₀ ∨ p 1 = y₀ + l / c} := by
  intro p hp
  have hcl := closure_localRect_subset x₀ y₀ l c hp.1
  have hnot : ¬ (p 0 ∈ Ioo x₀ (x₀ + l) ∧ p 1 ∈ Ioo y₀ (y₀ + l / c)) := by
    simpa [(localRect x₀ y₀ l c).isOpen.interior_eq] using hp.2
  rcases hcl with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  by_cases hx_left : p 0 = x₀
  · exact Or.inl hx_left
  · by_cases hx_right : p 0 = x₀ + l
    · exact Or.inr (Or.inl hx_right)
    · by_cases hy_bot : p 1 = y₀
      · exact Or.inr (Or.inr (Or.inl hy_bot))
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_contra hy_top
        exact hnot ⟨⟨lt_of_le_of_ne hx1 (Ne.symm hx_left), lt_of_le_of_ne hx2 hx_right⟩,
          ⟨lt_of_le_of_ne hy1 (Ne.symm hy_bot), lt_of_le_of_ne hy2 hy_top⟩⟩

/-- The `n`-th local wave eigenmode
`\phi_n(x, y) = \sin(n\pi l^{-1}(x - x_0)) \sin(n\pi c l^{-1}(y - y_0))` on `\Sigma_l`. -/
def localWaveMode (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (n * π * (p 0 - x₀) / l) * Real.sin (n * π * c * (p 1 - y₀) / l)

theorem localWaveMode_def (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    localWaveMode x₀ y₀ l c n p =
      Real.sin (n * π * (p 0 - x₀) / l) * Real.sin (n * π * c * (p 1 - y₀) / l) := rfl

/-- Explicit `x`-partial derivative of `localWaveMode`. -/
def localWaveModeDx (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n * π / l) * Real.cos (n * π * (p 0 - x₀) / l) * Real.sin (n * π * c * (p 1 - y₀) / l)

theorem localWaveModeDx_def (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    localWaveModeDx x₀ y₀ l c n p =
      (n * π / l) * Real.cos (n * π * (p 0 - x₀) / l) *
        Real.sin (n * π * c * (p 1 - y₀) / l) := rfl

/-- Explicit `y`-partial derivative of `localWaveMode`. -/
def localWaveModeDy (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n * π * c / l) * Real.sin (n * π * (p 0 - x₀) / l) * Real.cos (n * π * c * (p 1 - y₀) / l)

theorem localWaveModeDy_def (x₀ y₀ l c : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    localWaveModeDy x₀ y₀ l c n p =
      (n * π * c / l) * Real.sin (n * π * (p 0 - x₀) / l) *
        Real.cos (n * π * c * (p 1 - y₀) / l) := rfl

/-- `localWaveMode` is smooth (`C^\infty`) on all of `\mathbb{R}^2`. -/
theorem contDiff_localWaveMode (x₀ y₀ l c : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (localWaveMode x₀ y₀ l c n) := by
  unfold localWaveMode
  have h0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  fun_prop

/-- `localWaveMode` vanishes identically on the boundary `\partial\Sigma_l`. -/
theorem localWaveMode_eq_zero_of_mem_frontier {x₀ y₀ l c : ℝ} (hl : l ≠ 0) (hc : c ≠ 0)
    (n : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))) :
    localWaveMode x₀ y₀ l c n p = 0 := by
  rcases frontier_localRect_subset x₀ y₀ l c hp with h | h | h | h
  · simp [localWaveMode, h]
  · simp [localWaveMode, h, mul_div_cancel_right₀ _ hl, Real.sin_nat_mul_pi]
  · simp [localWaveMode, h]
  · have harg : (n : ℝ) * π * c * (y₀ + l / c - y₀) / l = n * π := by
      have : y₀ + l / c - y₀ = l / c := by ring
      rw [this]
      field_simp
    unfold localWaveMode
    rw [h, harg, Real.sin_nat_mul_pi, mul_zero]

/-- `localWaveMode` satisfies the classical wave equation `\partial_{yy}\phi = c^2\partial_{xx}\phi`
pointwise on `\mathbb{R}^2`. -/
theorem localWaveMode_pde {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    (x₀ y₀ l : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    let c := waveSpeed k₁ k₂ lam
    let φxx := -((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n p
    let φyy := -((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n p
    (k₁ - lam) * φxx + (k₂ - lam) * φyy = 0 := by
  intro c φxx φyy
  have hc2 := sub_add_waveSpeed_sq_mul_sub h₁ h₂
  have hfactor : (k₁ - lam) * φxx + (k₂ - lam) * φyy =
      -((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n p *
        ((k₁ - lam) + c ^ 2 * (k₂ - lam)) := by
    dsimp only [φxx, φyy]
    ring
  rw [hfactor, hc2, mul_zero]

private lemma continuous_toLp_finTwo :
    Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous

private lemma continuous_pair_toLp (y : ℝ) :
    Continuous fun x : ℝ ↦ (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) := by
  have hpi : Continuous fun x : ℝ ↦ (![x, y] : Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  exact continuous_toLp_finTwo.comp hpi

private lemma continuous_pair_toLp' (x : ℝ) :
    Continuous fun y : ℝ ↦ (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) := by
  have hpi : Continuous fun y : ℝ ↦ (![x, y] : Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  exact continuous_toLp_finTwo.comp hpi

private lemma continuous_prod_toLp :
    Continuous fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
  have hpi : Continuous fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  exact continuous_toLp_finTwo.comp hpi

/-- One-dimensional `x`-derivative of `localWaveMode` at fixed `y`. -/
theorem hasDerivAt_localWaveMode_x (x₀ y₀ l c : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t ↦ localWaveMode x₀ y₀ l c n !₂[t, y])
      (localWaveModeDx x₀ y₀ l c n !₂[x, y]) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * (t - x₀) / l) ((n : ℝ) * π / l) x := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_id x).sub_const x₀).const_mul ((n : ℝ) * π)).div_const l
  convert (hd.sin.mul_const (Real.sin (n * π * c * (y - y₀) / l))) using 1
  · ext t
    unfold localWaveMode
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · unfold localWaveModeDx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- One-dimensional `y`-derivative of `localWaveMode` at fixed `x`. -/
theorem hasDerivAt_localWaveMode_y (x₀ y₀ l c : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun s ↦ localWaveMode x₀ y₀ l c n !₂[x, s])
      (localWaveModeDy x₀ y₀ l c n !₂[x, y]) y := by
  have hd : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * π * c * (s - y₀) / l) ((n : ℝ) * π * c / l) y := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_id y).sub_const y₀).const_mul ((n : ℝ) * π * c)).div_const l
  convert (hd.sin.const_mul (Real.sin (n * π * (x - x₀) / l))) using 1
  · ext s
    unfold localWaveMode
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · unfold localWaveModeDy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Second `x`-derivative of `localWaveMode`. -/
theorem hasDerivAt_localWaveModeDx_x (x₀ y₀ l c : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t ↦ localWaveModeDx x₀ y₀ l c n !₂[t, y])
      (-((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * (t - x₀) / l) ((n : ℝ) * π / l) x := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_id x).sub_const x₀).const_mul ((n : ℝ) * π)).div_const l
  convert ((hd.cos.const_mul ((n : ℝ) * π / l)).mul_const
    (Real.sin (n * π * c * (y - y₀) / l))) using 1
  · ext t
    unfold localWaveModeDx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · unfold localWaveMode
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Second `y`-derivative of `localWaveMode`. -/
theorem hasDerivAt_localWaveModeDy_y (x₀ y₀ l c : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun s ↦ localWaveModeDy x₀ y₀ l c n !₂[x, s])
      (-((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) y := by
  have hd : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * π * c * (s - y₀) / l) ((n : ℝ) * π * c / l) y := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_id y).sub_const y₀).const_mul ((n : ℝ) * π * c)).div_const l
  convert ((hd.cos.const_mul ((n : ℝ) * π * c / l)).const_mul
    (Real.sin (n * π * (x - x₀) / l))) using 1
  · ext s
    unfold localWaveModeDy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · unfold localWaveMode
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The zero extension of `localWaveMode` outside `\Sigma_l` to all of `\mathbb{R}^2`. -/
def zeroExtLocalWaveMode (x₀ y₀ l c : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))).indicator (localWaveMode x₀ y₀ l c n)

/-- On `\Sigma_l`, `localWaveMode` represents an element of `W^{1,2}_0(\Sigma_l)` whose weak
gradient has components `(localWaveModeDx, localWaveModeDy)`. -/
theorem exists_localWaveMode_mem_w1p0 {x₀ y₀ l c : ℝ} (hl : 0 < l) (hc : 0 < c) (n : ℕ) :
    ∃ u : TauCeti.W1p0 volume (localRect x₀ y₀ l c) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2)
          =ᵐ[volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))]
        localWaveMode x₀ y₀ l c n ∧
      (∀ᵐ p ∂volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.gradient (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2) p 0 =
          localWaveModeDx x₀ y₀ l c n p ∧
        TauCeti.W1p.gradient (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2) p 1 =
          localWaveModeDy x₀ y₀ l c n p) := by
  let rectL := localRect x₀ y₀ l c
  have hcompact : IsCompact (closure (rectL : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isBounded_localRect x₀ y₀ l c).isCompact_closure
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := rectL) (p := 2) isOpen_univ
      ((contDiff_localWaveMode x₀ y₀ l c n).of_le le_top).contDiffOn
      hcompact subset_closure (subset_univ _)
  have hmem0 : U ∈ TauCeti.w1p0Submodule volume rectL 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
      (isBounded_localRect x₀ y₀ l c)
      (contDiff_localWaveMode x₀ y₀ l c n).continuous.continuousOn
      (fun p hp ↦ localWaveMode_eq_zero_of_mem_frontier hl.ne' hc.ne' n hp)
      hU_val
  refine ⟨⟨U, hmem0⟩, hU_val, ?_⟩
  filter_upwards [hU_grad] with p hp
  have hgrad_pt : gradient (localWaveMode x₀ y₀ l c n) p =
      !₂[localWaveModeDx x₀ y₀ l c n p, localWaveModeDy x₀ y₀ l c n p] := by
    have hfderiv : HasFDerivAt (localWaveMode x₀ y₀ l c n)
        (localWaveModeDx x₀ y₀ l c n p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          localWaveModeDy x₀ y₀ l c n p • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
      have h0 : HasDerivAt (fun t ↦ localWaveMode x₀ y₀ l c n !₂[t, p 1])
          (localWaveModeDx x₀ y₀ l c n !₂[p 0, p 1]) (p 0) :=
        hasDerivAt_localWaveMode_x x₀ y₀ l c n (p 0) (p 1)
      have h1 : HasDerivAt (fun s ↦ localWaveMode x₀ y₀ l c n !₂[p 0, s])
          (localWaveModeDy x₀ y₀ l c n !₂[p 0, p 1]) (p 1) :=
        hasDerivAt_localWaveMode_y x₀ y₀ l c n (p 0) (p 1)
      have hp_eq : !₂[p 0, p 1] = p := by
        ext i
        fin_cases i <;> rfl
      rw [hp_eq] at h0 h1
      obtain ⟨L, hL⟩ :=
        (contDiff_localWaveMode x₀ y₀ l c n).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0) p
      have hL0 : L (EuclideanSpace.single 0 1) = localWaveModeDx x₀ y₀ l c n p := by
        have hcomp : HasDerivAt (fun t : ℝ ↦ localWaveMode x₀ y₀ l c n (p + (t - p 0) •
            EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 0 1)) (p 0) := by
          have hline : HasDerivAt (fun t : ℝ ↦ p + (t - p 0) • EuclideanSpace.single (0 : Fin 2) 1)
              (EuclideanSpace.single 0 1) (p 0) := by
            simpa using (((hasDerivAt_id (p 0)).sub_const (p 0)).smul_const
              (EuclideanSpace.single (0 : Fin 2) 1)).const_add p
          have hL' : HasFDerivAt (localWaveMode x₀ y₀ l c n) L
              (p + (p 0 - p 0) • EuclideanSpace.single (0 : Fin 2) 1) := by
            simpa using hL
          exact hL'.comp_hasDerivAt (p 0) hline
        have hfun : (fun t : ℝ ↦ localWaveMode x₀ y₀ l c n
            (p + (t - p 0) • EuclideanSpace.single (0 : Fin 2) 1)) =
            (fun t : ℝ ↦ localWaveMode x₀ y₀ l c n !₂[t, p 1]) := by
          funext t
          congr 1
          ext i
          fin_cases i <;> simp [EuclideanSpace.single]
        rw [hfun] at hcomp
        exact hcomp.unique h0
      have hL1 : L (EuclideanSpace.single 1 1) = localWaveModeDy x₀ y₀ l c n p := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ localWaveMode x₀ y₀ l c n (p + (s - p 1) •
            EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 1 1)) (p 1) := by
          have hline : HasDerivAt (fun s : ℝ ↦ p + (s - p 1) • EuclideanSpace.single (1 : Fin 2) 1)
              (EuclideanSpace.single 1 1) (p 1) := by
            simpa using (((hasDerivAt_id (p 1)).sub_const (p 1)).smul_const
              (EuclideanSpace.single (1 : Fin 2) 1)).const_add p
          have hL' : HasFDerivAt (localWaveMode x₀ y₀ l c n) L
              (p + (p 1 - p 1) • EuclideanSpace.single (1 : Fin 2) 1) := by
            simpa using hL
          exact hL'.comp_hasDerivAt (p 1) hline
        have hfun : (fun s : ℝ ↦ localWaveMode x₀ y₀ l c n
            (p + (s - p 1) • EuclideanSpace.single (1 : Fin 2) 1)) =
            (fun s : ℝ ↦ localWaveMode x₀ y₀ l c n !₂[p 0, s]) := by
          funext s
          congr 1
          ext i
          fin_cases i <;> simp [EuclideanSpace.single]
        rw [hfun] at hcomp
        exact hcomp.unique h1
      have hLeq : L = localWaveModeDx x₀ y₀ l c n p • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          localWaveModeDy x₀ y₀ l c n p • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
        ext v
        have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
            v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
          ext i
          fin_cases i <;> simp [EuclideanSpace.single]
        conv_lhs => rw [hv]
        simp [map_add, map_smul, hL0, hL1, mul_comm]
      rwa [hLeq] at hL
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext v
    have hg : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient (localWaveMode x₀ y₀ l c n) p) =
        fderiv ℝ (localWaveMode x₀ y₀ l c n) p :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [hg, hfderiv.fderiv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [hp, hgrad_pt]
  simp

private lemma intervalIntegral_swap_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ x in a..b, ∫ y in c..d, f (x, y) = ∫ y in c..d, ∫ x in a..b, f (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry fun x y ↦ f (x, y))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_Icc (a := (a, c)) (b := (b, d))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1.le, h2.1.le⟩, ⟨h1.2, h2.2⟩⟩)
  exact MeasureTheory.integral_integral_swap hint

/-- Integration by parts on `\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c)` against any
`C^2` test function `\psi` produces the exact boundary flux along the bottom edge
`(x_0, x_0 + l) \times \{y_0\}` when `\psi` vanishes on the remaining three edges. -/
theorem localWaveMode_boundary_flux_bottom {k₁ k₂ lam x₀ y₀ l : ℝ}
    (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l) (n : ℕ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hψ_other : ∀ x y,
      (x = x₀ + l ∧ y ∈ Icc y₀ (y₀ + l / waveSpeed k₁ k₂ lam) → ψ !₂[x, y] = 0) ∧
      (x = x₀ ∧ y ∈ Icc y₀ (y₀ + l / waveSpeed k₁ k₂ lam) → ψ !₂[x, y] = 0) ∧
      (y = y₀ + l / waveSpeed k₁ k₂ lam ∧ x ∈ Icc x₀ (x₀ + l) → ψ !₂[x, y] = 0)) :
    let c := waveSpeed k₁ k₂ lam
    ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
      ((k₁ - lam) * localWaveModeDx x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) +
        (k₂ - lam) * localWaveModeDy x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) =
      -(k₂ - lam) * (n * π * c / l) *
        ∫ x in x₀..(x₀ + l), Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀] := by
  intro c
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hlc : y₀ < y₀ + l / c := lt_add_of_pos_right y₀ (div_pos hl hc)
  have hxl : x₀ < x₀ + l := lt_add_of_pos_right x₀ hl
  have hne0 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hx_ibp : ∀ y ∈ Icc y₀ (y₀ + l / c),
      ∫ x in x₀..(x₀ + l),
        localWaveModeDx x₀ y₀ l c n !₂[x, y] * fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) =
      -∫ x in x₀..(x₀ + l),
        (-((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) * ψ !₂[x, y] := by
    intro y hy
    have hu' : Continuous fun x : ℝ ↦
        -((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y] := by
      unfold localWaveMode; have := continuous_pair_toLp y; fun_prop
    have hv' : Continuous fun x : ℝ ↦ fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) :=
      (hψ.continuous_fderiv hne0 |>.clm_apply continuous_const).comp (continuous_pair_toLp y)
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x ↦ localWaveModeDx x₀ y₀ l c n !₂[x, y])
      (v := fun x ↦ ψ !₂[x, y])
      (u' := fun x ↦ -((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y])
      (v' := fun x ↦ fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1))
      (fun x _ ↦ hasDerivAt_localWaveModeDx_x x₀ y₀ l c n x y)
      (fun x _ ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ !₂[t, y])
            (EuclideanSpace.single (0 : Fin 2) 1) x := by
          have : (fun t : ℝ ↦ !₂[t, y]) =
              fun t ↦ !₂[x, y] + (t - x) • EuclideanSpace.single 0 1 := by
            funext t; ext i; fin_cases i <;> simp [EuclideanSpace.single]
          rw [this]
          simpa using (((hasDerivAt_id x).sub_const x).smul_const
            (EuclideanSpace.single (0 : Fin 2) 1)).const_add !₂[x, y]
        exact (hψ.differentiable hne0 !₂[x, y]).hasFDerivAt.comp_hasDerivAt x hline)
      (hu'.intervalIntegrable x₀ (x₀ + l))
      (hv'.intervalIntegrable x₀ (x₀ + l))
    rw [(hψ_other (x₀ + l) y).1 ⟨rfl, hy⟩, (hψ_other x₀ y).2.1 ⟨rfl, hy⟩] at h1
    linarith
  have hy_ibp : ∀ x ∈ Icc x₀ (x₀ + l),
      ∫ y in y₀..(y₀ + l / c),
        localWaveModeDy x₀ y₀ l c n !₂[x, y] * fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1) =
      -(n * π * c / l) * Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀] -
      ∫ y in y₀..(y₀ + l / c),
        (-((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) * ψ !₂[x, y] := by
    intro x hx
    have hu' : Continuous fun y : ℝ ↦
        -((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y] := by
      unfold localWaveMode; have := continuous_pair_toLp' x; fun_prop
    have hv' : Continuous fun y : ℝ ↦ fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1) :=
      (hψ.continuous_fderiv hne0 |>.clm_apply continuous_const).comp (continuous_pair_toLp' x)
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun y ↦ localWaveModeDy x₀ y₀ l c n !₂[x, y])
      (v := fun y ↦ ψ !₂[x, y])
      (u' := fun y ↦ -((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y])
      (v' := fun y ↦ fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1))
      (fun y _ ↦ hasDerivAt_localWaveModeDy_y x₀ y₀ l c n x y)
      (fun y _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ !₂[x, s])
            (EuclideanSpace.single (1 : Fin 2) 1) y := by
          have : (fun s : ℝ ↦ !₂[x, s]) =
              fun s ↦ !₂[x, y] + (s - y) • EuclideanSpace.single 1 1 := by
            funext s; ext i; fin_cases i <;> simp [EuclideanSpace.single]
          rw [this]
          simpa using (((hasDerivAt_id y).sub_const y).smul_const
            (EuclideanSpace.single (1 : Fin 2) 1)).const_add !₂[x, y]
        exact (hψ.differentiable hne0 !₂[x, y]).hasFDerivAt.comp_hasDerivAt y hline)
      (hu'.intervalIntegrable y₀ (y₀ + l / c))
      (hv'.intervalIntegrable y₀ (y₀ + l / c))
    rw [(hψ_other x (y₀ + l / c)).2.2 ⟨rfl, hx⟩] at h1
    have hbot_val : localWaveModeDy x₀ y₀ l c n !₂[x, y₀] =
        (n * π * c / l) * Real.sin (n * π * (x - x₀) / l) := by
      simp [localWaveModeDy]
    rw [hbot_val] at h1
    linarith
  have hcont_x : Continuous fun p : ℝ × ℝ ↦
      localWaveModeDx x₀ y₀ l c n !₂[p.1, p.2] *
        fderiv ℝ ψ !₂[p.1, p.2] (EuclideanSpace.single 0 1) := by
    unfold localWaveModeDx
    have hcoord := continuous_prod_toLp
    have hf : Continuous fun p : ℝ × ℝ ↦
        fderiv ℝ ψ !₂[p.1, p.2] (EuclideanSpace.single 0 1) :=
      ((hψ.continuous_fderiv hne0).clm_apply continuous_const).comp hcoord
    fun_prop
  have hcont_y : Continuous fun p : ℝ × ℝ ↦
      localWaveModeDy x₀ y₀ l c n !₂[p.1, p.2] *
        fderiv ℝ ψ !₂[p.1, p.2] (EuclideanSpace.single 1 1) := by
    unfold localWaveModeDy
    have hcoord := continuous_prod_toLp
    have hf : Continuous fun p : ℝ × ℝ ↦
        fderiv ℝ ψ !₂[p.1, p.2] (EuclideanSpace.single 1 1) :=
      ((hψ.continuous_fderiv hne0).clm_apply continuous_const).comp hcoord
    fun_prop
  have hcont_pde : Continuous fun p : ℝ × ℝ ↦
      localWaveMode x₀ y₀ l c n !₂[p.1, p.2] * ψ !₂[p.1, p.2] := by
    unfold localWaveMode
    have hcoord := continuous_prod_toLp
    have := hψ.continuous.comp hcoord
    fun_prop
  have hsplit :
      ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
        ((k₁ - lam) * localWaveModeDx x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) =
      (k₁ - lam) * (∫ y in y₀..(y₀ + l / c), ∫ x in x₀..(x₀ + l),
        localWaveModeDx x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1)) +
      (k₂ - lam) * (∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
        localWaveModeDy x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) := by
    have h1 : ∀ x : ℝ,
        ∫ y in y₀..(y₀ + l / c),
          ((k₁ - lam) * localWaveModeDx x₀ y₀ l c n !₂[x, y] *
              fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) +
            (k₂ - lam) * localWaveModeDy x₀ y₀ l c n !₂[x, y] *
              fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) =
        (k₁ - lam) * (∫ y in y₀..(y₀ + l / c),
          localWaveModeDx x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1)) +
        (k₂ - lam) * (∫ y in y₀..(y₀ + l / c),
          localWaveModeDy x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) := by
      intro x
      have hix : IntervalIntegrable (fun y ↦ (k₁ - lam) *
          (localWaveModeDx x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1))) volume y₀ (y₀ + l / c) :=
        (continuous_const.mul
          (hcont_x.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have hiy : IntervalIntegrable (fun y ↦ (k₂ - lam) *
          (localWaveModeDy x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1))) volume y₀ (y₀ + l / c) :=
        (continuous_const.mul
          (hcont_y.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have hrew : (fun y ↦ (k₁ - lam) * localWaveModeDx x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1) +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) =
          (fun y ↦ (k₁ - lam) * (localWaveModeDx x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1)) +
          (k₂ - lam) * (localWaveModeDy x₀ y₀ l c n !₂[x, y] *
            fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1))) := by
        funext y; ring
      rw [hrew, intervalIntegral.integral_add hix hiy,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [h1]
    have houter1 : IntervalIntegrable (fun x ↦ (k₁ - lam) * ∫ y in y₀..(y₀ + l / c),
        localWaveModeDx x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1)) volume x₀ (x₀ + l) :=
      (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_x y₀ (y₀ + l / c))).intervalIntegrable _ _
    have houter2 : IntervalIntegrable (fun x ↦ (k₂ - lam) * ∫ y in y₀..(y₀ + l / c),
        localWaveModeDy x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) volume x₀ (x₀ + l) :=
      (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_y y₀ (y₀ + l / c))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add houter1 houter2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_swap_of_continuous hxl.le hlc.le hcont_x]
  rw [hsplit]
  have hx_congr :
      (∫ y in y₀..(y₀ + l / c), ∫ x in x₀..(x₀ + l),
        localWaveModeDx x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 0 1)) =
      ((n : ℝ) * π / l) ^ 2 *
        ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
          localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y] := by
    have hcongr := intervalIntegral.integral_congr (a := y₀) (b := y₀ + l / c) (μ := volume)
      (fun y hy ↦ hx_ibp y (by rwa [uIcc_of_le hlc.le] at hy))
    rw [hcongr]
    have hinner : ∀ y,
        (-∫ x in x₀..(x₀ + l),
          (-((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) * ψ !₂[x, y]) =
        ((n : ℝ) * π / l) ^ 2 *
          ∫ x in x₀..(x₀ + l), localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y] := by
      intro y
      have hrew : (fun x ↦ (-((n : ℝ) * π / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) *
          ψ !₂[x, y]) =
          fun x ↦ (-((n : ℝ) * π / l) ^ 2) *
            (localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y]) := by
        funext x; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_swap_of_continuous hxl.le hlc.le hcont_pde]
  have hy_congr :
      (∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
        localWaveModeDy x₀ y₀ l c n !₂[x, y] *
          fderiv ℝ ψ !₂[x, y] (EuclideanSpace.single 1 1)) =
      -(n * π * c / l) *
        (∫ x in x₀..(x₀ + l), Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]) +
      ((n : ℝ) * π * c / l) ^ 2 *
        (∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
          localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y]) := by
    have hcongr := intervalIntegral.integral_congr (a := x₀) (b := x₀ + l) (μ := volume)
      (fun x hx ↦ hy_ibp x (by rwa [uIcc_of_le hxl.le] at hx))
    rw [hcongr]
    have hinner : ∀ x,
        (-(n * π * c / l) * Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀] -
          ∫ y in y₀..(y₀ + l / c),
            (-((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) * ψ !₂[x, y]) =
        (-(n * π * c / l)) * (Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]) +
        ((n : ℝ) * π * c / l) ^ 2 *
          ∫ y in y₀..(y₀ + l / c), localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y] := by
      intro x
      have hrew : (fun y ↦ (-((n : ℝ) * π * c / l) ^ 2 * localWaveMode x₀ y₀ l c n !₂[x, y]) *
          ψ !₂[x, y]) =
          fun y ↦ (-((n : ℝ) * π * c / l) ^ 2) *
            (localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y]) := by
        funext y; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
    simp_rw [hinner]
    have hi1 : IntervalIntegrable
        (fun x ↦ (-(n * π * c / l)) * (Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]))
        volume x₀ (x₀ + l) := by
      have hc0 : Continuous fun x ↦
          (-(n * π * c / l)) * (Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]) := by
        have := hψ.continuous.comp (continuous_pair_toLp y₀)
        fun_prop
      exact hc0.intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ ((n : ℝ) * π * c / l) ^ 2 *
          ∫ y in y₀..(y₀ + l / c), localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y])
        volume x₀ (x₀ + l) :=
      (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_pde y₀ (y₀ + l / c))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hx_congr, hy_congr]
  have hpde := sub_add_waveSpeed_sq_mul_sub h₁ h₂
  have halg :
      (k₁ - lam) * (((n : ℝ) * π / l) ^ 2 *
        ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
          localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y]) +
      (k₂ - lam) * (-(n * π * c / l) *
        (∫ x in x₀..(x₀ + l), Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]) +
        ((n : ℝ) * π * c / l) ^ 2 *
          (∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
            localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y])) =
      -(k₂ - lam) * (n * π * c / l) *
        (∫ x in x₀..(x₀ + l), Real.sin (n * π * (x - x₀) / l) * ψ !₂[x, y₀]) +
      ((n : ℝ) * π / l) ^ 2 *
        (∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
          localWaveMode x₀ y₀ l c n !₂[x, y] * ψ !₂[x, y]) *
        ((k₁ - lam) + c ^ 2 * (k₂ - lam)) := by
    dsimp only [c]
    ring
  rw [halg, hpde, mul_zero, add_zero]

/-- **Non-vanishing boundary flux for the zero-extended first local wave mode (`n = 1`)**:
for any `\lambda \in (k_1, k_2)`, `l > 0`, and open neighborhood `S` of the bottom midpoint
`(x_0 + l/2, y_0)`, there exists a smooth bump test function `\psi \in C^\infty_c(S)` for which
the boundary flux `\int_{\Sigma_l} (K - \lambda I)\nabla\phi_1 \cdot \nabla\psi` is strictly
negative, disproving the global weak eigenvalue identity `\eqref{eq:weak_eigen}` for the zero
extension of `\phi_1`. -/
theorem exists_testFunction_localWaveMode_flux_ne_zero {k₁ k₂ lam x₀ y₀ l : ℝ}
    (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l)
    {S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hmid : (!₂[x₀ + l / 2, y₀] : EuclideanSpace ℝ (Fin 2)) ∈
      (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    let c := waveSpeed k₁ k₂ lam
    ∃ ψ : 𝓓(S, ℝ),
      ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c),
        ((k₁ - lam) * localWaveModeDx x₀ y₀ l c 1 !₂[x, y] *
            fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y]
              (EuclideanSpace.single 0 1) +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l c 1 !₂[x, y] *
            fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y]
              (EuclideanSpace.single 1 1)) ≠ 0 := by
  intro c
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[x₀ + l / 2, y₀]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp S.isOpen p₀ hmid
  let R := min (min (l / 4) (l / (4 * c))) (δ / 2)
  have hR : 0 < R := by positivity
  let b : ContDiffBump p₀ := {
    rIn := R / 2
    rOut := R
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith
  }
  have hsupp : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hle : R < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact b.tsupport_eq.symm ▸ (Metric.closedBall_subset_ball hle).trans hball
  let ψ : 𝓓(S, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hsupp⟩
  refine ⟨ψ, ?_⟩
  have hb_zero : ∀ q : EuclideanSpace ℝ (Fin 2), R ≤ dist q p₀ → b q = 0 := by
    intro q hq
    by_contra hne
    have hmem : q ∈ Function.support b := hne
    rw [b.support_eq, Metric.mem_ball] at hmem
    linarith
  have hother : ∀ x y,
      (x = x₀ + l ∧ y ∈ Icc y₀ (y₀ + l / c) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) ∧
      (x = x₀ ∧ y ∈ Icc y₀ (y₀ + l / c) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) ∧
      (y = y₀ + l / c ∧ x ∈ Icc x₀ (x₀ + l) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) := by
    intro x y
    have hR1 : R ≤ l / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hR2 : R ≤ l / (4 * c) := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hx_eq, _⟩
      rw [hx_eq]
      refine hb_zero _ ?_
      have hd : l / 2 ≤ dist !₂[x₀ + l, y] p₀ := by
        calc l / 2 = dist (!₂[x₀ + l, y] (0 : Fin 2)) (p₀ 0) := by
              simp only [p₀, Real.dist_eq, Matrix.cons_val_zero]
              rw [show (x₀ + l) - (x₀ + l / 2) = l / 2 by ring, abs_of_pos (by linarith)]
          _ ≤ dist !₂[x₀ + l, y] p₀ := PiLp.dist_apply_le _ _ 0
      linarith
    · rintro ⟨hx_eq, _⟩
      rw [hx_eq]
      refine hb_zero _ ?_
      have hd : l / 2 ≤ dist !₂[x₀, y] p₀ := by
        calc l / 2 = dist (!₂[x₀, y] (0 : Fin 2)) (p₀ 0) := by
              simp only [p₀, Real.dist_eq, Matrix.cons_val_zero]
              rw [show x₀ - (x₀ + l / 2) = -(l / 2) by ring, abs_neg, abs_of_pos (by linarith)]
          _ ≤ dist !₂[x₀, y] p₀ := PiLp.dist_apply_le _ _ 0
      linarith
    · rintro ⟨hy_eq, _⟩
      rw [hy_eq]
      refine hb_zero _ ?_
      have hd : l / c ≤ dist !₂[x, y₀ + l / c] p₀ := by
        calc l / c = dist (!₂[x, y₀ + l / c] (1 : Fin 2)) (p₀ 1) := by
              simp only [p₀, Real.dist_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rw [add_sub_cancel_left, abs_of_pos (div_pos hl hc)]
          _ ≤ dist !₂[x, y₀ + l / c] p₀ := PiLp.dist_apply_le _ _ 1
      have hlc_ge : l / (4 * c) ≤ l / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        nlinarith
      linarith
  rw [localWaveMode_boundary_flux_bottom h₁ h₂ hl 1 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ψ.contDiff.of_le (by decide)) hother]
  have hpos_int : 0 < ∫ x in x₀..(x₀ + l),
      Real.sin ((1 : ℕ) * π * (x - x₀) / l) * (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y₀] := by
    have hxl : x₀ ≤ x₀ + l := by linarith
    have hcont_g : Continuous fun x : ℝ ↦
        Real.sin ((1 : ℕ) * π * (x - x₀) / l) * (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y₀] := by
      have := ψ.contDiff.continuous.comp (continuous_pair_toLp y₀)
      fun_prop
    rw [intervalIntegral.integral_of_le hxl]
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae ?_ hcont_g.integrableOn_Ioc).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_nonneg : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1.le
      have hsin : 0 ≤ Real.sin ((1 : ℕ) * π * (x - x₀) / l) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by positivity) hl.le) ?_
        rw [Nat.cast_one, one_mul, div_le_iff₀ hl]
        nlinarith [hx.2, Real.pi_pos]
      exact mul_nonneg hsin (b.nonneg' _)
    · have hR1 : R ≤ l / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hsub_supp : Ioo (x₀ + l / 2 - R / 2) (x₀ + l / 2 + R / 2) ⊆
          Function.support (fun x : ℝ ↦
            Real.sin ((1 : ℕ) * π * (x - x₀) / l) *
              (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y₀]) ∩ Ioc x₀ (x₀ + l) := by
        intro x hx
        have hx_lo : x₀ < x := by linarith [hx.1]
        have hx_hi : x < x₀ + l := by linarith [hx.2]
        have hx_sub : 0 < x - x₀ := sub_pos.mpr hx_lo
        have hsin_pos : 0 < Real.sin ((1 : ℕ) * π * (x - x₀) / l) := by
          refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hl) ?_
          rw [Nat.cast_one, one_mul, div_lt_iff₀ hl]
          nlinarith [Real.pi_pos]
        have hb_one : (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y₀] = 1 := by
          refine b.one_of_mem_closedBall ?_
          rw [Metric.mem_closedBall]
          have hdist : dist (!₂[x, y₀] : EuclideanSpace ℝ (Fin 2)) p₀ ≤ R / 2 := by
            have hdiff : !₂[x, y₀] - p₀ =
                (x - (x₀ + l / 2)) • EuclideanSpace.single (0 : Fin 2) 1 := by
              ext i; fin_cases i <;> simp [p₀, EuclideanSpace.single]
            rw [dist_eq_norm, hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one,
              Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hx.1, hx.2]
          exact hdist
        refine ⟨?_, ⟨hx_lo, hx_hi.le⟩⟩
        rw [Function.mem_support, hb_one, mul_one]
        exact hsin_pos.ne'
      have hvol_pos : 0 < volume (Ioo (x₀ + l / 2 - R / 2) (x₀ + l / 2 + R / 2)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      rw [Measure.restrict_apply' measurableSet_Ioc]
      exact lt_of_lt_of_le hvol_pos (measure_mono hsub_supp)
  have hk2_pos : 0 < k₂ - lam := sub_pos.mpr h₂
  have hpref : -(k₂ - lam) * ((1 : ℕ) * π * c / l) ≠ 0 := by
    have : 0 < (k₂ - lam) * ((1 : ℕ) * π * c / l) := by positivity
    linarith
  exact mul_ne_zero hpref hpos_int.ne'

private lemma localWaveMode_ne_zero_of_ae_eq {x₀ y₀ l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (u : TauCeti.W1p0 volume (localRect x₀ y₀ l c) 2)
    (hu_val : TauCeti.W1p.value (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2)
        =ᵐ[volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))]
      localWaveMode x₀ y₀ l c n) : u ≠ 0 := by
  intro hu0
  have hval0 : TauCeti.W1p.value (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2) = 0 := by
    rw [← TauCeti.W1p0.valueL_apply, hu0, map_zero]
  have hae0 : ∀ᵐ p ∂volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))),
      localWaveMode x₀ y₀ l c n p = 0 := by
    filter_upwards [hu_val, Lp.coeFn_zero ℝ 2
      (volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))))] with p h1 h2
    rw [← h1, hval0, h2]
    rfl
  have heqOn : EqOn (localWaveMode x₀ y₀ l c n) 0
      (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
    Measure.eqOn_open_of_ae_eq hae0 (localRect x₀ y₀ l c).isOpen
      (contDiff_localWaveMode x₀ y₀ l c n).continuous.continuousOn continuousOn_const
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[x₀ + l / (2 * n), y₀ + l / (2 * n * c)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp₀_mem : p₀ ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [SetLike.mem_coe, mem_localRect_iff, p₀, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨⟨by linarith [div_pos hl (by positivity : (0 : ℝ) < 2 * n)], ?_⟩,
      ⟨by linarith [div_pos hl (by positivity : (0 : ℝ) < 2 * n * c)], ?_⟩⟩
    · have : l / (2 * (n : ℝ)) < l := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · have : l / (2 * (n : ℝ) * c) < l / c := by
        rw [div_lt_div_iff₀ (by positivity) hc]
        have hlc_pos : 0 < l * c := mul_pos hl hc
        nlinarith
      linarith
  have hzero := heqOn hp₀_mem
  simp only [Pi.zero_apply, localWaveMode, p₀, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hzero
  have harg1 : (n : ℝ) * π * (x₀ + l / (2 * n) - x₀) / l = π / 2 := by
    have : x₀ + l / (2 * (n : ℝ)) - x₀ = l / (2 * n) := by ring
    rw [this]
    field_simp
  have harg2 : (n : ℝ) * π * c * (y₀ + l / (2 * n * c) - y₀) / l = π / 2 := by
    have : y₀ + l / (2 * (n : ℝ) * c) - y₀ = l / (2 * n * c) := by ring
    rw [this]
    field_simp
  rw [harg1, harg2, Real.sin_pi_div_two, mul_one] at hzero
  exact one_ne_zero hzero

/-- Fubini evaluation of a continuous function over a local rectangle
`\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c)` as an iterated interval integral. -/
theorem integral_localRect_eq_double_interval {x₀ y₀ l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (rectL : Opens (EuclideanSpace ℝ (Fin 2)))
    (hrect_eq : (rectL : Set (EuclideanSpace ℝ (Fin 2))) =
      (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))))
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    ∫ p in rectL, F p =
      ∫ x in x₀..(x₀ + l), ∫ y in y₀..(y₀ + l / c), F !₂[x, y] := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hemp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hset : (rectL : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm '' (Ioo x₀ (x₀ + l) ×ˢ Ioo y₀ (y₀ + l / c)) := by
    rw [hrect_eq]
    ext p
    simp only [SetLike.mem_coe, mem_localRect_iff, mem_image, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨e p, ⟨h0, h1⟩, e.symm_apply_apply p⟩
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩; exact ⟨h0, h1⟩
  rw [hset, ← hemp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding]
  have hpre : e.symm ⁻¹' (e.symm '' (Ioo x₀ (x₀ + l) ×ˢ Ioo y₀ (y₀ + l / c))) =
      Ioo x₀ (x₀ + l) ×ˢ Ioo y₀ (y₀ + l / c) :=
    preimage_image_eq _ e.symm.injective
  have he_eq : ∀ q : ℝ × ℝ, e.symm q = !₂[q.1, q.2] := by
    intro q; ext i; fin_cases i <;> rfl
  have hcont_q : Continuous fun q : ℝ × ℝ ↦ F (e.symm q) := by
    have hrew : (fun q : ℝ × ℝ ↦ F (e.symm q)) = fun q ↦ F !₂[q.1, q.2] := by
      funext q; rw [he_eq]
    rw [hrew]
    exact hF.comp continuous_prod_toLp
  rw [hpre, Measure.volume_eq_prod, setIntegral_prod _
    ((hcont_q.integrableOn_Icc (a := (x₀, y₀)) (b := (x₀ + l, y₀ + l / c))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1.le, h2.1.le⟩, ⟨h1.2.le, h2.2.le⟩⟩))]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : x₀ ≤ x₀ + l)]
  have hinner : ∀ x,
      ∫ y in Ioo y₀ (y₀ + l / c), F (e.symm (x, y)) =
      ∫ y in y₀..(y₀ + l / c), F !₂[x, y] := by
    intro x
    rw [intervalIntegral.integral_of_le (by linarith [div_pos hl hc] : y₀ ≤ y₀ + l / c),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [he_eq]
  simp_rw [hinner]

private lemma gradient_eq_toLp_fderiv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    gradient f p =
      !₂[fderiv ℝ f p (EuclideanSpace.single 0 1),
         fderiv ℝ f p (EuclideanSpace.single 1 1)] := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  ext v
  have hg : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient f p) =
      fderiv ℝ f p :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hg]
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp [map_add, map_smul, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.vecHead, Matrix.vecTail]

private lemma localWaveMode_weak_test {k₁ k₂ lam x₀ y₀ l : ℝ}
    (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l) (n : ℕ)
    (rectL : Opens (EuclideanSpace ℝ (Fin 2)))
    (hrect_eq : (rectL : Set (EuclideanSpace ℝ (Fin 2))) =
      (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume rectL 2)
    (hu_grad' : ∀ᵐ p ∂volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 =
        localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) n p ∧
      TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 =
        localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) n p)
    (ψ : 𝓓(rectL, ℝ)) :
    ∫ p in rectL,
      ((k₁ - lam) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 0) +
        (k₂ - lam) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 1)) = 0 := by
  let c := waveSpeed k₁ k₂ lam
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hψ0 : ∀ x y,
      (x = x₀ + l ∧ y ∈ Icc y₀ (y₀ + l / c) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) ∧
      (x = x₀ ∧ y ∈ Icc y₀ (y₀ + l / c) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) ∧
      (y = y₀ + l / c ∧ x ∈ Icc x₀ (x₀ + l) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y] = 0) := by
    have hnot_mem : ∀ q : EuclideanSpace ℝ (Fin 2),
        q ∉ (rectL : Set (EuclideanSpace ℝ (Fin 2))) →
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) q = 0 :=
      fun q hq ↦ ψ.zero_on_compl hq
    refine fun x y ↦ ⟨?_, ?_, ?_⟩
    · rintro ⟨hx, _⟩
      subst x
      exact hnot_mem _ fun h ↦ by
        have hmem : !₂[x₀ + l, y] ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
          hrect_eq ▸ h
        have h0 := (mem_localRect_iff.mp hmem).1.2
        simp at h0
    · rintro ⟨hx, _⟩
      subst x
      exact hnot_mem _ fun h ↦ by
        have hmem : !₂[x₀, y] ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
          hrect_eq ▸ h
        have h0 := (mem_localRect_iff.mp hmem).1.1
        simp at h0
    · rintro ⟨hy, _⟩
      subst y
      exact hnot_mem _ fun h ↦ by
        have hmem : !₂[x, y₀ + l / c] ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
          hrect_eq ▸ h
        have h0 := (mem_localRect_iff.mp hmem).2.2
        simp at h0
  have hibp := localWaveMode_boundary_flux_bottom h₁ h₂ hl n
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ.contDiff.of_le (by decide)) hψ0
  have hbot0 : ∀ x, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[x, y₀] = 0 :=
    fun x ↦ ψ.zero_on_compl fun h ↦ by
      have hmem : !₂[x, y₀] ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
        hrect_eq ▸ h
      have h0 := (mem_localRect_iff.mp hmem).2.1
      simp at h0
  simp only [hbot0, mul_zero, intervalIntegral.integral_zero] at hibp
  have hgrad_tf : ∀ᵐ p ∂volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p =
        gradient (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p := by
    have h1 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := rectL) 2 ψ
    have h2 := TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := rectL) (p := 2) ψ
    filter_upwards [h1] with p hp
    exact (congrFun (congrArg
      (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict rectL) ↦
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) h2) p).trans hp
  have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (k₁ - lam) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 0) +
        (k₂ - lam) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 1))
      =ᵐ[volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦
        (k₁ - lam) * localWaveModeDx x₀ y₀ l c n p *
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
        (k₂ - lam) * localWaveModeDy x₀ y₀ l c n p *
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by
    filter_upwards [hu_grad', hgrad_tf] with p ⟨hg0, hg1⟩ hψg
    have hgu : TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p =
        !₂[localWaveModeDx x₀ y₀ l c n p, localWaveModeDy x₀ y₀ l c n p] := by
      ext i; fin_cases i
      · exact hg0
      · exact hg1
    simp only [hgu, hψg, gradient_eq_toLp_fderiv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hcont_rhs : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      (k₁ - lam) * localWaveModeDx x₀ y₀ l c n p *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
      (k₂ - lam) * localWaveModeDy x₀ y₀ l c n p *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by
    unfold localWaveModeDx localWaveModeDy
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hf0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) :=
      (ψ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const
    have hf1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) :=
      (ψ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const
    fun_prop
  have hrect_eq' : (rectL : Set (EuclideanSpace ℝ (Fin 2))) =
      (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) := hrect_eq
  rw [integral_congr_ae hae,
    integral_localRect_eq_double_interval hl hc rectL hrect_eq' hcont_rhs]
  exact hibp

private lemma diagTensor_energyForm_eq_zero_of_test
    (rectL : Opens (EuclideanSpace ℝ (Fin 2))) (a b : ℝ)
    (u : TauCeti.W1p0 volume rectL 2)
    (htest : ∀ ψ : 𝓓(rectL, ℝ),
      ∫ p in rectL,
        (a * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 0) +
          b * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 *
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) p 1)) = 0)
    (v : TauCeti.W1p0 volume rectL 2) :
    ∫ p in rectL,
      (a * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume rectL 2) p 0) +
        b * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume rectL 2) p 1)) = 0 := by
  let Kloc := diagTensor (fun _ ↦ a) (fun _ ↦ b)
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (Kloc x) 0 0) ⊤
      (volume.restrict rectL) :=
    memLp_energyIntegrand_diagTensor (M := max |a| |b|) (by positivity)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_max_right _ _)
  have hform_eq : ∀ w : TauCeti.W1p volume rectL 2,
      TauCeti.PDE.energyFormH1 Kloc (fun _ ↦ 0) (fun _ ↦ 0)
        (u : TauCeti.W1p volume rectL 2) w =
        ∫ p in rectL,
          (a * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 0 *
              TauCeti.W1p.gradient w p 0) +
            b * (TauCeti.W1p.gradient (u : TauCeti.W1p volume rectL 2) p 1 *
              TauCeti.W1p.gradient w p 1)) := by
    intro w
    change TauCeti.PDE.energyFormH1 Kloc 0 0 (u : TauCeti.W1p volume rectL 2) w = _
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [Kloc, TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hclosed : IsClosed {w : TauCeti.W1p volume rectL 2 |
      TauCeti.PDE.energyFormH1L hcoeff (u : TauCeti.W1p volume rectL 2) w = 0} :=
    isClosed_eq
      (TauCeti.PDE.energyFormH1L hcoeff (u : TauCeti.W1p volume rectL 2)).continuous
      continuous_const
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
    change TauCeti.PDE.energyFormH1L hcoeff
      (u : TauCeti.W1p volume rectL 2)
      (TauCeti.W1p.ofTestFunctionₗ volume rectL 2 ψ) = 0
    rw [TauCeti.PDE.energyFormH1L_apply, hform_eq]
    exact htest ψ) v.2
  change TauCeti.PDE.energyFormH1L hcoeff
    (u : TauCeti.W1p volume rectL 2)
    (v : TauCeti.W1p volume rectL 2) = 0 at hmem
  rw [TauCeti.PDE.energyFormH1L_apply, hform_eq] at hmem
  exact hmem

/-- **Infinite multiplicity of local generalized eigenfunctions**: for every `n \ge 1` and
`\lambda \in (k_1, k_2)`, the mode `\phi_n` gives a nonzero element of `W^{1,2}_0(\Sigma_l)`
solving the local weak generalized eigenvalue problem
`\int_{\Sigma_l} (K - \lambda I)\nabla\phi_n \cdot \nabla\psi = 0` for all
`\psi \in W^{1,2}_0(\Sigma_l)`. -/
theorem localWaveMode_is_nonzero_and_weak_local {k₁ k₂ lam x₀ y₀ l : ℝ}
    (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l) {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : TauCeti.W1p0 volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2,
      u ≠ 0 ∧
      ∀ v : TauCeti.W1p0 volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2,
        ∫ p in localRect x₀ y₀ l (waveSpeed k₁ k₂ lam),
          ((k₁ - lam) *
              (TauCeti.W1p.gradient
                  (u : TauCeti.W1p volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2) p 0 *
                TauCeti.W1p.gradient
                  (v : TauCeti.W1p volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2) p 0) +
            (k₂ - lam) *
              (TauCeti.W1p.gradient
                  (u : TauCeti.W1p volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2) p 1 *
                TauCeti.W1p.gradient
                  (v : TauCeti.W1p volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2) p 1)) =
            0 := by
  have hc : 0 < waveSpeed k₁ k₂ lam := waveSpeed_pos h₁ h₂
  obtain ⟨u, hu_val, hu_grad⟩ :=
    exists_localWaveMode_mem_w1p0 (x₀ := x₀) (y₀ := y₀) hl hc n
  refine ⟨u, localWaveMode_ne_zero_of_ae_eq hl hc hn u hu_val, ?_⟩
  have hrect_eq :
      ((localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) : Opens (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) : Set (EuclideanSpace ℝ (Fin 2))) :=
    rfl
  exact diagTensor_energyForm_eq_zero_of_test
    (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) (k₁ - lam) (k₂ - lam) u
    (localWaveMode_weak_test h₁ h₂ hl n
      (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) hrect_eq u hu_grad)

/-- Existence of a test function `\psi \in W^{1,2}_0(S)` with non-vanishing boundary flux
against the first local wave mode `\phi_1` on `\Sigma_l`. -/
theorem exists_w1p0_localWaveMode_flux_ne_zero
    {S : Opens (EuclideanSpace ℝ (Fin 2))}
    {k₁ k₂ lam x₀ y₀ l : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l)
    (hrect : localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) ≤ S)
    (hmid : (!₂[x₀ + l / 2, y₀] : EuclideanSpace ℝ (Fin 2)) ∈
      (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ψ : TauCeti.W1p0 volume S 2,
      (∫ p in localRect x₀ y₀ l (waveSpeed k₁ k₂ lam),
        ((k₁ - lam) * localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume S 2) p 0 +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume S 2) p 1)) ≠ 0 := by
  have hc : 0 < waveSpeed k₁ k₂ lam := waveSpeed_pos h₁ h₂
  obtain ⟨φ, hflux⟩ := exists_testFunction_localWaveMode_flux_ne_zero h₁ h₂ hl hmid
  refine ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume S 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, ?_⟩
  have h1 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := S) 2 φ
  have h2 := TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := S) (p := 2) φ
  have hae_S : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume S 2 φ) p 0 =
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) ∧
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume S 2 φ) p 1 =
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by
    filter_upwards [h1] with p hp
    have hgp : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume S 2 φ) p =
        gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p :=
      (congrFun (congrArg
        (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict S) ↦
          (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) h2) p).trans hp
    rw [hgp]
    refine ⟨?_, ?_⟩
    · have hinner : ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p,
          EuclideanSpace.single 0 1⟫_ℝ =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) := by simp
      rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, EuclideanSpace.single]
    · have hinner : ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p,
          EuclideanSpace.single 1 1⟫_ℝ =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by simp
      rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, EuclideanSpace.single]
  have hae_rect : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (k₁ - lam) * localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume S 2 φ) p 0 +
        (k₂ - lam) * localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume S 2 φ) p 1)
      =ᵐ[volume.restrict (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) :
        Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦
        (k₁ - lam) * localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
        (k₂ - lam) * localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by
    have hae_loc := (ae_restrict_iff' S.isOpen.measurableSet).mp hae_S
    filter_upwards [ae_restrict_of_ae hae_loc,
      ae_restrict_mem (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)).isOpen.measurableSet] with p hp hmem
    have hpS : p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) := SetLike.coe_subset_coe.mpr hrect hmem
    rw [(hp hpS).1, (hp hpS).2]
  rw [integral_congr_ae hae_rect]
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      (k₁ - lam) * localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
      (k₂ - lam) * localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) := by
    have hf0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) :=
      Continuous.clm_apply (φ.contDiff.continuous_fderiv (by decide)) continuous_const
    have hf1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1) :=
      Continuous.clm_apply (φ.contDiff.continuous_fderiv (by decide)) continuous_const
    have hdx : Continuous (localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1) := by
      unfold localWaveModeDx; fun_prop
    have hdy : Continuous (localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1) := by
      unfold localWaveModeDy; fun_prop
    fun_prop
  rw [integral_localRect_eq_double_interval hl hc
    (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) rfl hcont]
  exact hflux

/-- Almost-everywhere weak gradient formula for `zeroExtH10`. -/
theorem gradient_zeroExtH10_ae {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (u : TauCeti.W1p0 volume U 2) :
    TauCeti.W1p.gradient (zeroExtH10 hsub u : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (U : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume U 2)) := by
  have hg := TauCeti.W1p0.gradient_extendByZeroL hsub u
  have hc := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (TauCeti.W1p.gradient (u : TauCeti.W1p volume U 2))
  filter_upwards [hc] with p hp
  unfold zeroExtH10
  rw [hg, hp]

/-- `w1p0GradFun` version of `gradient_zeroExtH10_ae`. -/
theorem gradient_zeroExtH10_w1p0GradFun_ae
    {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (u : TauCeti.W1p0 volume U 2) :
    TauCeti.W1p.gradient (zeroExtH10 hsub u : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (U : Set (EuclideanSpace ℝ (Fin 2))).indicator (w1p0GradFun u) :=
  gradient_zeroExtH10_ae hsub u

/-- Almost-everywhere weak gradient of the zero-extension of the first local wave mode. -/
theorem gradient_zeroExtH10_localWaveMode_ae
    {S Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hS : S ≤ Ω)
    {x₀ y₀ l c : ℝ} (hrect : localRect x₀ y₀ l c ≤ S)
    (u : TauCeti.W1p0 volume (localRect x₀ y₀ l c) 2)
    (hu_grad : TauCeti.W1p.gradient (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2)
      =ᵐ[volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ !₂[localWaveModeDx x₀ y₀ l c 1 p, localWaveModeDy x₀ y₀ l c 1 p]) :
    TauCeti.W1p.gradient (zeroExtH10 (hrect.trans hS) u : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))).indicator
        fun p ↦ !₂[localWaveModeDx x₀ y₀ l c 1 p, localWaveModeDy x₀ y₀ l c 1 p] := by
  have hv_grad := gradient_zeroExtH10_ae (hrect.trans hS) u
  have hloc_u := (ae_restrict_iff' (localRect x₀ y₀ l c).isOpen.measurableSet).mp hu_grad
  filter_upwards [hv_grad, ae_restrict_of_ae hloc_u] with p hp hup
  rw [hp]
  by_cases hmem : p ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [indicator_of_mem hmem, indicator_of_mem hmem]
    exact hup hmem
  · simp only [indicator_of_notMem hmem]

/-- Existence of a nonzero first local wave mode on `\Sigma_l` together with the
almost-everywhere weak gradient formula for its zero-extension to `\Omega`. -/
theorem exists_nonzero_localWaveMode_zeroExt_grad
    {S Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hS : S ≤ Ω)
    {x₀ y₀ l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hrect : localRect x₀ y₀ l c ≤ S) :
    ∃ u : TauCeti.W1p0 volume (localRect x₀ y₀ l c) 2,
      u ≠ 0 ∧
      TauCeti.W1p.gradient (zeroExtH10 (hrect.trans hS) u : TauCeti.W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))).indicator
          fun p ↦ !₂[localWaveModeDx x₀ y₀ l c 1 p, localWaveModeDy x₀ y₀ l c 1 p] := by
  obtain ⟨u, hu_val, hu_grad⟩ :=
    exists_localWaveMode_mem_w1p0 (x₀ := x₀) (y₀ := y₀) hl hc 1
  have hu_grad' : TauCeti.W1p.gradient (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2)
      =ᵐ[volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ !₂[localWaveModeDx x₀ y₀ l c 1 p, localWaveModeDy x₀ y₀ l c 1 p] := by
    filter_upwards [hu_grad] with p hp
    ext i
    fin_cases i <;> [exact hp.1; exact hp.2]
  refine ⟨u, ?_, gradient_zeroExtH10_localWaveMode_ae hS hrect u hu_grad'⟩
  intro hu0
  have hval0 : TauCeti.W1p.value (u : TauCeti.W1p volume (localRect x₀ y₀ l c) 2) = 0 := by
    rw [← TauCeti.W1p0.valueL_apply, hu0, map_zero]
  have hae0 : ∀ᵐ p ∂volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))),
      localWaveMode x₀ y₀ l c 1 p = 0 := by
    filter_upwards [hu_val, Lp.coeFn_zero ℝ 2
      (volume.restrict (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))))] with p h1 h2
    rw [← h1, hval0, h2]
    rfl
  have heqOn : EqOn (localWaveMode x₀ y₀ l c 1) 0
      (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) :=
    Measure.eqOn_open_of_ae_eq hae0 (localRect x₀ y₀ l c).isOpen
      (contDiff_localWaveMode x₀ y₀ l c 1).continuous.continuousOn continuousOn_const
  let pm : EuclideanSpace ℝ (Fin 2) := !₂[x₀ + l / 2, y₀ + l / (2 * c)]
  have hpm : pm ∈ (localRect x₀ y₀ l c : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [SetLike.mem_coe, mem_localRect_iff, pm, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hpos2 : 0 < l / (2 * c) := by positivity
    have hlt : l / (2 * c) < l / c := by
      have : l / (2 * c) = (1 / 2) * (l / c) := by ring
      rw [this]
      have : 0 < l / c := div_pos hl hc
      linarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hz := heqOn hpm
  simp only [Pi.zero_apply, localWaveMode_def, pm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_one, one_mul] at hz
  have harg1 : π * (x₀ + l / 2 - x₀) / l = π / 2 := by
    have : π * (x₀ + l / 2 - x₀) / l = (π / 2) * (l / l) := by ring
    rw [this, div_self hl.ne', mul_one]
  have harg2 : π * c * (y₀ + l / (2 * c) - y₀) / l = π / 2 := by
    have : π * c * (y₀ + l / (2 * c) - y₀) / l = (π / 2) * (c / c) * (l / l) := by ring
    rw [this, div_self hc.ne', div_self hl.ne', mul_one, mul_one]
  rw [harg1, harg2, Real.sin_pi_div_two, mul_one] at hz
  exact one_ne_zero hz

/-- `w1p0GradFun` version of `exists_w1p0_localWaveMode_flux_ne_zero`. -/
theorem exists_w1p0_localWaveMode_flux_ne_zero_gradFun
    {S : Opens (EuclideanSpace ℝ (Fin 2))}
    {k₁ k₂ lam x₀ y₀ l : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l)
    (hrect : localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) ≤ S)
    (hmid : (!₂[x₀ + l / 2, y₀] : EuclideanSpace ℝ (Fin 2)) ∈
      (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ψ : TauCeti.W1p0 volume S 2,
      (∫ p in localRect x₀ y₀ l (waveSpeed k₁ k₂ lam),
        ((k₁ - lam) * localWaveModeDx x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
            w1p0GradFun ψ p 0 +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l (waveSpeed k₁ k₂ lam) 1 p *
            w1p0GradFun ψ p 1)) ≠ 0 :=
  exists_w1p0_localWaveMode_flux_ne_zero h₁ h₂ hl hrect hmid

end Papers.arxiv_2607_08433
