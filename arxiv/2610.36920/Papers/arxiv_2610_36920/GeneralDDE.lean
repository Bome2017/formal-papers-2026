module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
public import Papers.arxiv_2610_36920.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Delay Differential Equations, Linearization, Well-Posedness, and Euler Map Convergence

This module proves the general delay differential equation results and foundational properties of
the Wilson--Cowan system from Sections 2, 2.1, 2.2, 3, 4, and 5 of Martin R. Nelson and Jonathan J.
Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis
Approach* (`arXiv:2610.36920v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36920.instJacobian0`, `Papers.arxiv_2610_36920.delayJacobian`:
  instantaneous and delayed Jacobian matrices extracted from a Fréchet derivative at `(x*, x*)`.
* `Papers.arxiv_2610_36920.taylor_isLittleO_at_equilibrium` and
  `Papers.arxiv_2610_36920.taylor_quadratic_bound_at_equilibrium`: first-order `o(‖(δ₀, δ₁)‖)`
  Taylor expansion (`eqn:linear`) and `C²` quadratic remainder bound around an equilibrium.
* `Papers.arxiv_2610_36920.exp_ansatz_solves_linearized_iff` and
  `Papers.arxiv_2610_36920.exists_nontrivial_exp_ansatz_iff_delayCharQuasipoly`: exponential
  ansatz characterization (`eqn:CharEqn`) bridged to `ODE.delayCharMatrix` and
  `ODE.delayCharQuasipoly`.
* `Papers.arxiv_2610_36920.wcLipConst`, `Papers.arxiv_2610_36920.wcRHS_lipschitz`,
  `Papers.arxiv_2610_36920.isStepLipschitz_wcRHS`,
  `Papers.arxiv_2610_36920.existsUnique_isGlobalConstantDelaySol_wcRHS`: global Lipschitz and
  step-Lipschitz bounds and global well-posedness for the Wilson--Cowan system (`eqn:WC`).
* `Papers.arxiv_2610_36920.wcRHS_invariant_unitBox`: positive invariance of `[0, 1]^2` for
  Wilson--Cowan global solutions.
* `Papers.arxiv_2610_36920.swapVec`,
  `Papers.arxiv_2610_36920.isGlobalConstantDelaySol_wcRHS_swap`, and
  `Papers.arxiv_2610_36920.eulerIterate_wcRHS_swap`: `u ↔ v` swap symmetry (`sec:CompBifn`).
* `Papers.arxiv_2610_36920.eulerIterate_convergence` and
  `Papers.arxiv_2610_36920.eulerIterate_wcRHS_convergence`: first-order `O(h)` convergence of
  the forward Euler map (`eqn:EulerMap`, `sec:NumSims`) for globally Lipschitz autonomous DDEs and
  for `wcRHS`.

## Source correspondence

* `DDEsSIAMRev.tex`: Sections 2, 2.1, 2.2, 3, 4, 5; equations
  `\eqref{eqn:FP}`, `\eqref{eqn:linear}`, `\eqref{eqn:CharEqn}`, `\eqref{eqn:EulerMap}`,
  `\eqref{eqn:WC}`, and symmetry remarks in Section `\ref{sec:CompBifn}` (`arXiv:2610.36920v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

open Filter Function Matrix Metric Set Topology

/-! ### 1. Taylor Expansion and Linearization Around an Equilibrium -/

section Linearization

/-- Instantaneous Jacobian matrix `DF` extracted from a continuous linear map `L` on
`(Fin n → ℝ) × (Fin n → ℝ)` via the first factor `δ₀ ↦ L (δ₀, 0)`. -/
noncomputable def instJacobian0 {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((L.toLinearMap).comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)))

/-- Delayed Jacobian matrix `DF_τ` extracted from a continuous linear map `L` on
`(Fin n → ℝ) × (Fin n → ℝ)` via the second factor `δ₁ ↦ L (0, δ₁)`. -/
noncomputable def delayJacobian {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((L.toLinearMap).comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)))

lemma instJacobian0_mulVec {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (δ₀ : Fin n → ℝ) :
    instJacobian0 L *ᵥ δ₀ = L (δ₀, 0) := by
  simp [instJacobian0]

lemma delayJacobian_mulVec {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (δ₁ : Fin n → ℝ) :
    delayJacobian L *ᵥ δ₁ = L (0, δ₁) := by
  simp [delayJacobian]

lemma linearMap_prod_eq_instJacobian0_add_delayJacobian {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (δ : (Fin n → ℝ) × (Fin n → ℝ)) :
    L δ = instJacobian0 L *ᵥ δ.1 + delayJacobian L *ᵥ δ.2 := by
  rw [instJacobian0_mulVec, delayJacobian_mulVec, ← map_add]
  congr 1
  ext <;> simp

/-- **First-order Taylor expansion at an equilibrium (`eqn:linear`)**: if `xStar` is an
equilibrium of `F` and `Function.uncurry F` has Fréchet derivative `L` at `(xStar, xStar)`, then
`F (xStar + δ₀) (xStar + δ₁) - (DF *ᵥ δ₀ + DF_τ *ᵥ δ₁)` is `o(‖(δ₀, δ₁)‖)` as
`(δ₀, δ₁) → (0, 0)`. -/
theorem taylor_isLittleO_at_equilibrium {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (heq : IsEquilibrium F xStar)
    {L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hL : HasFDerivAt (Function.uncurry F) L (xStar, xStar)) :
    (fun δ : (Fin n → ℝ) × (Fin n → ℝ) ↦
      F (xStar + δ.1) (xStar + δ.2) - (instJacobian0 L *ᵥ δ.1 + delayJacobian L *ᵥ δ.2))
      =o[𝓝 (0, 0)] id := by
  have heq0 : F xStar xStar = 0 := (isEquilibrium_def F xStar).mp heq
  refine (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL).congr_left fun δ ↦ ?_
  have hsum : (xStar, xStar) + δ = (xStar + δ.1, xStar + δ.2) := rfl
  rw [hsum, Function.uncurry_apply_pair, Function.uncurry_apply_pair, heq0, sub_zero,
    linearMap_prod_eq_instJacobian0_add_delayJacobian]

/-- **Quadratic remainder bound for `C²` maps around an equilibrium (`eqn:linear`)**: if
`Function.uncurry F` is `C²` at `(xStar, xStar)` and `IsEquilibrium F xStar`, then on a
neighborhood of `(0, 0)` the linearization remainder satisfies
`‖F (xStar + δ₀) (xStar + δ₁) - (DF *ᵥ δ₀ + DF_τ *ᵥ δ₁)‖ ≤ C * ‖(δ₀, δ₁)‖ ^ 2`. -/
theorem taylor_quadratic_bound_at_equilibrium {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (heq : IsEquilibrium F xStar)
    (hC2 : ContDiffAt ℝ 2 (Function.uncurry F) (xStar, xStar)) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      ∀ δ₀ δ₁ : Fin n → ℝ, ‖(δ₀, δ₁)‖ < r →
        let L := fderiv ℝ (Function.uncurry F) (xStar, xStar)
        ‖F (xStar + δ₀) (xStar + δ₁) - (instJacobian0 L *ᵥ δ₀ + delayJacobian L *ᵥ δ₁)‖ ≤
          C * ‖(δ₀, δ₁)‖ ^ 2 := by
  have heq0 : F xStar xStar = 0 := (isEquilibrium_def F xStar).mp heq
  let g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := Function.uncurry F
  let x₀ : (Fin n → ℝ) × (Fin n → ℝ) := (xStar, xStar)
  have hC1_fderiv : ContDiffAt ℝ 1 (fderiv ℝ g) x₀ :=
    hC2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht_nhds, hK_lip⟩ := hC1_fderiv.exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hC2.eventually (by decide))
  let ρ : ℝ := min r r₂
  have hρ_pos : 0 < ρ := lt_min hr_pos hr₂_pos
  have hdiff_ball : ∀ y ∈ Metric.ball x₀ ρ, DifferentiableAt ℝ g y := fun y hy ↦ by
    have h2 : ContDiffAt ℝ 2 g y := hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hy)
    exact h2.differentiableAt (by decide)
  refine ⟨(K : ℝ), ρ, K.coe_nonneg, hρ_pos, fun δ₀ δ₁ hδ ↦ ?_⟩
  let δ : (Fin n → ℝ) × (Fin n → ℝ) := (δ₀, δ₁)
  let L := fderiv ℝ g x₀
  let φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ g y - L (y - x₀)
  have hφ_diff : ∀ y ∈ Metric.ball x₀ ρ, HasFDerivAt φ (fderiv ℝ g y - L) y := fun y hy ↦ by
    have hlin_y : HasFDerivAt (fun z ↦ L (z - x₀)) L y := by
      simpa using L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    exact (hdiff_ball y hy).hasFDerivAt.sub hlin_y
  have hxδ_ball : x₀ + δ ∈ Metric.ball x₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hδ
  have hseg_sub : segment ℝ x₀ (x₀ + δ) ⊆ Metric.ball x₀ ρ :=
    (convex_ball x₀ ρ).segment_subset (Metric.mem_ball_self hρ_pos) hxδ_ball
  have hφ_bound : ∀ y ∈ segment ℝ x₀ (x₀ + δ), ‖fderiv ℝ g y - L‖ ≤ (K : ℝ) * ‖δ‖ :=
    fun y hy_seg ↦ by
      have hy_t : y ∈ t := hr_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg_sub hy_seg))
      have hx₀_t : x₀ ∈ t := hr_sub (Metric.mem_ball_self hr_pos)
      have hdist : dist (fderiv ℝ g y) (fderiv ℝ g x₀) ≤ (K : ℝ) * dist y x₀ :=
        hK_lip.dist_le_mul y hy_t x₀ hx₀_t
      rw [dist_eq_norm, dist_eq_norm] at hdist
      refine hdist.trans ?_
      have hnorm_le : ‖y - x₀‖ ≤ ‖δ‖ := by
        rcases hy_seg with ⟨a, b, ha, hb, hab, rfl⟩
        have hdiff : a • x₀ + b • (x₀ + δ) - x₀ = b • δ := by
          calc a • x₀ + b • (x₀ + δ) - x₀
              = (a + b) • x₀ - (1 : ℝ) • x₀ + b • δ := by
                  rw [add_smul, smul_add, one_smul]; abel
            _ = b • δ := by rw [hab, sub_self, zero_add]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg δ) (by linarith)
      exact mul_le_mul_of_nonneg_left hnorm_le K.coe_nonneg
  have hmvt := (convex_segment x₀ (x₀ + δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy ↦ (hφ_diff y (hseg_sub hy)).hasFDerivWithinAt) hφ_bound
    (left_mem_segment ℝ x₀ (x₀ + δ)) (right_mem_segment ℝ x₀ (x₀ + δ))
  have hφ_x₀ : φ x₀ = 0 := by simp [φ, g, x₀, heq0]
  have hφ_xδ : φ (x₀ + δ) =
      F (xStar + δ₀) (xStar + δ₁) - (instJacobian0 L *ᵥ δ₀ + delayJacobian L *ᵥ δ₁) := by
    simp [φ, g, x₀, δ, linearMap_prod_eq_instJacobian0_add_delayJacobian]
  rw [hφ_xδ, hφ_x₀, sub_zero, add_sub_cancel_left] at hmvt
  linarith [show ((K : ℝ) * ‖δ‖) * ‖δ‖ = (K : ℝ) * ‖δ‖ ^ 2 by ring]

end Linearization

/-! ### 2. Exponential Ansatz and Characteristic Equation (`eqn:CharEqn`) -/

section CharacteristicEquation

/-- **Exponential ansatz characterization (`eqn:CharEqn`)**: the exponential mode
`t ↦ Complex.exp (lam * (t : ℂ)) • k` solves the complexified linearised delay equation
`δ'(t) = A_ℂ *ᵥ δ(t) + B_ℂ *ᵥ δ(t - τ)` for all `t ∈ ℝ` if and only if
`ODE.delayCharMatrix A B τ lam *ᵥ k = 0`. -/
theorem exp_ansatz_solves_linearized_iff {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (lam : ℂ) (k : Fin n → ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) • k)
      ((A.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (lam * (t : ℂ)) • k) +
        (B.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) • k)) t) ↔
      ODE.delayCharMatrix A B τ lam *ᵥ k = 0 :=
  (ODE.hasDerivAt_exp_smul_of_delayCharMatrix_mulVec A B τ lam k).symm

/-- **Characteristic quasi-polynomial root criterion (`eqn:CharEqn`)**: there exists a nonzero
mode vector `k : Fin n → ℂ` such that `t ↦ Complex.exp (lam * (t : ℂ)) • k` solves the complexified
linearised delay equation if and only if `ODE.delayCharQuasipoly A B τ lam = 0`. -/
theorem exists_nontrivial_exp_ansatz_iff_delayCharQuasipoly {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (lam : ℂ) :
    (∃ k : Fin n → ℂ, k ≠ 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) • k)
        ((A.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (lam * (t : ℂ)) • k) +
          (B.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) • k)) t) ↔
      ODE.delayCharQuasipoly A B τ lam = 0 := by
  rw [ODE.delayCharQuasipoly_eq_zero_iff_exists_mulVec]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [exp_ansatz_solves_linearized_iff, ODE.delayCharMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

end CharacteristicEquation

/-! ### 3. Wilson--Cowan Well-Posedness, `[0, 1]^2` Invariance, and `u ↔ v` Symmetry -/

section WilsonCowanProperties

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

/-- Derivative bound `|f'(z)| ≤ |β| / 4` for the Wilson--Cowan firing-rate sigmoid `wcSigmoid β`. -/
lemma abs_deriv_wcSigmoid_le (β z : ℝ) :
    |β * wcSigmoid β z * (1 - wcSigmoid β z)| ≤ |β| / 4 := by
  have hpos : 0 < wcSigmoid β z := wcSigmoid_pos β z
  have hlt : wcSigmoid β z < 1 := wcSigmoid_lt_one β z
  have hprod_nn : 0 ≤ wcSigmoid β z * (1 - wcSigmoid β z) := by nlinarith
  have hprod_le : wcSigmoid β z * (1 - wcSigmoid β z) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (wcSigmoid β z - 1 / 2)]
  calc |β * wcSigmoid β z * (1 - wcSigmoid β z)|
      = |β * (wcSigmoid β z * (1 - wcSigmoid β z))| := by ring_nf
    _ = |β| * |wcSigmoid β z * (1 - wcSigmoid β z)| := abs_mul _ _
    _ = |β| * (wcSigmoid β z * (1 - wcSigmoid β z)) := by rw [abs_of_nonneg hprod_nn]
    _ ≤ |β| * (1 / 4) := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg β)
    _ = |β| / 4 := by ring

/-- Global Lipschitz bound `|wcSigmoid β z₁ - wcSigmoid β z₂| ≤ (|β| / 4) * |z₁ - z₂|`. -/
theorem wcSigmoid_lipschitz (β z₁ z₂ : ℝ) :
    |wcSigmoid β z₁ - wcSigmoid β z₂| ≤ (|β| / 4) * |z₁ - z₂| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_wcSigmoid β z).hasDerivWithinAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_wcSigmoid_le β z)
      (mem_univ z₂) (mem_univ z₁)

/-- Global Lipschitz constant `1 + (|β| / 4) * max (|a| + |b|) (|c| + |d|)` for `wcRHS p`. -/
noncomputable def wcLipConst (p : WCParams) : ℝ :=
  1 + (|p.β| / 4) * max (|p.a| + |p.b|) (|p.c| + |p.d|)

lemma wcLipConst_nonneg (p : WCParams) : 0 ≤ wcLipConst p := by
  unfold wcLipConst; positivity

private lemma wc_component_lip {p : WCParams} {u₁ u₂ α γ c : ℝ}
    {x₁ y₁ x₂ y₂ : Fin 2 → ℝ}
    (hu : |u₁ - u₂| ≤ ‖x₁ - x₂‖)
    (hαγ : |α| + |γ| ≤ max (|p.a| + |p.b|) (|p.c| + |p.d|)) :
    |-u₁ + wcSigmoid p.β (α * y₁ 0 + γ * y₁ 1 + c) -
      (-u₂ + wcSigmoid p.β (α * y₂ 0 + γ * y₂ 1 + c))| ≤
      wcLipConst p * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hLip : 0 ≤ wcLipConst p := wcLipConst_nonneg p
  have h1le : (1 : ℝ) ≤ wcLipConst p := by
    unfold wcLipConst
    have : 0 ≤ (|p.β| / 4) * max (|p.a| + |p.b|) (|p.c| + |p.d|) := by positivity
    linarith
  have hy0 : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) 0
  have hy1 : |y₁ 1 - y₂ 1| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) 1
  have harg : |(α * y₁ 0 + γ * y₁ 1 + c) - (α * y₂ 0 + γ * y₂ 1 + c)| ≤
      (|α| + |γ|) * ‖y₁ - y₂‖ := by
    calc |(α * y₁ 0 + γ * y₁ 1 + c) - (α * y₂ 0 + γ * y₂ 1 + c)|
        = |α * (y₁ 0 - y₂ 0) + γ * (y₁ 1 - y₂ 1)| := by ring_nf
      _ ≤ |α * (y₁ 0 - y₂ 0)| + |γ * (y₁ 1 - y₂ 1)| := abs_add_le _ _
      _ = |α| * |y₁ 0 - y₂ 0| + |γ| * |y₁ 1 - y₂ 1| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * ‖y₁ - y₂‖ + |γ| * ‖y₁ - y₂‖ := by gcongr
      _ = (|α| + |γ|) * ‖y₁ - y₂‖ := by ring
  have hs := wcSigmoid_lipschitz p.β (α * y₁ 0 + γ * y₁ 1 + c) (α * y₂ 0 + γ * y₂ 1 + c)
  have hcoeff : (|p.β| / 4) * (|α| + |γ|) ≤ wcLipConst p := by
    unfold wcLipConst; nlinarith [abs_nonneg p.β]
  calc |-u₁ + wcSigmoid p.β (α * y₁ 0 + γ * y₁ 1 + c) -
          (-u₂ + wcSigmoid p.β (α * y₂ 0 + γ * y₂ 1 + c))|
      = |-(u₁ - u₂) + (wcSigmoid p.β (α * y₁ 0 + γ * y₁ 1 + c) -
          wcSigmoid p.β (α * y₂ 0 + γ * y₂ 1 + c))| := by ring_nf
    _ ≤ |-(u₁ - u₂)| + |wcSigmoid p.β (α * y₁ 0 + γ * y₁ 1 + c) -
          wcSigmoid p.β (α * y₂ 0 + γ * y₂ 1 + c)| := abs_add_le _ _
    _ ≤ ‖x₁ - x₂‖ + (|p.β| / 4) * ((|α| + |γ|) * ‖y₁ - y₂‖) := by
        rw [abs_neg]
        exact add_le_add hu (hs.trans (mul_le_mul_of_nonneg_left harg (by positivity)))
    _ ≤ wcLipConst p * ‖x₁ - x₂‖ + wcLipConst p * ‖y₁ - y₂‖ := by
        have hA : ‖x₁ - x₂‖ ≤ wcLipConst p * ‖x₁ - x₂‖ := by nlinarith [norm_nonneg (x₁ - x₂)]
        have hB : (|p.β| / 4) * ((|α| + |γ|) * ‖y₁ - y₂‖) ≤ wcLipConst p * ‖y₁ - y₂‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        linarith
    _ = wcLipConst p * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring

/-- Global joint Lipschitz bound for `wcRHS p` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
theorem wcRHS_lipschitz (p : WCParams) (x₁ y₁ x₂ y₂ : Fin 2 → ℝ) :
    ‖wcRHS p x₁ y₁ - wcRHS p x₂ y₂‖ ≤ wcLipConst p * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hLip : 0 ≤ wcLipConst p := wcLipConst_nonneg p
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (forall_fin_two ?_ ?_)
  · simp only [Pi.sub_apply, wcRHS_zero, Real.norm_eq_abs]
    exact wc_component_lip (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) 0)
      (le_max_left _ _)
  · simp only [Pi.sub_apply, wcRHS_one, Real.norm_eq_abs]
    exact wc_component_lip (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) 1)
      (le_max_right _ _)

lemma continuous_wcRHS (p : WCParams) :
    Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ wcRHS p q.1 q.2) := by
  refine continuous_pi (forall_fin_two ?_ ?_)
  · simp only [wcRHS_zero]
    exact ((continuous_apply 0).comp continuous_fst).neg.add
      ((continuous_wcSigmoid p.β).comp
        (((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_snd))).add continuous_const))
  · simp only [wcRHS_one]
    exact ((continuous_apply 1).comp continuous_fst).neg.add
      ((continuous_wcSigmoid p.β).comp
        (((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_snd))).add continuous_const))

/-- The autonomous Wilson--Cowan vector field `fun _ ↦ wcRHS p` is globally step-Lipschitz
(with instantaneous spatial Lipschitz constant `1`). -/
theorem isStepLipschitz_wcRHS (p : WCParams) :
    ODE.IsStepLipschitz (fun _ ↦ wcRHS p) := by
  rw [ODE.isStepLipschitz_iff]
  refine ODE.isStepLipschitzOn_of_lipschitz (K := 1) ?_ fun _ _ xd x y ↦ ?_
  · exact ((continuous_wcRHS p).comp continuous_snd).continuousOn
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (forall_fin_two ?_ ?_)
    · simp only [Pi.sub_apply, wcRHS_zero, Real.norm_eq_abs, one_mul]
      rw [show -x 0 + wcSigmoid p.β (p.a * xd 0 + p.b * xd 1 + p.P) -
        (-y 0 + wcSigmoid p.β (p.a * xd 0 + p.b * xd 1 + p.P)) = -(x 0 - y 0) by ring, abs_neg]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 0
    · simp only [Pi.sub_apply, wcRHS_one, Real.norm_eq_abs, one_mul]
      rw [show -x 1 + wcSigmoid p.β (p.c * xd 0 + p.d * xd 1 + p.Q) -
        (-y 1 + wcSigmoid p.β (p.c * xd 0 + p.d * xd 1 + p.Q)) = -(x 1 - y 1) by ring, abs_neg]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 1

/-- **Global well-posedness of the delayed Wilson--Cowan equations (`eqn:WC`)**: for any
parameters `p : WCParams`, positive delay `0 < τ`, and continuous history `φ` on `[-τ, 0]`, there
exists a unique global constant-delay solution on `[-τ, ∞)`. -/
theorem existsUnique_isGlobalConstantDelaySol_wcRHS (p : WCParams) {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → (Fin 2 → ℝ)} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ x : ℝ → (Fin 2 → ℝ), ODE.IsGlobalConstantDelaySol τ (fun _ ↦ wcRHS p) φ x ∧
      ∀ y : ℝ → (Fin 2 → ℝ), ODE.IsGlobalConstantDelaySol τ (fun _ ↦ wcRHS p) φ y →
        Set.EqOn y x (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hφ (isStepLipschitz_wcRHS p)

/-- **Positive invariance of `[0, 1]^2` for the delayed Wilson--Cowan model (`eqn:WC`)**: if
`0 ≤ τ`, `x` is a global constant-delay solution of `wcRHS p` with initial history `φ`, and
`φ 0 0 ∈ [0, 1]` and `φ 0 1 ∈ [0, 1]`, then `x t 0 ∈ [0, 1]` and `x t 1 ∈ [0, 1]` for all
`t ≥ 0`. -/
theorem wcRHS_invariant_unitBox (p : WCParams) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ x : ℝ → (Fin 2 → ℝ)} (hx : ODE.IsGlobalConstantDelaySol τ (fun _ ↦ wcRHS p) φ x)
    (hu0 : φ 0 0 ∈ Set.Icc 0 1) (hv0 : φ 0 1 ∈ Set.Icc 0 1) :
    ∀ t : ℝ, 0 ≤ t → x t 0 ∈ Set.Icc 0 1 ∧ x t 1 ∈ Set.Icc 0 1 := by
  have hx0 : x 0 = φ 0 := hx.apply_zero hτ
  let S : Fin 2 → ℝ → ℝ := fun j s ↦ wcSigmoid p.β
    (match j with
     | 0 => p.a * x (s - τ) 0 + p.b * x (s - τ) 1 + p.P
     | 1 => p.c * x (s - τ) 0 + p.d * x (s - τ) 1 + p.Q)
  have hS_bounds : ∀ j : Fin 2, ∀ s : ℝ, 0 < S j s ∧ S j s < 1 := fun j s ↦
    ⟨wcSigmoid_pos _ _, wcSigmoid_lt_one _ _⟩
  have hw : ∀ j : Fin 2, ∀ s : ℝ, wcRHS p (x s) (x (s - τ)) j = -x s j + S j s := fun j s ↦ by
    revert j
    refine forall_fin_two ?_ ?_
    · rw [wcRHS_zero]
    · rw [wcRHS_one]
  have hcomp : ∀ i : Fin 2, x 0 i ∈ Set.Icc 0 1 → ∀ t : ℝ, 0 ≤ t → x t i ∈ Set.Icc 0 1 := by
    intro i hi0 t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hi0
    have hS_cont : ContinuousOn (S i) (Set.Icc 0 t) := by
      have hdel : ContinuousOn (fun s : ℝ ↦ x (s - τ)) (Set.Icc 0 t) :=
        hx.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1])
      have h0_cont : ContinuousOn (fun s : ℝ ↦ x (s - τ) 0) (Set.Icc 0 t) :=
        (continuous_apply 0).comp_continuousOn hdel
      have h1_cont : ContinuousOn (fun s : ℝ ↦ x (s - τ) 1) (Set.Icc 0 t) :=
        (continuous_apply 1).comp_continuousOn hdel
      clear hi0
      revert i
      refine forall_fin_two ?_ ?_ <;>
        exact (continuous_wcSigmoid p.β).continuousOn.comp
          (((continuousOn_const.mul h0_cont).add (continuousOn_const.mul h1_cont)).add
            continuousOn_const) (fun _ _ ↦ Set.mem_univ _)
    have hx_cont : ContinuousOn (fun s : ℝ ↦ x s i) (Set.Icc 0 t) :=
      (continuous_apply i).comp_continuousOn
        (hx.continuousOn.mono fun s hs ↦ Set.mem_Ici.mpr (by linarith [hτ, hs.1]))
    have hg_cont : ContinuousOn (fun s : ℝ ↦ Real.exp s * x s i) (Set.Icc 0 t) :=
      Real.continuous_exp.continuousOn.mul hx_cont
    have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (fun r : ℝ ↦ Real.exp r * x r i) (Real.exp s * S i s) s := by
      intro s hs
      have hpi :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          s (hx.hasDerivAt hs.1)
      change HasDerivAt (fun r : ℝ ↦ x r i) (wcRHS p (x s) (x (s - τ)) i) s at hpi
      rw [hw i s] at hpi
      convert (Real.hasDerivAt_exp s).mul hpi using 1
      ring
    have hint_S : IntervalIntegrable (fun s ↦ Real.exp s * S i s) MeasureTheory.volume 0 t :=
      (Real.continuous_exp.continuousOn.mul hS_cont).intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint_S
    have hlow : 0 ≤ Real.exp t * x t i := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * S i s :=
        intervalIntegral.integral_nonneg ht fun s _ ↦
          mul_nonneg (Real.exp_pos s).le (hS_bounds i s).1.le
      have h0_nn : 0 ≤ Real.exp 0 * x 0 i := by
        rw [Real.exp_zero, one_mul]; exact hi0.1
      linarith
    have hhigh : Real.exp t * x t i ≤ Real.exp t := by
      have hint_exp : IntervalIntegrable Real.exp MeasureTheory.volume 0 t :=
        Real.continuous_exp.intervalIntegrable 0 t
      have hint_le : ∫ s in (0 : ℝ)..t, Real.exp s * S i s ≤ ∫ s in (0 : ℝ)..t, Real.exp s :=
        intervalIntegral.integral_mono_on ht hint_S hint_exp fun s _ ↦ by
          nlinarith [Real.exp_pos s, (hS_bounds i s).2]
      rw [integral_exp] at hint_le
      have h0_le : Real.exp 0 * x 0 i ≤ Real.exp 0 := by
        rw [Real.exp_zero, one_mul]; exact hi0.2
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    exact ⟨nonneg_of_mul_nonneg_right hlow hexp_pos,
      (mul_le_iff_le_one_right hexp_pos).mp hhigh⟩
  exact fun t ht ↦ ⟨hcomp 0 (by simpa [hx0] using hu0) t ht,
    hcomp 1 (by simpa [hx0] using hv0) t ht⟩

/-- Coordinate swap `(u, v) ↦ (v, u)` on `Fin 2 → ℝ`. -/
@[expose] def swapVec (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ x (Equiv.swap 0 1 i)

@[simp]
lemma swapVec_zero (x : Fin 2 → ℝ) : swapVec x 0 = x 1 := rfl

@[simp]
lemma swapVec_one (x : Fin 2 → ℝ) : swapVec x 1 = x 0 := rfl

lemma swapVec_involutive : Function.Involutive swapVec := by
  intro x
  ext i
  fin_cases i <;> rfl

/-- When `p.IsSymmetric` (`a = d`, `b = c`, `P = Q`), `wcRHS p` commutes with `swapVec`. -/
lemma swapVec_wcRHS {p : WCParams} (hp : p.IsSymmetric) (x xd : Fin 2 → ℝ) :
    swapVec (wcRHS p x xd) = wcRHS p (swapVec x) (swapVec xd) := by
  obtain ⟨had, hbc, hPQ⟩ := (p.isSymmetric_def).mp hp
  ext i
  revert i
  refine forall_fin_two ?_ ?_
  · simp only [swapVec_zero, swapVec_one, wcRHS_zero, wcRHS_one, had, hbc, hPQ]; ring_nf
  · simp only [swapVec_zero, swapVec_one, wcRHS_zero, wcRHS_one, had, hbc, hPQ]; ring_nf

/-- **`u ↔ v` symmetry of symmetric Wilson--Cowan trajectories (`sec:CompBifn`, `fig:2(b)`)**:
when `p.IsSymmetric`, swapping the two population coordinates maps global solutions from initial
history `φ` to global solutions from `swapVec ∘ φ`. -/
theorem isGlobalConstantDelaySol_wcRHS_swap {p : WCParams} (hp : p.IsSymmetric)
    {τ : ℝ} {φ x : ℝ → (Fin 2 → ℝ)}
    (hx : ODE.IsGlobalConstantDelaySol τ (fun _ ↦ wcRHS p) φ x) :
    ODE.IsGlobalConstantDelaySol τ (fun _ ↦ wcRHS p)
      (fun t ↦ swapVec (φ t)) (fun t ↦ swapVec (x t)) := by
  let swapCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := swapVec
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun r u ↦ by ext i; rfl
      cont := continuous_pi fun i ↦ continuous_apply (Equiv.swap 0 1 i) }
  refine ⟨fun t ht ↦ congrArg swapVec (hx.eqOn ht),
    swapCLM.continuous.comp_continuousOn hx.continuousOn, fun t ht ↦ ?_⟩
  have hd := swapCLM.hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
  change HasDerivAt (fun s ↦ swapVec (x s)) (swapVec (wcRHS p (x t) (x (t - τ)))) t at hd
  rw [swapVec_wcRHS hp] at hd
  exact hd

/-- **`u ↔ v` symmetry of the forward Euler map**: when `p.IsSymmetric`, `eulerIterate (wcRHS p)`
commutes with `swapVec` at every grid index `k : ℤ`. -/
theorem eulerIterate_wcRHS_swap {p : WCParams} (hp : p.IsSymmetric)
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin 2 → ℝ)) (k : ℤ) :
    eulerIterate (wcRHS p) τ m (fun t ↦ swapVec (φ t)) k =
      swapVec (eulerIterate (wcRHS p) τ m φ k) := by
  cases k with
  | negSucc j => simp
  | ofNat j =>
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simp
      | succ j =>
        rw [eulerIterate_ofNat_succ, eulerIterate_ofNat_succ, ih j (Nat.lt_succ_self j)]
        have hback :
            eulerIterate (wcRHS p) τ m (fun t ↦ swapVec (φ t)) ((Int.ofNat j : ℤ) - (m : ℤ)) =
              swapVec (eulerIterate (wcRHS p) τ m φ ((Int.ofNat j : ℤ) - (m : ℤ))) := by
          by_cases hle : (Int.ofNat j : ℤ) - (m : ℤ) ≤ 0
          · rw [eulerIterate_nonpos _ _ _ _ hle, eulerIterate_nonpos _ _ _ _ hle]
          · push Not at hle
            have hm : m < j := by
              change 0 < (j : ℤ) - (m : ℤ) at hle
              omega
            have heqIdx : (Int.ofNat j : ℤ) - (m : ℤ) = Int.ofNat (j - m) := by
              change (j : ℤ) - (m : ℤ) = ((j - m : ℕ) : ℤ)
              omega
            rw [heqIdx]
            exact ih (j - m) (by omega)
        rw [hback, ← swapVec_wcRHS hp]
        ext i
        fin_cases i <;> simp

end WilsonCowanProperties

/-! ### 4. First-Order Convergence of the Forward Euler Map (`eqn:EulerMap`, `sec:NumSims`) -/

section EulerConvergence

private lemma continuous_of_lipschitz {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ}
    (hF_lip : ∀ x₁ y₁ x₂ y₂ : Fin n → ℝ, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ F q.1 q.2) := by
  refine Metric.continuous_iff.mpr fun q ε hε ↦ ?_
  let L' : ℝ := max L 1
  have hL'_pos : 0 < L' := by positivity
  refine ⟨ε / (2 * L'), by positivity, fun q' hq' ↦ ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hq'
  rw [dist_eq_norm]
  have hq1 : ‖q'.1 - q.1‖ < ε / (2 * L') := (max_lt_iff.mp hq').1
  have hq2 : ‖q'.2 - q.2‖ < ε / (2 * L') := (max_lt_iff.mp hq').2
  calc ‖F q'.1 q'.2 - F q.1 q.2‖
      ≤ L * (‖q'.1 - q.1‖ + ‖q'.2 - q.2‖) := hF_lip _ _ _ _
    _ ≤ L' * (‖q'.1 - q.1‖ + ‖q'.2 - q.2‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ < L' * (ε / (2 * L') + ε / (2 * L')) := by gcongr
    _ = ε * (L' / L') := by ring
    _ = ε * 1 := by rw [div_self hL'_pos.ne']
    _ = ε := mul_one ε

/-- Uniform Lipschitz bound on `[-τ, T]` for any finite-horizon solution of a globally Lipschitz
autonomous DDE starting from a Lipschitz initial history `φ`. -/
private lemma solution_lipschitzOn_Icc {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ}
    (hF_lip : ∀ x₁ y₁ x₂ y₂ : Fin n → ℝ, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {τ T Lφ : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {φ x : ℝ → (Fin n → ℝ)}
    (hφ_lip : ∀ t₁ ∈ Set.Icc (-τ) 0, ∀ t₂ ∈ Set.Icc (-τ) 0, ‖φ t₁ - φ t₂‖ ≤ Lφ * |t₁ - t₂|)
    (hx : ODE.IsConstantDelaySolOn τ T (fun _ ↦ F) φ x) :
    ∃ Lx : ℝ, 0 ≤ Lx ∧
      ∀ t₁ ∈ Set.Icc (-τ) T, ∀ t₂ ∈ Set.Icc (-τ) T, ‖x t₁ - x t₂‖ ≤ Lx * |t₁ - t₂| := by
  have hF_eval_cont : ContinuousOn (fun s : ℝ ↦ F (x s) (x (s - τ))) (Set.Icc 0 T) := by
    have h1 : ContinuousOn x (Set.Icc 0 T) :=
      hx.continuousOn.mono fun s hs ↦ ⟨by linarith [hτ, hs.1], hs.2⟩
    have h2 : ContinuousOn (fun s : ℝ ↦ x (s - τ)) (Set.Icc 0 T) :=
      hx.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hτ, hs.2]⟩
    exact (continuous_of_lipschitz hF_lip).comp_continuousOn (h1.prodMk h2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_eval_cont
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hlip_0T : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ‖x t₁ - x t₂‖ ≤ M' * |t₁ - t₂| := by
    have hordered : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
        ‖x b - x a‖ ≤ M' * (b - a) := by
      intro a b ha hb hab
      have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha.1 hb.2
      have hint : IntervalIntegrable (fun s : ℝ ↦ F (x s) (x (s - τ)))
          MeasureTheory.volume a b :=
        (hF_eval_cont.mono hsub_ab).intervalIntegrable_of_Icc hab
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hx.continuousOn.mono fun s hs ↦ ⟨by linarith [hτ, (hsub_ab hs).1], (hsub_ab hs).2⟩)
        (fun s hs ↦ hx.hasDerivAt ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩) hint
      rw [← hftc]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M') fun s hs ↦ by
        have hs_cc : s ∈ Set.Icc a b := by
          rw [← Set.uIcc_of_le hab]; exact Set.uIoc_subset_uIcc hs
        exact (hM s (hsub_ab hs_cc)).trans (le_max_left M 0)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
      exact hordered t₁ t₂ ht₁ ht₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hordered t₂ t₁ ht₂ ht₁ h21
  let Lx : ℝ := max (max Lφ M') 0
  have hLx_nn : 0 ≤ Lx := le_max_right _ _
  have hLφ_le : Lφ ≤ Lx := (le_max_left _ _).trans (le_max_left _ _)
  have hM'_le : M' ≤ Lx := (le_max_right _ _).trans (le_max_left _ _)
  have hlip_neg : ∀ t₁ ∈ Set.Icc (-τ) 0, ∀ t₂ ∈ Set.Icc (-τ) 0,
      ‖x t₁ - x t₂‖ ≤ Lx * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [hx.eqOn ht₁, hx.eqOn ht₂]
    exact (hφ_lip t₁ ht₁ t₂ ht₂).trans (mul_le_mul_of_nonneg_right hLφ_le (abs_nonneg _))
  have hlip_pos : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖x t₁ - x t₂‖ ≤ Lx * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦
    (hlip_0T t₁ ht₁ t₂ ht₂).trans (mul_le_mul_of_nonneg_right hM'_le (abs_nonneg _))
  have h0_neg : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have h0_pos : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨Lx, hLx_nn, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ 0 with ht₁0 | ht₁0 <;> rcases le_total t₂ 0 with ht₂0 | ht₂0
  · exact hlip_neg t₁ ⟨ht₁.1, ht₁0⟩ t₂ ⟨ht₂.1, ht₂0⟩
  · have hsplit : |t₁ - 0| + |0 - t₂| = |t₁ - t₂| := by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos ht₁0, abs_of_nonneg ht₂0,
        abs_of_nonpos (sub_nonpos.mpr (ht₁0.trans ht₂0))]; ring
    calc ‖x t₁ - x t₂‖
        = ‖(x t₁ - x 0) + (x 0 - x t₂)‖ := by ring_nf
      _ ≤ ‖x t₁ - x 0‖ + ‖x 0 - x t₂‖ := norm_add_le _ _
      _ ≤ Lx * |t₁ - 0| + Lx * |0 - t₂| :=
          add_le_add (hlip_neg t₁ ⟨ht₁.1, ht₁0⟩ 0 h0_neg) (hlip_pos 0 h0_pos t₂ ⟨ht₂0, ht₂.2⟩)
      _ = Lx * |t₁ - t₂| := by rw [← mul_add, hsplit]
  · have hsplit : |t₁ - 0| + |0 - t₂| = |t₁ - t₂| := by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg ht₁0, abs_of_nonpos ht₂0,
        abs_of_nonneg (sub_nonneg.mpr (ht₂0.trans ht₁0))]; ring
    calc ‖x t₁ - x t₂‖
        = ‖(x t₁ - x 0) + (x 0 - x t₂)‖ := by ring_nf
      _ ≤ ‖x t₁ - x 0‖ + ‖x 0 - x t₂‖ := norm_add_le _ _
      _ ≤ Lx * |t₁ - 0| + Lx * |0 - t₂| :=
          add_le_add (hlip_pos t₁ ⟨ht₁0, ht₁.2⟩ 0 h0_pos) (hlip_neg 0 h0_neg t₂ ⟨ht₂.1, ht₂0⟩)
      _ = Lx * |t₁ - t₂| := by rw [← mul_add, hsplit]
  · exact hlip_pos t₁ ⟨ht₁0, ht₁.2⟩ t₂ ⟨ht₂0, ht₂.2⟩

/-- One-step local truncation error `O(h²)` for the forward Euler discretization (`eqn:EulerMap`).
-/
private lemma eulerIterate_local_truncation_error {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ}
    (hF_lip : ∀ x₁ y₁ x₂ y₂ : Fin n → ℝ, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {τ T Lx : ℝ} (hτ : 0 < τ) (hLx : 0 ≤ Lx)
    {φ x : ℝ → (Fin n → ℝ)}
    (hx : ODE.IsConstantDelaySolOn τ T (fun _ ↦ F) φ x)
    (hx_lip : ∀ t₁ ∈ Set.Icc (-τ) T, ∀ t₂ ∈ Set.Icc (-τ) T, ‖x t₁ - x t₂‖ ≤ Lx * |t₁ - t₂|)
    {m k : ℕ} (hm : 1 ≤ m) (hkT : ((k + 1 : ℕ) : ℝ) * (τ / (m : ℝ)) ≤ T) :
    let h := τ / (m : ℝ)
    ‖x (((k + 1 : ℕ) : ℝ) * h) -
      (x ((k : ℝ) * h) + h • F (x ((k : ℝ) * h)) (x (((k : ℤ) - (m : ℤ) : ℝ) * h)))‖ ≤
      (2 * max L 0 * Lx) * h ^ 2 := by
  intro h
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := div_pos hτ hm_pos
  have hmh : (m : ℝ) * h = τ := mul_div_cancel₀ τ hm_pos.ne'
  set t₀ : ℝ := (k : ℝ) * h
  set t₁ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have ht₁_sub : t₁ - t₀ = h := by dsimp only [t₀, t₁]; push_cast; ring
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have ht₀_lt : t₀ < t₁ := by linarith
  have hdel_eq : t₀ - τ = ((k : ℤ) - (m : ℤ) : ℝ) * h := by
    dsimp only [t₀]; rw [← hmh]; simp only [Int.cast_natCast]; ring
  have hsub_0T : Set.Icc t₀ t₁ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨ht₀_nn.trans hs.1, hs.2.trans hkT⟩
  have hintF : IntervalIntegrable (fun s : ℝ ↦ F (x s) (x (s - τ)))
      MeasureTheory.volume t₀ t₁ := by
    have h1 : ContinuousOn x (Set.Icc t₀ t₁) :=
      hx.continuousOn.mono fun s hs ↦ ⟨by linarith [hτ, (hsub_0T hs).1], (hsub_0T hs).2⟩
    have h2 : ContinuousOn (fun s : ℝ ↦ x (s - τ)) (Set.Icc t₀ t₁) :=
      hx.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [(hsub_0T hs).1], by linarith [hτ, (hsub_0T hs).2]⟩
    have hcomp := (continuous_of_lipschitz hF_lip).comp_continuousOn (h1.prodMk h2)
    exact hcomp.intervalIntegrable_of_Icc ht₀_lt.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀_lt.le
    (hx.continuousOn.mono fun s hs ↦ ⟨by linarith [hτ, (hsub_0T hs).1], (hsub_0T hs).2⟩)
    (fun s hs ↦ hx.hasDerivAt ⟨ht₀_nn.trans_lt hs.1, hs.2.trans_le hkT⟩) hintF
  set c : Fin n → ℝ := F (x t₀) (x (t₀ - τ))
  have hc_int : h • c = ∫ _ in t₀..t₁, c := by
    rw [intervalIntegral.integral_const, ht₁_sub]
  rw [← hdel_eq, show x t₁ - (x t₀ + h • c) = (x t₁ - x t₀) - h • c by abel,
    ← hftc, hc_int, ← intervalIntegral.integral_sub hintF intervalIntegrable_const]
  let L' : ℝ := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  have hintegrand : ∀ s ∈ Set.uIoc t₀ t₁, ‖F (x s) (x (s - τ)) - c‖ ≤ (2 * L' * Lx) * h := by
    intro s hs
    have hs_cc : s ∈ Set.Icc t₀ t₁ := by
      rw [← Set.uIcc_of_le ht₀_lt.le]; exact Set.uIoc_subset_uIcc hs
    have hs_mem : s ∈ Set.Icc (-τ) T := ⟨by linarith [hτ, (hsub_0T hs_cc).1], (hsub_0T hs_cc).2⟩
    have ht₀_mem : t₀ ∈ Set.Icc (-τ) T := ⟨by linarith [hτ, ht₀_nn], ht₀_lt.le.trans hkT⟩
    have hsdel_mem : s - τ ∈ Set.Icc (-τ) T :=
      ⟨by linarith [(hsub_0T hs_cc).1], by linarith [hτ, (hsub_0T hs_cc).2]⟩
    have ht₀del_mem : t₀ - τ ∈ Set.Icc (-τ) T :=
      ⟨by linarith [ht₀_nn], by linarith [hτ, ht₀_lt.le.trans hkT]⟩
    have hst : |s - t₀| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs_cc.1)]; linarith [hs_cc.2, ht₁_sub]
    have hst_del : |(s - τ) - (t₀ - τ)| ≤ h := by
      simpa only [sub_sub_sub_cancel_right] using hst
    calc ‖F (x s) (x (s - τ)) - F (x t₀) (x (t₀ - τ))‖
        ≤ L * (‖x s - x t₀‖ + ‖x (s - τ) - x (t₀ - τ)‖) := hF_lip _ _ _ _
      _ ≤ L' * (‖x s - x t₀‖ + ‖x (s - τ) - x (t₀ - τ)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ L' * (Lx * |s - t₀| + Lx * |(s - τ) - (t₀ - τ)|) := by
          gcongr
          · exact hx_lip s hs_mem t₀ ht₀_mem
          · exact hx_lip (s - τ) hsdel_mem (t₀ - τ) ht₀del_mem
      _ ≤ L' * (Lx * h + Lx * h) := by gcongr
      _ = (2 * L' * Lx) * h := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand
  rw [abs_of_nonneg (sub_nonneg.mpr ht₀_lt.le), ht₁_sub] at hnorm
  calc ‖∫ s in t₀..t₁, (F (x s) (x (s - τ)) - c)‖
      ≤ ((2 * L' * Lx) * h) * h := hnorm
    _ = (2 * L' * Lx) * h ^ 2 := by ring

/-- **First-order convergence of the forward Euler map (`eqn:EulerMap`, `sec:NumSims`)**:
for any globally Lipschitz autonomous right-hand side `F`, positive delay `0 < τ`, horizon `0 ≤ T`,
Lipschitz initial history `φ` on `[-τ, 0]`, and finite-horizon solution `x` on `[-τ, T]`, there
exists a constant `C ≥ 0` (independent of the step count `m ≥ 1` and step index `k`) such that
`‖eulerIterate F τ m φ (Int.ofNat k) - x (k * (τ / m))‖ ≤ C * (τ / m)` whenever
`k * (τ / m) ≤ T`. -/
theorem eulerIterate_convergence {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {L : ℝ}
    (hF_lip : ∀ x₁ y₁ x₂ y₂ : Fin n → ℝ, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {τ T Lφ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    {φ x : ℝ → (Fin n → ℝ)}
    (hφ_lip : ∀ t₁ ∈ Set.Icc (-τ) 0, ∀ t₂ ∈ Set.Icc (-τ) 0, ‖φ t₁ - φ t₂‖ ≤ Lφ * |t₁ - t₂|)
    (hx : ODE.IsConstantDelaySolOn τ T (fun _ ↦ F) φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, (k : ℝ) * (τ / (m : ℝ)) ≤ T →
      ‖eulerIterate F τ m φ (Int.ofNat k) - x ((k : ℝ) * (τ / (m : ℝ)))‖ ≤
        C * (τ / (m : ℝ)) := by
  obtain ⟨Lx, hLx_nn, hx_lip⟩ := solution_lipschitzOn_Icc hF_lip hτ.le hT hφ_lip hx
  let L' : ℝ := max L 0
  have hL'_nn : 0 ≤ L' := le_max_right _ _
  let Cloc : ℝ := 2 * L' * Lx
  have hCloc_nn : 0 ≤ Cloc := by positivity
  refine ⟨Real.exp (2 * L' * T) * Cloc * T, by positivity, fun m hm k hkT ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := τ / (m : ℝ)
  have hh_pos : 0 < h := div_pos hτ hm_pos
  have hmh : (m : ℝ) * h = τ := mul_div_cancel₀ τ hm_pos.ne'
  let e : ℕ → ℝ := fun j ↦ ‖eulerIterate F τ m φ (Int.ofNat j) - x ((j : ℝ) * h)‖
  let E : ℕ → ℝ := fun j ↦ Finset.sup' (Finset.Iic j) Finset.nonempty_Iic e
  have he_le_E : ∀ j : ℕ, e j ≤ E j := fun j ↦
    Finset.le_sup' (f := e) (Finset.mem_Iic.mpr le_rfl)
  have hE0 : E 0 = 0 := by
    have h0 : Finset.Iic (0 : ℕ) = {0} := rfl
    simp only [E, h0, Finset.sup'_singleton, e, Int.ofNat_eq_natCast, Nat.cast_zero, zero_mul,
      eulerIterate_zero]
    rw [hx.apply_zero hτ.le, sub_self, norm_zero]
  have hE_step : ∀ j < k, E (j + 1) ≤ (1 + 2 * L' * h) * E j + Cloc * h ^ 2 := by
    intro j hjk
    have hj1_T : ((j + 1 : ℕ) : ℝ) * h ≤ T := by
      have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      exact (mul_le_mul_of_nonneg_right hle hh_pos.le).trans hkT
    have hdel_err :
        ‖eulerIterate F τ m φ ((Int.ofNat j : ℤ) - (m : ℤ)) -
          x (((j : ℤ) - (m : ℤ) : ℝ) * h)‖ ≤ E j := by
      by_cases hjm : j < m
      · have hle0 : (Int.ofNat j : ℤ) - (m : ℤ) ≤ 0 := by
          change (j : ℤ) - (m : ℤ) ≤ 0; omega
        have hcast_eq : (((Int.ofNat j : ℤ) - (m : ℤ) : ℤ) : ℝ) = (j : ℝ) - (m : ℝ) := by simp
        have hcast_rhs : ((j : ℤ) - (m : ℤ) : ℝ) = (j : ℝ) - (m : ℝ) := by simp
        rw [eulerIterate_nonpos F τ m φ hle0, hcast_eq, hcast_rhs]
        have hmem_neg : ((j : ℝ) - (m : ℝ)) * h ∈ Set.Icc (-τ) 0 := by
          constructor
          · have hge : -(m : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
              linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
            calc -τ = (-(m : ℝ)) * h := by linarith
              _ ≤ ((j : ℝ) - (m : ℝ)) * h := mul_le_mul_of_nonneg_right hge hh_pos.le
          · have hle : (j : ℝ) - (m : ℝ) ≤ 0 := by
              linarith [show (j : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hjm.le]
            exact mul_nonpos_of_nonpos_of_nonneg hle hh_pos.le
        rw [hx.eqOn hmem_neg, sub_self, norm_zero]
        exact (norm_nonneg _).trans (he_le_E j)
      · have hmle : m ≤ j := Nat.le_of_not_lt hjm
        have heqIdx : (Int.ofNat j : ℤ) - (m : ℤ) = Int.ofNat (j - m) := by
          change (j : ℤ) - (m : ℤ) = ((j - m : ℕ) : ℤ); omega
        have hcast_sub : ((j : ℤ) - (m : ℤ) : ℝ) = ((j - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub hmle]; simp
        rw [heqIdx, hcast_sub]
        exact (he_le_E (j - m)).trans
          (Finset.sup'_mono (f := e) (Finset.Iic_subset_Iic.mpr (Nat.sub_le j m))
            Finset.nonempty_Iic)
    have htrunc := eulerIterate_local_truncation_error hF_lip hτ hLx_nn hx hx_lip hm hj1_T
    dsimp only at htrunc
    set y_j := eulerIterate F τ m φ (Int.ofNat j)
    set y_jm := eulerIterate F τ m φ ((Int.ofNat j : ℤ) - (m : ℤ))
    set x_j := x ((j : ℝ) * h)
    set x_jm := x (((j : ℤ) - (m : ℤ) : ℝ) * h)
    set x_j1 := x (((j + 1 : ℕ) : ℝ) * h)
    have he_j1 : e (j + 1) ≤ (1 + 2 * L' * h) * E j + Cloc * h ^ 2 := by
      have hy_j1 : eulerIterate F τ m φ (Int.ofNat (j + 1)) = y_j + h • F y_j y_jm :=
        eulerIterate_ofNat_succ F τ m φ j
      have hdecomp : y_j + h • F y_j y_jm - x_j1 =
          (y_j - x_j) + h • (F y_j y_jm - F x_j x_jm) -
            (x_j1 - (x_j + h • F x_j x_jm)) := by
        rw [smul_sub]; abel
      have hF_diff : ‖F y_j y_jm - F x_j x_jm‖ ≤ L' * (E j + E j) := by
        calc ‖F y_j y_jm - F x_j x_jm‖
            ≤ L * (‖y_j - x_j‖ + ‖y_jm - x_jm‖) := hF_lip _ _ _ _
          _ ≤ L' * (‖y_j - x_j‖ + ‖y_jm - x_jm‖) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ L' * (E j + E j) := by gcongr; exact he_le_E j
      calc e (j + 1)
          = ‖y_j + h • F y_j y_jm - x_j1‖ := by simp only [e, hy_j1, x_j1, h]
        _ = ‖(y_j - x_j) + h • (F y_j y_jm - F x_j x_jm) -
              (x_j1 - (x_j + h • F x_j x_jm))‖ := by rw [hdecomp]
        _ ≤ ‖(y_j - x_j) + h • (F y_j y_jm - F x_j x_jm)‖ +
              ‖x_j1 - (x_j + h • F x_j x_jm)‖ := norm_sub_le _ _
        _ ≤ ‖y_j - x_j‖ + ‖h • (F y_j y_jm - F x_j x_jm)‖ +
              ‖x_j1 - (x_j + h • F x_j x_jm)‖ := by gcongr; exact norm_add_le _ _
        _ = e j + h * ‖F y_j y_jm - F x_j x_jm‖ +
              ‖x_j1 - (x_j + h • F x_j x_jm)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
        _ ≤ E j + h * (L' * (E j + E j)) + Cloc * h ^ 2 := by gcongr; exact he_le_E j
        _ = (1 + 2 * L' * h) * E j + Cloc * h ^ 2 := by ring
    have hEj_nn : 0 ≤ E j := (norm_nonneg _).trans (he_le_E j)
    have hEj_le : E j ≤ (1 + 2 * L' * h) * E j + Cloc * h ^ 2 := by
      have : 0 ≤ 2 * L' * h * E j + Cloc * h ^ 2 := by positivity
      linarith
    have hIic_succ : Finset.Iic (j + 1) = insert (j + 1) (Finset.Iic j) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    simp only [E, hIic_succ]
    rw [Finset.sup'_insert (H := Finset.nonempty_Iic)]
    exact max_le he_j1 hEj_le
  have hgron := discrete_gronwall_step_affine_exp (E := E) (a := 2 * L' * h) (b := Cloc * h ^ 2)
    (M := k) (by rw [hE0]) (by positivity) (by positivity) hE_step k le_rfl
  rw [hE0, zero_add] at hgron
  have hexp_le : Real.exp ((k : ℝ) * (2 * L' * h)) ≤ Real.exp (2 * L' * T) := by
    apply Real.exp_le_exp.mpr
    have hkh : (k : ℝ) * h ≤ T := hkT
    nlinarith
  have hrem_le : (k : ℝ) * (Cloc * h ^ 2) ≤ Cloc * T * h := by
    have hkh : (k : ℝ) * h ≤ T := hkT
    calc (k : ℝ) * (Cloc * h ^ 2)
        = Cloc * ((k : ℝ) * h) * h := by ring
      _ ≤ Cloc * T * h := by gcongr
  calc e k
      ≤ E k := he_le_E k
    _ ≤ Real.exp ((k : ℝ) * (2 * L' * h)) * ((k : ℝ) * (Cloc * h ^ 2)) := hgron
    _ ≤ Real.exp (2 * L' * T) * (Cloc * T * h) := by gcongr
    _ = (Real.exp (2 * L' * T) * Cloc * T) * h := by ring

/-- **First-order convergence of the forward Euler map for the Wilson--Cowan model (`sec:NumSims`)
**: specialization of `eulerIterate_convergence` to `F = wcRHS p`. -/
theorem eulerIterate_wcRHS_convergence (p : WCParams)
    {τ T Lφ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    {φ x : ℝ → (Fin 2 → ℝ)}
    (hφ_lip : ∀ t₁ ∈ Set.Icc (-τ) 0, ∀ t₂ ∈ Set.Icc (-τ) 0, ‖φ t₁ - φ t₂‖ ≤ Lφ * |t₁ - t₂|)
    (hx : ODE.IsConstantDelaySolOn τ T (fun _ ↦ wcRHS p) φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, (k : ℝ) * (τ / (m : ℝ)) ≤ T →
      ‖eulerIterate (wcRHS p) τ m φ (Int.ofNat k) - x ((k : ℝ) * (τ / (m : ℝ)))‖ ≤
        C * (τ / (m : ℝ)) :=
  eulerIterate_convergence (wcRHS p) (wcRHS_lipschitz p) hτ hT hφ_lip hx

end EulerConvergence

end Papers.arxiv_2610_36920
