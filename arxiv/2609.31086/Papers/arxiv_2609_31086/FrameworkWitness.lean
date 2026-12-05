module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.Framework

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Concrete Non-Degenerate Witness for the Unified SPPID Framework

Concrete `n = 2, p = 1, m = 1` witness verifying non-diagonal Riemannian metric structure, active
KKT equilibrium, off-equilibrium augmented-Lagrangian primal–dual gradient-flow equivalence, and
dual-orthant forward invariance for the unified SPPID framework (`Framework.lean`).
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

private lemma hasGradientAt_witnessF (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + Real.exp (y 1) - y 1)
      (WithLp.toLp 2 ![x 0 - 1, Real.exp (x 1) - 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := x)
  have htot := (((h0.sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).add (h1.exp.sub h1)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, EuclideanSpace.proj, PiLp.proj_apply]
    ring)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Nat.add_one_sub_one,
    pow_one, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma hasGradientAt_witnessH0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0 + y 1 - 1) : EuclideanSpace ℝ (Fin 1)) 0)
      (WithLp.toLp 2 ![1, 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := x)
  refine ((h0.add h1).sub_const 1).congr_fderiv ?_
  ext v
  change v 0 + v 1 = ⟪WithLp.toLp 2 ![1, 1], v⟫
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma hasGradientAt_witnessG0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (y 0) - 1) : EuclideanSpace ℝ (Fin 1)) 0)
      (WithLp.toLp 2 ![Real.exp (x 0), 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)
  refine (h0.exp.sub_const 1).congr_fderiv ?_
  ext v
  change Real.exp (x 0) * v 0 = ⟪WithLp.toLp 2 ![Real.exp (x 0), 0], v⟫
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Concrete nontrivial `Fin 2 × Fin 1 × Fin 1` witness on a coupled quadratic-exponential
problem `min (1/2)(x₀ - 1)² + exp(x₁) - x₁` s.t. `x₀ + x₁ = 1`, `exp(x₀) - 1 ≤ 0`:
verifies a non-diagonal Riemannian metric `M(x)` (`M 0 1 ≠ 0`), an active nontrivial KKT
equilibrium `(x⋆, ν⋆, ξ⋆)` with `ν⋆ = 1 - exp 1 ≠ 0` and `ξ⋆ = exp 1 > 0`, the exact
augmented-Lagrangian gradient-flow identity at an off-equilibrium point, and forward invariance
of `nonnegOrthant 1` along a smooth time-varying trajectory. -/
theorem sppid_framework_witness_fin2_fin1_fin1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + Real.exp (y 1) - y 1
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun y ↦
      WithLp.toLp 2 (fun _ ↦ y 0 + y 1 - 1)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun y ↦
      WithLp.toLp 2 (fun _ ↦ Real.exp (y 0) - 1)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let νStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 - Real.exp 1]
    let ξStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.exp 1]
    let xOff : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let νOff : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ξOff : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xTraj : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-1, Real.cos t]
    let ξTraj : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp (-t)]
    sppidMetricMatrix h 1 xStar 0 1 ≠ 0 ∧
      (sppidMetricMatrix h 1 xStar).PosDef ∧
      sppidField f h g 1 1 1 1 1 (sppidPack xStar νStar ξStar) = 0 ∧
      IsKKT f h g xStar νStar ξStar ∧
      νStar 0 ≠ 0 ∧ 0 < ξStar 0 ∧
      sppidField f h g 1 1 1 1 1 (sppidPack xOff νOff ξOff) ≠ 0 ∧
      sppidPrimalField f h g 1 1 1 xOff νOff ξOff =
        -(sppidMetricMatrix h 1 xOff)⁻¹.toEuclideanLin
          (gradient (fun y ↦ augLagrangian f h g 1 1 y νOff ξOff) xOff) ∧
      (∀ t ≥ 0, HasDerivWithinAt ξTraj
        (antiWindupIneqField g 1 1 (xTraj t) (ξTraj t)) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, ξTraj t ∈ nonnegOrthant 1) := by
  intro f h g xStar νStar ξStar xOff νOff ξOff xTraj ξTraj
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦
    (hasGradientAt_witnessF x).differentiableAt
  have hh_diff : ∀ x, DifferentiableAt ℝ h x := fun x ↦ by
    have hpi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fun _ : Fin 1 ↦ h y 0) x :=
      differentiableAt_pi.mpr fun _ ↦ (hasGradientAt_witnessH0 x).differentiableAt
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
      x hpi
  have hg_diff : ∀ x, DifferentiableAt ℝ g x := fun x ↦ by
    have hpi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fun _ : Fin 1 ↦ g y 0) x :=
      differentiableAt_pi.mpr fun _ ↦ (hasGradientAt_witnessG0 x).differentiableAt
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
      x hpi
  have hgradH : gradient (fun y ↦ h y 0) xStar = WithLp.toLp 2 ![1, 1] :=
    (hasGradientAt_witnessH0 xStar).gradient
  have hM_entry : sppidMetricMatrix h 1 xStar 0 1 = 1 := by
    simp [sppidMetricMatrix_def, jacobianMatrix_apply, hgradH, Matrix.mul_apply]
  have hM_ne : sppidMetricMatrix h 1 xStar 0 1 ≠ 0 := by rw [hM_entry]; norm_num
  have hM_pd : (sppidMetricMatrix h 1 xStar).PosDef :=
    sppidMetricMatrix_posDef h zero_le_one xStar
  have hkkt : IsKKT f h g xStar νStar ξStar := by
    rw [isKKT_iff]
    have hgradF : gradient f xStar = WithLp.toLp 2 ![xStar 0 - 1, Real.exp (xStar 1) - 1] :=
      (hasGradientAt_witnessF xStar).gradient
    have hgradG : gradient (fun y ↦ g y 0) xStar = WithLp.toLp 2 ![Real.exp (xStar 0), 0] :=
      (hasGradientAt_witnessG0 xStar).gradient
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      rw [PiLp.add_apply, PiLp.add_apply, jacobianMatrix_transpose_toEuclideanLin_eq_sum,
        jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
        hgradF, hgradH, hgradG]
      fin_cases i
      · simp [xStar, νStar, ξStar]; ring
      · simp [xStar, νStar, ξStar]
    · ext i; fin_cases i; simp [h, xStar]
    · intro j; fin_cases j; simp [g, xStar]
    · intro j; fin_cases j; simp [ξStar, (Real.exp_pos 1).le]
    · intro j; fin_cases j; simp [g, xStar]
  have hsppid_eq0 : sppidField f h g 1 1 1 1 1 (sppidPack xStar νStar ξStar) = 0 :=
    (sppidPack_eq_zero_iff_isKKT f h g one_pos zero_le_one one_pos one_pos
      xStar νStar ξStar).mpr hkkt
  have hnu_ne : νStar 0 ≠ 0 := by
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    simp [νStar]; linarith
  have hxi_pos : 0 < ξStar 0 := by simp [ξStar, Real.exp_pos 1]
  have hoff_ne : sppidField f h g 1 1 1 1 1 (sppidPack xOff νOff ξOff) ≠ 0 := by
    intro h0
    have hk := (sppidPack_eq_zero_iff_isKKT f h g one_pos zero_le_one one_pos
      one_pos xOff νOff ξOff).mp h0
    have hg0 := hk.2.2.1 0
    simp only [g, xOff] at hg0
    change Real.exp 1 - 1 ≤ 0 at hg0
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hflow_off := sppidPrimalField_eq_neg_metric_inv_gradient (kPeq := 1) (kDeq := 1)
    one_ne_zero νOff ξOff (hf_diff xOff) (hh_diff xOff) (hg_diff xOff)
  have htraj_deriv : ∀ t ≥ 0, HasDerivWithinAt ξTraj
      (antiWindupIneqField g 1 1 (xTraj t) (ξTraj t)) (Set.Ici 0) t := by
    intro t ht
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hξ_eq : ξTraj = fun r ↦ ((1 / 2 : ℝ) * Real.exp (-r)) • e₀ := by
      ext r j; fin_cases j; simp [ξTraj, e₀]
    have hder : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.exp (-r))
        (-((1 / 2 : ℝ) * Real.exp (-t))) t :=
      (((hasDerivAt_id t).neg.exp).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    have hvec := (hder.smul_const e₀).hasDerivWithinAt (s := Set.Ici 0)
    rw [← hξ_eq] at hvec
    have hlt_zero : (1 / 2 : ℝ) * Real.exp (-t) + (Real.exp (-1) - 1) ≤ 0 := by
      have hexp_t : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 1) (by positivity)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      linarith
    refine hvec.congr_deriv ?_
    ext j; fin_cases j
    simp only [antiWindupIneqField_apply, one_mul, g, xTraj, ξTraj, e₀, PiLp.smul_apply,
      smul_eq_mul]
    change -((1 / 2 : ℝ) * Real.exp (-t)) * 1 =
      max ((1 / 2 : ℝ) * Real.exp (-t) + (Real.exp (-1) - 1)) 0 -
        (1 / 2 : ℝ) * Real.exp (-t)
    rw [max_eq_right hlt_zero, zero_sub, mul_one]
  have htraj_inv : ∀ t ≥ 0, ξTraj t ∈ nonnegOrthant 1 :=
    forward_invariance_dual_orthant g zero_le_one (fun j ↦ by simp [ξTraj]) htraj_deriv
  exact ⟨hM_ne, hM_pd, hsppid_eq0, hkkt, hnu_ne, hxi_pos, hoff_ne, hflow_off,
    htraj_deriv, htraj_inv⟩

end
end Papers.arxiv_2609_31086
