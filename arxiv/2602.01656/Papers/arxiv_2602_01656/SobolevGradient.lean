module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.Defs
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Gradient Method and Convergence Analysis for `arxiv-2602.01656`

This module formalizes Section 4 (*Numerical Approximation via Sobolev Gradient Method*) of
Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion coefficient recovery*
(`arXiv:2602.01656v1`), under standard Lean axioms:

1. The `μ`-weighted `H¹(Ω)` inner product `weightedH1Form` (`eq:mu_weighted_inner_product`) and
   its coercivity, boundedness, and symmetry properties.
2. Existence, uniqueness, linearity, stability, and Lipschitz continuity of the `H¹`-Sobolev
   gradient `sobolevGrad` (`eq:Sobolev_gradient_unreg`).
3. Algorithm 1 iterates (`alg:H1_grad_descent_unreg`, `eq:H1_gradient_update_unreg`) and the two
   Tikhonov-regularized Sobolev-gradient updates (`eq:H1_gradient_update_with_Tikhonov`,
   `eq:H1_gradient_update_plus_Tikhonov`).
4. Proposition 4.1 (`prop:grad_descent_convergence_unreg`): monotone descent, the repaired squared
   stationarity bound, and a compiling counterexample on the Euclidean unit disk `B(0, 1) ⊂ ℝ²`
   refuting the literal unsquared bound in `main.tex:1370`.
5. The strong-monotonicity error estimate (`main.tex:1404-1407`).
6. Remark 4.3 (`rem:coercivity_condition_for_the_Sobolev_gradient`): existence and uniqueness of a
   minimizer on a closed convex set, Nesterov co-coercivity, and linear convergence at rate
   `(1 - t * κ)^k` for both unconstrained and projected Sobolev-gradient descent.
7. Proposition 4.4 (`prop:strong_monotonicity_of_the_Sobolev_gradient`): `H¹`-strong monotonicity
   of the `μ`-weighted Sobolev gradient from `L²`-strong monotonicity on finite-dimensional subsets.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. The `μ`-Weighted `H¹(Ω)` Inner Product -/

section WeightedH1Form

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `μ`-weighted `H¹(Ω)` bilinear form
`(φ, ψ)_{μ,Ω} := μ (∇φ, ∇ψ)_{0,Ω} + (φ, ψ)_{0,Ω}` (`eq:mu_weighted_inner_product`). -/
def weightedH1Form (μ : ℝ) : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  μ • TauCeti.PDE.dirichletEnergyForm Ω +
    ((innerSL ℝ (E := L2Domain Ω)).bilinearComp
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :
      RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ)

/-- Evaluation formula for `weightedH1Form`. -/
@[simp]
theorem weightedH1Form_apply (μ : ℝ) (φ ψ : RealH1 Ω) :
    weightedH1Form μ φ ψ =
      μ * ⟪TauCeti.W1p.gradient φ, TauCeti.W1p.gradient ψ⟫_ℝ +
        ⟪TauCeti.W1p.value φ, TauCeti.W1p.value ψ⟫_ℝ := by
  simp only [weightedH1Form, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, TauCeti.PDE.dirichletEnergyForm_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, TauCeti.W1p.valueL_apply]

/-- Symmetry of the `μ`-weighted `H¹(Ω)` inner product. -/
theorem weightedH1Form_symm (μ : ℝ) (φ ψ : RealH1 Ω) :
    weightedH1Form μ φ ψ = weightedH1Form μ ψ φ := by
  simp only [weightedH1Form_apply, real_inner_comm]

/-- Diagonal formula `(φ, φ)_{μ,Ω} = μ ‖∇φ‖_{0,Ω}² + ‖φ‖_{0,Ω}²`. -/
theorem weightedH1Form_self (μ : ℝ) (φ : RealH1 Ω) :
    weightedH1Form μ φ φ =
      μ * ‖TauCeti.W1p.gradient φ‖ ^ 2 + ‖TauCeti.W1p.value φ‖ ^ 2 := by
  rw [weightedH1Form_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- For `μ = 1`, `weightedH1Form 1` coincides with the standard `H¹(Ω)` inner product. -/
theorem weightedH1Form_one_eq_inner (φ ψ : RealH1 Ω) :
    weightedH1Form 1 φ ψ = ⟪φ, ψ⟫_ℝ := by
  rw [weightedH1Form_apply, one_mul, inner_realH1_eq, add_comm]

/-- Coercivity lower bound `min 1 μ * ‖φ‖² ≤ weightedH1Form μ φ φ`. -/
theorem weightedH1Form_ge_min_mul_norm_sq (μ : ℝ) (φ : RealH1 Ω) :
    min 1 μ * ‖φ‖ ^ 2 ≤ weightedH1Form μ φ φ := by
  rw [weightedH1Form_self, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left (1 : ℝ) μ, min_le_right (1 : ℝ) μ,
    sq_nonneg ‖TauCeti.W1p.value φ‖, sq_nonneg ‖TauCeti.W1p.gradient φ‖]

/-- Quadratic upper bound `weightedH1Form μ φ φ ≤ max 1 μ * ‖φ‖²`. -/
theorem weightedH1Form_le_max_mul_norm_sq (μ : ℝ) (φ : RealH1 Ω) :
    weightedH1Form μ φ φ ≤ max 1 μ * ‖φ‖ ^ 2 := by
  rw [weightedH1Form_self, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [le_max_left (1 : ℝ) μ, le_max_right (1 : ℝ) μ,
    sq_nonneg ‖TauCeti.W1p.value φ‖, sq_nonneg ‖TauCeti.W1p.gradient φ‖]

/-- Sharp bilinear Cauchy--Schwarz bound `|weightedH1Form μ φ ψ| ≤ max 1 μ * ‖φ‖ * ‖ψ‖` for
`0 < μ`. -/
theorem abs_weightedH1Form_le {μ : ℝ} (hμ : 0 < μ) (φ ψ : RealH1 Ω) :
    |weightedH1Form μ φ ψ| ≤ max 1 μ * ‖φ‖ * ‖ψ‖ := by
  have hcs2 :
      ‖TauCeti.W1p.gradient φ‖ * ‖TauCeti.W1p.gradient ψ‖ +
          ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.value ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))
    rw [mul_pow, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq ψ]
    nlinarith [sq_nonneg (‖TauCeti.W1p.gradient φ‖ * ‖TauCeti.W1p.value ψ‖ -
      ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.gradient ψ‖)]
  have hmax_pos : 0 ≤ max (1 : ℝ) μ := zero_le_one.trans (le_max_left 1 μ)
  calc
    |weightedH1Form μ φ ψ|
      = |μ * ⟪TauCeti.W1p.gradient φ, TauCeti.W1p.gradient ψ⟫_ℝ +
          ⟪TauCeti.W1p.value φ, TauCeti.W1p.value ψ⟫_ℝ| := by rw [weightedH1Form_apply]
    _ ≤ μ * |⟪TauCeti.W1p.gradient φ, TauCeti.W1p.gradient ψ⟫_ℝ| +
          |⟪TauCeti.W1p.value φ, TauCeti.W1p.value ψ⟫_ℝ| :=
        (abs_add_le (μ * ⟪TauCeti.W1p.gradient φ, TauCeti.W1p.gradient ψ⟫_ℝ)
          ⟪TauCeti.W1p.value φ, TauCeti.W1p.value ψ⟫_ℝ).trans_eq
          (by rw [abs_mul, abs_of_pos hμ])
    _ ≤ μ * (‖TauCeti.W1p.gradient φ‖ * ‖TauCeti.W1p.gradient ψ‖) +
          ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.value ψ‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hμ.le)
          (abs_real_inner_le_norm _ _)
    _ ≤ max 1 μ * (‖TauCeti.W1p.gradient φ‖ * ‖TauCeti.W1p.gradient ψ‖ +
          ‖TauCeti.W1p.value φ‖ * ‖TauCeti.W1p.value ψ‖) := by
        nlinarith [le_max_left (1 : ℝ) μ, le_max_right (1 : ℝ) μ,
          mul_nonneg (norm_nonneg (TauCeti.W1p.gradient φ)) (norm_nonneg (TauCeti.W1p.gradient ψ)),
          mul_nonneg (norm_nonneg (TauCeti.W1p.value φ)) (norm_nonneg (TauCeti.W1p.value ψ))]
    _ ≤ max 1 μ * (‖φ‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left hcs2 hmax_pos
    _ = max 1 μ * ‖φ‖ * ‖ψ‖ := by ring

private lemma weightedH1Form_sub_left (μ : ℝ) (u v φ : RealH1 Ω) :
    weightedH1Form μ (u - v) φ = weightedH1Form μ u φ - weightedH1Form μ v φ := by
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]

/-- For `0 < μ`, `weightedH1Form μ` is coercive on `RealH1 Ω`. -/
theorem isCoercive_weightedH1Form {μ : ℝ} (hμ : 0 < μ) :
    IsCoercive (weightedH1Form (Ω := Ω) μ) :=
  ⟨min 1 μ, lt_min one_pos hμ, fun φ ↦ by
    rw [mul_assoc, ← sq]
    exact weightedH1Form_ge_min_mul_norm_sq μ φ⟩

end WeightedH1Form

/-! ### 2. The `H¹`-Sobolev Gradient Operator -/

section SobolevGradientOp

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The continuous linear Riesz operator `(H¹(Ω))^* →L[ℝ] H¹(Ω)` with respect to the
`μ`-weighted inner product `weightedH1Form μ`. -/
def sobolevGradL {μ : ℝ} (hμ : 0 < μ) : StrongDual ℝ (RealH1 Ω) →L[ℝ] RealH1 Ω :=
  ((isCoercive_weightedH1Form (Ω := Ω) hμ).continuousLinearEquivOfBilin.symm.toContinuousLinearMap
    ).comp
      (InnerProductSpace.toDual ℝ (RealH1 Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The `μ`-weighted `H¹`-Sobolev gradient `∇_{H¹}` of a continuous linear functional
`L ∈ (H¹(Ω))^*` (`eq:Sobolev_gradient_unreg`). -/
def sobolevGrad {μ : ℝ} (hμ : 0 < μ) (L : StrongDual ℝ (RealH1 Ω)) : RealH1 Ω :=
  sobolevGradL hμ L

/-- Defining variational identity `(sobolevGrad hμ L, φ)_{μ,Ω} = L φ`
(`eq:Sobolev_gradient_unreg`). -/
theorem sobolevGrad_spec {μ : ℝ} (hμ : 0 < μ) (L : StrongDual ℝ (RealH1 Ω)) (φ : RealH1 Ω) :
    weightedH1Form μ (sobolevGrad hμ L) φ = L φ := by
  let E := (isCoercive_weightedH1Form (Ω := Ω) hμ).continuousLinearEquivOfBilin
  have h1 : weightedH1Form μ (sobolevGrad hμ L) φ = ⟪E (sobolevGrad hμ L), φ⟫_ℝ :=
    ((isCoercive_weightedH1Form (Ω := Ω) hμ).continuousLinearEquivOfBilin_apply _ φ).symm
  have h2 : E (sobolevGrad hμ L) = (InnerProductSpace.toDual ℝ (RealH1 Ω)).symm L :=
    E.apply_symm_apply _
  rw [h1, h2, InnerProductSpace.toDual_symm_apply]

/-- Uniqueness of the `μ`-weighted `H¹`-Sobolev gradient. -/
theorem sobolevGrad_unique {μ : ℝ} (hμ : 0 < μ) (L : StrongDual ℝ (RealH1 Ω)) {u : RealH1 Ω}
    (hu : ∀ φ : RealH1 Ω, weightedH1Form μ u φ = L φ) : u = sobolevGrad hμ L := by
  set w : RealH1 Ω := u - sobolevGrad hμ L
  have hzero : weightedH1Form μ w w = 0 := by
    rw [weightedH1Form_sub_left, hu w, sobolevGrad_spec hμ L w, sub_self]
  have hcoerc := weightedH1Form_ge_min_mul_norm_sq μ w
  rw [hzero] at hcoerc
  have hnsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcoerc (lt_min one_pos hμ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _))))

/-- Additivity of `sobolevGrad`. -/
theorem sobolevGrad_add {μ : ℝ} (hμ : 0 < μ) (L₁ L₂ : StrongDual ℝ (RealH1 Ω)) :
    sobolevGrad hμ (L₁ + L₂) = sobolevGrad hμ L₁ + sobolevGrad hμ L₂ :=
  map_add (sobolevGradL hμ) L₁ L₂

/-- Subtractivity of `sobolevGrad`. -/
theorem sobolevGrad_sub {μ : ℝ} (hμ : 0 < μ) (L₁ L₂ : StrongDual ℝ (RealH1 Ω)) :
    sobolevGrad hμ (L₁ - L₂) = sobolevGrad hμ L₁ - sobolevGrad hμ L₂ :=
  map_sub (sobolevGradL hμ) L₁ L₂

/-- Scalar homogeneity of `sobolevGrad`. -/
theorem sobolevGrad_smul {μ : ℝ} (hμ : 0 < μ) (r : ℝ) (L : StrongDual ℝ (RealH1 Ω)) :
    sobolevGrad hμ (r • L) = r • sobolevGrad hμ L :=
  map_smul (sobolevGradL hμ) r L

/-- `sobolevGrad` maps the zero functional to `0`. -/
@[simp]
theorem sobolevGrad_zero {μ : ℝ} (hμ : 0 < μ) : sobolevGrad (Ω := Ω) hμ 0 = 0 :=
  map_zero (sobolevGradL hμ)

/-- Stability estimate `‖sobolevGrad hμ L‖ ≤ (1 / min 1 μ) * ‖L‖` (`main.tex:1324-1326`). -/
theorem norm_sobolevGrad_le {μ : ℝ} (hμ : 0 < μ) (L : StrongDual ℝ (RealH1 Ω)) :
    ‖sobolevGrad hμ L‖ ≤ (1 / min 1 μ) * ‖L‖ := by
  set u := sobolevGrad hμ L
  have hmin : 0 < min (1 : ℝ) μ := lt_min one_pos hμ
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hchain : min 1 μ * ‖u‖ ^ 2 ≤ ‖L‖ * ‖u‖ :=
      (weightedH1Form_ge_min_mul_norm_sq μ u).trans <|
        (sobolevGrad_spec hμ L u).le.trans <|
          (le_abs_self (L u)).trans (by simpa only [Real.norm_eq_abs] using L.le_opNorm u)
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hmin]
    exact le_of_mul_le_mul_right (by nlinarith) hu_pos

/-- For `μ = 1`, `sobolevGrad` coincides with the standard `H¹(Ω)` Riesz representative. -/
theorem sobolevGrad_one_eq_toDual_symm (L : StrongDual ℝ (RealH1 Ω)) :
    sobolevGrad one_pos L = (InnerProductSpace.toDual ℝ (RealH1 Ω)).symm L :=
  (sobolevGrad_unique one_pos L fun φ ↦ by
    rw [weightedH1Form_one_eq_inner, InnerProductSpace.toDual_symm_apply]).symm

/-- Inner-product evaluation identity for the `μ = 1` Sobolev gradient. -/
theorem inner_sobolevGrad_one (L : StrongDual ℝ (RealH1 Ω)) (φ : RealH1 Ω) :
    ⟪sobolevGrad one_pos L, φ⟫_ℝ = L φ := by
  rw [sobolevGrad_one_eq_toDual_symm, InnerProductSpace.toDual_symm_apply]

/-- Lipschitz continuity of the `μ`-weighted Sobolev gradient from Lipschitz continuity of the
Fréchet derivative (`main.tex:1378-1386`). -/
theorem sobolevGrad_lipschitz {μ C' : ℝ} (hμ : 0 < μ) {K : Set (RealH1 Ω)} {J : RealH1 Ω → ℝ}
    (hJ : ∀ α₁ ∈ K, ∀ α₂ ∈ K, ∀ v : RealH1 Ω,
      |fderiv ℝ J α₁ v - fderiv ℝ J α₂ v| ≤ C' * ‖α₁ - α₂‖ * ‖v‖)
    {α₁ α₂ : RealH1 Ω} (hα₁ : α₁ ∈ K) (hα₂ : α₂ ∈ K) :
    ‖sobolevGrad hμ (fderiv ℝ J α₁) - sobolevGrad hμ (fderiv ℝ J α₂)‖ ≤
      (C' / min 1 μ) * ‖α₁ - α₂‖ := by
  by_cases heq : α₁ = α₂
  · subst heq; simp
  · have hpos : 0 < ‖α₁ - α₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hC'_nn : 0 ≤ C' := nonneg_of_mul_nonneg_left
      (by linarith [hJ α₁ hα₁ α₂ hα₂ (α₁ - α₂),
        abs_nonneg (fderiv ℝ J α₁ (α₁ - α₂) - fderiv ℝ J α₂ (α₁ - α₂))])
      (mul_pos hpos hpos)
    have hdiff : ‖fderiv ℝ J α₁ - fderiv ℝ J α₂‖ ≤ C' * ‖α₁ - α₂‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC'_nn (norm_nonneg _)) fun v ↦ by
        rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]; exact hJ α₁ hα₁ α₂ hα₂ v
    have hmin : 0 < min (1 : ℝ) μ := lt_min one_pos hμ
    calc
      ‖sobolevGrad hμ (fderiv ℝ J α₁) - sobolevGrad hμ (fderiv ℝ J α₂)‖
        = ‖sobolevGrad hμ (fderiv ℝ J α₁ - fderiv ℝ J α₂)‖ := by rw [sobolevGrad_sub]
      _ ≤ (1 / min 1 μ) * ‖fderiv ℝ J α₁ - fderiv ℝ J α₂‖ := norm_sobolevGrad_le hμ _
      _ ≤ (1 / min 1 μ) * (C' * ‖α₁ - α₂‖) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (C' / min 1 μ) * ‖α₁ - α₂‖ := by ring

end SobolevGradientOp

/-! ### 3. Algorithm 1 and Regularized Sobolev-Gradient Updates -/

section AlgorithmIterates

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- One unregularized `H¹`-Sobolev gradient descent step (`eq:H1_gradient_update_unreg`,
`main.tex:1331`). -/
@[expose] def sobolevGradStep {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℝ)
    (α : RealH1 Ω) : RealH1 Ω :=
  α - t • sobolevGrad hμ (fderiv ℝ J α)

/-- Iterates `{α^[k]}` generated by Algorithm 1 (`alg:H1_grad_descent_unreg`,
`eq:H1_gradient_update_unreg`, `main.tex:1331-1353`). -/
@[expose] def sobolevGradIter {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ)
    (α₀ : RealH1 Ω) : ℕ → RealH1 Ω
  | 0 => α₀
  | k + 1 => sobolevGradStep hμ J (t k) (sobolevGradIter hμ J t α₀ k)

@[simp]
theorem sobolevGradIter_zero {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ)
    (α₀ : RealH1 Ω) : sobolevGradIter hμ J t α₀ 0 = α₀ := rfl

@[simp]
theorem sobolevGradIter_succ {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ)
    (α₀ : RealH1 Ω) (k : ℕ) :
    sobolevGradIter hμ J t α₀ (k + 1) =
      sobolevGradIter hμ J t α₀ k -
        t k • sobolevGrad hμ (fderiv ℝ J (sobolevGradIter hμ J t α₀ k)) := rfl

/-- Tikhonov-regularized cost functional on `H¹(Ω)`:
`J_ρ(α) = J(α) + (1/2) ρ ‖α‖_{0,Ω}²` (`eq:Tikhonov_regularization`). -/
@[expose] def tikhonovH1Functional (J : RealH1 Ω → ℝ) (ρ : ℝ) (α : RealH1 Ω) : ℝ :=
  J α + (1 / 2 : ℝ) * ρ * ‖TauCeti.W1p.value α‖ ^ 2

/-- Regularized Sobolev-gradient step incorporating Tikhonov regularization inside the `H¹`
Sobolev gradient (`eq:H1_gradient_update_with_Tikhonov`, `main.tex:1420`). -/
@[expose] def sobolevGradStepWithTikhonov {μ : ℝ} (hμ : 0 < μ)
    (J_reg : ℝ → RealH1 Ω → ℝ) (t ρ : ℝ) (α : RealH1 Ω) : RealH1 Ω :=
  α - t • sobolevGrad hμ (fderiv ℝ (J_reg ρ) α)

/-- Iterates of the regularized Sobolev-gradient scheme (`eq:H1_gradient_update_with_Tikhonov`,
`main.tex:1420`). -/
@[expose] def sobolevGradIterWithTikhonov {μ : ℝ} (hμ : 0 < μ)
    (J_reg : ℝ → RealH1 Ω → ℝ) (t ρ : ℕ → ℝ) (α₀ : RealH1 Ω) : ℕ → RealH1 Ω
  | 0 => α₀
  | k + 1 => sobolevGradStepWithTikhonov hμ J_reg (t k) (ρ k)
      (sobolevGradIterWithTikhonov hμ J_reg t ρ α₀ k)

/-- Hybrid Sobolev-gradient step adding the unsmoothed regularization gradient `reguGrad` outside
the `H¹` inner product (`eq:H1_gradient_update_plus_Tikhonov`, `main.tex:1426`). -/
@[expose] def sobolevGradStepPlusTikhonov {μ : ℝ} (hμ : 0 < μ)
    (J : RealH1 Ω → ℝ) (reguGrad : RealH1 Ω → RealH1 Ω) (t ρ : ℝ) (α : RealH1 Ω) : RealH1 Ω :=
  α - t • sobolevGrad hμ (fderiv ℝ J α) + t • ρ • reguGrad α

/-- Iterates of the hybrid Sobolev-gradient plus raw regularization scheme
(`eq:H1_gradient_update_plus_Tikhonov`, `main.tex:1426`). -/
@[expose] def sobolevGradIterPlusTikhonov {μ : ℝ} (hμ : 0 < μ)
    (J : RealH1 Ω → ℝ) (reguGrad : RealH1 Ω → RealH1 Ω) (t ρ : ℕ → ℝ)
    (α₀ : RealH1 Ω) : ℕ → RealH1 Ω
  | 0 => α₀
  | k + 1 => sobolevGradStepPlusTikhonov hμ J reguGrad (t k) (ρ k)
      (sobolevGradIterPlusTikhonov hμ J reguGrad t ρ α₀ k)

end AlgorithmIterates

/-! ### 4. Proposition 4.1: Repaired Squared Stationarity Bound and Counterexample -/

section Proposition41

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Proposition 4.1 (part 1, monotone descent)**: under the descent inequality
`J(α^[k+1]) ≤ J(α^[k]) - t^[k] ‖∇_{H¹} J(α^[k])‖²` with `t^[k] > 0`, the cost values decrease
monotonically (`prop:grad_descent_convergence_unreg`, `main.tex:1366`). -/
theorem proposition_4_1_monotone_descent {μ : ℝ} (hμ : 0 < μ) {J : RealH1 Ω → ℝ}
    {α : ℕ → RealH1 Ω} {t : ℕ → ℝ} {k_max : ℕ} (ht : ∀ k ≤ k_max, 0 < t k)
    (hdesc : ∀ k ≤ k_max,
      J (α (k + 1)) ≤ J (α k) - t k * ‖sobolevGrad hμ (fderiv ℝ J (α k))‖ ^ 2) :
    ∀ k ≤ k_max, J (α (k + 1)) ≤ J (α k) := fun k hk ↦ by
  linarith [hdesc k hk, mul_nonneg (ht k hk).le (sq_nonneg ‖sobolevGrad hμ (fderiv ℝ J (α k))‖)]

/-- **Proposition 4.1 (repaired squared bound)**: telescoping the descent inequality over
`k = 0, ..., k_max - 1` yields an index `kStar < k_max` with
`‖∇_{H¹} J(α^[kStar])‖² ≤ (J(α^[0]) - J_min) / (t_min * k_max)` (`main.tex:1394`). -/
theorem proposition_4_1_repaired_squared {μ t_min J_min : ℝ} (hμ : 0 < μ) {J : RealH1 Ω → ℝ}
    {α : ℕ → RealH1 Ω} {t : ℕ → ℝ} {k_max : ℕ} (hk : 0 < k_max) (htmin : 0 < t_min)
    (ht : ∀ k < k_max, t_min ≤ t k) (hJmin : ∀ k ≤ k_max, J_min ≤ J (α k))
    (hdesc : ∀ k < k_max,
      J (α (k + 1)) ≤ J (α k) - t k * ‖sobolevGrad hμ (fderiv ℝ J (α k))‖ ^ 2) :
    ∃ kStar ≤ k_max, kStar < k_max ∧
      ‖sobolevGrad hμ (fderiv ℝ J (α kStar))‖ ^ 2 ≤ (J (α 0) - J_min) / (t_min * (k_max : ℝ)) := by
  let gsq : ℕ → ℝ := fun k ↦ ‖sobolevGrad hμ (fderiv ℝ J (α k))‖ ^ 2
  obtain ⟨kStar, hkStarMem, hkStarMin⟩ :=
    Finset.exists_min_image (Finset.range k_max) gsq (Finset.nonempty_range_iff.mpr hk.ne')
  have hkStarLt : kStar < k_max := Finset.mem_range.mp hkStarMem
  have hsum : ∑ k ∈ Finset.range k_max, t_min * gsq kStar ≤
      ∑ k ∈ Finset.range k_max, (J (α k) - J (α (k + 1))) :=
    Finset.sum_le_sum fun k hkmem ↦ by
      have hklt : k < k_max := Finset.mem_range.mp hkmem
      have h1 := mul_le_mul_of_nonneg_left (hkStarMin k hkmem) htmin.le
      have h2 := mul_le_mul_of_nonneg_right (ht k hklt)
        (sq_nonneg ‖sobolevGrad hμ (fderiv ℝ J (α k))‖)
      linarith [hdesc k hklt]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun k ↦ J (α k)) k_max] at hsum
  refine ⟨kStar, hkStarLt.le, hkStarLt, ?_⟩
  rw [le_div_iff₀ (mul_pos htmin (Nat.cast_pos.mpr hk))]
  linarith [hJmin k_max le_rfl]

/-- Corollary of `proposition_4_1_repaired_squared` using the exact minimum step size
`t_min := min_{0 ≤ k ≤ k_max} t^[k]` from `main.tex:1372`. -/
theorem proposition_4_1_repaired_squared_inf {μ J_min : ℝ} (hμ : 0 < μ) {J : RealH1 Ω → ℝ}
    {α : ℕ → RealH1 Ω} {t : ℕ → ℝ} {k_max : ℕ} (hk : 0 < k_max) (ht : ∀ k ≤ k_max, 0 < t k)
    (hJmin : ∀ k ≤ k_max, J_min ≤ J (α k))
    (hdesc : ∀ k < k_max,
      J (α (k + 1)) ≤ J (α k) - t k * ‖sobolevGrad hμ (fderiv ℝ J (α k))‖ ^ 2) :
    ∃ kStar ≤ k_max, kStar < k_max ∧
      ‖sobolevGrad hμ (fderiv ℝ J (α kStar))‖ ^ 2 ≤
        (J (α 0) - J_min) /
          ((Finset.range (k_max + 1)).inf'
            (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k_max)) t * (k_max : ℝ)) := by
  refine proposition_4_1_repaired_squared hμ hk ?_ ?_ hJmin hdesc
  · rw [Finset.lt_inf'_iff]
    exact fun k hkmem ↦ ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem))
  · exact fun k hklt ↦ Finset.inf'_le t (Finset.mem_range.mpr (Nat.lt_succ_of_lt hklt))

/-! #### Counterexample to the Unsquared Inequality in `main.tex:1370` on `B(0, 1) ⊂ ℝ²` -/

/-- The open Euclidean unit disk `Ω = B(0, 1) ⊂ ℝ²`. -/
@[expose] def unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The Lebesgue area of the Euclidean unit disk `unitDisk2D` is `π`. -/
theorem volume_unitDisk2D :
    volume (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal Real.pi := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by
    simp [finrank_euclideanSpace]
  have hvol := InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 2)) hfin 0 1
  change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi
  rw [hvol]; simp

/-- `unitDisk2D` has finite Lebesgue measure. -/
theorem volume_unitDisk2D_lt_top :
    volume (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  rw [volume_unitDisk2D]; exact ENNReal.ofReal_lt_top

local instance instIsFiniteMeasureUnitDisk2D :
    IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using volume_unitDisk2D_lt_top⟩

private lemma inner_smul_left_realH1 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) (x y : RealH1 Ω) : ⟪r • x, y⟫_ℝ = r * ⟪x, y⟫_ℝ := by
  rw [inner_realH1_eq, inner_realH1_eq, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply,
    map_smul, map_smul, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    real_inner_smul_left, real_inner_smul_left]
  ring

private lemma add_sub_smul_realH1 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : RealH1 Ω) (a b : ℝ) : u + a • v - b • v = u + (a - b) • v := by
  apply TauCeti.W1p.ext_value
  simp only [← TauCeti.W1p.valueL_apply, map_add, map_sub, map_smul, sub_smul]
  abel

/-- The constant-`1` Sobolev function on the Euclidean unit disk `unitDisk2D`. -/
def oneUnitDisk : RealH1 unitDisk2D := TauCeti.W1p.const 1

private theorem value_oneUnitDisk :
    TauCeti.W1p.value oneUnitDisk =
      Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ) :=
  TauCeti.W1p.value_const (mu := volume) (Omega := unitDisk2D) (p := 2) 1

private theorem gradient_oneUnitDisk : TauCeti.W1p.gradient oneUnitDisk = 0 :=
  TauCeti.W1p.gradient_const (mu := volume) (Omega := unitDisk2D) (p := 2) 1

/-- The squared `H¹`-norm of `oneUnitDisk` equals the area `π` of the unit disk. -/
theorem norm_oneUnitDisk_sq : ‖oneUnitDisk‖ ^ 2 = Real.pi := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, gradient_oneUnitDisk, norm_zero,
    zero_pow two_ne_zero, add_zero, value_oneUnitDisk, ← Lp.integral_norm_sq_eq_norm_sq]
  have hcongr :
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
          ‖Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
            (1 : ℝ) x‖ ^ 2 =
        ∫ _ in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, norm_one, one_pow]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitDisk2D,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- `1 < ‖oneUnitDisk‖` (since `‖oneUnitDisk‖² = π > 3 > 1`). -/
theorem one_lt_norm_oneUnitDisk : 1 < ‖oneUnitDisk‖ := by
  have hsq : (1 : ℝ) ^ 2 < ‖oneUnitDisk‖ ^ 2 := by
    rw [norm_oneUnitDisk_sq, one_pow]; linarith [Real.pi_gt_three]
  nlinarith [norm_nonneg oneUnitDisk]

/-- Unit-norm constant direction `e := ‖oneUnitDisk‖⁻¹ • oneUnitDisk` in `RealH1 unitDisk2D`. -/
def unitDirUnitDisk : RealH1 unitDisk2D := ‖oneUnitDisk‖⁻¹ • oneUnitDisk

/-- `unitDirUnitDisk` has unit `H¹`-norm. -/
theorem norm_unitDirUnitDisk : ‖unitDirUnitDisk‖ = 1 := by
  have hpos : 0 < ‖oneUnitDisk‖ := zero_lt_one.trans one_lt_norm_oneUnitDisk
  rw [unitDirUnitDisk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- One-dimensional closed convex segment `K ⊂ H¹(B(0, 1))` of constant functions taking values in
`[1, 1 + 2 / √π] ⊂ (1/2, 4)`. -/
@[expose] def counterexampleSet : Set (RealH1 unitDisk2D) :=
  { u | ∃ s ∈ Set.Icc (0 : ℝ) 2, u = oneUnitDisk + s • unitDirUnitDisk }

/-- Smooth quadratic cost functional on `H¹(B(0, 1))` used to refute the unsquared bound in
`main.tex:1370`. -/
@[expose] def counterexampleFunctional (u : RealH1 unitDisk2D) : ℝ :=
  (1 / 1000 : ℝ) *
    (⟪u - oneUnitDisk, unitDirUnitDisk⟫_ℝ - (1 / 10 : ℝ) * ⟪u - oneUnitDisk, unitDirUnitDisk⟫_ℝ ^ 2)

private theorem counterexampleFunctional_at_line (s : ℝ) :
    counterexampleFunctional (oneUnitDisk + s • unitDirUnitDisk) =
      (1 / 1000 : ℝ) * (s - (1 / 10 : ℝ) * s ^ 2) := by
  have hinner : ⟪oneUnitDisk + s • unitDirUnitDisk - oneUnitDisk, unitDirUnitDisk⟫_ℝ = s := by
    rw [add_sub_cancel_left, inner_smul_left_realH1, real_inner_self_eq_norm_sq,
      norm_unitDirUnitDisk]; ring
  rw [counterexampleFunctional, hinner]

private theorem hasFDerivAt_quad_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₀ e u : E) :
    HasFDerivAt (fun w : E ↦ (1 / 1000 : ℝ) * (⟪w - u₀, e⟫_ℝ - (1 / 10 : ℝ) * ⟪w - u₀, e⟫_ℝ ^ 2))
      (((1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * ⟪u - u₀, e⟫_ℝ)) • innerSL ℝ e) u := by
  let L : E →L[ℝ] ℝ := innerSL ℝ e
  have hs : HasFDerivAt (fun w : E ↦ L (w - u₀)) L u := by
    have hcomp := (L.hasFDerivAt (x := u - u₀)).comp u ((hasFDerivAt_id u).sub_const u₀)
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hsq : HasFDerivAt (fun w : E ↦ L (w - u₀) ^ 2) ((2 * L (u - u₀)) • L) u := by
    simpa [pow_one, mul_comm, mul_assoc] using hs.pow 2
  have hcomb :
      HasFDerivAt (fun w : E ↦ (1 / 1000 : ℝ) * (L (w - u₀) - (1 / 10 : ℝ) * L (w - u₀) ^ 2))
        ((1 / 1000 : ℝ) • (L - (1 / 10 : ℝ) • ((2 * L (u - u₀)) • L))) u :=
    (hs.sub (hsq.const_mul (1 / 10 : ℝ))).const_mul (1 / 1000 : ℝ)
  have hfun : (fun w : E ↦ (1 / 1000 : ℝ) * (L (w - u₀) - (1 / 10 : ℝ) * L (w - u₀) ^ 2)) =
      fun w : E ↦ (1 / 1000 : ℝ) * (⟪w - u₀, e⟫_ℝ - (1 / 10 : ℝ) * ⟪w - u₀, e⟫_ℝ ^ 2) := by
    funext w; simp only [L, innerSL_apply_apply, real_inner_comm]
  rw [hfun] at hcomb
  convert hcomb using 1
  ext v
  simp only [L, innerSL_apply_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, real_inner_comm]; ring

private theorem sobolevGrad_counterexampleFunctional (u : RealH1 unitDisk2D) :
    sobolevGrad one_pos (fderiv ℝ counterexampleFunctional u) =
      ((1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * ⟪u - oneUnitDisk, unitDirUnitDisk⟫_ℝ)) •
        unitDirUnitDisk := by
  symm
  refine sobolevGrad_unique one_pos (fderiv ℝ counterexampleFunctional u) fun φ ↦ ?_
  have hfderiv : fderiv ℝ counterexampleFunctional u =
      ((1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * ⟪u - oneUnitDisk, unitDirUnitDisk⟫_ℝ)) •
        innerSL ℝ unitDirUnitDisk :=
    (hasFDerivAt_quad_inner oneUnitDisk unitDirUnitDisk u).fderiv
  rw [weightedH1Form_one_eq_inner, hfderiv, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_left_realH1, smul_eq_mul]

private theorem sobolevGrad_counterexampleFunctional_at_line (s : ℝ) :
    sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (oneUnitDisk + s • unitDirUnitDisk)) =
      ((1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * s)) • unitDirUnitDisk := by
  have hinner : ⟪oneUnitDisk + s • unitDirUnitDisk - oneUnitDisk, unitDirUnitDisk⟫_ℝ = s := by
    rw [add_sub_cancel_left, inner_smul_left_realH1, real_inner_self_eq_norm_sq,
      norm_unitDirUnitDisk]; ring
  rw [sobolevGrad_counterexampleFunctional, hinner]

private theorem counterexampleSet_properties :
    counterexampleSet.Nonempty ∧ IsClosed counterexampleSet ∧ Convex ℝ counterexampleSet ∧
    FiniteDimensional ℝ (Submodule.span ℝ counterexampleSet) ∧
    (∀ u ∈ counterexampleSet, ∃ α : LInftyDomain unitDisk2D,
      α ∈ admissibleSet unitDisk2D (1 / 2) 4 ∧
        lInftyToL2L volume_unitDisk2D_lt_top α = TauCeti.W1p.value u) := by
  refine ⟨⟨oneUnitDisk, 0, ⟨le_rfl, by norm_num⟩, by simp⟩, ?_, ?_, ?_, ?_⟩
  · have himg : counterexampleSet =
        (fun s : ℝ ↦ oneUnitDisk + s • unitDirUnitDisk) '' Set.Icc (0 : ℝ) 2 := by
      ext u; simp only [counterexampleSet, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨s, hs, hu⟩ ↦ ⟨s, hs, hu.symm⟩, fun ⟨s, hs, hu⟩ ↦ ⟨s, hs, hu.symm⟩⟩
    rw [himg]; exact (isCompact_Icc.image (by fun_prop)).isClosed
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩, ?_⟩
    apply TauCeti.W1p.ext_value
    simp only [← TauCeti.W1p.valueL_apply, map_add, map_smul, smul_add, smul_smul, add_smul]
    have h1 : a • TauCeti.W1p.value oneUnitDisk + b • TauCeti.W1p.value oneUnitDisk =
        TauCeti.W1p.value oneUnitDisk := by rw [← add_smul, hab, one_smul]
    simp only [TauCeti.W1p.valueL_apply]
    calc
      a • TauCeti.W1p.value oneUnitDisk + (a * s₁) • TauCeti.W1p.value unitDirUnitDisk +
          (b • TauCeti.W1p.value oneUnitDisk + (b * s₂) • TauCeti.W1p.value unitDirUnitDisk)
        = (a • TauCeti.W1p.value oneUnitDisk + b • TauCeti.W1p.value oneUnitDisk) +
            ((a * s₁) • TauCeti.W1p.value unitDirUnitDisk +
              (b * s₂) • TauCeti.W1p.value unitDirUnitDisk) := by abel
      _ = TauCeti.W1p.value oneUnitDisk +
            ((a * s₁) • TauCeti.W1p.value unitDirUnitDisk +
              (b * s₂) • TauCeti.W1p.value unitDirUnitDisk) := by rw [h1]
  · have hsub : Submodule.span ℝ counterexampleSet ≤
        Submodule.span ℝ ({oneUnitDisk} : Set (RealH1 unitDisk2D)) := by
      rw [Submodule.span_le]
      rintro u ⟨s, _, rfl⟩
      rw [unitDirUnitDisk, smul_smul]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_singleton _))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    have : FiniteDimensional ℝ (Submodule.span ℝ ({oneUnitDisk} : Set (RealH1 unitDisk2D))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton oneUnitDisk)
    exact Submodule.finiteDimensional_of_le hsub
  · rintro u ⟨s, hs, rfl⟩
    let c : ℝ := 1 + s * ‖oneUnitDisk‖⁻¹
    refine ⟨Lp.const ∞ (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) c, ?_, ?_⟩
    · have hnorm : 1 < ‖oneUnitDisk‖ := one_lt_norm_oneUnitDisk
      have hinv_pos : 0 < ‖oneUnitDisk‖⁻¹ := inv_pos.mpr (zero_lt_one.trans hnorm)
      have hinv_lt : ‖oneUnitDisk‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hnorm
      filter_upwards [Lp.coeFn_const ∞
        (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx
      rw [hx, Function.const_apply]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · apply Lp.ext
      have hu_eq : oneUnitDisk + s • unitDirUnitDisk = c • oneUnitDisk := by
        dsimp only [c, unitDirUnitDisk]; rw [add_smul, one_smul, smul_smul]
      rw [hu_eq, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, value_oneUnitDisk]
      filter_upwards [lInftyToL2L_ae_eq volume_unitDisk2D_lt_top
          (Lp.const ∞ (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) c),
        Lp.coeFn_const ∞ (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) c,
        Lp.coeFn_smul c
          (Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)),
        Lp.coeFn_const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, Pi.smul_apply, h4, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]

/-- **Compiling counterexample to the literal unsquared inequality of Proposition 4.1
(`main.tex:1370`)**: on `Ω = B(0, 1) ⊂ ℝ²`, with admissible closed convex finite-dimensional
segment `K = counterexampleSet` (lifting into `admissibleSet unitDisk2D (1/2) 4`), smooth cost
`J = counterexampleFunctional`, `μ = 1`, `α₀ = oneUnitDisk + (1/10) • unitDirUnitDisk`, constant
step size `t _ = 1`, and `k_max = 1`: all iterates `α 0, α 1, α 2` lie in `K`, `0` is the exact
minimum of `J` on `K` (attained at `oneUnitDisk ∈ K`), the exact descent inequality
`J(α (k+1)) ≤ J(α k) - 1 * ‖∇_{H¹} J(α k)‖²` holds for `k = 0, 1`, yet for every `k ≤ 1`,
`(J(α 0) - 0) / (1 * 1) < ‖∇_{H¹} J(α k)‖`. -/
theorem proposition_4_1_unsquared_counterexample :
    let K := counterexampleSet
    let J := counterexampleFunctional
    let α₀ := oneUnitDisk + (1 / 10 : ℝ) • unitDirUnitDisk
    let α := sobolevGradIter one_pos J (fun _ ↦ (1 : ℝ)) α₀
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ FiniteDimensional ℝ (Submodule.span ℝ K) ∧
    (∀ u ∈ K, ∃ β : LInftyDomain unitDisk2D,
      β ∈ admissibleSet unitDisk2D (1 / 2) 4 ∧
        lInftyToL2L volume_unitDisk2D_lt_top β = TauCeti.W1p.value u) ∧
    (α 0 ∈ K ∧ α 1 ∈ K ∧ α 2 ∈ K) ∧
    (oneUnitDisk ∈ K ∧ J oneUnitDisk = 0 ∧ ∀ u ∈ K, 0 ≤ J u) ∧
    (∀ k ≤ 1, J (α (k + 1)) ≤ J (α k) - 1 * ‖sobolevGrad one_pos (fderiv ℝ J (α k))‖ ^ 2) ∧
    (∀ k ≤ 1, (J (α 0) - 0) / (1 * (1 : ℝ)) < ‖sobolevGrad one_pos (fderiv ℝ J (α k))‖) := by
  dsimp only
  let s₀ : ℝ := 1 / 10
  let g₀ : ℝ := (1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * s₀)
  let s₁ : ℝ := s₀ - g₀
  let g₁ : ℝ := (1 / 1000 : ℝ) * (1 - (1 / 5 : ℝ) * s₁)
  let s₂ : ℝ := s₁ - g₁
  let α₀ := oneUnitDisk + s₀ • unitDirUnitDisk
  let α := sobolevGradIter one_pos counterexampleFunctional (fun _ ↦ (1 : ℝ)) α₀
  have hα0 : α 0 = oneUnitDisk + s₀ • unitDirUnitDisk := rfl
  have hgrad0 :
      sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 0)) = g₀ • unitDirUnitDisk := by
    rw [hα0, sobolevGrad_counterexampleFunctional_at_line]
  have hα1 : α 1 = oneUnitDisk + s₁ • unitDirUnitDisk := by
    change α 0 - (1 : ℝ) • sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 0)) = _
    rw [one_smul, hgrad0, hα0]; exact add_sub_smul_realH1 oneUnitDisk unitDirUnitDisk s₀ g₀
  have hgrad1 :
      sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 1)) = g₁ • unitDirUnitDisk := by
    rw [hα1, sobolevGrad_counterexampleFunctional_at_line]
  have hα2 : α 2 = oneUnitDisk + s₂ • unitDirUnitDisk := by
    change α 1 - (1 : ℝ) • sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 1)) = _
    rw [one_smul, hgrad1, hα1]; exact add_sub_smul_realH1 oneUnitDisk unitDirUnitDisk s₁ g₁
  have hg0_pos : 0 < g₀ := by norm_num [g₀, s₀]
  have hg1_pos : 0 < g₁ := by norm_num [g₁, s₁, g₀, s₀]
  have hnorm0 : ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 0))‖ = g₀ := by
    rw [hgrad0, norm_smul, Real.norm_of_nonneg hg0_pos.le, norm_unitDirUnitDisk, mul_one]
  have hnorm1 : ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 1))‖ = g₁ := by
    rw [hgrad1, norm_smul, Real.norm_of_nonneg hg1_pos.le, norm_unitDirUnitDisk, mul_one]
  obtain ⟨hne, hcl, hcvx, hfin, hadm⟩ := counterexampleSet_properties
  refine ⟨hne, hcl, hcvx, hfin, hadm, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨s₀, ⟨by norm_num [s₀], by norm_num [s₀]⟩, hα0⟩,
      ⟨s₁, ⟨by norm_num [s₁, g₀, s₀], by norm_num [s₁, g₀, s₀]⟩, hα1⟩,
      ⟨s₂, ⟨by norm_num [s₂, g₁, s₁, g₀, s₀], by norm_num [s₂, g₁, s₁, g₀, s₀]⟩, hα2⟩⟩
  · refine ⟨⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩,
      by simpa using counterexampleFunctional_at_line 0, ?_⟩
    rintro u ⟨s, hs, rfl⟩
    rw [counterexampleFunctional_at_line]; nlinarith [hs.1, hs.2]
  · intro k hk
    interval_cases k
    · change counterexampleFunctional (α 1) ≤ counterexampleFunctional (α 0) -
        1 * ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 0))‖ ^ 2
      rw [hnorm0, hα1, hα0, counterexampleFunctional_at_line, counterexampleFunctional_at_line]
      norm_num [s₁, g₀, s₀]
    · change counterexampleFunctional (α 2) ≤ counterexampleFunctional (α 1) -
        1 * ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 1))‖ ^ 2
      rw [hnorm1, hα2, hα1, counterexampleFunctional_at_line, counterexampleFunctional_at_line]
      norm_num [s₂, g₁, s₁, g₀, s₀]
  · intro k hk
    interval_cases k
    · change (counterexampleFunctional (α 0) - 0) / (1 * (1 : ℝ)) <
        ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 0))‖
      rw [hnorm0, hα0, counterexampleFunctional_at_line]; norm_num [g₀, s₀]
    · change (counterexampleFunctional (α 0) - 0) / (1 * (1 : ℝ)) <
        ‖sobolevGrad one_pos (fderiv ℝ counterexampleFunctional (α 1))‖
      rw [hnorm1, hα0, counterexampleFunctional_at_line]; norm_num [g₁, s₁, g₀, s₀]

end Proposition41

/-! ### 5. Error Estimate Under Strong Monotonicity -/

section ErrorEstimate

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Error estimate (`main.tex:1404-1407`)**: if `αStar` satisfies the first-order optimality
inequality `0 ≤ fderiv ℝ J αStar (α - αStar)` and `fderiv ℝ J` is `C`-strongly monotone between
`α` and `αStar` (`0 < C`), then
`‖α - αStar‖ ≤ (max 1 μ / C) * ‖sobolevGrad hμ (fderiv ℝ J α)‖`. -/
theorem error_bound_of_strong_monotonicity {μ C : ℝ} (hμ : 0 < μ) (hC : 0 < C)
    {J : RealH1 Ω → ℝ} {α αStar : RealH1 Ω} (hopt : 0 ≤ fderiv ℝ J αStar (α - αStar))
    (hmono : C * ‖α - αStar‖ ^ 2 ≤ fderiv ℝ J α (α - αStar) - fderiv ℝ J αStar (α - αStar)) :
    ‖α - αStar‖ ≤ (max 1 μ / C) * ‖sobolevGrad hμ (fderiv ℝ J α)‖ := by
  have hmax : 0 < max (1 : ℝ) μ := zero_lt_one.trans_le (le_max_left 1 μ)
  by_cases hzero : ‖α - αStar‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖α - αStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hchain : C * ‖α - αStar‖ ^ 2 ≤
        max 1 μ * ‖sobolevGrad hμ (fderiv ℝ J α)‖ * ‖α - αStar‖ :=
      calc
        C * ‖α - αStar‖ ^ 2
          ≤ fderiv ℝ J α (α - αStar) - fderiv ℝ J αStar (α - αStar) := hmono
        _ ≤ fderiv ℝ J α (α - αStar) := by linarith
        _ = weightedH1Form μ (sobolevGrad hμ (fderiv ℝ J α)) (α - αStar) :=
            (sobolevGrad_spec hμ (fderiv ℝ J α) (α - αStar)).symm
        _ ≤ |weightedH1Form μ (sobolevGrad hμ (fderiv ℝ J α)) (α - αStar)| := le_abs_self _
        _ ≤ max 1 μ * ‖sobolevGrad hμ (fderiv ℝ J α)‖ * ‖α - αStar‖ :=
            abs_weightedH1Form_le hμ _ _
    have h1 : C * ‖α - αStar‖ ≤ max 1 μ * ‖sobolevGrad hμ (fderiv ℝ J α)‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]; linarith

/-- Specialization of `error_bound_of_strong_monotonicity` to `μ = 1` (`main.tex:1406`):
`‖α - αStar‖ ≤ (1 / C) * ‖∇_{H¹} J(α)‖`. -/
theorem error_bound_of_strong_monotonicity_one {C : ℝ} (hC : 0 < C)
    {J : RealH1 Ω → ℝ} {α αStar : RealH1 Ω} (hopt : 0 ≤ fderiv ℝ J αStar (α - αStar))
    (hmono : C * ‖α - αStar‖ ^ 2 ≤ fderiv ℝ J α (α - αStar) - fderiv ℝ J αStar (α - αStar)) :
    ‖α - αStar‖ ≤ (1 / C) * ‖sobolevGrad one_pos (fderiv ℝ J α)‖ := by
  simpa using error_bound_of_strong_monotonicity one_pos hC hopt hmono

end ErrorEstimate

/-! ### 6. Remark 4.3: Existence/Uniqueness, Nesterov Co-Coercivity, and Linear Convergence -/

section HilbertAnalysisPrivate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_add_smul_sub_mem {K : Set E} (hKcvx : Convex ℝ K) {u v : E} (hu : u ∈ K)
    (hv : v ∈ K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : u + s • (v - u) ∈ K := by
  have heq : u + s • (v - u) = (1 - s) • u + s • v := by rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq]; exact hKcvx hu hv (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)

private lemma le_of_strong_monotone_lipschitz {g : E → E} {κ L_S : ℝ} {x y : E} (hne : x ≠ y)
    (hmono : κ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ) (hlip : ‖g x - g y‖ ≤ L_S * ‖x - y‖) :
    κ ≤ L_S := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h3 : ⟪g x - g y, x - y⟫_ℝ ≤ L_S * ‖x - y‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      calc ‖g x - g y‖ * ‖x - y‖ ≤ (L_S * ‖x - y‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L_S * ‖x - y‖ ^ 2 := by ring)
  exact le_of_mul_le_mul_right (hmono.trans h3) (sq_pos_of_pos hpos)

private lemma hilbert_hasDerivAt_line {J : E → ℝ} {g : E → E}
    (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v) {u v : E} {s : ℝ}
    (hdiff : DifferentiableAt ℝ J (u + s • (v - u))) :
    HasDerivAt (fun r : ℝ ↦ J (u + r • (v - u))) ⟪g (u + s • (v - u)), v - u⟫_ℝ s := by
  have hline : HasDerivAt (fun r : ℝ ↦ u + r • (v - u)) (v - u) s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const (v - u)).const_add u
  rw [hg]; exact hdiff.hasFDerivAt.comp_hasDerivAt s hline

private lemma hilbert_strong_convexity {K : Set E} (hKcvx : Convex ℝ K)
    {J : E → ℝ} {g : E → E} (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v)
    (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α) {κ : ℝ}
    (hmono : ∀ α ∈ K, ∀ β ∈ K, κ * ‖α - β‖ ^ 2 ≤ ⟪g α - g β, α - β⟫_ℝ)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
    J u + ⟪g u, v - u⟫_ℝ + (κ / 2) * ‖v - u‖ ^ 2 ≤ J v := by
  let φ : ℝ → ℝ := fun s ↦
    J (u + s • (v - u)) - J u - s * ⟪g u, v - u⟫_ℝ - (κ / 2) * s ^ 2 * ‖v - u‖ ^ 2
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪g (u + s • (v - u)) - g u, v - u⟫_ℝ - κ * s * ‖v - u‖ ^ 2) s := fun s hs ↦ by
    have h1 := hilbert_hasDerivAt_line hg (hdiff _ (convex_add_smul_sub_mem hKcvx hu hv hs.1 hs.2))
    have h2 : HasDerivAt (fun r : ℝ ↦ r * ⟪g u, v - u⟫_ℝ) ⟪g u, v - u⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g u, v - u⟫_ℝ
    have h3 : HasDerivAt (fun r : ℝ ↦ (κ / 2) * r ^ 2 * ‖v - u‖ ^ 2) (κ * s * ‖v - u‖ ^ 2) s := by
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
        simpa [pow_one] using hasDerivAt_pow 2 s
      convert (hsq.const_mul (κ / 2)).mul_const (‖v - u‖ ^ 2) using 1; ring
    convert ((h1.sub_const (J u)).sub h2).sub h3 using 1; rw [inner_sub_left]
  have hmono_φ : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hm := hmono (u + s • (v - u)) (convex_add_smul_sub_mem hKcvx hu hv hs.1.le hs.2.le) u hu
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hs.1.le, mul_pow] at hm
    exact nonneg_of_mul_nonneg_right (by nlinarith) hs.1
  have h01 := hmono_φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = J v - J u - ⟪g u, v - u⟫_ℝ - (κ / 2) * ‖v - u‖ ^ 2 := by simp [φ]
  linarith

private lemma hilbert_descent_lemma {K : Set E} (hKcvx : Convex ℝ K)
    {J : E → ℝ} {g : E → E} (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v)
    (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α) {L_S : ℝ}
    (hlip : ∀ α ∈ K, ∀ β ∈ K, ‖g α - g β‖ ≤ L_S * ‖α - β‖)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
    J v ≤ J u + ⟪g u, v - u⟫_ℝ + (L_S / 2) * ‖v - u‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦
    J u + s * ⟪g u, v - u⟫_ℝ + (L_S / 2) * s ^ 2 * ‖v - u‖ ^ 2 - J (u + s • (v - u))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (L_S * s * ‖v - u‖ ^ 2 - ⟪g (u + s • (v - u)) - g u, v - u⟫_ℝ) s := fun s hs ↦ by
    have h1 := hilbert_hasDerivAt_line hg (hdiff _ (convex_add_smul_sub_mem hKcvx hu hv hs.1 hs.2))
    have h2 : HasDerivAt (fun r : ℝ ↦ r * ⟪g u, v - u⟫_ℝ) ⟪g u, v - u⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g u, v - u⟫_ℝ
    have h3 : HasDerivAt (fun r : ℝ ↦ (L_S / 2) * r ^ 2 * ‖v - u‖ ^ 2)
        (L_S * s * ‖v - u‖ ^ 2) s := by
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
        simpa [pow_one] using hasDerivAt_pow 2 s
      convert (hsq.const_mul (L_S / 2)).mul_const (‖v - u‖ ^ 2) using 1; ring
    convert ((h2.const_add (J u)).add h3).sub h1 using 1; rw [inner_sub_left]; ring
  have hmono_ψ : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hgl := hlip (u + s • (v - u)) (convex_add_smul_sub_mem hKcvx hu hv hs.1.le hs.2.le) u hu
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le] at hgl
    have hbound : ⟪g (u + s • (v - u)) - g u, v - u⟫_ℝ ≤ L_S * s * ‖v - u‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        calc ‖g (u + s • (v - u)) - g u‖ * ‖v - u‖ ≤ (L_S * (s * ‖v - u‖)) * ‖v - u‖ :=
              mul_le_mul_of_nonneg_right hgl (norm_nonneg _)
          _ = L_S * s * ‖v - u‖ ^ 2 := by ring)
    linarith
  have h01 := hmono_ψ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = J u + ⟪g u, v - u⟫_ℝ + (L_S / 2) * ‖v - u‖ ^ 2 - J v := by simp [ψ]
  linarith

private lemma hilbert_first_order_opt {K : Set E} (hKcvx : Convex ℝ K)
    {J : E → ℝ} {g : E → E} (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v)
    {αStar : E} (hαStar : αStar ∈ K) (hdiff : DifferentiableAt ℝ J αStar)
    (hmin : ∀ α ∈ K, J αStar ≤ J α) : ∀ α ∈ K, 0 ≤ ⟪g αStar, α - αStar⟫_ℝ := fun α hα ↦ by
  let f : ℝ → ℝ := fun s ↦ J (αStar + s • (α - αStar))
  have hd : HasDerivAt f ⟪g αStar, α - αStar⟫_ℝ 0 := by
    simpa using hilbert_hasDerivAt_line hg (u := αStar) (v := α) (s := 0) (by simpa using hdiff)
  have htend : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (0 + s) - f 0)) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪g αStar, α - αStar⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  simp only [zero_add] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  rw [smul_eq_mul]
  have hge : 0 ≤ f s - f 0 := by
    dsimp only [f]
    simpa using sub_nonneg.mpr (hmin _ (convex_add_smul_sub_mem hKcvx hαStar hα hs.1.le hs.2.le))
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) hge

private lemma hilbert_nesterov_cocoercivity {J : E → ℝ} {g : E → E}
    (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v) (hdiff : Differentiable ℝ J)
    {κ L_S : ℝ} (hκ : 0 < κ) (hL : 0 < L_S)
    (hmono : ∀ u v : E, κ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : E, ‖g u - g v‖ ≤ L_S * ‖u - v‖) (u v : E) :
    κ * L_S * ‖u - v‖ ^ 2 + ‖g u - g v‖ ^ 2 ≤ (L_S + κ) * ⟪g u - g v, u - v⟫_ℝ := by
  by_cases huv : u = v
  · subst huv; simp
  · have hκleL : κ ≤ L_S := le_of_strong_monotone_lipschitz huv (hmono u v) (hlip u v)
    rcases eq_or_lt_of_le hκleL with rfl | hκltL
    · have h1 := hmono u v
      have h2 : ‖g u - g v‖ ^ 2 ≤ (κ * ‖u - v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hlip u v) 2
      nlinarith
    · let M : ℝ := L_S - κ
      have hM : 0 < M := sub_pos.mpr hκltL
      let h : E → ℝ := fun x ↦ J x - (κ / 2) * ‖x‖ ^ 2
      let gh : E → E := fun x ↦ g x - κ • x
      have hquad : ∀ x y : E,
          (κ / 2) * ‖y‖ ^ 2 - (κ / 2) * ‖x‖ ^ 2 - κ * ⟪x, y - x⟫_ℝ = (κ / 2) * ‖y - x‖ ^ 2 := by
        intro x y
        have hny : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
          have : y = x + (y - x) := by abel
          conv_lhs => rw [this, norm_add_sq_real]
        rw [hny]; ring
      have hconv : ∀ x y : E, h x + ⟪gh x, y - x⟫_ℝ ≤ h y := fun x y ↦ by
        have hsc := hilbert_strong_convexity convex_univ hg (fun α _ ↦ hdiff α)
          (fun α _ β _ ↦ hmono α β) (Set.mem_univ x) (Set.mem_univ y)
        dsimp only [h, gh]; rw [inner_sub_left, real_inner_smul_left]; linarith [hquad x y]
      have hdesc : ∀ x y : E, h y ≤ h x + ⟪gh x, y - x⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2 := fun x y ↦ by
        have hdl := hilbert_descent_lemma convex_univ hg (fun α _ ↦ hdiff α)
          (fun α _ β _ ↦ hlip α β) (Set.mem_univ x) (Set.mem_univ y)
        dsimp only [h, gh, M]; rw [inner_sub_left, real_inner_smul_left]; linarith [hquad x y]
      have hbh_one : ∀ x y : E,
          h x + ⟪gh x, y - x⟫_ℝ + (1 / (2 * M)) * ‖gh y - gh x‖ ^ 2 ≤ h y := by
        intro x y
        let z : E := y - (1 / M) • (gh y - gh x)
        have h1 := hconv x z
        have h2 := hdesc y z
        have hzx : z - x = (y - x) - (1 / M) • (gh y - gh x) := by dsimp only [z]; abel
        have hzy : z - y = (-(1 / M)) • (gh y - gh x) := by dsimp only [z]; rw [neg_smul]; abel
        rw [hzx, inner_sub_right, real_inner_smul_right] at h1
        rw [hzy, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (one_div_pos.mpr hM), mul_pow] at h2
        have hin_diff : ⟪gh y, gh y - gh x⟫_ℝ - ⟪gh x, gh y - gh x⟫_ℝ = ‖gh y - gh x‖ ^ 2 := by
          rw [← inner_sub_left, real_inner_self_eq_norm_sq]
        have hcoef : (1 / M) * ‖gh y - gh x‖ ^ 2 - (M / 2) * ((1 / M) ^ 2 * ‖gh y - gh x‖ ^ 2) =
            (1 / (2 * M)) * ‖gh y - gh x‖ ^ 2 := by field_simp; ring
        have hcomb : h x + ⟪gh x, y - x⟫_ℝ +
            ((1 / M) * (⟪gh y, gh y - gh x⟫_ℝ - ⟪gh x, gh y - gh x⟫_ℝ) -
              (M / 2) * ((1 / M) ^ 2 * ‖gh y - gh x‖ ^ 2)) ≤ h y := by linarith
        rwa [hin_diff, hcoef] at hcomb
      have hbh_uv := hbh_one u v
      have hbh_vu := hbh_one v u
      have hinner_eq : -(⟪gh u, v - u⟫_ℝ + ⟪gh v, u - v⟫_ℝ) = ⟪gh u - gh v, u - v⟫_ℝ := by
        have hvsub : v - u = -(u - v) := by abel
        have hsub : ⟪gh u - gh v, u - v⟫_ℝ = ⟪gh u, u - v⟫_ℝ - ⟪gh v, u - v⟫_ℝ :=
          inner_sub_left (gh u) (gh v) (u - v)
        rw [hsub, hvsub, inner_neg_right]; ring
      have hhalf : (1 / (2 * M)) * ‖gh u - gh v‖ ^ 2 + (1 / (2 * M)) * ‖gh u - gh v‖ ^ 2 =
          (1 / M) * ‖gh u - gh v‖ ^ 2 := by field_simp; ring
      have hbh_sum : (1 / M) * ‖gh u - gh v‖ ^ 2 ≤ ⟪gh u - gh v, u - v⟫_ℝ := by
        have hadd : (1 / (2 * M)) * ‖gh v - gh u‖ ^ 2 + (1 / (2 * M)) * ‖gh u - gh v‖ ^ 2 ≤
            -(⟪gh u, v - u⟫_ℝ + ⟪gh v, u - v⟫_ℝ) := by linarith
        rwa [norm_sub_rev (gh v) (gh u), hhalf, hinner_eq] at hadd
      have hbh_mul : ‖gh u - gh v‖ ^ 2 ≤ M * ⟪gh u - gh v, u - v⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hbh_sum hM.le
        rwa [← mul_assoc, mul_one_div_cancel hM.ne', one_mul] at this
      have hgh_diff : gh u - gh v = (g u - g v) - κ • (u - v) := by
        dsimp only [gh]; rw [smul_sub]; abel
      have hgh_norm : ‖gh u - gh v‖ ^ 2 =
          ‖g u - g v‖ ^ 2 - 2 * κ * ⟪g u - g v, u - v⟫_ℝ + κ ^ 2 * ‖u - v‖ ^ 2 := by
        rw [hgh_diff, norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hκ.le, mul_pow]; ring
      have hgh_inner : ⟪gh u - gh v, u - v⟫_ℝ = ⟪g u - g v, u - v⟫_ℝ - κ * ‖u - v‖ ^ 2 := by
        rw [hgh_diff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hgh_norm, hgh_inner] at hbh_mul; dsimp only [M] at hbh_mul; nlinarith

private lemma hilbert_grad_step_contraction {J : E → ℝ} {g : E → E}
    (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v) (hdiff : Differentiable ℝ J)
    {κ L_S t : ℝ} (hκ : 0 < κ) (hL : 0 < L_S) (ht0 : 0 < t) (htL : t ≤ 1 / L_S)
    (hmono : ∀ u v : E, κ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : E, ‖g u - g v‖ ≤ L_S * ‖u - v‖) (u v : E) :
    ‖(u - t • g u) - (v - t • g v)‖ ≤ (1 - t * κ) * ‖u - v‖ := by
  by_cases huv : u = v
  · subst huv; simp
  · have hκleL : κ ≤ L_S := le_of_strong_monotone_lipschitz huv (hmono u v) (hlip u v)
    have h1sub : 0 ≤ 1 - t * κ := by
      have : t * κ ≤ 1 :=
        (mul_le_mul htL hκleL hκ.le (by positivity)).trans_eq (one_div_mul_cancel hL.ne')
      linarith
    have h2sub : 0 ≤ 2 - t * (L_S + κ) := by
      have hsum : L_S + κ ≤ 2 * L_S := by linarith
      have : t * (L_S + κ) ≤ 2 :=
        (mul_le_mul htL hsum (by positivity) (by positivity)).trans_eq (by field_simp)
      linarith
    have hcoco := hilbert_nesterov_cocoercivity hg hdiff hκ hL hmono hlip u v
    have hm := hmono u v
    refine le_of_sq_le_sq ?_ (mul_nonneg h1sub (norm_nonneg _))
    have hsub : (u - t • g u) - (v - t • g v) = (u - v) - t • (g u - g v) := by
      rw [smul_sub]; abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (g u - g v) (u - v),
      norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, mul_pow]
    have h1 : t ^ 2 * ‖g u - g v‖ ^ 2 ≤
        t ^ 2 * ((L_S + κ) * ⟪g u - g v, u - v⟫_ℝ - κ * L_S * ‖u - v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h2 : t * (2 - t * (L_S + κ)) * (κ * ‖u - v‖ ^ 2) ≤
        t * (2 - t * (L_S + κ)) * ⟪g u - g v, u - v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg ht0.le h2sub)
    nlinarith

private lemma hilbert_iter_rate {T : E → E} {κ L_S t : ℝ} (hκ : 0 < κ) (hL : 0 < L_S)
    (htL : t ≤ 1 / L_S) {g : E → E}
    (hmono : ∀ u v : E, κ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hlip : ∀ u v : E, ‖g u - g v‖ ≤ L_S * ‖u - v‖) {αStar : E} (hfix : T αStar = αStar)
    (hstep : ∀ u : E, ‖T u - T αStar‖ ≤ (1 - t * κ) * ‖u - αStar‖) (α₀ : E) :
    ∀ k : ℕ, ‖T^[k] α₀ - αStar‖ ≤ (1 - t * κ) ^ k * ‖α₀ - αStar‖ := by
  by_cases h0 : α₀ = αStar
  · intro k
    have heq : T^[k] α₀ = αStar := by
      induction k with
      | zero => exact h0
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [heq, h0, sub_self, norm_zero, mul_zero]
  · have hκleL : κ ≤ L_S := le_of_strong_monotone_lipschitz h0 (hmono α₀ αStar) (hlip α₀ αStar)
    have h1sub : 0 ≤ 1 - t * κ := by
      have : t * κ ≤ 1 :=
        (mul_le_mul htL hκleL hκ.le (by positivity)).trans_eq (one_div_mul_cancel hL.ne')
      linarith
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc
          ‖T (T^[k] α₀) - αStar‖ = ‖T (T^[k] α₀) - T αStar‖ := by rw [hfix]
          _ ≤ (1 - t * κ) * ‖T^[k] α₀ - αStar‖ := hstep _
          _ ≤ (1 - t * κ) * ((1 - t * κ) ^ k * ‖α₀ - αStar‖) :=
              mul_le_mul_of_nonneg_left ih h1sub
          _ = (1 - t * κ) ^ (k + 1) * ‖α₀ - αStar‖ := by rw [pow_succ']; ring

end HilbertAnalysisPrivate

section HilbertCompletePrivate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection onto a nonempty closed convex subset `K` of a real Hilbert space. -/
def convexProj {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (u : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKcvx u)

/-- `convexProj` lands in `K`. -/
theorem convexProj_mem {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (u : E) : convexProj hKne hKcl hKcvx u ∈ K :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKcvx u)).1

/-- Variational inequality characterizing the metric projection onto a closed convex set `K`. -/
theorem convexProj_inner_le_zero {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (u : E) :
    ∀ w ∈ K, ⟪u - convexProj hKne hKcl hKcvx u, w - convexProj hKne hKcl hKcvx u⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hKcvx (convexProj_mem hKne hKcl hKcvx u)).mp
    (Classical.choose_spec
      (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKcvx u)).2

/-- Equivalence between `v = convexProj ... u` and the projection variational inequality. -/
theorem eq_convexProj_iff {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) {u v : E} (hv : v ∈ K) :
    v = convexProj hKne hKcl hKcvx u ↔ ∀ w ∈ K, ⟪u - v, w - v⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl; exact convexProj_inner_le_zero hKne hKcl hKcvx u
  · intro hvi
    set p := convexProj hKne hKcl hKcvx u
    have h1 : ⟪u - v, p - v⟫_ℝ ≤ 0 := hvi p (convexProj_mem hKne hKcl hKcvx u)
    have h2 : ⟪u - p, v - p⟫_ℝ ≤ 0 := convexProj_inner_le_zero hKne hKcl hKcvx u v hv
    have h3 : ⟪p - u, p - v⟫_ℝ ≤ 0 := by
      have hpu : p - u = -(u - p) := by abel
      have hpv : p - v = -(v - p) := by abel
      rw [hpu, hpv, inner_neg_left, inner_neg_right, neg_neg]; exact h2
    have hsplit : (u - v) + (p - u) = p - v := by abel
    have h4 : ‖p - v‖ ^ 2 ≤ 0 :=
      calc ‖p - v‖ ^ 2 = ⟪(u - v) + (p - u), p - v⟫_ℝ := by rw [hsplit, real_inner_self_eq_norm_sq]
        _ = ⟪u - v, p - v⟫_ℝ + ⟪p - u, p - v⟫_ℝ := inner_add_left _ _ _
        _ ≤ 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm h4 (sq_nonneg _))))).symm

/-- Nonexpansiveness of the metric projection onto a closed convex set `K`. -/
theorem convexProj_nonexpansive {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) (u₁ u₂ : E) :
    ‖convexProj hKne hKcl hKcvx u₁ - convexProj hKne hKcl hKcvx u₂‖ ≤ ‖u₁ - u₂‖ := by
  set p₁ := convexProj hKne hKcl hKcvx u₁
  set p₂ := convexProj hKne hKcl hKcvx u₂
  have h1 : ⟪u₁ - p₁, p₂ - p₁⟫_ℝ ≤ 0 :=
    convexProj_inner_le_zero hKne hKcl hKcvx u₁ p₂ (convexProj_mem hKne hKcl hKcvx u₂)
  have h2 : ⟪u₂ - p₂, p₁ - p₂⟫_ℝ ≤ 0 :=
    convexProj_inner_le_zero hKne hKcl hKcvx u₂ p₁ (convexProj_mem hKne hKcl hKcvx u₁)
  have h1' : ⟪p₁ - u₁, p₁ - p₂⟫_ℝ ≤ 0 := by
    have ha : p₁ - u₁ = -(u₁ - p₁) := by abel
    have hb : p₁ - p₂ = -(p₂ - p₁) := by abel
    rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg]; exact h1
  have hsplit : (u₁ - u₂) + (p₁ - u₁) + (u₂ - p₂) = p₁ - p₂ := by abel
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ :=
    calc
      ‖p₁ - p₂‖ ^ 2 = ⟪(u₁ - u₂) + (p₁ - u₁) + (u₂ - p₂), p₁ - p₂⟫_ℝ := by
          rw [hsplit, real_inner_self_eq_norm_sq]
      _ = ⟪u₁ - u₂, p₁ - p₂⟫_ℝ + ⟪p₁ - u₁, p₁ - p₂⟫_ℝ + ⟪u₂ - p₂, p₁ - p₂⟫_ℝ := by
          rw [inner_add_left, inner_add_left]
      _ ≤ ⟪u₁ - u₂, p₁ - p₂⟫_ℝ := by linarith
      _ ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
  by_cases hp : ‖p₁ - p₂‖ = 0
  · rw [hp]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))

/-- `convexProj` fixes points already in `K`. -/
theorem convexProj_eq_self_of_mem {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) {u : E} (hu : u ∈ K) : convexProj hKne hKcl hKcvx u = u :=
  ((eq_convexProj_iff hKne hKcl hKcvx hu).mpr fun _ _ ↦ by simp).symm

private lemma hilbert_existsUnique_minimizer {K : Set E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K)
    {J : E → ℝ} {g : E → E} (hg : ∀ x v, ⟪g x, v⟫_ℝ = fderiv ℝ J x v)
    (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α) {κ L_S : ℝ} (hκ : 0 < κ) (hL : 0 < L_S)
    (hmono : ∀ α ∈ K, ∀ β ∈ K, κ * ‖α - β‖ ^ 2 ≤ ⟪g α - g β, α - β⟫_ℝ)
    (hlip : ∀ α ∈ K, ∀ β ∈ K, ‖g α - g β‖ ≤ L_S * ‖α - β‖) :
    ∃! αStar : E, αStar ∈ K ∧ (∀ α ∈ K, J αStar ≤ J α) ∧
      (∀ α ∈ K, 0 ≤ ⟪g αStar, α - αStar⟫_ℝ) := by
  have hex_vi : ∃ αStar ∈ K, ∀ α ∈ K, 0 ≤ ⟪g αStar, α - αStar⟫_ℝ := by
    by_cases hsub : K.Subsingleton
    · obtain ⟨α₀, hα₀⟩ := hKne
      exact ⟨α₀, hα₀, fun α hα ↦ by rw [hsub hα hα₀, sub_self, inner_zero_right]⟩
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hsub
      have hκleL : κ ≤ L_S :=
        le_of_strong_monotone_lipschitz hne (hmono x₁ hx₁ x₂ hx₂) (hlip x₁ hx₁ x₂ hx₂)
      let ρ : ℝ := κ / (2 * L_S ^ 2)
      have hρ_pos : 0 < ρ := div_pos hκ (by positivity)
      let q2 : ℝ := 1 - (3 / 4 : ℝ) * (κ / L_S) ^ 2
      have hratio_pos : 0 < (κ / L_S) ^ 2 := sq_pos_of_pos (div_pos hκ hL)
      have hratio_le : (κ / L_S) ^ 2 ≤ 1 := by
        have hle1 : κ / L_S ≤ 1 := (div_le_one hL).mpr hκleL
        nlinarith [div_nonneg hκ.le hL.le]
      have hq2_nonneg : 0 ≤ q2 := by dsimp only [q2]; linarith
      have hq2_lt : q2 < 1 := by dsimp only [q2]; linarith
      let q : ℝ≥0 := ⟨Real.sqrt q2, Real.sqrt_nonneg q2⟩
      have hq_lt : q < 1 := by
        change Real.sqrt q2 < 1; rw [Real.sqrt_lt' one_pos, one_pow]; exact hq2_lt
      let T : K → K := fun x ↦
        ⟨convexProj hKne hKcl hKcvx (x.1 - ρ • g x.1), convexProj_mem hKne hKcl hKcvx _⟩
      have hT_contr : ContractingWith q T := by
        refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        have hproj := convexProj_nonexpansive hKne hKcl hKcvx (x.1 - ρ • g x.1) (y.1 - ρ • g y.1)
        have hsub_eq :
            (x.1 - ρ • g x.1) - (y.1 - ρ • g y.1) = (x.1 - y.1) - ρ • (g x.1 - g y.1) := by
          rw [smul_sub]; abel
        have hexp : ‖(x.1 - y.1) - ρ • (g x.1 - g y.1)‖ ^ 2 =
            ‖x.1 - y.1‖ ^ 2 - 2 * ρ * ⟪g x.1 - g y.1, x.1 - y.1⟫_ℝ +
              ρ ^ 2 * ‖g x.1 - g y.1‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (g x.1 - g y.1) (x.1 - y.1),
            norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_pow]; ring
        have hm := hmono x.1 x.2 y.1 y.2
        have hlsq : ‖g x.1 - g y.1‖ ^ 2 ≤ (L_S * ‖x.1 - y.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hlip x.1 x.2 y.1 y.2) 2
        have hcoef : 1 - 2 * ρ * κ + ρ ^ 2 * L_S ^ 2 = q2 := by
          dsimp only [ρ, q2]; field_simp; ring
        calc
          ‖(T x).1 - (T y).1‖ ^ 2 ≤ ‖(x.1 - ρ • g x.1) - (y.1 - ρ • g y.1)‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hproj 2
          _ = ‖x.1 - y.1‖ ^ 2 - 2 * ρ * ⟪g x.1 - g y.1, x.1 - y.1⟫_ℝ +
                ρ ^ 2 * ‖g x.1 - g y.1‖ ^ 2 := by rw [hsub_eq, hexp]
          _ ≤ (1 - 2 * ρ * κ + ρ ^ 2 * L_S ^ 2) * ‖x.1 - y.1‖ ^ 2 := by nlinarith [sq_nonneg ρ]
          _ = (Real.sqrt q2 * ‖x.1 - y.1‖) ^ 2 := by rw [hcoef, mul_pow, Real.sq_sqrt hq2_nonneg]
      have : Nonempty K := hKne.to_subtype
      have : CompleteSpace K := hKcl.isComplete.completeSpace_coe
      let xStar : K := hT_contr.fixedPoint T
      have hproj_eq : xStar.1 = convexProj hKne hKcl hKcvx (xStar.1 - ρ • g xStar.1) :=
        (congrArg Subtype.val hT_contr.fixedPoint_isFixedPt).symm
      have hvi := (eq_convexProj_iff hKne hKcl hKcvx xStar.2).mp hproj_eq
      refine ⟨xStar.1, xStar.2, fun α hα ↦ ?_⟩
      have hαvi := hvi α hα
      have hsub : xStar.1 - ρ • g xStar.1 - xStar.1 = -(ρ • g xStar.1) := by abel
      rw [hsub, inner_neg_left, real_inner_smul_left] at hαvi
      exact nonneg_of_mul_nonneg_right (by linarith) hρ_pos
  obtain ⟨αStar, hαStarK, hαStarvi⟩ := hex_vi
  refine ⟨αStar, ⟨hαStarK, fun α hα ↦ ?_, hαStarvi⟩, ?_⟩
  · have hsc := hilbert_strong_convexity hKcvx hg hdiff hmono hαStarK hα
    have hvi := hαStarvi α hα
    nlinarith [sq_nonneg ‖α - αStar‖]
  · rintro β ⟨hβK, hβmin, _⟩
    have hsc := hilbert_strong_convexity hKcvx hg hdiff hmono hαStarK hβK
    have hvi := hαStarvi β hβK
    have hle := hβmin αStar hαStarK
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith) (sq_nonneg _))))

end HilbertCompletePrivate

section Remark43

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Projected Sobolev-gradient descent iterates on a nonempty closed convex set `K ⊆ H¹(Ω)`. -/
@[expose] def projectedSobolevGradIter {K : Set (RealH1 Ω)} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ)
    (α₀ : RealH1 Ω) : ℕ → RealH1 Ω
  | 0 => α₀
  | k + 1 =>
      convexProj hKne hKcl hKcvx
        (sobolevGradStep hμ J (t k) (projectedSobolevGradIter hKne hKcl hKcvx hμ J t α₀ k))

@[simp]
theorem projectedSobolevGradIter_zero {K : Set (RealH1 Ω)} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ) (α₀ : RealH1 Ω) :
    projectedSobolevGradIter hKne hKcl hKcvx hμ J t α₀ 0 = α₀ := rfl

@[simp]
theorem projectedSobolevGradIter_succ {K : Set (RealH1 Ω)} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKcvx : Convex ℝ K) {μ : ℝ} (hμ : 0 < μ) (J : RealH1 Ω → ℝ) (t : ℕ → ℝ) (α₀ : RealH1 Ω)
    (k : ℕ) :
    projectedSobolevGradIter hKne hKcl hKcvx hμ J t α₀ (k + 1) =
      convexProj hKne hKcl hKcvx
        (projectedSobolevGradIter hKne hKcl hKcvx hμ J t α₀ k -
          t k • sobolevGrad hμ
            (fderiv ℝ J (projectedSobolevGradIter hKne hKcl hKcvx hμ J t α₀ k))) := rfl

/-- Strong convexity inequality implied by `κ`-strong monotonicity of the `μ = 1` Sobolev gradient
on a convex set `K`. -/
theorem strong_convexity_of_strong_monotonicity {K : Set (RealH1 Ω)} (hKcvx : Convex ℝ K)
    {J : RealH1 Ω → ℝ} (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α) {κ : ℝ}
    (hmono : ∀ α ∈ K, ∀ β ∈ K,
      κ * ‖α - β‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ J α) - sobolevGrad one_pos (fderiv ℝ J β), α - β⟫_ℝ)
    {u v : RealH1 Ω} (hu : u ∈ K) (hv : v ∈ K) :
    J u + ⟪sobolevGrad one_pos (fderiv ℝ J u), v - u⟫_ℝ + (κ / 2) * ‖v - u‖ ^ 2 ≤ J v :=
  hilbert_strong_convexity hKcvx (fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v)
    hdiff hmono hu hv

/-- Descent lemma implied by `L_S`-Lipschitz continuity of the `μ = 1` Sobolev gradient on a convex
set `K`. -/
theorem descent_lemma_of_lipschitz_grad {K : Set (RealH1 Ω)} (hKcvx : Convex ℝ K)
    {J : RealH1 Ω → ℝ} (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α) {L_S : ℝ}
    (hlip : ∀ α ∈ K, ∀ β ∈ K,
      ‖sobolevGrad one_pos (fderiv ℝ J α) - sobolevGrad one_pos (fderiv ℝ J β)‖ ≤
        L_S * ‖α - β‖)
    {u v : RealH1 Ω} (hu : u ∈ K) (hv : v ∈ K) :
    J v ≤ J u + ⟪sobolevGrad one_pos (fderiv ℝ J u), v - u⟫_ℝ + (L_S / 2) * ‖v - u‖ ^ 2 :=
  hilbert_descent_lemma hKcvx (fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v)
    hdiff hlip hu hv

/-- **Remark 4.3 (part 1, unique minimizer & variational characterization)**: on a nonempty closed
convex set `K ⊆ H¹(Ω)`, if the `μ = 1` Sobolev gradient is `κ`-strongly monotone (`0 < κ`) and
`L_S`-Lipschitz (`0 < L_S`) on `K`, then `J` admits a unique minimizer `αStar ∈ K`, characterized by
the variational inequality `∀ α ∈ K, 0 ≤ ⟪∇_{H¹} J(αStar), α - αStar⟫_ℝ`
(`rem:coercivity_condition_for_the_Sobolev_gradient`, `main.tex:1445-1460`). -/
theorem remark_4_3_existsUnique_minimizer {K : Set (RealH1 Ω)}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K)
    {J : RealH1 Ω → ℝ} (hdiff : ∀ α ∈ K, DifferentiableAt ℝ J α)
    {κ L_S : ℝ} (hκ : 0 < κ) (hL : 0 < L_S)
    (hmono : ∀ α ∈ K, ∀ β ∈ K,
      κ * ‖α - β‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ J α) - sobolevGrad one_pos (fderiv ℝ J β), α - β⟫_ℝ)
    (hlip : ∀ α ∈ K, ∀ β ∈ K,
      ‖sobolevGrad one_pos (fderiv ℝ J α) - sobolevGrad one_pos (fderiv ℝ J β)‖ ≤
        L_S * ‖α - β‖) :
    ∃! αStar : RealH1 Ω, αStar ∈ K ∧ (∀ α ∈ K, J αStar ≤ J α) ∧
      (∀ α ∈ K, 0 ≤ ⟪sobolevGrad one_pos (fderiv ℝ J αStar), α - αStar⟫_ℝ) :=
  hilbert_existsUnique_minimizer hKne hKcl hKcvx
    (fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v) hdiff hκ hL hmono hlip

/-- **Nesterov co-coercivity**: if `J : RealH1 Ω → ℝ` is Fréchet differentiable everywhere and its
`μ = 1` Sobolev gradient `g` is `κ`-strongly monotone (`0 < κ`) and `L_S`-Lipschitz (`0 < L_S`) on
`RealH1 Ω`, then `κ * L_S * ‖u - v‖² + ‖g u - g v‖² ≤ (L_S + κ) * ⟪g u - g v, u - v⟫_ℝ`. -/
theorem nesterov_cocoercivity {J : RealH1 Ω → ℝ} (hdiff : Differentiable ℝ J)
    {κ L_S : ℝ} (hκ : 0 < κ) (hL : 0 < L_S)
    (hmono : ∀ u v : RealH1 Ω,
      κ * ‖u - v‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v), u - v⟫_ℝ)
    (hlip : ∀ u v : RealH1 Ω,
      ‖sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v)‖ ≤
        L_S * ‖u - v‖)
    (u v : RealH1 Ω) :
    κ * L_S * ‖u - v‖ ^ 2 +
        ‖sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v)‖ ^ 2 ≤
      (L_S + κ) *
        ⟪sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v), u - v⟫_ℝ :=
  hilbert_nesterov_cocoercivity (fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v)
    hdiff hκ hL hmono hlip u v

/-- **Remark 4.3 (part 2, unconstrained linear convergence)**: for `0 < t ≤ 1 / L_S`, Algorithm 1
converges linearly to the unique global minimizer `αStar` of `J` with exact rate `(1 - t * κ)^k`
(`rem:coercivity_condition_for_the_Sobolev_gradient`, `main.tex:1460-1466`). -/
theorem remark_4_3_linear_convergence {J : RealH1 Ω → ℝ} (hdiff : Differentiable ℝ J)
    {κ L_S t : ℝ} (hκ : 0 < κ) (hL : 0 < L_S) (ht0 : 0 < t) (htL : t ≤ 1 / L_S)
    (hmono : ∀ u v : RealH1 Ω,
      κ * ‖u - v‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v), u - v⟫_ℝ)
    (hlip : ∀ u v : RealH1 Ω,
      ‖sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v)‖ ≤
        L_S * ‖u - v‖)
    (α₀ : RealH1 Ω) :
    ∃! αStar : RealH1 Ω, (∀ α : RealH1 Ω, J αStar ≤ J α) ∧
      ∀ k : ℕ,
        ‖sobolevGradIter one_pos J (fun _ ↦ t) α₀ k - αStar‖ ≤
          (1 - t * κ) ^ k * ‖α₀ - αStar‖ := by
  have hg : ∀ x v, ⟪sobolevGrad one_pos (fderiv ℝ J x), v⟫_ℝ = fderiv ℝ J x v :=
    fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v
  obtain ⟨αStar, ⟨_, hmin, hvi⟩, huniq⟩ :=
    remark_4_3_existsUnique_minimizer Set.univ_nonempty isClosed_univ convex_univ
      (fun α _ ↦ hdiff α) hκ hL (fun α _ β _ ↦ hmono α β) (fun α _ β _ ↦ hlip α β)
  have hg_zero : sobolevGrad one_pos (fderiv ℝ J αStar) = 0 := by
    have h1 := hvi (αStar - sobolevGrad one_pos (fderiv ℝ J αStar)) (Set.mem_univ _)
    have hsub : αStar - sobolevGrad one_pos (fderiv ℝ J αStar) - αStar =
        -sobolevGrad one_pos (fderiv ℝ J αStar) := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  let T : RealH1 Ω → RealH1 Ω := fun u ↦ sobolevGradStep one_pos J t u
  have hfix : T αStar = αStar := by simp [T, sobolevGradStep, hg_zero]
  have hiter : ∀ k : ℕ, sobolevGradIter one_pos J (fun _ ↦ t) α₀ k = T^[k] α₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  refine ⟨αStar, ⟨fun α ↦ hmin α (Set.mem_univ α), fun k ↦ ?_⟩, ?_⟩
  · rw [hiter k]
    exact hilbert_iter_rate hκ hL htL hmono hlip hfix
      (fun u ↦ hilbert_grad_step_contraction hg hdiff hκ hL ht0 htL hmono hlip u αStar) α₀ k
  · rintro β ⟨hβmin, _⟩
    exact huniq β ⟨Set.mem_univ β, fun α _ ↦ hβmin α,
      hilbert_first_order_opt convex_univ hg (Set.mem_univ β) (hdiff β) fun α _ ↦ hβmin α⟩

/-- **Remark 4.3 (part 3, projected linear convergence on `K`)**: for any nonempty closed convex
subset `K ⊆ H¹(Ω)` and `0 < t ≤ 1 / L_S`, projected Sobolev-gradient descent converges linearly to
the unique minimizer `αStar ∈ K` with exact rate `(1 - t * κ)^k`. -/
theorem remark_4_3_projected_linear_convergence {K : Set (RealH1 Ω)}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcvx : Convex ℝ K)
    {J : RealH1 Ω → ℝ} (hdiff : Differentiable ℝ J)
    {κ L_S t : ℝ} (hκ : 0 < κ) (hL : 0 < L_S) (ht0 : 0 < t) (htL : t ≤ 1 / L_S)
    (hmono : ∀ u v : RealH1 Ω,
      κ * ‖u - v‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v), u - v⟫_ℝ)
    (hlip : ∀ u v : RealH1 Ω,
      ‖sobolevGrad one_pos (fderiv ℝ J u) - sobolevGrad one_pos (fderiv ℝ J v)‖ ≤
        L_S * ‖u - v‖)
    (α₀ : RealH1 Ω) :
    ∃! αStar : RealH1 Ω, αStar ∈ K ∧ (∀ α ∈ K, J αStar ≤ J α) ∧
      ∀ k : ℕ,
        ‖projectedSobolevGradIter hKne hKcl hKcvx one_pos J (fun _ ↦ t) α₀ k - αStar‖ ≤
          (1 - t * κ) ^ k * ‖α₀ - αStar‖ := by
  have hg : ∀ x v, ⟪sobolevGrad one_pos (fderiv ℝ J x), v⟫_ℝ = fderiv ℝ J x v :=
    fun x v ↦ inner_sobolevGrad_one (fderiv ℝ J x) v
  obtain ⟨αStar, ⟨hαStarK, hmin, hvi⟩, huniq⟩ :=
    remark_4_3_existsUnique_minimizer hKne hKcl hKcvx
      (fun α _ ↦ hdiff α) hκ hL (fun α _ β _ ↦ hmono α β) (fun α _ β _ ↦ hlip α β)
  let T : RealH1 Ω → RealH1 Ω := fun u ↦ convexProj hKne hKcl hKcvx (sobolevGradStep one_pos J t u)
  have hfix : T αStar = αStar := by
    symm; rw [eq_convexProj_iff hKne hKcl hKcvx hαStarK]
    intro w hw
    have hsub : sobolevGradStep one_pos J t αStar - αStar =
        -(t • sobolevGrad one_pos (fderiv ℝ J αStar)) := by simp only [sobolevGradStep]; abel
    rw [hsub, inner_neg_left, inner_smul_left_realH1]
    linarith [mul_nonneg ht0.le (hvi w hw)]
  have hiter : ∀ k : ℕ,
      projectedSobolevGradIter hKne hKcl hKcvx one_pos J (fun _ ↦ t) α₀ k = T^[k] α₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  refine ⟨αStar, ⟨hαStarK, hmin, fun k ↦ ?_⟩, ?_⟩
  · rw [hiter k]
    exact hilbert_iter_rate hκ hL htL hmono hlip hfix
      (fun u ↦ (convexProj_nonexpansive hKne hKcl hKcvx _ _).trans
        (hilbert_grad_step_contraction hg hdiff hκ hL ht0 htL hmono hlip u αStar)) α₀ k
  · rintro β ⟨hβK, hβmin, _⟩
    exact huniq β ⟨hβK, hβmin, hilbert_first_order_opt hKcvx hg hβK (hdiff β) hβmin⟩

end Remark43

/-! ### 7. Proposition 4.4: Strong Monotonicity of the `μ`-Weighted Sobolev Gradient -/

section Proposition44

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Finite-dimensional inverse inequality between the `H¹(Ω)` norm and the `L²(Ω)` norm on
`Submodule.span ℝ K`. -/
theorem exists_h1_sq_le_mul_l2_sq_of_finiteDimensional {K : Set (RealH1 Ω)}
    (hKfin : FiniteDimensional ℝ (Submodule.span ℝ K)) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ β ∈ Submodule.span ℝ K,
      ‖β‖ ^ 2 ≤ C_K * ‖TauCeti.W1p.value β‖ ^ 2 := by
  let S' : Submodule ℝ (TauCeti.Sobolev1JetLp volume Ω 2) :=
    (Submodule.span ℝ K).map (TauCeti.W1p volume Ω 2).subtype
  have : FiniteDimensional ℝ S' := Module.Finite.map (Submodule.span ℝ K) _
  let f : S' →ₗ[ℝ] L2Domain Ω :=
    (TauCeti.Sobolev1JetLp.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap.comp S'.subtype
  have hf_apply : ∀ z : S',
      f z = TauCeti.Sobolev1JetLp.value (z : TauCeti.Sobolev1JetLp volume Ω 2) :=
    fun z ↦ TauCeti.Sobolev1JetLp.valueL_apply _
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    rcases x.2 with ⟨u, _, hu⟩
    rcases y.2 with ⟨v, _, hv⟩
    simp only [Submodule.coe_subtype] at hu hv
    have hval : TauCeti.W1p.value u = TauCeti.W1p.value v := by
      rw [hf_apply, hf_apply] at hxy
      rw [TauCeti.W1p.value_coe, TauCeti.W1p.value_coe, hu, hv]
      exact hxy
    exact Subtype.ext (by rw [← hu, ← hv, TauCeti.W1p.ext_value hval])
  obtain ⟨M, hMpos, hanti⟩ := f.exists_antilipschitzWith hker
  have hM : (0 : ℝ) < (M : ℝ) := NNReal.coe_pos.mpr hMpos
  refine ⟨(M : ℝ) ^ 2, sq_pos_of_pos hM, fun β hβ ↦ ?_⟩
  let x : S' := ⟨(β : TauCeti.Sobolev1JetLp volume Ω 2), Submodule.mem_map_of_mem hβ⟩
  have hdist := hanti.le_mul_dist x 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hdist
  have hnx : ‖x‖ = ‖β‖ := rfl
  have hfx : f x = TauCeti.W1p.value β := (hf_apply x).trans (TauCeti.W1p.value_coe β).symm
  rw [hnx, hfx] at hdist
  calc
    ‖β‖ ^ 2 ≤ ((M : ℝ) * ‖TauCeti.W1p.value β‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    _ = (M : ℝ) ^ 2 * ‖TauCeti.W1p.value β‖ ^ 2 := by ring

/-- **Proposition 4.4 (`prop:strong_monotonicity_of_the_Sobolev_gradient`, `main.tex:1471-1537`)**:
for any finite-dimensional subset `K ⊆ H¹(Ω)`, there exists `C_K > 0` depending only on `K` such
that whenever `J` is Fréchet differentiable on `K` and `J'` is `C`-strongly monotone in `L²(Ω)`
over `K`, the `μ`-weighted Sobolev gradient satisfies both `(C / C_K) ‖α₁ - α₂‖²` and the paper's
bound `(min C μ / C_K) ‖α₁ - α₂‖²` (`eq:strong_monotonicity`). -/
theorem proposition_4_4_strong_monotonicity {K : Set (RealH1 Ω)}
    (hKfin : FiniteDimensional ℝ (Submodule.span ℝ K)) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {μ C : ℝ} (hμ : 0 < μ), 0 < C →
        ∀ {J : RealH1 Ω → ℝ},
          (∀ α ∈ K, DifferentiableAt ℝ J α) →
          (∀ α₁ ∈ K, ∀ α₂ ∈ K,
            C * ‖TauCeti.W1p.value (α₁ - α₂)‖ ^ 2 ≤
              fderiv ℝ J α₁ (α₁ - α₂) - fderiv ℝ J α₂ (α₁ - α₂)) →
          ∀ α₁ ∈ K, ∀ α₂ ∈ K,
            (C / C_K) * ‖α₁ - α₂‖ ^ 2 ≤
              weightedH1Form μ
                (sobolevGrad hμ (fderiv ℝ J α₁) - sobolevGrad hμ (fderiv ℝ J α₂)) (α₁ - α₂) ∧
            (min C μ / C_K) * ‖α₁ - α₂‖ ^ 2 ≤
              weightedH1Form μ
                (sobolevGrad hμ (fderiv ℝ J α₁) - sobolevGrad hμ (fderiv ℝ J α₂)) (α₁ - α₂) := by
  obtain ⟨C_K, hCKpos, hCK⟩ := exists_h1_sq_le_mul_l2_sq_of_finiteDimensional hKfin
  refine ⟨C_K, hCKpos, fun {μ C} hμ hC {J} _hJdiff hmono α₁ hα₁ α₂ hα₂ ↦ ?_⟩
  have hmem : α₁ - α₂ ∈ Submodule.span ℝ K :=
    Submodule.sub_mem _ (Submodule.subset_span hα₁) (Submodule.subset_span hα₂)
  have hinv : (1 / C_K) * ‖α₁ - α₂‖ ^ 2 ≤ ‖TauCeti.W1p.value (α₁ - α₂)‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hCKpos]
    linarith [hCK (α₁ - α₂) hmem]
  have hsharp : (C / C_K) * ‖α₁ - α₂‖ ^ 2 ≤
      weightedH1Form μ
        (sobolevGrad hμ (fderiv ℝ J α₁) - sobolevGrad hμ (fderiv ℝ J α₂)) (α₁ - α₂) := by
    rw [weightedH1Form_sub_left, sobolevGrad_spec, sobolevGrad_spec]
    calc
      (C / C_K) * ‖α₁ - α₂‖ ^ 2 = C * ((1 / C_K) * ‖α₁ - α₂‖ ^ 2) := by ring
      _ ≤ C * ‖TauCeti.W1p.value (α₁ - α₂)‖ ^ 2 := mul_le_mul_of_nonneg_left hinv hC.le
      _ ≤ fderiv ℝ J α₁ (α₁ - α₂) - fderiv ℝ J α₂ (α₁ - α₂) := hmono α₁ hα₁ α₂ hα₂
  exact ⟨hsharp, (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left C μ) hCKpos.le) (sq_nonneg _)).trans hsharp⟩

end Proposition44

end Papers.arxiv_2602_01656
