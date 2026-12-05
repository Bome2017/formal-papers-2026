module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinzhang Cheng, "DASH: A Dimensionality
   Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio
   Selection", arXiv:2606.20141, https://arxiv.org/abs/2606.20141. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_20141.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2606_20141.Continuity
import Papers.arxiv_2606_20141.Subproblem

/-!
# Envelope Gradient, Sign/Decay Properties, Frank–Wolfe Updates, and Non-Vacuity

This module formalizes **Theorem 3 (`theo3`)**, **Theorem 4 (`theo4`)**, the gradient component
sign properties from **Section 4.1 (Table 4.1)**, the **Frank–Wolfe feasibility and half-life
decay properties (Section 4.2, Algorithm 1)**, and a **concrete non-degenerate 3-asset joint
non-vacuity witness** verifying that all hypotheses of Lemma 1 and Theorems 2–4 hold
simultaneously across the entire attention polytope `simplexSlice 3 2`.

## Main results

- `Papers.arxiv_2606_20141.lagrangian_optimal_eq_valueFun`: `ℒ*(t) = f*(t)` (line 233).
- `Papers.arxiv_2606_20141.theorem3_hasFDerivAt_valueFun`: Envelope theorem (Theorem 3) in
  Fréchet-derivative form on `Fin p → ℝ`, proved unconditionally without assuming
  differentiability of `(x*, λ*, ν*)`.
- `Papers.arxiv_2606_20141.theorem3_hasGradientAt_valueFun`: Theorem 3 in `HasGradientAt`
  form on `EuclideanSpace ℝ (Fin p)`.
- `Papers.arxiv_2606_20141.theorem4_grad_eq_neg_div`: Exact identity
  `[∇_t f*]_i = -(2 δ / t_i) (x*_i)²` for `t_i ≠ 0`.
- `Papers.arxiv_2606_20141.theorem4_grad_nonpos`: Non-positivity `[∇_t f*]_i ≤ 0` on `𝒯`.
- `Papers.arxiv_2606_20141.theorem4_grad_tendsto_zero_at`: Pointwise limit
  `[∇_t f*]_i → 0` as `t → t₀` with `t₀ i = 0`.
- `Papers.arxiv_2606_20141.theorem4_grad_uniform_bound` and
  `Papers.arxiv_2606_20141.theorem4_grad_tendsto_zero_uniform`: Uniform `O(t_i)` bound and
  limit `[∇_t f*]_i → 0` as `t_i → 0` across all of `𝒯`.
- `Papers.arxiv_2606_20141.boxSensitivity_nonneg`: Table 4.1 box-sensitivity sign property.
- `Papers.arxiv_2606_20141.fwStep_mem_simplexSlice` and
  `Papers.arxiv_2606_20141.fwUnselected_decay_le_half`: Frank–Wolfe feasibility and
  half-life decay properties.
- `Papers.arxiv_2606_20141.portfolio_nonvacuity_witness`: Non-degenerate 3-asset witness.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2606_20141

/-! ### Exact Lagrangian Identities and Theorem 3 (`theo3`) -/

/-- Evaluated at the optimal primal/dual solution `(x*, λ*, ν*)`, the Lagrangian equals `f*(t)`
(Section 3.2, line 233). -/
theorem lagrangian_optimal_eq_valueFun {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ}
    (hpd : (regCov cov δ t).PosDef) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : (feasibleSet l u t).Nonempty)
    (hnd : NonDegenerateAt l u t (optimalPrimal cov μ l u δ t)) :
    lagrangian cov μ l u δ t (optimalPrimal cov μ l u δ t)
      (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) =
      valueFun cov μ l u δ t := by
  have hopt := optimalPrimal_isMinOn (μ := μ) hpd hne
  have hkkt := (existsUnique_kkt_optimal hpd hlu hne hnd).1
  rw [lagrangian_eq_relaxedObj_of_isKKTPoint hkkt, hopt.2.1]

/-- For fixed `(x, λ, ν)`, the Lagrangian is an exact quadratic polynomial in `t`, with linear
part `valueGradFormula` and quadratic remainder `(t - t₀)ᵀ T_x (Σ - δ I) T_x (t - t₀)`. -/
theorem lagrangian_sub_param_eq {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) (μ l u : Fin p → ℝ) (δ : ℝ)
    (t₀ t x : Fin p → ℝ) (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ) :
    lagrangian cov μ l u δ t x lam nu - lagrangian cov μ l u δ t₀ x lam nu =
      dotProduct (valueGradFormula cov μ δ t₀ x lam nu) (t - t₀) +
        dotProduct (t - t₀)
          ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ (t - t₀)) := by
  let M : Matrix (Fin p) (Fin p) ℝ :=
    diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x
  have hcovT : covᵀ = cov := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hcov
  have hMT : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, diagOp_transpose, hcovT, Matrix.mul_assoc]
  have hquad_rewrite : ∀ s : Fin p → ℝ,
      dotProduct x (regCov cov δ s *ᵥ x) =
        dotProduct s (M *ᵥ s) + δ * ∑ i : Fin p, x i ^ 2 := by
    intro s
    rw [dotProduct_regCov_mulVec]
    have hMs : dotProduct s (M *ᵥ s) =
        dotProduct (diagOp s *ᵥ x) (cov *ᵥ (diagOp s *ᵥ x)) -
          δ * ∑ i : Fin p, s i ^ 2 * x i ^ 2 := by
      have hcomm : diagOp x *ᵥ s = diagOp s *ᵥ x := by
        ext i; simp only [diagOp_mulVec]; ring
      have h1 : dotProduct s (M *ᵥ s) =
          dotProduct (diagOp x *ᵥ s) ((cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
            (diagOp x *ᵥ s)) := by
        simp only [M]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, diagOp_transpose]
      rw [h1, hcomm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      congr 2
      simp only [dotProduct, diagOp_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hMs]
    have hsum : ∑ i : Fin p, (1 - s i ^ 2) * x i ^ 2 =
        (∑ i : Fin p, x i ^ 2) - ∑ i : Fin p, s i ^ 2 * x i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsum]
    ring
  have hsym : dotProduct (t - t₀) (M *ᵥ t₀) = dotProduct t₀ (M *ᵥ (t - t₀)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hquad_diff : dotProduct t (M *ᵥ t) - dotProduct t₀ (M *ᵥ t₀) =
      2 * dotProduct (M *ᵥ t₀) (t - t₀) + dotProduct (t - t₀) (M *ᵥ (t - t₀)) := by
    have ht : t = t₀ + (t - t₀) := by abel
    conv_lhs => rw [ht]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsym, dotProduct_comm (M *ᵥ t₀) (t - t₀), hsym]
    ring
  have hlin_mu : dotProduct μ (diagOp t *ᵥ x) - dotProduct μ (diagOp t₀ *ᵥ x) =
      dotProduct (diagOp x *ᵥ μ) (t - t₀) := by
    simp only [dotProduct, diagOp_mulVec, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hlin_lam :
      dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) -
        dotProduct lam (boxMatrix p *ᵥ (diagOp t₀ *ᵥ x) - boxRhs l u) =
        dotProduct (diagOp x *ᵥ ((boxMatrix p)ᵀ *ᵥ lam)) (t - t₀) := by
    simp only [dotProduct, Fintype.sum_sum_type]
    simp_rw [boxConstraint_inl, boxConstraint_inr, diagOp_mulVec, boxMatrix_transpose_mulVec,
      Pi.sub_apply]
    have hrearr :
        (∑ a : Fin p, lam (Sum.inl a) * (l a - t a * x a)) +
            (∑ a : Fin p, lam (Sum.inr a) * (t a * x a - u a)) -
          ((∑ a : Fin p, lam (Sum.inl a) * (l a - t₀ a * x a)) +
            (∑ a : Fin p, lam (Sum.inr a) * (t₀ a * x a - u a))) =
          ((∑ a : Fin p, lam (Sum.inl a) * (l a - t a * x a)) -
            (∑ a : Fin p, lam (Sum.inl a) * (l a - t₀ a * x a))) +
          ((∑ a : Fin p, lam (Sum.inr a) * (t a * x a - u a)) -
            (∑ a : Fin p, lam (Sum.inr a) * (t₀ a * x a - u a))) := by ring
    rw [hrearr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hlin_nu : nu * (∑ i : Fin p, t i * x i - 1) - nu * (∑ i : Fin p, t₀ i * x i - 1) =
      dotProduct (nu • x) (t - t₀) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hsub : nu * (∑ i : Fin p, t i * x i - 1) - nu * (∑ i : Fin p, t₀ i * x i - 1) =
        nu * ((∑ i : Fin p, t i * x i) - ∑ i : Fin p, t₀ i * x i) := by ring
    rw [hsub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hgrad_dot : dotProduct (valueGradFormula cov μ δ t₀ x lam nu) (t - t₀) =
      2 * dotProduct (M *ᵥ t₀) (t - t₀) - dotProduct (diagOp x *ᵥ μ) (t - t₀) +
        dotProduct (diagOp x *ᵥ ((boxMatrix p)ᵀ *ᵥ lam)) (t - t₀) +
        dotProduct (nu • x) (t - t₀) := by
    have hsym_cov : ∀ i j, cov i j = cov j i := fun i j ↦ by
      have h := congr_arg (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A i j) hcovT
      simpa [Matrix.transpose_apply] using h.symm
    have hMt₀ : ∀ i : Fin p, (M *ᵥ t₀) i =
        (x i) ^ 2 * (cov i i - δ) * t₀ i +
          x i * ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * x j := fun i ↦ by
      simp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagOp_mulVec]
      have h1 : ((cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (diagOp x *ᵥ t₀)) i =
          ∑ j : Fin p, (cov i j - δ * (if i = j then 1 else 0)) * (x j * t₀ j) := by
        change ∑ j : Fin p, (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) i j *
          (diagOp x *ᵥ t₀) j = _
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          diagOp_mulVec]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          (cov i j - δ * (if i = j then 1 else 0)) * (x j * t₀ j) =
          ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * x j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [ite_eq_right (fun h ↦ absurd h hne), hsym_cov i j]
        ring
      rw [hrest]
      simp only [↓reduceIte, mul_one]
      ring
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [valueGradFormula_coord hcov, hMt₀ i, diagOp_mulVec, diagOp_mulVec,
      boxMatrix_transpose_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [lagrangian_formula, lagrangian_formula, relaxedObj_formula, relaxedObj_formula,
    hquad_rewrite t, hquad_rewrite t₀, hgrad_dot]
  linarith

/-- At a KKT point `(x*, λ*, ν*)` with `regCov cov δ t` positive semidefinite, `x*` globally
minimizes `y ↦ L(t, y, λ*, ν*)` over all `y ∈ ℝ^p`. -/
theorem lagrangian_le_of_isKKTPoint {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hpsd : (regCov cov δ t).PosSemidef)
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) (y : Fin p → ℝ) :
    lagrangian cov μ l u δ t x lam nu ≤ lagrangian cov μ l u δ t y lam nu := by
  have hobj := relaxedObj_sub_eq (μ := μ) hpsd.isHermitian x y
  have hlam :
      dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ y) - boxRhs l u) -
        dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) =
        dotProduct (diagOp t *ᵥ ((boxMatrix p)ᵀ *ᵥ lam)) (y - x) := by
    simp only [dotProduct, Fintype.sum_sum_type]
    simp_rw [boxConstraint_inl, boxConstraint_inr, diagOp_mulVec, boxMatrix_transpose_mulVec,
      Pi.sub_apply]
    have hrearr :
        (∑ a : Fin p, lam (Sum.inl a) * (l a - t a * y a)) +
            (∑ a : Fin p, lam (Sum.inr a) * (t a * y a - u a)) -
          ((∑ a : Fin p, lam (Sum.inl a) * (l a - t a * x a)) +
            (∑ a : Fin p, lam (Sum.inr a) * (t a * x a - u a))) =
          ((∑ a : Fin p, lam (Sum.inl a) * (l a - t a * y a)) -
            (∑ a : Fin p, lam (Sum.inl a) * (l a - t a * x a))) +
          ((∑ a : Fin p, lam (Sum.inr a) * (t a * y a - u a)) -
            (∑ a : Fin p, lam (Sum.inr a) * (t a * x a - u a))) := by ring
    rw [hrearr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hnu : nu * (∑ i : Fin p, t i * y i - 1) - nu * (∑ i : Fin p, t i * x i - 1) =
      dotProduct (nu • t) (y - x) := by
    have h1 : nu * (∑ i : Fin p, t i * y i - 1) - nu * (∑ i : Fin p, t i * x i - 1) =
        nu * ((∑ i : Fin p, t i * y i) - ∑ i : Fin p, t i * x i) := by ring
    rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hstat_dot : dotProduct ((2 : ℝ) • (regCov cov δ t *ᵥ x) - diagOp t *ᵥ μ +
      diagOp t *ᵥ ((boxMatrix p)ᵀ *ᵥ lam) + nu • t) (y - x) = 0 := by
    rw [hkkt.stationarity, zero_dotProduct]
  have hnn : 0 ≤ dotProduct (y - x) (regCov cov δ t *ᵥ (y - x)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (y - x)
  rw [add_dotProduct, add_dotProduct] at hstat_dot
  rw [lagrangian_formula, lagrangian_formula]
  linarith

/-- For any primal feasible `y ∈ X(t)` and dual feasible `lam ≥ 0`, `L(t, y, lam, nu) ≤ f(t, y)`. -/
theorem lagrangian_le_relaxedObj_of_feasible {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t y : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} (nu : ℝ)
    (hy : y ∈ feasibleSet l u t) (hlam : ∀ a, 0 ≤ lam a) :
    lagrangian cov μ l u δ t y lam nu ≤ relaxedObj cov μ δ t y := by
  rw [lagrangian_formula, (mem_feasibleSet_iff.mp hy).2, sub_self, mul_zero, add_zero]
  have hnonpos : dotProduct lam (boxMatrix p *ᵥ (diagOp t *ᵥ y) - boxRhs l u) ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam a) (feasibleSet_ineq_nonpos hy a)
  linarith

/-- Bound on `|v ⬝ᵥ (M *ᵥ v)|` by the entrywise `ℓ₁` matrix norm times `‖v‖²`. -/
private theorem abs_quad_le_sum_mul_norm_sq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) :
    |dotProduct v (M *ᵥ v)| ≤ (∑ i : Fin p, ∑ j : Fin p, |M i j|) * ‖v‖ ^ 2 := by
  have hexp : dotProduct v (M *ᵥ v) = ∑ i : Fin p, ∑ j : Fin p, M i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hexp]
  calc |∑ i : Fin p, ∑ j : Fin p, M i j * (v i * v j)|
      ≤ ∑ i : Fin p, |∑ j : Fin p, M i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, |M i j * (v i * v j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, |M i j| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        have hprod : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
          rw [sq]
          exact mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg v)
        exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (∑ i : Fin p, ∑ j : Fin p, |M i j|) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_mul]

/-- Bound on `|g ⬝ᵥ v|` by `(∑ᵢ |gᵢ|) * ‖v‖`. -/
private theorem abs_dotProduct_le_sum_abs_mul_norm {p : ℕ} (g v : Fin p → ℝ) :
    |dotProduct g v| ≤ (∑ i : Fin p, |g i|) * ‖v‖ := by
  calc |∑ i : Fin p, g i * v i|
      ≤ ∑ i : Fin p, |g i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, |g i| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i : Fin p, |g i|) * ‖v‖ := by rw [Finset.sum_mul]

/-- **Theorem 3 (`theo3`, Fréchet derivative form)**: At any `t₀` where `regCov cov δ t₀` is
positive definite, `X(t₀)` is nonempty, and Assumption 1 holds, the value function `f*` is
Fréchet differentiable at `t₀` on `ℝ^p` with derivative `dotProductCLM (valueGrad cov μ l u δ t₀)`
— proved unconditionally from Lemma 1 and Theorem 2 without assuming differentiability of
`x*`, `λ*`, or `ν*`. -/
theorem theorem3_hasFDerivAt_valueFun {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t₀ : Fin p → ℝ}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t₀).PosDef)
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hne : (feasibleSet l u t₀).Nonempty)
    (hnd : NonDegenerateFeasible l u t₀) :
    HasFDerivAt (valueFun cov μ l u δ) (dotProductCLM (valueGrad cov μ l u δ t₀)) t₀ := by
  have hprimal := continuousAt_optimalPrimal_and_valueFun (μ := μ) hcov hpd hlu hne hnd
  have hdual := continuousAt_optimalDual (μ := μ) hcov hpd hlu hne hnd
  obtain ⟨_, _, hpd_ev⟩ := regCov_posDef_eventually hcov hpd
  have hopt₀ := optimalPrimal_isMinOn (μ := μ) hpd hne
  set x₀ := optimalPrimal cov μ l u δ t₀
  set lam₀ := optimalDualIneq cov μ l u δ t₀
  set nu₀ := optimalDualEq cov μ l u δ t₀
  set g₀ := valueGrad cov μ l u δ t₀
  have hkkt₀ := (existsUnique_kkt_optimal hpd hlu hne
    (nonDegenerateFeasible_iff.mp hnd x₀ hopt₀.1)).1
  have hkkt_ev : ∀ᶠ t in 𝓝 t₀,
      (regCov cov δ t).PosDef ∧
      optimalPrimal cov μ l u δ t ∈ feasibleSet l u t ∧
      relaxedObj cov μ δ t (optimalPrimal cov μ l u δ t) = valueFun cov μ l u δ t ∧
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t)
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) := by
    filter_upwards [hpd_ev, hprimal.2.2] with t ⟨hpd_t, _⟩ ⟨hne_t, hnd_t⟩
    have hopt_t := optimalPrimal_isMinOn (μ := μ) hpd_t hne_t
    exact ⟨hpd_t, hopt_t.1, hopt_t.2.1, (existsUnique_kkt_optimal hpd_t hlu hne_t hnd_t).1⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- Continuity of valueGradFormula in x (for lower bound) and in (lam, nu) (for upper bound)
  have hcont_g_x : ContinuousAt
      (fun t ↦ ∑ i : Fin p, |valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i -
        g₀ i|) t₀ := by
    have hcoord : ∀ i : Fin p,
        ContinuousAt (fun t ↦ valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i)
          t₀ := fun i ↦ by
      have hexp : (fun t ↦ valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i) =
          fun t ↦ 2 * (optimalPrimal cov μ l u δ t i) ^ 2 * (cov i i - δ) * t₀ i +
            optimalPrimal cov μ l u δ t i * ((lam₀ (Sum.inr i) - lam₀ (Sum.inl i)) + nu₀ - μ i +
              2 * ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * optimalPrimal cov μ l u δ t j) :=
        funext fun t ↦ valueGradFormula_coord hcov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i
      rw [hexp]
      have hcont_f : Continuous fun x : Fin p → ℝ ↦
          2 * (x i) ^ 2 * (cov i i - δ) * t₀ i +
            x i * ((lam₀ (Sum.inr i) - lam₀ (Sum.inl i)) + nu₀ - μ i +
              2 * ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * x j) := by fun_prop
      exact hcont_f.continuousAt.comp hprimal.1
    have hcont_sum : Continuous fun v : Fin p → ℝ ↦ ∑ i : Fin p, |v i - g₀ i| := by fun_prop
    exact hcont_sum.continuousAt.comp (continuousAt_pi.mpr hcoord)
  have hg_x_0 : (∑ i : Fin p, |valueGradFormula cov μ δ t₀ x₀ lam₀ nu₀ i - g₀ i|) = 0 := by
    simp [g₀, x₀, lam₀, nu₀, valueGrad_eq]
  have hcont_g_dual : ContinuousAt
      (fun t ↦ ∑ i : Fin p, |valueGradFormula cov μ δ t₀ x₀
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i - g₀ i|) t₀ := by
    have hcoord : ∀ i : Fin p,
        ContinuousAt (fun t ↦ valueGradFormula cov μ δ t₀ x₀
          (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i) t₀ := fun i ↦ by
      have hexp : (fun t ↦ valueGradFormula cov μ δ t₀ x₀
            (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i) =
          fun t ↦ 2 * (x₀ i) ^ 2 * (cov i i - δ) * t₀ i +
            x₀ i * ((optimalDualIneq cov μ l u δ t (Sum.inr i) -
              optimalDualIneq cov μ l u δ t (Sum.inl i)) + optimalDualEq cov μ l u δ t - μ i +
              2 * ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * x₀ j) :=
        funext fun t ↦ valueGradFormula_coord hcov μ δ t₀ x₀
          (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i
      rw [hexp]
      have hcont_f : Continuous fun z : (Fin p ⊕ Fin p → ℝ) × ℝ ↦
          2 * (x₀ i) ^ 2 * (cov i i - δ) * t₀ i +
            x₀ i * ((z.1 (Sum.inr i) - z.1 (Sum.inl i)) + z.2 - μ i +
              2 * ∑ j ∈ Finset.univ.erase i, t₀ j * cov j i * x₀ j) := by fun_prop
      exact hcont_f.continuousAt.comp (hdual.1.prodMk hdual.2)
    have hcont_sum : Continuous fun v : Fin p → ℝ ↦ ∑ i : Fin p, |v i - g₀ i| := by fun_prop
    exact hcont_sum.continuousAt.comp (continuousAt_pi.mpr hcoord)
  -- Local bound on the quadratic matrix norm M(x) = T_x (cov - δ I) T_x
  let matNorm : (Fin p → ℝ) → ℝ := fun x ↦
    ∑ i : Fin p, ∑ j : Fin p, |x i * (cov i j - δ * (if i = j then 1 else 0)) * x j|
  have hmatNorm_cont : Continuous matNorm := by
    dsimp only [matNorm]
    fun_prop
  have hquad_bound : ∀ x v : Fin p → ℝ,
      |dotProduct v ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ v)| ≤
        matNorm x * ‖v‖ ^ 2 := fun x v ↦ by
    have heq : dotProduct v
        ((diagOp x * (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) * diagOp x) *ᵥ v) =
        dotProduct v (Matrix.of (fun i j ↦ x i * (cov i j - δ * (if i = j then 1 else 0)) * x j)
          *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, diagOp_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ((cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (diagOp x *ᵥ v)) i =
          ∑ j : Fin p, (cov i j - δ * (if i = j then 1 else 0)) * (x j * v j) := by
        change ∑ j : Fin p, (cov - δ • (1 : Matrix (Fin p) (Fin p) ℝ)) i j *
          (diagOp x *ᵥ v) j = _
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          diagOp_mulVec]
      have h2 : (Matrix.of (fun i j ↦ x i * (cov i j - δ * (if i = j then 1 else 0)) * x j)
          *ᵥ v) i =
          ∑ j : Fin p, (x i * (cov i j - δ * (if i = j then 1 else 0)) * x j) * v j := rfl
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [heq]
    simpa only [matNorm, Matrix.of_apply] using
      abs_quad_le_sum_mul_norm_sq
        (Matrix.of fun i j ↦ x i * (cov i j - δ * (if i = j then 1 else 0)) * x j) v
  set Kmat := matNorm x₀ + 1
  have hKmat_pos : 0 < Kmat := by
    have hnn : 0 ≤ matNorm x₀ := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  have hmat_ev : ∀ᶠ t in 𝓝 t₀, matNorm (optimalPrimal cov μ l u δ t) < Kmat := by
    have hc : ContinuousAt (fun t ↦ matNorm (optimalPrimal cov μ l u δ t)) t₀ :=
      hmatNorm_cont.continuousAt.comp hprimal.1
    exact hc.eventually (Iio_mem_nhds (by dsimp only [Kmat, x₀]; linarith))
  have hgx_ev : ∀ᶠ t in 𝓝 t₀,
      ∑ i : Fin p, |valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i - g₀ i| <
        ε / 2 := by
    have hlt : (fun t ↦ ∑ i : Fin p,
        |valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ i - g₀ i|) t₀ <
        ε / 2 := by
      dsimp only
      rw [show optimalPrimal cov μ l u δ t₀ = x₀ from rfl, hg_x_0]
      exact half_pos hε
    exact hcont_g_x.eventually (Iio_mem_nhds hlt)
  have hgd_ev : ∀ᶠ t in 𝓝 t₀,
      ∑ i : Fin p, |valueGradFormula cov μ δ t₀ x₀
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i - g₀ i| < ε / 2 := by
    have hlt : (fun t ↦ ∑ i : Fin p, |valueGradFormula cov μ δ t₀ x₀
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) i - g₀ i|) t₀ < ε / 2 := by
      dsimp only
      rw [show optimalDualIneq cov μ l u δ t₀ = lam₀ from rfl,
        show optimalDualEq cov μ l u δ t₀ = nu₀ from rfl, hg_x_0]
      exact half_pos hε
    exact hcont_g_dual.eventually (Iio_mem_nhds hlt)
  have hclose_ev : ∀ᶠ t in 𝓝 t₀, ‖t - t₀‖ < ε / (2 * Kmat) := by
    have hcont_sub : ContinuousAt (fun t ↦ ‖t - t₀‖) t₀ :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have hlt : ‖t₀ - t₀‖ < ε / (2 * Kmat) := by
      rw [sub_self, norm_zero]
      exact div_pos hε (by positivity)
    exact hcont_sub.eventually (Iio_mem_nhds hlt)
  filter_upwards [hkkt_ev, hmat_ev, hgx_ev, hgd_ev, hclose_ev] with
      t ⟨hpd_t, hxt_feas, hxt_val, hkkt_t⟩ hmat_t hgx_t hgd_t hclose_t
  rw [dotProductCLM_apply, Real.norm_eq_abs, abs_le]
  have hK_mul : Kmat * ‖t - t₀‖ ≤ ε / 2 := by
    calc Kmat * ‖t - t₀‖ ≤ Kmat * (ε / (2 * Kmat)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hclose_t) (le_of_lt hKmat_pos)
      _ = ε / 2 := by field_simp [ne_of_gt hKmat_pos]
  have hmat0_le : matNorm x₀ ≤ Kmat := by linarith
  constructor
  · -- Lower bound: f*(t) - f*(t₀) ≥ L(t, x*(t), λ₀, ν₀) - L(t₀, x*(t), λ₀, ν₀)
    have h1 : lagrangian cov μ l u δ t (optimalPrimal cov μ l u δ t) lam₀ nu₀ ≤
        valueFun cov μ l u δ t := by
      rw [← hxt_val]
      exact lagrangian_le_relaxedObj_of_feasible nu₀ hxt_feas hkkt₀.dual_nonneg
    have h2 : valueFun cov μ l u δ t₀ ≤
        lagrangian cov μ l u δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ := by
      rw [← hopt₀.2.1, ← lagrangian_eq_relaxedObj_of_isKKTPoint hkkt₀]
      exact lagrangian_le_of_isKKTPoint hpd.posSemidef hkkt₀ (optimalPrimal cov μ l u δ t)
    have hexp :=
      lagrangian_sub_param_eq hcov μ l u δ t₀ t (optimalPrimal cov μ l u δ t) lam₀ nu₀
    have hlin_err :
        |dotProduct (valueGradFormula cov μ δ t₀ (optimalPrimal cov μ l u δ t) lam₀ nu₀ - g₀)
          (t - t₀)| ≤ (ε / 2) * ‖t - t₀‖ :=
      le_trans (abs_dotProduct_le_sum_abs_mul_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt hgx_t) (norm_nonneg _))
    have hquad_err : |dotProduct (t - t₀)
        ((diagOp (optimalPrimal cov μ l u δ t) * (cov - δ • 1) *
          diagOp (optimalPrimal cov μ l u δ t)) *ᵥ (t - t₀))| ≤ (ε / 2) * ‖t - t₀‖ := by
      calc _ ≤ matNorm (optimalPrimal cov μ l u δ t) * ‖t - t₀‖ ^ 2 :=
            hquad_bound (optimalPrimal cov μ l u δ t) (t - t₀)
        _ ≤ Kmat * ‖t - t₀‖ ^ 2 := by gcongr
        _ = (Kmat * ‖t - t₀‖) * ‖t - t₀‖ := by ring
        _ ≤ (ε / 2) * ‖t - t₀‖ := by gcongr
    rw [sub_dotProduct] at hlin_err
    linarith [(abs_le.mp hlin_err).1, (abs_le.mp hquad_err).1]
  · -- Upper bound: f*(t) - f*(t₀) ≤ L(t, x₀, λ*(t), ν*(t)) - L(t₀, x₀, λ*(t), ν*(t))
    have h1 : valueFun cov μ l u δ t ≤
        lagrangian cov μ l u δ t x₀ (optimalDualIneq cov μ l u δ t)
          (optimalDualEq cov μ l u δ t) := by
      rw [← hxt_val, ← lagrangian_eq_relaxedObj_of_isKKTPoint hkkt_t]
      exact lagrangian_le_of_isKKTPoint hpd_t.posSemidef hkkt_t x₀
    have h2 : lagrangian cov μ l u δ t₀ x₀ (optimalDualIneq cov μ l u δ t)
        (optimalDualEq cov μ l u δ t) ≤ valueFun cov μ l u δ t₀ := by
      rw [← hopt₀.2.1]
      exact lagrangian_le_relaxedObj_of_feasible _ hopt₀.1 hkkt_t.dual_nonneg
    have hexp := lagrangian_sub_param_eq hcov μ l u δ t₀ t x₀
      (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t)
    have hlin_err : |dotProduct (valueGradFormula cov μ δ t₀ x₀
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) - g₀) (t - t₀)| ≤
        (ε / 2) * ‖t - t₀‖ :=
      le_trans (abs_dotProduct_le_sum_abs_mul_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt hgd_t) (norm_nonneg _))
    have hquad_err : |dotProduct (t - t₀) ((diagOp x₀ * (cov - δ • 1) * diagOp x₀) *ᵥ (t - t₀))| ≤
        (ε / 2) * ‖t - t₀‖ := by
      calc _ ≤ matNorm x₀ * ‖t - t₀‖ ^ 2 := hquad_bound x₀ (t - t₀)
        _ ≤ Kmat * ‖t - t₀‖ ^ 2 := by gcongr
        _ = (Kmat * ‖t - t₀‖) * ‖t - t₀‖ := by ring
        _ ≤ (ε / 2) * ‖t - t₀‖ := by gcongr
    rw [sub_dotProduct] at hlin_err
    linarith [(abs_le.mp hlin_err).2, (abs_le.mp hquad_err).2]

/-- **Theorem 3 (`theo3`, `HasGradientAt` form on `EuclideanSpace ℝ (Fin p)`)**: The value
function viewed on Euclidean space `EuclideanSpace ℝ (Fin p)` has gradient
`valueGrad cov μ l u δ t₀`. -/
theorem theorem3_hasGradientAt_valueFun {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t₀ : Fin p → ℝ}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t₀).PosDef)
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hne : (feasibleSet l u t₀).Nonempty)
    (hnd : NonDegenerateFeasible l u t₀) :
    HasGradientAt
      (fun t : EuclideanSpace ℝ (Fin p) ↦ valueFun cov μ l u δ (EuclideanSpace.equiv (Fin p) ℝ t))
      ((EuclideanSpace.equiv (Fin p) ℝ).symm (valueGrad cov μ l u δ t₀))
      ((EuclideanSpace.equiv (Fin p) ℝ).symm t₀) := by
  let e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] (Fin p → ℝ) := EuclideanSpace.equiv (Fin p) ℝ
  have hf := theorem3_hasFDerivAt_valueFun (μ := μ) hcov hpd hlu hne hnd
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he_t₀ : e (e.symm t₀) = t₀ := e.apply_symm_apply t₀
  have hcont_e : Tendsto e (𝓝 (e.symm t₀)) (𝓝 t₀) := by
    have h := e.continuous.continuousAt (x := e.symm t₀)
    rw [ContinuousAt, he_t₀] at h
    exact h
  have hev := hcont_e.eventually (hf hε)
  filter_upwards [hev] with t ht
  have hinner :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (e.symm (valueGrad cov μ l u δ t₀))) (t - e.symm t₀) =
      dotProductCLM (valueGrad cov μ l u δ t₀) (e t - t₀) := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProductCLM_apply]
    simp only [star_trivial, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (t - e.symm t₀).ofLp i * valueGrad cov μ l u δ t₀ i =
      valueGrad cov μ l u δ t₀ i * (e t i - t₀ i)
    have hsub_i : (t - e.symm t₀).ofLp i = e t i - t₀ i := by
      simp [e]
    rw [hsub_i]
    ring
  have hnorm_le : ‖e t - t₀‖ ≤ ‖t - e.symm t₀‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hsub_i : (e t - t₀) i = (t - e.symm t₀).ofLp i := by simp [e]
    rw [hsub_i]
    exact PiLp.norm_apply_le (t - e.symm t₀) i
  rw [hinner, he_t₀]
  exact le_trans ht (mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hε))

/-! ### Theorem 4 (`theo4`): Non-Positivity and Vanishing Limit of Gradient Components -/

/-- **Theorem 4, core algebraic identity**: At any KKT point `(x, λ, ν)`,
`t_i * [∇_t f*]_i = -2 δ x_i²`. -/
theorem theorem4_grad_mul_coord {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ}
    {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) (i : Fin p) :
    t i * valueGradFormula cov μ δ t x lam nu i = -2 * δ * (x i) ^ 2 := by
  have hsym : ∀ j, cov i j = cov j i := fun j ↦ by
    have hcovT : covᵀ = cov := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hcov
    have h := congr_arg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) hcovT
    simpa [Matrix.transpose_apply] using h.symm
  have hstat := isKKTPoint_stationarity_coord hkkt i
  have hgrad := valueGradFormula_coord hcov μ δ t x lam nu i
  have hsum_split : ∑ j : Fin p, cov i j * (t j * x j) =
      cov i i * (t i * x i) + ∑ j ∈ Finset.univ.erase i, t j * cov j i * x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j]; ring
  rw [hsum_split] at hstat
  rw [hgrad]
  linear_combination x i * hstat

/-- **Theorem 4, closed form for `t_i ≠ 0` (line 744)**:
`[∇_t f*]_i = -(2 δ / t_i) (x*_i)²`. -/
theorem theorem4_grad_eq_neg_div {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ}
    {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hkkt : IsKKTPoint cov μ l u δ t x lam nu) {i : Fin p} (hti : t i ≠ 0) :
    valueGradFormula cov μ δ t x lam nu i = -(2 * δ / t i) * (x i) ^ 2 := by
  have h := theorem4_grad_mul_coord hcov hkkt i
  field_simp [hti]
  linarith

/-- **Theorem 4 (`theo4`, Part 1 — Non-positivity)**: For any `t ∈ 𝒯` with `regCov cov δ t`
positive definite, `δ > 0`, `l < 0 < u`, `X(t)` nonempty, and Assumption 1, every gradient
component `[∇_t f*]_i` is non-positive. -/
theorem theorem4_grad_nonpos {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t).PosDef) (hδ : 0 < δ)
    (ht : t ∈ simplexSlice p k) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : (feasibleSet l u t).Nonempty) (hnd : NonDegenerateFeasible l u t) (i : Fin p) :
    valueGrad cov μ l u δ t i ≤ 0 := by
  have hopt := optimalPrimal_isMinOn (μ := μ) hpd hne
  have hkkt := (existsUnique_kkt_optimal hpd hlu hne
    (nonDegenerateFeasible_iff.mp hnd _ hopt.1)).1
  rw [valueGrad_eq]
  by_cases hti : t i = 0
  · have hx0 : optimalPrimal cov μ l u δ t i = 0 :=
      minimizer_coord_eq_zero_of_zero hδ hopt.1 hopt.2.2 hti
    rw [valueGradFormula_coord hcov, hx0]
    simp
  · rw [theorem4_grad_eq_neg_div hcov hkkt hti]
    have hti_pos : 0 < t i := lt_of_le_of_ne ((mem_simplexSlice_iff.mp ht).1 i).1 (Ne.symm hti)
    have hpos : 0 ≤ (2 * δ / t i) * (optimalPrimal cov μ l u δ t i) ^ 2 := by positivity
    linarith

/-- **Theorem 4 (`theo4`, Part 2 — Pointwise limit)**: At any `t₀` with `t₀ i = 0` where
`regCov cov δ t₀` is positive definite, `X(t₀)` is nonempty, and Assumption 1 holds,
`[∇_t f*]_i → 0` as `t → t₀`. -/
theorem theorem4_grad_tendsto_zero_at {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t₀ : Fin p → ℝ} {i : Fin p}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t₀).PosDef) (hδ : 0 < δ)
    (hlu : ∀ j, l j < 0 ∧ 0 < u j) (hne : (feasibleSet l u t₀).Nonempty)
    (hnd : NonDegenerateFeasible l u t₀) (ht₀i : t₀ i = 0) :
    Tendsto (fun t ↦ valueGrad cov μ l u δ t i) (𝓝 t₀) (𝓝 0) := by
  have hprimal := continuousAt_optimalPrimal_and_valueFun (μ := μ) hcov hpd hlu hne hnd
  have hdual := continuousAt_optimalDual (μ := μ) hcov hpd hlu hne hnd
  have hopt₀ := optimalPrimal_isMinOn (μ := μ) hpd hne
  have hx0 : optimalPrimal cov μ l u δ t₀ i = 0 :=
    minimizer_coord_eq_zero_of_zero hδ hopt₀.1 hopt₀.2.2 ht₀i
  have hval0 : valueGrad cov μ l u δ t₀ i = 0 := by
    rw [valueGrad_eq, valueGradFormula_coord hcov, hx0]
    simp
  have hcont_g : ContinuousAt (fun t ↦ valueGrad cov μ l u δ t i) t₀ := by
    have hexp : (fun t ↦ valueGrad cov μ l u δ t i) = fun t ↦
        2 * (optimalPrimal cov μ l u δ t i) ^ 2 * (cov i i - δ) * t i +
          optimalPrimal cov μ l u δ t i * ((optimalDualIneq cov μ l u δ t (Sum.inr i) -
            optimalDualIneq cov μ l u δ t (Sum.inl i)) + optimalDualEq cov μ l u δ t - μ i +
            2 * ∑ j ∈ Finset.univ.erase i, t j * cov j i * optimalPrimal cov μ l u δ t j) :=
      funext fun t ↦ by rw [valueGrad_eq, valueGradFormula_coord hcov]
    rw [hexp]
    have hcont_f : Continuous fun z : ((Fin p → ℝ) × (Fin p → ℝ)) × ((Fin p ⊕ Fin p → ℝ) × ℝ) ↦
        2 * (z.1.2 i) ^ 2 * (cov i i - δ) * z.1.1 i +
          z.1.2 i * ((z.2.1 (Sum.inr i) - z.2.1 (Sum.inl i)) + z.2.2 - μ i +
            2 * ∑ j ∈ Finset.univ.erase i, z.1.1 j * cov j i * z.1.2 j) := by fun_prop
    exact hcont_f.continuousAt.comp
      ((continuousAt_id.prodMk hprimal.1).prodMk (hdual.1.prodMk hdual.2))
  rw [← hval0]
  exact hcont_g

/-- **Theorem 4 (`theo4`, Part 2 — Uniform linear decay bound on `𝒯`)**: When `cov` is positive
definite, `δ > 0`, `l < 0 < u`, and `X(t)` is nonempty and non-degenerate on `𝒯`, there is a
constant `C ≥ 0` such that `|[∇_t f*]_i| ≤ C * t_i` for every `t ∈ 𝒯` with `t_i ≤ 1 / 2`. -/
theorem theorem4_grad_uniform_bound {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ}
    (hcov : cov.PosDef) (hδ : 0 < δ) (hlu : ∀ j, l j < 0 ∧ 0 < u j)
    (hne : ∀ t ∈ simplexSlice p k, (feasibleSet l u t).Nonempty)
    (hnd : ∀ t ∈ simplexSlice p k, NonDegenerateFeasible l u t) (i : Fin p) :
    ∃ C ≥ 0, ∀ t ∈ simplexSlice p k, t i ≤ 1 / 2 → |valueGrad cov μ l u δ t i| ≤ C * t i := by
  by_cases hT : (simplexSlice p k).Nonempty
  · have hcont := theorem2_continuity (μ := μ) hcov hδ hlu hne hnd
    let numFn : (Fin p → ℝ) → ℝ := fun t ↦
      |μ i - (optimalDualIneq cov μ l u δ t (Sum.inr i) -
        optimalDualIneq cov μ l u δ t (Sum.inl i)) -
        optimalDualEq cov μ l u δ t -
        2 * ∑ j ∈ Finset.univ.erase i, t j * cov i j * optimalPrimal cov μ l u δ t j|
    have hnum_cont : ContinuousOn numFn (simplexSlice p k) := by
      have hf : Continuous fun z : ((Fin p → ℝ) × (Fin p → ℝ)) × ((Fin p ⊕ Fin p → ℝ) × ℝ) ↦
          |μ i - (z.2.1 (Sum.inr i) - z.2.1 (Sum.inl i)) - z.2.2 -
            2 * ∑ j ∈ Finset.univ.erase i, z.1.1 j * cov i j * z.1.2 j| := by fun_prop
      exact hf.comp_continuousOn
        ((continuousOn_id.prodMk hcont.1).prodMk (hcont.2.2.1.prodMk hcont.2.2.2))
    obtain ⟨t_max, _, ht_max⟩ := (simplexSlice_isCompact p k).exists_isMaxOn hT hnum_cont
    set M := numFn t_max
    refine ⟨2 * M ^ 2 / δ, by positivity, fun t ht hti_half ↦ ?_⟩
    have hpd := regCov_posDef_of_posDef hcov hδ (mem_simplexSlice_iff.mp ht).1
    have hopt := optimalPrimal_isMinOn (μ := μ) hpd (hne t ht)
    have hkkt := (existsUnique_kkt_optimal hpd hlu (hne t ht)
      (nonDegenerateFeasible_iff.mp (hnd t ht) _ hopt.1)).1
    by_cases hti : t i = 0
    · have hx0 : optimalPrimal cov μ l u δ t i = 0 :=
        minimizer_coord_eq_zero_of_zero hδ hopt.1 hopt.2.2 hti
      rw [valueGrad_eq, valueGradFormula_coord hcov.isHermitian, hx0, hti]
      simp
    · have hti_pos : 0 < t i := lt_of_le_of_ne ((mem_simplexSlice_iff.mp ht).1 i).1 (Ne.symm hti)
      -- Express x*_i / t_i from KKT stationarity (line 747 of main.tex)
      have hstat := isKKTPoint_stationarity_coord hkkt i
      have hsplit : ∑ j : Fin p, cov i j * (t j * optimalPrimal cov μ l u δ t j) =
          cov i i * (t i * optimalPrimal cov μ l u δ t i) +
            ∑ j ∈ Finset.univ.erase i, t j * cov i j * optimalPrimal cov μ l u δ t j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hsplit] at hstat
      set denom := 2 * (t i) ^ 2 * cov i i + 2 * δ * (1 - (t i) ^ 2)
      set numer := μ i - (optimalDualIneq cov μ l u δ t (Sum.inr i) -
        optimalDualIneq cov μ l u δ t (Sum.inl i)) -
        optimalDualEq cov μ l u δ t -
        2 * ∑ j ∈ Finset.univ.erase i, t j * cov i j * optimalPrimal cov μ l u δ t j
      have hcov_ii : 0 ≤ cov i i := hcov.posSemidef.diag_nonneg
      have hdenom_ge : δ ≤ denom := by
        have h1 : 3 / 4 ≤ 1 - (t i) ^ 2 := by nlinarith
        have h2 : 0 ≤ 2 * (t i) ^ 2 * cov i i := by positivity
        dsimp only [denom]
        nlinarith
      have hdenom_pos : 0 < denom := lt_of_lt_of_le hδ hdenom_ge
      have hrel : denom * optimalPrimal cov μ l u δ t i = t i * numer := by
        dsimp only [denom, numer]
        linarith
      have hnumer_le : |numer| ≤ M := ht_max ht
      have hx_abs : |optimalPrimal cov μ l u δ t i| ≤ (M / δ) * t i := by
        have h1 : denom * |optimalPrimal cov μ l u δ t i| = t i * |numer| := by
          have := congr_arg abs hrel
          rw [abs_mul, abs_mul, abs_of_pos hdenom_pos, abs_of_pos hti_pos] at this
          exact this
        have h2 : δ * |optimalPrimal cov μ l u δ t i| ≤ t i * M := by
          calc δ * |optimalPrimal cov μ l u δ t i|
              ≤ denom * |optimalPrimal cov μ l u δ t i| := by gcongr
            _ = t i * |numer| := h1
            _ ≤ t i * M := by gcongr
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      rw [valueGrad_eq, theorem4_grad_eq_neg_div hcov.isHermitian hkkt hti, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * δ / t i), abs_pow, sq_abs]
      have hsq : |optimalPrimal cov μ l u δ t i| ^ 2 ≤ ((M / δ) * t i) ^ 2 := by
        nlinarith [abs_nonneg (optimalPrimal cov μ l u δ t i)]
      calc (2 * δ / t i) * (optimalPrimal cov μ l u δ t i) ^ 2
          = (2 * δ / t i) * |optimalPrimal cov μ l u δ t i| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * δ / t i) * ((M / δ) * t i) ^ 2 := by gcongr
        _ = (2 * M ^ 2 / δ) * t i := by field_simp [ne_of_gt hδ, hti]
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    exact ⟨0, le_rfl, fun t ht ↦ by simp [hT] at ht⟩

/-- **Theorem 4 (`theo4`, Part 2 — Uniform sequential limit)**: For any sequence `seq` in `𝒯`
with `seq n i → 0` (even if `seq` does not converge in other coordinates),
`[∇_{seq n} f*]_i → 0`. -/
theorem theorem4_grad_tendsto_zero_uniform {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ}
    (hcov : cov.PosDef) (hδ : 0 < δ) (hlu : ∀ j, l j < 0 ∧ 0 < u j)
    (hne : ∀ t ∈ simplexSlice p k, (feasibleSet l u t).Nonempty)
    (hnd : ∀ t ∈ simplexSlice p k, NonDegenerateFeasible l u t) (i : Fin p)
    {seq : ℕ → Fin p → ℝ} (hmem : ∀ n, seq n ∈ simplexSlice p k)
    (hzero : Tendsto (fun n ↦ seq n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ valueGrad cov μ l u δ (seq n) i) atTop (𝓝 0) := by
  obtain ⟨C, hC_nn, hbound⟩ := theorem4_grad_uniform_bound (μ := μ) hcov hδ hlu hne hnd i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := hzero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have h2 := hzero.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (C + 1) by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hlt1 : seq n i < 1 / 2 := (hN n hn).1
  have hlt2 : seq n i < ε / (C + 1) := (hN n hn).2
  have hnn : 0 ≤ seq n i := ((mem_simplexSlice_iff.mp (hmem n)).1 i).1
  calc |valueGrad cov μ l u δ (seq n) i|
      ≤ C * seq n i := hbound (seq n) (hmem n) (le_of_lt hlt1)
    _ ≤ (C + 1) * seq n i := by nlinarith
    _ < (C + 1) * (ε / (C + 1)) := by
        exact mul_lt_mul_of_pos_left hlt2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Section 4.1 (Table 4.1) & Section 4.2 (Frank–Wolfe Algorithm) Properties -/

/-- **Table 4.1 (Box sensitivity sign, line 296 & line 321)**: At any KKT point with `l < 0 < u`
and `t_i ≥ 0`, the box-sensitivity gradient component `x*_i (λ*_{p+i} - λ*_i)` is nonnegative,
and vanishes whenever both box bounds on `i` are inactive. -/
theorem boxSensitivity_nonneg {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ} {lam : Fin p ⊕ Fin p → ℝ} {nu : ℝ}
    (hlu : ∀ j, l j < 0 ∧ 0 < u j) (hkkt : IsKKTPoint cov μ l u δ t x lam nu)
    {i : Fin p} (hti_nn : 0 ≤ t i) :
    0 ≤ x i * (lam (Sum.inr i) - lam (Sum.inl i)) := by
  by_cases hti0 : t i = 0
  · have h1 : lam (Sum.inl i) = 0 :=
      isKKTPoint_lam_inl_eq_zero hkkt (by rw [hti0, zero_mul]; exact (hlu i).1)
    have h2 : lam (Sum.inr i) = 0 :=
      isKKTPoint_lam_inr_eq_zero hkkt (by rw [hti0, zero_mul]; exact (hlu i).2)
    simp [h1, h2]
  · have hti_pos : 0 < t i := lt_of_le_of_ne hti_nn (Ne.symm hti0)
    by_cases hup : t i * x i < u i
    · rw [isKKTPoint_lam_inr_eq_zero hkkt hup, zero_sub, mul_neg]
      by_cases hlow : l i < t i * x i
      · rw [isKKTPoint_lam_inl_eq_zero hkkt hlow]; simp
      · have htx_eq : t i * x i = l i :=
          le_antisymm (not_lt.mp hlow) ((mem_feasibleSet_iff.mp hkkt.primal_mem).1 i).1
        have hxi_neg : x i < 0 := by nlinarith [htx_eq, hti_pos, (hlu i).1]
        have hlam_nn : 0 ≤ lam (Sum.inl i) := hkkt.dual_nonneg (Sum.inl i)
        nlinarith [hxi_neg, hlam_nn]
    · have htx_eq : t i * x i = u i :=
        le_antisymm ((mem_feasibleSet_iff.mp hkkt.primal_mem).1 i).2 (not_lt.mp hup)
      have hlow : l i < t i * x i := by linarith [htx_eq, (hlu i).1, (hlu i).2]
      rw [isKKTPoint_lam_inl_eq_zero hkkt hlow, sub_zero]
      have hxi_pos : 0 < x i := by nlinarith [htx_eq, hti_pos, (hlu i).2]
      have hlam_nn : 0 ≤ lam (Sum.inr i) := hkkt.dual_nonneg (Sum.inr i)
      nlinarith [hxi_pos, hlam_nn]

/-- **Algorithm 1 (`alg1`, line 360)**: The uniform initialization `(k / p) · 1` lies in
`simplexSlice p k` whenever `0 < p` and `k ≤ p`. -/
theorem fwMidpoint_mem_simplexSlice {p k : ℕ} (hp : 0 < p) (hkp : k ≤ p) :
    (fun _ : Fin p ↦ (k : ℝ) / (p : ℝ)) ∈ simplexSlice p k := by
  rw [mem_simplexSlice_iff]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨fun _ ↦ ⟨by positivity, (div_le_one hp_pos).mpr (Nat.cast_le.mpr hkp)⟩, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hp_pos)]

/-- **Algorithm 1 (`alg1`, line 368)**: A Frank–Wolfe update `(1 - α) t + α s` with
`t ∈ 𝒯`, `s ∈ 𝒮`, and `α ∈ [0, 1]` remains feasible in `𝒯`. -/
theorem fwStep_mem_simplexSlice {p k : ℕ} {t s : Fin p → ℝ} {α : ℝ}
    (ht : t ∈ simplexSlice p k) (hs : s ∈ binarySlice p k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((1 - α) • t + α • s) ∈ simplexSlice p k := by
  have ht' := mem_simplexSlice_iff.mp ht
  have hs' := mem_simplexSlice_iff.mp (binarySlice_subset_simplexSlice p k hs)
  rw [mem_simplexSlice_iff]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ht'.1 i).1, (hs'.1 i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ht'.1 i).2, (hs'.1 i).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ht'.2, hs'.2]
    ring

/-- **Section 4.2 (Half-life decay criterion, line 380)**: For `0 < α < 1`, if an unselected
asset decays for `n` steps with `n ≥ log(1/2) / log(1 - α)`, its attention falls to at most
half its initial value `(k / p) / 2`. -/
theorem fwUnselected_decay_le_half {p k n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hn : Real.log (1 / 2 : ℝ) / Real.log (1 - α) ≤ (n : ℝ)) :
    (1 - α) ^ n * ((k : ℝ) / (p : ℝ)) ≤ (1 / 2 : ℝ) * ((k : ℝ) / (p : ℝ)) := by
  have h1m : 0 < 1 - α := by linarith
  have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg h1m (by linarith)
  have hlog_le : (n : ℝ) * Real.log (1 - α) ≤ Real.log (1 / 2 : ℝ) := by
    have h := mul_le_mul_of_nonpos_right hn (le_of_lt hlog_neg)
    rwa [div_mul_cancel₀ _ (ne_of_lt hlog_neg)] at h
  have hpow_le : (1 - α) ^ n ≤ 1 / 2 := by
    have h1 : Real.log ((1 - α) ^ n) ≤ Real.log (1 / 2 : ℝ) := by
      rw [Real.log_pow]
      exact hlog_le
    exact (Real.log_le_log_iff (pow_pos h1m n) (by norm_num)).mp h1
  have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right hpow_le hkp_nn

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witness -/

/-- Non-diagonal symmetric positive-definite `3 × 3` covariance matrix for the joint witness. -/
noncomputable def witnessCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2
    else 0

/-- **Joint Non-Vacuity Witness**: On the concrete non-degenerate 3-asset (`p = 3, k = 2`)
portfolio instance `(witnessCov, ![1, 2, 3], -3/10, 3/2, δ = 1/10)`, EVERY standing hypothesis
of Lemma 1 and Theorems 2–4 holds simultaneously across the entire attention polytope
`simplexSlice 3 2` (and `simplexSlice 3 2` is nonempty). -/
theorem portfolio_nonvacuity_witness :
    let μ : Fin 3 → ℝ := ![1, 2, 3]
    let l : Fin 3 → ℝ := fun _ ↦ -(3 / 10 : ℝ)
    let u : Fin 3 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let δ : ℝ := 1 / 10
    witnessCov.PosDef ∧
      0 < δ ∧
      (∀ i : Fin 3, l i < 0 ∧ 0 < u i) ∧
      (simplexSlice 3 2).Nonempty ∧
      (∀ t ∈ simplexSlice 3 2, (feasibleSet l u t).Nonempty) ∧
      (∀ t ∈ simplexSlice 3 2, NonDegenerateFeasible l u t) ∧
      (ContinuousOn (optimalPrimal witnessCov μ l u δ) (simplexSlice 3 2) ∧
        ContinuousOn (valueFun witnessCov μ l u δ) (simplexSlice 3 2) ∧
        ContinuousOn (optimalDualIneq witnessCov μ l u δ) (simplexSlice 3 2) ∧
        ContinuousOn (optimalDualEq witnessCov μ l u δ) (simplexSlice 3 2)) ∧
      (∀ t ∈ simplexSlice 3 2,
        HasFDerivAt (valueFun witnessCov μ l u δ)
          (dotProductCLM (valueGrad witnessCov μ l u δ t)) t ∧
        ∀ i : Fin 3, valueGrad witnessCov μ l u δ t i ≤ 0) := by
  intro μ l u δ
  have hcov : witnessCov.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessCov]
    · rw [star_trivial]
      have hquad : dotProduct x (witnessCov *ᵥ x) =
          2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 0 * x 1 + x 1 * x 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessCov, Matrix.of_apply]
        norm_num
        ring
      rw [hquad]
      have hne3 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2])
      have hsos : 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 0 * x 1 + x 1 * x 2 =
          (7 / 4 : ℝ) * x 0 ^ 2 + (x 0 / 2 + x 1) ^ 2 + (x 1 / 2 + x 2) ^ 2 +
            (3 / 4 : ℝ) * x 1 ^ 2 + x 2 ^ 2 := by ring
      rw [hsos]
      rcases hne3 with h0 | h1 | h2
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 0 / 2 + x 1), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 1),
          sq_nonneg (x 2)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0 / 2 + x 1), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 0),
          sq_nonneg (x 2)]
      · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (x 0 / 2 + x 1), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 0),
          sq_nonneg (x 1)]
  have hδ : 0 < δ := by norm_num [δ]
  have hlu : ∀ i : Fin 3, l i < 0 ∧ 0 < u i := fun _ ↦ by norm_num [l, u]
  have hT_ne : (simplexSlice 3 2).Nonempty :=
    ⟨fun _ ↦ (2 : ℝ) / 3, fwMidpoint_mem_simplexSlice (by norm_num) (by norm_num)⟩
  have hne : ∀ t ∈ simplexSlice 3 2, (feasibleSet l u t).Nonempty := by
    intro t ht
    have ht' := mem_simplexSlice_iff.mp ht
    refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_feasibleSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · dsimp only [l, u]
      constructor <;> nlinarith [(ht'.1 i).1, (ht'.1 i).2]
    · have hsum : ∑ i : Fin 3, t i * (1 / 2 : ℝ) = (∑ i : Fin 3, t i) * (1 / 2 : ℝ) := by
        rw [Finset.sum_mul]
      rw [hsum, ht'.2]
      norm_num
  have hnd : ∀ t ∈ simplexSlice 3 2, NonDegenerateFeasible l u t := by
    intro t _
    rw [nonDegenerateFeasible_iff]
    intro x hx
    rw [nonDegenerateAt_iff]
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnot
    have hcase : ∀ i : Fin 3,
        t i * x i = 0 ∨ t i * x i = -(3 / 10 : ℝ) ∨ t i * x i = (3 / 2 : ℝ) := fun i ↦ by
      by_cases hti : t i = 0
      · exact Or.inl (by simp [hti])
      · have hact : i ∈ activeBoxSet l u t x := hnot hti
        rcases mem_activeBoxSet_iff.mp hact with h1 | h2
        · right; left; dsimp only [l] at h1; linarith
        · right; right; dsimp only [u] at h2; linarith
    have hsum := (mem_feasibleSet_iff.mp hx).2
    rw [Fin.sum_univ_three] at hsum
    rcases hcase 0 with h0 | h0 | h0 <;>
      rcases hcase 1 with h1 | h1 | h1 <;>
      rcases hcase 2 with h2 | h2 | h2 <;>
      linarith
  have hcont := theorem2_continuity (μ := μ) hcov hδ hlu hne hnd
  refine ⟨hcov, hδ, hlu, hT_ne, hne, hnd, hcont, fun t ht ↦ ?_⟩
  have hpd := regCov_posDef_of_posDef hcov hδ (mem_simplexSlice_iff.mp ht).1
  exact ⟨theorem3_hasFDerivAt_valueFun hcov.isHermitian hpd hlu (hne t ht) (hnd t ht),
    fun i ↦ theorem4_grad_nonpos hcov.isHermitian hpd hδ ht hlu (hne t ht) (hnd t ht) i⟩

end Papers.arxiv_2606_20141
