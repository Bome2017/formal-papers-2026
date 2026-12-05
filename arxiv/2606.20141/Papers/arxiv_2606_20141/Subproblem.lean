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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2606_20141.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Convexity, Uniqueness, LICQ, and KKT Conditions for Subproblem `(P1.4.1)`

This module formalizes **Lemma 1 (`lem1`)** from `arXiv:2606.20141` together with supporting
coercivity, openness of positive definiteness, multiplier uniqueness, and discrete-vertex
equivalence properties:
1. Positive semidefiniteness and positive definiteness of `regCov cov δ t`, convexity and strict
   convexity of `(P1.4.1)`, existence and uniqueness of `x*(t)`, and `tᵢ = 0 → x*ᵢ = 0`.
2. LICQ at every `x ∈ X(t)` under Assumption 1 (`NonDegenerateFeasible`) and `l < 0 < u`.
3. KKT necessity (via Farkas' lemma from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`)
   and uniqueness of the optimal multipliers `(λ*, ν*)` under Assumption 1.

## Main results

- `Papers.arxiv_2606_20141.regCov_posSemidef`
- `Papers.arxiv_2606_20141.regCov_posDef_of_posDef`
- `Papers.arxiv_2606_20141.regCov_posDef_of_lt_one`
- `Papers.arxiv_2606_20141.posDef_quad_lower_bound`
- `Papers.arxiv_2606_20141.regCov_posDef_eventually`
- `Papers.arxiv_2606_20141.existsUnique_minimizer_of_posDef`
- `Papers.arxiv_2606_20141.minimizer_coord_eq_zero_of_zero`
- `Papers.arxiv_2606_20141.licq_of_nonDegenerateAt`
- `Papers.arxiv_2606_20141.exists_kkt_of_minimizer`
- `Papers.arxiv_2606_20141.kkt_multipliers_unique`
- `Papers.arxiv_2606_20141.lemma1_subproblem`
- `Papers.arxiv_2606_20141.valueFun_eq_discrete_on_binary`
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2606_20141

/-! ### Positive Semidefiniteness, Positive Definiteness, and Coercivity -/

/-- Exact quadratic expansion of `relaxedObj` around `x`. -/
theorem relaxedObj_sub_eq {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ} (hreg : (regCov cov δ t).IsHermitian)
    (x y : Fin p → ℝ) :
    relaxedObj cov μ δ t y - relaxedObj cov μ δ t x =
      dotProduct ((2 : ℝ) • (regCov cov δ t *ᵥ x) - diagOp t *ᵥ μ) (y - x) +
        dotProduct (y - x) (regCov cov δ t *ᵥ (y - x)) := by
  have hregT : (regCov cov δ t)ᵀ = regCov cov δ t := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hreg
  have hsym : dotProduct (y - x) (regCov cov δ t *ᵥ x) =
      dotProduct x (regCov cov δ t *ᵥ (y - x)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hregT, dotProduct_comm]
  have hquad : dotProduct y (regCov cov δ t *ᵥ y) - dotProduct x (regCov cov δ t *ᵥ x) =
      2 * dotProduct (regCov cov δ t *ᵥ x) (y - x) +
        dotProduct (y - x) (regCov cov δ t *ᵥ (y - x)) := by
    have hy : y = x + (y - x) := by abel
    conv_lhs => rw [hy]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsym, dotProduct_comm (regCov cov δ t *ᵥ x) (y - x), hsym]
    ring
  have hlin : dotProduct μ (diagOp t *ᵥ y) - dotProduct μ (diagOp t *ᵥ x) =
      dotProduct (diagOp t *ᵥ μ) (y - x) := by
    rw [← dotProduct_sub, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, diagOp_transpose]
  rw [relaxedObj_formula, relaxedObj_formula, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

/-- **Lemma 1(1), PSD part**: For `cov.PosSemidef`, `δ > 0`, and `t ∈ [0, 1]^p`,
`regCov cov δ t` is positive semidefinite. -/
theorem regCov_posSemidef {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) {t : Fin p → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    (regCov cov δ t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (regCov_isHermitian hcov.isHermitian δ t) fun x ↦ ?_
  rw [star_trivial, dotProduct_regCov_mulVec]
  have h1 : 0 ≤ dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) := by
    simpa [star_trivial] using hcov.dotProduct_mulVec_nonneg (diagOp t *ᵥ x)
  have h2 : 0 ≤ ∑ i : Fin p, (1 - t i ^ 2) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by
      have hi1 : 0 ≤ 1 - t i ^ 2 := by nlinarith [(ht i).1, (ht i).2]
      exact mul_nonneg hi1 (sq_nonneg _)
  nlinarith

/-- **Lemma 1(1), PD part (case `cov.PosDef`)**: If `cov` is positive definite, `δ > 0`,
and `t ∈ [0, 1]^p`, then `regCov cov δ t` is positive definite. -/
theorem regCov_posDef_of_posDef {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.PosDef)
    {δ : ℝ} (hδ : 0 < δ) {t : Fin p → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    (regCov cov δ t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (regCov_isHermitian hcov.isHermitian δ t) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_regCov_mulVec]
  have h1 : 0 ≤ dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) := by
    simpa [star_trivial] using hcov.posSemidef.dotProduct_mulVec_nonneg (diagOp t *ᵥ x)
  have h2_each : ∀ i : Fin p, 0 ≤ (1 - t i ^ 2) * x i ^ 2 := fun i ↦ by
    have hi1 : 0 ≤ 1 - t i ^ 2 := by nlinarith [(ht i).1, (ht i).2]
    exact mul_nonneg hi1 (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin p, (1 - t i ^ 2) * x i ^ 2 := Finset.sum_nonneg fun i _ ↦ h2_each i
  by_cases htx : diagOp t *ᵥ x = 0
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hti0 : t i = 0 := by
      have h0 := congr_fun htx i
      rw [diagOp_mulVec] at h0
      exact (mul_eq_zero.mp h0).resolve_right hi
    have hpos_i : 0 < (1 - t i ^ 2) * x i ^ 2 := by
      rw [hti0]
      positivity
    have hsum_pos : 0 < ∑ j : Fin p, (1 - t j ^ 2) * x j ^ 2 :=
      lt_of_lt_of_le hpos_i
        (Finset.single_le_sum (fun j _ ↦ h2_each j) (Finset.mem_univ i))
    nlinarith
  · have h1_pos : 0 < dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) := by
      simpa [star_trivial] using hcov.dotProduct_mulVec_pos htx
    nlinarith

/-- **Lemma 1(1), PD part (case `t ≺ 1`)**: If `cov` is positive semidefinite, `δ > 0`, and
`∀ i, 0 ≤ t i ∧ t i < 1`, then `regCov cov δ t` is positive definite. -/
theorem regCov_posDef_of_lt_one {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) {t : Fin p → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i < 1) :
    (regCov cov δ t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (regCov_isHermitian hcov.isHermitian δ t) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_regCov_mulVec]
  have h1 : 0 ≤ dotProduct (diagOp t *ᵥ x) (cov *ᵥ (diagOp t *ᵥ x)) := by
    simpa [star_trivial] using hcov.dotProduct_mulVec_nonneg (diagOp t *ᵥ x)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have h2_each : ∀ j : Fin p, 0 ≤ (1 - t j ^ 2) * x j ^ 2 := fun j ↦ by
    have hj1 : 0 ≤ 1 - t j ^ 2 := by nlinarith [(ht j).1, (ht j).2]
    exact mul_nonneg hj1 (sq_nonneg _)
  have hpos_i : 0 < (1 - t i ^ 2) * x i ^ 2 := by
    have hi1 : 0 < 1 - t i ^ 2 := by nlinarith [(ht i).1, (ht i).2]
    positivity
  have hsum_pos : 0 < ∑ j : Fin p, (1 - t j ^ 2) * x j ^ 2 :=
    lt_of_lt_of_le hpos_i
      (Finset.single_le_sum (fun j _ ↦ h2_each j) (Finset.mem_univ i))
  nlinarith

/-- Every positive definite real matrix satisfies a uniform quadratic coercivity lower bound
`c * ∑ᵢ xᵢ² ≤ xᵀ M x` with `c > 0`. -/
theorem posDef_quad_lower_bound {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ x : Fin p → ℝ, c * (∑ i : Fin p, x i ^ 2) ≤ dotProduct x (M *ᵥ x) := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, zero_lt_one, fun x ↦ by simp [dotProduct]⟩
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    let S : Set (Fin p → ℝ) := {x | ∑ i : Fin p, x i ^ 2 = 1}
    have hS_closed : IsClosed S :=
      isClosed_eq (by fun_prop) continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : x i ^ 2 ≤ 1 := by
        have h1 : x i ^ 2 ≤ ∑ j : Fin p, x j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        have hx' : ∑ j : Fin p, x j ^ 2 = 1 := hx
        linarith
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (x i)]
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := by
      let i0 : Fin p := ⟨0, hpos⟩
      refine ⟨Pi.single (M := fun _ : Fin p ↦ ℝ) i0 (1 : ℝ), ?_⟩
      change ∑ i : Fin p, (Pi.single (M := fun _ : Fin p ↦ ℝ) i0 (1 : ℝ) i) ^ 2 = 1
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    have hcont : Continuous fun x : Fin p → ℝ ↦ dotProduct x (M *ᵥ x) := by
      change Continuous fun x : Fin p → ℝ ↦ ∑ i : Fin p, x i * ∑ j : Fin p, M i j * x j
      fun_prop
    obtain ⟨x₀, hx₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hsum : ∑ i : Fin p, x₀ i ^ 2 = 0 := by simp [h0]
      have h1 : ∑ i : Fin p, x₀ i ^ 2 = 1 := hx₀S
      linarith
    have hc_pos : 0 < dotProduct x₀ (M *ᵥ x₀) := by
      simpa [star_trivial] using hM.dotProduct_mulVec_pos hx₀_ne
    refine ⟨dotProduct x₀ (M *ᵥ x₀), hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, dotProduct]
    · have hsum_pos : 0 < ∑ i : Fin p, x i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      set r := Real.sqrt (∑ i : Fin p, x i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      have hr_sq : r ^ 2 = ∑ i : Fin p, x i ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
      let y : Fin p → ℝ := r⁻¹ • x
      have hyS : y ∈ S := by
        change ∑ i : Fin p, (r⁻¹ * x i) ^ 2 = 1
        have hfac : ∑ i : Fin p, (r⁻¹ * x i) ^ 2 = (r⁻¹) ^ 2 * ∑ i : Fin p, x i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hfac, ← hr_sq]
        field_simp [ne_of_gt hr_pos]
      have hyle : dotProduct x₀ (M *ᵥ x₀) ≤ dotProduct y (M *ᵥ y) := hmin hyS
      have hscale : dotProduct x (M *ᵥ x) = r ^ 2 * dotProduct y (M *ᵥ y) := by
        have hxy : x = r • y := by
          ext i
          simp only [y, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hr_pos]
        conv_lhs => rw [hxy]
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hscale, ← hr_sq]
      nlinarith

/-- Positive definiteness and uniform quadratic coercivity of `regCov cov δ t` persist on a
neighborhood of `t₀` in `ℝ^p`. -/
theorem regCov_posDef_eventually {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    (hcov : cov.IsHermitian) {δ : ℝ} {t₀ : Fin p → ℝ}
    (hpd : (regCov cov δ t₀).PosDef) :
    ∃ c > 0, ∀ᶠ t in 𝓝 t₀,
      (regCov cov δ t).PosDef ∧
      ∀ x : Fin p → ℝ, c * (∑ i : Fin p, x i ^ 2) ≤ dotProduct x (regCov cov δ t *ᵥ x) := by
  obtain ⟨c₀, hc₀, hlb⟩ := posDef_quad_lower_bound hpd
  let diffNorm : (Fin p → ℝ) → ℝ := fun t ↦
    ∑ i : Fin p, ∑ j : Fin p, |(regCov cov δ t - regCov cov δ t₀) i j|
  have hcont_entry : ∀ i j : Fin p, Continuous fun t ↦ (regCov cov δ t) i j := fun i j ↦ by
    simp_rw [regCov_entry]
    fun_prop
  have hcont_diff : Continuous diffNorm := by
    dsimp only [diffNorm]
    fun_prop
  have hdiff0 : diffNorm t₀ = 0 := by simp [diffNorm]
  have hev : ∀ᶠ t in 𝓝 t₀, diffNorm t < c₀ / 2 :=
    hcont_diff.continuousAt.eventually (by rw [hdiff0]; exact Iio_mem_nhds (half_pos hc₀))
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  filter_upwards [hev] with t ht
  have hbound : ∀ x : Fin p → ℝ,
      (c₀ / 2) * (∑ i : Fin p, x i ^ 2) ≤ dotProduct x (regCov cov δ t *ᵥ x) := by
    intro x
    let D := regCov cov δ t - regCov cov δ t₀
    have hdiff_eq : dotProduct x (regCov cov δ t *ᵥ x) - dotProduct x (regCov cov δ t₀ *ᵥ x) =
        dotProduct x (D *ᵥ x) := by
      simp only [D, Matrix.sub_mulVec, dotProduct_sub]
    have hD_le : |dotProduct x (D *ᵥ x)| ≤ diffNorm t * ∑ i : Fin p, x i ^ 2 := by
      have hexp : dotProduct x (D *ᵥ x) = ∑ i : Fin p, ∑ j : Fin p, D i j * (x i * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hexp]
      calc |∑ i : Fin p, ∑ j : Fin p, D i j * (x i * x j)|
          ≤ ∑ i : Fin p, |∑ j : Fin p, D i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, |D i j * (x i * x j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, |D i j| * (∑ k : Fin p, x k ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hxi : x i ^ 2 ≤ ∑ k : Fin p, x k ^ 2 :=
              Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
            have hxj : x j ^ 2 ≤ ∑ k : Fin p, x k ^ 2 :=
              Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
            rw [abs_mul]
            have h2ab : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
              nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
            linarith
        _ = diffNorm t * ∑ k : Fin p, x k ^ 2 := by
            simp only [diffNorm, D, Finset.sum_mul]
    have hsum_nn : 0 ≤ ∑ i : Fin p, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hlb0 := hlb x
    have hneg : -(diffNorm t * ∑ i : Fin p, x i ^ 2) ≤ dotProduct x (D *ᵥ x) :=
      (abs_le.mp hD_le).1
    nlinarith
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (regCov_isHermitian hcov δ t) fun x hx ↦ ?_,
    hbound⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ j : Fin p, x j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hb := hbound x
  rw [star_trivial]
  nlinarith

/-! ### Convexity, Continuity, and Uniqueness of the Subproblem Minimizer -/

/-- The feasible set `X(t)` is convex. -/
theorem feasibleSet_convex {p : ℕ} (l u t : Fin p → ℝ) :
    Convex ℝ (feasibleSet l u t) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hlin : t i * (a * x i + b * y i) = a * (t i * x i) + b * (t i * y i) := by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin]
    constructor
    · calc l i = a * l i + b * l i := by rw [← add_mul, hab, one_mul]
        _ ≤ a * (t i * x i) + b * (t i * y i) := by
            nlinarith [(hx.1 i).1, (hy.1 i).1]
    · calc a * (t i * x i) + b * (t i * y i) ≤ a * u i + b * u i := by
            nlinarith [(hx.1 i).2, (hy.1 i).2]
        _ = u i := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin p, t i * (a * x i + b * y i) =
        a * (∑ i : Fin p, t i * x i) + b * (∑ i : Fin p, t i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, hx.2, hy.2]
    linarith

/-- The feasible set `X(t)` is closed in `ℝ^p`. -/
theorem feasibleSet_isClosed {p : ℕ} (l u t : Fin p → ℝ) :
    IsClosed (feasibleSet l u t) := by
  have heq : feasibleSet l u t =
      (⋂ i : Fin p, ({x | l i ≤ t i * x i} ∩ {x | t i * x i ≤ u i})) ∩
      {x | ∑ i : Fin p, t i * x i = 1} := by
    ext x
    simp [mem_feasibleSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

/-- The relaxed objective `f(t, x)` is jointly continuous in `(t, x)`. -/
theorem relaxedObj_continuous {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ) (δ : ℝ) :
    Continuous (Function.uncurry (relaxedObj cov μ δ)) := by
  have hexp : Function.uncurry (relaxedObj cov μ δ) = fun z : (Fin p → ℝ) × (Fin p → ℝ) ↦
        (∑ i : Fin p, (z.1 i * z.2 i) * ∑ j : Fin p, cov i j * (z.1 j * z.2 j)) +
          δ * (∑ i : Fin p, (1 - z.1 i ^ 2) * z.2 i ^ 2) -
          ∑ i : Fin p, μ i * (z.1 i * z.2 i) := by
    ext z
    rw [Function.uncurry, relaxedObj_eq, dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diagOp_mulVec]
    congr 1
    change ∑ j : Fin p, cov i j * (diagOp z.1 *ᵥ z.2) j = _
    simp only [diagOp_mulVec]
  rw [hexp]
  fun_prop

/-- **Lemma 1(1), convexity**: If `regCov cov δ t` is positive semidefinite, then `relaxedObj`
is convex on any convex set `s`. -/
theorem relaxedObj_convexOn {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ : Fin p → ℝ} {δ : ℝ}
    {t : Fin p → ℝ} (hpsd : (regCov cov δ t).PosSemidef) {s : Set (Fin p → ℝ)}
    (hs : Convex ℝ s) : ConvexOn ℝ s (relaxedObj cov μ δ t) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hMT : (regCov cov δ t)ᵀ = regCov cov δ t := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  have hsym : dotProduct y (regCov cov δ t *ᵥ x) = dotProduct x (regCov cov δ t *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hnn : 0 ≤ dotProduct (x - y) (regCov cov δ t *ᵥ (x - y)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (x - y)
  have hdiff : a * relaxedObj cov μ δ t x + b * relaxedObj cov μ δ t y -
      relaxedObj cov μ δ t (a • x + b • y) =
      a * b * dotProduct (x - y) (regCov cov δ t *ᵥ (x - y)) := by
    rw [relaxedObj_formula, relaxedObj_formula, relaxedObj_formula]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      sub_dotProduct, dotProduct_sub, smul_eq_mul]
    rw [hsym, show a = 1 - b by linarith]
    ring
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  simp only [smul_eq_mul]
  nlinarith

/-- **Lemma 1(1), strict convexity**: If `regCov cov δ t` is positive definite, then `relaxedObj`
is strictly convex on any convex set `s`. -/
theorem relaxedObj_strictConvexOn {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ : Fin p → ℝ} {δ : ℝ}
    {t : Fin p → ℝ} (hpd : (regCov cov δ t).PosDef) {s : Set (Fin p → ℝ)}
    (hs : Convex ℝ s) : StrictConvexOn ℝ s (relaxedObj cov μ δ t) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hMT : (regCov cov δ t)ᵀ = regCov cov δ t := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hpd.isHermitian
  have hsym : dotProduct y (regCov cov δ t *ᵥ x) = dotProduct x (regCov cov δ t *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hpos : 0 < dotProduct (x - y) (regCov cov δ t *ᵥ (x - y)) := by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
  have hdiff : a * relaxedObj cov μ δ t x + b * relaxedObj cov μ δ t y -
      relaxedObj cov μ δ t (a • x + b • y) =
      a * b * dotProduct (x - y) (regCov cov δ t *ᵥ (x - y)) := by
    rw [relaxedObj_formula, relaxedObj_formula, relaxedObj_formula]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      sub_dotProduct, dotProduct_sub, smul_eq_mul]
    rw [hsym, show a = 1 - b by linarith]
    ring
  have hab_pos : 0 < a * b := mul_pos ha hb
  simp only [smul_eq_mul]
  nlinarith

/-- **Lemma 1(1), existence and uniqueness**: Whenever `regCov cov δ t` is positive definite
and `X(t)` is nonempty, `(P1.4.1)` has a unique global minimizer `x* ∈ argminSet`. -/
theorem existsUnique_minimizer_of_posDef {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ}
    (hpd : (regCov cov δ t).PosDef) (hne : (feasibleSet l u t).Nonempty) :
    ∃! x, x ∈ argminSet cov μ l u δ t := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c, hc, hlb⟩ := posDef_quad_lower_bound hpd
  let B : ℝ := ∑ i : Fin p, |μ i * t i|
  let R : ℝ := max (‖x₀‖ + 1)
    (max (2 * B / c + 1) (Real.sqrt (2 * |relaxedObj cov μ δ t x₀| / c + 1) + 1))
  let K : Set (Fin p → ℝ) := feasibleSet l u t ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : Fin p → ℝ) R).inter_left (feasibleSet_isClosed l u t)
  have hK_ne : K.Nonempty := by
    refine ⟨x₀, hx₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (by linarith) (le_max_left _ _)
  have hcont : Continuous (relaxedObj cov μ δ t) :=
    (relaxedObj_continuous cov μ δ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨xstar, ⟨hxstarX, _⟩, hminK⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hmin_all : ∀ y ∈ feasibleSet l u t,
      relaxedObj cov μ δ t xstar ≤ relaxedObj cov μ δ t y := by
    intro y hy
    by_cases hyR : y ∈ Metric.closedBall (0 : Fin p → ℝ) R
    · exact hminK ⟨hy, hyR⟩
    · have hgtR : R < ‖y‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hyR
        exact hyR
      have hnorm_le_sq : ‖y‖ ^ 2 ≤ ∑ i : Fin p, y i ^ 2 := by
        by_cases hp : p = 0
        · subst hp
          have hy0 : y = 0 := Subsingleton.elim y 0
          simp [hy0]
        · obtain ⟨i, hi⟩ : ∃ i : Fin p, ‖y‖ = |y i| := by
            have hne_u : (Finset.univ : Finset (Fin p)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
            obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_u (fun j ↦ ‖y j‖₊)
            refine ⟨i, ?_⟩
            rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_u, hi]
            simp [Real.norm_eq_abs]
          rw [hi, sq_abs]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hlin_le : dotProduct μ (diagOp t *ᵥ y) ≤ B * ‖y‖ := by
        calc dotProduct μ (diagOp t *ᵥ y)
            = ∑ i : Fin p, (μ i * t i) * y i := by
              simp only [dotProduct, diagOp_mulVec]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ ≤ ∑ i : Fin p, |μ i * t i| * ‖y‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              calc (μ i * t i) * y i ≤ |(μ i * t i) * y i| := le_abs_self _
                _ = |μ i * t i| * |y i| := abs_mul _ _
                _ ≤ |μ i * t i| * ‖y‖ := by
                    gcongr
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          _ = B * ‖y‖ := by rw [← Finset.sum_mul]
      have hquad : c * ‖y‖ ^ 2 ≤ dotProduct y (regCov cov δ t *ᵥ y) :=
        le_trans (mul_le_mul_of_nonneg_left hnorm_le_sq (le_of_lt hc)) (hlb y)
      have hR1 : 2 * B / c < ‖y‖ :=
        lt_of_le_of_lt
          (le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))) hgtR
      have hR2 : Real.sqrt (2 * |relaxedObj cov μ δ t x₀| / c + 1) < ‖y‖ :=
        lt_of_le_of_lt
          (le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))) hgtR
      have hB_le : B * ‖y‖ ≤ (c / 2) * ‖y‖ ^ 2 := by
        have h2B : 2 * B < ‖y‖ * c := (div_lt_iff₀ hc).mp hR1
        nlinarith [norm_nonneg y]
      have hsq_gt : 2 * |relaxedObj cov μ δ t x₀| / c + 1 < ‖y‖ ^ 2 := by
        have hnn : 0 ≤ 2 * |relaxedObj cov μ δ t x₀| / c + 1 := by positivity
        rw [← Real.sq_sqrt hnn]
        nlinarith [Real.sqrt_nonneg (2 * |relaxedObj cov μ δ t x₀| / c + 1)]
      have hval_gt : relaxedObj cov μ δ t x₀ ≤ relaxedObj cov μ δ t y := by
        have h2 : (c / 2) * ‖y‖ ^ 2 ≤ relaxedObj cov μ δ t y := by
          rw [relaxedObj_formula]
          linarith
        have h3 : relaxedObj cov μ δ t x₀ ≤ |relaxedObj cov μ δ t x₀| := le_abs_self _
        have h4 : |relaxedObj cov μ δ t x₀| < (c / 2) * ‖y‖ ^ 2 := by
          have hdiv : 2 * |relaxedObj cov μ δ t x₀| / c < ‖y‖ ^ 2 := by linarith
          have := (div_lt_iff₀ hc).mp hdiv
          linarith
        linarith
      exact le_trans (hminK ⟨hx₀, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (by linarith) (le_max_left _ _)⟩) hval_gt
  have hval_eq : valueFun cov μ l u δ t = relaxedObj cov μ δ t xstar := by
    rw [valueFun_eq_sInf]
    apply le_antisymm
    · exact csInf_le ⟨relaxedObj cov μ δ t xstar, by rintro _ ⟨y, hy, rfl⟩; exact hmin_all y hy⟩
        (Set.mem_image_of_mem _ hxstarX)
    · exact le_csInf ((Set.nonempty_of_mem hxstarX).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact hmin_all y hy)
  refine ⟨xstar, mem_argminSet_iff.mpr ⟨hxstarX, hval_eq.symm⟩, fun y hy ↦ ?_⟩
  obtain ⟨hyX, hyeq⟩ := mem_argminSet_iff.mp hy
  by_contra hne_yx
  have hsc := relaxedObj_strictConvexOn (μ := μ) hpd (feasibleSet_convex l u t)
  have hmidX : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar) ∈ feasibleSet l u t :=
    feasibleSet_convex l u t hyX hxstarX (by norm_num) (by norm_num) (by norm_num)
  have hlt : relaxedObj cov μ δ t ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar) <
      (1 / 2 : ℝ) * relaxedObj cov μ δ t y + (1 / 2 : ℝ) * relaxedObj cov μ δ t xstar :=
    hsc.2 hyX hxstarX hne_yx (by norm_num) (by norm_num) (by norm_num)
  have hge := hmin_all _ hmidX
  rw [hyeq, hval_eq] at hlt
  linarith

/-- Lower bound characterization of `valueFun` when `regCov cov δ t` is positive definite. -/
theorem valueFun_le_of_mem {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ} {δ : ℝ}
    {t x : Fin p → ℝ} (hpd : (regCov cov δ t).PosDef) (hx : x ∈ feasibleSet l u t) :
    valueFun cov μ l u δ t ≤ relaxedObj cov μ δ t x := by
  rw [valueFun_eq_sInf]
  obtain ⟨c, hc, hlb⟩ := posDef_quad_lower_bound hpd
  apply csInf_le
  · refine ⟨-(∑ i : Fin p, |μ i * t i|) ^ 2 / (4 * c) - 1, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    have hq := hlb z
    set B := ∑ i : Fin p, |μ i * t i|
    set s := Real.sqrt (∑ i : Fin p, z i ^ 2)
    have hlin : dotProduct μ (diagOp t *ᵥ z) ≤ B * s := by
      calc dotProduct μ (diagOp t *ᵥ z)
          = ∑ i : Fin p, (μ i * t i) * z i := by
            simp only [dotProduct, diagOp_mulVec]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ ≤ ∑ i : Fin p, |μ i * t i| * s := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc (μ i * t i) * z i ≤ |(μ i * t i) * z i| := le_abs_self _
              _ = |μ i * t i| * |z i| := abs_mul _ _
              _ ≤ |μ i * t i| * s := by
                  gcongr
                  rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_sqrt
                    (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
        _ = B * s := by rw [← Finset.sum_mul]
    have hs_sq : s ^ 2 = ∑ i : Fin p, z i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hcomp : 0 ≤ c * (s - B / (2 * c)) ^ 2 := by positivity
    have hring : c * s ^ 2 - B * s = c * (s - B / (2 * c)) ^ 2 - B ^ 2 / (4 * c) := by
      field_simp [ne_of_gt hc]; ring
    have hneg : -B ^ 2 / (4 * c) = -(B ^ 2 / (4 * c)) := by ring
    rw [← hs_sq] at hq
    rw [relaxedObj_formula]
    linarith [hq, hlin, hcomp, hring, hneg]
  · exact ⟨x, hx, rfl⟩

/-- `optimalPrimal` is the unique global minimizer when `regCov cov δ t` is positive definite
and `feasibleSet l u t` is nonempty. -/
theorem optimalPrimal_isMinOn {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t : Fin p → ℝ} (hpd : (regCov cov δ t).PosDef)
    (hne : (feasibleSet l u t).Nonempty) :
    optimalPrimal cov μ l u δ t ∈ feasibleSet l u t ∧
      relaxedObj cov μ δ t (optimalPrimal cov μ l u δ t) = valueFun cov μ l u δ t ∧
      ∀ y ∈ feasibleSet l u t,
        relaxedObj cov μ δ t (optimalPrimal cov μ l u δ t) ≤ relaxedObj cov μ δ t y := by
  obtain ⟨xstar, hxstar, _⟩ := existsUnique_minimizer_of_posDef (μ := μ) hpd hne
  have hmem := mem_argminSet_iff.mp (optimalPrimal_mem_argminSet ⟨xstar, hxstar⟩)
  refine ⟨hmem.1, hmem.2, fun y hy ↦ ?_⟩
  rw [hmem.2]
  exact valueFun_le_of_mem hpd hy

/-- **Lemma 1(1), zero-coordinate property**: For `δ > 0`, any minimizer `x` of `(P1.4.1)`
satisfies `x i = 0` whenever `t i = 0`. -/
theorem minimizer_coord_eq_zero_of_zero {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} (hδ : 0 < δ) {t x : Fin p → ℝ}
    (hx : x ∈ feasibleSet l u t)
    (hmin : ∀ y ∈ feasibleSet l u t, relaxedObj cov μ δ t x ≤ relaxedObj cov μ δ t y)
    {i : Fin p} (hti : t i = 0) : x i = 0 := by
  let y : Fin p → ℝ := Function.update x i 0
  have hty : diagOp t *ᵥ y = diagOp t *ᵥ x := by
    ext j
    simp only [diagOp_mulVec, y]
    by_cases hji : j = i
    · subst hji; simp [hti]
    · simp [Function.update_of_ne hji]
  have hy_mem : y ∈ feasibleSet l u t := (mem_feasibleSet_congr_diagOp hty).mpr hx
  have hdiff : relaxedObj cov μ δ t x - relaxedObj cov μ δ t y = δ * (x i) ^ 2 := by
    rw [relaxedObj_eq, relaxedObj_eq, hty]
    have hlin : ∑ j : Fin p, μ j * (t j * y j) = ∑ j : Fin p, μ j * (t j * x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congr_fun hty j
      simp only [diagOp_mulVec] at hj
      rw [hj]
    rw [hlin]
    have hsum : (∑ j : Fin p, (1 - t j ^ 2) * x j ^ 2) -
        (∑ j : Fin p, (1 - t j ^ 2) * y j ^ 2) = (x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [y, hti]
      · intro j _ hji
        simp [y, Function.update_of_ne hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    linear_combination δ * hsum
  have hle : relaxedObj cov μ δ t x ≤ relaxedObj cov μ δ t y := hmin y hy_mem
  have hsq : (x i) ^ 2 ≤ 0 := by nlinarith
  nlinarith [sq_nonneg (x i)]

/-! ### LICQ and Dual Multiplier Uniqueness (Lemma 1 Part 2) -/

/-- Under `l < 0 < u`, active inequality constraints cannot occur on coordinates where `t i = 0`,
and lower and upper bounds cannot be simultaneously active. -/
theorem activeBoxSet_subset_support {p : ℕ} {l u t x : Fin p → ℝ}
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) :
    activeBoxSet l u t x ⊆ Function.support t := by
  intro i hi hti
  rcases mem_activeBoxSet_iff.mp hi with hlow | hup
  · rw [hti, zero_mul, sub_zero] at hlow
    linarith [(hlu i).1]
  · rw [hti, zero_mul, zero_sub] at hup
    linarith [(hlu i).2]

/-- **Lemma 1(2)**: Under Assumption 1 (`NonDegenerateAt l u t x`) and `l < 0 < u`, LICQ holds
at `x ∈ X(t)`. -/
theorem licq_of_nonDegenerateAt {p : ℕ} {l u t x : Fin p → ℝ}
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hnd : NonDegenerateAt l u t x) :
    IsLICQAt l u t x := by
  classical
  rw [isLICQAt_iff, Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨j, hjt, hjnotI⟩ := nonDegenerateAt_iff.mp hnd
  have hj_active_inl : Sum.inl j ∉ activeIneqSet l u t x := by
    intro hmem
    rw [mem_activeIneqSet_iff, boxConstraint_inl] at hmem
    exact hjnotI (mem_activeBoxSet_iff.mpr (Or.inl hmem))
  have hj_active_inr : Sum.inr j ∉ activeIneqSet l u t x := by
    intro hmem
    rw [mem_activeIneqSet_iff, boxConstraint_inr] at hmem
    exact hjnotI (mem_activeBoxSet_iff.mpr (Or.inr hmem))
  have hcoord : ∀ k : Fin p,
      c (Sum.inl ()) * t k +
        ∑ a : activeIneqSet l u t x, c (Sum.inr a) * constraintGradIneq t a.1 k = 0 := by
    intro k
    have h := congr_fun hc k
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at h
    exact h
  have hc0 : c (Sum.inl ()) = 0 := by
    have hj := hcoord j
    have hsum0 : ∑ a : activeIneqSet l u t x, c (Sum.inr a) * constraintGradIneq t a.1 j = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      cases ha : a.1 with
      | inl i =>
        have hne : j ≠ i := fun heq ↦ hj_active_inl (heq ▸ ha ▸ a.2)
        simp [constraintGradIneq_inl, hne]
      | inr i =>
        have hne : j ≠ i := fun heq ↦ hj_active_inr (heq ▸ ha ▸ a.2)
        simp [constraintGradIneq_inr, hne]
    rw [hsum0, add_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_right hjt
  intro idx
  cases idx with
  | inl u0 =>
    cases u0
    exact hc0
  | inr a =>
    cases ha : a.1 with
    | inl i =>
      have hact_low : l i - t i * x i = 0 := by
        have hmem := a.2
        rw [ha, mem_activeIneqSet_iff, boxConstraint_inl] at hmem
        exact hmem
      have hti : t i ≠ 0 :=
        activeBoxSet_subset_support hlu (mem_activeBoxSet_iff.mpr (Or.inl hact_low))
      have hnot_up : Sum.inr i ∉ activeIneqSet l u t x := by
        intro hmem
        rw [mem_activeIneqSet_iff, boxConstraint_inr] at hmem
        linarith [(hlu i).1, (hlu i).2]
      have hi := hcoord i
      rw [hc0, zero_mul, zero_add] at hi
      have hsum_single :
          ∑ b : activeIneqSet l u t x, c (Sum.inr b) * constraintGradIneq t b.1 i =
            c (Sum.inr a) * (-t i) := by
        rw [Finset.sum_eq_single a]
        · simp [ha]
        · intro b _ hba
          cases hb : b.1 with
          | inl k =>
            have hne : i ≠ k := fun heq ↦ hba (Subtype.ext (by rw [hb, ha, heq]))
            simp [hne]
          | inr k =>
            have hne : i ≠ k := fun heq ↦ hnot_up (heq ▸ hb ▸ b.2)
            simp [hne]
        · intro h
          exact absurd (Finset.mem_univ a) h
      rw [hsum_single] at hi
      exact (mul_eq_zero.mp hi).resolve_right (neg_ne_zero.mpr hti)
    | inr i =>
      have hact_up : t i * x i - u i = 0 := by
        have hmem := a.2
        rw [ha, mem_activeIneqSet_iff, boxConstraint_inr] at hmem
        exact hmem
      have hti : t i ≠ 0 :=
        activeBoxSet_subset_support hlu (mem_activeBoxSet_iff.mpr (Or.inr hact_up))
      have hnot_low : Sum.inl i ∉ activeIneqSet l u t x := by
        intro hmem
        rw [mem_activeIneqSet_iff, boxConstraint_inl] at hmem
        linarith [(hlu i).1, (hlu i).2]
      have hi := hcoord i
      rw [hc0, zero_mul, zero_add] at hi
      have hsum_single :
          ∑ b : activeIneqSet l u t x, c (Sum.inr b) * constraintGradIneq t b.1 i =
            c (Sum.inr a) * t i := by
        rw [Finset.sum_eq_single a]
        · simp [ha]
        · intro b _ hba
          cases hb : b.1 with
          | inl k =>
            have hne : i ≠ k := fun heq ↦ hnot_low (heq ▸ hb ▸ b.2)
            simp [hne]
          | inr k =>
            have hne : i ≠ k := fun heq ↦ hba (Subtype.ext (by rw [hb, ha, heq]))
            simp [hne]
        · intro h
          exact absurd (Finset.mem_univ a) h
      rw [hsum_single] at hi
      exact (mul_eq_zero.mp hi).resolve_right hti

/-- **Lemma 1(2)** over all of `X(t)`: Under Assumption 1 (`NonDegenerateFeasible`) and
`l < 0 < u`, LICQ holds for every `x ∈ X(t)`. -/
theorem licq_of_nonDegenerateFeasible {p : ℕ} {l u t : Fin p → ℝ}
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hnd : NonDegenerateFeasible l u t) :
    ∀ x ∈ feasibleSet l u t, IsLICQAt l u t x :=
  fun x hx ↦ licq_of_nonDegenerateAt hlu (nonDegenerateFeasible_iff.mp hnd x hx)

/-- Uniqueness of KKT multipliers `(λ*, ν*)` at any non-degenerate point `x`. -/
theorem kkt_multipliers_unique {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ} {μ l u : Fin p → ℝ}
    {δ : ℝ} {t x : Fin p → ℝ} {lam₁ lam₂ : Fin p ⊕ Fin p → ℝ} {nu₁ nu₂ : ℝ}
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hnd : NonDegenerateAt l u t x)
    (h1 : IsKKTPoint cov μ l u δ t x lam₁ nu₁)
    (h2 : IsKKTPoint cov μ l u δ t x lam₂ nu₂) :
    lam₁ = lam₂ ∧ nu₁ = nu₂ := by
  obtain ⟨j, hjt, hjnotI⟩ := nonDegenerateAt_iff.mp hnd
  have hj_bounds := (mem_feasibleSet_iff.mp h1.primal_mem).1 j
  have hjl : l j < t j * x j :=
    lt_of_le_of_ne hj_bounds.1 fun heq ↦ hjnotI (mem_activeBoxSet_iff.mpr (Or.inl (by linarith)))
  have hju : t j * x j < u j :=
    lt_of_le_of_ne hj_bounds.2 fun heq ↦ hjnotI (mem_activeBoxSet_iff.mpr (Or.inr (by linarith)))
  have hnu : nu₁ = nu₂ := by
    have hs1 := isKKTPoint_stationarity_coord h1 j
    have hs2 := isKKTPoint_stationarity_coord h2 j
    rw [isKKTPoint_lam_inl_eq_zero h1 hjl, isKKTPoint_lam_inr_eq_zero h1 hju] at hs1
    rw [isKKTPoint_lam_inl_eq_zero h2 hjl, isKKTPoint_lam_inr_eq_zero h2 hju] at hs2
    have hdiff : (nu₁ - nu₂) * t j = 0 := by linarith
    have := (mul_eq_zero.mp hdiff).resolve_right hjt
    linarith
  refine ⟨funext fun a ↦ ?_, hnu⟩
  cases a with
  | inl i =>
    by_cases hti : t i = 0
    · have hlt : l i < t i * x i := by rw [hti, zero_mul]; exact (hlu i).1
      rw [isKKTPoint_lam_inl_eq_zero h1 hlt, isKKTPoint_lam_inl_eq_zero h2 hlt]
    · by_cases hact : l i < t i * x i
      · rw [isKKTPoint_lam_inl_eq_zero h1 hact, isKKTPoint_lam_inl_eq_zero h2 hact]
      · have hlow : t i * x i = l i := le_antisymm (not_lt.mp hact)
          ((mem_feasibleSet_iff.mp h1.primal_mem).1 i).1
        have hu_lt : t i * x i < u i := by linarith [hlow, (hlu i).1, (hlu i).2]
        have hs1 := isKKTPoint_stationarity_coord h1 i
        have hs2 := isKKTPoint_stationarity_coord h2 i
        rw [isKKTPoint_lam_inr_eq_zero h1 hu_lt, hnu] at hs1
        rw [isKKTPoint_lam_inr_eq_zero h2 hu_lt] at hs2
        have hdiff : t i * (lam₂ (Sum.inl i) - lam₁ (Sum.inl i)) = 0 := by
          linear_combination hs1 - hs2
        have := (mul_eq_zero.mp hdiff).resolve_left hti
        linarith
  | inr i =>
    by_cases hti : t i = 0
    · have hlt : t i * x i < u i := by rw [hti, zero_mul]; exact (hlu i).2
      rw [isKKTPoint_lam_inr_eq_zero h1 hlt, isKKTPoint_lam_inr_eq_zero h2 hlt]
    · by_cases hact : t i * x i < u i
      · rw [isKKTPoint_lam_inr_eq_zero h1 hact, isKKTPoint_lam_inr_eq_zero h2 hact]
      · have hup : t i * x i = u i := le_antisymm
          ((mem_feasibleSet_iff.mp h1.primal_mem).1 i).2 (not_lt.mp hact)
        have hl_lt : l i < t i * x i := by linarith [hup, (hlu i).1, (hlu i).2]
        have hs1 := isKKTPoint_stationarity_coord h1 i
        have hs2 := isKKTPoint_stationarity_coord h2 i
        rw [isKKTPoint_lam_inl_eq_zero h1 hl_lt, hnu] at hs1
        rw [isKKTPoint_lam_inl_eq_zero h2 hl_lt] at hs2
        have hdiff : t i * (lam₁ (Sum.inr i) - lam₂ (Sum.inr i)) = 0 := by
          linear_combination hs1 - hs2
        have := (mul_eq_zero.mp hdiff).resolve_left hti
        linarith

/-! ### KKT Necessity via Farkas' Lemma (Lemma 1 Part 3) -/

/-- **Lemma 1(3)**: Any minimizer `x` of `(P1.4.1)` over `X(t)` admits KKT multipliers
`(λ*, ν*)` satisfying stationarity, primal/dual feasibility, and complementary slackness.
Proved via Farkas' lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`). -/
theorem exists_kkt_of_minimizer {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t x : Fin p → ℝ}
    (hreg : (regCov cov δ t).IsHermitian)
    (hx : x ∈ feasibleSet l u t)
    (hmin : ∀ y ∈ feasibleSet l u t, relaxedObj cov μ δ t x ≤ relaxedObj cov μ δ t y) :
    ∃ (lam : Fin p ⊕ Fin p → ℝ) (nu : ℝ), IsKKTPoint cov μ l u δ t x lam nu := by
  classical
  let grad : Fin p → ℝ := (2 : ℝ) • (regCov cov δ t *ᵥ x) - diagOp t *ᵥ μ
  let Aset : Set (Fin p ⊕ Fin p) := activeIneqSet l u t x
  have hdir : ∀ d : Fin p → ℝ,
      (∀ a ∈ Aset, (boxMatrix p *ᵥ (diagOp t *ᵥ d)) a ≤ 0) →
      dotProduct d t = 0 →
      0 ≤ dotProduct d grad := by
    intro d hd_act hd_eq
    have hex_eps : ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → x + ε • d ∈ feasibleSet l u t := by
      have hper : ∀ a : Fin p ⊕ Fin p, ∃ δa > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δa →
          (boxMatrix p *ᵥ (diagOp t *ᵥ (x + ε • d)) - boxRhs l u) a ≤ 0 := by
        intro a
        by_cases ha : a ∈ Aset
        · refine ⟨1, zero_lt_one, fun ε hε0 _ ↦ ?_⟩
          have h0 : (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a = 0 :=
            mem_activeIneqSet_iff.mp ha
          have hle := hd_act a ha
          have hlin' : (boxMatrix p *ᵥ (diagOp t *ᵥ (x + ε • d)) - boxRhs l u) a =
              ε * (boxMatrix p *ᵥ (diagOp t *ᵥ d)) a := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            have h0' : (boxMatrix p *ᵥ (diagOp t *ᵥ x)) a - boxRhs l u a = 0 := h0
            linarith
          rw [hlin']
          exact mul_nonpos_of_nonneg_of_nonpos hε0 hle
        · have hne0 : (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a ≠ 0 :=
            fun h ↦ ha (mem_activeIneqSet_iff.mpr h)
          have hlt : (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a < 0 :=
            lt_of_le_of_ne (feasibleSet_ineq_nonpos hx a) hne0
          set gap := -((boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a)
          have hgap : 0 < gap := neg_pos.mpr hlt
          set slope := (boxMatrix p *ᵥ (diagOp t *ᵥ d)) a
          refine ⟨gap / (|slope| + 1), by positivity, fun ε hε0 hεle ↦ ?_⟩
          have hlin' : (boxMatrix p *ᵥ (diagOp t *ᵥ (x + ε • d)) - boxRhs l u) a =
              -gap + ε * slope := by
            simp only [gap, slope, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hlin']
          have hbound : ε * slope ≤ gap := by
            calc ε * slope ≤ ε * |slope| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0
              _ ≤ ε * (|slope| + 1) := by linarith
              _ ≤ (gap / (|slope| + 1)) * (|slope| + 1) := by gcongr
              _ = gap := div_mul_cancel₀ gap (by positivity)
          linarith
      choose δa hδa_pos hδa using hper
      by_cases hne_a : (Finset.univ : Finset (Fin p ⊕ Fin p)).Nonempty
      · let epsMin : ℝ := Finset.univ.inf' hne_a δa
        have heps_pos : 0 < epsMin := (Finset.lt_inf'_iff hne_a).mpr fun a _ ↦ hδa_pos a
        refine ⟨epsMin, heps_pos, fun ε hε0 hεle ↦ mem_feasibleSet_of_ineq_sum (fun a ↦ ?_) ?_⟩
        · exact hδa a ε hε0 (le_trans hεle (Finset.inf'_le δa (Finset.mem_univ a)))
        · have hxeq := (mem_feasibleSet_iff.mp hx).2
          have hsum : ∑ i : Fin p, t i * (x + ε • d) i =
              (∑ i : Fin p, t i * x i) + ε * dotProduct d t := by
            simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hsum, hxeq, hd_eq]
          ring
      · have hne_p : p = 0 := by
          by_contra hp
          exact hne_a ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hp⟩, Finset.mem_univ _⟩
        subst hne_p
        have hxeq := (mem_feasibleSet_iff.mp hx).2
        simp at hxeq
    obtain ⟨ε₀, hε₀, hfeas⟩ := hex_eps
    by_contra hneg
    push Not at hneg
    set q := dotProduct d (regCov cov δ t *ᵥ d)
    set ε := min ε₀ ((-dotProduct d grad) / (2 * (|q| + 1)))
    have hε_pos : 0 < ε := lt_min hε₀ (div_pos (neg_pos.mpr hneg) (by positivity))
    have hε_le : ε ≤ ε₀ := min_le_left _ _
    have hε_q : ε * (|q| + 1) ≤ (-dotProduct d grad) / 2 := by
      have h1 : ε ≤ (-dotProduct d grad) / (2 * (|q| + 1)) := min_le_right _ _
      calc ε * (|q| + 1) ≤ ((-dotProduct d grad) / (2 * (|q| + 1))) * (|q| + 1) := by gcongr
        _ = (-dotProduct d grad) / 2 := by
            have hne : |q| + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hsub := relaxedObj_sub_eq (μ := μ) hreg x (x + ε • d)
    have hdiff_vec : x + ε • d - x = ε • d := by abel
    rw [hdiff_vec] at hsub
    have hle := hmin (x + ε • d) (hfeas ε (le_of_lt hε_pos) hε_le)
    have hge : 0 ≤ ε * dotProduct d grad + ε ^ 2 * q := by
      have h1 : dotProduct grad (ε • d) = ε * dotProduct d grad := by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have h2 : dotProduct (ε • d) (regCov cov δ t *ᵥ (ε • d)) = ε ^ 2 * q := by
        simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hsub' : relaxedObj cov μ δ t (x + ε • d) - relaxedObj cov μ δ t x =
          dotProduct grad (ε • d) + dotProduct (ε • d) (regCov cov δ t *ᵥ (ε • d)) := hsub
      linarith [hsub', h1, h2, hle]
    have hq_le : q ≤ |q| + 1 := by linarith [le_abs_self q]
    have hge' : 0 ≤ dotProduct d grad + ε * q := by nlinarith [hge, hε_pos]
    nlinarith [hge', hq_le, hε_q, hε_pos, hneg]
  let B : Matrix (Fin p) ((Fin p ⊕ Fin p) ⊕ Bool) ℝ := Matrix.of fun i col ↦
    match col with
    | Sum.inl a => if a ∈ Aset then -(constraintGradIneq t a i) else 0
    | Sum.inr true => t i
    | Sum.inr false => -t i
  have hfarkas_hyp : ∀ d : Fin p → ℝ, 0 ≤ d ᵥ* B → 0 ≤ dotProduct d grad := by
    intro d hdB
    refine hdir d (fun a ha ↦ ?_) ?_
    · have hcol := hdB (Sum.inl a)
      simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply, Pi.zero_apply, ha,
        ↓reduceIte] at hcol
      have hdot : ∑ i : Fin p, d i * -(constraintGradIneq t a i) =
          -((boxMatrix p *ᵥ (diagOp t *ᵥ d)) a) := by
        cases a with
        | inl k =>
          rw [boxMatrix_mulVec_inl, diagOp_mulVec, Finset.sum_eq_single k]
          · simp; ring
          · intro i _ hik; simp [hik]
          · intro h; exact absurd (Finset.mem_univ k) h
        | inr k =>
          rw [boxMatrix_mulVec_inr, diagOp_mulVec, Finset.sum_eq_single k]
          · simp; ring
          · intro i _ hik; simp [hik]
          · intro h; exact absurd (Finset.mem_univ k) h
      linarith
    · have hpos := hdB (Sum.inr true)
      have hneg := hdB (Sum.inr false)
      simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply, Pi.zero_apply] at hpos hneg
      have hneg' : ∑ i : Fin p, d i * -t i = -(∑ i : Fin p, d i * t i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      change ∑ i : Fin p, d i * t i = 0
      linarith
  obtain ⟨w, hw_nn, hw_eq⟩ := (Matrix.exists_nonneg_mulVec_eq_iff B grad).mpr hfarkas_hyp
  let lam : Fin p ⊕ Fin p → ℝ := fun a ↦ if a ∈ Aset then w (Sum.inl a) else 0
  let nu : ℝ := w (Sum.inr false) - w (Sum.inr true)
  refine ⟨lam, nu, ?_, hx, ?_, ?_⟩
  · ext i
    have hwi := congr_fun hw_eq i
    have hBw : (B *ᵥ w) i =
        -(diagOp t *ᵥ ((boxMatrix p)ᵀ *ᵥ lam)) i - nu * t i := by
      rw [diagOp_mulVec, boxMatrix_transpose_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, B,
        Matrix.of_apply, lam, nu]
      have h1 : ∑ a : Fin p,
          (if Sum.inl a ∈ Aset then -constraintGradIneq t (Sum.inl a) i else 0) *
            w (Sum.inl (Sum.inl a)) =
          (if Sum.inl i ∈ Aset then w (Sum.inl (Sum.inl i)) else 0) * t i := by
        rw [Finset.sum_eq_single i]
        · split_ifs
          · simp; ring
          · simp
        · intro a _ hai
          split_ifs <;> simp [Ne.symm hai]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : ∑ a : Fin p,
          (if Sum.inr a ∈ Aset then -constraintGradIneq t (Sum.inr a) i else 0) *
            w (Sum.inl (Sum.inr a)) =
          -((if Sum.inr i ∈ Aset then w (Sum.inl (Sum.inr i)) else 0) * t i) := by
        rw [Finset.sum_eq_single i]
        · split_ifs
          · simp; ring
          · simp
        · intro a _ hai
          split_ifs <;> simp [Ne.symm hai]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, h2]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    have hgrad_i : grad i = (2 : ℝ) * (regCov cov δ t *ᵥ x) i - (diagOp t *ᵥ μ) i := rfl
    linarith
  · intro a
    simp only [lam]
    split_ifs
    · exact hw_nn (Sum.inl a)
    · exact le_rfl
  · simp only [dotProduct]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [lam]
    split_ifs with ha
    · have h0 : (boxMatrix p *ᵥ (diagOp t *ᵥ x) - boxRhs l u) a = 0 :=
        mem_activeIneqSet_iff.mp ha
      rw [h0, mul_zero]
    · simp

/-- Existence and uniqueness of KKT multipliers at `optimalPrimal` under Assumption 1. -/
theorem existsUnique_kkt_optimal {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ}
    (hpd : (regCov cov δ t).PosDef) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : (feasibleSet l u t).Nonempty)
    (hnd : NonDegenerateAt l u t (optimalPrimal cov μ l u δ t)) :
    IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t)
      (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) ∧
    ∀ lam nu, IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t) lam nu →
      lam = optimalDualIneq cov μ l u δ t ∧ nu = optimalDualEq cov μ l u δ t := by
  have hopt := optimalPrimal_isMinOn (μ := μ) hpd hne
  have hex := exists_kkt_of_minimizer hpd.isHermitian hopt.1 hopt.2.2
  have hkkt := isKKTPoint_optimal hex
  exact ⟨hkkt, fun lam nu h ↦ kkt_multipliers_unique hlu hnd h hkkt⟩

/-- **Lemma 1 (`lem1`, Section 3.2)**: Full summary of the subproblem `(P1.4.1)` properties for
any `t ∈ 𝒯` and `δ > 0`:
1. `(P1.4.1)` is a convex optimization problem; if `cov` is positive definite or `t ≺ 1`, then
   `(P1.4.1)` is strictly convex, `x*(t)` is unique, and `tᵢ = 0 → x*ᵢ(t) = 0`.
2. LICQ holds for all `x ∈ X(t)` under Assumption 1 and `l < 0 < u`.
3. `x*(t)` satisfies the KKT conditions with unique dual multipliers `(λ*(t), ν*(t))`. -/
theorem lemma1_subproblem {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t : Fin p → ℝ}
    (hcov : cov.PosSemidef) (hδ : 0 < δ) (ht : t ∈ simplexSlice p k)
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hne : (feasibleSet l u t).Nonempty)
    (hnd : NonDegenerateFeasible l u t) :
    (Convex ℝ (feasibleSet l u t) ∧
      ConvexOn ℝ (feasibleSet l u t) (relaxedObj cov μ δ t)) ∧
    ((cov.PosDef ∨ ∀ i, t i < 1) →
      StrictConvexOn ℝ (feasibleSet l u t) (relaxedObj cov μ δ t) ∧
      (∃! x, x ∈ argminSet cov μ l u δ t) ∧
      (∀ i, t i = 0 → optimalPrimal cov μ l u δ t i = 0) ∧
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t)
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t)) ∧
    (∀ x ∈ feasibleSet l u t, IsLICQAt l u t x) := by
  have ht' := mem_simplexSlice_iff.mp ht
  have hpsd := regCov_posSemidef hcov hδ ht'.1
  refine ⟨⟨feasibleSet_convex l u t, relaxedObj_convexOn hpsd (feasibleSet_convex l u t)⟩,
    fun hstrict ↦ ?_, licq_of_nonDegenerateFeasible hlu hnd⟩
  have hpd : (regCov cov δ t).PosDef := by
    rcases hstrict with hcov_pd | hlt
    · exact regCov_posDef_of_posDef hcov_pd hδ ht'.1
    · exact regCov_posDef_of_lt_one hcov hδ fun i ↦ ⟨(ht'.1 i).1, hlt i⟩
  have hopt := optimalPrimal_isMinOn (μ := μ) hpd hne
  refine ⟨relaxedObj_strictConvexOn hpd (feasibleSet_convex l u t),
    existsUnique_minimizer_of_posDef hpd hne,
    fun i hti ↦ minimizer_coord_eq_zero_of_zero hδ hopt.1 hopt.2.2 hti,
    (existsUnique_kkt_optimal hpd hlu hne (nonDegenerateFeasible_iff.mp hnd _ hopt.1)).1⟩

/-- **Binary-vertex invariance (Section 4.1, line 336)**: At any discrete binary vertex
`s ∈ binarySlice p k`, the optimal value `valueFun cov μ l u δ s` of `(P1.4.1)` equals the
discrete objective `discreteObj cov μ s (optimalPrimal ...)` and matches the optimal value of
`(P1.3)` independently of `δ > 0`. -/
theorem valueFun_eq_discrete_on_binary {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {s : Fin p → ℝ}
    (hcov : cov.PosDef) (hδ : 0 < δ) (hs : s ∈ binarySlice p k)
    (hne : (feasibleSet l u s).Nonempty) :
    valueFun cov μ l u δ s = discreteObj cov μ s (optimalPrimal cov μ l u δ s) ∧
      valueFun cov μ l u δ s = sInf (discreteObj cov μ s '' feasibleSet l u s) := by
  have hs' := mem_binarySlice_iff.mp hs
  have hsT := mem_simplexSlice_iff.mp (binarySlice_subset_simplexSlice p k hs)
  have hpd : (regCov cov δ s).PosDef := regCov_posDef_of_posDef hcov hδ hsT.1
  have hopt := optimalPrimal_isMinOn (μ := μ) hpd hne
  have hopt_eq : relaxedObj cov μ δ s (optimalPrimal cov μ l u δ s) =
      discreteObj cov μ s (optimalPrimal cov μ l u δ s) := by
    rw [discreteObj_formula, relaxedObj_eq]
    have hsum0 : ∑ i : Fin p, (1 - s i ^ 2) * (optimalPrimal cov μ l u δ s i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hs'.1 i with h0 | h1
      · have hx0 := minimizer_coord_eq_zero_of_zero hδ hopt.1 hopt.2.2 h0
        simp [hx0]
      · simp [h1]
    have hdot : dotProduct μ (diagOp s *ᵥ optimalPrimal cov μ l u δ s) =
        ∑ i : Fin p, μ i * (s i * optimalPrimal cov μ l u δ s i) := by
      simp only [dotProduct, diagOp_mulVec]
    rw [hsum0, mul_zero, add_zero, hdot]
  have hmin_disc : ∀ x ∈ feasibleSet l u s,
      discreteObj cov μ s (optimalPrimal cov μ l u δ s) ≤ discreteObj cov μ s x := by
    intro x hx
    let y : Fin p → ℝ := fun i ↦ if s i = 0 then 0 else x i
    have hsy : diagOp s *ᵥ y = diagOp s *ᵥ x := by
      ext i
      simp only [diagOp_mulVec, y]
      split_ifs with h0
      · simp [h0]
      · rfl
    have hy_mem : y ∈ feasibleSet l u s := (mem_feasibleSet_congr_diagOp hsy).mpr hx
    have hy_eq : relaxedObj cov μ δ s y = discreteObj cov μ s x := by
      rw [relaxedObj_eq, hsy, discreteObj_formula]
      have hsum0 : ∑ i : Fin p, (1 - s i ^ 2) * y i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases hs'.1 i with h0 | h1
        · simp [y, h0]
        · simp [h1]
      have hdot : dotProduct μ (diagOp s *ᵥ x) = ∑ i : Fin p, μ i * (s i * y i) := by
        simp only [dotProduct, diagOp_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congr_fun hsy i
        simp only [diagOp_mulVec] at hi
        rw [hi]
      rw [hsum0, mul_zero, add_zero, hdot]
    calc discreteObj cov μ s (optimalPrimal cov μ l u δ s)
        = relaxedObj cov μ δ s (optimalPrimal cov μ l u δ s) := hopt_eq.symm
      _ ≤ relaxedObj cov μ δ s y := hopt.2.2 y hy_mem
      _ = discreteObj cov μ s x := hy_eq
  refine ⟨by rw [← hopt.2.1, hopt_eq], ?_⟩
  rw [← hopt.2.1, hopt_eq]
  apply le_antisymm
  · exact le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmin_disc x hx)
  · exact csInf_le ⟨discreteObj cov μ s (optimalPrimal cov μ l u δ s),
      by rintro _ ⟨x, hx, rfl⟩; exact hmin_disc x hx⟩ ⟨optimalPrimal cov μ l u δ s, hopt.1, rfl⟩

end Papers.arxiv_2606_20141
