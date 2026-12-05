module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.ContinuousOn

/-!
# Three-Dimensional Two-Hemisphere Piecewise-Smooth Twist Witness

This module constructs (under standard Lean axioms) an explicit non-degenerate 3D regular grid
and a genuinely piecewise-smooth boundary-preserving deformation satisfying all hypotheses of
Theorem 1 (`arXiv:2609.18308`) while failing global differentiability along the equatorial
interface:
`hemisphereOmega` ($\overline{B(0, 1)}$), `hemisphereCompactDomain`, `hemisphereGrid`,
`hemisphereGrid_isRegular`, `hemisphereTwistElem`, `hemisphereTwist`,
`hemisphereTwist_isGridDeformation`, and `hemisphereTwist_not_differentiableAt`.

## Source correspondence

Witnesses joint non-vacuity and genuine piecewise-smoothness for Theorem 1
(`\label{thm: criterion}`, lines 128–137) and the regularity assumption (line 186) of
`cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

/-! ### Coordinate and norm utilities for `Euc 3` and `Euc 2` -/

private theorem euc3_ext {x y : Euc 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

private theorem euc3_norm_sq (x : Euc 3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private theorem euc2_norm_sq (u : Euc 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private theorem euc3_abs_apply_le (x : Euc 3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem euc3_e0_norm : ‖(WithLp.toLp 2 ![1, 0, 0] : Euc 3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : Euc 3)‖ ^ 2 = 1 := by simp [euc3_norm_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : Euc 3)]

private theorem sgn_mul_sqrt_sq {s a : ℝ} (hs : s ^ 2 = 1) (hsa : 0 < s * a) :
    s * Real.sqrt (a ^ 2) = a := by
  have hs1 : |s| = 1 := by rw [← sq_abs] at hs; nlinarith [abs_nonneg s]
  have habs : |a| = s * a := by
    have h := abs_mul s a; rw [abs_of_pos hsa, hs1, one_mul] at h; exact h.symm
  rw [Real.sqrt_sq_eq_abs, habs, ← mul_assoc, ← sq, hs, one_mul]

/-! ### Closed unit ball domain and two-hemisphere grid decomposition -/

/-- The closed unit ball $\Omega = \overline{B(0, 1)} \subseteq \mathbb{R}^3$. -/
noncomputable def hemisphereOmega : Set (Euc 3) := Metric.closedBall 0 1

/-- Definitional unfolding of `hemisphereOmega`. -/
theorem hemisphereOmega_def : hemisphereOmega = Metric.closedBall 0 1 := by rfl

/-- Membership characterization for `hemisphereOmega`. -/
@[simp, grind =]
theorem mem_hemisphereOmega_iff {x : Euc 3} : x ∈ hemisphereOmega ↔ ‖x‖ ≤ 1 := by
  simp [hemisphereOmega_def]

private theorem interior_hemisphereOmega : interior hemisphereOmega = Metric.ball 0 1 := by
  rw [hemisphereOmega_def, interior_closedBall (0 : Euc 3) one_ne_zero]

private theorem frontier_hemisphereOmega : frontier hemisphereOmega = Metric.sphere 0 1 := by
  rw [hemisphereOmega_def, frontier_closedBall (0 : Euc 3) one_ne_zero]

/-- The closed unit ball in $\mathbb{R}^3$ is a compact connected domain. -/
theorem hemisphereCompactDomain : IsCompactDomain hemisphereOmega where
  isCompact := isCompact_closedBall 0 1
  isConnected_interior := interior_hemisphereOmega ▸ Metric.isConnected_ball zero_lt_one
  closure_interior := by
    rw [interior_hemisphereOmega, hemisphereOmega_def, closure_ball (0 : Euc 3) one_ne_zero]

/-- Upper (`true`, $x_0 \ge 0$) and lower (`false`, $x_0 \le 0$) closed hemispheres of
`hemisphereOmega`. -/
noncomputable def hemisphereElem (b : Bool) : Set (Euc 3) :=
  if b then {x ∈ hemisphereOmega | 0 ≤ x 0} else {x ∈ hemisphereOmega | x 0 ≤ 0}

/-- Membership characterization for the upper closed hemisphere `hemisphereElem true`. -/
@[simp, grind =]
theorem mem_hemisphereElem_true {x : Euc 3} : x ∈ hemisphereElem true ↔ ‖x‖ ≤ 1 ∧ 0 ≤ x 0 := by
  simp [hemisphereElem]

/-- Membership characterization for the lower closed hemisphere `hemisphereElem false`. -/
@[simp, grind =]
theorem mem_hemisphereElem_false {x : Euc 3} : x ∈ hemisphereElem false ↔ ‖x‖ ≤ 1 ∧ x 0 ≤ 0 := by
  simp [hemisphereElem]

private theorem hemisphereElem_eq_sgn (b : Bool) :
    hemisphereElem b = {x : Euc 3 | ‖x‖ ≤ 1 ∧ 0 ≤ (if b then (1 : ℝ) else -1) * x 0} := by
  ext x; cases b <;> simp [hemisphereElem]

private theorem isClosed_hemisphereElem (b : Bool) : IsClosed (hemisphereElem b) := by
  rw [hemisphereElem_eq_sgn b]
  have hc : Continuous (fun x : Euc 3 ↦ (if b then (1 : ℝ) else -1) * x 0) := by fun_prop
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hc)

private theorem interior_hemisphereElem_sgn (b : Bool) :
    interior (hemisphereElem b) =
      {x : Euc 3 | ‖x‖ < 1 ∧ 0 < (if b then (1 : ℝ) else -1) * x 0} := by
  let sgn : ℝ := if b then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; cases b <;> norm_num
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases b <;> norm_num
  rw [hemisphereElem_eq_sgn b]; apply Subset.antisymm
  · intro x hx
    have hx_norm : ‖x‖ < 1 := by
      have hsub : interior {y : Euc 3 | ‖y‖ ≤ 1 ∧ 0 ≤ sgn * y 0} ⊆ interior hemisphereOmega :=
        interior_mono fun y hy ↦ mem_hemisphereOmega_iff.mpr hy.1
      rw [interior_hemisphereOmega] at hsub; exact mem_ball_zero_iff.mp (hsub hx)
    refine ⟨hx_norm, lt_of_le_of_ne (interior_subset hx).2 ?_⟩
    intro hzero; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let d : Euc 3 := ((r / 2) * sgn) • WithLp.toLp 2 ![1, 0, 0]
    have hy_ball : x - d ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr), hsgn_abs, mul_one, euc3_e0_norm,
        mul_one]; exact half_lt_self hr
    have hy0 : 0 ≤ sgn * (x - d) 0 := (interior_subset (hball hy_ball)).2
    have hd0 : (x - d) 0 = x 0 - (r / 2) * sgn := by
      change x 0 - ((r / 2) * sgn) * (WithLp.toLp 2 ![1, 0, 0] : Euc 3) 0 = _; simp
    have hx0 : x 0 = 0 := by
      change 0 = sgn * x 0 at hzero
      have h1 : sgn * (sgn * x 0) = 0 := by rw [← hzero, mul_zero]
      rwa [← mul_assoc, ← sq, hsgn_sq, one_mul] at h1
    rw [hd0, hx0, zero_sub, mul_neg, ← mul_assoc, mul_comm sgn (r / 2), mul_assoc, ← sq,
      hsgn_sq, mul_one] at hy0; linarith
  · have hball : {x : Euc 3 | ‖x‖ < 1} = Metric.ball 0 1 := by ext x; simp [Metric.mem_ball]
    have hc : Continuous (fun x : Euc 3 ↦ (if b then (1 : ℝ) else -1) * x 0) := by fun_prop
    exact interior_maximal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
      ((hball ▸ Metric.isOpen_ball).inter (isOpen_lt continuous_const hc))

private theorem interior_hemisphereElem_true :
    interior (hemisphereElem true) = {x : Euc 3 | ‖x‖ < 1 ∧ 0 < x 0} := by
  simpa using interior_hemisphereElem_sgn true

private theorem interior_hemisphereElem_false :
    interior (hemisphereElem false) = {x : Euc 3 | ‖x‖ < 1 ∧ x 0 < 0} := by
  simp [interior_hemisphereElem_sgn false]

private theorem closure_interior_hemisphereElem (b : Bool) :
    closure (interior (hemisphereElem b)) = hemisphereElem b := by
  apply Subset.antisymm (closure_minimal interior_subset (isClosed_hemisphereElem b))
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  let sgn : ℝ := if b then 1 else -1
  let p : Euc 3 := (sgn / 2) • WithLp.toLp 2 ![1, 0, 0]
  have hp_norm : ‖p‖ = 1 / 2 := by
    have habs : |sgn / 2| = 1 / 2 := by cases b <;> norm_num [sgn]
    rw [norm_smul, Real.norm_eq_abs, habs, euc3_e0_norm, mul_one]
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have ht_pos : 0 < t := lt_min one_half_pos (div_pos hε (by positivity))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : Euc 3 := (1 - t) • x + t • p
  rw [hemisphereElem_eq_sgn b] at hx; refine ⟨y, ?_, ?_⟩
  · rw [interior_hemisphereElem_sgn b]
    have hy_norm : ‖y‖ < 1 := by
      calc ‖y‖ ≤ ‖(1 - t) • x‖ + ‖t • p‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * (1 / 2) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr ht_lt_one), abs_of_pos ht_pos, hp_norm]
        _ ≤ (1 - t) * 1 + t * (1 / 2) := by gcongr; exact hx.1
        _ < 1 := by linarith
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; cases b <;> norm_num
    have hp0 : p 0 = sgn / 2 := by
      change (sgn / 2) * (WithLp.toLp 2 ![1, 0, 0] : Euc 3) 0 = _; simp
    have hy0 : sgn * y 0 = (1 - t) * (sgn * x 0) + t / 2 := by
      have h1 : y 0 = (1 - t) * x 0 + t * (sgn / 2) := by simp [y, hp0]
      rw [h1]; linear_combination (t / 2) * hsgn_sq
    exact ⟨hy_norm, by nlinarith [hx.2]⟩
  · have hsub : x - y = t • (x - p) := by simp only [y, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hxp : ‖x - p‖ ≤ ‖x‖ + 1 := (norm_sub_le x p).trans (by rw [hp_norm]; linarith)
    calc t * ‖x - p‖ ≤ (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
          mul_le_mul (min_le_right _ _) hxp (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- Two-element hemisphere grid decomposition of `hemisphereOmega` indexed by `Bool`. -/
noncomputable def hemisphereGrid : GridDecomposition 3 hemisphereOmega Bool where
  elem := hemisphereElem
  isCompact_elem b := hemisphereCompactDomain.isCompact.of_isClosed_subset
    (isClosed_hemisphereElem b) fun x hx ↦ mem_hemisphereOmega_iff.mpr
      (hemisphereElem_eq_sgn b ▸ hx).1
  closure_interior_elem := closure_interior_hemisphereElem
  pairwiseDisjoint_interior := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    cases i <;> cases j <;> first | exact hij rfl | (
      try rw [interior_hemisphereElem_false] at hxi
      try rw [interior_hemisphereElem_true] at hxi
      try rw [interior_hemisphereElem_false] at hxj
      try rw [interior_hemisphereElem_true] at hxj
      linarith [hxi.2, hxj.2])
  iUnion_elem := by
    ext x; simp only [mem_iUnion, mem_hemisphereOmega_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ (hemisphereElem_eq_sgn b ▸ hb).1, fun hx ↦ ?_⟩
    rcases le_total 0 (x 0) with h0 | h0
    · exact ⟨true, mem_hemisphereElem_true.mpr ⟨hx, h0⟩⟩
    · exact ⟨false, mem_hemisphereElem_false.mpr ⟨hx, h0⟩⟩

/-- Definitional unfolding of `hemisphereGrid.elem`. -/
@[simp, grind =]
theorem hemisphereGrid_elem (b : Bool) : hemisphereGrid.elem b = hemisphereElem b := by rfl

/-! ### Null skeleton and stratified regularity of `hemisphereGrid` -/

private theorem trig_prod_lipschitz {f g : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) (hf_bd : ∀ t, |f t| ≤ 1) (hg_bd : ∀ t, |g t| ≤ 1)
    (a b c d : ℝ) :
    |f a * g b - f c * g d| ≤ |a - c| + |b - d| := by
  have hfa : |f a - f c| ≤ |a - c| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul a c
  have hgb : |g b - g d| ≤ |b - d| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul b d
  rw [show f a * g b - f c * g d = (f a - f c) * g b + f c * (g b - g d) by ring]
  calc |(f a - f c) * g b + f c * (g b - g d)|
      ≤ |f a - f c| * |g b| + |f c| * |g b - g d| := by
          simpa [abs_mul] using abs_add_le ((f a - f c) * g b) (f c * (g b - g d))
    _ ≤ |a - c| * 1 + 1 * |b - d| := by
        gcongr
        · exact hg_bd b
        · exact hf_bd c
    _ = |a - c| + |b - d| := by ring

private theorem sphere_param_surj {x : Euc 3} (hx : ‖x‖ = 1) :
    ∃ u : Euc 2, WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0) * Real.cos (u 1),
      Real.sin (u 0) * Real.sin (u 1)] = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← euc3_norm_sq, hx, one_pow]
  let θ : ℝ := Real.arccos (x 0)
  have hcosθ : Real.cos θ = x 0 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
      (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
  let r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have hr_eq : Real.sin θ = r := by rw [Real.sin_arccos]; congr 1; linarith
  have hr_sq : r ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2)))
  by_cases hr0 : r = 0
  · refine ⟨WithLp.toLp 2 ![θ, 0], euc3_ext (by simpa using hcosθ) ?_ ?_⟩
    · simp [hr_eq, hr0, show x 1 = 0 by nlinarith [hr_sq, sq_nonneg (x 2)]]
    · simp [hr_eq, hr0, show x 2 = 0 by nlinarith [hr_sq, sq_nonneg (x 1)]]
  · let a : ℝ := x 1 / r; let b : ℝ := x 2 / r
    have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; field_simp; exact hr_sq.symm
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    let φ : ℝ := if 0 ≤ a then Real.arcsin b else Real.pi - Real.arcsin b
    have hsinφ : Real.sin φ = b := by
      dsimp [φ]; split_ifs
      · exact Real.sin_arcsin hb_bd.1 hb_bd.2
      · rw [Real.sin_pi_sub, Real.sin_arcsin hb_bd.1 hb_bd.2]
    have hcosφ : Real.cos φ = a := by
      have hsqa : Real.sqrt (1 - b ^ 2) = |a| := by
        rw [show (1 - b ^ 2) = a ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp [φ]; split_ifs with ha
      · rw [Real.cos_arcsin, hsqa, abs_of_nonneg ha]
      · rw [Real.cos_pi_sub, Real.cos_arcsin, hsqa, abs_of_neg (lt_of_not_ge ha), neg_neg]
    refine ⟨WithLp.toLp 2 ![θ, φ], euc3_ext (by simpa using hcosθ) ?_ ?_⟩
    · simp [hr_eq, hcosφ, a, mul_div_cancel₀ _ hr0]
    · simp [hr_eq, hsinφ, b, mul_div_cancel₀ _ hr0]

private theorem hemisphereGrid_hasNullSkeleton : HasNullSkeleton hemisphereGrid := by
  rw [hasNullSkeleton_succ_iff]
  let g : Bool → Euc 2 → Euc 3 := fun b u ↦ if b then WithLp.toLp 2 ![0, u 0, u 1]
    else WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0) * Real.cos (u 1),
      Real.sin (u 0) * Real.sin (u 1)]
  refine ⟨Bool, inferInstance, fun _ ↦ Set.univ, g, 3, ?_, ?_⟩
  · intro b; rw [lipschitzOnWith_univ, lipschitzWith_iff_dist_le_mul]; intro u v
    rw [dist_eq_norm, dist_eq_norm, show ((3 : NNReal) : ℝ) = 3 by norm_num]
    cases b
    · have hu : ∀ j : Fin 2, |u j - v j| ≤ ‖u - v‖ := fun j ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) j
      have h0 : |g false u 0 - g false v 0| ≤ ‖u - v‖ := by
        have hc : |Real.cos (u 0) - Real.cos (v 0)| ≤ |u 0 - v 0| := by
          simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
            Real.lipschitzWith_cos.dist_le_mul (u 0) (v 0)
        simpa [g] using hc.trans (hu 0)
      have h1 : |g false u 1 - g false v 1| ≤ 2 * ‖u - v‖ := by
        simpa [g] using (trig_prod_lipschitz Real.lipschitzWith_sin Real.lipschitzWith_cos
          Real.abs_sin_le_one Real.abs_cos_le_one (u 0) (u 1) (v 0) (v 1)).trans
          (by linarith [hu 0, hu 1])
      have h2 : |g false u 2 - g false v 2| ≤ 2 * ‖u - v‖ := by
        simpa [g] using (trig_prod_lipschitz Real.lipschitzWith_sin Real.lipschitzWith_sin
          Real.abs_sin_le_one Real.abs_sin_le_one (u 0) (u 1) (v 0) (v 1)).trans
          (by linarith [hu 0, hu 1])
      have hsq : ‖g false u - g false v‖ ^ 2 ≤ (3 * ‖u - v‖) ^ 2 := by
        rw [euc3_norm_sq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
        have h0' := abs_le.mp h0; have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
        nlinarith [norm_nonneg (u - v)]
      nlinarith [norm_nonneg (g false u - g false v), norm_nonneg (u - v)]
    · have hsq : ‖g true u - g true v‖ ^ 2 = ‖u - v‖ ^ 2 := by
        rw [euc3_norm_sq, euc2_norm_sq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
          PiLp.sub_apply, PiLp.sub_apply]; simp [g]
      nlinarith [norm_nonneg (g true u - g true v), norm_nonneg (u - v)]
  · intro x hx
    rw [GridDecomposition.mem_skeleton_iff] at hx; obtain ⟨b, hb⟩ := hx
    rw [hemisphereGrid.frontier_elem_eq b, hemisphereGrid_elem] at hb
    have hcases : ‖x‖ = 1 ∨ x 0 = 0 := by
      cases b <;> [have hx' := mem_hemisphereElem_false.mp hb.1;
        have hx' := mem_hemisphereElem_true.mp hb.1] <;>
        by_contra hnot <;> push Not at hnot
      · exact hb.2 (interior_hemisphereElem_false.symm ▸
          ⟨lt_of_le_of_ne hx'.1 hnot.1, lt_of_le_of_ne hx'.2 hnot.2⟩)
      · exact hb.2 (interior_hemisphereElem_true.symm ▸
          ⟨lt_of_le_of_ne hx'.1 hnot.1, lt_of_le_of_ne hx'.2 hnot.2.symm⟩)
    rcases hcases with hnorm | hx0
    · obtain ⟨u, hu⟩ := sphere_param_surj hnorm
      exact mem_iUnion.mpr ⟨false, u, mem_univ _, by simpa [g] using hu⟩
    · exact mem_iUnion.mpr ⟨true, WithLp.toLp 2 ![x 1, x 2], mem_univ _,
        euc3_ext (by simp [g, hx0]) (by simp [g]) (by simp [g])⟩

private theorem norm_sq_eq_one_sub_iff {y : Euc 3} {t : ℝ} (h : ‖y‖ ^ 2 = 1 - t) :
    (0 ≤ t ↔ y ∈ hemisphereOmega) ∧ (0 < t ↔ y ∈ interior hemisphereOmega) ∧
    (t = 0 ↔ y ∈ frontier hemisphereOmega) := by
  rw [mem_hemisphereOmega_iff, interior_hemisphereOmega, mem_ball_zero_iff,
    frontier_hemisphereOmega, Metric.mem_sphere, dist_zero_right]
  refine ⟨⟨fun ht ↦ by nlinarith [norm_nonneg y], fun hy ↦ by nlinarith [norm_nonneg y]⟩,
    ⟨fun ht ↦ by nlinarith [norm_nonneg y], fun hy ↦ by nlinarith [norm_nonneg y]⟩,
    ⟨fun ht ↦ by nlinarith [norm_nonneg y], fun hy ↦ by rw [hy] at h; linarith⟩⟩

private theorem bijOn_ball_of_inv {Φ inv : Euc 3 → Euc 3} {U : Set (Euc 3)} {ε : ℝ}
    (hmaps : ∀ u ∈ Metric.ball 0 ε, Φ u ∈ U) (hleft : ∀ u ∈ Metric.ball 0 ε, inv (Φ u) = u)
    (hright : ∀ y ∈ U, Φ (inv y) = y) (hinv_maps : ∀ y ∈ U, ‖inv y‖ < ε) :
    Set.BijOn Φ (Metric.ball 0 ε) U :=
  ⟨hmaps, fun u₁ hu₁ u₂ hu₂ huv ↦ by rw [← hleft u₁ hu₁, ← hleft u₂ hu₂, huv],
    fun y hy ↦ ⟨inv y, mem_ball_zero_iff.mpr (hinv_maps y hy), hright y hy⟩⟩

private theorem isOpen_pos_inter_inv_ball {L : Euc 3 → ℝ} {inv : Euc 3 → Euc 3} {ε : ℝ}
    (hL : Continuous L) (hinv : Continuous inv) :
    IsOpen {y : Euc 3 | 0 < L y ∧ ‖inv y‖ < ε} := by
  have heq : {y : Euc 3 | ‖inv y‖ < ε} = inv ⁻¹' Metric.ball 0 ε := by
    ext y; simp [Metric.mem_ball]
  exact (isOpen_lt continuous_const hL).inter (heq ▸ Metric.isOpen_ball.preimage hinv)

private theorem isInteriorInterfacePoint_hemisphere {x : Euc 3}
    (hx_norm : ‖x‖ < 1) (hx0 : x 0 = 0) : IsInteriorInterfacePoint hemisphereGrid x := by
  rw [isInteriorInterfacePoint_iff]
  let ε : ℝ := 1 - ‖x‖; have hε : 0 < ε := sub_pos.mpr hx_norm
  refine ⟨true, false, ε, Metric.ball x ε, fun u ↦ x + u, by decide, hε,
    Metric.isOpen_ball, ?_, Metric.mem_ball_self hε, ?_,
    (contDiff_const.add contDiff_id).contDiffOn, ?_, by simp, ?_, ?_, ?_⟩
  · intro y hy; rw [interior_hemisphereOmega, Metric.mem_ball, dist_zero_right]
    have hxy : ‖y - x‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    linarith
  · exact ⟨fun u hu ↦ by simpa [Metric.mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hu,
      fun u _ v _ huv ↦ add_left_cancel huv,
      fun y hy ↦ ⟨y - x, by simpa [Metric.mem_ball, dist_eq_norm] using hy, add_sub_cancel x y⟩⟩
  · intro u _
    have hf : HasFDerivAt (fun v : Euc 3 ↦ x + v) (ContinuousLinearMap.id ℝ (Euc 3)) u :=
      (hasFDerivAt_id u).const_add x
    rw [hf.fderiv]; change LinearMap.det (LinearMap.id : Euc 3 →ₗ[ℝ] Euc 3) ≠ 0; simp
  · intro u hu hu0; rw [hemisphereGrid_elem, interior_hemisphereElem_true]
    exact ⟨(norm_add_le x u).trans_lt (by linarith [mem_ball_zero_iff.mp hu]),
      by change 0 < x 0 + u 0; linarith⟩
  · intro u hu hu0; rw [hemisphereGrid_elem, interior_hemisphereElem_false]
    exact ⟨(norm_add_le x u).trans_lt (by linarith [mem_ball_zero_iff.mp hu]),
      by change x 0 + u 0 < 0; linarith⟩
  · intro u hu hu0
    have hnorm : ‖x + u‖ ≤ 1 := (norm_add_le x u).trans (by linarith [mem_ball_zero_iff.mp hu])
    have hval : (x + u) 0 = 0 := by change x 0 + u 0 = 0; linarith
    exact ⟨mem_hemisphereElem_true.mpr ⟨hnorm, hval.ge⟩,
      mem_hemisphereElem_false.mpr ⟨hnorm, hval.le⟩⟩

private theorem isBoundaryFacePoint_hemisphere {x : Euc 3}
    (hx_norm : ‖x‖ = 1) (hx0 : x 0 ≠ 0) : IsBoundaryFacePoint hemisphereGrid x := by
  rw [isBoundaryFacePoint_iff]
  let i : Bool := decide (0 < x 0); let sgn : ℝ := if 0 < x 0 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_x0 : 0 < sgn * x 0 := by
    dsimp [sgn]; split_ifs with h
    · simpa using h
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp h) hx0)
  let ε : ℝ := x 0 ^ 2 / 8; have hε : 0 < ε := by positivity
  let rad : Euc 3 → ℝ := fun u ↦ 1 - u 0 - (x 1 + u 1) ^ 2 - (x 2 + u 2) ^ 2
  let Φ : Euc 3 → Euc 3 := fun u ↦ WithLp.toLp 2 ![sgn * Real.sqrt (rad u), x 1 + u 1, x 2 + u 2]
  let inv : Euc 3 → Euc 3 := fun y ↦ WithLp.toLp 2 ![1 - ‖y‖ ^ 2, y 1 - x 1, y 2 - x 2]
  let U : Set (Euc 3) := {y : Euc 3 | 0 < sgn * y 0 ∧ ‖inv y‖ < ε}
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← euc3_norm_sq, hx_norm, one_pow]
  have hx0_sq_le : x 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hrad_pos : ∀ u ∈ Metric.ball (0 : Euc 3) ε, 0 < rad u := fun u hu ↦ by
    have hu_norm : ‖u‖ < ε := mem_ball_zero_iff.mp hu
    have hub : ∀ j : Fin 3, |u j| < ε := fun j ↦ (euc3_abs_apply_le u j).trans_lt hu_norm
    have hu12' : u 1 ^ 2 + u 2 ^ 2 < x 0 ^ 2 / 64 := by
      have h12 : u 1 ^ 2 + u 2 ^ 2 ≤ ‖u‖ ^ 2 := by rw [euc3_norm_sq]; linarith [sq_nonneg (u 0)]
      have hsq : ‖u‖ ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith [norm_nonneg u]) hu_norm
      have hε_sq : ε ^ 2 ≤ x 0 ^ 2 / 64 := by dsimp [ε]; nlinarith [sq_nonneg (x 0)]
      exact h12.trans_lt (hsq.trans_le hε_sq)
    have h2 : -2 * x 1 * u 1 ≥ -2 * ε := by
      nlinarith [abs_le.mp (hx_norm ▸ euc3_abs_apply_le x 1), abs_lt.mp (hub 1)]
    have h3 : -2 * x 2 * u 2 ≥ -2 * ε := by
      nlinarith [abs_le.mp (hx_norm ▸ euc3_abs_apply_le x 2), abs_lt.mp (hub 2)]
    have hrad_eq :
        rad u = x 0 ^ 2 - u 0 - 2 * x 1 * u 1 - 2 * x 2 * u 2 - (u 1 ^ 2 + u 2 ^ 2) := by
      dsimp [rad]; linarith
    have hε_eq : ε = x 0 ^ 2 / 8 := rfl
    linarith [(abs_lt.mp (hub 0)).2, show (0 : ℝ) < x 0 ^ 2 by positivity]
  have hnorm_Φ : ∀ u ∈ Metric.ball (0 : Euc 3) ε, ‖Φ u‖ ^ 2 = 1 - u 0 := fun u hu ↦ by
    rw [euc3_norm_sq]
    have hsq : (sgn * Real.sqrt (rad u)) ^ 2 = rad u := by
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (hrad_pos u hu).le]
    change (sgn * Real.sqrt (rad u)) ^ 2 + (x 1 + u 1) ^ 2 + (x 2 + u 2) ^ 2 = 1 - u 0
    rw [hsq]; dsimp [rad]; ring
  have hcoord0_pos : ∀ u ∈ Metric.ball (0 : Euc 3) ε, 0 < sgn * (Φ u) 0 := fun u hu ↦ by
    change 0 < sgn * (sgn * Real.sqrt (rad u))
    rw [← mul_assoc, ← sq, hsgn_sq, one_mul]; exact Real.sqrt_pos.mpr (hrad_pos u hu)
  have hinv_Φ : ∀ u ∈ Metric.ball (0 : Euc 3) ε, inv (Φ u) = u := fun u hu ↦
    euc3_ext (by change 1 - ‖Φ u‖ ^ 2 = u 0; rw [hnorm_Φ u hu]; ring)
      (by change (x 1 + u 1) - x 1 = u 1; ring) (by change (x 2 + u 2) - x 2 = u 2; ring)
  have hΦ_inv : ∀ y ∈ U, Φ (inv y) = y := fun y hy ↦ by
    have hrad_inv : rad (inv y) = y 0 ^ 2 := by
      have hsqy := euc3_norm_sq y; dsimp [rad, inv]
      change 1 - (1 - ‖y‖ ^ 2) - (x 1 + (y 1 - x 1)) ^ 2 - (x 2 + (y 2 - x 2)) ^ 2 = y 0 ^ 2
      linarith
    refine euc3_ext ?_ (by change x 1 + (y 1 - x 1) = y 1; ring)
      (by change x 2 + (y 2 - x 2) = y 2; ring)
    change sgn * Real.sqrt (rad (inv y)) = y 0
    rw [hrad_inv]; exact sgn_mul_sqrt_sq hsgn_sq hy.1
  have hx_inv : inv x = 0 := euc3_ext (by change 1 - ‖x‖ ^ 2 = 0; rw [hx_norm]; norm_num)
    (by change x 1 - x 1 = 0; ring) (by change x 2 - x 2 = 0; ring)
  have hΦ_zero : Φ 0 = x := by
    have hrad0 : rad 0 = x 0 ^ 2 := by
      dsimp [rad]; change 1 - 0 - (x 1 + 0) ^ 2 - (x 2 + 0) ^ 2 = x 0 ^ 2; linarith
    refine euc3_ext ?_ (by change x 1 + 0 = x 1; ring) (by change x 2 + 0 = x 2; ring)
    change sgn * Real.sqrt (rad 0) = x 0; rw [hrad0]; exact sgn_mul_sqrt_sq hsgn_sq hsgn_x0
  have h_elem_equiv : ∀ u ∈ Metric.ball (0 : Euc 3) ε,
      (Φ u ∈ hemisphereGrid.elem i ↔ Φ u ∈ hemisphereOmega) ∧
      (Φ u ∈ interior (hemisphereGrid.elem i) ↔ Φ u ∈ interior hemisphereOmega) := fun u hu ↦ by
    have hc := hcoord0_pos u hu
    rw [hemisphereGrid_elem, mem_hemisphereOmega_iff, interior_hemisphereOmega, mem_ball_zero_iff]
    by_cases hx_pos : 0 < x 0
    · have hs : sgn = 1 := ite_eq_left_iff.mpr fun h ↦ (h hx_pos).elim
      have h0 : 0 < (Φ u) 0 := by rw [hs] at hc; linarith
      dsimp only [i]
      rw [decide_eq_true hx_pos, mem_hemisphereElem_true, interior_hemisphereElem_true]
      exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, h0.le⟩⟩, ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0⟩⟩⟩
    · have hs : sgn = -1 := ite_eq_right_iff.mpr fun h ↦ (hx_pos h).elim
      have h0 : (Φ u) 0 < 0 := by rw [hs] at hc; linarith
      dsimp only [i]
      rw [decide_eq_false hx_pos, mem_hemisphereElem_false, interior_hemisphereElem_false]
      exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, h0.le⟩⟩, ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0⟩⟩⟩
  refine ⟨i, ε, U, Φ, hε, isOpen_pos_inter_inv_ball (by fun_prop) (by fun_prop),
    ⟨hsgn_x0, by rw [hx_inv, norm_zero]; exact hε⟩,
    bijOn_ball_of_inv (fun u hu ↦ ⟨hcoord0_pos u hu, by
      rw [hinv_Φ u hu]; exact mem_ball_zero_iff.mp hu⟩) hinv_Φ hΦ_inv (fun y hy ↦ hy.2),
    (by fun_prop : Continuous Φ).continuousOn, hΦ_zero,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).1,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).1.trans (h_elem_equiv u hu).1.symm,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).2.1.trans (h_elem_equiv u hu).2.symm,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).2.2⟩

private theorem isBoundaryEdgePoint3D_hemisphere {x : Euc 3}
    (hx_norm : ‖x‖ = 1) (hx0 : x 0 = 0) : IsBoundaryEdgePoint3D hemisphereGrid x := by
  rw [isBoundaryEdgePoint3D_iff]
  have hx12 : x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := euc3_norm_sq x; rw [hx_norm, one_pow, hx0, zero_pow two_ne_zero, zero_add] at h
    exact h.symm
  let ε : ℝ := 1 / 4; have hε : 0 < ε := by norm_num
  let R : Euc 3 → Euc 3 := fun w ↦
    WithLp.toLp 2 ![w 1, -w 0 * x 1 - w 2 * x 2, -w 0 * x 2 + w 2 * x 1]
  let R_inv : Euc 3 → Euc 3 := fun y ↦
    WithLp.toLp 2 ![-(x 1 * y 1 + x 2 * y 2), y 0, -x 2 * y 1 + x 1 * y 2]
  have hR_norm : ∀ w, ‖R w‖ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
    rw [euc3_norm_sq, euc3_norm_sq]
    change w 1 ^ 2 + (-w 0 * x 1 - w 2 * x 2) ^ 2 + (-w 0 * x 2 + w 2 * x 1) ^ 2 = _
    linear_combination (w 0 ^ 2 + w 2 ^ 2) * hx12
  have hR_inv : ∀ y, R (R_inv y) = y := fun y ↦ euc3_ext rfl
    (by change -(-(x 1 * y 1 + x 2 * y 2)) * x 1 - (-x 2 * y 1 + x 1 * y 2) * x 2 = y 1
        linear_combination y 1 * hx12)
    (by change -(-(x 1 * y 1 + x 2 * y 2)) * x 2 + (-x 2 * y 1 + x 1 * y 2) * x 1 = y 2
        linear_combination y 2 * hx12)
  have hR_inv' : ∀ w, R_inv (R w) = w := fun w ↦ euc3_ext
    (by change -(x 1 * (-w 0 * x 1 - w 2 * x 2) + x 2 * (-w 0 * x 2 + w 2 * x 1)) = w 0
        linear_combination w 0 * hx12) rfl
    (by change -x 2 * (-w 0 * x 1 - w 2 * x 2) + x 1 * (-w 0 * x 2 + w 2 * x 1) = w 2
        linear_combination w 2 * hx12)
  let rad : Euc 3 → ℝ := fun u ↦ 1 - u 0 - u 1 ^ 2 - u 2 ^ 2
  let wfn : Euc 3 → Euc 3 := fun u ↦ WithLp.toLp 2 ![-Real.sqrt (rad u), u 1, u 2]
  let Φ : Euc 3 → Euc 3 := fun u ↦ R (wfn u)
  let invE : Euc 3 → Euc 3 := fun y ↦ WithLp.toLp 2 ![1 - ‖y‖ ^ 2, y 0, -x 2 * y 1 + x 1 * y 2]
  let U : Set (Euc 3) := {y : Euc 3 | 0 < x 1 * y 1 + x 2 * y 2 ∧ ‖invE y‖ < ε}
  have hrad_pos : ∀ u ∈ Metric.ball (0 : Euc 3) ε, 0 < rad u := fun u hu ↦ by
    have hu_norm : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp hu
    have hu0 := abs_lt.mp ((euc3_abs_apply_le u 0).trans_lt hu_norm)
    have hu12 : u 1 ^ 2 + u 2 ^ 2 ≤ ‖u‖ ^ 2 := by rw [euc3_norm_sq]; linarith [sq_nonneg (u 0)]
    have hsq : ‖u‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg u]
    dsimp [rad]; linarith
  have hnorm_Φ : ∀ u ∈ Metric.ball (0 : Euc 3) ε, ‖Φ u‖ ^ 2 = 1 - u 0 := fun u hu ↦ by
    dsimp [Φ]; rw [hR_norm, euc3_norm_sq]
    change (-Real.sqrt (rad u)) ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 - u 0
    rw [neg_sq, Real.sq_sqrt (hrad_pos u hu).le]; dsimp [rad]; ring
  have hinvE_Φ : ∀ u ∈ Metric.ball (0 : Euc 3) ε, invE (Φ u) = u := fun u hu ↦
    euc3_ext (by change 1 - ‖Φ u‖ ^ 2 = u 0; rw [hnorm_Φ u hu]; ring) rfl
      (by simpa [invE, R_inv, Φ, wfn] using congr_arg (fun z : Euc 3 ↦ z 2) (hR_inv' (wfn u)))
  have hdot_pos : ∀ u ∈ Metric.ball (0 : Euc 3) ε, 0 < x 1 * (Φ u) 1 + x 2 * (Φ u) 2 :=
    fun u hu ↦ by
      have h := congr_arg (fun z : Euc 3 ↦ z 0) (hR_inv' (wfn u))
      change -(x 1 * (Φ u) 1 + x 2 * (Φ u) 2) = -Real.sqrt (rad u) at h
      linarith [Real.sqrt_pos.mpr (hrad_pos u hu)]
  have hΦ_invE : ∀ y ∈ U, Φ (invE y) = y := fun y hy ↦ by
    have hrad_y : rad (invE y) = (x 1 * y 1 + x 2 * y 2) ^ 2 := by
      have hsqy := euc3_norm_sq y; dsimp [rad, invE]
      change 1 - (1 - ‖y‖ ^ 2) - y 0 ^ 2 - (-x 2 * y 1 + x 1 * y 2) ^ 2 = _
      nlinarith [hx12]
    have hw : wfn (invE y) = R_inv y := euc3_ext
      (by change -Real.sqrt (rad (invE y)) = -(x 1 * y 1 + x 2 * y 2)
          rw [hrad_y, Real.sqrt_sq hy.1.le]) rfl rfl
    dsimp [Φ]; rw [hw, hR_inv]
  have hΦ_zero : Φ 0 = x := by
    have hrad0 : rad 0 = 1 := by dsimp [rad]; norm_num
    refine euc3_ext (by change (0 : ℝ) = x 0; exact hx0.symm)
      (by change -(-Real.sqrt (rad 0)) * x 1 - 0 * x 2 = x 1; rw [hrad0, Real.sqrt_one]; ring)
      (by change -(-Real.sqrt (rad 0)) * x 2 + 0 * x 1 = x 2; rw [hrad0, Real.sqrt_one]; ring)
  have hinv_x : invE x = 0 := euc3_ext (by change 1 - ‖x‖ ^ 2 = 0; rw [hx_norm]; norm_num)
    (by change x 0 = 0; exact hx0) (by change -x 2 * x 1 + x 1 * x 2 = 0; ring)
  refine ⟨frontier_hemisphereOmega ▸ Metric.mem_sphere.mpr (dist_zero_right x ▸ hx_norm),
    ε, U, Φ, hε, isOpen_pos_inter_inv_ball (by fun_prop) (by fun_prop),
    ⟨by rw [← sq, ← sq, hx12]; norm_num, by rw [hinv_x, norm_zero]; exact hε⟩,
    bijOn_ball_of_inv (fun u hu ↦ ⟨hdot_pos u hu, by
      rw [hinvE_Φ u hu]; exact mem_ball_zero_iff.mp hu⟩) hinvE_Φ hΦ_invE (fun y hy ↦ hy.2),
    (by fun_prop : Continuous Φ).continuousOn, hΦ_zero,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).1,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).2.1,
    fun u hu ↦ (norm_sq_eq_one_sub_iff (hnorm_Φ u hu)).2.2, ?_, ?_, ?_⟩
  · intro b _ u hu hu0 hu1
    have hnorm : ‖Φ u‖ ≤ 1 := by
      have h := hnorm_Φ u hu; rw [hu0, sub_zero] at h; nlinarith [norm_nonneg (Φ u)]
    have hc0 : (Φ u) 0 = 0 := hu1
    rw [hemisphereGrid_elem]; cases b <;>
      [exact mem_hemisphereElem_false.mpr ⟨hnorm, hc0.le⟩;
       exact mem_hemisphereElem_true.mpr ⟨hnorm, hc0.ge⟩]
  · intro u hu hu0
    have hnorm : ‖Φ u‖ < 1 := by have h := hnorm_Φ u hu; nlinarith [norm_nonneg (Φ u)]
    rcases lt_trichotomy ((Φ u) 0) 0 with hc | hc | hc
    · exact Or.inl ⟨false, interior_hemisphereElem_false ▸ ⟨hnorm, hc⟩⟩
    · exact Or.inr (isInteriorInterfacePoint_hemisphere hnorm hc)
    · exact Or.inl ⟨true, interior_hemisphereElem_true ▸ ⟨hnorm, hc⟩⟩
  · intro u hu hu0 hu1
    have hnorm : ‖Φ u‖ = 1 := by
      have h := hnorm_Φ u hu; rw [hu0, sub_zero] at h; nlinarith [norm_nonneg (Φ u)]
    exact isBoundaryFacePoint_hemisphere hnorm hu1

/-- `hemisphereGrid` is a regular 3D grid decomposition in the sense of `IsRegularGrid`. -/
theorem hemisphereGrid_isRegular : IsRegularGrid hemisphereGrid := by
  rw [isRegularGrid_three_iff]
  refine ⟨hemisphereGrid_hasNullSkeleton, fun x hx ↦ ?_⟩
  rw [mem_hemisphereOmega_iff] at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
    · exact Or.inl ⟨false, interior_hemisphereElem_false ▸ ⟨hlt, hx0⟩⟩
    · exact Or.inr (Or.inl (isInteriorInterfacePoint_hemisphere hlt hx0))
    · exact Or.inl ⟨true, interior_hemisphereElem_true ▸ ⟨hlt, hx0⟩⟩
  · rcases eq_or_ne (x 0) 0 with hx0 | hx0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isBoundaryEdgePoint3D_hemisphere heq hx0)))))
    · exact Or.inr (Or.inr (Or.inl (isBoundaryFacePoint_hemisphere heq hx0)))

/-! ### Piecewise-smooth differential twist deformation and interface non-differentiability -/

/-- Elementwise smooth twist map on hemisphere `b` at time `s`: rotates $(x_1, x_2)$ by angle
$s x_0$ on the upper hemisphere (`true`) and $2 s x_0$ on the lower hemisphere (`false`). -/
noncomputable def hemisphereTwistElem (b : Bool) (s : ℝ) (x : Euc 3) : Euc 3 :=
  let c : ℝ := if b then 1 else 2
  let θ : ℝ := s * c * x 0
  WithLp.toLp 2
    ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2]

/-- Definitional unfolding of `hemisphereTwistElem`. -/
theorem hemisphereTwistElem_def (b : Bool) (s : ℝ) (x : Euc 3) :
    hemisphereTwistElem b s x =
      let c : ℝ := if b then 1 else 2
      let θ : ℝ := s * c * x 0
      WithLp.toLp 2
        ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2] := by
  rfl

/-- Global piecewise-smooth twist deformation obtained by gluing `hemisphereTwistElem true` on
$x_0 \ge 0$ and `hemisphereTwistElem false` on $x_0 < 0$. -/
noncomputable def hemisphereTwist (s : ℝ) (x : Euc 3) : Euc 3 :=
  if 0 ≤ x 0 then hemisphereTwistElem true s x else hemisphereTwistElem false s x

/-- Definitional unfolding of `hemisphereTwist`. -/
theorem hemisphereTwist_def (s : ℝ) (x : Euc 3) :
    hemisphereTwist s x =
      if 0 ≤ x 0 then hemisphereTwistElem true s x else hemisphereTwistElem false s x := by
  rfl

private theorem hemisphereTwistElem_of_coord_zero (b : Bool) (s : ℝ) {x : Euc 3}
    (hx : x 0 = 0) : hemisphereTwistElem b s x = x :=
  euc3_ext (by simp [hemisphereTwistElem_def, hx]) (by simp [hemisphereTwistElem_def, hx])
    (by simp [hemisphereTwistElem_def, hx])

private theorem norm_hemisphereTwistElem (b : Bool) (s : ℝ) (x : Euc 3) :
    ‖hemisphereTwistElem b s x‖ = ‖x‖ := by
  have hsq : ‖hemisphereTwistElem b s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [euc3_norm_sq, euc3_norm_sq]; dsimp [hemisphereTwistElem]
    have hcs := Real.cos_sq_add_sin_sq (s * (if b then (1 : ℝ) else 2) * x 0)
    calc x 0 ^ 2 + (Real.cos _ * x 1 - Real.sin _ * x 2) ^ 2 +
          (Real.sin _ * x 1 + Real.cos _ * x 2) ^ 2
        = x 0 ^ 2 + (Real.cos _ ^ 2 + Real.sin _ ^ 2) * (x 1 ^ 2 + x 2 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hcs]; ring
  nlinarith [norm_nonneg (hemisphereTwistElem b s x), norm_nonneg x]

private theorem contDiff_hemisphereTwistElem (b : Bool) (s : ℝ) :
    ContDiff ℝ 1 (hemisphereTwistElem b s) := by
  rw [contDiff_piLp]; intro i
  have h0 : ContDiff ℝ 1 (fun x : Euc 3 ↦ x 0) := contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))
  have h1 : ContDiff ℝ 1 (fun x : Euc 3 ↦ x 1) := contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))
  have h2 : ContDiff ℝ 1 (fun x : Euc 3 ↦ x 2) := contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))
  have hθ : ContDiff ℝ 1 (fun x : Euc 3 ↦ s * (if b then (1 : ℝ) else 2) * x 0) :=
    contDiff_const.mul h0
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simpa [hemisphereTwistElem] using h0
  · simpa [hemisphereTwistElem] using
      ((Real.contDiff_cos.comp hθ).mul h1).sub ((Real.contDiff_sin.comp hθ).mul h2)
  · simpa [hemisphereTwistElem] using
      ((Real.contDiff_sin.comp hθ).mul h1).add ((Real.contDiff_cos.comp hθ).mul h2)
  · omega

private theorem det_fderiv_hemisphereTwistElem (b : Bool) (x : Euc 3) :
    (fderiv ℝ (hemisphereTwistElem b 1) x).det = 1 := by
  let c : ℝ := if b then 1 else 2; let θ : ℝ := 1 * c * x 0
  let p : Fin 3 → (Euc 3 →L[ℝ] ℝ) := fun j ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j
  have hp : ∀ j, HasFDerivAt (fun y : Euc 3 ↦ y j) (p j) x := fun j ↦ PiLp.hasFDerivAt_apply 2 x j
  have hθ : HasFDerivAt (fun y : Euc 3 ↦ 1 * c * y 0) ((1 * c) • p 0) x := (hp 0).const_mul _
  have hcos : HasFDerivAt (fun y : Euc 3 ↦ Real.cos (1 * c * y 0))
      ((-Real.sin θ) • ((1 * c) • p 0)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) x (Real.hasDerivAt_cos θ) hθ
  have hsin : HasFDerivAt (fun y : Euc 3 ↦ Real.sin (1 * c * y 0))
      ((Real.cos θ) • ((1 * c) • p 0)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) x (Real.hasDerivAt_sin θ) hθ
  let L0 : Euc 3 →L[ℝ] ℝ := p 0
  let L1 : Euc 3 →L[ℝ] ℝ :=
    (Real.cos θ • p 1 + x 1 • ((-Real.sin θ) • ((1 * c) • p 0))) -
      (Real.sin θ • p 2 + x 2 • ((Real.cos θ) • ((1 * c) • p 0)))
  let L2 : Euc 3 →L[ℝ] ℝ :=
    (Real.sin θ • p 1 + x 1 • ((Real.cos θ) • ((1 * c) • p 0))) +
      (Real.cos θ • p 2 + x 2 • ((-Real.sin θ) • ((1 * c) • p 0)))
  let e : (Fin 3 → ℝ) →L[ℝ] Euc 3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let L : Euc 3 →L[ℝ] Euc 3 := e.comp (ContinuousLinearMap.pi ![L0, L1, L2])
  have hL_deriv : HasFDerivAt (hemisphereTwistElem b 1) L x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i; rw [hasFDerivWithinAt_univ]
    have hcomp : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L L = ![L0, L1, L2] i := by ext v; rfl
    rw [hcomp]; rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact hp 0
    · dsimp only [hemisphereTwistElem]; exact (hcos.mul (hp 1)).sub (hsin.mul (hp 2))
    · dsimp only [hemisphereTwistElem]; exact (hsin.mul (hp 1)).add (hcos.mul (hp 2))
    · omega
  rw [hL_deriv.fderiv]
  let b3 : Module.Basis (Fin 3) ℝ (Euc 3) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (L : Euc 3 →ₗ[ℝ] Euc 3) = 1
  rw [← LinearMap.det_toMatrix b3 (L : Euc 3 →ₗ[ℝ] Euc 3), Matrix.det_fin_three]
  have hmat : ∀ i j : Fin 3,
      LinearMap.toMatrix b3 b3 (L : Euc 3 →ₗ[ℝ] Euc 3) i j =
        (L (EuclideanSpace.single j 1)) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  simp only [hmat, L, e, L0, L1, L2, p]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `hemisphereTwist` satisfies `IsGridDeformation hemisphereGrid 1` with elementwise maps
`hemisphereTwistElem`. -/
theorem hemisphereTwist_isGridDeformation :
    IsGridDeformation hemisphereGrid 1 hemisphereTwist hemisphereTwistElem where
  s₀_pos := one_pos
  elem_open_nbhd b :=
    ⟨Set.univ, isOpen_univ, subset_univ _, (contDiff_hemisphereTwistElem b 1).contDiffOn⟩
  agrees_on_elem b s _ x hx := by
    rw [hemisphereGrid_elem] at hx; rw [hemisphereTwist_def]
    cases b
    · have hx0 : x 0 ≤ 0 := (mem_hemisphereElem_false.mp hx).2
      split_ifs with h0
      · rw [hemisphereTwistElem_of_coord_zero true s (le_antisymm hx0 h0),
          hemisphereTwistElem_of_coord_zero false s (le_antisymm hx0 h0)]
      · rfl
    · exact ite_eq_left_iff.mpr fun h ↦ (h (mem_hemisphereElem_true.mp hx).2).elim
  continuousOn_homotopy := by
    let S1 : Set (ℝ × Euc 3) := {p | 0 ≤ p.2 0}; let S2 : Set (ℝ × Euc 3) := {p | p.2 0 ≤ 0}
    have hce : ∀ b : Bool, Continuous (Function.uncurry (hemisphereTwistElem b)) := fun b ↦ by
      change Continuous (fun p : ℝ × Euc 3 ↦ hemisphereTwistElem b p.1 p.2)
      dsimp only [hemisphereTwistElem]; fun_prop
    have hc1 : ContinuousOn (Function.uncurry hemisphereTwist) S1 :=
      (hce true).continuousOn.congr fun p hp ↦
        ite_eq_left_iff.mpr fun h ↦ (h hp).elim
    have hc2 : ContinuousOn (Function.uncurry hemisphereTwist) S2 := by
      refine (hce false).continuousOn.congr fun p hp ↦ ?_
      dsimp [Function.uncurry, hemisphereTwist]; split_ifs with h0
      · rw [hemisphereTwistElem_of_coord_zero true p.1 (le_antisymm hp h0),
          hemisphereTwistElem_of_coord_zero false p.1 (le_antisymm hp h0)]
      · rfl
    have hunion : S1 ∪ S2 = Set.univ := by ext p; simp [S1, S2, le_total]
    have hcont : ContinuousOn (Function.uncurry hemisphereTwist) Set.univ := by
      rw [← hunion]
      exact hc1.union_of_isClosed hc2 (isClosed_le continuous_const (by fun_prop))
        (isClosed_le (by fun_prop) continuous_const)
    exact hcont.mono (subset_univ _)
  mapsTo_domain s _ x hx := by
    rw [mem_hemisphereOmega_iff] at hx ⊢
    dsimp [hemisphereTwist]; split_ifs <;> rwa [norm_hemisphereTwistElem]
  mapsTo_frontier s _ x hx := by
    rw [frontier_hemisphereOmega, Metric.mem_sphere, dist_zero_right] at hx ⊢
    dsimp [hemisphereTwist]; split_ifs <;> rwa [norm_hemisphereTwistElem]
  det_fderiv_pos b x _ := by rw [det_fderiv_hemisphereTwistElem]; exact one_pos
  id_at_zero x _ := by
    dsimp [hemisphereTwist, hemisphereTwistElem]
    split_ifs <;> exact euc3_ext (by simp) (by simp) (by simp)

/-- `hemisphereTwist 1` is not differentiable at the equatorial interface point `(0, 1, 0)`. -/
theorem hemisphereTwist_not_differentiableAt :
    ¬ DifferentiableAt ℝ (hemisphereTwist 1) (WithLp.toLp 2 ![0, 1, 0]) := by
  intro hdiff
  let γ : ℝ → Euc 3 := fun t ↦ WithLp.toLp 2 ![t, 1, 0]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    rw [differentiableAt_piLp]; intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [γ]
  let f : ℝ → ℝ := fun t ↦ (hemisphereTwist 1 (γ t)) 2
  have hf_diff : DifferentiableAt ℝ f (0 : ℝ) :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (hemisphereTwist 1 (γ 0)) 2).differentiableAt).comp
      (0 : ℝ) (hdiff.comp (0 : ℝ) (by simpa [γ] using hγ_diff))
  have hpos : HasDerivWithinAt f 1 (Set.Ici 0) 0 := by
    have hsin : HasDerivWithinAt Real.sin 1 (Set.Ici 0) 0 := by
      simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt
    refine hsin.congr (fun t ht ↦ ?_) (by simp [f, γ, hemisphereTwist, hemisphereTwistElem])
    have ht0 : 0 ≤ (γ t) 0 := by simpa [γ] using ht
    change (if 0 ≤ (γ t) 0 then hemisphereTwistElem true 1 (γ t)
      else hemisphereTwistElem false 1 (γ t)) 2 = Real.sin t
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim]; simp [hemisphereTwistElem, γ]
  have hneg : HasDerivWithinAt f 2 (Set.Iic 0) 0 := by
    have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) 2 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp (h₂ := Real.sin)
        (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    refine hsin2.hasDerivWithinAt.congr (fun t ht ↦ ?_)
      (by simp [f, γ, hemisphereTwist, hemisphereTwistElem])
    rcases eq_or_lt_of_le (show t ≤ 0 from ht) with rfl | ht_lt
    · simp [f, γ, hemisphereTwist, hemisphereTwistElem]
    · have hnot : ¬ (0 ≤ (γ t) 0) := by change ¬ (0 ≤ t); linarith
      change (if 0 ≤ (γ t) 0 then hemisphereTwistElem true 1 (γ t)
        else hemisphereTwistElem false 1 (γ t)) 2 = Real.sin (2 * t)
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; simp [hemisphereTwistElem, γ]
  have hd := hf_diff.hasDerivAt
  have h1 : deriv f 0 = 1 :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0) hd.hasDerivWithinAt hpos
  have h2 : deriv f 0 = 2 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv (Set.Iic 0) hd.hasDerivWithinAt hneg
  linarith

end Papers.arxiv_2609_18308
