module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.Prelims

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# OPCGM--Lipschitz Extragradient Method, Feasibility Trade-offs, and Counterexamples

This module formalizes Section 4 (`\label{sec:lipschitz}`) of
*Primal Methods for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs,
and Lower Bounds* (`arXiv:2609.32981`, compiled source `main_5.tex`).

## Main declarations

* `erratum_lem_qp_lip`, `erratum_lem_qp_lip_scaling`:
  explicit 2D counterexamples refuting the literal parametric QP Lipschitz bound
  (Lemma 4.1 `\label{lem:qp_lip}`) both across an active-set boundary jump and under constraint
  rescaling on a fixed active set.
* `lem_qp_lip_repaired`, `lem_qp_lip_repaired_of_isExactQP`:
  repaired matrix-free parametric QP Lipschitz bound for exact KKT solutions sharing an active
  multiplier support `S : Finset (Fin m)`.
* `algLipAvg`, `IsAlgLipRun`, `exists_isAlgLipRun`:
  averaged half-step output and trajectory predicate for Algorithm 2 (`\label{alg:lipschitz}`),
  with non-vacuity existence.
* `erratum_lip_halfstep_diff`, `thm_lip_opt_of_shared_support`:
  counterexample to the literal half-step norm-difference inequality (`main_5.tex` line 471)
  together with the repaired $\mathcal{O}(1/T)$ optimality gap bound (Theorem 4.3
  `\label{eq:lip_opt}`).
* `thm_lip_feas`, `thm_lip_feas_feasible`:
  unconditional feasibility bound (Theorem 4.3 `\label{eq:lip_feas}`) with exact constant
  $g^* = \frac{3 L_g V}{L} + \frac{\ell_g V^2}{4 L^2}$ (and sharper $\frac{L_g V}{L}$).
* `thm_feas_lb`, `unitDiskStrongLipWitness`, `unitDiskActiveBoundaryLipWitness`:
  unit-disk first-half-step infeasibility lower bound (Theorem 4.5 `\label{thm:feas_lb}`), plus
  non-degenerate 2D interior (`S = ∅`) and active-boundary (`S = {0}`, `lam > 0`, `vStar ≠ wStar`)
  benchmark witnesses jointly instantiating optimality and feasibility.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:lipschitz}`:

* Lemma 4.1 (`\label{lem:qp_lip}`): `erratum_lem_qp_lip`, `erratum_lem_qp_lip_scaling`,
  `lem_qp_lip_repaired`, `lem_qp_lip_repaired_of_isExactQP`.
* Algorithm 2 (`\label{alg:lipschitz}`): `algLipAvg`, `IsAlgLipRun`, `exists_isAlgLipRun`.
* Theorem 4.3 (`\label{thm:lipschitz}`, `\label{eq:lip_opt}`, `\label{eq:lip_feas}`):
  `erratum_lip_halfstep_diff`, `thm_lip_opt_of_shared_support`, `thm_lip_feas`,
  `thm_lip_feas_feasible`.
* Theorem 4.5 (`\label{thm:feas_lb}`): `thm_feas_lb`.

## Formalization Notes

* Lemma 4.1 (`\label{lem:qp_lip}`) asserts uniform Lipschitz continuity of the exact parametric QP
  solution $v^*(x)$ on $B(0, R)$ and claims $\|M(x)^{-1}\| \le 2/\sigma_0^2$. Both fail: $v^*(x)$
  jumps discontinuously across an active-set boundary (`erratum_lem_qp_lip`), and rescaling an
  active constraint increases $\sigma_0$ while shrinking $2/\sigma_0^2$ faster than
  $\|M(x)^{-1}\|$ (`erratum_lem_qp_lip_scaling`). Assuming shared active KKT multiplier support
  yields the matrix-free bound `lem_qp_lip_repaired`.
* In the proof of Theorem 4.3 (`\label{thm:lipschitz}`), the half-step optimality estimate at
  `main_5.tex` line 471 invokes Lemma 4.1 across an active-set jump (`erratum_lip_halfstep_diff`),
  repaired under shared active KKT support in `thm_lip_opt_of_shared_support`. For feasibility
  (`\label{eq:lip_feas}`), although lines 498–505 expand $g_i(y_{t+1})$ around $x_{t+1/2}$, the
  velocity constraint $w_t \in \widetilde{\mathcal{V}}_L(x_{t+1/2})$ directly yields
  $g_i(x_{t+1/2}) \le L_g V / L \le g^*$ for every $t < T$, proving `\label{eq:lip_feas}`
  unconditionally with the exact constant $g^* = \frac{3 L_g V}{L} + \frac{\ell_g V^2}{4 L^2}$ and
  $C_1 = 0$ (`thm_lip_feas`, `thm_lip_feas_feasible`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Helper Lemmas for Euclidean 2D Geometry and Finite Sums -/

section Helpers

private lemma norm_sq_toLp2 (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp2_le_of_sq_le {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖WithLp.toLp 2 ![a, b]‖ ≤ r := by
  have : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 ≤ r ^ 2 := by rw [norm_sq_toLp2]; exact hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

private lemma inner_toLp2_right (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪x, WithLp.toLp 2 ![a, b]⟫_ℝ = x 0 * a + x 1 * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

private lemma inner_toLp2_left (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![a, b], x⟫_ℝ = a * x 0 + b * x 1 := by
  rw [real_inner_comm, inner_toLp2_right]; ring

private lemma sum_abs_le_sqrt_mul_sqrt_sq {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ S, |u i| ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, u i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have : (∑ i ∈ S, |u i|) ^ 2 ≤ (Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, u i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)]; exact hcs
  nlinarith [Finset.sum_nonneg (s := S) (fun i _ ↦ abs_nonneg (u i)),
    mul_nonneg (Real.sqrt_nonneg (S.card : ℝ)) (Real.sqrt_nonneg (∑ i ∈ S, u i ^ 2))]

private lemma finset_sum_le_card_mul_norm {d m : ℕ} (S : Finset (Fin m)) (c : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : ∀ i ∈ S, ‖v i‖ ≤ B) :
    ‖∑ i ∈ S, c i • v i‖ ≤ (∑ i ∈ S, |c i|) * B := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB i hi) (abs_nonneg _)

private lemma l1_norm_le_of_singular_lower {d m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R sigma0 B : ℝ} (hlicq : AssumpLICQ g gradG R sigma0) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.closedBall 0 R) (S : Finset (Fin m)) (hact : ∀ i ∈ S, 0 ≤ g i z)
    (u : Fin m → ℝ) (hB : 0 ≤ B) (hnorm : ‖∑ i ∈ S, u i • gradG i z‖ ≤ B) :
    ∑ i ∈ S, |u i| ≤ Real.sqrt m * B / sigma0 := by
  have hsig_pos : 0 < sigma0 := hlicq.sigma0_pos
  have hsing := hlicq.singular_lower hz hact (fun i ↦ u i.1)
  rw [Finset.sum_coe_sort S (fun i ↦ u i ^ 2), Finset.sum_coe_sort S (fun i ↦ u i • gradG i z)]
    at hsing
  have hsq : (sigma0 * Real.sqrt (∑ i ∈ S, u i ^ 2)) ^ 2 ≤ B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hsing.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  have hl2 : Real.sqrt (∑ i ∈ S, u i ^ 2) ≤ B / sigma0 := (le_div_iff₀' hsig_pos).mpr
    (by nlinarith [mul_nonneg hsig_pos.le (Real.sqrt_nonneg (∑ i ∈ S, u i ^ 2))])
  have hScard : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m))
  have h1 := (sum_abs_le_sqrt_mul_sqrt_sq S u).trans
    (mul_le_mul hScard hl2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith [show Real.sqrt m * (B / sigma0) = Real.sqrt m * B / sigma0 by ring]

end Helpers

/-! ### Parametric QP Lipschitz Lemma: Errata and Matrix-Free Repair -/

section QPLipschitz

private lemma erratum_F_assump :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - WithLp.toLp 2 ![2, 0]
    AssumpF F 3 5 ∧ ∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖ := by
  intro F
  refine ⟨⟨by norm_num, fun u _ v _ ↦ by simp [F], continuous_id.sub continuous_const, ?_⟩,
    fun u v ↦ by simp [F]⟩
  intro x hx; simp only [Metric.mem_closedBall, dist_zero_right] at hx
  have := norm_toLp2_le_of_sq_le (by norm_num) (by norm_num : (2 : ℝ) ^ 2 + 0 ^ 2 ≤ 2 ^ 2)
  exact (norm_sub_le x _).trans (by linarith)

/-- Counterexample to active-set boundary Lipschitz continuity of the exact parametric QP:
on `smoothedBallG (d := 2)` (`D = 1`, `Lg = 1`, `lg = 1`, `σ₀ = 1 / √2`) with `F x = x - (2, 0)`
(`L = 1`, `LF = 5`, `α = 1`, `R = 3`, `V = 26`), the exact QP minimizer `v*(x)` is discontinuous
across the active-set boundary: at `x = (1, 0)` (`g₀(x) = 0`), `v*(x) = 0`, whereas for every
`ε ∈ (0, 1/8)` at `y = (1 - ε, 0)` (`g₀(y) < 0`), `v*(y) = (1 + ε, 0)`, so `1 < ‖v*(x) - v*(y)‖`
even as `‖x - y‖ = ε → 0`. -/
theorem erratum_lem_qp_lip :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - WithLp.toLp 2 ![2, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    AssumpF F 3 5 ∧ (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      AssumpG (smoothedBallG (d := 2)) smoothedBallGradG 1 1 1 ∧
      AssumpLICQ (smoothedBallG (d := 2)) smoothedBallGradG 3 (1 / Real.sqrt 2) ∧
      IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 x 0 ∧
      (∀ eps ∈ Set.Ioo (0 : ℝ) (1 / 8),
        let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - eps, 0]
        let vy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + eps, 0]
        y ∈ Metric.closedBall 0 3 ∧
        IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 y vy ∧
        ‖x - y‖ = eps ∧ 1 < ‖(0 : EuclideanSpace ℝ (Fin 2)) - vy‖) ∧
      ∀ L_QP delta : ℝ, 0 < delta → ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
        ∃ vx vy, IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 x vx ∧
          IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 y vy ∧
          ‖x - y‖ ≤ delta ∧ L_QP * ‖x - y‖ < ‖vx - vy‖ := by
  intro F x
  have hF_all := erratum_F_assump
  have hFx_exact : IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 x 0 := by
    have hnx : ‖x‖ ^ 2 = 1 := by dsimp only [x]; rw [norm_sq_toLp2]; norm_num
    refine ⟨⟨fun i _ ↦ by
        fin_cases i; simp [smoothedBallG_apply, smoothedBallGradG_apply, hnx]; norm_num,
      by simp⟩, fun w hw ↦ ?_⟩
    have hg0 : smoothedBallG 0 x = 0 := by simp only [smoothedBallG_apply, hnx]; norm_num
    have hgrad : smoothedBallGradG 0 x = (1 / Real.sqrt 2) • x := by
      simp only [smoothedBallGradG_apply, hnx]; norm_num [one_div]
    have hw0 := hw.1 0 (by simp only [smoothedBallG_apply, sub_nonneg, hnx]; norm_num)
    rw [hg0, mul_zero, zero_add, hgrad, real_inner_smul_left, real_inner_comm] at hw0
    have hw0' : w 0 ≤ 0 := by
      simpa [x, inner_toLp2_right] using
        nonpos_of_mul_nonpos_right hw0 (by positivity : 0 < 1 / Real.sqrt 2)
    have hFx : (0 : EuclideanSpace ℝ (Fin 2)) + F x = WithLp.toLp 2 ![-1, 0] := by
      ext i; fin_cases i <;> simp [F, x]; norm_num
    have hwF : w + F x = WithLp.toLp 2 ![w 0 - 1, w 1] := by
      ext i; fin_cases i <;> simp [F, x]; ring
    rw [hFx, hwF, norm_sq_toLp2, norm_sq_toLp2]; nlinarith [sq_nonneg (w 1)]
  have hbranch : ∀ eps ∈ Set.Ioo (0 : ℝ) (1 / 8),
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - eps, 0]
      let vy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + eps, 0]
      y ∈ Metric.closedBall 0 3 ∧
      IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 y vy ∧
      ‖x - y‖ = eps ∧ 1 < ‖(0 : EuclideanSpace ℝ (Fin 2)) - vy‖ := by
    intro eps heps y vy
    have hy_sq : ‖y‖ ^ 2 = (1 - eps) ^ 2 := by dsimp only [y]; rw [norm_sq_toLp2]; ring
    have hy_neg : smoothedBallG 0 y < 0 := by
      simp only [smoothedBallG_apply, sub_neg, hy_sq]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [heps.1, heps.2])
    have hy_ball : y ∈ Metric.closedBall 0 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_toLp2_le_of_sq_le (by norm_num) (by nlinarith [heps.1, heps.2])
    refine ⟨hy_ball,
      ⟨⟨fun i hi ↦ by fin_cases i; exact absurd hi (not_le.mpr hy_neg),
        norm_toLp2_le_of_sq_le (by norm_num) (by nlinarith [heps.1, heps.2])⟩, fun w _ ↦ by
        rw [show vy + F y = 0 by ext i; fin_cases i <;> simp [vy, F, y]; ring,
          norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩, ?_, ?_⟩
    · have : x - y = WithLp.toLp 2 ![eps, 0] := by ext i; fin_cases i <;> simp [x, y]
      have : ‖x - y‖ ^ 2 = eps ^ 2 := by rw [this, norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (x - y), heps.1]
    · have : ‖(0 : EuclideanSpace ℝ (Fin 2)) - vy‖ ^ 2 = (1 + eps) ^ 2 := by
        rw [zero_sub, norm_neg]; simpa [vy] using norm_sq_toLp2 (1 + eps) 0
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - vy), heps.1]
  refine ⟨hF_all.1, hF_all.2, smoothedBall_assumpG, smoothedBall_assumpLICQ 3,
    hFx_exact, hbranch, fun L_QP delta hdelta ↦ ?_⟩
  let eps := min (delta / 2) (min (1 / 16) (1 / (2 * (max L_QP 0 + 1))))
  have heps_pos : 0 < eps := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨hy_ball, hvy_exact, hxy_norm, _⟩ := hbranch eps
    ⟨heps_pos, (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))⟩
  refine ⟨WithLp.toLp 2 ![1 - eps, 0], hy_ball, 0, WithLp.toLp 2 ![1 + eps, 0],
    hFx_exact, hvy_exact, by rw [hxy_norm]; exact (min_le_left _ _).trans (by linarith), ?_⟩
  rw [hxy_norm]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left L_QP 0) heps_pos.le
  have h3 : max L_QP 0 * eps ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (min_le_right _ _)) (le_max_right _ _)).trans ((mul_le_mul_of_nonneg_right
      (by linarith : max L_QP 0 ≤ max L_QP 0 + 1) (by positivity)).trans
        (by field_simp [(by positivity : max L_QP 0 + 1 ≠ 0)]; rfl))
  linarith

/-- Counterexample to $2/\sigma_0^2$ scaling on a fixed active set:
rescaling `smoothedBallG (d := 2)` by `100` (`Lg = 100`, `lg = 100`, `σ₀ = 100 / √2`) with
`F = 0`, `L = 0`, `LF = 0`, `α = 1`, `R = 2`, `V = 4` satisfies `AssumpF`, `AssumpG`, and
`AssumpLICQ`. At `x = (1, 0)` and `y = (2, 0)`, both constraints are active (`g₀ ≥ 0`) with
`‖x - y‖ = 1 ≤ δ = σ₀² / (4 lg)`, yet `‖v*(x) - v*(y)‖ > 1 / 2 > L_QP * ‖x - y‖` for
`L_QP = (2 / σ₀²)(L + α Lg) + (4 lg / σ₀⁴)(LF + α G_max + ‖F 0‖ + L R)`. -/
theorem erratum_lem_qp_lip_scaling :
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ 100 * smoothedBallG i z
    let gradG : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i z ↦ (100 : ℝ) • smoothedBallGradG i z
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let sigma0 : ℝ := 100 / Real.sqrt 2
    let Gmax : ℝ := 100 * (Real.sqrt 5 - Real.sqrt 2)
    let L_QP : ℝ := (2 / sigma0 ^ 2) * (0 + 1 * 100) +
      (4 * 100 / sigma0 ^ 4) * (0 + 1 * Gmax + ‖F 0‖ + 0 * 2)
    AssumpF F 2 0 ∧ AssumpG g gradG 1 100 100 ∧ AssumpLICQ g gradG 2 sigma0 ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, |g 0 z| ≤ Gmax) ∧
      0 ≤ g 0 x ∧ 0 ≤ g 0 y ∧ ‖x - y‖ ≤ sigma0 ^ 2 / (4 * 100) ∧
      ∃ vx vy, IsExactQP F g gradG 1 4 x vx ∧ IsExactQP F g gradG 1 4 y vy ∧
        L_QP * ‖x - y‖ < ‖vx - vy‖ := by
  intro g gradG F x y sigma0 Gmax L_QP
  have hsbG := smoothedBall_assumpG (d := 2); have hsbL := smoothedBall_assumpLICQ (d := 2) 2
  have hfeas_eq : feasibleSet g = feasibleSet (smoothedBallG (d := 2)) := by
    ext z; simp only [mem_feasibleSet_iff, g, Fin.forall_fin_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hg_assump : AssumpG g gradG 1 100 100 := by
    refine ⟨one_pos, by norm_num, by norm_num, fun i ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        have := (hsbG.convex i).2 (mem_univ u) (mem_univ v) ha hb hab
        simp only [smul_eq_mul] at this ⊢; dsimp only [g]; linarith⟩,
      fun i ↦ ⟨by norm_num, fun z ↦ by
        rw [show g i = fun w ↦ (100 : ℝ) • smoothedBallG i w from rfl]
        exact (((hsbG.smooth i).hasFDerivAt z).const_smul (100 : ℝ)).congr_fderiv
          (by ext w; simp [gradG]), fun u v ↦ by
        rw [show gradG i u - gradG i v = (100 : ℝ) • (smoothedBallGradG i u - smoothedBallGradG i v)
          by simp only [gradG, smul_sub], norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := (hsbG.smooth i).lipschitz u v; rw [one_mul] at this; linarith⟩, fun i u v ↦ by
        simp only [g, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
        have := hsbG.lipschitz i u v; rw [one_mul] at this; linarith,
      by rw [hfeas_eq]; exact hsbG.nonempty, by rw [hfeas_eq]; exact hsbG.subset_closedBall, ?_⟩
    obtain ⟨iStar, l0, hl0, U, hU, _, hsc⟩ := hsbG.2.2.2.2.2.2.2.2
    exact ⟨iStar, 100 * l0, by positivity, U, hU, by rwa [hfeas_eq],
      ⟨hsc.1, fun u hu v hv a b ha hb hab ↦ by
        have := hsc.2 hu hv ha hb hab; simp only [g, smul_eq_mul] at this ⊢; nlinarith⟩⟩
  have hlicq : AssumpLICQ g gradG 2 sigma0 := ⟨by positivity, fun z hz I hI u ↦ by
    have hsing := hsbL.singular_lower hz
      (fun i hi ↦ by have := hI i hi; dsimp only [g] at this; linarith) u
    have hsum_eq : (∑ i : {i // i ∈ I}, u i • gradG i.1 z) =
        (100 : ℝ) • ∑ i : {i // i ∈ I}, u i • smoothedBallGradG i.1 z := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [gradG, smul_smul]; congr 1; ring
    have hs0 : sigma0 ^ 2 = (100 : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ 2 := by dsimp only [sigma0]; ring
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hs0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsing (by positivity)⟩
  have hGmax : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, |g 0 z| ≤ Gmax := by
    intro z hz; simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hlo : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by simp [Real.le_sqrt_of_sq_le, sq_nonneg ‖z‖]
    have hsq : 1 + ‖z‖ ^ 2 ≤ 5 := by nlinarith [norm_nonneg z]
    have hhi : Real.sqrt (1 + ‖z‖ ^ 2) ≤ Real.sqrt 5 := Real.sqrt_le_sqrt hsq
    have hlow : -(Real.sqrt 5 - Real.sqrt 2) ≤ Real.sqrt (1 + ‖z‖ ^ 2) - Real.sqrt 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); nlinarith
    have habs : |smoothedBallG 0 z| ≤ Real.sqrt 5 - Real.sqrt 2 := abs_le.mpr
      ⟨by simpa [smoothedBallG_apply] using hlow,
        by simpa [smoothedBallG_apply] using sub_le_sub_right hhi (Real.sqrt 2)⟩
    simpa [g, Gmax, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] using
      mul_le_mul_of_nonneg_left habs (by norm_num : (0 : ℝ) ≤ 100)
  have hgx : g 0 x = 0 := by
    have : ‖x‖ ^ 2 = 1 := by dsimp only [x]; rw [norm_sq_toLp2]; norm_num
    simp [g, smoothedBallG_apply, this]; norm_num
  have hgy : g 0 y = Gmax := by
    have : ‖y‖ ^ 2 = 4 := by dsimp only [y]; rw [norm_sq_toLp2]; norm_num
    simp [g, Gmax, smoothedBallG_apply, this, show (1 : ℝ) + 4 = 5 by norm_num]
  have hxy_dist : ‖x - y‖ = 1 := by
    have : x - y = WithLp.toLp 2 ![-1, 0] := by ext i; fin_cases i <;> simp [x, y]; norm_num
    have : ‖x - y‖ ^ 2 = 1 := by rw [this, norm_sq_toLp2]; norm_num
    nlinarith [norm_nonneg (x - y)]
  have hsig_sq : sigma0 ^ 2 = 5000 := by
    dsimp only [sigma0]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let c : ℝ := -(Real.sqrt 5 - Real.sqrt 2) * Real.sqrt 5 / 2
  let vy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
  have hc_neg : c < 0 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 5)
    have h5p : 0 < Real.sqrt 5 := by positivity
    dsimp only [c]; nlinarith
  have hc_gt : c > -1 := by
    have : 11 / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : 7 / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [c]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hvy_exact : IsExactQP F g gradG 1 4 y vy := by
    have hny : ‖y‖ ^ 2 = 4 := by dsimp only [y]; rw [norm_sq_toLp2]; norm_num
    have hgrad_y : gradG 0 y = WithLp.toLp 2 ![200 / Real.sqrt 5, 0] := by
      ext i; fin_cases i <;> simp [gradG, smoothedBallGradG_apply, y, hny,
        show (1 : ℝ) + 4 = 5 by norm_num]; ring
    have hcon_eq : 1 * g 0 y + ⟪gradG 0 y, vy⟫_ℝ = 0 := by
      rw [hgy, hgrad_y, inner_toLp2_left]; dsimp only [Gmax, c, vy]
      have h5ne : Real.sqrt 5 ≠ 0 := by positivity
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h5ne]; ring
    refine ⟨⟨fun i _ ↦ by fin_cases i; exact hcon_eq.le,
      norm_toLp2_le_of_sq_le (by norm_num) (by nlinarith)⟩, fun w hw ↦ ?_⟩
    have : 0 ≤ Gmax := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num)))
    have hw_con := hw.1 0 (by linarith [hgy.symm]); rw [hgy, hgrad_y, inner_toLp2_left] at hw_con
    have : w 0 ≤ c := by
      have : (200 / Real.sqrt 5) * c = -Gmax := by
        dsimp only [Gmax, c]; field_simp [(by positivity : Real.sqrt 5 ≠ 0)]; ring
      exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 200 / Real.sqrt 5)
    have hvy_sq : ‖vy + F y‖ ^ 2 = c ^ 2 := by simp only [F, add_zero, vy]; rw [norm_sq_toLp2]; ring
    have hwy : w + F y = WithLp.toLp 2 ![w 0, w 1] := by ext i; fin_cases i <;> simp [F]
    rw [hvy_sq, show ‖w + F y‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 by rw [hwy, norm_sq_toLp2]]
    nlinarith [sq_nonneg (w 1)]
  have hvy_diff_gt : (1 / 2 : ℝ) < ‖(0 : EuclideanSpace ℝ (Fin 2)) - vy‖ := by
    have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - vy‖ ^ 2 = c ^ 2 := by
      rw [zero_sub, norm_neg]; dsimp only [vy]; rw [norm_sq_toLp2]; ring
    have := mul_lt_mul'' (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt 5 < 5 / 2)
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt 2 < 3 / 2)
      (by positivity) (by positivity)
    have : c < -1 / 2 := by dsimp only [c]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsq]; nlinarith
  have hLQP_lt : L_QP < 1 / 2 := by
    have : Real.sqrt 5 < 2.3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : 1.4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : Gmax < 100 := by dsimp only [Gmax]; linarith
    have hsig4 : sigma0 ^ 4 = 25000000 := by
      rw [show sigma0 ^ 4 = (sigma0 ^ 2) ^ 2 by ring, hsig_sq]; norm_num
    have : L_QP = 2 / 5000 * 100 + 400 / 25000000 * Gmax := by
      dsimp only [L_QP]; rw [hsig_sq, hsig4, show F 0 = 0 from rfl, norm_zero]; ring
    linarith
  have hgy_nn : 0 ≤ g 0 y := by
    rw [hgy]; exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num)))
  refine ⟨⟨by norm_num, fun _ _ _ _ ↦ by simp [F], continuous_const, fun _ _ ↦ by simp [F]⟩,
    hg_assump, hlicq, hGmax, hgx.ge, hgy_nn, by rw [hxy_dist, hsig_sq]; norm_num,
    0, vy, ⟨⟨fun i _ ↦ by fin_cases i; simp [hgx], by simp⟩, fun w _ ↦ by simp [F]⟩, hvy_exact,
    by rw [hxy_dist, mul_one]; exact hLQP_lt.trans hvy_diff_gt⟩

private lemma sq_le_quad_imp_le {r d A B : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : r ^ 2 ≤ (A + B) * d * r + A * B * d ^ 2) :
    r ≤ (3 / 2) * (A + B) * d := by
  by_contra hlt; rw [not_le] at hlt
  rcases (mul_nonneg (add_nonneg hA hB) hd).eq_or_lt with h0 | hpos
  · have h1 : (A + B) * d = 0 := h0.symm
    have hAd0 : A * d = 0 := by linarith [mul_nonneg hA hd, mul_nonneg hB hd]
    have hBd0 : B * d = 0 := by linarith [mul_nonneg hA hd, mul_nonneg hB hd]
    have h2 : A * B * d ^ 2 = 0 := by
      rw [show A * B * d ^ 2 = (A * d) * (B * d) by ring, hAd0, hBd0, mul_zero]
    rw [h1, zero_mul, h2, add_zero] at h; linarith [sq_pos_of_pos (by linarith : 0 < r)]
  · have hprod := mul_lt_mul'' (by linarith : (3 / 2 : ℝ) * ((A + B) * d) < r)
      (by linarith : (1 / 2 : ℝ) * ((A + B) * d) < r - (A + B) * d) (by positivity) (by positivity)
    have : (3 / 4 : ℝ) * ((A + B) * d) ^ 2 < r ^ 2 - (A + B) * d * r := by
      linarith [show r * (r - (A + B) * d) = r ^ 2 - (A + B) * d * r by ring,
        show ((3 / 2 : ℝ) * ((A + B) * d)) * ((1 / 2 : ℝ) * ((A + B) * d)) =
          (3 / 4 : ℝ) * ((A + B) * d) ^ 2 by ring]
    have : A * B * d ^ 2 ≤ (1 / 4 : ℝ) * ((A + B) * d) ^ 2 := by nlinarith [sq_nonneg ((A - B) * d)]
    have : 0 < ((A + B) * d) ^ 2 := sq_pos_of_pos hpos; linarith

/-- Repaired matrix-free parametric QP Lipschitz bound: under `AssumpF`, `AssumpG`, `AssumpLICQ`,
and `L`-Lipschitzness of `F`, any two exact KKT solutions `(v_x, lam_x)` and `(v_y, lam_y)` at
`x, y ∈ Metric.closedBall 0 R` sharing active KKT multiplier support `S : Finset (Fin m)` satisfy
`‖v_x - v_y‖ ≤ (3 / 2) * (A + B) * ‖x - y‖` with explicit matrix-free constants `A` and `B`. -/
theorem lem_qp_lip_repaired {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg sigma0 L alpha : ℝ}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hlicq : AssumpLICQ g gradG R sigma0)
    (hLipF : ∀ u v, ‖F u - F v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (halpha : 0 < alpha)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R)
    {v_x v_y : EuclideanSpace ℝ (Fin d)} {lam_x lam_y : Fin m → ℝ}
    (S : Finset (Fin m))
    (hlam_supp : ∀ i ∉ S, lam_x i = 0 ∧ lam_y i = 0)
    (hact : ∀ i ∈ S, 0 ≤ g i x ∧ 0 ≤ g i y ∧
      alpha * g i x + ⟪gradG i x, v_x⟫_ℝ = 0 ∧
      alpha * g i y + ⟪gradG i y, v_y⟫_ℝ = 0)
    (hstat_x : v_x + F x + ∑ i, lam_x i • gradG i x = 0)
    (hstat_y : v_y + F y + ∑ i, lam_y i • gradG i y = 0)
    (hvy_norm : ‖v_y‖ ≤ 2 * alpha * R + 2 * LF)
    (hvyF_norm : ‖v_y + F y‖ ≤ 2 * alpha * R + LF) :
    let A : ℝ := L + Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0
    let B : ℝ := Real.sqrt m * (lg * (2 * alpha * R + 2 * LF) + alpha * Lg) / sigma0
    ‖v_x - v_y‖ ≤ (3 / 2) * (A + B) * ‖x - y‖ := by
  intro A B
  let r : ℝ := ‖v_x - v_y‖
  let dxy : ℝ := ‖x - y‖
  have hsig_pos : 0 < sigma0 := hlicq.sigma0_pos
  have hR_nn : 0 ≤ R :=
    (norm_nonneg x).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  have hLF_nn := hF.nonneg
  have hLg_nn := hg.Lg_nonneg
  have hlg_nn := hg.lg_nonneg
  have hsum_x : ∑ i : Fin m, lam_x i • gradG i x = ∑ i ∈ S, lam_x i • gradG i x :=
    (Finset.sum_subset S.subset_univ fun i _ hi ↦ by rw [(hlam_supp i hi).1, zero_smul]).symm
  have hsum_y : ∑ i : Fin m, lam_y i • gradG i y = ∑ i ∈ S, lam_y i • gradG i y :=
    (Finset.sum_subset S.subset_univ fun i _ hi ↦ by rw [(hlam_supp i hi).2, zero_smul]).symm
  have hlamy_l1 : ∑ i ∈ S, |lam_y i| ≤ Real.sqrt m * (2 * alpha * R + LF) / sigma0 :=
    l1_norm_le_of_singular_lower hlicq hy S (fun i hi ↦ (hact i hi).2.1) lam_y (by positivity)
      (by rw [show ∑ i ∈ S, lam_y i • gradG i y = -(v_y + F y) by
        rw [← hsum_y]; exact eq_neg_of_add_eq_zero_right hstat_y, norm_neg]; exact hvyF_norm)
  have hgrad_diff_y : ‖∑ i ∈ S, lam_y i • (gradG i x - gradG i y)‖ ≤
      (Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0) * dxy := by
    have := finset_sum_le_card_mul_norm S lam_y (fun i ↦ gradG i x - gradG i y)
      (fun i _ ↦ (hg.smooth i).lipschitz x y)
    have := mul_le_mul_of_nonneg_right hlamy_l1 (mul_nonneg hlg_nn (norm_nonneg (x - y)))
    linarith [show (Real.sqrt m * (2 * alpha * R + LF) / sigma0) * (lg * dxy) =
      (Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0) * dxy by ring]
  have hstat_diff : (v_x - v_y) + (F x - F y) + ∑ i ∈ S, (lam_x i - lam_y i) • gradG i x +
      ∑ i ∈ S, lam_y i • (gradG i x - gradG i y) = 0 := by
    rw [hsum_x] at hstat_x; rw [hsum_y] at hstat_y
    have hsub := congr_arg₂ (· - ·) hstat_x hstat_y; simp only [sub_zero] at hsub
    have hsplit : ∑ i ∈ S, lam_x i • gradG i x - ∑ i ∈ S, lam_y i • gradG i y =
        ∑ i ∈ S, (lam_x i - lam_y i) • gradG i x + ∑ i ∈ S, lam_y i • (gradG i x - gradG i y) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, smul_sub]; abel
    have hsub' : (v_x - v_y) + (F x - F y) +
        (∑ i ∈ S, lam_x i • gradG i x - ∑ i ∈ S, lam_y i • gradG i y) = 0 := by rw [← hsub]; abel
    rw [hsplit] at hsub'; rw [← hsub']; abel
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hsum_lamdiff_norm : ‖∑ i ∈ S, (lam_x i - lam_y i) • gradG i x‖ ≤ r + A * dxy := by
    have hadd0 : ((v_x - v_y) + (F x - F y) + ∑ i ∈ S, lam_y i • (gradG i x - gradG i y)) +
        ∑ i ∈ S, (lam_x i - lam_y i) • gradG i x = 0 := by rw [← hstat_diff]; abel
    rw [eq_neg_of_add_eq_zero_right hadd0, norm_neg]
    have := norm_add_le ((v_x - v_y) + (F x - F y)) (∑ i ∈ S, lam_y i • (gradG i x - gradG i y))
    have : ‖(v_x - v_y) + (F x - F y)‖ ≤ r + ‖F x - F y‖ := norm_add_le _ _
    have := hLipF x y
    linarith [show r + A * dxy =
      r + L * dxy + (Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0) * dxy by
      dsimp only [A]; ring]
  have hlamdiff_l1 : ∑ i ∈ S, |lam_x i - lam_y i| ≤ Real.sqrt m * (r + A * dxy) / sigma0 :=
    l1_norm_le_of_singular_lower hlicq hx S (fun i hi ↦ (hact i hi).1)
      (fun i ↦ lam_x i - lam_y i) (by positivity) hsum_lamdiff_norm
  have hgrad_x_pair : ∀ i ∈ S, |⟪gradG i x, v_x - v_y⟫_ℝ| ≤
      (lg * (2 * alpha * R + 2 * LF) + alpha * Lg) * dxy := fun i hi ↦ by
    obtain ⟨-, -, hcx, hcy⟩ := hact i hi
    have hsplit : ⟪gradG i x, v_x - v_y⟫_ℝ =
        alpha * (g i y - g i x) - ⟪gradG i x - gradG i y, v_y⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left]; linarith
    have : |alpha * (g i y - g i x)| ≤ alpha * Lg * dxy := by
      rw [abs_mul, abs_of_pos halpha, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [dxy, norm_sub_rev] using hg.lipschitz i y x)
        halpha.le
    have : |⟪gradG i x - gradG i y, v_y⟫_ℝ| ≤ lg * dxy * (2 * alpha * R + 2 * LF) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hg.smooth i).lipschitz x y) hvy_norm
        (norm_nonneg _) (mul_nonneg hlg_nn (norm_nonneg _)))
    rw [hsplit]; linarith [abs_sub (alpha * (g i y - g i x)) ⟪gradG i x - gradG i y, v_y⟫_ℝ]
  have hpair_eq : v_x - v_y = -(F x - F y) - ∑ i ∈ S, (lam_x i - lam_y i) • gradG i x -
      ∑ i ∈ S, lam_y i • (gradG i x - gradG i y) := by
    have hadd0 : ((F x - F y) + ∑ i ∈ S, (lam_x i - lam_y i) • gradG i x +
        ∑ i ∈ S, lam_y i • (gradG i x - gradG i y)) + (v_x - v_y) = 0 := by rw [← hstat_diff]; abel
    rw [eq_neg_of_add_eq_zero_right hadd0]; abel
  have hr_sq_le : r ^ 2 ≤ (A + B) * dxy * r + A * B * dxy ^ 2 := by
    have hF_pair : -⟪F x - F y, v_x - v_y⟫_ℝ ≤ L * dxy * r :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hLipF x y) (norm_nonneg _)))
    have hlamy_pair : -⟪∑ i ∈ S, lam_y i • (gradG i x - gradG i y), v_x - v_y⟫_ℝ ≤
        (Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0) * dxy * r := by
      have := (neg_le_abs _).trans (abs_real_inner_le_norm
        (∑ i ∈ S, lam_y i • (gradG i x - gradG i y)) (v_x - v_y))
      linarith [mul_le_mul_of_nonneg_right hgrad_diff_y (norm_nonneg (v_x - v_y))]
    have hlamdiff_pair : -⟪∑ i ∈ S, (lam_x i - lam_y i) • gradG i x, v_x - v_y⟫_ℝ ≤
        B * dxy * (r + A * dxy) := by
      calc -⟪∑ i ∈ S, (lam_x i - lam_y i) • gradG i x, v_x - v_y⟫_ℝ
          = ∑ i ∈ S, -((lam_x i - lam_y i) * ⟪gradG i x, v_x - v_y⟫_ℝ) := by
            rw [sum_inner, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
        _ ≤ ∑ i ∈ S, |lam_x i - lam_y i| * |⟪gradG i x, v_x - v_y⟫_ℝ| :=
            Finset.sum_le_sum fun i _ ↦ by rw [← abs_mul]; exact neg_le_abs _
        _ ≤ ∑ i ∈ S, |lam_x i - lam_y i| *
              ((lg * (2 * alpha * R + 2 * LF) + alpha * Lg) * dxy) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hgrad_x_pair i hi) (abs_nonneg _)
        _ = (∑ i ∈ S, |lam_x i - lam_y i|) *
              ((lg * (2 * alpha * R + 2 * LF) + alpha * Lg) * dxy) := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.sqrt m * (r + A * dxy) / sigma0) *
              ((lg * (2 * alpha * R + 2 * LF) + alpha * Lg) * dxy) :=
            mul_le_mul_of_nonneg_right hlamdiff_l1 (by positivity)
        _ = B * dxy * (r + A * dxy) := by dsimp only [B]; ring
    have hinner_id : r ^ 2 = -⟪F x - F y, v_x - v_y⟫_ℝ - ⟪∑ i ∈ S, (lam_x i - lam_y i) • gradG i x,
        v_x - v_y⟫_ℝ - ⟪∑ i ∈ S, lam_y i • (gradG i x - gradG i y), v_x - v_y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hpair_eq, inner_sub_left, inner_sub_left, inner_neg_left]
    linarith only [hinner_id, hF_pair, hlamy_pair, hlamdiff_pair, show A * dxy * r = L * dxy * r +
      (Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0) * dxy * r by dsimp only [A]; ring,
      show B * dxy * (r + A * dxy) = B * dxy * r + A * B * dxy ^ 2 by ring]
  exact sq_le_quad_imp_le (norm_nonneg _) hA_nn hB_nn hr_sq_le

/-- Convenience corollary of `lem_qp_lip_repaired` taking `IsExactQP` hypotheses directly and
automatically discharging the exact primal norm bounds via `exactQP_kkt_properties`. -/
theorem lem_qp_lip_repaired_of_isExactQP {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg sigma0 L alpha : ℝ}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg) (hlicq : AssumpLICQ g gradG R sigma0)
    (hLipF : ∀ u v, ‖F u - F v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (halpha : 0 < alpha)
    (hDR : D ≤ R) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R)
    {v_x v_y : EuclideanSpace ℝ (Fin d)}
    (hvx : IsExactQP F g gradG alpha (4 * LF + 2 * alpha * R) x v_x)
    (hvy : IsExactQP F g gradG alpha (4 * LF + 2 * alpha * R) y v_y)
    (hshared : ∃ (S : Finset (Fin m)) (lam_x lam_y : Fin m → ℝ),
      (∀ i, 0 ≤ lam_x i ∧ 0 ≤ lam_y i) ∧ (∀ i ∉ S, lam_x i = 0 ∧ lam_y i = 0) ∧
      (∀ i ∈ S, 0 ≤ g i x ∧ 0 ≤ g i y ∧
        alpha * g i x + ⟪gradG i x, v_x⟫_ℝ = 0 ∧ alpha * g i y + ⟪gradG i y, v_y⟫_ℝ = 0) ∧
      v_x + F x + ∑ i, lam_x i • gradG i x = 0 ∧
      v_y + F y + ∑ i, lam_y i • gradG i y = 0) :
    let A : ℝ := L + Real.sqrt m * lg * (2 * alpha * R + LF) / sigma0
    let B : ℝ := Real.sqrt m * (lg * (2 * alpha * R + 2 * LF) + alpha * Lg) / sigma0
    ‖v_x - v_y‖ ≤ (3 / 2) * (A + B) * ‖x - y‖ := by
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  have hdx : ‖zStar - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
    linarith [(hg.norm_le_D hzStar).trans hDR, mem_closedBall_zero_iff.mp hx])
  have hdy : ‖zStar - y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
    linarith [(hg.norm_le_D hzStar).trans hDR, mem_closedBall_zero_iff.mp hy])
  have hV : 2 * alpha * R + 2 * LF ≤ 4 * LF + 2 * alpha * R := by linarith [hF.nonneg]
  have hkx := exactQP_kkt_properties hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt x)
    halpha.le (hF.norm_le hx) hV hzStar hdx hvx
  have hky := exactQP_kkt_properties hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt y)
    halpha.le (hF.norm_le hy) hV hzStar hdy hvy
  obtain ⟨S, lam_x, lam_y, -, hsupp, hact, hsx, hsy⟩ := hshared
  have hb1 := lem_qp_lip_repaired hF hg hlicq hLipF hL halpha hx hy S hsupp hact hsx hsy
    hky.2.1 hky.1
  have hb2 := lem_qp_lip_repaired hF hg hlicq hLipF hL halpha hy hx S
    (fun i hi ↦ ⟨(hsupp i hi).2, (hsupp i hi).1⟩)
    (fun i hi ↦ ⟨(hact i hi).2.1, (hact i hi).1, (hact i hi).2.2.2, (hact i hi).2.2.1⟩)
    hsy hsx hkx.2.1 hkx.1
  rw [norm_sub_rev v_y v_x, norm_sub_rev y x] at hb2
  exact le_min hb1 hb2 |>.trans (min_le_left _ _)

end QPLipschitz

/-! ### Algorithm 2: OPCGM--Lipschitz -/

section Algorithm2

variable {d m : ℕ}

/-- Averaged half-step output $\bar{x}_T = \frac{1}{T} \sum_{t=0}^{T-1} x_{t+1/2}$ of the primal
extragradient method. -/
def algLipAvg (T : ℕ) (xHalf : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, xHalf t

/-- Definitional unfolding of `algLipAvg`. -/
theorem algLipAvg_def (T : ℕ) (xHalf : ℕ → EuclideanSpace ℝ (Fin d)) :
    algLipAvg T xHalf = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, xHalf t := rfl

/-- Trajectory predicate for the primal extragradient method: feasible initialization
`x 0 ∈ feasibleSet g`, approximate QP solves at `x t` and `xHalf t` with tolerance
`LF ^ 2 / T ^ 2`, unprojected half-step `xHalf t = x t + eta • v t`, unprojected full step
`y (t + 1) = x t + eta • w t`, and safeguard projection `projClosedBall 0 R (y (t + 1))`. -/
def IsAlgLipRun (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R LF V alpha eta : ℝ) (T : ℕ) (x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 ∈ feasibleSet g ∧
    (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
    (∀ t < T, xHalf t = x t + eta • v t) ∧
    (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (xHalf t) (w t)) ∧
    (∀ t < T, y (t + 1) = x t + eta • w t) ∧
    (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)))

/-- Definitional unfolding of `IsAlgLipRun`. -/
theorem isAlgLipRun_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R LF V alpha eta : ℝ) (T : ℕ) (x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAlgLipRun F g gradG R LF V alpha eta T x xHalf y v w =
      (x 0 ∈ feasibleSet g ∧
        (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
        (∀ t < T, xHalf t = x t + eta • v t) ∧
        (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (xHalf t) (w t)) ∧
        (∀ t < T, y (t + 1) = x t + eta • w t) ∧
        (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)))) := rfl

/-- Characterization of `IsAlgLipRun`. -/
@[simp, grind =]
theorem isAlgLipRun_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF V alpha eta : ℝ} {T : ℕ} {x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsAlgLipRun F g gradG R LF V alpha eta T x xHalf y v w ↔
      x 0 ∈ feasibleSet g ∧
        (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
        (∀ t < T, xHalf t = x t + eta • v t) ∧
        (∀ t < T, IsApproxQP F g gradG alpha V (LF ^ 2 / (T : ℝ) ^ 2) (xHalf t) (w t)) ∧
        (∀ t < T, y (t + 1) = x t + eta • w t) ∧
        (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1))) := Iff.rfl

/-- Non-vacuity of `IsAlgLipRun`: under `AssumpG` with `2 * D ≤ R`, `0 ≤ LF`, `0 ≤ alpha`,
`0 ≤ eta`, `alpha * eta ≤ 1 / 4`, and `4 * LF + 2 * alpha * R ≤ V`, an exact-QP trajectory
satisfying `IsAlgLipRun` exists for every `T : ℕ`. -/
theorem exists_isAlgLipRun (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg R LF V alpha eta : ℝ} (hg : AssumpG g gradG D Lg lg) (h2DR : 2 * D ≤ R)
    (hLF : 0 ≤ LF) (halpha : 0 ≤ alpha) (heta : 0 ≤ eta) (haeta : alpha * eta ≤ 1 / 4)
    (hV : 4 * LF + 2 * alpha * R ≤ V) (T : ℕ) :
    ∃ x xHalf y v w, IsAlgLipRun F g gradG R LF V alpha eta T x xHalf y v w := by
  classical
  obtain ⟨x0, hx0⟩ := hg.nonempty
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hV_nn : 0 ≤ V := by linarith [(by positivity : 0 ≤ 4 * LF + 2 * alpha * R)]
  have hv_ex : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∃ vel, IsExactQP F g gradG alpha V u vel := fun u hu ↦ exists_isExactQP_of_nonempty (by
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hdist : ‖x0 - u‖ ≤ 2 * R := (norm_sub_le x0 u).trans (by linarith [hg.norm_le_D hx0])
    exact ⟨alpha • (x0 - u), smul_sub_mem_augVelocityPolytope hg.convex
      (fun i ↦ (hg.smooth i).hasFDerivAt u) halpha (by linarith) hx0 hdist⟩)
  have hw_ex : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + eta * V),
      ∃ vel, IsExactQP F g gradG alpha V u vel := fun u hu ↦ exists_isExactQP_of_nonempty (by
    have huR : ‖u‖ ≤ R + eta * V := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hdist : ‖x0 - u‖ ≤ D + R + eta * V :=
      (norm_sub_le _ _).trans (by linarith [hg.norm_le_D hx0])
    have hnorm : ‖alpha • (x0 - u)‖ ≤ V := by
      rw [norm_smul, Real.norm_of_nonneg halpha]
      have : alpha * D ≤ alpha * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) halpha
      have : alpha * (eta * V) ≤ (1 / 4) * V := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haeta hV_nn
      have := mul_le_mul_of_nonneg_left hdist halpha; nlinarith
    exact ⟨alpha • (x0 - u), ⟨smul_sub_mem_velocityPolytope hg.convex
      (fun i ↦ (hg.smooth i).hasFDerivAt u) halpha hx0, hnorm⟩⟩)
  let pickV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ if hu : u ∈ Metric.closedBall 0 R then (hv_ex u hu).choose else 0
  let pickW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ if hu : u ∈ Metric.closedBall 0 (R + eta * V) then (hw_ex u hu).choose else 0
  let x : ℕ → EuclideanSpace ℝ (Fin d) :=
    Nat.rec x0 fun _ u ↦ TauCeti.projClosedBall 0 R (u + eta • pickW (u + eta • pickV u))
  let v : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ pickV (x t)
  let xHalf : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ x t + eta • v t
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ pickW (xHalf t)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ match t with | 0 => x0 | k + 1 => x k + eta • w k
  have hx_ball : ∀ t, x t ∈ Metric.closedBall 0 R := fun t ↦ by
    induction t with
    | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hx0)
    | succ k _ => exact TauCeti.mem_closedBall_projClosedBall hR_nn _
  have hv_ex_t : ∀ t, IsExactQP F g gradG alpha V (x t) (v t) := fun t ↦ by
    dsimp only [v, pickV]; split_ifs with h
    · exact (hv_ex (x t) h).choose_spec
    · exact absurd (hx_ball t) h
  have heps_nn : 0 ≤ LF ^ 2 / (T : ℝ) ^ 2 := by positivity
  refine ⟨x, xHalf, y, v, w, hx0, fun t _ ↦ (hv_ex_t t).isApproxQP.mono_eps heps_nn,
    fun _ _ ↦ rfl, fun t _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hxh_ball : xHalf t ∈ Metric.closedBall 0 (R + eta * V) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxt : ‖x t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball t
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg heta]
    exact add_le_add hxt (mul_le_mul_of_nonneg_left (hv_ex_t t).1.2 heta)
  exact (by dsimp only [w, pickW]; split_ifs; exact (hw_ex (xHalf t) hxh_ball).choose_spec :
    IsExactQP F g gradG alpha V (xHalf t) (w t)).isApproxQP.mono_eps heps_nn

private lemma hx_ball_of_proj {d : ℕ} {R : ℝ} {T : ℕ} {x y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hR : 0 ≤ R) (hx0 : x 0 ∈ Metric.closedBall 0 R)
    (hx : ∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1))) :
    ∀ t ≤ T, x t ∈ Metric.closedBall 0 R := fun t ht ↦ by
  induction t with
  | zero => exact hx0
  | succ k _ => rw [hx k ht]; exact TauCeti.mem_closedBall_projClosedBall hR _

end Algorithm2

/-! ### Theorem 4.3 Optimality: Half-Step Counterexample and Repaired Rate -/

section Optimality

/-- Counterexample to the unguarded half-step velocity-difference inequality:
on `smoothedBallG (d := 2)` (`D = 1`, `Lg = 1`, `lg = 1`, `σ₀ = 1 / √2`), `F x = x - (2, 0)`
(`L = 1`, `LF = 5`, `α = 1`, `R = 3`, `V = 26`), for any `η ∈ (0, 1]` and
`x₀ = (1 - η / 2, 0) ∈ feasibleSet smoothedBallG`, the exact QP solutions `v₀` at `x₀` and `w₀`
at `x_{1/2} = x₀ + η v₀` satisfy `-(31/32)‖v₀‖² + 8 ε_QP < 0 < ‖w₀ - v₀‖² - ‖v₀‖²` for every
`ε_QP ∈ [0, 1/100]`. -/
theorem erratum_lip_halfstep_diff :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - WithLp.toLp 2 ![2, 0]
    AssumpF F 3 5 ∧ (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      AssumpG (smoothedBallG (d := 2)) smoothedBallGradG 1 1 1 ∧
      AssumpLICQ (smoothedBallG (d := 2)) smoothedBallGradG 3 (1 / Real.sqrt 2) ∧
      ∀ eta ∈ Set.Ioc (0 : ℝ) 1,
        let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - eta / 2, 0]
        let v0 : EuclideanSpace ℝ (Fin 2) := -F x0
        let xHalf0 : EuclideanSpace ℝ (Fin 2) := x0 + eta • v0
        x0 ∈ feasibleSet (smoothedBallG (d := 2)) ∧
        IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 x0 v0 ∧
        ∃ w0, IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 xHalf0 w0 ∧
          ∀ epsQP ∈ Set.Icc (0 : ℝ) (1 / 100),
            IsApproxQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 epsQP x0 v0 ∧
            IsApproxQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 epsQP xHalf0 w0 ∧
            -(31 / 32 : ℝ) * ‖v0‖ ^ 2 + 8 * epsQP < ‖w0 - v0‖ ^ 2 - ‖v0‖ ^ 2 := by
  intro F
  have hF_all := erratum_F_assump
  refine ⟨hF_all.1, hF_all.2, smoothedBall_assumpG, smoothedBall_assumpLICQ 3, fun eta heta ↦ ?_⟩
  intro x0 v0 xHalf0
  have heta_pos := heta.1; have heta_le := heta.2
  have hx0_sq : ‖x0‖ ^ 2 = (1 - eta / 2) ^ 2 := by dsimp only [x0]; rw [norm_sq_toLp2]; ring
  have hx0_lt1 : ‖x0‖ ^ 2 < 1 := by rw [hx0_sq]; nlinarith
  have hx0_neg : smoothedBallG 0 x0 < 0 := by
    simp only [smoothedBallG_apply, sub_neg, hx0_sq]; exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith)
  have hv0_eq : v0 = WithLp.toLp 2 ![1 + eta / 2, 0] := by
    ext i; fin_cases i <;> simp [v0, F, x0]; ring
  have hv0_sq : ‖v0‖ ^ 2 = (1 + eta / 2) ^ 2 := by rw [hv0_eq, norm_sq_toLp2]; ring
  have hv0_exact : IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 x0 v0 :=
    ⟨⟨fun i hi ↦ by fin_cases i; exact absurd hi (not_le.mpr hx0_neg),
      by rw [hv0_eq]; exact norm_toLp2_le_of_sq_le (by norm_num) (by nlinarith)⟩,
      fun w _ ↦ by rw [neg_add_cancel, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩
  let a : ℝ := 1 + eta / 2 + eta ^ 2 / 2
  have ha_gt1 : 1 < a := by dsimp only [a]; nlinarith [sq_pos_of_pos heta_pos]
  have ha_le2 : a ≤ 2 := by dsimp only [a]; nlinarith
  have hxh_eq : xHalf0 = WithLp.toLp 2 ![a, 0] := by
    ext i; fin_cases i <;> simp [xHalf0, x0, v0, F, a]; ring
  have hxh_sq : ‖xHalf0‖ ^ 2 = a ^ 2 := by rw [hxh_eq, norm_sq_toLp2]; ring
  let r : ℝ := Real.sqrt (1 + a ^ 2)
  have hr_gt2 : Real.sqrt 2 < r := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt2
  let ca : ℝ := (r - Real.sqrt 2) * r / a
  have hca_pos : 0 < ca := by have := sub_pos.mpr hr_gt2; dsimp only [ca]; positivity
  have hca_le5 : ca ≤ 5 := by
    have hr_sq : r ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : (r - Real.sqrt 2) * r ≤ r ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    have := (div_le_div_of_nonneg_right h1 (by linarith)).trans
      ((div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one ha_gt1.le).trans (by rw [hr_sq]))
    nlinarith
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-ca, 0]
  have hgx : smoothedBallG 0 xHalf0 = r - Real.sqrt 2 := by
    simp only [smoothedBallG_apply, hxh_sq, r]
  have hgradx : smoothedBallGradG 0 xHalf0 = WithLp.toLp 2 ![a / r, 0] := by
    rw [smoothedBallGradG_apply, hxh_sq, hxh_eq]; ext i; fin_cases i <;> simp [r, div_eq_inv_mul]
  have hw0_exact : IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 26 xHalf0 w0 := by
    have hline0 : 1 * smoothedBallG 0 xHalf0 + ⟪smoothedBallGradG 0 xHalf0, w0⟫_ℝ = 0 := by
      rw [hgx, hgradx, inner_toLp2_left]; dsimp only [w0, ca]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne', (by linarith : a ≠ 0)]; ring
    refine ⟨⟨fun i _ ↦ by fin_cases i; exact hline0.le,
      norm_toLp2_le_of_sq_le (by norm_num) (by nlinarith)⟩, fun w hw ↦ ?_⟩
    have hw_con := hw.1 0 (by rw [hgx]; exact (sub_pos.mpr hr_gt2).le)
    rw [hgx, hgradx, inner_toLp2_left] at hw_con
    have hw0_le : w 0 ≤ -ca := by
      have : (a / r) * (-ca) = -(r - Real.sqrt 2) := by
        dsimp only [ca]; field_simp [hr_pos.ne', (by linarith : a ≠ 0)]
      exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < a / r)
    have hw0F : w0 + F xHalf0 = WithLp.toLp 2 ![-ca + (a - 2), 0] := by
      ext i; fin_cases i <;> simp [w0, F, hxh_eq]
    have hwF : w + F xHalf0 = WithLp.toLp 2 ![w 0 + (a - 2), w 1] := by
      ext i; fin_cases i <;> simp [F, hxh_eq]
    rw [hw0F, hwF, norm_sq_toLp2, norm_sq_toLp2]; nlinarith [sq_nonneg (w 1)]
  refine ⟨by rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right]; nlinarith
      [norm_nonneg x0], hv0_exact, w0, hw0_exact, fun epsQP heps ↦
    ⟨hv0_exact.isApproxQP.mono_eps heps.1, hw0_exact.isApproxQP.mono_eps heps.1, ?_⟩⟩
  have : w0 - v0 = WithLp.toLp 2 ![-(ca + 1 + eta / 2), 0] := by
    ext i; fin_cases i <;> simp [w0, hv0_eq]; ring
  have : ‖w0 - v0‖ ^ 2 = (ca + 1 + eta / 2) ^ 2 := by rw [this, norm_sq_toLp2]; ring
  have : 0 < ‖w0 - v0‖ ^ 2 - ‖v0‖ ^ 2 := by rw [this, hv0_sq]; nlinarith
  have : 1 < ‖v0‖ ^ 2 := by rw [hv0_sq]; nlinarith
  linarith [heps.2]

private lemma polarization_inner {d : ℕ} (a b c x : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪a - b, c - x⟫_ℝ = ‖a - x‖ ^ 2 - ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 - ‖b - x‖ ^ 2 := by
  rw [norm_sub_sq_real a x, norm_sub_sq_real a c, norm_sub_sq_real b c, norm_sub_sq_real b x,
    inner_sub_left, inner_sub_right, inner_sub_right]; ring

private lemma lip_opt_of_step_lip {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R R_hi LF V D Lg lg alpha eta L_step : ℝ} {T : ℕ}
    (hF : AssumpF F R_hi LF) (hg : AssumpG g gradG D Lg lg)
    (h2DR : 2 * D ≤ R) (halpha : 0 < alpha) (hV : V = 4 * LF + 2 * alpha * R)
    (hRhi : R + eta * V ≤ R_hi) (heta_pos : 0 < eta) (haeta : alpha * eta ≤ 1 / 4)
    (heta_le : eta ≤ 1 / (8 * L_step)) (hT : 1 ≤ T)
    {x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsAlgLipRun F g gradG R LF V alpha eta T x xHalf y v w)
    (hstep : ∀ t < T, ∃ vStar wStar,
      IsExactQP F g gradG alpha V (x t) vStar ∧
      IsExactQP F g gradG alpha V (xHalf t) wStar ∧
      ‖wStar - vStar‖ ≤ L_step * ‖xHalf t - x t‖) :
    let R' : ℝ := R + eta * V + D
    ∀ z ∈ feasibleSet g,
      ⟪F z, algLipAvg T xHalf - z⟫_ℝ ≤
        ‖x 0 - z‖ ^ 2 / (2 * eta * (T : ℝ)) + (4 * eta * LF ^ 2 + 2 * R' * LF) / (T : ℝ) := by
  intro R' z hz
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hLF_nn := hF.nonneg; have hV_nn : 0 ≤ V := by rw [hV]; positivity
  have hR'_nn : 0 ≤ R' := by dsimp only [R']; linarith [hg.D_pos.le, mul_nonneg heta_pos.le hV_nn]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have h8L_pos : 0 < 8 * L_step := by
    by_contra hle; rw [not_lt] at hle; linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one hle]
  have hLstep_eta : L_step * eta ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left heta_le h8L_pos.le
    rw [mul_one_div_cancel h8L_pos.ne'] at this; linarith
  have hx_ball := hx_ball_of_proj hR_nn
    (Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hrun.1)) hrun.2.2.2.2.2
  have hz_ball := Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hz)
  have hstep_sum : ∀ t < T, 2 * eta * ⟪F z, xHalf t - z⟫_ℝ ≤
      ‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2 +
        8 * eta ^ 2 * (LF ^ 2 / (T : ℝ) ^ 2) + 2 * eta * R' * (LF / (T : ℝ)) := fun t ht ↦ by
    have hxt_norm : ‖x t‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball t ht.le
    have hv_ap := hrun.2.1 t ht; have hxh_eq := hrun.2.2.1 t ht
    have hw_ap := hrun.2.2.2.1 t ht; have hy_eq := hrun.2.2.2.2.1 t ht
    have hxh_norm : ‖xHalf t‖ ≤ R + eta * V := by
      rw [hxh_eq]
      calc ‖x t + eta • v t‖ ≤ ‖x t‖ + ‖eta • v t‖ := norm_add_le _ _
        _ = ‖x t‖ + eta * ‖v t‖ := by rw [norm_smul, Real.norm_of_nonneg heta_pos.le]
        _ ≤ R + eta * V := add_le_add hxt_norm (mul_le_mul_of_nonneg_left hv_ap.2.1.2 heta_pos.le)
    have hz_dist : ‖z - xHalf t‖ ≤ R' :=
      (norm_sub_le _ _).trans (by dsimp only [R']; linarith [hg.norm_le_D hz])
    have hV_eff : 2 * alpha * (R' / 2) + 2 * LF ≤ V := by
      have h1 : alpha * D ≤ alpha * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) halpha.le
      have h2 : alpha * (eta * V) ≤ (1 / 4) * V := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haeta hV_nn
      rw [show 2 * alpha * (R' / 2) + 2 * LF =
        alpha * R + alpha * (eta * V) + alpha * D + 2 * LF by dsimp only [R']; ring]
      rw [hV] at h2 ⊢; linarith
    have hvi := approxQP_vi_ineq_dist hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (xHalf t))
      halpha.le (hF.norm_le (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hxh_norm.trans hRhi))
      hV_eff hz (by linarith : ‖z - xHalf t‖ ≤ 2 * (R' / 2)) hw_ap hz
    have hsqrt_eps : Real.sqrt (LF ^ 2 / (T : ℝ) ^ 2) = LF / (T : ℝ) := by
      rw [← div_pow, Real.sqrt_sq (div_nonneg hLF_nn hT_pos.le)]
    rw [hsqrt_eps] at hvi
    have hmono := hF.monotone (xHalf t) (mem_univ _) z (mem_univ _); rw [inner_sub_left] at hmono
    have hFz : ⟪F z, xHalf t - z⟫_ℝ ≤ ⟪w t, z - xHalf t⟫_ℝ + R' * (LF / (T : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right hz_dist (div_nonneg hLF_nn hT_pos.le)]
    have hmul_eta : 2 * eta * ⟪F z, xHalf t - z⟫_ℝ ≤
        2 * ⟪y (t + 1) - x t, z - xHalf t⟫_ℝ + 2 * eta * R' * (LF / (T : ℝ)) := by
      rw [show y (t + 1) - x t = eta • w t by rw [hy_eq]; abel, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left hFz (by positivity : 0 ≤ 2 * eta)]
    have hpol := polarization_inner (y (t + 1)) (x t) z (xHalf t)
    have hnorm1 : ‖y (t + 1) - xHalf t‖ ^ 2 = eta ^ 2 * ‖w t - v t‖ ^ 2 := by
      rw [show y (t + 1) - xHalf t = eta • (w t - v t) by rw [hy_eq, hxh_eq]; module,
        norm_smul, Real.norm_of_nonneg heta_pos.le, mul_pow]
    have hnorm2 : ‖x t - xHalf t‖ ^ 2 = eta ^ 2 * ‖v t‖ ^ 2 := by
      rw [show x t - xHalf t = -(eta • v t) by rw [hxh_eq]; abel, norm_neg,
        norm_smul, Real.norm_of_nonneg heta_pos.le, mul_pow]
    have hnonexp : ‖x (t + 1) - z‖ ^ 2 ≤ ‖y (t + 1) - z‖ ^ 2 := by
      rw [hrun.2.2.2.2.2 t ht]; exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1)) hz_ball
    obtain ⟨vStar, wStar, hvStar, hwStar, hLip_step⟩ := hstep t ht
    have hv_err := approxQP_norm_sub_exactQP_le hvStar hv_ap
    have hw_err := approxQP_norm_sub_exactQP_le hwStar hw_ap; rw [hsqrt_eps] at hv_err hw_err
    have hstar_le : ‖wStar - vStar‖ ≤ (1 / 8) * ‖v t‖ := by
      calc ‖wStar - vStar‖ ≤ L_step * ‖xHalf t - x t‖ := hLip_step
        _ = (L_step * eta) * ‖v t‖ := by
            rw [hxh_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg heta_pos.le]; ring
        _ ≤ (1 / 8) * ‖v t‖ := mul_le_mul_of_nonneg_right hLstep_eta (norm_nonneg _)
    have hwv_norm : ‖w t - v t‖ ≤ (1 / 8) * ‖v t‖ + 2 * (LF / (T : ℝ)) := by
      have htri1 := norm_add_le ((w t - wStar) + (wStar - vStar)) (vStar - v t)
      have htri2 := norm_add_le (w t - wStar) (wStar - vStar)
      rw [norm_sub_rev vStar (v t), show (w t - wStar) + (wStar - vStar) + (vStar - v t) =
        w t - v t by abel] at htri1; linarith
    have hwv_sq : ‖w t - v t‖ ^ 2 - ‖v t‖ ^ 2 ≤ 8 * (LF ^ 2 / (T : ℝ) ^ 2) := by
      have : ((1 / 8 : ℝ) * ‖v t‖ + 2 * (LF / (T : ℝ))) ^ 2 ≤ 2 * ((1 / 8 : ℝ) * ‖v t‖) ^ 2 +
          2 * (2 * (LF / (T : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 8 : ℝ) * ‖v t‖ - 2 * (LF / (T : ℝ)))]
      have := pow_le_pow_left₀ (norm_nonneg _) hwv_norm 2
      have : 2 * ((1 / 8 : ℝ) * ‖v t‖) ^ 2 + 2 * (2 * (LF / (T : ℝ))) ^ 2 =
          (1 / 32 : ℝ) * ‖v t‖ ^ 2 + 8 * (LF ^ 2 / (T : ℝ) ^ 2) := by ring
      linarith [sq_nonneg ‖v t‖]
    linarith [mul_le_mul_of_nonneg_left hwv_sq (sq_nonneg eta)]
  have hsum : 2 * eta * ∑ t ∈ Finset.range T, ⟪F z, xHalf t - z⟫_ℝ ≤ ‖x 0 - z‖ ^ 2 +
      (T : ℝ) * (8 * eta ^ 2 * (LF ^ 2 / (T : ℝ) ^ 2) + 2 * eta * R' * (LF / (T : ℝ))) := by
    have h1 : ∑ t ∈ Finset.range T, 2 * eta * ⟪F z, xHalf t - z⟫_ℝ ≤ ∑ t ∈ Finset.range T,
        (‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2 + 8 * eta ^ 2 * (LF ^ 2 / (T : ℝ) ^ 2) +
          2 * eta * R' * (LF / (T : ℝ))) :=
      Finset.sum_le_sum fun t ht ↦ hstep_sum t (Finset.mem_range.mp ht)
    rw [← Finset.mul_sum] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun t ↦ ‖x t - z‖ ^ 2) T, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith [sq_nonneg ‖x T - z‖]
  have havg_inner : (T : ℝ) * ⟪F z, algLipAvg T xHalf - z⟫_ℝ =
      ∑ t ∈ Finset.range T, ⟪F z, xHalf t - z⟫_ℝ := by
    rw [show algLipAvg T xHalf - z = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (xHalf t - z) by
      rw [algLipAvg_def, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ T z, smul_smul, one_div_mul_cancel hT_pos.ne', one_smul],
      real_inner_smul_right, inner_sum]; field_simp [hT_pos.ne']
  have hden_pos : 0 < 2 * eta * (T : ℝ) := by positivity
  have hdiv : ⟪F z, algLipAvg T xHalf - z⟫_ℝ ≤ (‖x 0 - z‖ ^ 2 + (T : ℝ) *
      (8 * eta ^ 2 * (LF ^ 2 / (T : ℝ) ^ 2) + 2 * eta * R' * (LF / (T : ℝ)))) /
      (2 * eta * (T : ℝ)) := (le_div_iff₀' hden_pos).mpr (by rw [← havg_inner] at hsum; linarith)
  have : (‖x 0 - z‖ ^ 2 + (T : ℝ) * (8 * eta ^ 2 * (LF ^ 2 / (T : ℝ) ^ 2) + 2 * eta * R' *
      (LF / (T : ℝ)))) / (2 * eta * (T : ℝ)) = ‖x 0 - z‖ ^ 2 / (2 * eta * (T : ℝ)) +
      4 * eta * LF ^ 2 / (T : ℝ) ^ 2 + R' * LF / (T : ℝ) := by
    field_simp [hden_pos.ne', heta_pos.ne', hT_pos.ne']; ring
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have : 4 * eta * LF ^ 2 / (T : ℝ) ^ 2 ≤ 4 * eta * LF ^ 2 / (T : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hT_pos (by nlinarith)
  have : R' * LF / (T : ℝ) ≤ 2 * R' * LF / (T : ℝ) := by
    have := div_nonneg (mul_nonneg hR'_nn hLF_nn) hT_pos.le
    linarith [show 2 * R' * LF / (T : ℝ) = 2 * (R' * LF / (T : ℝ)) by ring]
  linarith [show 4 * eta * LF ^ 2 / (T : ℝ) + 2 * R' * LF / (T : ℝ) =
    (4 * eta * LF ^ 2 + 2 * R' * LF) / (T : ℝ) by ring]

/-- Repaired $\mathcal{O}(1/T)$ variational inequality optimality gap bound for the primal
extragradient method: under `AssumpF F R_hi LF` (`R + eta * V ≤ R_hi`), `AssumpG g gradG D Lg lg`,
`AssumpLICQ g gradG R_hi sigma0`, `L`-Lipschitzness of `F`, and shared active KKT multiplier
support `S t` between exact QP solutions `(vStar t, lam_x t)` at `x t` and `(wStar t, lam_h t)` at
`xHalf t` for every `t < T`, the averaged half-step `algLipAvg T xHalf` satisfies
`⟪F z, algLipAvg T xHalf - z⟫_ℝ ≤ ‖x 0 - z‖ ^ 2 / (2 * eta * T) +
(4 * eta * LF ^ 2 + 2 * R' * LF) / T` for all `z ∈ feasibleSet g`. -/
theorem thm_lip_opt_of_shared_support {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R R_hi LF V D Lg lg sigma0 L alpha eta : ℝ} {T : ℕ}
    (hF : AssumpF F R_hi LF) (hg : AssumpG g gradG D Lg lg)
    (hlicq : AssumpLICQ g gradG R_hi sigma0)
    (hLipF : ∀ u v, ‖F u - F v‖ ≤ L * ‖u - v‖) (hL : 0 < L)
    (h2DR : 2 * D ≤ R) (halpha : 0 < alpha) (hV : V = 4 * LF + 2 * alpha * R)
    (hRhi : R + eta * V ≤ R_hi) (heta_pos : 0 < eta) (haeta : alpha * eta ≤ 1 / 4)
    (hT : 1 ≤ T)
    (heta_le : eta ≤ 1 / (8 * ((3 / 2) *
      ((L + Real.sqrt m * lg * (2 * alpha * R_hi + LF) / sigma0) +
        (Real.sqrt m * (lg * (2 * alpha * R_hi + 2 * LF) + alpha * Lg) / sigma0)))))
    {x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsAlgLipRun F g gradG R LF V alpha eta T x xHalf y v w)
    (hshared : ∀ t < T, ∃ (S : Finset (Fin m)) (vStar wStar : EuclideanSpace ℝ (Fin d))
      (lam_x lam_h : Fin m → ℝ),
      IsExactQP F g gradG alpha V (x t) vStar ∧ IsExactQP F g gradG alpha V (xHalf t) wStar ∧
      (∀ i, 0 ≤ lam_x i ∧ 0 ≤ lam_h i) ∧ (∀ i ∉ S, lam_x i = 0 ∧ lam_h i = 0) ∧
      (∀ i ∈ S, 0 ≤ g i (x t) ∧ 0 ≤ g i (xHalf t) ∧
        alpha * g i (x t) + ⟪gradG i (x t), vStar⟫_ℝ = 0 ∧
        alpha * g i (xHalf t) + ⟪gradG i (xHalf t), wStar⟫_ℝ = 0) ∧
      vStar + F (x t) + ∑ i, lam_x i • gradG i (x t) = 0 ∧
      wStar + F (xHalf t) + ∑ i, lam_h i • gradG i (xHalf t) = 0) :
    let R' : ℝ := R + eta * V + D
    ∀ z ∈ feasibleSet g,
      ⟪F z, algLipAvg T xHalf - z⟫_ℝ ≤
        ‖x 0 - z‖ ^ 2 / (2 * eta * (T : ℝ)) + (4 * eta * LF ^ 2 + 2 * R' * LF) / (T : ℝ) := by
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hV_nn : 0 ≤ V := by
    rw [hV]; exact add_nonneg (mul_nonneg (by norm_num) hF.nonneg)
      (mul_nonneg (mul_nonneg zero_le_two halpha.le) hR_nn)
  have hRhi_ge : R ≤ R_hi := by linarith [mul_nonneg heta_pos.le hV_nn]
  have hDRhi : D ≤ R_hi := hDR.trans hRhi_ge
  have hx_ball := hx_ball_of_proj hR_nn
    (Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hrun.1)) hrun.2.2.2.2.2
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  refine lip_opt_of_step_lip hF hg h2DR halpha hV hRhi heta_pos haeta heta_le hT hrun
    fun t ht ↦ ?_
  obtain ⟨S, vStar, wStar, lam_x, lam_h, hvStar, hwStar, -, hsupp, hact, hsx, hsh⟩ := hshared t ht
  have hxt_R := hx_ball t ht.le; have hxt_Rhi := Metric.closedBall_subset_closedBall hRhi_ge hxt_R
  have hxt_norm : ‖x t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxt_R
  have hxh_norm : ‖xHalf t‖ ≤ R + eta * V := by
    rw [hrun.2.2.1 t ht]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg heta_pos.le]
      exact add_le_add hxt_norm (mul_le_mul_of_nonneg_left (hrun.2.1 t ht).2.1.2 heta_pos.le))
  have hxh_Rhi : xHalf t ∈ Metric.closedBall 0 R_hi := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hxh_norm.trans hRhi
  have hdx : ‖zStar - x t‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hg.norm_le_D hzStar])
  have hVx : 2 * alpha * R + 2 * LF ≤ V := by rw [hV]; linarith [hF.nonneg]
  have hkx := exactQP_kkt_properties hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x t))
    halpha.le (hF.norm_le hxt_Rhi) hVx hzStar hdx hvStar
  refine ⟨vStar, wStar, hvStar, hwStar, ?_⟩
  exact lem_qp_lip_repaired hF hg hlicq hLipF hL.le halpha hxh_Rhi hxt_Rhi S
    (fun i hi ↦ ⟨(hsupp i hi).2, (hsupp i hi).1⟩)
    (fun i hi ↦ ⟨(hact i hi).2.1, (hact i hi).1, (hact i hi).2.2.2, (hact i hi).2.2.1⟩)
    hsh hsx (hkx.2.1.trans (by gcongr)) (hkx.1.trans (by gcongr))

end Optimality

/-! ### Theorem 4.3 Feasibility: Unconditional Bound with Exact Constant -/

section Feasibility

/-- Unconditional half-step and averaged feasibility bound for the primal extragradient method:
when `alpha = L > 0` and `1 ≤ T`, every half-step satisfies `g i (xHalf t) ≤ Lg * V / L` directly
from `w t ∈ augVelocityPolytope g gradG L V (xHalf t)`, and convexity yields both the sharper bound
`g i (algLipAvg T xHalf) ≤ Lg * V / L` and the exact quadratic-curvature constant
`gStar = 3 * Lg * V / L + lg * V ^ 2 / (4 * L ^ 2)` without requiring `AssumpLICQ` or shared active
sets. -/
theorem thm_lip_feas {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF V D Lg lg L eta : ℝ} {T : ℕ}
    (hg : AssumpG g gradG D Lg lg) (hL : 0 < L) (hT : 1 ≤ T)
    {x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsAlgLipRun F g gradG R LF V L eta T x xHalf y v w) :
    let gStar : ℝ := 3 * Lg * V / L + lg * V ^ 2 / (4 * L ^ 2)
    ∀ i, g i (algLipAvg T xHalf) ≤ Lg * V / L ∧ g i (algLipAvg T xHalf) ≤ gStar := by
  intro gStar i
  have hLg_nn := hg.Lg_nonneg
  have hlg_nn := hg.lg_nonneg
  have hV_nn : 0 ≤ V := (norm_nonneg (w 0)).trans (hrun.2.2.2.1 0 hT).2.1.2
  have hstep : ∀ t < T, g i (xHalf t) ≤ Lg * V / L := fun t ht ↦ by
    have hw := (hrun.2.2.2.1 t ht).2.1
    by_cases hi : 0 ≤ g i (xHalf t)
    · have hlin := hw.1 i hi
      have hcs : ⟪gradG i (xHalf t), -w t⟫_ℝ ≤ Lg * V :=
        (real_inner_le_norm _ _).trans (by
          rw [norm_neg]
          exact mul_le_mul (hg.grad_norm_le i (xHalf t)) hw.2 (norm_nonneg _) hLg_nn)
      rw [inner_neg_right] at hcs
      exact (le_div_iff₀' hL).mpr (by linarith)
    · exact (not_le.mp hi).le.trans (by positivity)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hjensen : g i (algLipAvg T xHalf) ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g i (xHalf t) := by
    have hcvx := (hg.convex i).map_sum_le (p := xHalf)
      (fun _ _ ↦ div_nonneg zero_le_one hT_pos.le) (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hT_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hcvx
    rwa [show algLipAvg T xHalf = ∑ t ∈ Finset.range T, (1 / (T : ℝ)) • xHalf t by
      rw [algLipAvg_def, Finset.smul_sum]]
  have havg_le : g i (algLipAvg T xHalf) ≤ Lg * V / L := by
    refine hjensen.trans ?_
    calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g i (xHalf t)
        ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (Lg * V / L) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)) (by positivity)
      _ = Lg * V / L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hT_pos.ne', one_mul]
  refine ⟨havg_le, havg_le.trans ?_⟩
  have h1 : 0 ≤ Lg * V / L := by positivity
  have h2 : 0 ≤ lg * V ^ 2 / (4 * L ^ 2) := by positivity
  dsimp only [gStar]
  linarith [show 3 * Lg * V / L = 3 * (Lg * V / L) by ring]

/-- Averaged feasibility corollary bounding `Finset.univ.sup'` and each `g i (algLipAvg T xHalf)` by
the exact constant `3 * Lg * V / L + lg * V ^ 2 / (4 * L ^ 2)`. -/
theorem thm_lip_feas_feasible {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF V D Lg lg L eta : ℝ} {T : ℕ}
    (hg : AssumpG g gradG D Lg lg) (hL : 0 < L) (hT : 1 ≤ T)
    {x xHalf y v w : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsAlgLipRun F g gradG R LF V L eta T x xHalf y v w) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩
    (∀ i, g i (algLipAvg T xHalf) ≤ 3 * Lg * V / L + lg * V ^ 2 / (4 * L ^ 2)) ∧
      (Finset.univ.sup' hne fun i ↦ g i (algLipAvg T xHalf)) ≤
        3 * Lg * V / L + lg * V ^ 2 / (4 * L ^ 2) := by
  intro hne
  exact ⟨fun i ↦ (thm_lip_feas hg hL hT hrun i).2,
    Finset.sup'_le hne _ fun i _ ↦ (thm_lip_feas hg hL hT hrun i).2⟩

end Feasibility

/-! ### Theorem 4.5 First-Step Infeasibility Lower Bound and 2D Benchmark Witnesses -/

section LowerBoundAndWitness

/-- Quadratic unit-disk constraint `g(z) = (‖z‖² - 1) / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def gUnitDisk : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ (‖z‖ ^ 2 - 1) / 2

/-- Gradient `∇g(z) = z` of `gUnitDisk`. -/
def gUnitDiskGrad : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ z ↦ z

/-- First-half-step infeasibility lower bound on curved constraints:
on the 2D unit disk `gUnitDisk 0 z = (‖z‖² - 1) / 2` with constant operator `F(z) = (0, 1)`,
starting at `x₀ = (1, 0) ∈ feasibleSet gUnitDisk`, for every `η > 0` and `V ≥ 1`, the exact QP
solution is `v₀ = (0, -1)` and `x_{1/2} = (1, -η)` strictly violates the constraint with
`gUnitDisk 0 x_{1/2} = η² / 2 > 0`. -/
theorem thm_feas_lb {eta V : ℝ} (heta : 0 < eta) (hV : 1 ≤ V) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let xHalf0 : EuclideanSpace ℝ (Fin 2) := x0 + eta • v0
    AssumpF F 1 1 ∧ (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ i, ConvexOn ℝ Set.univ (gUnitDisk i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (gUnitDisk i) (gUnitDiskGrad i)) ∧
      x0 ∈ feasibleSet gUnitDisk ∧ IsExactQP F gUnitDisk gUnitDiskGrad 1 V x0 v0 ∧
      gUnitDisk 0 xHalf0 = eta ^ 2 / 2 ∧ 0 < gUnitDisk 0 xHalf0 := by
  intro F x0 v0 xHalf0
  have hx0_sq : ‖x0‖ ^ 2 = 1 := by dsimp only [x0]; rw [norm_sq_toLp2]; norm_num
  have hxh_eq : xHalf0 = WithLp.toLp 2 ![1, -eta] := by
    ext i; fin_cases i <;> simp [xHalf0, x0, v0]
  have hxh_val : gUnitDisk 0 xHalf0 = eta ^ 2 / 2 := by rw [gUnitDisk, hxh_eq, norm_sq_toLp2]; ring
  refine ⟨⟨zero_le_one, fun _ _ _ _ ↦ by simp [F], continuous_const,
      fun _ _ ↦ norm_toLp2_le_of_sq_le zero_le_one (by norm_num)⟩, fun u v ↦ by simp [F],
    fun _ ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩,
    fun i ↦ ⟨zero_le_one, fun z ↦ ?_, fun u v ↦ by simp [gUnitDiskGrad]⟩,
    by rw [mem_feasibleSet_iff]; intro i; fin_cases i; simp [gUnitDisk, hx0_sq],
    ⟨⟨fun i _ ↦ by
        fin_cases i; rw [gUnitDisk, gUnitDiskGrad, hx0_sq, show x0 = WithLp.toLp 2 ![1, 0] from rfl,
          show v0 = WithLp.toLp 2 ![0, -1] from rfl, inner_toLp2_right]; norm_num,
      norm_toLp2_le_of_sq_le (by linarith) (by nlinarith)⟩, fun w _ ↦ by
      rw [show v0 + F x0 = 0 by ext i; fin_cases i <;> simp [v0, F], norm_zero,
        zero_pow two_ne_zero]; exact sq_nonneg _⟩,
    hxh_val, by rw [hxh_val]; positivity⟩
  · have : 2 * ⟪u, v⟫_ℝ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      linarith [norm_sub_sq_real u v, sq_nonneg ‖u - v‖]
    have : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]
      have : a ^ 2 = a * (1 - b) := by rw [← hab]; ring
      have : b ^ 2 = b * (1 - a) := by rw [← hab]; ring
      nlinarith [mul_nonneg ha hb]
    simp only [smul_eq_mul, gUnitDisk]; linarith
  · rw [show gUnitDisk i = fun w ↦ (2⁻¹ : ℝ) • (‖w‖ ^ 2 - 1) by
      ext w; simp [gUnitDisk, div_eq_inv_mul]]
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).const_smul
      (2⁻¹ : ℝ)).congr_fderiv ?_
    ext w; dsimp [gUnitDiskGrad]; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (innerSL ℝ z) w = ⟪z, w⟫_ℝ from rfl]; ring

/-- Concrete non-degenerate 2D interior benchmark witness (`smoothedBallG`, `F = id`,
`L = alpha = 1`, `R = 3`, `R_hi = 4`, `LF = 4`, `V = 22`, `eta = 1 / 1000`, moving trajectory
`x t = (1 - eta + eta ^ 2) ^ t • (1 / 2, 0)`) jointly satisfying all hypotheses of
`thm_lip_opt_of_shared_support` and `thm_lip_feas_feasible` for every `T ≥ 1`. -/
theorem unitDiskStrongLipWitness (T : ℕ) (hT : 1 ≤ T) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let eta : ℝ := 1 / 1000
    let c : ℝ := 1 - eta + eta ^ 2
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c ^ t • x0
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(x t)
    let xHalf : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x t + eta • v t
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(xHalf t)
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ match t with
      | 0 => x0 | k + 1 => x k + eta • w k
    AssumpF F 4 4 ∧ (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      AssumpG (smoothedBallG (d := 2)) smoothedBallGradG 1 1 1 ∧
      AssumpLICQ (smoothedBallG (d := 2)) smoothedBallGradG 4 (1 / Real.sqrt 2) ∧
      IsAlgLipRun F (smoothedBallG (d := 2)) smoothedBallGradG 3 4 22 1 eta T x xHalf y v w ∧
      (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
        ⟪F z, algLipAvg T xHalf - z⟫_ℝ ≤ ‖x 0 - z‖ ^ 2 / (2 * eta * (T : ℝ)) +
          (4 * eta * 4 ^ 2 + 2 * (3 + eta * 22 + 1) * 4) / (T : ℝ)) ∧
      (∀ i, smoothedBallG (d := 2) i (algLipAvg T xHalf) ≤
        3 * 1 * 22 / 1 + 1 * 22 ^ 2 / (4 * 1 ^ 2)) := by
  intro F eta c x0 x v xHalf w y
  have hF : AssumpF F 4 4 := ⟨by norm_num, fun u _ v _ ↦ by
    simp only [F, id_eq]; exact real_inner_self_nonneg, continuous_id,
    fun z hz ↦ by simpa [F, Metric.mem_closedBall, dist_zero_right] using hz⟩
  have hLipF : ∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by simp [F]
  have hg := smoothedBall_assumpG (d := 2); have hlicq := smoothedBall_assumpLICQ (d := 2) 4
  have hx0_norm : ‖x0‖ = 1 / 2 := by
    nlinarith [norm_nonneg x0, show ‖x0‖ ^ 2 = (1 / 2) ^ 2 by
      dsimp only [x0]; rw [norm_sq_toLp2]; norm_num]
  have hc_bounds : 0 ≤ c ∧ c ≤ 1 := by dsimp only [c, eta]; norm_num
  have hx_norm : ∀ t, ‖x t‖ ≤ 1 / 2 := fun t ↦ by
    rw [show x t = c ^ t • x0 from rfl, norm_smul, Real.norm_of_nonneg (pow_nonneg hc_bounds.1 t),
      hx0_norm]; exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ hc_bounds.1 hc_bounds.2)
  have hxh_eq : ∀ t, xHalf t = (1 - eta) • x t := fun t ↦ by
    dsimp only [xHalf, v]; rw [sub_smul, one_smul, smul_neg]; abel
  have hxh_norm : ∀ t, ‖xHalf t‖ ≤ 1 / 2 := fun t ↦ by
    rw [hxh_eq, norm_smul, Real.norm_of_nonneg (by dsimp only [eta]; norm_num)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by dsimp only [eta]; norm_num)).trans (hx_norm t)
  have hy_eq : ∀ t, y (t + 1) = x (t + 1) := fun t ↦ by
    dsimp only [y, w, x]; rw [hxh_eq t, pow_succ']; dsimp only [c, x]; module
  have hlt1 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 / 2 → smoothedBallG (d := 2) 0 z < 0 := by
    intro z hz; simp only [smoothedBallG_apply, sub_neg]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [norm_nonneg z])
  have hx_exact : ∀ t, IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 22 (x t) (v t) :=
    fun t ↦ ⟨⟨fun i hi ↦ by fin_cases i; exact absurd hi (not_le.mpr (hlt1 _ (hx_norm t))),
      by simpa [v, norm_neg] using (hx_norm t).trans (by norm_num)⟩, fun _ _ ↦ by simp [v, F]⟩
  have hw_exact : ∀ t, IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 22 (xHalf t)
      (w t) := fun t ↦ ⟨⟨fun i hi ↦ by fin_cases i; exact absurd hi (not_le.mpr (hlt1 _
        (hxh_norm t))), by simpa [w, norm_neg] using (hxh_norm t).trans (by norm_num)⟩,
        fun _ _ ↦ by simp [w, F]⟩
  have hproj : ∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 3 (y (t + 1)) := fun t _ ↦ by
    rw [hy_eq, TauCeti.projClosedBall_of_norm_sub_le
      (by rw [sub_zero]; exact (hx_norm _).trans (by norm_num))]
  have hrun : IsAlgLipRun F (smoothedBallG (d := 2)) smoothedBallGradG 3 4 22 1 eta T x xHalf y v
      w := ⟨by rw [mem_feasibleSet_iff]; intro i; fin_cases i; exact (hlt1 _ (hx_norm 0)).le,
    fun t _ ↦ (hx_exact t).isApproxQP.mono_eps (by positivity), fun _ _ ↦ rfl,
    fun t _ ↦ (hw_exact t).isApproxQP.mono_eps (by positivity), fun _ _ ↦ rfl, hproj⟩
  have hshared : ∀ t < T, ∃ (S : Finset (Fin 1)) (vStar wStar : EuclideanSpace ℝ (Fin 2))
      (lam_x lam_h : Fin 1 → ℝ), IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 22 (x t)
        vStar ∧ IsExactQP F (smoothedBallG (d := 2)) smoothedBallGradG 1 22 (xHalf t) wStar ∧
      (∀ i, 0 ≤ lam_x i ∧ 0 ≤ lam_h i) ∧ (∀ i ∉ S, lam_x i = 0 ∧ lam_h i = 0) ∧
      (∀ i ∈ S, 0 ≤ smoothedBallG (d := 2) i (x t) ∧ 0 ≤ smoothedBallG (d := 2) i (xHalf t) ∧
        1 * smoothedBallG (d := 2) i (x t) + ⟪smoothedBallGradG i (x t), vStar⟫_ℝ = 0 ∧
        1 * smoothedBallG (d := 2) i (xHalf t) + ⟪smoothedBallGradG i (xHalf t), wStar⟫_ℝ = 0) ∧
      vStar + F (x t) + ∑ i, lam_x i • smoothedBallGradG i (x t) = 0 ∧
      wStar + F (xHalf t) + ∑ i, lam_h i • smoothedBallGradG i (xHalf t) = 0 := fun t _ ↦
    ⟨∅, v t, w t, 0, 0, hx_exact t, hw_exact t, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ hi ↦ by simp at hi, by simp [v, F], by simp [w, F]⟩
  have heta_le : eta ≤ 1 / (8 * ((3 / 2) * ((1 + Real.sqrt (1 : ℕ) * 1 * (2 * 1 * 4 + 4) /
      (1 / Real.sqrt 2)) + (Real.sqrt (1 : ℕ) * (1 * (2 * 1 * 4 + 2 * 4) + 1 * 1) /
      (1 / Real.sqrt 2))))) := by
    have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : ∀ a : ℝ, a / (1 / Real.sqrt 2) = a * Real.sqrt 2 := fun a ↦ by simp [one_div]
    rw [le_div_iff₀' (by positivity), show Real.sqrt (1 : ℕ) = 1 by norm_num]; dsimp only [eta]
    nlinarith
  have heta_pos : 0 < eta := by dsimp only [eta]; norm_num
  exact ⟨hF, hLipF, hg, hlicq, hrun, thm_lip_opt_of_shared_support hF hg hlicq hLipF one_pos
    (by norm_num) one_pos (by norm_num) (by dsimp only [eta]; norm_num) heta_pos
    (by dsimp only [eta]; norm_num) hT heta_le hrun hshared,
    (thm_lip_feas_feasible hg one_pos hT hrun).1⟩

/-- Shifted identity operator `p ↦ p - (2, -1)` used in the 2D active-boundary extragradient
witness `unitDiskActiveBoundaryLipWitness`. -/
def activeBoundaryF (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p - WithLp.toLp 2 ![2, -1]

/-- Definitional unfolding of `activeBoundaryF`. -/
theorem activeBoundaryF_def (p : EuclideanSpace ℝ (Fin 2)) :
    activeBoundaryF p = p - WithLp.toLp 2 ![2, -1] := rfl

/-- Concrete non-degenerate 2D active-boundary witness (`smoothedBallG`,
`activeBoundaryF p = p - (2, -1)`, `L = alpha = 1`, `R = 3`, `R_hi = 4`, `LF = 7`, `V = 34`,
`eta = 1 / 10000`, `T = 1`, starting at boundary point `x₀ = (1, 0) ∈ feasibleSet smoothedBallG`)
where the shared active KKT support `S = {0}` is nonempty, both KKT multipliers `lam_x 0` and
`lam_h 0` are strictly positive, `vStar ≠ wStar`, and all hypotheses and conclusions of
`lem_qp_lip_repaired_of_isExactQP`, `thm_lip_opt_of_shared_support`, and `thm_lip_feas_feasible`
hold jointly. -/
theorem unitDiskActiveBoundaryLipWitness :
    let eta : ℝ := 1 / 10000
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let xHalf0 : EuclideanSpace ℝ (Fin 2) := x0 + eta • v0
    let r : ℝ := Real.sqrt (2 + eta ^ 2)
    let a : EuclideanSpace ℝ (Fin 2) := smoothedBallGradG 0 xHalf0
    let lam_x : Fin 1 → ℝ := fun _ ↦ Real.sqrt 2
    let lam_h : Fin 1 → ℝ := fun _ ↦
      ((r - Real.sqrt 2) - ⟪a, activeBoundaryF xHalf0⟫_ℝ) * r ^ 2 / (1 + eta ^ 2)
    let w0 : EuclideanSpace ℝ (Fin 2) := -activeBoundaryF xHalf0 - lam_h 0 • a
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t = 0 then x0 else TauCeti.projClosedBall 0 3 (x0 + eta • w0)
    let xHalf : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xHalf0
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v0
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w0
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then x0 else x0 + eta • w0
    let A4 : ℝ := 1 + Real.sqrt (1 : ℕ) * 1 * (2 * 1 * 4 + 7) / (1 / Real.sqrt 2)
    let B4 : ℝ := Real.sqrt (1 : ℕ) * (1 * (2 * 1 * 4 + 2 * 7) + 1 * 1) / (1 / Real.sqrt 2)
    ({0} : Finset (Fin 1)).Nonempty ∧ 0 < lam_x 0 ∧ 0 < lam_h 0 ∧ v0 ≠ w0 ∧
      AssumpF activeBoundaryF 4 7 ∧ (∀ u v, ‖activeBoundaryF u - activeBoundaryF v‖ ≤ 1 * ‖u - v‖) ∧
      AssumpG (smoothedBallG (d := 2)) smoothedBallGradG 1 1 1 ∧
      AssumpLICQ (smoothedBallG (d := 2)) smoothedBallGradG 4 (1 / Real.sqrt 2) ∧
      IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34 x0 v0 ∧
      IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34 xHalf0 w0 ∧
      IsAlgLipRun activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 3 7 34 1 eta 1
        x xHalf y v w ∧
      ‖v0 - w0‖ ≤ (3 / 2) * (A4 + B4) * ‖x0 - xHalf0‖ ∧
      (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
        ⟪activeBoundaryF z, algLipAvg 1 xHalf - z⟫_ℝ ≤ ‖x 0 - z‖ ^ 2 / (2 * eta * (1 : ℝ)) +
          (4 * eta * 7 ^ 2 + 2 * (3 + eta * 34 + 1) * 7) / (1 : ℝ)) ∧
      (∀ i, smoothedBallG (d := 2) i (algLipAvg 1 xHalf) ≤
        3 * 1 * 34 / 1 + 1 * 34 ^ 2 / (4 * 1 ^ 2)) := by
  intro eta x0 v0 xHalf0 r a lam_x lam_h w0 x xHalf v w y A4 B4
  have hshift_norm : ‖WithLp.toLp 2 ![2, (-1 : ℝ)]‖ ≤ 3 :=
    norm_toLp2_le_of_sq_le (by norm_num) (by norm_num)
  have hF : AssumpF activeBoundaryF 4 7 := ⟨by norm_num, fun u _ v _ ↦ by
    simp only [activeBoundaryF, sub_sub_sub_cancel_right]; exact real_inner_self_nonneg,
    continuous_id.sub continuous_const, fun z hz ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hz
      exact (norm_sub_le z _).trans (by linarith)⟩
  have hF3 : AssumpF activeBoundaryF 3 7 := ⟨by norm_num, hF.monotone, hF.continuous, fun z hz ↦
    hF.norm_le (Metric.closedBall_subset_closedBall (by norm_num) hz)⟩
  have hLipF : ∀ u v, ‖activeBoundaryF u - activeBoundaryF v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    simp [activeBoundaryF]
  have hg := smoothedBall_assumpG (d := 2); have hlicq := smoothedBall_assumpLICQ (d := 2) 4
  have hlicq3 := smoothedBall_assumpLICQ (d := 2) 3
  have hx0_sq : ‖x0‖ ^ 2 = 1 := by dsimp only [x0]; rw [norm_sq_toLp2]; norm_num
  have hgx0 : smoothedBallG (d := 2) 0 x0 = 0 := by rw [smoothedBallG_apply, hx0_sq]; norm_num
  have hgradx0 : smoothedBallGradG 0 x0 = WithLp.toLp 2 ![1 / Real.sqrt 2, 0] := by
    rw [smoothedBallGradG_apply, hx0_sq]; ext i; fin_cases i <;> simp [x0, one_div]; norm_num
  have hv0_line : 1 * smoothedBallG (d := 2) 0 x0 + ⟪smoothedBallGradG 0 x0, v0⟫_ℝ = 0 := by
    rw [hgx0, hgradx0, inner_toLp2_left]; simp [v0]
  have hstat_x : v0 + activeBoundaryF x0 + ∑ i : Fin 1, lam_x i • smoothedBallGradG i x0 = 0 := by
    rw [Fin.sum_univ_one, hgradx0]; ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        v0, activeBoundaryF, x0, lam_x]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [h2]; norm_num
    · simp [v0, activeBoundaryF, x0, lam_x]
  have hv0_exact : IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34
      x0 v0 := by
    refine ⟨⟨fun i _ ↦ by fin_cases i; exact hv0_line.le,
      norm_toLp2_le_of_sq_le (by norm_num) (by norm_num)⟩, fun u hu ↦ ?_⟩
    have hu0 : u 0 ≤ 0 := by
      have h1 := hu.1 0 hgx0.ge
      rw [hgx0, mul_zero, zero_add, hgradx0, inner_toLp2_left, zero_mul, add_zero] at h1
      exact nonpos_of_mul_nonpos_right h1 (by positivity : 0 < 1 / Real.sqrt 2)
    have hv0F : v0 + activeBoundaryF x0 = WithLp.toLp 2 ![-1, 0] := by
      ext i; fin_cases i <;> simp [v0, activeBoundaryF, x0]; norm_num
    have huF : u + activeBoundaryF x0 = WithLp.toLp 2 ![u 0 - 1, u 1 + 1] := by
      ext i; fin_cases i <;> simp [activeBoundaryF, x0]; ring
    rw [hv0F, huF, norm_sq_toLp2, norm_sq_toLp2]; nlinarith [sq_nonneg (u 1 + 1)]
  have hxh_eq : xHalf0 = WithLp.toLp 2 ![1, -eta] := by
    ext i; fin_cases i <;> simp [xHalf0, x0, v0]
  have hxh_sq : ‖xHalf0‖ ^ 2 = 1 + eta ^ 2 := by rw [hxh_eq, norm_sq_toLp2]; ring
  have hr_eq : Real.sqrt (1 + ‖xHalf0‖ ^ 2) = r := by rw [hxh_sq]; dsimp only [r]; ring_nf
  have hr_gt : Real.sqrt 2 < r := by
    dsimp only [r, eta]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  have hr_sq : r ^ 2 = 2 + eta ^ 2 := Real.sq_sqrt (by dsimp only [eta]; positivity)
  have hgxh : smoothedBallG (d := 2) 0 xHalf0 = r - Real.sqrt 2 := by
    rw [smoothedBallG_apply, hr_eq]
  have ha_eq : a = WithLp.toLp 2 ![1 / r, -eta / r] := by
    dsimp only [a]; rw [smoothedBallGradG_apply, hr_eq, hxh_eq]
    ext i; fin_cases i <;> simp [div_eq_inv_mul]
  have ha_sq : ‖a‖ ^ 2 = (1 + eta ^ 2) / r ^ 2 := by
    rw [ha_eq, norm_sq_toLp2]; field_simp [hr_pos.ne']
  have hFxh_eq : activeBoundaryF xHalf0 = WithLp.toLp 2 ![-1, 1 - eta] := by
    ext i; fin_cases i <;> simp [activeBoundaryF, hxh_eq] <;> ring
  have haF : ⟪a, activeBoundaryF xHalf0⟫_ℝ = (-1 - eta * (1 - eta)) / r := by
    rw [ha_eq, hFxh_eq, inner_toLp2_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have haF_neg : ⟪a, activeBoundaryF xHalf0⟫_ℝ < 0 := by
    rw [haF]; exact div_neg_of_neg_of_pos (by dsimp only [eta]; norm_num) hr_pos
  have h1e_pos : 0 < 1 + eta ^ 2 := by dsimp only [eta]; positivity
  have hlamh_pos : 0 < lam_h 0 := by
    dsimp only [lam_h]
    have hnum : 0 < (r - Real.sqrt 2) - ⟪a, activeBoundaryF xHalf0⟫_ℝ := by
      linarith [sub_pos.mpr hr_gt]
    positivity
  have hstat_h : w0 + activeBoundaryF xHalf0 +
      ∑ i : Fin 1, lam_h i • smoothedBallGradG i xHalf0 = 0 := by
    rw [Fin.sum_univ_one]; dsimp only [w0, a]; abel
  have hw0_line : 1 * smoothedBallG (d := 2) 0 xHalf0 + ⟪smoothedBallGradG 0 xHalf0, w0⟫_ℝ = 0 := by
    change 1 * smoothedBallG (d := 2) 0 xHalf0 + ⟪a, w0⟫_ℝ = 0
    rw [hgxh]; dsimp only [w0, lam_h]
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha_sq]
    field_simp [hr_pos.ne', h1e_pos.ne']; ring
  have hlamh_le3 : lam_h 0 ≤ 3 := by
    dsimp only [lam_h]; rw [haF, hr_sq]
    have hr_lt2 : r < 3 / 2 := by
      dsimp only [r, eta]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hr_gt1 : 7 / 5 < r := by
      dsimp only [r, eta]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt2_gt : 7 / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_le_iff₀ h1e_pos]
    have hsub_le : (r - Real.sqrt 2) - (-1 - eta * (1 - eta)) / r ≤ 1 := by
      have hdiv_le : (1 + eta * (1 - eta)) / r ≤ (1 + eta * (1 - eta)) / (7 / 5) :=
        div_le_div_of_nonneg_left (by dsimp only [eta]; norm_num) (by norm_num) hr_gt1.le
      have hneg_eq : -((-1 - eta * (1 - eta)) / r) = (1 + eta * (1 - eta)) / r := by ring
      have hnum_val : (1 / 10 : ℝ) + (1 + eta * (1 - eta)) / (7 / 5) ≤ 1 := by
        dsimp only [eta]; norm_num
      linarith
    have hprod_le : ((r - Real.sqrt 2) - (-1 - eta * (1 - eta)) / r) * (2 + eta ^ 2) ≤
        1 * (2 + eta ^ 2) := mul_le_mul_of_nonneg_right hsub_le (by dsimp only [eta]; positivity)
    exact hprod_le.trans (by dsimp only [eta]; norm_num)
  have hw0_norm : ‖w0‖ ≤ 34 := by
    dsimp only [w0]
    have hF_le : ‖-activeBoundaryF xHalf0‖ ≤ 3 := by
      rw [norm_neg, hFxh_eq]; exact norm_toLp2_le_of_sq_le (by norm_num) (by dsimp [eta]; norm_num)
    have ha_le1 : ‖a‖ ≤ 1 := hg.grad_norm_le 0 xHalf0
    calc ‖-activeBoundaryF xHalf0 - lam_h 0 • a‖
        ≤ ‖-activeBoundaryF xHalf0‖ + ‖lam_h 0 • a‖ := norm_sub_le _ _
      _ = ‖-activeBoundaryF xHalf0‖ + lam_h 0 * ‖a‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlamh_pos.le]
      _ ≤ 3 + 3 * 1 := add_le_add hF_le (mul_le_mul hlamh_le3 ha_le1 (norm_nonneg _) (by norm_num))
      _ ≤ 34 := by norm_num
  have hw0_exact : IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34
      xHalf0 w0 := by
    refine ⟨⟨fun i _ ↦ by fin_cases i; exact hw0_line.le, hw0_norm⟩, fun u hu ↦ ?_⟩
    have hu_con := hu.1 0 (by rw [hgxh]; exact (sub_pos.mpr hr_gt).le)
    have hdiff_inner : 0 ≤ ⟪w0 + activeBoundaryF xHalf0, u - w0⟫_ℝ := by
      have hwF_eq : w0 + activeBoundaryF xHalf0 = -(lam_h 0 • a) := by dsimp only [w0]; abel
      rw [hwF_eq, inner_neg_left, real_inner_smul_left]
      have hau : ⟪a, u - w0⟫_ℝ ≤ 0 := by
        rw [inner_sub_right]; change ⟪smoothedBallGradG 0 xHalf0, u⟫_ℝ -
          ⟪smoothedBallGradG 0 xHalf0, w0⟫_ℝ ≤ 0; linarith [hw0_line]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlamh_pos.le hau)
    have hident : ‖(w0 + activeBoundaryF xHalf0) + (u - w0)‖ ^ 2 =
        ‖w0 + activeBoundaryF xHalf0‖ ^ 2 + 2 * ⟪w0 + activeBoundaryF xHalf0, u - w0⟫_ℝ +
          ‖u - w0‖ ^ 2 := norm_add_sq_real _ _
    rw [show (w0 + activeBoundaryF xHalf0) + (u - w0) = u + activeBoundaryF xHalf0 by abel]
      at hident
    linarith [sq_nonneg ‖u - w0‖]
  have hv0_ne_w0 : v0 ≠ w0 := fun heq ↦ by
    have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    have hv0_1 : v0 1 = -1 := by simp [v0]
    have hw0_1 : w0 1 = -(1 - eta) + lam_h 0 * (eta / r) := by
      dsimp only [w0]; rw [hFxh_eq, ha_eq]
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have : 0 < eta + lam_h 0 * (eta / r) := by have : 0 < eta := by dsimp only [eta]; norm_num
                                               positivity
    linarith
  have hx0_feas : x0 ∈ feasibleSet (smoothedBallG (d := 2)) := by
    rw [mem_feasibleSet_iff]; intro i; fin_cases i; exact hgx0.le
  have hx0_ball3 : x0 ∈ Metric.closedBall 0 3 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.sqrt_le_sqrt (by rw [hx0_sq]; norm_num : ‖x0‖ ^ 2 ≤ (3 : ℝ) ^ 2)).trans_eq'
      (Real.sqrt_sq (norm_nonneg x0)) |>.trans_eq (Real.sqrt_sq (by norm_num))
  have hxh_ball3 : xHalf0 ∈ Metric.closedBall 0 3 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.sqrt_le_sqrt (by rw [hxh_sq]; dsimp [eta]; norm_num : ‖xHalf0‖ ^ 2 ≤ (3 : ℝ) ^ 2))
      |>.trans_eq' (Real.sqrt_sq (norm_nonneg xHalf0)) |>.trans_eq (Real.sqrt_sq (by norm_num))
  have hshared0 : ∃ (S : Finset (Fin 1)) (lx lh : Fin 1 → ℝ),
      (∀ i, 0 ≤ lx i ∧ 0 ≤ lh i) ∧ (∀ i ∉ S, lx i = 0 ∧ lh i = 0) ∧
      (∀ i ∈ S, 0 ≤ smoothedBallG (d := 2) i x0 ∧ 0 ≤ smoothedBallG (d := 2) i xHalf0 ∧
        1 * smoothedBallG (d := 2) i x0 + ⟪smoothedBallGradG i x0, v0⟫_ℝ = 0 ∧
        1 * smoothedBallG (d := 2) i xHalf0 + ⟪smoothedBallGradG i xHalf0, w0⟫_ℝ = 0) ∧
      v0 + activeBoundaryF x0 + ∑ i, lx i • smoothedBallGradG i x0 = 0 ∧
      w0 + activeBoundaryF xHalf0 + ∑ i, lh i • smoothedBallGradG i xHalf0 = 0 :=
    ⟨{0}, lam_x, lam_h, fun i ↦ by fin_cases i; exact ⟨by dsimp [lam_x]; positivity, hlamh_pos.le⟩,
      fun i hi ↦ by fin_cases i; exact absurd (Finset.mem_singleton_self 0) hi,
      fun i _ ↦ by obtain rfl : i = 0 := Fin.eq_zero i
                   exact ⟨hgx0.ge, by rw [hgxh]; exact (sub_pos.mpr hr_gt).le, hv0_line, hw0_line⟩,
      hstat_x, hstat_h⟩
  have h34 : (4 : ℝ) * 7 + 2 * 1 * 3 = 34 := by norm_num
  have hlip3 := lem_qp_lip_repaired_of_isExactQP hF3 hg hlicq3 hLipF zero_le_one one_pos
    (by norm_num) hx0_ball3 hxh_ball3 (h34.symm ▸ hv0_exact) (h34.symm ▸ hw0_exact) hshared0
  have hlip_bound : ‖v0 - w0‖ ≤ (3 / 2) * (A4 + B4) * ‖x0 - xHalf0‖ := by
    refine hlip3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    dsimp only [A4, B4]; have : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
    gcongr <;> norm_num
  have heps7 : (0 : ℝ) ≤ 7 ^ 2 / (1 : ℕ) ^ 2 := by norm_num
  have hrun : IsAlgLipRun activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 3 7 34 1 eta 1
      x xHalf y v w := ⟨by simpa [x] using hx0_feas,
    fun t ht ↦ by
      rw [Nat.lt_one_iff.mp ht]; simpa [x, v] using hv0_exact.isApproxQP.mono_eps heps7,
    fun t ht ↦ by rw [Nat.lt_one_iff.mp ht]; simp [xHalf, x, v, xHalf0],
    fun t ht ↦ by
      rw [Nat.lt_one_iff.mp ht]; simpa [xHalf, w] using hw0_exact.isApproxQP.mono_eps heps7,
    fun t ht ↦ by rw [Nat.lt_one_iff.mp ht]; simp [y, x, w],
    fun t ht ↦ by rw [Nat.lt_one_iff.mp ht]; simp [x, y]⟩
  have hshared_run : ∀ t < 1, ∃ (S : Finset (Fin 1)) (vStar wStar : EuclideanSpace ℝ (Fin 2))
      (lx lh : Fin 1 → ℝ),
      IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34 (x t) vStar ∧
      IsExactQP activeBoundaryF (smoothedBallG (d := 2)) smoothedBallGradG 1 34 (xHalf t) wStar ∧
      (∀ i, 0 ≤ lx i ∧ 0 ≤ lh i) ∧ (∀ i ∉ S, lx i = 0 ∧ lh i = 0) ∧
      (∀ i ∈ S, 0 ≤ smoothedBallG (d := 2) i (x t) ∧ 0 ≤ smoothedBallG (d := 2) i (xHalf t) ∧
        1 * smoothedBallG (d := 2) i (x t) + ⟪smoothedBallGradG i (x t), vStar⟫_ℝ = 0 ∧
        1 * smoothedBallG (d := 2) i (xHalf t) + ⟪smoothedBallGradG i (xHalf t), wStar⟫_ℝ = 0) ∧
      vStar + activeBoundaryF (x t) + ∑ i, lx i • smoothedBallGradG i (x t) = 0 ∧
      wStar + activeBoundaryF (xHalf t) + ∑ i, lh i • smoothedBallGradG i (xHalf t) = 0 := by
    intro t ht; rw [Nat.lt_one_iff.mp ht]
    obtain ⟨S, lx, lh, hnn, hsupp, hact, hsx, hsh⟩ := hshared0
    exact ⟨S, v0, w0, lx, lh, hv0_exact, hw0_exact, hnn, hsupp, hact, hsx, hsh⟩
  have heta_le : eta ≤ 1 / (8 * ((3 / 2) * (A4 + B4))) := by
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
    have hAB_le : A4 + B4 ≤ 60 := by
      dsimp only [A4, B4]; rw [show Real.sqrt (1 : ℕ) = 1 by norm_num,
        show (1 : ℝ) * 1 * (2 * 1 * 4 + 7) / (1 / Real.sqrt 2) = 15 * Real.sqrt 2 by
          simp [one_div]; norm_num,
        show (1 : ℝ) * (1 * (2 * 1 * 4 + 2 * 7) + 1 * 1) / (1 / Real.sqrt 2) = 23 * Real.sqrt 2 by
          simp [one_div]; norm_num]; linarith
    have hAB_pos : 0 < A4 + B4 := by dsimp only [A4, B4]; positivity
    rw [le_div_iff₀' (by positivity)]
    have : 8 * ((3 / 2) * (A4 + B4)) * eta ≤ 8 * ((3 / 2) * 60) * eta := by dsimp [eta]; linarith
    dsimp only [eta] at this ⊢; linarith
  have heta_pos : 0 < eta := by dsimp only [eta]; norm_num
  have hopt := thm_lip_opt_of_shared_support hF hg hlicq hLipF one_pos (by norm_num) one_pos
    (by norm_num) (by dsimp only [eta]; norm_num) heta_pos (by dsimp only [eta]; norm_num) le_rfl
    heta_le hrun hshared_run
  exact ⟨Finset.singleton_nonempty 0, by dsimp [lam_x]; positivity, hlamh_pos, hv0_ne_w0,
    hF, hLipF, hg, hlicq, hv0_exact, hw0_exact, hrun, hlip_bound,
    fun z hz ↦ by simpa only [Nat.cast_one] using hopt z hz,
    (thm_lip_feas_feasible hg one_pos le_rfl hrun).1⟩

end LowerBoundAndWitness

end Papers.arxiv_2609_32981
end
