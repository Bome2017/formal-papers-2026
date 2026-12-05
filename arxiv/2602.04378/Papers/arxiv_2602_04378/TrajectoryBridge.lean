module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_04378.ExactLineSearch
public import Papers.arxiv_2602_04378.PhaseSpace

import Mathlib.Tactic.Positivity

/-!
# Phase-Space Trajectory Bridge and Angle Reconstruction on Euclidean Balls

We connect exact line-search Frank-Wolfe trajectories on `Metric.closedBall 0 1` for
`ballTargetObj p` (`‖p‖ = 1`) to the planar `(r, s)` forward dynamical system `forwardMap` on
`forwardDomain` in `Papers.arxiv_2602_04378.PhaseSpace`:

- **Residual contraction ratios**: one-step contraction `ballOneStepContraction` and trajectory
  contraction `ballContraction p x t = r_{t + 1} / r_t`, with admissibility
  `(r_t, s_t) ∈ forwardDomain` whenever `0 < r_{t + 1}` (and for every feasible `x ≠ p`).
- **Two-step residual and forward-map recurrences**: exact second-order residual recurrence for
  `r_{t + 2}²` in terms of `(r_t, r_{t + 1})`, contraction recurrence for `s_{t + 1}²`, exact
  one-step realization `(r_{t + 1}, s_{t + 1}) = forwardMap (r_t, s_t)`, multi-step `forwardMap^[k]`
  tracking, and jump-regime bounds (`1 / (1 + r_t)² < s_t` and `s_{t + 1} < s_t` when
  `s_{t + 1} < 1 / 2` and `r_t < √2 - 1`).
- **Phase-space reconstruction**: explicit realization of any `(r, s) ∈ forwardDomain` by a
  feasible point `x ∈ Metric.closedBall 0 1` (`x ≠ p`) in any orthonormal `(p, q)` plane and in
  `EuclideanSpace ℝ (Fin d)` for every `2 ≤ d`.

## Main declarations

- **Contraction ratios & domain**: `Papers.arxiv_2602_04378.ballContraction`,
  `Papers.arxiv_2602_04378.ballOneStepContraction`,
  `Papers.arxiv_2602_04378.ballResidual_oneStepContraction_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_mem_forwardDomain`.
- **Forward recurrences & tracking**:
  `Papers.arxiv_2602_04378.ballResidual_succ_eq_mul_ballContraction`,
  `Papers.arxiv_2602_04378.ballContraction_succ_sq_eq`,
  `Papers.arxiv_2602_04378.ballResidual_succ_succ_sq_eq`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_succ_eq`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_eq_forwardMap_iterate`.
- **Jump regime & reconstruction**:
  `Papers.arxiv_2602_04378.one_div_add_sq_lt_ballContraction_of_lt_half`,
  `Papers.arxiv_2602_04378.ballContraction_succ_lt_of_lt_half`,
  `Papers.arxiv_2602_04378.exists_mem_closedBall_reconstruct_of_orthogonal`,
  `Papers.arxiv_2602_04378.exists_unit_orthogonal_euclideanSpace`,
  `Papers.arxiv_2602_04378.exists_mem_closedBall_reconstruct_of_mem_forwardDomain`.

## Source correspondence

Anchored to `main.tex` (Section 3) and
`appendix.tex` (Appendix B):
- `\label{prop:forward dynamics}`, `\label{eq:forward-dynamics}`:
  `Papers.arxiv_2602_04378.ballContraction`, `Papers.arxiv_2602_04378.ballOneStepContraction`,
  `Papers.arxiv_2602_04378.ballResidual_oneStepContraction_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.ballResidual_succ_eq_mul_ballContraction`,
  `Papers.arxiv_2602_04378.ballContraction_succ_sq_eq`,
  `Papers.arxiv_2602_04378.ballResidual_succ_succ_sq_eq`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_succ_eq`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_eq_forwardMap_iterate`,
  `Papers.arxiv_2602_04378.ballResidual_ballContraction_mem_forwardDomain`.
- `\label{prop:jump}`:
  `Papers.arxiv_2602_04378.one_div_add_sq_lt_ballContraction_of_lt_half`,
  `Papers.arxiv_2602_04378.ballContraction_succ_lt_of_lt_half`.
- `\label{lem:reconstruct theta}`:
  `Papers.arxiv_2602_04378.exists_mem_closedBall_reconstruct_of_orthogonal`,
  `Papers.arxiv_2602_04378.exists_unit_orthogonal_euclideanSpace`,
  `Papers.arxiv_2602_04378.exists_mem_closedBall_reconstruct_of_mem_forwardDomain`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04378

open Optimization Metric Set
open scoped InnerProductSpace

/-! ### Phase-space forward dynamics, jump characterization, and angle reconstruction -/

section TrajectoryContractionNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Trajectory residual contraction factor `s_t = r_{t + 1} / r_t`. -/
def ballContraction (p : E) (x : ℕ → E) (t : ℕ) : ℝ :=
  ballResidual p (x (t + 1)) / ballResidual p (x t)

/-- Definitional unfolding of `ballContraction`. -/
theorem ballContraction_def (p : E) (x : ℕ → E) (t : ℕ) :
    ballContraction p x t = ballResidual p (x (t + 1)) / ballResidual p (x t) := by
  unfold ballContraction
  rfl

end TrajectoryContractionNormed

section ForwardDynamicsAndReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step residual contraction ratio `s = ‖ballExactFWStep p x - p‖ / ‖x - p‖`. -/
def ballOneStepContraction (p x : E) : ℝ :=
  ballResidual p (ballExactFWStep p x) / ballResidual p x

/-- Definitional unfolding of `ballOneStepContraction`. -/
theorem ballOneStepContraction_def (p x : E) :
    ballOneStepContraction p x =
      ballResidual p (ballExactFWStep p x) / ballResidual p x := by
  unfold ballOneStepContraction
  rfl

@[simp, grind =]
theorem ballOneStepContraction_self (p : E) : ballOneStepContraction p p = 0 := by
  simp [ballOneStepContraction_def]

/-- Every feasible non-optimal point `x ∈ Metric.closedBall 0 1` (`x ≠ p`, `‖p‖ = 1`) maps to an
admissible residual-contraction pair `(ballResidual p x, ballOneStepContraction p x) ∈
forwardDomain`. -/
theorem ballResidual_oneStepContraction_mem_forwardDomain {p x : E} (hp : ‖p‖ = 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hne : x ≠ p) :
    (ballResidual p x, ballOneStepContraction p x) ∈ forwardDomain := by
  set r := ballResidual p x
  set s := ballOneStepContraction p x
  have hr_pos : 0 < r := ballResidual_pos_iff.2 hne
  have hr_le_two : r ≤ 2 := ballResidual_le_two hp hx
  have hs_nonneg : 0 ≤ s := div_nonneg (ballResidual_nonneg p _) hr_pos.le
  have hs_le_inv : s ≤ 1 / (1 + r) := by
    dsimp only [s]
    rw [ballOneStepContraction_def, div_le_iff₀ hr_pos]
    have hle := ballResidual_ballExactFWStep_le hp x
    dsimp only [r] at hr_pos ⊢
    rwa [div_eq_mul_one_div, mul_comm] at hle
  rw [mem_forwardDomain_iff]
  by_cases hr1 : r ≤ 1
  · exact Or.inl ⟨hr_pos, hr1, hs_nonneg, hs_le_inv⟩
  · push Not at hr1
    refine Or.inr ⟨hr1, hr_le_two, hs_nonneg, ?_⟩
    rw [Real.le_sqrt hs_nonneg (by linarith)]
    have hs_sq : s ^ 2 =
        (1 - ballPolarCos p x ^ 2) /
          ((r + 1) ^ 2 + 2 * (r + 1) * ballPolarCos p x + 1) := by
      dsimp only [s, r]
      have hden_pos := ballExactStepSize_denom_pos hp hne
      have hden_ne :
          (ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1 ≠ 0 :=
        by linarith
      have hr_ne : ballResidual p x ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
      rw [ballOneStepContraction_def, div_pow, ballResidual_ballExactFWStep_sq hp hne,
        div_div, mul_comm _ (ballResidual p x ^ 2),
        mul_div_mul_left _ _ hr_ne]
    rw [hs_sq]
    have hden_pos :
        0 < (r + 1) ^ 2 + 2 * (r + 1) * ballPolarCos p x + 1 := by
      linarith [ballExactStepSize_denom_pos hp hne]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hθ_hi : ballPolarCos p x ≤ -(1 / 2) * r :=
      (ballPolarCos_mem_Icc_neg_half_residual hp hx hne).2
    have hident :
        (2 - r) * ((r + 1) ^ 2 + 2 * (r + 1) * ballPolarCos p x + 1) -
            (1 - ballPolarCos p x ^ 2) * 4 =
          (-2 * ballPolarCos p x - r) * (r ^ 2 - 2 - 2 * ballPolarCos p x) := by ring
    have hfac1 : 0 ≤ -2 * ballPolarCos p x - r := by linarith
    have hfac2 : 0 ≤ r ^ 2 - 2 - 2 * ballPolarCos p x := by
      have hr_prod : 0 ≤ (r - 1) * (r + 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith [mul_nonneg hfac1 hfac2]

/-- Residual update identity `r_{t + 1} = s_t * r_t` whenever `0 < r_{t + 1}` along an exact
line-search Frank-Wolfe trajectory (`‖p‖ = 1`). -/
theorem ballResidual_succ_eq_mul_ballContraction {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1))) :
    ballResidual p (x (t + 1)) = ballContraction p x t * ballResidual p (x t) := by
  have hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) 0
  have hstep := (isExactLineSearchFW_ball_iff hp hx₀).1 hfw t
  have hxt_ne : x t ≠ p := by
    intro hxt
    rw [hstep, hxt, ballExactFWStep_self, ballResidual_self] at hr1
    exact lt_irrefl 0 hr1
  have hr0 : 0 < ballResidual p (x t) := ballResidual_pos_iff.2 hxt_ne
  rw [ballContraction_def, div_mul_cancel₀ _ hr0.ne']

/-- **Forward contraction recurrence.** Along an exact line-search Frank-Wolfe trajectory on
`Metric.closedBall 0 1` (`‖p‖ = 1`), whenever `0 < ballResidual p (x (t + 1))`,
`s_{t + 1}² = (1 - (1 + r_t)² s_t²) / (2 - 2 s_t - (2 + r_t) r_t s_t²)`. -/
theorem ballContraction_succ_sq_eq {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1))) :
    ballContraction p x (t + 1) ^ 2 =
      (1 - (1 + ballResidual p (x t)) ^ 2 * ballContraction p x t ^ 2) /
        (2 - 2 * ballContraction p x t -
          (2 + ballResidual p (x t)) * ballResidual p (x t) * ballContraction p x t ^ 2) := by
  have hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) 0
  have hstep := (isExactLineSearchFW_ball_iff hp hx₀).1 hfw
  have hx1_ne : x (t + 1) ≠ p := ballResidual_pos_iff.1 hr1
  have hx0_ne : x t ≠ p := by
    intro hxt
    rw [hstep t, hxt, ballExactFWStep_self] at hx1_ne
    exact hx1_ne rfl
  have hr0 : 0 < ballResidual p (x t) := ballResidual_pos_iff.2 hx0_ne
  have hθ1 : ballPolarCos p (x (t + 1)) =
      -(1 + ballResidual p (x t)) * ballContraction p x t := by
    have hcos := ballPolarCos_ballExactFWStep hp hx0_ne (hstep t ▸ hx1_ne)
    rw [← hstep t] at hcos
    rw [hcos, ballContraction_def]
    field_simp [hr0.ne']
    ring
  have hr1_eq : ballResidual p (x (t + 1)) = ballContraction p x t * ballResidual p (x t) :=
    ballResidual_succ_eq_mul_ballContraction hp hfw hr1
  have hr2_sq := ballResidual_ballExactFWStep_sq hp hx1_ne
  rw [← hstep (t + 1)] at hr2_sq
  rw [ballContraction_def, div_pow, hr2_sq]
  have hden_pos := ballExactStepSize_denom_pos hp hx1_ne
  have hden_ne :
      (ballResidual p (x (t + 1)) + 1) ^ 2 +
        2 * (ballResidual p (x (t + 1)) + 1) * ballPolarCos p (x (t + 1)) + 1 ≠ 0 := by linarith
  have hdiv :
      ballResidual p (x (t + 1)) ^ 2 * (1 - ballPolarCos p (x (t + 1)) ^ 2) /
          ((ballResidual p (x (t + 1)) + 1) ^ 2 +
            2 * (ballResidual p (x (t + 1)) + 1) * ballPolarCos p (x (t + 1)) + 1) /
          ballResidual p (x (t + 1)) ^ 2 =
        (1 - ballPolarCos p (x (t + 1)) ^ 2) /
          ((ballResidual p (x (t + 1)) + 1) ^ 2 +
            2 * (ballResidual p (x (t + 1)) + 1) * ballPolarCos p (x (t + 1)) + 1) := by
    field_simp [hden_ne, (sq_pos_of_pos hr1).ne']
  rw [hdiv, hθ1, hr1_eq]
  congr 1 <;> ring

/-- **Explicit two-step residual recurrence.** Along an exact line-search Frank-Wolfe trajectory
on `Metric.closedBall 0 1` (`‖p‖ = 1`), whenever `0 < ballResidual p (x (t + 1))`,
`r_{t + 2}² = r_{t + 1}² (1 - ((1 + r_t)² / r_t²) r_{t + 1}²) /
(2 - (2 / r_t) r_{t + 1} - ((2 + r_t) / r_t) r_{t + 1}²)`. -/
theorem ballResidual_succ_succ_sq_eq {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1))) :
    ballResidual p (x (t + 2)) ^ 2 =
      ballResidual p (x (t + 1)) ^ 2 *
          (1 - (1 + ballResidual p (x t)) ^ 2 / ballResidual p (x t) ^ 2 *
            ballResidual p (x (t + 1)) ^ 2) /
        (2 - 2 / ballResidual p (x t) * ballResidual p (x (t + 1)) -
          (2 + ballResidual p (x t)) / ballResidual p (x t) *
            ballResidual p (x (t + 1)) ^ 2) := by
  have hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) 0
  have hstep := (isExactLineSearchFW_ball_iff hp hx₀).1 hfw t
  have hx0_ne : x t ≠ p := by
    intro hxt
    rw [hstep, hxt, ballExactFWStep_self, ballResidual_self] at hr1
    exact lt_irrefl 0 hr1
  have hr0 : 0 < ballResidual p (x t) := ballResidual_pos_iff.2 hx0_ne
  have hcs := ballContraction_succ_sq_eq hp hfw hr1
  rw [ballContraction_def, ballContraction_def, div_pow, div_pow] at hcs
  have hr2_sq : ballResidual p (x (t + 2)) ^ 2 =
      ballResidual p (x (t + 1)) ^ 2 *
        (ballResidual p (x (t + 2)) ^ 2 / ballResidual p (x (t + 1)) ^ 2) := by
    field_simp [hr1.ne']
  rw [hr2_sq, hcs, ← mul_div_assoc]
  congr 1
  · congr 1
    ring
  · field_simp [hr0.ne']

/-- Exact one-step phase-space realization `(r_{t + 1}, s_{t + 1}) = forwardMap (r_t, s_t)` along
an exact line-search Frank-Wolfe trajectory (`‖p‖ = 1`) whenever `0 < r_{t + 1}`. -/
theorem ballResidual_ballContraction_succ_eq {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1))) :
    (ballResidual p (x (t + 1)), ballContraction p x (t + 1)) =
      forwardMap (ballResidual p (x t), ballContraction p x t) := by
  ext
  · rw [forwardMap_fst, mul_comm]
    exact ballResidual_succ_eq_mul_ballContraction hp hfw hr1
  · rw [forwardMap_snd]
    have hs1_nn : 0 ≤ ballContraction p x (t + 1) :=
      div_nonneg (ballResidual_nonneg p _) hr1.le
    have hsq := ballContraction_succ_sq_eq hp hfw hr1
    have h1 : (1 + ballResidual p (x t)) ^ 2 = (ballResidual p (x t) + 1) ^ 2 := by ring
    rw [← h1, ← hsq, Real.sqrt_sq hs1_nn]

/-- Multi-step tracking of `forwardMap^[k]` by `(ballResidual p (x k), ballContraction p x k)`
whenever `x 0 ≠ p` and `(forwardMap^[k] p₀).2 > 0` for all `k < N`. -/
theorem ballResidual_ballContraction_eq_forwardMap_iterate {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    (hx₀_ne : x 0 ≠ p) {p₀ : ℝ × ℝ}
    (hp₀ : (ballResidual p (x 0), ballContraction p x 0) = p₀) {N : ℕ}
    (hs_pos : ∀ k < N, 0 < (forwardMap^[k] p₀).2) {k : ℕ} (hk : k ≤ N) :
    (ballResidual p (x k), ballContraction p x k) = forwardMap^[k] p₀ := by
  suffices hboth :
      0 < ballResidual p (x k) ∧
        (ballResidual p (x k), ballContraction p x k) = forwardMap^[k] p₀ from hboth.2
  induction k with
  | zero =>
    exact ⟨ballResidual_pos_iff.2 hx₀_ne, by simpa using hp₀⟩
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hrk, heqk⟩ := ih hk_lt.le
    have hsk_pos : 0 < ballContraction p x k := by
      have h2 : ballContraction p x k = (forwardMap^[k] p₀).2 :=
        congrArg Prod.snd heqk
      rw [h2]
      exact hs_pos k hk_lt
    have hrk1 : 0 < ballResidual p (x (k + 1)) := by
      rw [ballContraction_def] at hsk_pos
      exact (div_pos_iff_of_pos_right hrk).1 hsk_pos
    refine ⟨hrk1, ?_⟩
    rw [Function.iterate_succ_apply', ← heqk]
    exact ballResidual_ballContraction_succ_eq hp hfw hrk1

/-- Trajectory membership `(r_t, s_t) ∈ forwardDomain` along an exact line-search Frank-Wolfe
trajectory (`‖p‖ = 1`) whenever `0 < r_{t + 1}`. -/
theorem ballResidual_ballContraction_mem_forwardDomain {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1))) :
    (ballResidual p (x t), ballContraction p x t) ∈ forwardDomain := by
  have hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) 0
  have hstep := (isExactLineSearchFW_ball_iff hp hx₀).1 hfw t
  have hxt_mem : x t ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) t
  have hxt_ne : x t ≠ p := by
    intro hxt
    rw [hstep, hxt, ballExactFWStep_self, ballResidual_self] at hr1
    exact lt_irrefl 0 hr1
  have hcs_eq : ballContraction p x t = ballOneStepContraction p (x t) := by
    rw [ballContraction_def, hstep, ballOneStepContraction_def]
  rw [hcs_eq]
  exact ballResidual_oneStepContraction_mem_forwardDomain hp hxt_mem hxt_ne

/-- **Jump characterization along Frank-Wolfe trajectories (part 1).** If `0 < r_{t + 1}` and
`s_{t + 1} < 1 / 2`, then `1 / (1 + r_t)² < s_t`. -/
theorem one_div_add_sq_lt_ballContraction_of_lt_half {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1)))
    (hlt : ballContraction p x (t + 1) < 1 / 2) :
    1 / (1 + ballResidual p (x t)) ^ 2 < ballContraction p x t := by
  have hmem := ballResidual_ballContraction_mem_forwardDomain hp hfw hr1
  have hmap_lt : (forwardMap (ballResidual p (x t), ballContraction p x t)).2 < 1 / 2 := by
    rw [← ballResidual_ballContraction_succ_eq hp hfw hr1]
    exact hlt
  exact lt_of_forwardMap_snd_lt_half hmem hmap_lt

/-- **Jump characterization along Frank-Wolfe trajectories (part 2).** If `0 < r_{t + 1}`,
`s_{t + 1} < 1 / 2`, and `r_t < √2 - 1`, then `s_{t + 1} < s_t`. -/
theorem ballContraction_succ_lt_of_lt_half {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hr1 : 0 < ballResidual p (x (t + 1)))
    (hlt : ballContraction p x (t + 1) < 1 / 2)
    (hr_lt : ballResidual p (x t) < Real.sqrt 2 - 1) :
    ballContraction p x (t + 1) < ballContraction p x t := by
  have hmem := ballResidual_ballContraction_mem_forwardDomain hp hfw hr1
  have hmap_eq := ballResidual_ballContraction_succ_eq hp hfw hr1
  have hmap_lt : (forwardMap (ballResidual p (x t), ballContraction p x t)).2 < 1 / 2 := by
    rw [← hmap_eq]
    exact hlt
  have hgt := snd_gt_forwardMap_snd_of_lt_half hmem hmap_lt hr_lt
  rwa [← hmap_eq] at hgt

private lemma exists_polarCos_reconstruct_of_mem_forwardDomain {rs : ℝ × ℝ}
    (hrs : rs ∈ forwardDomain) :
    ∃ θ ∈ Set.Icc (-1 : ℝ) (-rs.1 / 2),
      1 - θ ^ 2 = rs.2 ^ 2 * ((rs.1 + 1) ^ 2 + 2 * (rs.1 + 1) * θ + 1) := by
  set r := rs.1
  set s := rs.2
  have hs_nn : 0 ≤ s := snd_nonneg_of_mem_forwardDomain hrs
  have hs_inv : s ≤ 1 / (1 + r) := snd_le_inv_add_one_of_mem_forwardDomain hrs
  have hs_lt1 : s < 1 := snd_lt_one_of_mem_forwardDomain hrs
  have hr_pos : 0 < r := fst_pos_of_mem_forwardDomain hrs
  have hr1_pos : 0 < 1 + r := by linarith
  have hr1_nn : 0 ≤ r + 1 := by linarith
  have hmul_le1 : s * (1 + r) ≤ 1 := (le_div_iff₀ hr1_pos).1 hs_inv
  have hfac1 : 0 ≤ 1 - s ^ 2 := by
    have hsq : s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs_nn hs_lt1.le 2
    linarith
  have hfac2 : 0 ≤ 1 - s ^ 2 * (1 + r) ^ 2 := by
    have hsq : (s * (1 + r)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le1 2
    linarith
  set Δ := (1 - s ^ 2) * (1 - s ^ 2 * (1 + r) ^ 2)
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hfac1 hfac2
  set θ := -s ^ 2 * (r + 1) - Real.sqrt Δ
  refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
  · have hrhs_nn : 0 ≤ 1 - s ^ 2 * (r + 1) := by nlinarith
    have hsqrt_le : Real.sqrt Δ ≤ 1 - s ^ 2 * (r + 1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨hrhs_nn, ?_⟩
      have hid : (1 - s ^ 2 * (r + 1)) ^ 2 - Δ = s ^ 2 * r ^ 2 := by
        dsimp only [Δ]; ring
      nlinarith [sq_nonneg (s * r)]
    dsimp only [θ]
    linarith
  · suffices hle : r / 2 - s ^ 2 * (r + 1) ≤ Real.sqrt Δ by
      dsimp only [θ]
      linarith
    by_cases hsign : r / 2 - s ^ 2 * (r + 1) ≤ 0
    · exact hsign.trans (Real.sqrt_nonneg _)
    · push Not at hsign
      have h4s : 4 * s ^ 2 + r ≤ 2 := by
        rcases mem_forwardDomain_iff.1 hrs with ⟨_, hr_le1, _, _⟩ | ⟨_, hr_le2, _, hs_up⟩
        · have h1 : 4 * s ^ 2 * (r + 1) < 2 * r := by linarith
          have h2 : 2 * r ≤ (2 - r) * (r + 1) := by
            have hprod : 0 ≤ (1 - r) * (r + 2) := mul_nonneg (by linarith) (by linarith)
            nlinarith
          have h3 : 4 * s ^ 2 * (r + 1) < (2 - r) * (r + 1) := h1.trans_le h2
          have h4 : 4 * s ^ 2 < 2 - r := lt_of_mul_lt_mul_right h3 hr1_nn
          linarith
        · have hsq_le : s ^ 2 ≤ (2 - r) / 4 := by
            have h' := pow_le_pow_left₀ hs_nn hs_up 2
            rwa [Real.sq_sqrt (by linarith)] at h'
          linarith
      rw [Real.le_sqrt hsign.le hΔ_nn]
      have hid : Δ - (r / 2 - s ^ 2 * (r + 1)) ^ 2 = (2 - 4 * s ^ 2 - r) * (2 + r) / 4 := by
        dsimp only [Δ]; ring
      have hprod : 0 ≤ (2 - 4 * s ^ 2 - r) * (2 + r) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
  · have hsq_eq : (θ + s ^ 2 * (r + 1)) ^ 2 = Δ := by
      have hneg : θ + s ^ 2 * (r + 1) = -Real.sqrt Δ := by dsimp only [θ]; ring
      rw [hneg, neg_sq, Real.sq_sqrt hΔ_nn]
    dsimp only [Δ] at hsq_eq
    linarith [show (θ + s ^ 2 * (r + 1)) ^ 2 - (1 - s ^ 2) * (1 - s ^ 2 * (1 + r) ^ 2) =
      θ ^ 2 - 1 + s ^ 2 * ((r + 1) ^ 2 + 2 * (r + 1) * θ + 1) by ring]

/-- **Phase-space reconstruction in any orthogonal `(p, q)` plane.**
Given orthonormal vectors `p, q : E` (`‖p‖ = 1`, `‖q‖ = 1`, `⟪p, q⟫_ℝ = 0`) and any admissible
pair `rs ∈ forwardDomain`, there exists a feasible point `x ∈ Metric.closedBall 0 1` with `x ≠ p`,
`ballResidual p x = rs.1`, and `ballOneStepContraction p x = rs.2`. -/
theorem exists_mem_closedBall_reconstruct_of_orthogonal {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {rs : ℝ × ℝ} (hrs : rs ∈ forwardDomain) :
    ∃ x ∈ Metric.closedBall (0 : E) 1,
      x ≠ p ∧ ballResidual p x = rs.1 ∧ ballOneStepContraction p x = rs.2 := by
  obtain ⟨θ, ⟨hθ_lo, hθ_hi⟩, hquad_θ⟩ := exists_polarCos_reconstruct_of_mem_forwardDomain hrs
  set r := rs.1
  set s := rs.2
  have hr_pos : 0 < r := fst_pos_of_mem_forwardDomain hrs
  have hs_nn : 0 ≤ s := snd_nonneg_of_mem_forwardDomain hrs
  have h1mθ_sq : 0 ≤ 1 - θ ^ 2 := by
    have hθ_neg : θ < 0 := by linarith
    have hsq : θ ^ 2 ≤ 1 := by nlinarith
    linarith
  set β := Real.sqrt (1 - θ ^ 2)
  have hθβ : θ ^ 2 + β ^ 2 = 1 := by
    dsimp only [β]
    rw [Real.sq_sqrt h1mθ_sq]
    ring
  let x : E := p + (r * θ) • p + (r * β) • q
  have hxp_sub : x - p = (r * θ) • p + (r * β) • q := by
    dsimp only [x]; abel
  have hres_sq : ‖x - p‖ ^ 2 = r ^ 2 := by
    rw [hxp_sub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hp, hq, real_inner_smul_left, real_inner_smul_right,
      hpq]
    linear_combination r ^ 2 * hθβ
  have hres : ballResidual p x = r := by
    rw [ballResidual_def]
    exact (sq_eq_sq₀ (norm_nonneg (x - p)) hr_pos.le).1 hres_sq
  have hne : x ≠ p := ballResidual_pos_iff.1 (hres ▸ hr_pos)
  have hx_mem : x ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff]
    have hx_comb : x = (1 + r * θ) • p + (r * β) • q := by
      dsimp only [x]; module
    have hx_sq : ‖x‖ ^ 2 = 1 + 2 * r * θ + r ^ 2 := by
      rw [hx_comb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hp, hq, real_inner_smul_left, real_inner_smul_right,
        hpq]
      linear_combination r ^ 2 * hθβ
    have hx_sq_le : ‖x‖ ^ 2 ≤ 1 ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hx_sq_le
  have hcos : ballPolarCos p x = θ := by
    have hqp : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm, hpq]
    have hin : ⟪x - p, p⟫_ℝ = r * θ := by
      rw [hxp_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hp, hqp]
      ring
    rw [ballPolarCos_def, ← ballResidual_def, hres, hin, mul_div_cancel_left₀ _ hr_pos.ne']
  have hcontr : ballOneStepContraction p x = s := by
    have hden_pos : 0 < (r + 1) ^ 2 + 2 * (r + 1) * θ + 1 := by
      have hd := ballExactStepSize_denom_pos hp hne
      rw [hres, hcos] at hd
      linarith
    have hsc_sq : ballOneStepContraction p x ^ 2 = s ^ 2 := by
      rw [ballOneStepContraction_def, div_pow, ballResidual_ballExactFWStep_sq hp hne, hres, hcos,
        hquad_θ, mul_div_assoc, mul_div_cancel_right₀ _ hden_pos.ne',
        mul_div_cancel_left₀ _ (sq_pos_of_pos hr_pos).ne']
    have hsc_nn : 0 ≤ ballOneStepContraction p x :=
      div_nonneg (ballResidual_nonneg p _) (hres ▸ hr_pos.le)
    exact (sq_eq_sq₀ hsc_nn hs_nn).1 hsc_sq
  exact ⟨x, hx_mem, hne, hres, hcontr⟩

/-- In `EuclideanSpace ℝ (Fin d)` with `2 ≤ d`, every unit vector `‖p‖ = 1` admits an orthogonal
unit vector `q` (`‖q‖ = 1` and `⟪p, q⟫_ℝ = 0`). -/
theorem exists_unit_orthogonal_euclideanSpace {d : ℕ} (hd : 2 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1) :
    ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hij : i₁ ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i₀, i₁] at hv
    omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁, hij]
  have hex_w : ∃ w : EuclideanSpace ℝ (Fin d), w ≠ 0 ∧ ⟪p, w⟫_ℝ = 0 := by
    by_cases hw₀ : e₀ - ⟪p, e₀⟫_ℝ • p = 0
    · refine ⟨e₁ - ⟪p, e₁⟫_ℝ • p, ?_, ?_⟩
      · intro hw₁
        have he₀_eq : e₀ = ⟪p, e₀⟫_ℝ • p := sub_eq_zero.1 hw₀
        have he₁_eq : e₁ = ⟪p, e₁⟫_ℝ • p := sub_eq_zero.1 hw₁
        have hc₀ : ⟪p, e₀⟫_ℝ ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at he₀_eq
          rw [he₀_eq, norm_zero] at he₀_norm
          norm_num at he₀_norm
        have hc₁ : ⟪p, e₁⟫_ℝ ≠ 0 := by
          intro h1
          rw [h1, zero_smul] at he₁_eq
          rw [he₁_eq, norm_zero] at he₁_norm
          norm_num at he₁_norm
        have hzero : ⟪e₀, e₁⟫_ℝ = ⟪p, e₀⟫_ℝ * ⟪p, e₁⟫_ℝ := by
          nth_rw 1 [he₀_eq, he₁_eq]
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
          ring
        rw [he₀₁] at hzero
        exact mul_ne_zero hc₀ hc₁ hzero.symm
      · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
        ring
    · refine ⟨e₀ - ⟪p, e₀⟫_ℝ • p, hw₀, ?_⟩
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
      ring
  obtain ⟨w, hw_ne, hpw⟩ := hex_w
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · rw [real_inner_smul_right, hpw, mul_zero]

/-- **Phase-space reconstruction on `EuclideanSpace ℝ (Fin d)`.** For every dimension `2 ≤ d`,
every boundary point `p : EuclideanSpace ℝ (Fin d)` with `‖p‖ = 1`, and every `rs ∈ forwardDomain`,
there exists `x ∈ Metric.closedBall 0 1` with `x ≠ p`, `ballResidual p x = rs.1`, and
`ballOneStepContraction p x = rs.2`. -/
theorem exists_mem_closedBall_reconstruct_of_mem_forwardDomain {d : ℕ} (hd : 2 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1) {rs : ℝ × ℝ} (hrs : rs ∈ forwardDomain) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      x ≠ p ∧ ballResidual p x = rs.1 ∧ ballOneStepContraction p x = rs.2 := by
  obtain ⟨q, hq, hpq⟩ := exists_unit_orthogonal_euclideanSpace hd hp
  exact exists_mem_closedBall_reconstruct_of_orthogonal hp hq hpq hrs

end ForwardDynamicsAndReconstruction

end Papers.arxiv_2602_04378

end

end
