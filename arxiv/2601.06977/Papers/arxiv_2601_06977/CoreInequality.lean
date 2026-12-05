/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengjie Xiong, Yangyang Xu, "Alternating
   Direction Method of Multipliers for nonlinear constrained convex problems and applications to
   distributed resource allocation and constrained machine learning", arXiv:2601.06977 (v2),
   https://arxiv.org/abs/2601.06977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06977.ProblemAndAlgorithm

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core ADMM Inequality and KKT Saddle Bound

Formalizes the subproblem directional optimality inequalities, the core one-step NL-ADMM
Lyapunov inequality (`Lemma 3.1`), and the KKT saddle-point objective lower bound (`Lemma 3.2`)
from Section 3.2 and Section 3.3 of Xiong and Xu (`arXiv:2601.06977v2`).

## Main declarations

* `Papers.arxiv_2601_06977.xSubproblem_ne_top`: finiteness of the primal `x`-iterate objective.
* `Papers.arxiv_2601_06977.xSubproblem_optimality_ineq`: directional optimality inequality for
  the joint `(x, s)` subproblem.
* `Papers.arxiv_2601_06977.ySubproblem_ne_top`: finiteness of the primal `y`-iterate objective.
* `Papers.arxiv_2601_06977.ySubproblem_optimality_ineq`: directional optimality inequality for
  the `y`-subproblem.
* `Papers.arxiv_2601_06977.core_ineq`: one-step NL-ADMM variational inequality (`Lemma 3.1`,
  , ).
* `Papers.arxiv_2601_06977.kkt_saddle_ineq`: KKT Lagrangian saddle inequality (`Lemma 3.2`,
  , ).
* `Papers.arxiv_2601_06977.kkt_obj_lower_bound`: KKT objective lower bound in terms of
  constraint residuals (`main.tex:1276-1284`).

## Source correspondence

Read against `main.tex` (`arXiv:2601.06977v2`):

* Subproblem `(x, s)` optimality inequality (`main.tex:509-600`, ):
  `xSubproblem_ne_top`, `xSubproblem_optimality_ineq`.
* Subproblem `y` optimality inequality (`main.tex:676-694`, ):
  `ySubproblem_ne_top`, `ySubproblem_optimality_ineq`.
* Lemma 3.1 (`main.tex:453-507`, , ): `core_ineq`.
* Lemma 3.2 (`main.tex:916-921`, , ): `kkt_saddle_ineq`.
* KKT objective lower bound (`main.tex:1276-1284`): `kkt_obj_lower_bound`.
-/

public section
noncomputable section

open BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Private Elementary Quadratic and Positive-Part Helpers -/

section Helpers

private theorem le_zero_of_forall_pos_lt_one_le_mul {A C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t < 1 → A ≤ t * C) : A ≤ 0 := by
  by_contra hA
  push Not at hA
  let t : ℝ := min (1 / 2 : ℝ) (A / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hA (by linarith))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ A / (2 * (C + 1)) := min_le_right _ _
  have hAt : A ≤ t * C := h t ht_pos ht_lt_one
  have htC : t * C ≤ (A / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right ht_le hC
  have hdiv : (A / (2 * (C + 1))) * C < A := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

private theorem scalar_max_zero_sq_sub_le (a b t : ℝ) :
    (max (a - t * b) 0) ^ 2 - (max a 0) ^ 2 ≤ -2 * t * (max a 0) * b + t ^ 2 * b ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    rcases le_total (a - t * b) 0 with hat | hat
    · rw [max_eq_right hat]; nlinarith
    · rw [max_eq_left hat]
      have hle : a - t * b ≤ -(t * b) := by linarith
      nlinarith
  · rw [max_eq_left ha]
    rcases le_total (a - t * b) 0 with hat | hat
    · rw [max_eq_right hat]; nlinarith
    · rw [max_eq_left hat]
      have heq : (a - t * b) ^ 2 - a ^ 2 = -2 * t * a * b + t ^ 2 * b ^ 2 := by ring
      linarith

private theorem norm_sq_posPart_sub_smul_sub_le {n : ℕ}
    (w d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖posPart (w - t • d)‖ ^ 2 - ‖posPart w‖ ^ 2 ≤
      -2 * t * ⟪posPart w, d⟫ + t ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, inner_eq_sum, norm_sq_eq_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [posPart_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hi := scalar_max_zero_sq_sub_le (w i) (d i) t
  linarith

private theorem norm_sq_sub_smul_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (t : ℝ) :
    ‖a - t • b‖ ^ 2 - ‖a‖ ^ 2 = -2 * t * ⟪a, b⟫ + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

private theorem inner_eq_half_norm_sq_add_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ⟪a, b⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) := by
  rw [norm_sub_sq_real]
  ring

private theorem mul_inner_le_half_norm_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) (a b : E) :
    β * c * ⟪a, b⟫ ≤ (β / 2) * ‖b‖ ^ 2 + (β / 2) * c ^ 2 * ‖a‖ ^ 2 := by
  have hsq : 0 ≤ ‖b - c • a‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right] at hsq
  have hmul : 0 ≤ (β / 2) * (‖b‖ ^ 2 - 2 * (c * ⟪b, a⟫) + c ^ 2 * ‖a‖ ^ 2) :=
    mul_nonneg (by linarith) hsq
  rw [real_inner_comm] at hmul
  nlinarith

private theorem block_inner_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : γ ≠ 0) (du u u' dY dYk : E) :
    ⟪(1 / γ) • du + dY, (u + du) + (1 - γ) • ((1 / γ) • du) + dYk⟫ -
      ⟪(1 / γ) • du + u, dY⟫ =
      ⟪(1 / γ) • du, u'⟫ + (1 / γ) * ⟪du, (u + du) - u'⟫ +
        (1 / γ) * ⟪du, dYk⟫ + ⟪dY, dYk⟫ -
        (1 / γ) * (1 - 1 / γ) * ‖du‖ ^ 2 := by
  have hu_split : u + du = u' + ((u + du) - u') := by abel
  have h1 : (1 / γ) * ⟪du, u⟫ + (1 / γ) * ‖du‖ ^ 2 =
      (1 / γ) * ⟪du, u'⟫ + (1 / γ) * ⟪du, (u + du) - u'⟫ := by
    rw [← mul_add, ← real_inner_self_eq_norm_sq, ← inner_add_right]
    conv_lhs => rw [hu_split]
    rw [inner_add_right]
    ring
  have h3 : ⟪du, du⟫ = ‖du‖ ^ 2 := real_inner_self_eq_norm_sq du
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h3, real_inner_comm dY du, real_inner_comm dY u]
  have hscal1 : (1 - γ) * (1 / γ * (1 / γ * ‖du‖ ^ 2 + ⟪dY, du⟫)) =
      -(1 / γ) * (1 - 1 / γ) * ‖du‖ ^ 2 + ((1 - γ) * (1 / γ)) * ⟪dY, du⟫ := by
    field_simp; ring
  have hscal2 : ⟪dY, du⟫ + (1 - γ) * (1 / γ) * ⟪dY, du⟫ - (1 / γ) * ⟪dY, du⟫ = 0 := by
    field_simp; ring
  linarith

private theorem isMinOn_ereal_add_coe_ne_top {E : Type*} {f : E → EReal} {q : E → ℝ} {x : E}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_top : ∃ z₀, f z₀ ≠ ⊤)
    (hmin : IsMinOn (fun z ↦ f z + (q z : EReal)) Set.univ x) :
    f x ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf_top
  have h0_ne_top : f x₀ + (q x₀ : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal hx₀ (hf_bot x₀), ← EReal.coe_add]
    exact EReal.coe_ne_top _
  intro htop
  have hle : f x + (q x : EReal) ≤ f x₀ + (q x₀ : EReal) := hmin (Set.mem_univ x₀)
  rw [htop, EReal.top_add_coe, top_le_iff] at hle
  exact h0_ne_top hle

end Helpers

/-! ### Subproblem Directional Optimality Inequalities -/

section SubproblemInequalities

/-- Finiteness of `P.f` at each NL-ADMM `x`-subproblem minimizer `x (k + 1)`. -/
theorem xSubproblem_ne_top {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂) (hf : IsProperConvexEReal P.f)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂) (k : ℕ) :
    P.f (x (k + 1)) ≠ ⊤ := by
  have hmin : IsMinOn (fun z ↦ P.f z + (((β₁ / 2) * ‖posPart (P.h z - mulVecE P.B (y k) +
      u₁ k)‖ ^ 2 + (β₂ / 2) * ‖mulVecE P.A z + mulVecE P.C (y k) - P.d + u₂ k‖ ^ 2 : ℝ) :
      EReal)) Set.univ (x (k + 1)) := fun z hz ↦ by
    have h : xSubproblemObj P β₁ β₂ (y k) (u₁ k) (u₂ k) (x (k + 1)) ≤
        xSubproblemObj P β₁ β₂ (y k) (u₁ k) (u₂ k) z := (htraj.2 k).1 hz
    rw [xSubproblemObj_def, xSubproblemObj_def] at h
    exact h
  exact isMinOn_ereal_add_coe_ne_top hf.ne_bot hf.exists_ne_top hmin

/-- Directional optimality inequality for the `(x, s)` subproblem (,
`main.tex:509-600`). -/
theorem xSubproblem_optimality_ineq {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hh : ComponentConvex P.h)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (γ₁ γ₂ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂) (k : ℕ)
    {x' : EuclideanSpace ℝ (Fin n₁)} (hx' : P.f x' ≠ ⊤)
    {s' : EuclideanSpace ℝ (Fin m₁)} (hs' : NonnegVec s') :
    (P.f (x (k + 1))).toReal - (P.f x').toReal +
      β₁ * ⟪reformH P (x (k + 1)) (s (k + 1)) - reformH P x' s',
            reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y k) + u₁ k⟫ +
      β₂ * ⟪reformL P (x (k + 1)) - reformL P x',
            reformL P (x (k + 1)) + mulVecE P.C (y k) + u₂ k⟫ ≤ 0 := by
  let x₁ := x (k + 1)
  have hx₁ : P.f x₁ ≠ ⊤ := xSubproblem_ne_top P hf β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj k
  let w := P.h x₁ - mulVecE P.B (y k) + u₁ k
  let w' := P.h x' - mulVecE P.B (y k) + u₁ k
  let L₁ := mulVecE P.A x₁ + mulVecE P.C (y k) - P.d + u₂ k
  let L' := mulVecE P.A x' + mulVecE P.C (y k) - P.d + u₂ k
  have hstep : (P.f x₁).toReal - (P.f x').toReal +
      β₁ * ⟪posPart w, w - w'⟫ + β₂ * ⟪L₁, L₁ - L'⟫ ≤ 0 := by
    refine le_zero_of_forall_pos_lt_one_le_mul
      (C := (β₁ / 2) * ‖w - w'‖ ^ 2 + (β₂ / 2) * ‖L₁ - L'‖ ^ 2)
      (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))) fun t ht0 ht1 ↦ ?_
    let xt := (1 - t) • x₁ + t • x'
    obtain ⟨hxt_top, hxt_le⟩ :=
      hf.convex_comb_le hx₁ hx' (a := 1 - t) (b := t) (by linarith) ht0.le (sub_add_cancel 1 t)
    have hmin : xSubproblemObj P β₁ β₂ (y k) (u₁ k) (u₂ k) x₁ ≤
        xSubproblemObj P β₁ β₂ (y k) (u₁ k) (u₂ k) xt :=
      (htraj.2 k).1 (Set.mem_univ xt)
    rw [xSubproblemObj_def, xSubproblemObj_def,
      ← EReal.coe_toReal hx₁ (hf.ne_bot x₁), ← EReal.coe_toReal hxt_top (hf.ne_bot xt),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hconv_w : VecLe (P.h xt - mulVecE P.B (y k) + u₁ k) (w - t • (w - w')) := by
      intro j
      have hj := hh.convex_comb_le x₁ x' (a := 1 - t) (b := t)
        (by linarith) ht0.le (sub_add_cancel 1 t) j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
      dsimp only [w, w']
      simp only [PiLp.add_apply, PiLp.sub_apply]
      nlinarith
    have hnorm_w : ‖posPart (P.h xt - mulVecE P.B (y k) + u₁ k)‖ ^ 2 - ‖posPart w‖ ^ 2 ≤
        -2 * t * ⟪posPart w, w - w'⟫ + t ^ 2 * ‖w - w'‖ ^ 2 := by
      have hmono := norm_posPart_mono hconv_w
      have hsq : ‖posPart (P.h xt - mulVecE P.B (y k) + u₁ k)‖ ^ 2 ≤
          ‖posPart (w - t • (w - w'))‖ ^ 2 := by
        nlinarith [norm_nonneg (posPart (P.h xt - mulVecE P.B (y k) + u₁ k)),
          norm_nonneg (posPart (w - t • (w - w')))]
      linarith [norm_sq_posPart_sub_smul_sub_le w (w - w') t]
    have hL_eq : mulVecE P.A xt + mulVecE P.C (y k) - P.d + u₂ k = L₁ - t • (L₁ - L') := by
      ext j
      dsimp only [xt, L₁, L']
      simp only [mulVecE_add, mulVecE_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hnorm_L : ‖mulVecE P.A xt + mulVecE P.C (y k) - P.d + u₂ k‖ ^ 2 - ‖L₁‖ ^ 2 =
        -2 * t * ⟪L₁, L₁ - L'⟫ + t ^ 2 * ‖L₁ - L'‖ ^ 2 := by
      rw [hL_eq, norm_sq_sub_smul_sub]
    have hcomb : t * ((P.f x₁).toReal - (P.f x').toReal +
          β₁ * ⟪posPart w, w - w'⟫ + β₂ * ⟪L₁, L₁ - L'⟫) ≤
        t * (t * ((β₁ / 2) * ‖w - w'‖ ^ 2 + (β₂ / 2) * ‖L₁ - L'‖ ^ 2)) := by
      nlinarith
    exact (mul_le_mul_iff_of_pos_left ht0).mp hcomb
  have hs1 : s (k + 1) = posPart (-w) := by
    rw [(htraj.2 k).2.1]
    congr 1
    dsimp only [w]
    abel
  have hH_self : reformH P x₁ (s (k + 1)) - mulVecE P.B (y k) + u₁ k = posPart w := by
    rw [hs1]
    calc reformH P x₁ (posPart (-w)) - mulVecE P.B (y k) + u₁ k
      _ = w + posPart (-w) := by rw [reformH_def]; dsimp only [w]; abel
      _ = posPart w := self_add_posPart_neg w
  have hH_diff : reformH P x₁ (s (k + 1)) - reformH P x' s' =
      (w - w') - (s' - posPart (-w)) := by
    rw [hs1, reformH_def, reformH_def]
    dsimp only [w, w']
    abel
  have hH_inner : ⟪reformH P x₁ (s (k + 1)) - reformH P x' s',
      reformH P x₁ (s (k + 1)) - mulVecE P.B (y k) + u₁ k⟫ ≤ ⟪posPart w, w - w'⟫ := by
    rw [hH_self, hH_diff, inner_sub_left, real_inner_comm]
    linarith [inner_sub_posPart_neg_nonneg w hs']
  have hL_diff : reformL P x₁ - reformL P x' = L₁ - L' := by
    rw [reformL_def, reformL_def]
    dsimp only [L₁, L']
    abel
  have hL_self : reformL P x₁ + mulVecE P.C (y k) + u₂ k = L₁ := by
    rw [reformL_def]
    dsimp only [L₁]
    abel
  have hL_comm : ⟪L₁ - L', L₁⟫ = ⟪L₁, L₁ - L'⟫ := real_inner_comm _ _
  rw [hL_diff, hL_self, hL_comm]
  have hβH := mul_le_mul_of_nonneg_left hH_inner hβ₁.le
  change (P.f x₁).toReal - (P.f x').toReal +
    β₁ * ⟪reformH P x₁ (s (k + 1)) - reformH P x' s',
          reformH P x₁ (s (k + 1)) - mulVecE P.B (y k) + u₁ k⟫ +
    β₂ * ⟪L₁, L₁ - L'⟫ ≤ 0
  linarith

/-- Finiteness of `P.g` at each NL-ADMM `y`-subproblem minimizer `y (k + 1)`. -/
theorem ySubproblem_ne_top {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂) (hg : IsProperConvexEReal P.g)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂) (k : ℕ) :
    P.g (y (k + 1)) ≠ ⊤ := by
  have hmin : IsMinOn (fun z ↦ P.g z + (((β₁ / 2) * ‖P.h (x (k + 1)) + s (k + 1) -
      mulVecE P.B z + u₁ k‖ ^ 2 + (β₂ / 2) * ‖mulVecE P.A (x (k + 1)) + mulVecE P.C z -
      P.d + u₂ k‖ ^ 2 : ℝ) : EReal)) Set.univ (y (k + 1)) := fun z hz ↦ by
    have h : ySubproblemObj P β₁ β₂ (x (k + 1)) (s (k + 1)) (u₁ k) (u₂ k) (y (k + 1)) ≤
        ySubproblemObj P β₁ β₂ (x (k + 1)) (s (k + 1)) (u₁ k) (u₂ k) z := (htraj.2 k).2.2.1 hz
    rw [ySubproblemObj_def, ySubproblemObj_def] at h
    exact h
  exact isMinOn_ereal_add_coe_ne_top hg.ne_bot hg.exists_ne_top hmin

/-- Directional optimality inequality for the `y`-subproblem (,
`main.tex:676-694`). -/
theorem ySubproblem_optimality_ineq {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂) (hg : IsProperConvexEReal P.g)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂) (k : ℕ)
    {y' : EuclideanSpace ℝ (Fin n₂)} (hy' : P.g y' ≠ ⊤) :
    (P.g (y (k + 1))).toReal - (P.g y').toReal -
      β₁ * ⟪(1 / γ₁) • (u₁ (k + 1) - u₁ k) + u₁ k,
            mulVecE P.B (y (k + 1)) - mulVecE P.B y'⟫ -
      β₂ * ⟪(1 / γ₂) • (u₂ (k + 1) - u₂ k) + u₂ k,
            -(mulVecE P.C (y (k + 1))) + mulVecE P.C y'⟫ ≤ 0 := by
  let y₁ := y (k + 1)
  have hy₁ : P.g y₁ ≠ ⊤ := ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj k
  let r₁ := P.h (x (k + 1)) + s (k + 1) - mulVecE P.B y₁ + u₁ k
  let r₂ := mulVecE P.A (x (k + 1)) + mulVecE P.C y₁ - P.d + u₂ k
  let dB := mulVecE P.B y₁ - mulVecE P.B y'
  let dC := mulVecE P.C y₁ - mulVecE P.C y'
  have hstep : (P.g y₁).toReal - (P.g y').toReal -
      β₁ * ⟪r₁, dB⟫ + β₂ * ⟪r₂, dC⟫ ≤ 0 := by
    refine le_zero_of_forall_pos_lt_one_le_mul
      (C := (β₁ / 2) * ‖dB‖ ^ 2 + (β₂ / 2) * ‖dC‖ ^ 2)
      (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))) fun t ht0 ht1 ↦ ?_
    let yt := (1 - t) • y₁ + t • y'
    obtain ⟨hyt_top, hyt_le⟩ :=
      hg.convex_comb_le hy₁ hy' (a := 1 - t) (b := t) (by linarith) ht0.le (sub_add_cancel 1 t)
    have hmin : ySubproblemObj P β₁ β₂ (x (k + 1)) (s (k + 1)) (u₁ k) (u₂ k) y₁ ≤
        ySubproblemObj P β₁ β₂ (x (k + 1)) (s (k + 1)) (u₁ k) (u₂ k) yt :=
      (htraj.2 k).2.2.1 (Set.mem_univ yt)
    rw [ySubproblemObj_def, ySubproblemObj_def,
      ← EReal.coe_toReal hy₁ (hg.ne_bot y₁), ← EReal.coe_toReal hyt_top (hg.ne_bot yt),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hr₁_eq : P.h (x (k + 1)) + s (k + 1) - mulVecE P.B yt + u₁ k = r₁ - t • (-dB) := by
      ext j
      dsimp only [yt, r₁, dB]
      simp only [mulVecE_add, mulVecE_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hr₂_eq : mulVecE P.A (x (k + 1)) + mulVecE P.C yt - P.d + u₂ k = r₂ - t • dC := by
      ext j
      dsimp only [yt, r₂, dC]
      simp only [mulVecE_add, mulVecE_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hnorm₁ : ‖P.h (x (k + 1)) + s (k + 1) - mulVecE P.B yt + u₁ k‖ ^ 2 - ‖r₁‖ ^ 2 =
        2 * t * ⟪r₁, dB⟫ + t ^ 2 * ‖dB‖ ^ 2 := by
      rw [hr₁_eq, norm_sq_sub_smul_sub, inner_neg_right, norm_neg]
      ring
    have hnorm₂ : ‖mulVecE P.A (x (k + 1)) + mulVecE P.C yt - P.d + u₂ k‖ ^ 2 - ‖r₂‖ ^ 2 =
        -2 * t * ⟪r₂, dC⟫ + t ^ 2 * ‖dC‖ ^ 2 := by
      rw [hr₂_eq, norm_sq_sub_smul_sub]
    have hcomb : t * ((P.g y₁).toReal - (P.g y').toReal - β₁ * ⟪r₁, dB⟫ + β₂ * ⟪r₂, dC⟫) ≤
        t * (t * ((β₁ / 2) * ‖dB‖ ^ 2 + (β₂ / 2) * ‖dC‖ ^ 2)) := by
      nlinarith
    exact (mul_le_mul_iff_of_pos_left ht0).mp hcomb
  have hu₁_eq : r₁ = (1 / γ₁) • (u₁ (k + 1) - u₁ k) + u₁ k := by
    have hu₁ := (htraj.2 k).2.2.2.1
    have hdiff : u₁ (k + 1) - u₁ k =
        γ₁ • (P.h (x (k + 1)) + s (k + 1) - mulVecE P.B y₁) := by
      rw [hu₁]; abel
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₁, one_smul]
  have hu₂_eq : r₂ = (1 / γ₂) • (u₂ (k + 1) - u₂ k) + u₂ k := by
    have hu₂ := (htraj.2 k).2.2.2.2
    have hdiff : u₂ (k + 1) - u₂ k =
        γ₂ • (mulVecE P.A (x (k + 1)) + mulVecE P.C y₁ - P.d) := by
      rw [hu₂]; abel
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₂, one_smul]
  have hC_neg : -(mulVecE P.C y₁) + mulVecE P.C y' = -dC := by
    dsimp only [dC]; abel
  rw [hu₁_eq, hu₂_eq] at hstep
  change (P.g y₁).toReal - (P.g y').toReal -
    β₁ * ⟪(1 / γ₁) • (u₁ (k + 1) - u₁ k) + u₁ k, dB⟫ -
    β₂ * ⟪(1 / γ₂) • (u₂ (k + 1) - u₂ k) + u₂ k, -(mulVecE P.C y₁) + mulVecE P.C y'⟫ ≤ 0
  rw [hC_neg, inner_neg_right]
  linarith

end SubproblemInequalities

/-! ### Core NL-ADMM Inequality (Lemma 3.1) -/

section CoreInequality

/-- Core one-step variational inequality for NL-ADMM (`Lemma 3.1`, ,
, `main.tex:453-507, 509-895`). -/
theorem core_ineq {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {k : ℕ} (hk : 1 ≤ k)
    {x' : EuclideanSpace ℝ (Fin n₁)} {s' : EuclideanSpace ℝ (Fin m₁)}
    {y' : EuclideanSpace ℝ (Fin n₂)}
    (hs' : NonnegVec s')
    (hH_feas : reformH P x' s' = mulVecE P.B y')
    (hL_feas : reformL P x' + mulVecE P.C y' = 0)
    (hx' : P.f x' ≠ ⊤) (hy' : P.g y' ≠ ⊤)
    (u₁' : EuclideanSpace ℝ (Fin m₁)) (u₂' : EuclideanSpace ℝ (Fin m₂)) :
    (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
      ((P.f x').toReal + (P.g y').toReal) +
      β₁ * ⟪reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1)), u₁'⟫ +
      β₂ * ⟪reformL P (x (k + 1)) + mulVecE P.C (y (k + 1)), u₂'⟫ +
      (β₁ / (2 * γ₁)) *
        (‖u₁ (k + 1) - u₁ k‖ ^ 2 + ‖u₁ (k + 1) - u₁'‖ ^ 2 - ‖u₁ k - u₁'‖ ^ 2) +
      (β₂ / (2 * γ₂)) *
        (‖u₂ (k + 1) - u₂ k‖ ^ 2 + ‖u₂ (k + 1) - u₂'‖ ^ 2 - ‖u₂ k - u₂'‖ ^ 2) ≤
      (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ k - u₁ (k - 1)‖ ^ 2 -
        (β₁ / 2) * (‖mulVecE P.B (y (k + 1)) - mulVecE P.B y'‖ ^ 2 -
          ‖mulVecE P.B (y k) - mulVecE P.B y'‖ ^ 2) +
        (β₁ / γ₁) * (1 - 1 / γ₁) * ‖u₁ (k + 1) - u₁ k‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ k - u₂ (k - 1)‖ ^ 2 -
        (β₂ / 2) * (‖mulVecE P.C (y (k + 1)) - mulVecE P.C y'‖ ^ 2 -
          ‖mulVecE P.C (y k) - mulVecE P.C y'‖ ^ 2) +
        (β₂ / γ₂) * (1 - 1 / γ₂) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 := by
  let Hk1 := reformH P (x (k + 1)) (s (k + 1))
  let Lk1 := reformL P (x (k + 1))
  let Byk := mulVecE P.B (y k)
  let Byk1 := mulVecE P.B (y (k + 1))
  let By' := mulVecE P.B y'
  let Cyk := mulVecE P.C (y k)
  let Cyk1 := mulVecE P.C (y (k + 1))
  let Cy' := mulVecE P.C y'
  let du₁ := u₁ (k + 1) - u₁ k
  let du₂ := u₂ (k + 1) - u₂ k
  let du₁p := u₁ k - u₁ (k - 1)
  let du₂p := u₂ k - u₂ (k - 1)
  have hH_res : Hk1 - Byk1 = (1 / γ₁) • du₁ := by
    have hu₁ := (htraj.2 k).2.2.2.1
    have hdiff : du₁ = γ₁ • (Hk1 - Byk1) := by
      dsimp only [du₁, Hk1, Byk1]
      rw [reformH_def, hu₁]; abel
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₁, one_smul]
  have hL_res : Lk1 + Cyk1 = (1 / γ₂) • du₂ := by
    have hu₂ := (htraj.2 k).2.2.2.2
    have hdiff : du₂ = γ₂ • (Lk1 + Cyk1) := by
      dsimp only [du₂, Lk1, Cyk1]
      rw [reformL_def, hu₂]; abel_nf
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₂, one_smul]
  have hH_diff_eq : reformH P (x (k + 1)) (s (k + 1)) - reformH P x' s' =
      (1 / γ₁) • du₁ + (Byk1 - By') := by
    calc reformH P (x (k + 1)) (s (k + 1)) - reformH P x' s'
      _ = (Hk1 - Byk1) + (Byk1 - By') := by rw [hH_feas]; dsimp only [Hk1, By']; abel
      _ = (1 / γ₁) • du₁ + (Byk1 - By') := by rw [hH_res]
  have hL_diff_eq : reformL P (x (k + 1)) - reformL P x' =
      (1 / γ₂) • du₂ + (-Cyk1 + Cy') := by
    have hL'_eq : reformL P x' = -Cy' := eq_neg_of_add_eq_zero_left hL_feas
    calc reformL P (x (k + 1)) - reformL P x'
      _ = (Lk1 + Cyk1) + (-Cyk1 + Cy') := by rw [hL'_eq]; dsimp only [Lk1, Cy']; abel
      _ = (1 / γ₂) • du₂ + (-Cyk1 + Cy') := by rw [hL_res]
  have hH_lag_eq : reformH P (x (k + 1)) (s (k + 1)) - Byk + u₁ k =
      (u₁ k + du₁) + (1 - γ₁) • ((1 / γ₁) • du₁) + (Byk1 - Byk) := by
    have hu₁ := (htraj.2 k).2.2.2.1
    have hHk1 : Hk1 - Byk1 = (1 / γ₁) • du₁ := hH_res
    calc reformH P (x (k + 1)) (s (k + 1)) - Byk + u₁ k
      _ = (u₁ k + du₁) + (Hk1 - Byk1 - γ₁ • (Hk1 - Byk1)) + (Byk1 - Byk) := by
          dsimp only [Hk1, Byk, Byk1, du₁]
          rw [reformH_def, hu₁]; abel
      _ = (u₁ k + du₁) + (1 - γ₁) • ((1 / γ₁) • du₁) + (Byk1 - Byk) := by
          rw [hHk1, sub_smul, one_smul]
  have hL_lag_eq : reformL P (x (k + 1)) + Cyk + u₂ k =
      (u₂ k + du₂) + (1 - γ₂) • ((1 / γ₂) • du₂) + (-Cyk1 + Cyk) := by
    have hu₂ := (htraj.2 k).2.2.2.2
    have hLk1 : Lk1 + Cyk1 = (1 / γ₂) • du₂ := hL_res
    calc reformL P (x (k + 1)) + Cyk + u₂ k
      _ = (u₂ k + du₂) + (Lk1 + Cyk1 - γ₂ • (Lk1 + Cyk1)) + (-Cyk1 + Cyk) := by
          dsimp only [Lk1, Cyk, Cyk1, du₂]
          rw [reformL_def, hu₂]; abel_nf
      _ = (u₂ k + du₂) + (1 - γ₂) • ((1 / γ₂) • du₂) + (-Cyk1 + Cyk) := by
          rw [hLk1, sub_smul, one_smul]
  have hx_opt :=
    xSubproblem_optimality_ineq P hf hh hβ₁ hβ₂ γ₁ γ₂ x s y u₁ u₂ htraj k hx' hs'
  have hy_opt :=
    ySubproblem_optimality_ineq P hg hβ₁ hβ₂ hγ₁ hγ₂ x s y u₁ u₂ htraj k hy'
  have hH_expand := block_inner_identity hγ₁ du₁ (u₁ k) u₁' (Byk1 - By') (Byk1 - Byk)
  rw [← hH_diff_eq, ← hH_lag_eq,
    show u₁ k + du₁ = u₁ (k + 1) by dsimp only [du₁]; abel] at hH_expand
  have hL_expand := block_inner_identity hγ₂ du₂ (u₂ k) u₂' (-Cyk1 + Cy') (-Cyk1 + Cyk)
  rw [← hL_diff_eq, ← hL_lag_eq,
    show u₂ k + du₂ = u₂ (k + 1) by dsimp only [du₂]; abel] at hL_expand
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hyk_ne_top : P.g (y k) ≠ ⊤ := by
    rw [← hk_succ]
    exact ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k - 1)
  have hyk1_ne_top : P.g (y (k + 1)) ≠ ⊤ :=
    ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj k
  have hy_pair1 :=
    ySubproblem_optimality_ineq P hg hβ₁ hβ₂ hγ₁ hγ₂ x s y u₁ u₂ htraj k hyk_ne_top
  have hy_pair2 :=
    ySubproblem_optimality_ineq P hg hβ₁ hβ₂ hγ₁ hγ₂ x s y u₁ u₂ htraj (k - 1) hyk1_ne_top
  rw [hk_succ] at hy_pair2
  have hBy_flip : mulVecE P.B (y k) - mulVecE P.B (y (k + 1)) = -(Byk1 - Byk) := by
    dsimp only [Byk, Byk1]; abel
  have hCy_flip : -(mulVecE P.C (y k)) + mulVecE P.C (y (k + 1)) = -(-Cyk1 + Cyk) := by
    dsimp only [Cyk, Cyk1]; abel
  have hu₁_prev : u₁ (k - 1) = u₁ k - du₁p := by
    dsimp only [du₁p]; abel
  have hu₂_prev : u₂ (k - 1) = u₂ k - du₂p := by
    dsimp only [du₂p]; abel
  have hcross_B : ⟪(1 / γ₁) • du₁p + u₁ (k - 1),
      mulVecE P.B (y k) - mulVecE P.B (y (k + 1))⟫ =
      -⟪u₁ k, Byk1 - Byk⟫ + (1 - 1 / γ₁) * ⟪du₁p, Byk1 - Byk⟫ := by
    rw [hBy_flip, hu₁_prev, inner_neg_right, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have hcross_C : ⟪(1 / γ₂) • du₂p + u₂ (k - 1),
      -(mulVecE P.C (y k)) + mulVecE P.C (y (k + 1))⟫ =
      -⟪u₂ k, -Cyk1 + Cyk⟫ + (1 - 1 / γ₂) * ⟪du₂p, -Cyk1 + Cyk⟫ := by
    rw [hCy_flip, hu₂_prev, inner_neg_right, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hcross_B, hcross_C] at hy_pair2
  have hy_cross_raw :
      -(β₁ / γ₁) * ⟪du₁, Byk1 - Byk⟫ - (β₂ / γ₂) * ⟪du₂, -Cyk1 + Cyk⟫ ≤
      β₁ * (1 - 1 / γ₁) * ⟪du₁p, Byk1 - Byk⟫ +
        β₂ * (1 - 1 / γ₂) * ⟪du₂p, -Cyk1 + Cyk⟫ := by
    have h1 : β₁ * ⟪(1 / γ₁) • du₁ + u₁ k, Byk1 - Byk⟫ =
        (β₁ / γ₁) * ⟪du₁, Byk1 - Byk⟫ + β₁ * ⟪u₁ k, Byk1 - Byk⟫ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      ring
    have h2 : β₂ * ⟪(1 / γ₂) • du₂ + u₂ k, -Cyk1 + Cyk⟫ =
        (β₂ / γ₂) * ⟪du₂, -Cyk1 + Cyk⟫ + β₂ * ⟪u₂ k, -Cyk1 + Cyk⟫ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      ring
    dsimp only [Byk1, Byk, Cyk1, Cyk, du₁, du₂] at h1 h2 ⊢
    linarith
  have hy_cross :
      -(β₁ / γ₁) * ⟪du₁, Byk1 - Byk⟫ - (β₂ / γ₂) * ⟪du₂, -Cyk1 + Cyk⟫ ≤
      (β₁ / 2) * ‖Byk1 - Byk‖ ^ 2 + (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖du₁p‖ ^ 2 +
        (β₂ / 2) * ‖-Cyk1 + Cyk‖ ^ 2 + (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖du₂p‖ ^ 2 := by
    linarith [mul_inner_le_half_norm_sq_add hβ₁.le (1 - 1 / γ₁) du₁p (Byk1 - Byk),
      mul_inner_le_half_norm_sq_add hβ₂.le (1 - 1 / γ₂) du₂p (-Cyk1 + Cyk)]
  have hnorm_u₁ : (1 / γ₁) * ⟪du₁, u₁ (k + 1) - u₁'⟫ =
      (1 / (2 * γ₁)) * (‖du₁‖ ^ 2 + ‖u₁ (k + 1) - u₁'‖ ^ 2 - ‖u₁ k - u₁'‖ ^ 2) := by
    rw [inner_eq_half_norm_sq_add_sub]
    have hsub : du₁ - (u₁ (k + 1) - u₁') = -(u₁ k - u₁') := by dsimp only [du₁]; abel
    rw [hsub, norm_neg]
    ring
  have hnorm_u₂ : (1 / γ₂) * ⟪du₂, u₂ (k + 1) - u₂'⟫ =
      (1 / (2 * γ₂)) * (‖du₂‖ ^ 2 + ‖u₂ (k + 1) - u₂'‖ ^ 2 - ‖u₂ k - u₂'‖ ^ 2) := by
    rw [inner_eq_half_norm_sq_add_sub]
    have hsub : du₂ - (u₂ (k + 1) - u₂') = -(u₂ k - u₂') := by dsimp only [du₂]; abel
    rw [hsub, norm_neg]
    ring
  have hnorm_B : ⟪Byk1 - By', Byk1 - Byk⟫ =
      (1 / 2 : ℝ) * (‖Byk1 - By'‖ ^ 2 + ‖Byk1 - Byk‖ ^ 2 - ‖Byk - By'‖ ^ 2) := by
    rw [inner_eq_half_norm_sq_add_sub]
    have hsub : (Byk1 - By') - (Byk1 - Byk) = Byk - By' := by abel
    rw [hsub]
  have hnorm_C : ⟪-Cyk1 + Cy', -Cyk1 + Cyk⟫ =
      (1 / 2 : ℝ) * (‖Cyk1 - Cy'‖ ^ 2 + ‖-Cyk1 + Cyk‖ ^ 2 - ‖Cyk - Cy'‖ ^ 2) := by
    rw [inner_eq_half_norm_sq_add_sub]
    have hneg1 : -Cyk1 + Cy' = -(Cyk1 - Cy') := by abel
    have hsub : -(Cyk1 - Cy') - (-Cyk1 + Cyk) = -(Cyk - Cy') := by abel
    rw [hneg1, hsub, norm_neg, norm_neg]
  have hblock1 :
      β₁ * ⟪reformH P (x (k + 1)) (s (k + 1)) - reformH P x' s',
            reformH P (x (k + 1)) (s (k + 1)) - Byk + u₁ k⟫ -
        β₁ * ⟪(1 / γ₁) • du₁ + u₁ k, Byk1 - By'⟫ =
      β₁ * ⟪(1 / γ₁) • du₁, u₁'⟫ +
        (β₁ / (2 * γ₁)) * (‖du₁‖ ^ 2 + ‖u₁ (k + 1) - u₁'‖ ^ 2 - ‖u₁ k - u₁'‖ ^ 2) +
        (β₁ / γ₁) * ⟪du₁, Byk1 - Byk⟫ +
        (β₁ / 2) * (‖Byk1 - By'‖ ^ 2 + ‖Byk1 - Byk‖ ^ 2 - ‖Byk - By'‖ ^ 2) -
        (β₁ / γ₁) * (1 - 1 / γ₁) * ‖du₁‖ ^ 2 := by
    rw [← mul_sub, hH_expand, hnorm_u₁, hnorm_B]
    ring
  have hblock2 :
      β₂ * ⟪reformL P (x (k + 1)) - reformL P x',
            reformL P (x (k + 1)) + Cyk + u₂ k⟫ -
        β₂ * ⟪(1 / γ₂) • du₂ + u₂ k, -Cyk1 + Cy'⟫ =
      β₂ * ⟪(1 / γ₂) • du₂, u₂'⟫ +
        (β₂ / (2 * γ₂)) * (‖du₂‖ ^ 2 + ‖u₂ (k + 1) - u₂'‖ ^ 2 - ‖u₂ k - u₂'‖ ^ 2) +
        (β₂ / γ₂) * ⟪du₂, -Cyk1 + Cyk⟫ +
        (β₂ / 2) * (‖Cyk1 - Cy'‖ ^ 2 + ‖-Cyk1 + Cyk‖ ^ 2 - ‖Cyk - Cy'‖ ^ 2) -
        (β₂ / γ₂) * (1 - 1 / γ₂) * ‖du₂‖ ^ 2 := by
    rw [← mul_sub, hL_expand, hnorm_u₂, hnorm_C]
    ring
  change (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
    ((P.f x').toReal + (P.g y').toReal) +
    β₁ * ⟪Hk1 - Byk1, u₁'⟫ + β₂ * ⟪Lk1 + Cyk1, u₂'⟫ +
    (β₁ / (2 * γ₁)) * (‖du₁‖ ^ 2 + ‖u₁ (k + 1) - u₁'‖ ^ 2 - ‖u₁ k - u₁'‖ ^ 2) +
    (β₂ / (2 * γ₂)) * (‖du₂‖ ^ 2 + ‖u₂ (k + 1) - u₂'‖ ^ 2 - ‖u₂ k - u₂'‖ ^ 2) ≤
    (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖du₁p‖ ^ 2 -
      (β₁ / 2) * (‖Byk1 - By'‖ ^ 2 - ‖Byk - By'‖ ^ 2) +
      (β₁ / γ₁) * (1 - 1 / γ₁) * ‖du₁‖ ^ 2 +
    (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖du₂p‖ ^ 2 -
      (β₂ / 2) * (‖Cyk1 - Cy'‖ ^ 2 - ‖Cyk - Cy'‖ ^ 2) +
      (β₂ / γ₂) * (1 - 1 / γ₂) * ‖du₂‖ ^ 2
  rw [hH_res, hL_res]
  dsimp only [Byk, Byk1, By', Cyk, Cyk1, Cy', du₁, du₂] at hx_opt hy_opt hblock1 hblock2
  linarith

end CoreInequality

/-! ### KKT Saddle Inequality (Lemma 3.2) and Objective Lower Bound -/

section KKTSaddle

/-- KKT Lagrangian saddle-point inequality (`Lemma 3.2`, , ,
`main.tex:916-921`). -/
theorem kkt_saddle_ineq {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) (β₂ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star)
    {x' : EuclideanSpace ℝ (Fin n₁)} {y' : EuclideanSpace ℝ (Fin n₂)}
    (hx' : P.f x' ≠ ⊤) (hy' : P.g y' ≠ ⊤) :
    0 ≤ (P.f x').toReal + (P.g y').toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) +
      β₁ * ⟪P.h x' - mulVecE P.B y', u₁Star⟫ +
      β₂ * ⟪mulVecE P.A x' + mulVecE P.C y' - P.d, u₂Star⟫ := by
  rcases hkkt with ⟨⟨vf, hvf, zh, hzh, hstat_x⟩, ⟨vg, hvg, hstat_y⟩,
    _, heq_star, hu₁_nonneg, hcomp⟩
  have hf_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvf hx'
  have hg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvg hy'
  simp only [innerₗ_apply_apply] at hf_le hg_le
  have hh_sum : β₁ * ⟪P.h xStar, u₁Star⟫ +
      ⟪x' - xStar, β₁ • ∑ j : Fin m₁, u₁Star j • zh j⟫ ≤
      β₁ * ⟪P.h x', u₁Star⟫ := by
    rw [inner_smul_right, inner_sum, inner_eq_sum, inner_eq_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [inner_smul_right]
    have hhj := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ _) (hzh j) (EReal.coe_ne_top (P.h x' j))
    simp only [innerₗ_apply_apply, EReal.toReal_coe] at hhj
    have hnonneg : 0 ≤ β₁ * u₁Star j := mul_nonneg hβ₁ (hu₁_nonneg j)
    have hmul := mul_le_mul_of_nonneg_left hhj hnonneg
    linarith
  have hvf_eq : vf = -(β₁ • ∑ j : Fin m₁, u₁Star j • zh j) - β₂ • mulVecE P.Aᵀ u₂Star := by
    rw [← sub_eq_zero]
    convert hstat_x using 1
    abel
  have hvg_eq : vg = β₁ • mulVecE P.Bᵀ u₁Star - β₂ • mulVecE P.Cᵀ u₂Star := by
    rw [← sub_eq_zero]
    convert hstat_y using 1
    abel
  have hinner_vf : ⟪x' - xStar, vf⟫ =
      -⟪x' - xStar, β₁ • ∑ j : Fin m₁, u₁Star j • zh j⟫ -
      β₂ * ⟪mulVecE P.A (x' - xStar), u₂Star⟫ := by
    simp only [hvf_eq, inner_sub_right, inner_neg_right, inner_smul_right,
      inner_mulVecE_eq_inner_transpose]
  have hinner_vg : ⟪y' - yStar, vg⟫ =
      β₁ * ⟪mulVecE P.B (y' - yStar), u₁Star⟫ -
      β₂ * ⟪mulVecE P.C (y' - yStar), u₂Star⟫ := by
    simp only [hvg_eq, inner_sub_right, inner_smul_right, inner_mulVecE_eq_inner_transpose]
  have hcomp_inner : ⟪P.h xStar - mulVecE P.B yStar, u₁Star⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_hadamard_eq_zero hcomp
  have hH_decomp : ⟪P.h x' - mulVecE P.B y', u₁Star⟫ =
      ⟪P.h x', u₁Star⟫ - ⟪P.h xStar, u₁Star⟫ - ⟪mulVecE P.B (y' - yStar), u₁Star⟫ +
        ⟪P.h xStar - mulVecE P.B yStar, u₁Star⟫ := by
    rw [mulVecE_sub, inner_sub_left, inner_sub_left, inner_sub_left]
    ring
  have hL_decomp : ⟪mulVecE P.A x' + mulVecE P.C y' - P.d, u₂Star⟫ =
      ⟪mulVecE P.A (x' - xStar), u₂Star⟫ + ⟪mulVecE P.C (y' - yStar), u₂Star⟫ := by
    have hvec : mulVecE P.A x' + mulVecE P.C y' - P.d =
        mulVecE P.A (x' - xStar) + mulVecE P.C (y' - yStar) := by
      rw [← heq_star, mulVecE_sub, mulVecE_sub]
      abel
    rw [hvec, inner_add_left]
  rw [hinner_vf] at hf_le
  rw [hinner_vg] at hg_le
  rw [hH_decomp, hcomp_inner, hL_decomp]
  linarith

/-- Objective lower bound at a KKT point in terms of constraint violation norms
(`main.tex:1276-1284`). -/
theorem kkt_obj_lower_bound {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star)
    {x' : EuclideanSpace ℝ (Fin n₁)} {y' : EuclideanSpace ℝ (Fin n₂)}
    (hx' : P.f x' ≠ ⊤) (hy' : P.g y' ≠ ⊤) :
    -β₁ * ‖u₁Star‖ * ‖posPart (P.h x' - mulVecE P.B y')‖ -
      β₂ * ‖u₂Star‖ * ‖mulVecE P.A x' + mulVecE P.C y' - P.d‖ ≤
      (P.f x').toReal + (P.g y').toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) := by
  have hsaddle := kkt_saddle_ineq P hβ₁ β₂ hkkt hx' hy'
  have hu₁_nonneg : NonnegVec u₁Star := hkkt.2.2.2.2.1
  let v := P.h x' - mulVecE P.B y'
  let w := mulVecE P.A x' + mulVecE P.C y' - P.d
  have hv_le : ⟪v, u₁Star⟫ ≤ ‖u₁Star‖ * ‖posPart v‖ := by
    calc ⟪v, u₁Star⟫
      _ ≤ ⟪posPart v, u₁Star⟫ :=
          inner_posPart_nonneg_of_vecLe (vecLe_posPart v) hu₁_nonneg
      _ ≤ ‖posPart v‖ * ‖u₁Star‖ := real_inner_le_norm (posPart v) u₁Star
      _ = ‖u₁Star‖ * ‖posPart v‖ := mul_comm _ _
  have hw_le : ⟪w, u₂Star⟫ ≤ ‖u₂Star‖ * ‖w‖ := by
    calc ⟪w, u₂Star⟫
      _ ≤ |⟪w, u₂Star⟫| := le_abs_self _
      _ ≤ ‖w‖ * ‖u₂Star‖ := abs_real_inner_le_norm w u₂Star
      _ = ‖u₂Star‖ * ‖w‖ := mul_comm _ _
  have h1 : β₁ * ⟪v, u₁Star⟫ ≤ β₁ * ‖u₁Star‖ * ‖posPart v‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hv_le hβ₁]
  have h2 : β₂ * ⟪w, u₂Star⟫ ≤ β₂ * ‖u₂Star‖ * ‖w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hw_le hβ₂]
  change 0 ≤ (P.f x').toReal + (P.g y').toReal -
    ((P.f xStar).toReal + (P.g yStar).toReal) +
    β₁ * ⟪v, u₁Star⟫ + β₂ * ⟪w, u₂Star⟫ at hsaddle
  change -β₁ * ‖u₁Star‖ * ‖posPart v‖ - β₂ * ‖u₂Star‖ * ‖w‖ ≤
    (P.f x').toReal + (P.g y').toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal)
  linarith

end KKTSaddle

end Papers.arxiv_2601_06977
