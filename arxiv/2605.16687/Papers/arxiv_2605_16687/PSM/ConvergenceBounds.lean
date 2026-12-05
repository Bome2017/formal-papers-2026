module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.Defs.Optimization

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Convergence Bounds for the Projected Subgradient Method

One-step squared-distance identity, finite-iteration iterate and best-objective convergence bounds,
and constant, normalized, and diminishing stepsize corollaries for the deterministic projected
subgradient method (PSM) on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- `psm_step_norm_sq_eq`: one-step iterate distance identity (Lemma 4.1, `\eqref{eqle3-1}`).
- `psm_step_le_inner`, `psm_step_le_obj`, `sum_Icc_sub_succ`: one-step bounds and telescoping sum.
- `bestPenaltyObj`: running best penalty objective $\underline{F}^k_\tau$ (`\eqref{eq4-50}`).
- `psm_iterate_bound`, `psm_best_obj_bound`: finite-iteration bounds (Theorem 4.1,
  `\eqref{th3-1}`, `\eqref{eq3-42}`).
- `psm_const_stepsize_bound`, `psm_normalized_stepsize_bound`,
  `psm_nonsummable_sq_summable_limsup`: stepsize corollaries (Corollary 4.1,
  `\eqref{stepsize1}`–`\eqref{stepsize3}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 4.1
(Lemma 4.1, Theorem 4.1, Corollary 4.1).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. One-Step Iterate Identity (Lemma 4.1) and Main Convergence Bound (Theorem 4.1) -/

section BasicConvergence

/-- Lemma 4.1 (`\label{eqle3-1}`, `main.tex:823-831`): one-step squared distance identity for
the projected subgradient step $x^{k+1} \in \Pi_S(z^k)$ with $z^k = x^k - \alpha_k d^k$. -/
theorem psm_step_norm_sq_eq {n s : ℕ}
    {xk dk xNext : EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n)) {alphak : ℝ}
    (hproj : IsSparseProj s (xk - alphak • dk) xNext) :
    ‖xNext - xStar‖ ^ 2 =
      ‖xk - xStar‖ ^ 2 + alphak ^ 2 * ‖dk‖ ^ 2 - ‖xNext - (xk - alphak • dk)‖ ^ 2 -
        2 * ⟪xNext - (xk - alphak • dk), xStar⟫_ℝ + 2 * alphak * ⟪dk, xStar - xk⟫_ℝ := by
  set zk : EuclideanSpace ℝ (Fin n) := xk - alphak • dk
  have horth : ⟪xNext - zk, zk⟫_ℝ = -‖xNext - zk‖ ^ 2 := hproj.inner_sub_right_eq_neg_norm_sq
  have hdecomp : xNext - xStar = (xNext - zk) + (zk - xStar) := (sub_add_sub_cancel _ _ _).symm
  have hzk : zk - xStar = (xk - xStar) - alphak • dk := by dsimp [zk]; abel
  have h1 : ‖xNext - xStar‖ ^ 2 =
      ‖xNext - zk‖ ^ 2 + 2 * ⟪xNext - zk, zk - xStar⟫_ℝ + ‖zk - xStar‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  have h2 : ⟪xNext - zk, zk - xStar⟫_ℝ = -‖xNext - zk‖ ^ 2 - ⟪xNext - zk, xStar⟫_ℝ := by
    rw [inner_sub_right, horth]
  have h3 : ‖zk - xStar‖ ^ 2 =
      ‖xk - xStar‖ ^ 2 + alphak ^ 2 * ‖dk‖ ^ 2 + 2 * alphak * ⟪dk, xStar - xk⟫_ℝ := by
    rw [hzk, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have hcomm : ⟪xk - xStar, dk⟫_ℝ = -⟪dk, xStar - xk⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [hcomm]; ring
  linarith

/-- Best penalty objective value $\underline{F}^k_\tau = \min_{1 \le i \le k} F_\tau(x^i)$
(`\eqref{eq4-50}`, `main.tex:873`). -/
noncomputable def bestPenaltyObj {n : ℕ} (F_tau : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun i ↦ F_tau (x i)
  else
    F_tau (x 0)

theorem bestPenaltyObj_def {n : ℕ} (F_tau : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    bestPenaltyObj F_tau x k =
      if hk : 1 ≤ k then
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun i ↦ F_tau (x i)
      else
        F_tau (x 0) := by
  unfold bestPenaltyObj; rfl

theorem bestPenaltyObj_eq_inf' {n : ℕ} (F_tau : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    bestPenaltyObj F_tau x k =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun i ↦ F_tau (x i) := by
  rw [bestPenaltyObj_def]; simp only [hk, ↓reduceDIte]

theorem bestPenaltyObj_le {n : ℕ} (F_tau : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {k i : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 k) :
    bestPenaltyObj F_tau x k ≤ F_tau (x i) := by
  rw [bestPenaltyObj_eq_inf' F_tau x hk]; exact Finset.inf'_le _ hi

theorem exists_eq_bestPenaltyObj {n : ℕ} (F_tau : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ i ∈ Finset.Icc 1 k, bestPenaltyObj F_tau x k = F_tau (x i) := by
  rw [bestPenaltyObj_eq_inf' F_tau x hk]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hk)
    (fun i ↦ F_tau (x i))
  exact ⟨i, hi, heq⟩

/-- One-step squared distance bound in terms of `‖dk‖`, `‖xStar‖`, and `⟪dk, xStar - xk⟫_ℝ`. -/
theorem psm_step_le_inner {n s : ℕ}
    {xk dk xNext : EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n)) {alphak : ℝ}
    (halpha : 0 ≤ alphak) (hxk : xk ∈ sparseSet n s)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖xk - xStar‖ ^ 2 + alphak ^ 2 * ‖dk‖ ^ 2 + 2 * alphak * ‖dk‖ * ‖xStar‖ +
        2 * alphak * ⟪dk, xStar - xk⟫_ℝ := by
  set zk : EuclideanSpace ℝ (Fin n) := xk - alphak • dk
  have hid := psm_step_norm_sq_eq xStar hproj
  have hcs : -⟪xNext - zk, xStar⟫_ℝ ≤ ‖xNext - zk‖ * ‖xStar‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hproj_le : ‖xNext - zk‖ ≤ alphak * ‖dk‖ := by
    calc ‖xNext - zk‖ ≤ ‖xk - zk‖ := (isSparseProj_iff.mp hproj).2 xk hxk
      _ = ‖alphak • dk‖ := by dsimp [zk]; rw [sub_sub_cancel]
      _ = alphak * ‖dk‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg halpha]
  have hsq_nonneg : 0 ≤ ‖xNext - zk‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg xStar]

/-- One-step squared distance bound using subgradient norm bound `L_tau` and objective gap. -/
theorem psm_step_le_obj {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk dk xNext : EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n)) {alphak L_tau : ℝ}
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hlip : ‖dk‖ ≤ L_tau)
    (halpha : 0 ≤ alphak) (hxk : xk ∈ sparseSet n s)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖xk - xStar‖ ^ 2 + alphak ^ 2 * L_tau ^ 2 + 2 * alphak * L_tau * ‖xStar‖ +
        2 * alphak * (F_tau xStar - F_tau xk) := by
  have h1 := psm_step_le_inner xStar halpha hxk hproj
  have h2 : ⟪dk, xStar - xk⟫_ℝ ≤ F_tau xStar - F_tau xk := by
    linarith [mem_erealSubdifferential_coe_iff.mp hsub xStar]
  have hnorm_sq : ‖dk‖ ^ 2 ≤ L_tau ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have ha1 : alphak ^ 2 * ‖dk‖ ^ 2 ≤ alphak ^ 2 * L_tau ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
  have ha2 : 2 * alphak * ‖dk‖ * ‖xStar‖ ≤ 2 * alphak * L_tau * ‖xStar‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * alphak)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg xStar)
  have ha3 : 2 * alphak * ⟪dk, xStar - xk⟫_ℝ ≤ 2 * alphak * (F_tau xStar - F_tau xk) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Telescoping sum `∑ i ∈ Finset.Icc 1 k, (a i - a (i + 1)) = a 1 - a (k + 1)` for `1 ≤ k`. -/
theorem sum_Icc_sub_succ (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (a i - a (i + 1)) = a 1 - a (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert hmem, ih]; ring

/-- Theorem 4.1, Part 1 (`\label{th3-1}`, `main.tex:876-880`): upper bound on squared distance
to an optimal solution $x^*$ after $k$ iterations of PSM. -/
theorem psm_iterate_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps : ℝ}
    (hsub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (halpha : ∀ i ≥ 1, 0 ≤ alpha i)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (hopt : IsMinOn F_tau (sparseSet n s) xStar)
    (heps : ‖x 1 - xStar‖ ≤ eps)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      eps ^ 2 + L_tau ^ 2 * ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2 +
        2 * L_tau * ‖xStar‖ * ∑ i ∈ Finset.Icc 1 k, alpha i := by
  have hstep : ∀ i ≥ 1, ‖x (i + 1) - xStar‖ ^ 2 ≤
      ‖x i - xStar‖ ^ 2 + alpha i ^ 2 * L_tau ^ 2 + 2 * alpha i * L_tau * ‖xStar‖ := by
    intro i hi
    have h1 := psm_step_le_obj xStar (hsub i hi) (hlip i hi) (halpha i hi) (hx i hi) (hproj i hi)
    have h2 : F_tau xStar - F_tau (x i) ≤ 0 := sub_nonpos.mpr (hopt (hx i hi))
    nlinarith [halpha i hi]
  have hind : ∀ m ≥ 1, ‖x (m + 1) - xStar‖ ^ 2 ≤
      ‖x 1 - xStar‖ ^ 2 + L_tau ^ 2 * ∑ i ∈ Finset.Icc 1 m, alpha i ^ 2 +
        2 * L_tau * ‖xStar‖ * ∑ i ∈ Finset.Icc 1 m, alpha i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      linarith [hstep 1 le_rfl]
    | succ m hm ih =>
      have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert hmem, Finset.sum_insert hmem]
      have hs := hstep (m + 1) (by omega)
      linarith
  have heps_sq : ‖x 1 - xStar‖ ^ 2 ≤ eps ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) heps 2
  linarith [hind k hk]

/-- Theorem 4.1, Part 2 (`\label{eq3-42}`, `main.tex:881-886`): upper bound on the best penalty
objective value gap $\underline{F}^k_\tau - F_\tau(x^*)$. -/
theorem psm_best_obj_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps : ℝ}
    (hsub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (halpha : ∀ i ≥ 1, 0 ≤ alpha i)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (heps : ‖x 1 - xStar‖ ≤ eps)
    {k : ℕ} (hk : 1 ≤ k) (hsum : 0 < ∑ i ∈ Finset.Icc 1 k, alpha i) :
    bestPenaltyObj F_tau x k - F_tau xStar ≤
      eps ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, alpha i) +
        (L_tau ^ 2 * ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2) /
          (2 * ∑ i ∈ Finset.Icc 1 k, alpha i) +
        L_tau * ‖xStar‖ := by
  let S := ∑ i ∈ Finset.Icc 1 k, alpha i
  let S2 := ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      2 * alpha i * (F_tau (x i) - F_tau xStar) ≤
        (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) +
          (L_tau ^ 2 * alpha i ^ 2 + 2 * L_tau * ‖xStar‖ * alpha i) := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    linarith [psm_step_le_obj xStar (hsub i hi1) (hlip i hi1) (halpha i hi1) (hx i hi1)
      (hproj i hi1)]
  have hsum_le : 2 * ∑ i ∈ Finset.Icc 1 k, alpha i * (F_tau (x i) - F_tau xStar) ≤
      eps ^ 2 + L_tau ^ 2 * S2 + 2 * L_tau * ‖xStar‖ * S := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc 1 k, 2 * (alpha i * (F_tau (x i) - F_tau xStar))
        = ∑ i ∈ Finset.Icc 1 k, 2 * alpha i * (F_tau (x i) - F_tau xStar) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.Icc 1 k, ((‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) +
            (L_tau ^ 2 * alpha i ^ 2 + 2 * L_tau * ‖xStar‖ * alpha i)) :=
          Finset.sum_le_sum hterm
      _ = (‖x 1 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) +
            (L_tau ^ 2 * S2 + 2 * L_tau * ‖xStar‖ * S) := by
          rw [Finset.sum_add_distrib, sum_Icc_sub_succ (fun i ↦ ‖x i - xStar‖ ^ 2) hk,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ eps ^ 2 + L_tau ^ 2 * S2 + 2 * L_tau * ‖xStar‖ * S := by
          have := pow_le_pow_left₀ (norm_nonneg _) heps 2
          linarith [sq_nonneg ‖x (k + 1) - xStar‖]
  have hbest_le : 2 * (bestPenaltyObj F_tau x k - F_tau xStar) * S ≤
      2 * ∑ i ∈ Finset.Icc 1 k, alpha i * (F_tau (x i) - F_tau xStar) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    nlinarith [halpha i (Finset.mem_Icc.mp hi).1, bestPenaltyObj_le F_tau x hk hi]
  have hden : 0 < 2 * S := by positivity
  have hdiv : bestPenaltyObj F_tau x k - F_tau xStar ≤
      (eps ^ 2 + L_tau ^ 2 * S2 + L_tau * ‖xStar‖ * (2 * S)) / (2 * S) :=
    (le_div_iff₀ hden).mpr (by linarith)
  rw [add_div, add_div, mul_div_cancel_right₀ _ (ne_of_gt hden)] at hdiv
  exact hdiv

end BasicConvergence

/-! ### 2. Stepsize Corollaries (Corollary 4.1) -/

section StepsizeCorollaries

/-- Corollary 4.1, Part 1 (`\eqref{stepsize1}`, `main.tex:939-943`): constant stepsize
$\alpha_k = \alpha > 0$. -/
theorem psm_const_stepsize_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps c : ℝ}
    (hsub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (hconst : ∀ i ≥ 1, alpha i = c) (hc : 0 < c)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (heps : ‖x 1 - xStar‖ ≤ eps)
    {k : ℕ} (hk : 1 ≤ k) :
    bestPenaltyObj F_tau x k - F_tau xStar ≤
      eps ^ 2 / (2 * (k : ℝ) * c) + c * L_tau ^ 2 / 2 + L_tau * ‖xStar‖ := by
  have halpha : ∀ i ≥ 1, 0 ≤ alpha i := fun i hi ↦ by rw [hconst i hi]; exact hc.le
  have hcard : (Finset.Icc 1 k).card = k := by simp
  have hsum1 : ∑ i ∈ Finset.Icc 1 k, alpha i = (k : ℝ) * c := by
    rw [Finset.sum_congr rfl fun i hi ↦ hconst i (Finset.mem_Icc.mp hi).1]
    simp [hcard]
  have hsum2 : ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2 = (k : ℝ) * c ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hconst i (Finset.mem_Icc.mp hi).1]]
    simp [hcard]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb := psm_best_obj_bound hsub hlip halpha hx hproj heps hk (by rw [hsum1]; positivity)
  rw [hsum1, hsum2] at hb
  have heq1 : 2 * ((k : ℝ) * c) = 2 * (k : ℝ) * c := by ring
  have heq2 : L_tau ^ 2 * ((k : ℝ) * c ^ 2) / (2 * (k : ℝ) * c) = c * L_tau ^ 2 / 2 := by
    field_simp
  rwa [heq1, heq2] at hb

/-- Corollary 4.1, Part 2 (`\eqref{stepsize2}`, `main.tex:944-948`): normalized subgradient
stepsize $\alpha_k = s / \|d^k\|$ with $s > 0$. -/
theorem psm_normalized_stepsize_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps step : ℝ}
    (hsub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau) (hL : 0 < L_tau)
    (hnorm : ∀ i ≥ 1, alpha i = step / ‖d i‖) (hstep : 0 < step)
    (hd0 : ∀ i ≥ 1, d i ≠ 0)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (heps : ‖x 1 - xStar‖ ≤ eps)
    {k : ℕ} (hk : 1 ≤ k) :
    bestPenaltyObj F_tau x k - F_tau xStar ≤
      eps ^ 2 * L_tau / (2 * (k : ℝ) * step) + step * L_tau / 2 + L_tau * ‖xStar‖ := by
  have halpha : ∀ i ≥ 1, 0 ≤ alpha i := fun i hi ↦ by
    rw [hnorm i hi]; exact div_nonneg hstep.le (norm_nonneg _)
  have hcard : (Finset.Icc 1 k).card = k := by simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let S := ∑ i ∈ Finset.Icc 1 k, alpha i
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      2 * alpha i * (F_tau (x i) - F_tau xStar) ≤
        (‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) + (step ^ 2 + 2 * step * ‖xStar‖) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have h1 := psm_step_le_inner xStar (halpha i hi1) (hx i hi1) (hproj i hi1)
    have h2 : ⟪d i, xStar - x i⟫_ℝ ≤ F_tau xStar - F_tau (x i) := by
      linarith [mem_erealSubdifferential_coe_iff.mp (hsub i hi1) xStar]
    have had : alpha i * ‖d i‖ = step := by
      rw [hnorm i hi1, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hd0 i hi1))]
    have had2 : alpha i ^ 2 * ‖d i‖ ^ 2 = step ^ 2 := by rw [← mul_pow, had]
    have had3 : 2 * alpha i * ‖d i‖ * ‖xStar‖ = 2 * step * ‖xStar‖ := by
      rw [mul_assoc 2, had]
    have had4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (halpha i hi1))
    linarith
  have hsum_le : 2 * ∑ i ∈ Finset.Icc 1 k, alpha i * (F_tau (x i) - F_tau xStar) ≤
      eps ^ 2 + (k : ℝ) * step ^ 2 + 2 * (k : ℝ) * step * ‖xStar‖ := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc 1 k, 2 * (alpha i * (F_tau (x i) - F_tau xStar))
        = ∑ i ∈ Finset.Icc 1 k, 2 * alpha i * (F_tau (x i) - F_tau xStar) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.Icc 1 k, ((‖x i - xStar‖ ^ 2 - ‖x (i + 1) - xStar‖ ^ 2) +
            (step ^ 2 + 2 * step * ‖xStar‖)) := Finset.sum_le_sum hterm
      _ = (‖x 1 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) +
            (k : ℝ) * (step ^ 2 + 2 * step * ‖xStar‖) := by
          rw [Finset.sum_add_distrib, sum_Icc_sub_succ (fun i ↦ ‖x i - xStar‖ ^ 2) hk,
            Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ eps ^ 2 + (k : ℝ) * step ^ 2 + 2 * (k : ℝ) * step * ‖xStar‖ := by
          have := pow_le_pow_left₀ (norm_nonneg _) heps 2
          linarith [sq_nonneg ‖x (k + 1) - xStar‖]
  have halpha_low : (k : ℝ) * (step / L_tau) ≤ S := by
    calc (k : ℝ) * (step / L_tau) = ∑ _i ∈ Finset.Icc 1 k, (step / L_tau) := by simp [hcard]
      _ ≤ S := Finset.sum_le_sum fun i hi ↦ by
          have hi1 := (Finset.mem_Icc.mp hi).1
          rw [hnorm i hi1]
          exact div_le_div_of_nonneg_left hstep.le (norm_pos_iff.mpr (hd0 i hi1)) (hlip i hi1)
  have hsum_pos : 0 < S := lt_of_lt_of_le (by positivity) halpha_low
  have hbest_le : 2 * (bestPenaltyObj F_tau x k - F_tau xStar) * S ≤
      2 * ∑ i ∈ Finset.Icc 1 k, alpha i * (F_tau (x i) - F_tau xStar) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    nlinarith [halpha i (Finset.mem_Icc.mp hi).1, bestPenaltyObj_le F_tau x hk hi]
  have hden : 0 < 2 * S := by positivity
  have hdiv : bestPenaltyObj F_tau x k - F_tau xStar ≤
      (eps ^ 2 + (k : ℝ) * step ^ 2) / (2 * S) + (2 * (k : ℝ) * step * ‖xStar‖) / (2 * S) := by
    rw [← add_div]; exact (le_div_iff₀ hden).mpr (by linarith)
  have hpart1 : (eps ^ 2 + (k : ℝ) * step ^ 2) / (2 * S) ≤
      eps ^ 2 * L_tau / (2 * (k : ℝ) * step) + step * L_tau / 2 := by
    have h1 := div_le_div_of_nonneg_left (a := eps ^ 2 + (k : ℝ) * step ^ 2) (by positivity)
      (by positivity : 0 < 2 * ((k : ℝ) * (step / L_tau)))
      (mul_le_mul_of_nonneg_left halpha_low zero_le_two)
    have h2 : (eps ^ 2 + (k : ℝ) * step ^ 2) / (2 * ((k : ℝ) * (step / L_tau))) =
        eps ^ 2 * L_tau / (2 * (k : ℝ) * step) + step * L_tau / 2 := by field_simp
    linarith
  have hpart2 : (2 * (k : ℝ) * step * ‖xStar‖) / (2 * S) ≤ L_tau * ‖xStar‖ := by
    rw [div_le_iff₀ hden]
    have hkl : (k : ℝ) * step ≤ L_tau * S := by
      have hmul := mul_le_mul_of_nonneg_left halpha_low hL.le
      have hc : L_tau * ((k : ℝ) * (step / L_tau)) = (k : ℝ) * step := by field_simp
      linarith
    nlinarith [norm_nonneg xStar]
  linarith

/-- Corollary 4.1, Part 3 (`\eqref{stepsize3}`, `main.tex:949-952`): when $\alpha_i \ge 0$,
$\sum_{i=1}^\infty \alpha_i = \infty$, and $\sum_{i=1}^\infty \alpha_i^2 < \infty$,
$\varlimsup_{k \to \infty} (\underline{F}^k_\tau - F_\tau(x^*)) \le L_\tau \|x^*\|$. -/
theorem psm_nonsummable_sq_summable_limsup {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps : ℝ}
    (hsub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (halpha : ∀ i ≥ 1, 0 ≤ alpha i)
    (hdiv_sum : Tendsto (fun k ↦ ∑ i ∈ Finset.Icc 1 k, alpha i) atTop atTop)
    (hsq_sum : Summable (fun i ↦ alpha i ^ 2))
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (hopt : IsMinOn F_tau (sparseSet n s) xStar)
    (heps : ‖x 1 - xStar‖ ≤ eps) :
    Filter.limsup (fun k ↦ bestPenaltyObj F_tau x k - F_tau xStar) atTop ≤ L_tau * ‖xStar‖ := by
  set C : ℝ := eps ^ 2 + L_tau ^ 2 * ∑' i : ℕ, alpha i ^ 2
  set ub : ℕ → ℝ := fun k ↦ C / (2 * ∑ i ∈ Finset.Icc 1 k, alpha i) + L_tau * ‖xStar‖
  have hub_tendsto : Tendsto ub atTop (𝓝 (L_tau * ‖xStar‖)) := by
    have h0 := tendsto_const_nhds (x := C).div_atTop
      (Tendsto.const_mul_atTop zero_lt_two hdiv_sum)
    simpa [ub] using h0.add_const (L_tau * ‖xStar‖)
  have hev_le : ∀ᶠ k in atTop, bestPenaltyObj F_tau x k - F_tau xStar ≤ ub k := by
    filter_upwards [eventually_ge_atTop 1, hdiv_sum.eventually_gt_atTop 0] with k hk hsum_pos
    have hb := psm_best_obj_bound hsub hlip halpha hx hproj heps hk hsum_pos
    have hpart := hsq_sum.sum_le_tsum (Finset.Icc 1 k) fun _ _ ↦ sq_nonneg _
    have hden : 0 < 2 * ∑ i ∈ Finset.Icc 1 k, alpha i := by positivity
    have hnum : eps ^ 2 + L_tau ^ 2 * ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2 ≤ C := by
      dsimp [C]; nlinarith [sq_nonneg L_tau]
    have hquot : (eps ^ 2 + L_tau ^ 2 * ∑ i ∈ Finset.Icc 1 k, alpha i ^ 2) /
        (2 * ∑ i ∈ Finset.Icc 1 k, alpha i) ≤ C / (2 * ∑ i ∈ Finset.Icc 1 k, alpha i) :=
      div_le_div_of_nonneg_right hnum hden.le
    rw [add_div] at hquot; dsimp [ub]; linarith
  have hev_ge : ∀ᶠ k in atTop, 0 ≤ bestPenaltyObj F_tau x k - F_tau xStar := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨i, hi, heq⟩ := exists_eq_bestPenaltyObj F_tau x hk
    exact heq ▸ sub_nonneg.mpr (hopt (hx i (Finset.mem_Icc.mp hi).1))
  have hcobdd := isCoboundedUnder_le_of_eventually_le atTop hev_ge
  have hle_ub := Filter.limsup_le_limsup hev_le hcobdd hub_tendsto.isBoundedUnder_le
  rwa [hub_tendsto.limsup_eq] at hle_ub

end StepsizeCorollaries

end Papers.arxiv_2605_16687
