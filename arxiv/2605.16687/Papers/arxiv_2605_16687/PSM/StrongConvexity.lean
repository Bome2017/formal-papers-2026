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

public import Papers.arxiv_2605_16687.PSM.ConvergenceBounds
public import Papers.arxiv_2605_16687.PSM.SubgradientProperties

/-!
# Convergence of the Projected Subgradient Method under Strong Convexity

Linear-recurrence helper, strongly convex one-step descent inequality, and finite-iteration
iterate and best-objective convergence bounds for the deterministic projected subgradient method
(PSM) on `EuclideanSpace ℝ (Fin n)` under $\sigma$-strong convexity and standard Lean axioms.

## Main declarations

- `linear_recurrence_Icc`: explicit finite-product bound for linear recurrences on
  `Finset.Icc 1 k`.
- `psm_strong_convex_one_step`: one-step squared distance inequality under $\sigma$-strong
  convexity (`\eqref{ineq3-32}`).
- `psm_strongly_convex_iterate_bound`: iterate distance bound (Theorem 4.3, Part 1,
  `\eqref{eq3-40}`).
- `psm_strongly_convex_best_obj_bound`: repaired best penalty objective bound with linear
  $\|x^*\|$ (Theorem 4.3, Part 2, `\eqref{3-41}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 4.1
(Theorem 4.3, `\eqref{eq3-40}`, `\eqref{3-41}`, `\eqref{ineq3-32}`, `\eqref{ineq3-40}`,
`\eqref{eq3-43}`).

## Formalization Notes

- Theorem 4.3 (`\eqref{3-41}`, `main.tex:1030`) prints $2\alpha_i L_\tau \|x^*\|^2$ in the
  numerator instead of $2\alpha_i L_\tau \|x^*\|$; `psm_strongly_convex_best_obj_bound` proves
  the corrected bound with linear $\|x^*\|$ matching `\eqref{ineq3-32}` and `\eqref{eq3-40}`.
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Convergence under Strong Convexity (Theorem 4.3) -/

section StrongConvexConvergence

/-- Explicit bound for a one-step linear recurrence $u_{i+1} \le c_i u_i + b_i$ with $c_i \ge 0$
over `Finset.Icc 1 k`. -/
theorem linear_recurrence_Icc (u c b : ℕ → ℝ)
    (hc : ∀ i ≥ 1, 0 ≤ c i) (hstep : ∀ i ≥ 1, u (i + 1) ≤ c i * u i + b i)
    {k : ℕ} (hk : 1 ≤ k) :
    u (k + 1) ≤ (∏ i ∈ Finset.Icc 1 k, c i) * u 1 +
      ∑ t ∈ Finset.Icc 1 k, b t * (∏ i ∈ Finset.Icc (t + 1) k, c i) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton]
    have hemp : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.prod_empty, mul_one]
    exact hstep 1 le_rfl
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hck1 : 0 ≤ c (k + 1) := hc (k + 1) (by omega)
    have h1 := hstep (k + 1) (by omega)
    have hmul : c (k + 1) * u (k + 1) ≤
        c (k + 1) * ((∏ i ∈ Finset.Icc 1 k, c i) * u 1 +
          ∑ t ∈ Finset.Icc 1 k, b t * (∏ i ∈ Finset.Icc (t + 1) k, c i)) :=
      mul_le_mul_of_nonneg_left ih hck1
    have hprod1 : ∏ i ∈ Finset.Icc 1 (k + 1), c i =
        c (k + 1) * ∏ i ∈ Finset.Icc 1 k, c i := by
      rw [hins, Finset.prod_insert hmem]
    have hsum_split :
        ∑ t ∈ Finset.Icc 1 (k + 1), b t * (∏ i ∈ Finset.Icc (t + 1) (k + 1), c i) =
          b (k + 1) +
            c (k + 1) * ∑ t ∈ Finset.Icc 1 k, b t * (∏ i ∈ Finset.Icc (t + 1) k, c i) := by
      rw [hins, Finset.sum_insert hmem]
      have hemp : Finset.Icc (k + 1 + 1) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t + 1 ≤ k + 1 := by
        have := (Finset.mem_Icc.mp ht).2; omega
      have hmem_t : k + 1 ∉ Finset.Icc (t + 1) k := by simp
      have hins_t : Finset.Icc (t + 1) (k + 1) =
          insert (k + 1) (Finset.Icc (t + 1) k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins_t, Finset.prod_insert hmem_t]
      ring
    rw [hprod1, hsum_split]
    linarith

/-- One-step squared distance inequality `\eqref{ineq3-32}` for PSM under $\sigma$-strong
convexity of $F_\tau$. -/
theorem psm_strong_convex_one_step {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ}
    (hconv : StrongConvexOn Set.univ sigma F_tau)
    {xk dk xNext : EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n))
    {alphak L_tau : ℝ}
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hlip : ‖dk‖ ≤ L_tau)
    (halpha_pos : 0 < alphak) (hxk : xk ∈ sparseSet n s)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext) :
    ‖xNext - xStar‖ ^ 2 ≤
      (1 - sigma * alphak) * ‖xk - xStar‖ ^ 2 + alphak ^ 2 * L_tau ^ 2 +
        2 * alphak * L_tau * ‖xStar‖ + 2 * alphak * (F_tau xStar - F_tau xk) := by
  have h1 := psm_step_le_inner xStar halpha_pos.le hxk hproj
  have hsc := StrongConvexOn.subgrad_le hconv hsub xStar
  have hnorm_rev : ‖xStar - xk‖ ^ 2 = ‖xk - xStar‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_rev] at hsc
  have h2 : ⟪dk, xStar - xk⟫_ℝ ≤ F_tau xStar - F_tau xk - (sigma / 2) * ‖xk - xStar‖ ^ 2 := by
    linarith
  have hnorm_sq : ‖dk‖ ^ 2 ≤ L_tau ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have ha1 : alphak ^ 2 * ‖dk‖ ^ 2 ≤ alphak ^ 2 * L_tau ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
  have ha2 : 2 * alphak * ‖dk‖ * ‖xStar‖ ≤ 2 * alphak * L_tau * ‖xStar‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * alphak)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg xStar)
  have ha3 : 2 * alphak * ⟪dk, xStar - xk⟫_ℝ ≤
      2 * alphak * (F_tau xStar - F_tau xk - (sigma / 2) * ‖xk - xStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Theorem 4.3, Part 1: iterate bound under $\sigma$-strong convexity with
$0 < \alpha_i < 1 / \sigma$. -/
theorem psm_strongly_convex_iterate_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ}
    (hconv : StrongConvexOn Set.univ sigma F_tau) (hsigma : 0 < sigma)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau : ℝ}
    (hsub : ∀ i ≥ 1, d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (halpha_pos : ∀ i ≥ 1, 0 < alpha i)
    (halpha_lt : ∀ i ≥ 1, alpha i < 1 / sigma)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (hopt : IsMinOn F_tau (sparseSet n s) xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (‖x 1 - xStar‖ ^ 2 - (2 * L_tau / sigma) * ‖xStar‖) *
        (∏ i ∈ Finset.Icc 1 k, (1 - sigma * alpha i)) +
        L_tau ^ 2 * ∑ t ∈ Finset.Icc 1 k, alpha t ^ 2 *
          (∏ i ∈ Finset.Icc (t + 1) k, (1 - sigma * alpha i)) +
        (2 * L_tau / sigma) * ‖xStar‖ := by
  have hc : ∀ i ≥ 1, 0 ≤ 1 - sigma * alpha i := by
    intro i hi
    have hlt : sigma * alpha i < 1 := (lt_div_iff₀' hsigma).mp (halpha_lt i hi)
    linarith
  have hstep : ∀ i ≥ 1,
      ‖x (i + 1) - xStar‖ ^ 2 - (2 * L_tau / sigma) * ‖xStar‖ ≤
        (1 - sigma * alpha i) * (‖x i - xStar‖ ^ 2 - (2 * L_tau / sigma) * ‖xStar‖) +
          L_tau ^ 2 * alpha i ^ 2 := by
    intro i hi
    have h1 := psm_strong_convex_one_step hconv xStar (hsub i hi) (hlip i hi) (halpha_pos i hi)
      (hx i hi) (hproj i hi)
    have h2 : F_tau xStar - F_tau (x i) ≤ 0 := sub_nonpos.mpr (hopt (hx i hi))
    have halg : (1 - sigma * alpha i) * ((2 * L_tau / sigma) * ‖xStar‖) +
        2 * alpha i * L_tau * ‖xStar‖ = (2 * L_tau / sigma) * ‖xStar‖ := by
      field_simp
      ring
    nlinarith [halpha_pos i hi]
  have hrec := linear_recurrence_Icc
    (fun i ↦ ‖x i - xStar‖ ^ 2 - (2 * L_tau / sigma) * ‖xStar‖)
    (fun i ↦ 1 - sigma * alpha i)
    (fun i ↦ L_tau ^ 2 * alpha i ^ 2) hc hstep hk
  have hsum_factor :
      ∑ t ∈ Finset.Icc 1 k, L_tau ^ 2 * alpha t ^ 2 *
        (∏ i ∈ Finset.Icc (t + 1) k, (1 - sigma * alpha i)) =
        L_tau ^ 2 * ∑ t ∈ Finset.Icc 1 k, alpha t ^ 2 *
          (∏ i ∈ Finset.Icc (t + 1) k, (1 - sigma * alpha i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum_factor] at hrec
  linarith [mul_comm (∏ i ∈ Finset.Icc 1 k, (1 - sigma * alpha i))
    (‖x 1 - xStar‖ ^ 2 - (2 * L_tau / sigma) * ‖xStar‖)]

/-- Theorem 4.3, Part 2: repaired best penalty objective value bound under
$\sigma$-strong convexity with $0 < \alpha_i < 1 / \sigma$ and linear $\|x^*\|$. -/
theorem psm_strongly_convex_best_obj_bound {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ}
    (hconv : StrongConvexOn Set.univ sigma F_tau) (hsigma : 0 < sigma)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau eps : ℝ}
    (hsub : ∀ i ≥ 1, d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i))
    (hlip : ∀ i ≥ 1, ‖d i‖ ≤ L_tau)
    (halpha_pos : ∀ i ≥ 1, 0 < alpha i)
    (halpha_lt : ∀ i ≥ 1, alpha i < 1 / sigma)
    (hx : ∀ i ≥ 1, x i ∈ sparseSet n s)
    (hproj : ∀ i ≥ 1, IsSparseProj s (x i - alpha i • d i) (x (i + 1)))
    (heps : ‖x 1 - xStar‖ ≤ eps)
    {k : ℕ} (hk : 1 ≤ k) :
    bestPenaltyObj F_tau x k - F_tau xStar ≤
      ((∏ i ∈ Finset.Icc 1 k, (1 - sigma * alpha i)) * eps ^ 2) /
        (2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) +
        (∑ i ∈ Finset.Icc 1 k, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) /
          (2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
            (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) := by
  have hc_pos : ∀ i ≥ 1, 0 < 1 - sigma * alpha i := by
    intro i hi
    have hlt : sigma * alpha i < 1 := (lt_div_iff₀' hsigma).mp (halpha_lt i hi)
    linarith
  have hstep : ∀ i ≥ 1,
      ‖x (i + 1) - xStar‖ ^ 2 ≤
        (1 - sigma * alpha i) * ‖x i - xStar‖ ^ 2 +
          ((L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) -
            2 * alpha i * (F_tau (x i) - F_tau xStar)) := by
    intro i hi
    have h1 := psm_strong_convex_one_step hconv xStar (hsub i hi) (hlip i hi) (halpha_pos i hi)
      (hx i hi) (hproj i hi)
    linarith
  have hrec := linear_recurrence_Icc
    (fun i ↦ ‖x i - xStar‖ ^ 2)
    (fun i ↦ 1 - sigma * alpha i)
    (fun i ↦ (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) -
      2 * alpha i * (F_tau (x i) - F_tau xStar))
    (fun i hi ↦ (hc_pos i hi).le) hstep hk
  have hsum_split :
      ∑ i ∈ Finset.Icc 1 k,
        ((L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) -
          2 * alpha i * (F_tau (x i) - F_tau xStar)) *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j)) =
        (∑ i ∈ Finset.Icc 1 k, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) -
          2 * ∑ i ∈ Finset.Icc 1 k, (F_tau (x i) - F_tau xStar) *
            (alpha i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_split] at hrec
  have hprod_nonneg : ∀ i : ℕ, 0 ≤ ∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j) := by
    intro i
    refine Finset.prod_nonneg fun j hj ↦ ?_
    exact (hc_pos j (by have := (Finset.mem_Icc.mp hj).1; omega)).le
  have hweight_nonneg : ∀ i ∈ Finset.Icc 1 k,
      0 ≤ alpha i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j)) := by
    intro i hi
    exact mul_nonneg (halpha_pos i (Finset.mem_Icc.mp hi).1).le (hprod_nonneg i)
  have hweight_pos : 0 < ∑ i ∈ Finset.Icc 1 k,
      alpha i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j)) := by
    refine Finset.sum_pos' hweight_nonneg ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    refine mul_pos (halpha_pos 1 le_rfl) ?_
    refine Finset.prod_pos fun j hj ↦ ?_
    exact hc_pos j (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hbest_le :
      (bestPenaltyObj F_tau x k - F_tau xStar) *
        (2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) ≤
        2 * ∑ i ∈ Finset.Icc 1 k, (F_tau (x i) - F_tau xStar) *
          (alpha i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) := by
    have hrew : (bestPenaltyObj F_tau x k - F_tau xStar) *
        (2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) =
        2 * ∑ i ∈ Finset.Icc 1 k, (bestPenaltyObj F_tau x k - F_tau xStar) *
          (alpha i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (bestPenaltyObj_le F_tau x hk hi) _) (hweight_nonneg i hi)
  have hprod1_nonneg : 0 ≤ ∏ i ∈ Finset.Icc 1 k, (1 - sigma * alpha i) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    exact (hc_pos i (Finset.mem_Icc.mp hi).1).le
  have heps_sq : ‖x 1 - xStar‖ ^ 2 ≤ eps ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) heps 2
  have hcomb :
      (bestPenaltyObj F_tau x k - F_tau xStar) *
        (2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j))) ≤
        (∏ i ∈ Finset.Icc 1 k, (1 - sigma * alpha i)) * eps ^ 2 +
          ∑ i ∈ Finset.Icc 1 k, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) *
            (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j)) := by
    nlinarith [sq_nonneg ‖x (k + 1) - xStar‖]
  have hden : 0 < 2 * ∑ i ∈ Finset.Icc 1 k, alpha i *
      (∏ j ∈ Finset.Icc (i + 1) k, (1 - sigma * alpha j)) := by positivity
  rw [← add_div]
  exact (le_div_iff₀ hden).mpr hcomb

end StrongConvexConvergence

end Papers.arxiv_2605_16687
