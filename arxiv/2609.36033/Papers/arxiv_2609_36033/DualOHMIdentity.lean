module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36033.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Deterministic Dual-OHM Potential Identity and Convex Unrolling

This module proves the deterministic Lyapunov potential identity, pointwise residual comparison,
convex-combination unrolling, and Jensen squared-norm bounds for `dualOHM` from Appendix A of
Yoon and Loizou, *Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding*
(`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.potentialU`, `Papers.arxiv_2609_36033.potentialU_def`: Lyapunov
  potential $U_k$ for arbitrary maps $T_0, \ldots, T_{N-2}$.
- `Papers.arxiv_2609_36033.quadQ`, `Papers.arxiv_2609_36033.quadQ_def`: quadratic
  discrepancy $Q_k = \frac{1}{2}(\|x_k - x_{N-1}\|^2 - \|T_k(x_k) - T(x_{N-1})\|^2)$.
- `Papers.arxiv_2609_36033.potentialU_sub_succ`, `Papers.arxiv_2609_36033.potentialU_last`,
  `Papers.arxiv_2609_36033.potentialU_zero`: step difference $U_k - U_{k+1} = 2 a_{N,k} Q_k$
  and boundary evaluations $U_{N-1} = 0$ and $U_0$.
- `Papers.arxiv_2609_36033.dualOHM_terminal_identity`: terminal identity for arbitrary maps.
- `Papers.arxiv_2609_36033.dualOHM_residual_comparison_pointwise`: pathwise residual comparison
  for $1$-Lipschitz $T_{\mathrm{det}}$ with fixed point $x_\star$.
- `Papers.arxiv_2609_36033.dualOHM_unroll`, `Papers.arxiv_2609_36033.sum_aCoeff_range`,
  `Papers.arxiv_2609_36033.dualOHM_weights_sum_eq_one`: unrolled convex-combination expression
  for $x_j$ and weight-sum identities.
- `Papers.arxiv_2609_36033.norm_sq_convex_comb`,
  `Papers.arxiv_2609_36033.norm_sq_dualOHM_sub_le`: Jensen squared-norm bounds for convex
  combinations and `dualOHM` iterates.

## Source correspondence

- `lem:app-identity`, `eq:app-terminal-identity` (`sections/appendix.tex`): `quadQ`,
  `potentialU`, `potentialU_sub_succ` (`eq:S-Dual-OHM-Lyapunov`), `potentialU_last`,
  `potentialU_zero`, `dualOHM_terminal_identity`.
- `eq:app-residual-comparison` (`sections/appendix.tex`):
  `dualOHM_residual_comparison_pointwise` (pathwise form prior to expectation).
- `eq:app-positive` (`sections/appendix.tex`): `dualOHM_unroll`, `norm_sq_dualOHM_sub_le`,
  `norm_sq_convex_comb`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_36033

/-! ### Lyapunov Potential and Terminal Identity -/

section PotentialIdentity

/-- Lyapunov potential $U_k$ for the dual-anchor iteration with arbitrary maps `T` and reference
operator `T_det`. -/
noncomputable def potentialU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) (k : ℕ) : ℝ :=
  let x := dualOHM N T x₀;
  let prev := if k = 0 then x₀ else T (k - 1) (x (k - 1));
  let y := x (N - 1);
  let r := y - T_det y;
  (-(((N : ℝ) - k - 1) / ((N : ℝ) - k))) * ‖(prev - x k) + r‖ ^ 2 +
    (2 / ((N : ℝ) - k)) * ⟪(prev - x k) + r, x k - y⟫_ℝ

/-- Definitional unfolding of `potentialU`. -/
theorem potentialU_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) (k : ℕ) :
    potentialU N T T_det x₀ k =
      -(((N : ℝ) - k - 1) / ((N : ℝ) - k)) *
          ‖((if k = 0 then x₀ else T (k - 1) (dualOHM N T x₀ (k - 1))) - dualOHM N T x₀ k) +
            (dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1)))‖ ^ 2 +
        (2 / ((N : ℝ) - k)) *
          ⟪((if k = 0 then x₀ else T (k - 1) (dualOHM N T x₀ (k - 1))) - dualOHM N T x₀ k) +
            (dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1))),
            dualOHM N T x₀ k - dualOHM N T x₀ (N - 1)⟫_ℝ :=
  rfl

/-- Quadratic discrepancy $Q_k = \frac{1}{2}(\|x_k - x_{N-1}\|^2 -
\|T_k(x_k) - T_{\mathrm{det}}(x_{N-1})\|^2)$ at step `k`. -/
noncomputable def quadQ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (N : ℕ) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖dualOHM N T x₀ k - dualOHM N T x₀ (N - 1)‖ ^ 2 -
      ‖T k (dualOHM N T x₀ k) - T_det (dualOHM N T x₀ (N - 1))‖ ^ 2)

/-- Definitional unfolding of `quadQ`. -/
theorem quadQ_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (N : ℕ) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) (k : ℕ) :
    quadQ N T T_det x₀ k =
      (1 / 2 : ℝ) *
        (‖dualOHM N T x₀ k - dualOHM N T x₀ (N - 1)‖ ^ 2 -
          ‖T k (dualOHM N T x₀ k) - T_det (dualOHM N T x₀ (N - 1))‖ ^ 2) :=
  rfl

/-- One-step telescoping difference `potentialU ... k - potentialU ... (k + 1) =
2 * aCoeff N k * quadQ ... k` for `k + 1 < N`. -/
theorem potentialU_sub_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N k : ℕ} {T : ℕ → H → H} {T_det : H → H} {x₀ : H} (hk : k + 1 < N) :
    potentialU N T T_det x₀ k - potentialU N T T_det x₀ (k + 1) =
      2 * aCoeff N k * quadQ N T T_det x₀ k := by
  let x := dualOHM N T x₀
  let prev := if k = 0 then x₀ else T (k - 1) (x (k - 1))
  let y := x (N - 1)
  let r := y - T_det y
  let u : H := (prev - x k) + r
  let d : H := x k - y
  let w : H := T k (x k) - prev
  let m : ℝ := (N : ℝ) - k
  have hk1 : (k : ℝ) + 1 < N := by exact_mod_cast hk
  have hm0' : (N : ℝ) - k ≠ 0 := by linarith
  have hm0 : m ≠ 0 := hm0'
  have hm1 : m - 1 ≠ 0 := by dsimp [m]; linarith
  have hprev_succ :
      (if k + 1 = 0 then x₀ else T (k + 1 - 1) (x (k + 1 - 1))) = T k (x k) := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hx_succ : x (k + 1) = x k + (((N : ℝ) - k - 1) / ((N : ℝ) - k)) • w :=
    dualOHM_succ N T x₀ k
  have hu_succ : (T k (x k) - x (k + 1)) + r = u + (1 / m) • w := by
    rw [hx_succ]
    have hcoeff : (1 : ℝ) - ((N : ℝ) - k - 1) / ((N : ℝ) - k) = 1 / m := by
      dsimp [m]
      field_simp [hm0']
      ring
    calc
      (T k (x k) - (x k + (((N : ℝ) - k - 1) / ((N : ℝ) - k)) • w)) + r
          = u + (1 : ℝ) • w - (((N : ℝ) - k - 1) / ((N : ℝ) - k)) • w := by
            rw [one_smul]
            dsimp [u, w]
            abel
      _ = u + (1 - ((N : ℝ) - k - 1) / ((N : ℝ) - k)) • w := by
            rw [add_sub_assoc, ← sub_smul]
      _ = u + (1 / m) • w := by rw [hcoeff]
  have hd_succ : x (k + 1) - y = d + ((m - 1) / m) • w := by
    rw [hx_succ]
    dsimp [d, m]
    abel
  have hT_diff : T k (x k) - T_det y = u + d + w := by
    dsimp [u, d, w, r]
    abel
  have hk_cast1 : (N : ℝ) - ((k + 1 : ℕ) : ℝ) = m - 1 := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hk_cast2 : (N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1 = m - 2 := by
    rw [hk_cast1]
    ring
  rw [potentialU_def, potentialU_def, quadQ_def, aCoeff_def]
  change -((m - 1) / m) * ‖u‖ ^ 2 + (2 / m) * ⟪u, d⟫_ℝ -
      (-(((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) *
          ‖((if k + 1 = 0 then x₀ else T (k + 1 - 1) (x (k + 1 - 1))) - x (k + 1)) + r‖ ^ 2 +
        (2 / ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) *
          ⟪((if k + 1 = 0 then x₀ else T (k + 1 - 1) (x (k + 1 - 1))) - x (k + 1)) + r,
            x (k + 1) - y⟫_ℝ) =
    2 * (1 / (m * (m - 1))) * ((1 / 2 : ℝ) * (‖d‖ ^ 2 - ‖T k (x k) - T_det y‖ ^ 2))
  rw [hprev_succ, hu_succ, hd_succ, hT_diff, hk_cast2, hk_cast1]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm d u, real_inner_comm w u,
    real_inner_comm w d]
  field_simp [hm0, hm1]
  ring

/-- Vanishing of the Lyapunov potential at the terminal index `N - 1` for `2 ≤ N`. -/
theorem potentialU_last {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {T : ℕ → H → H} {T_det : H → H} {x₀ : H} (hN : 2 ≤ N) :
    potentialU N T T_det x₀ (N - 1) = 0 := by
  rw [potentialU_def]
  have h1 : 1 ≤ N := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast, sub_self, inner_zero_right]
  ring

/-- Explicit evaluation of `potentialU` at `k = 0`. -/
theorem potentialU_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) :
    potentialU N T T_det x₀ 0 =
      -(((N : ℝ) - 1) / (N : ℝ)) *
          ‖dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1))‖ ^ 2 +
        (2 / (N : ℝ)) *
          ⟪dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1)),
            x₀ - dualOHM N T x₀ (N - 1)⟫_ℝ := by
  rw [potentialU_def]
  simp only [↓reduceIte, dualOHM_zero, sub_self, zero_add, Nat.cast_zero, sub_zero]

/-- Terminal identity for `dualOHM` run with arbitrary maps `T` and reference map `T_det`. -/
theorem dualOHM_terminal_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (hN : 2 ≤ N) (T : ℕ → H → H) (T_det : H → H) (x₀ : H) :
    (0 : ℝ) =
      (((N : ℝ) - 1) / 4) * ‖dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1))‖ ^ 2 +
        (1 / 2) *
          ⟪dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1)),
            dualOHM N T x₀ (N - 1) - x₀⟫_ℝ +
        ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
  have htel :
      ∑ k ∈ Finset.range (N - 1),
          (potentialU N T T_det x₀ k - potentialU N T T_det x₀ (k + 1)) =
        potentialU N T T_det x₀ 0 - potentialU N T T_det x₀ (N - 1) :=
    Finset.sum_range_sub' (potentialU N T T_det x₀) (N - 1)
  have hcongr :
      ∑ k ∈ Finset.range (N - 1),
          (potentialU N T T_det x₀ k - potentialU N T T_det x₀ (k + 1)) =
        2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k + 1 < N := by
      have := Finset.mem_range.mp hk
      omega
    rw [potentialU_sub_succ hk_lt]
    ring
  have hU0 :
      potentialU N T T_det x₀ 0 =
        2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
    rw [potentialU_last hN, sub_zero] at htel
    exact htel.symm.trans hcongr
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinner_neg :
      ⟪dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1)),
        x₀ - dualOHM N T x₀ (N - 1)⟫_ℝ =
      -⟪dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1)),
        dualOHM N T x₀ (N - 1) - x₀⟫_ℝ := by
    rw [← neg_sub (dualOHM N T x₀ (N - 1)) x₀, inner_neg_right]
  have hmul := congrArg (fun z : ℝ ↦ ((N : ℝ) / 4) * z) hU0
  rw [potentialU_zero, hinner_neg] at hmul
  field_simp [hN_pos.ne'] at hmul
  linarith

/-- Pointwise residual comparison bound for `dualOHM` when `T_det` is `1`-Lipschitz with fixed
point `xstar`. -/
theorem dualOHM_residual_comparison_pointwise {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {T_det : H → H} {xstar : H} (hN : 2 ≤ N)
    (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (T : ℕ → H → H) (x₀ : H) :
    ‖dualOHM N T x₀ (N - 1) - T_det (dualOHM N T x₀ (N - 1))‖ ^ 2 ≤
      4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
        4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
  let y := dualOHM N T x₀ (N - 1)
  let r := y - T_det y
  have hnonexp : ‖T_det y - xstar‖ ≤ ‖y - xstar‖ := by
    simpa [hfix, dist_eq_norm] using hLip.dist_le_mul y xstar
  have hsq_nonneg : 0 ≤ ‖y - xstar‖ ^ 2 - ‖T_det y - xstar‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hnonexp 2)
  have hexp :
      ‖y - xstar‖ ^ 2 - ‖T_det y - xstar‖ ^ 2 = 2 * ⟪r, y - xstar⟫_ℝ - ‖r‖ ^ 2 := by
    have hdiff : T_det y - xstar = (y - xstar) - r := by dsimp [r]; abel
    rw [hdiff, norm_sub_sq_real (y - xstar) r, real_inner_comm (y - xstar) r]
    ring
  have hr_ge : (1 / 2 : ℝ) * ‖r‖ ^ 2 ≤ ⟪r, y - xstar⟫_ℝ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcs_sq : 0 ≤ ‖((N : ℝ) / 2) • r + (xstar - x₀)‖ ^ 2 := sq_nonneg _
  have hcs_exp :
      ‖((N : ℝ) / 2) • r + (xstar - x₀)‖ ^ 2 =
        ((N : ℝ) ^ 2 / 4) * ‖r‖ ^ 2 + (N : ℝ) * ⟪r, xstar - x₀⟫_ℝ + ‖x₀ - xstar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      norm_sub_rev xstar x₀]
    ring
  have hcs_div :
      0 ≤ ((N : ℝ) / 8) * ‖r‖ ^ 2 + (1 / 2) * ⟪r, xstar - x₀⟫_ℝ +
        ‖x₀ - xstar‖ ^ 2 / (2 * (N : ℝ)) := by
    have h1 : 0 ≤ ‖((N : ℝ) / 2) • r + (xstar - x₀)‖ ^ 2 / (2 * (N : ℝ)) :=
      div_nonneg hcs_sq (by positivity)
    rw [hcs_exp] at h1
    have h2 :
        (((N : ℝ) ^ 2 / 4) * ‖r‖ ^ 2 + (N : ℝ) * ⟪r, xstar - x₀⟫_ℝ + ‖x₀ - xstar‖ ^ 2) /
            (2 * (N : ℝ)) =
          ((N : ℝ) / 8) * ‖r‖ ^ 2 + (1 / 2) * ⟪r, xstar - x₀⟫_ℝ +
            ‖x₀ - xstar‖ ^ 2 / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  have hsplit : ⟪r, y - x₀⟫_ℝ = ⟪r, y - xstar⟫_ℝ + ⟪r, xstar - x₀⟫_ℝ := by
    rw [show y - x₀ = (y - xstar) + (xstar - x₀) by abel, inner_add_right]
  have hid := dualOHM_terminal_identity hN T T_det x₀
  change (0 : ℝ) =
      (((N : ℝ) - 1) / 4) * ‖r‖ ^ 2 + (1 / 2) * ⟪r, y - x₀⟫_ℝ +
        ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k at hid
  have hmid :
      ((N : ℝ) / 8) * ‖r‖ ^ 2 ≤
        ‖x₀ - xstar‖ ^ 2 / (2 * (N : ℝ)) -
          ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmid (show (0 : ℝ) ≤ 8 / (N : ℝ) by positivity)
  change ‖r‖ ^ 2 ≤
      4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
        4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k
  have hlhs :
      (8 / (N : ℝ)) * (((N : ℝ) / 8) * ‖r‖ ^ 2) = ‖r‖ ^ 2 := by
    field_simp [hN_pos.ne']
  have hrhs :
      (8 / (N : ℝ)) *
          (‖x₀ - xstar‖ ^ 2 / (2 * (N : ℝ)) -
            ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k) =
        4 * ‖x₀ - xstar‖ ^ 2 / (N : ℝ) ^ 2 -
          4 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * quadQ N T T_det x₀ k := by
    field_simp [hN_pos.ne']
    ring
  linarith

end PotentialIdentity

/-! ### Convex-Combination Unrolling and Squared-Norm Bounds -/

section UnrollingAndJensen

/-- Partial telescoping sum $\sum_{t=0}^{m-1} a_{N,t} = \frac{1}{N - m} - \frac{1}{N}$ for
`m < N`. -/
theorem sum_aCoeff_range {N m : ℕ} (hm : m < N) :
    ∑ t ∈ Finset.range m, aCoeff N t = 1 / ((N : ℝ) - m) - 1 / (N : ℝ) := by
  have hcongr :
      ∑ t ∈ Finset.range m, aCoeff N t =
        ∑ t ∈ Finset.range m, (1 / ((N : ℝ) - (t + 1 : ℕ)) - 1 / ((N : ℝ) - t)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t + 1 < N := by
      have := Finset.mem_range.mp ht
      omega
    rw [aCoeff_eq_sub ht', Nat.cast_add, Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_range_sub (fun t ↦ 1 / ((N : ℝ) - t)) m]
  simp only [Nat.cast_zero, sub_zero]

/-- Unrolled convex-combination representation of `dualOHM N T x₀ j` for `1 ≤ j` and `j < N`. -/
theorem dualOHM_unroll {H : Type*} [AddCommGroup H] [Module ℝ H]
    {N j : ℕ} {T : ℕ → H → H} {x₀ : H} (hj1 : 1 ≤ j) (hjN : j < N) :
    dualOHM N T x₀ j =
      (1 / (N : ℝ)) • x₀ +
        (∑ t ∈ Finset.range (j - 1), aCoeff N t • T t (dualOHM N T x₀ t)) +
        (((N : ℝ) - j) / ((N : ℝ) - j + 1)) • T (j - 1) (dualOHM N T x₀ (j - 1)) := by
  revert hjN
  induction j, hj1 using Nat.le_induction with
  | base =>
      intro hN1
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      conv_lhs => rw [show (1 : ℕ) = 0 + 1 from rfl, dualOHM_succ]
      simp only [dualOHM_zero, ↓reduceIte, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        add_zero, Nat.cast_zero, sub_zero, Nat.cast_one, smul_sub]
      have hsub :
          x₀ + (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ - (((N : ℝ) - 1) / (N : ℝ)) • x₀ =
            (1 - ((N : ℝ) - 1) / (N : ℝ)) • x₀ + (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ := by
        rw [sub_smul, one_smul]
        abel
      have h1 : x₀ + ((((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ - (((N : ℝ) - 1) / (N : ℝ)) • x₀) =
          (1 - ((N : ℝ) - 1) / (N : ℝ)) • x₀ + (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ := by
        rw [← add_sub_assoc]
        exact hsub
      have hcoef1 : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
        field_simp [hN0]
        ring
      have hcoef2 : ((N : ℝ) - 1) / ((N : ℝ) - 1 + 1) = ((N : ℝ) - 1) / (N : ℝ) := by
        ring
      rw [h1, hcoef1, hcoef2]
  | succ j hj1 ih =>
      intro hjN
      have hjN' : j < N := by omega
      have ih' := ih hjN'
      have hj0 : j ≠ 0 := by omega
      have hm0 : (N : ℝ) - j ≠ 0 := by
        have : (j : ℝ) < N := by exact_mod_cast hjN'
        linarith
      have hm1 : (N : ℝ) - j + 1 ≠ 0 := by
        have : (j : ℝ) < N := by exact_mod_cast hjN'
        linarith
      have hrange :
          ∑ t ∈ Finset.range ((j + 1) - 1), aCoeff N t • T t (dualOHM N T x₀ t) =
            (∑ t ∈ Finset.range (j - 1), aCoeff N t • T t (dualOHM N T x₀ t)) +
              aCoeff N (j - 1) • T (j - 1) (dualOHM N T x₀ (j - 1)) := by
        rw [Nat.add_sub_cancel, show j = (j - 1) + 1 from (Nat.sub_add_cancel hj1).symm,
          Finset.sum_range_succ]
        simp only [Nat.sub_add_cancel hj1]
      have h1 : (N : ℝ) - ((j : ℝ) - 1) = (N : ℝ) - j + 1 := by ring
      have h2 : (N : ℝ) - j + 1 - 1 = (N : ℝ) - j := by ring
      have hcoef_prev :
          ((N : ℝ) - j) / ((N : ℝ) - j + 1) - ((N : ℝ) - j - 1) / ((N : ℝ) - j) =
            aCoeff N (j - 1) := by
        rw [aCoeff_def, Nat.cast_sub hj1, Nat.cast_one, h1, h2]
        field_simp [hm0, hm1]
        ring
      have hcoef_last :
          ((N : ℝ) - j - 1) / ((N : ℝ) - j) =
            ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have hprev :
          (if j = 0 then x₀ else T (j - 1) (dualOHM N T x₀ (j - 1))) =
            T (j - 1) (dualOHM N T x₀ (j - 1)) := by
        simp only [hj0, ↓reduceIte]
      rw [dualOHM_succ, hprev]
      conv_lhs => arg 1; rw [ih']
      rw [hrange, Nat.add_sub_cancel, smul_sub, ← hcoef_prev, sub_smul, hcoef_last]
      abel

/-- Sum of the weights in the unrolled `dualOHM` representation equals `1`. -/
theorem dualOHM_weights_sum_eq_one {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    1 / (N : ℝ) + ∑ t ∈ Finset.range (j - 1), aCoeff N t +
        ((N : ℝ) - j) / ((N : ℝ) - j + 1) =
      1 := by
  have hsum :
      ∑ t ∈ Finset.range (j - 1), aCoeff N t = 1 / ((N : ℝ) - (j - 1 : ℕ)) - 1 / (N : ℝ) :=
    sum_aCoeff_range (by omega)
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hsub : (N : ℝ) - ((j : ℝ) - 1) = (N : ℝ) - j + 1 := by ring
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hden : (N : ℝ) - j + 1 ≠ 0 := by
    have : (j : ℝ) < N := by exact_mod_cast hjN
    linarith
  rw [hsum, hj_cast, hsub]
  field_simp [hden, hN0]
  ring

/-- Jensen inequality for the squared norm of a convex combination with distinguished endpoints
`w₀ • y₀ + ∑ t ∈ s, w t • y t + w_last • y_last`. -/
theorem norm_sq_convex_comb {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Finset ι} {w₀ w_last : ℝ} {w : ι → ℝ} {y₀ y_last : H} {y : ι → H}
    (hw₀ : 0 ≤ w₀) (hw : ∀ t ∈ s, 0 ≤ w t) (hw_last : 0 ≤ w_last)
    (hsum : w₀ + ∑ t ∈ s, w t + w_last = 1) :
    ‖w₀ • y₀ + ∑ t ∈ s, w t • y t + w_last • y_last‖ ^ 2 ≤
      w₀ * ‖y₀‖ ^ 2 + ∑ t ∈ s, w t * ‖y t‖ ^ 2 + w_last * ‖y_last‖ ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  have hsum' : w_last + ∑ j ∈ Finset.insertNone s, Option.elim j w₀ w = 1 := by
    simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
    linarith
  have hle :=
    hconv.map_add_sum_le (p := fun j ↦ Option.elim j y₀ y)
      (Finset.forall_mem_insertNone.mpr ⟨hw₀, hw⟩) hsum'
      (fun _ _ ↦ Set.mem_univ _) hw_last (Set.mem_univ y_last)
  simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some, smul_eq_mul] at hle
  have hvec :
      w_last • y_last + (w₀ • y₀ + ∑ x ∈ s, w x • y x) =
        w₀ • y₀ + ∑ t ∈ s, w t • y t + w_last • y_last := by
    abel
  rw [hvec] at hle
  linarith

/-- Squared-norm bound for `dualOHM N T x₀ j - xstar` via convexity of `‖·‖^2` and unrolling. -/
theorem norm_sq_dualOHM_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N j : ℕ} {T : ℕ → H → H} {x₀ : H} (hj1 : 1 ≤ j) (hjN : j < N) (xstar : H) :
    ‖dualOHM N T x₀ j - xstar‖ ^ 2 ≤
      (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
        (∑ t ∈ Finset.range (j - 1), aCoeff N t * ‖T t (dualOHM N T x₀ t) - xstar‖ ^ 2) +
        (((N : ℝ) - j) / ((N : ℝ) - j + 1)) *
          ‖T (j - 1) (dualOHM N T x₀ (j - 1)) - xstar‖ ^ 2 := by
  have hsum := dualOHM_weights_sum_eq_one hj1 hjN
  have hdiff :
      dualOHM N T x₀ j - xstar =
        (1 / (N : ℝ)) • (x₀ - xstar) +
          (∑ t ∈ Finset.range (j - 1), aCoeff N t • (T t (dualOHM N T x₀ t) - xstar)) +
          (((N : ℝ) - j) / ((N : ℝ) - j + 1)) •
            (T (j - 1) (dualOHM N T x₀ (j - 1)) - xstar) := by
    rw [dualOHM_unroll hj1 hjN]
    have h1 :
        xstar =
          (1 / (N : ℝ) + ∑ t ∈ Finset.range (j - 1), aCoeff N t +
              ((N : ℝ) - j) / ((N : ℝ) - j + 1)) • xstar := by
      rw [hsum, one_smul]
    conv_lhs => rhs; rw [h1]
    simp only [add_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  have hw₀ : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hw : ∀ t ∈ Finset.range (j - 1), 0 ≤ aCoeff N t := fun t ht ↦
    (aCoeff_pos (by have := Finset.mem_range.mp ht; omega)).le
  have hw_last : (0 : ℝ) ≤ ((N : ℝ) - j) / ((N : ℝ) - j + 1) := by
    have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
    exact div_nonneg (by linarith) (by linarith)
  rw [hdiff]
  exact norm_sq_convex_comb hw₀ hw hw_last hsum

end UnrollingAndJensen

end Papers.arxiv_2609_36033
