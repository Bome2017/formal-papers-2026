module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28249.ExponentExpansion
public import Papers.arxiv_2608_28249.SaddlePointAsymptotics

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Main Theorems, Case-1 Erratum Repair, Remarks, and Non-Vacuity

Assembles the full statement of Theorem 3.4 (`thm:3.4`), establishes the explicit `k = 3`
Taylor coefficients `bCoeff 2 3 = 1 / 24` and `bCoeff q 3 = -1 / 12` (`q ≥ 3`), refutes the
omitted cubic term in the introductory partial statement (`thm:3.4_partial`, `main.tex:148`)
while proving its Case-1 repair, formalizes Remarks 1, 2, and 3 (`main.tex:153-167, 249-251`),
and verifies joint non-vacuity across the `q = 2` and `q = 3` regimes.

## Main declarations

- `Papers.arxiv_2608_28249.expTarget`, `Papers.arxiv_2608_28249.expTarget_def`,
  `Papers.arxiv_2608_28249.expTarget_pos`,
  `Papers.arxiv_2608_28249.saddleTarget_eq_expTarget`,
  `Papers.arxiv_2608_28249.expform_approx`, `Papers.arxiv_2608_28249.thm_3_4`:
  exponential asymptotic formula (`eq:{thm:3.4}:expform`) and full Theorem 3.4.
- `Papers.arxiv_2608_28249.bCoeff_two_three`,
  `Papers.arxiv_2608_28249.bCoeff_ge_three_three`,
  `Papers.arxiv_2608_28249.thm_3_4_partial_counterexample`,
  `Papers.arxiv_2608_28249.thm_3_4_partial_repaired`:
  explicit `k = 3` coefficients and Case-1 refutation/repair of `thm:3.4_partial`.
- `Papers.arxiv_2608_28249.mem_discreteAverageSet_lqBall_pow`,
  `Papers.arxiv_2608_28249.discreteAverageOp_lqBall_denominator_equiv`,
  `Papers.arxiv_2608_28249.remark_2_coefficient_stabilization`,
  `Papers.arxiv_2608_28249.remark_3_truncated_expform`:
  formalization of Remarks 1, 2, and 3.
- `Papers.arxiv_2608_28249.main_hypotheses_nonvacuous`:
  joint satisfiability witness across `q = 2` and `q = 3` (`n = 1, 2`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`):
- Section 1 (`main.tex:140-167`): `\label{thm:3.4_partial}`,
  `discreteAverageOp` (Remark 1), and coefficient stabilization (Remark 2).
- Section 2 (`main.tex:229-251`): `\label{thm:3.4}`, `\label{eq:{thm:3.4}:hform}`,
  `\label{eq:{thm:3.4}:expform}`, and truncated expansion (Remark 3).

## Formalization Notes

In `main.tex:148`, the introductory statement `\label{thm:3.4_partial}` omits the cubic term
`b_{3,q} α^3` (`b_{3,2} = 1 / 24` and `b_{3,q} = -1 / 12` for `q ≥ 3`). Theorem
`thm_3_4_partial_counterexample` refutes the literal `main.tex:148` expansion for arbitrary
complex tail coefficients, and `thm_3_4_partial_repaired` establishes the corrected theorem
on `Metric.closedBall 0 ((1 / 64 : ℝ) ^ 4)`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. Exponential Asymptotic Target and Full Theorem 3.4 -/

section Theorem34

/-- Exponential saddle-point asymptotic target
`2^n * (n / d)^{-n} / √n * exp(n * Re(b_q(n / d)))`. -/
noncomputable def expTarget (d q n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * ((n : ℝ) / d) ^ (-(n : ℤ)) / Real.sqrt n *
    Real.exp ((n : ℝ) * (bq q (((n : ℝ) / d : ℝ) : ℂ)).re)

/-- Definitional unfolding of `expTarget`. -/
theorem expTarget_def (d q n : ℕ) :
    expTarget d q n =
      (2 : ℝ) ^ n * ((n : ℝ) / d) ^ (-(n : ℤ)) / Real.sqrt n *
        Real.exp ((n : ℝ) * (bq q (((n : ℝ) / d : ℝ) : ℂ)).re) := by
  rfl

/-- Strict positivity `0 < expTarget d q n` for `1 ≤ d` and `1 ≤ n`. -/
theorem expTarget_pos {d q n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) : 0 < expTarget d q n := by
  rw [expTarget_def]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd : 0 < (n : ℝ) / d := div_pos hn0 hd0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  positivity

private lemma saddleTarget_eq_expTarget_of_lt {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) < (1 / 64 : ℝ) ^ 3 * d) :
    saddleTarget d q n = expTarget d q n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd0 : (0 : ℝ) < d := by nlinarith
  have hd : 1 ≤ d := Nat.cast_pos.mp hd0
  have hα : (n : ℝ) / d < (1 / 64 : ℝ) ^ 3 := (div_lt_iff₀ hd0).mpr hnd
  rw [saddleTarget_def, expTarget_def, exp_saddlePoint_eq_bq hq2 hd hn hα]
  ring

/-- Equality `saddleTarget d q n = expTarget d q n` on the uniform small-scale regime
`2 ≤ q`, `1 ≤ n`, and `n ≤ (1 / 64) ^ 4 * d`. -/
theorem saddleTarget_eq_expTarget {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * d) :
    saddleTarget d q n = expTarget d q n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd0 : (0 : ℝ) < d := by nlinarith
  exact saddleTarget_eq_expTarget_of_lt hq2 hn (hnd.trans_lt (by nlinarith))

private lemma approxEquiv_mono {α : Type*} {P P' : α → Prop} {Γ Δ : α → ℝ}
    (hsub : ∀ a, P' a → P a) (h : approxEquiv P Γ Δ) : approxEquiv P' Γ Δ := by
  rw [approxEquiv_def] at h ⊢; obtain ⟨C, hC, hbd⟩ := h
  exact ⟨C, hC, fun a ha ↦ hbd a (hsub a ha)⟩

private lemma approxEquiv_congr_right {α : Type*} {P : α → Prop} {Γ Δ₁ Δ₂ : α → ℝ}
    (heq : ∀ a, P a → Δ₁ a = Δ₂ a) (h : approxEquiv P Γ Δ₁) : approxEquiv P Γ Δ₂ := by
  rw [approxEquiv_def] at h ⊢; obtain ⟨C, hC, hbd⟩ := h
  exact ⟨C, hC, fun a ha ↦ heq a ha ▸ hbd a ha⟩

private lemma approxEquiv_congr_left {α : Type*} {P : α → Prop} {Γ₁ Γ₂ Δ : α → ℝ}
    (heq : ∀ a, P a → Γ₁ a = Γ₂ a) (h : approxEquiv P Γ₁ Δ) : approxEquiv P Γ₂ Δ := by
  rw [approxEquiv_def] at h ⊢; obtain ⟨C, hC, hbd⟩ := h
  exact ⟨C, hC, fun a ha ↦ heq a ha ▸ hbd a ha⟩

private lemma expform_approx_of_lt {c : ℝ} (hc : c < (1 / 64 : ℝ) ^ 3) :
    approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1)
        (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ expTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1)
        (fun x ↦ expTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) := by
  have hsub : ∀ x : ℕ × ℕ × ℕ, (2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1) →
      2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1 := fun x hx ↦
    ⟨hx.1, hx.2.1, hx.2.2.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg x.1))⟩
  have hlt : ∀ x : ℕ × ℕ × ℕ, (2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1) →
      saddleTarget x.1 x.2.1 x.2.2 = expTarget x.1 x.2.1 x.2.2 := fun x hx ↦ by
    have hx_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hx.2.1
    have hd_pos : (0 : ℝ) < x.1 := by
      by_contra hd0
      have h0 : (x.1 : ℝ) = 0 := le_antisymm (not_lt.mp hd0) (Nat.cast_nonneg x.1)
      have hle0 : (x.2.2 : ℝ) ≤ 0 := by simpa [h0] using hx.2.2
      linarith
    exact saddleTarget_eq_expTarget_of_lt hx.1 hx.2.1
      (hx.2.2.trans_lt (mul_lt_mul_of_pos_right hc hd_pos))
  exact ⟨approxEquiv_congr_right hlt (approxEquiv_mono hsub hform_approx.1),
    approxEquiv_congr_left hlt (approxEquiv_mono hsub hform_approx.2)⟩

/-- Exponential asymptotic equivalence (`eq:{thm:3.4}:expform`):
`|n^{1/q} B^q| ≈ expTarget d q n ≈ |n^{1/q} S^q|` uniformly on
`2 ≤ q`, `1 ≤ n`, and `n ≤ (1 / 64) ^ 4 * d`. -/
theorem expform_approx :
    approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * x.1)
        (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ expTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * x.1)
        (fun x ↦ expTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) :=
  expform_approx_of_lt (by norm_num)

/-- **Theorem 3.4** (`\label{thm:3.4}`, `main.tex:229-248`): uniform dimension-free asymptotic
equivalences `|n^{1/q} B^q| ≈ saddleTarget d q n ≈ |n^{1/q} S^q|` and
`|n^{1/q} B^q| ≈ expTarget d q n ≈ |n^{1/q} S^q|` for `c = (1 / 64) ^ 4`, `2 ≤ q`, `1 ≤ n ≤ c d`,
together with uniqueness of the saddle point, complex analyticity of `b_q` on `|α| < (1 / 64)^3`,
and the exact Taylor expansion up to order `2^q - 1`. -/
theorem thm_3_4 :
    let c : ℝ := (1 / 64 : ℝ) ^ 4
    let P : ℕ × ℕ × ℕ → Prop := fun x ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1
    c ∈ Set.Ioo (0 : ℝ) 1 ∧
      approxEquiv P (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ saddleTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv P (fun x ↦ saddleTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) ∧
      (∀ {d q n : ℕ}, P (d, q, n) →
        ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ (hqSeries q).tiltedMean r = (n : ℝ) / d) ∧
      (∀ q : ℕ, 2 ≤ q → AnalyticOnNhd ℂ (bq q) (Metric.ball (0 : ℂ) ((1 / 64) ^ 3))) ∧
      approxEquiv P (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ expTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv P (fun x ↦ expTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) ∧
      (∀ {q : ℕ}, 2 ≤ q → ∀ {α : ℂ}, ‖α‖ < (1 / 64 : ℝ) ^ 3 →
        bq q α =
          1 - ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ q - 2), ((k * (k + 1) : ℕ) : ℂ)⁻¹ * α ^ k +
            ((2 : ℂ) ^ (-((2 ^ q - 1 : ℕ) : ℤ)) -
              ((2 ^ q * (2 ^ q - 1) : ℕ) : ℂ)⁻¹) * α ^ (2 ^ q - 1) +
            ∑' k : ℕ, (bCoeff q (k + 2 ^ q) : ℂ) * α ^ (k + 2 ^ q)) := by
  intro c P
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [c]; positivity, by dsimp only [c]; norm_num⟩
  have hc_lt : c ≤ (1 / 64 : ℝ) ^ 3 := by dsimp only [c]; norm_num
  have hsub : ∀ x : ℕ × ℕ × ℕ, P x →
      2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1 := fun x hx ↦
    ⟨hx.1, hx.2.1, hx.2.2.trans (mul_le_mul_of_nonneg_right hc_lt (Nat.cast_nonneg x.1))⟩
  refine ⟨hc, approxEquiv_mono hsub hform_approx.1, approxEquiv_mono hsub hform_approx.2,
    fun {d q n} hP ↦ ?_, fun q hq2 ↦ bq_analyticOnNhd hq2, expform_approx.1, expform_approx.2,
    fun {q} hq2 {α} hα ↦ bq_eq_expansion hq2 hα⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hP.2.1
  have hd0 : (0 : ℝ) < d := by dsimp only [P, c] at hP; nlinarith
  have hα1 : (n : ℝ) / d < 1 :=
    (div_lt_one hd0).mpr (hP.2.2.trans_lt
      (mul_lt_of_lt_one_left hd0 (by dsimp only [c]; norm_num)))
  exact lem_3_5 hP.1 (div_pos hn0 hd0) hα1

end Theorem34

/-! ### 2. Explicit Cubic Coefficients and Case-1 Refutation/Repair of `thm:3.4_partial` -/

section PartialTheoremErratum

/-- Explicit cubic Taylor coefficient `bCoeff 2 3 = 1 / 24` for `q = 2`. -/
theorem bCoeff_two_three : bCoeff 2 3 = 1 / 24 := by
  have h := bCoeff_two_pow_sub_one (q := 2) (by omega)
  norm_num at h ⊢; exact h

/-- Explicit cubic Taylor coefficient `bCoeff q 3 = -(1 / 12)` for `3 ≤ q`. -/
theorem bCoeff_ge_three_three {q : ℕ} (hq3 : 3 ≤ q) : bCoeff q 3 = -(1 / 12) := by
  have h2q : 8 ≤ 2 ^ q :=
    (by norm_num : 2 ^ 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) hq3)
  have h := bCoeff_eq_neg_inv_mul (q := q) (k := 3) (by omega) (by omega) (by omega)
  norm_num at h ⊢; exact h

private lemma norm_tsum_tail_pow_four_le {f : ℕ → ℂ} {A r : ℝ} (hA : 0 ≤ A)
    (hr0 : 0 ≤ r) (hr_half : r ≤ 1 / 2) (hpt : ∀ k : ℕ, ‖f k‖ ≤ A * r ^ k) :
    ‖∑' k : ℕ, f k‖ ≤ 2 * A := by
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr_half.trans_lt (by norm_num)
  have hgeom : HasSum (fun k : ℕ ↦ A * r ^ k) (A / (1 - r)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr_norm).mul_left A
  have hs : Summable (fun k : ℕ ↦ ‖f k‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  have htsum : ‖∑' k : ℕ, f k‖ ≤ A / (1 - r) :=
    (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum hpt hgeom.summable).trans_eq hgeom.tsum_eq)
  have hden : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  exact htsum.trans ((div_le_div_of_nonneg_left hA (by norm_num) hden).trans_eq (by ring))

private lemma exp_diff_bound_of_approx {c δ C₁ C₂ : ℝ} (hδ_c : δ ≤ c)
    (hδ_64 : δ ≤ (1 / 64 : ℝ) ^ 4) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) {B : ℕ → ℂ → ℂ}
    (hB_bd : ∀ a : ℕ × ℕ × ℕ, 2 ≤ a.2.1 ∧ 1 ≤ a.2.2 ∧ (a.2.2 : ℝ) ≤ c * a.1 →
      C₁⁻¹ * (lqBallCount a.1 a.2.1 a.2.2 : ℝ) ≤
        (2 : ℝ) ^ a.2.2 * ((a.2.2 : ℝ) / a.1) ^ (-(a.2.2 : ℤ)) / Real.sqrt a.2.2 *
          Real.exp (a.2.2 * (B a.2.1 (((a.2.2 : ℝ) / a.1 : ℝ) : ℂ)).re) ∧
        (2 : ℝ) ^ a.2.2 * ((a.2.2 : ℝ) / a.1) ^ (-(a.2.2 : ℤ)) / Real.sqrt a.2.2 *
          Real.exp (a.2.2 * (B a.2.1 (((a.2.2 : ℝ) / a.1 : ℝ) : ℂ)).re) ≤
          C₁ * (lqBallCount a.1 a.2.1 a.2.2 : ℝ))
    (hexp_bd : ∀ a : ℕ × ℕ × ℕ, 2 ≤ a.2.1 ∧ 1 ≤ a.2.2 ∧ (a.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * a.1 →
      C₂⁻¹ * (lqBallCount a.1 a.2.1 a.2.2 : ℝ) ≤ expTarget a.1 a.2.1 a.2.2 ∧
        expTarget a.1 a.2.1 a.2.2 ≤ C₂ * (lqBallCount a.1 a.2.1 a.2.2 : ℝ))
    {d n : ℕ} (hn : 1 ≤ n) (hnd : (n : ℝ) ≤ δ * d) :
    (n : ℝ) * |(B 2 (((n : ℝ) / d : ℝ) : ℂ)).re - (bq 2 (((n : ℝ) / d : ℝ) : ℂ)).re| ≤
      Real.log (C₁ * C₂) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hd0 : (0 : ℝ) < d := by
    by_contra hd_le
    have h0 : (d : ℝ) = 0 := le_antisymm (not_lt.mp hd_le) (Nat.cast_nonneg d)
    have hle0 : (n : ℝ) ≤ 0 := by simpa [h0] using hnd
    linarith
  obtain ⟨hB1, hB2⟩ :=
    hB_bd (d, 2, n) ⟨le_rfl, hn, hnd.trans (mul_le_mul_of_nonneg_right hδ_c hd0.le)⟩
  obtain ⟨hE1, hE2⟩ :=
    hexp_bd (d, 2, n) ⟨le_rfl, hn, hnd.trans (mul_le_mul_of_nonneg_right hδ_64 hd0.le)⟩
  dsimp only at hB1 hB2 hE1 hE2
  rw [expTarget_def] at hE1 hE2
  let pref : ℝ := (2 : ℝ) ^ n * ((n : ℝ) / d) ^ (-(n : ℤ)) / Real.sqrt n
  have hpref_pos : 0 < pref := by
    have hnd_pos : 0 < (n : ℝ) / d := div_pos hn0 hd0
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    dsimp only [pref]; positivity
  have hlog_step : ∀ u v : ℝ,
      pref * Real.exp ((n : ℝ) * u) ≤ (C₁ * C₂) * (pref * Real.exp ((n : ℝ) * v)) →
      (n : ℝ) * (u - v) ≤ Real.log (C₁ * C₂) := fun u v huv ↦ by
    have hdiv := (div_le_iff₀ (mul_pos hpref_pos (Real.exp_pos _))).mpr huv
    rw [mul_div_mul_left _ _ hpref_pos.ne', ← Real.exp_sub, ← mul_sub] at hdiv
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
  have h1 := hlog_step (B 2 (((n : ℝ) / d : ℝ) : ℂ)).re (bq 2 (((n : ℝ) / d : ℝ) : ℂ)).re
    (hB2.trans ((mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hC₂_pos).mp hE1)
      hC₁_pos.le).trans_eq (mul_assoc _ _ _).symm))
  have h2 := hlog_step (bq 2 (((n : ℝ) / d : ℝ) : ℂ)).re (B 2 (((n : ℝ) / d : ℝ) : ℂ)).re
    (hE2.trans ((mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hC₁_pos).mp hB1)
      hC₂_pos.le).trans_eq (by ring)))
  have habs : |(n : ℝ) * ((B 2 (((n : ℝ) / d : ℝ) : ℂ)).re -
      (bq 2 (((n : ℝ) / d : ℝ) : ℂ)).re)| ≤ Real.log (C₁ * C₂) :=
    abs_le.mpr ⟨by linarith, h1⟩
  rwa [abs_mul, abs_of_nonneg hn0.le] at habs

/-- Case-1 refutation of the literal Taylor expansion in `\label{thm:3.4_partial}`
(`main.tex:148`): there do not exist `c ∈ (0, 1)`, holomorphic `B q` on `closedBall 0 c`
satisfying the `approxEquiv` ball-count estimate, and arbitrary complex tail coefficients
`bTail q k : ℂ` with `B q z = 1 - z / 2 - z ^ 2 / 6 + ∑_{k=4}^∞ bTail q k z^k`. -/
theorem thm_3_4_partial_counterexample :
    ¬ ∃ (c : ℝ) (B : ℕ → ℂ → ℂ) (bTail : ℕ → ℕ → ℂ),
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ q : ℕ, 2 ≤ q → AnalyticOnNhd ℂ (B q) (Metric.closedBall (0 : ℂ) c)) ∧
        approxEquiv
          (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1)
          (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
          (fun x ↦ (2 : ℝ) ^ x.2.2 * ((x.2.2 : ℝ) / x.1) ^ (-(x.2.2 : ℤ)) / Real.sqrt x.2.2 *
            Real.exp (x.2.2 * (B x.2.1 (((x.2.2 : ℝ) / x.1 : ℝ) : ℂ)).re)) ∧
        (∀ q : ℕ, 2 ≤ q → ∀ z ∈ Metric.closedBall (0 : ℂ) c,
          HasSum (fun k : ℕ ↦ bTail q k * z ^ (k + 4))
            (B q z - (1 - (1 / 2 : ℂ) * z - (1 / 6 : ℂ) * z ^ 2))) := by
  rintro ⟨c, B, bTail, ⟨hc0, _⟩, hB_an, hB_approx, hB_sum⟩
  rw [approxEquiv_def] at hB_approx
  obtain ⟨C₁, hC₁_ge, hB_bd⟩ := hB_approx
  have hexp_ball := expform_approx.1
  rw [approxEquiv_def] at hexp_ball
  obtain ⟨C₂, hC₂_ge, hexp_bd⟩ := hexp_ball
  let δ : ℝ := min c ((1 / 64 : ℝ) ^ 4)
  have hδ_pos : 0 < δ := lt_min hc0 (by positivity)
  have hδ_c : δ ≤ c := min_le_left _ _
  have hδ_64 : δ ≤ (1 / 64 : ℝ) ^ 4 := min_le_right _ _
  let K_bd : ℝ := Real.log (C₁ * C₂)
  have hK_diff : ∀ (d n : ℕ), 1 ≤ n → (n : ℝ) ≤ δ * d →
      (n : ℝ) * |(B 2 (((n : ℝ) / d : ℝ) : ℂ)).re - (bq 2 (((n : ℝ) / d : ℝ) : ℂ)).re| ≤
        K_bd :=
    fun d n hn hnd ↦ exp_diff_bound_of_approx hδ_c hδ_64 hC₁_ge hC₂_ge hB_bd hexp_bd hn hnd
  have hrat_eq : ∀ (p m : ℕ), 1 ≤ p → 1 ≤ m → (p : ℝ) / m ≤ δ →
      (B 2 (((p : ℝ) / m : ℝ) : ℂ)).re = (bq 2 (((p : ℝ) / m : ℝ) : ℂ)).re := by
    intro p m hp hm hpm
    set Δ : ℝ := |(B 2 (((p : ℝ) / m : ℝ) : ℂ)).re - (bq 2 (((p : ℝ) / m : ℝ) : ℂ)).re|
    have hΔ0 : Δ = 0 := by
      by_contra hne
      have hΔ_pos : 0 < Δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      obtain ⟨j, hj⟩ := exists_nat_gt (K_bd / Δ)
      let j' : ℕ := max j 1
      have hj'_ge : 1 ≤ j' := le_max_right j 1
      have hj'_pos : (0 : ℝ) < j' := Nat.cast_pos.mpr hj'_ge
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hrat_cast : (((j' * p : ℕ) : ℝ) / ((j' * m : ℕ) : ℝ)) = (p : ℝ) / m := by
        push_cast; field_simp [hj'_pos.ne', hm0.ne']
      have hscaled_le : ((j' * p : ℕ) : ℝ) ≤ δ * ((j' * m : ℕ) : ℝ) := by
        have hj'm0 : (0 : ℝ) < ((j' * m : ℕ) : ℝ) := by push_cast; positivity
        rw [← div_le_iff₀ hj'm0, hrat_cast]; exact hpm
      have hbd := hK_diff (j' * m) (j' * p) (Nat.mul_pos hj'_ge hp) hscaled_le
      rw [hrat_cast] at hbd
      have hj'_le_jp : (j' : ℝ) ≤ ((j' * p : ℕ) : ℝ) := by
        push_cast; exact le_mul_of_one_le_right hj'_pos.le (by exact_mod_cast hp)
      have hj'gt : K_bd / Δ < j' := hj.trans_le (by exact_mod_cast le_max_left j 1)
      nlinarith [(div_lt_iff₀ hΔ_pos).mp hj'gt,
        mul_le_mul_of_nonneg_right hj'_le_jp hΔ_pos.le]
    exact sub_eq_zero.mp (abs_eq_zero.mp hΔ0)
  have hreal_eq : ∀ x ∈ Set.Ioo (0 : ℝ) δ, (B 2 (x : ℂ)).re = (bq 2 (x : ℂ)).re := by
    intro x hx
    let f : ℝ → ℝ := fun t ↦ (B 2 (t : ℂ)).re - (bq 2 (t : ℂ)).re
    have hxc : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) c := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
        hx.2.le.trans hδ_c
    have hxb : (x : ℂ) ∈ Metric.ball (0 : ℂ) ((1 / 64 : ℝ) ^ 3) := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
        hx.2.trans_le (hδ_64.trans (by norm_num))
    have hcont_f : ContinuousAt f x :=
      (Complex.continuous_re.continuousAt.comp ((hB_an 2 le_rfl (x : ℂ) hxc).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).sub
        (Complex.continuous_re.continuousAt.comp ((bq_analyticOnNhd le_rfl (x : ℂ)
          hxb).continuousAt.comp Complex.continuous_ofReal.continuousAt))
    let u : ℕ → ℝ := fun k ↦
      ((Nat.floor (x * ((k + 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hu_gt : ∀ k : ℕ, x < u k := fun k ↦ by
      have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      dsimp only [u]; rw [lt_div_iff₀ hk0]
      exact_mod_cast Nat.lt_floor_add_one (x * ((k + 1 : ℕ) : ℝ))
    have hu_le : ∀ k : ℕ, u k ≤ x + 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
      have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hfl := Nat.floor_le (mul_nonneg hx.1.le (Nat.cast_nonneg (k + 1)))
      dsimp only [u]; rw [div_le_iff₀ hk0, add_mul, one_div_mul_cancel hk0.ne']
      push_cast at hfl ⊢; linarith
    have hu_tend : Tendsto u atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [add_zero, Nat.cast_add, Nat.cast_one] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun k ↦ (hu_gt k).le) hu_le
    have hf_ev : ∀ᶠ k in atTop, f (u k) = 0 :=
      (hu_tend.eventually (gt_mem_nhds hx.2)).mono fun k hk ↦
        sub_eq_zero.mpr (hrat_eq (Nat.floor (x * ((k + 1 : ℕ) : ℝ)) + 1) (k + 1)
          (Nat.succ_pos _) (Nat.succ_pos k) hk.le)
    exact sub_eq_zero.mp (tendsto_nhds_unique (hcont_f.tendsto.comp hu_tend)
      (tendsto_const_nhds.congr' (hf_ev.mono fun _ hk ↦ hk.symm)))
  have hc2_mem : (((c / 2 : ℝ) : ℂ)) ∈ Metric.closedBall (0 : ℂ) c := by
    simpa [Metric.mem_closedBall, dist_zero_right, abs_of_pos hc0] using by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hB_sum 2 le_rfl ((c / 2 : ℝ) : ℂ) hc2_mem).summable.tendsto_atTop_zero 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖bTail 2 k * ((c / 2 : ℝ) : ℂ) ^ (k + 4)‖
  have hM_pos : 0 < M := by positivity
  have hterm_bd : ∀ k : ℕ, ‖bTail 2 k * ((c / 2 : ℝ) : ℂ) ^ (k + 4)‖ ≤ M := fun k ↦ by
    by_cases hk : k < N
    · linarith [Finset.single_le_sum
        (f := fun j : ℕ ↦ ‖bTail 2 j * ((c / 2 : ℝ) : ℂ) ^ (j + 4)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)]
    · have hk_lt := hN k (not_lt.mp hk); rw [dist_zero_right] at hk_lt
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖bTail 2 j * ((c / 2 : ℝ) : ℂ) ^ (j + 4)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have hB_tail_bd : ∀ x : ℝ, 0 < x → x ≤ c / 4 →
      |(B 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6)| ≤ (32 * M / c ^ 4) * x ^ 4 := by
    intro x hx0 hxc4
    have hxc : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) c := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hx0.le] using by linarith
    let ρ : ℝ := 2 * x / c
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_half : ρ ≤ 1 / 2 := by dsimp only [ρ]; rw [div_le_iff₀ hc0]; linarith
    have htsum := norm_tsum_tail_pow_four_le (A := M * ρ ^ 4) (r := ρ)
      (by positivity) hρ0 hρ_half (f := fun k : ℕ ↦ bTail 2 k * (x : ℂ) ^ (k + 4)) fun k ↦ by
        have hfac : bTail 2 k * (x : ℂ) ^ (k + 4) =
            (bTail 2 k * ((c / 2 : ℝ) : ℂ) ^ (k + 4)) * ((ρ : ℂ) ^ (k + 4)) := by
          have hx_eq : (x : ℂ) = ((c / 2 : ℝ) : ℂ) * (ρ : ℂ) := by
            dsimp only [ρ]; push_cast; field_simp [hc0.ne']
          conv_lhs => rw [hx_eq, mul_pow]
          ring
        rw [hfac, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
        exact (mul_le_mul_of_nonneg_right (hterm_bd k) (pow_nonneg hρ0 _)).trans_eq
          (by rw [pow_add]; ring)
    rw [(hB_sum 2 le_rfl (x : ℂ) hxc).tsum_eq] at htsum
    have hre : (B 2 (x : ℂ) - (1 - (1 / 2 : ℂ) * (x : ℂ) - (1 / 6 : ℂ) * (x : ℂ) ^ 2)).re =
        (B 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6) := by
      simp [Complex.mul_re, pow_two]; ring
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans
      (htsum.trans_eq (by dsimp only [ρ]; field_simp [hc0.ne']; ring))
  let R : ℝ := (1 / 64 : ℝ) ^ 3 / 2
  have hbq_tail_bd : ∀ x : ℝ, 0 < x → x ≤ (1 / 64 : ℝ) ^ 4 →
      |(bq 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6 + (1 / 24 : ℝ) * x ^ 3)| ≤
        (8 * R⁻¹ ^ 4) * x ^ 4 := by
    intro x hx0 hx64
    have hx_norm : ‖(x : ℂ)‖ < (1 / 64 : ℝ) ^ 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx64.trans_lt (by norm_num)
    have hpoly : (1 : ℂ) - ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ 2 - 2),
          ((k * (k + 1) : ℕ) : ℂ)⁻¹ * (x : ℂ) ^ k +
        ((2 : ℂ) ^ (-((2 ^ 2 - 1 : ℕ) : ℤ)) - ((2 ^ 2 * (2 ^ 2 - 1) : ℕ) : ℂ)⁻¹) *
          (x : ℂ) ^ (2 ^ 2 - 1) =
        1 - (1 / 2 : ℂ) * (x : ℂ) - (1 / 6 : ℂ) * (x : ℂ) ^ 2 + (1 / 24 : ℂ) * (x : ℂ) ^ 3 := by
      have hIcc : Finset.Icc (1 : ℕ) (2 ^ 2 - 2) = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]; norm_num; ring
    have hdiff : bq 2 (x : ℂ) -
        (1 - (1 / 2 : ℂ) * (x : ℂ) - (1 / 6 : ℂ) * (x : ℂ) ^ 2 + (1 / 24 : ℂ) * (x : ℂ) ^ 3) =
        ∑' k : ℕ, (bCoeff 2 (k + 4) : ℂ) * (x : ℂ) ^ (k + 4) := by
      rw [bq_eq_expansion (q := 2) le_rfl hx_norm, hpoly, show 2 ^ 2 = 4 by norm_num]; ring
    have hRx : R⁻¹ * x ≤ 1 / 2 := by
      have hR_eq : R = 1 / 524288 := by dsimp only [R]; norm_num
      rw [hR_eq]; linarith
    have htsum := norm_tsum_tail_pow_four_le (A := 4 * (R⁻¹ * x) ^ 4) (r := R⁻¹ * x)
      (by positivity) (by positivity) hRx
      (f := fun k : ℕ ↦ (bCoeff 2 (k + 4) : ℂ) * (x : ℂ) ^ (k + 4)) fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact (mul_le_mul_of_nonneg_right (abs_bCoeff_le le_rfl _) (pow_nonneg hx0.le _)).trans_eq
          (by rw [mul_pow, mul_pow, pow_add]; ring)
    rw [← hdiff] at htsum
    have hre : (bq 2 (x : ℂ) - (1 - (1 / 2 : ℂ) * (x : ℂ) - (1 / 6 : ℂ) * (x : ℂ) ^ 2 +
        (1 / 24 : ℂ) * (x : ℂ) ^ 3)).re =
        (bq 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6 + (1 / 24 : ℝ) * x ^ 3) := by
      simp [Complex.mul_re, pow_two, pow_three]; ring
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans (htsum.trans_eq (by rw [mul_pow]; ring))
  let C_tot : ℝ := 32 * M / c ^ 4 + 8 * R⁻¹ ^ 4 + 1
  have hC_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  let x : ℝ := min (min (c / 4) ((1 / 64 : ℝ) ^ 4 / 2)) (1 / (48 * C_tot))
  have hx0 : 0 < x := by positivity
  have hxc4 : x ≤ c / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hx64 : x ≤ (1 / 64 : ℝ) ^ 4 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hxeq := hreal_eq x ⟨hx0, lt_min (by linarith) (by linarith)⟩
  have hB_x := hB_tail_bd x hx0 hxc4
  have hbq_x := hbq_tail_bd x hx0 (by linarith)
  have hdiff_id : (1 / 24 : ℝ) * x ^ 3 =
      ((B 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6)) -
        ((bq 2 (x : ℂ)).re - (1 - x / 2 - x ^ 2 / 6 + (1 / 24 : ℝ) * x ^ 3)) := by
    rw [hxeq]; ring
  have hcub : (1 / 24 : ℝ) * x ^ 3 ≤ (32 * M / c ^ 4 + 8 * R⁻¹ ^ 4) * x ^ 4 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1 / 24 : ℝ) * x ^ 3), hdiff_id]
    exact (abs_sub _ _).trans (by linarith)
  have hx4 : 0 < x ^ 4 := pow_pos hx0 4
  have hx3 : 0 < x ^ 3 := pow_pos hx0 3
  have hlt_pow : (32 * M / c ^ 4 + 8 * R⁻¹ ^ 4) * x ^ 4 < C_tot * x ^ 4 := by
    dsimp only [C_tot]; nlinarith
  have hdiv3 : (1 / 24 : ℝ) < C_tot * x := by
    nlinarith [hcub.trans_lt hlt_pow, show C_tot * x ^ 4 = (C_tot * x) * x ^ 3 by ring]
  have hCx : C_tot * x ≤ 1 / 48 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  linarith

/-- Case-1 repaired version of `\label{thm:3.4_partial}` (`main.tex:140-151`): on
`c = (1 / 64) ^ 4`, `bq q` is analytic on `Metric.closedBall 0 c`, satisfies `approxEquiv`
for both `lqBallCount` and `lqSphereCount`, and admits the Taylor expansion with the nonzero
cubic term `(bCoeff q 3 : ℂ) * α ^ 3` (`1 / 24` at `q = 2` and `-1 / 12` at `q ≥ 3`). -/
theorem thm_3_4_partial_repaired :
    let c : ℝ := (1 / 64 : ℝ) ^ 4
    let P : ℕ × ℕ × ℕ → Prop := fun x ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ c * x.1
    c ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ q : ℕ, 2 ≤ q → AnalyticOnNhd ℂ (bq q) (Metric.closedBall (0 : ℂ) c)) ∧
      approxEquiv P (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ expTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv P (fun x ↦ expTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ α ∈ Metric.closedBall (0 : ℂ) c,
        HasSum (fun k : ℕ ↦ (bCoeff q (k + 4) : ℂ) * α ^ (k + 4))
          (bq q α - (1 - (1 / 2 : ℂ) * α - (1 / 6 : ℂ) * α ^ 2 +
            (bCoeff q 3 : ℂ) * α ^ 3))) ∧
      bCoeff 2 3 = 1 / 24 ∧
      (∀ {q : ℕ}, 3 ≤ q → bCoeff q 3 = -(1 / 12)) ∧
      (∀ {q : ℕ}, 2 ≤ q → bCoeff q 3 ≠ 0) := by
  intro c P
  have hsub_ball : Metric.closedBall (0 : ℂ) c ⊆ Metric.ball (0 : ℂ) ((1 / 64 : ℝ) ^ 3) :=
    Metric.closedBall_subset_ball (by dsimp only [c]; norm_num)
  refine ⟨⟨by dsimp only [c]; positivity, by dsimp only [c]; norm_num⟩,
    fun q hq2 ↦ (bq_analyticOnNhd hq2).mono hsub_ball,
    expform_approx.1, expform_approx.2, fun q hq2 α hα ↦ ?_,
    bCoeff_two_three, fun {q} hq3 ↦ bCoeff_ge_three_three hq3, fun {q} hq2 ↦ ?_⟩
  · have hα_ball : ‖α‖ < (1 / 64 : ℝ) ^ 3 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub_ball hα
    have hs := hasSum_bCoeff_mul_pow_bq hq2 hα_ball
    rw [← hasSum_nat_add_iff' 4] at hs
    have h4 : ∑ k ∈ Finset.range 4, (bCoeff q k : ℂ) * α ^ k =
        1 - (1 / 2 : ℂ) * α - (1 / 6 : ℂ) * α ^ 2 + (bCoeff q 3 : ℂ) * α ^ 3 := by
      have hN4 : 4 ≤ 2 ^ q :=
        (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
      have hb0 : bCoeff q 0 = 1 := bCoeff_zero hq2
      have hb1 : bCoeff q 1 = -(1 / 2) := by
        have h := bCoeff_eq_neg_inv_mul hq2 (k := 1) (by omega) (by omega)
        norm_num at h ⊢; exact h
      have hb2 : bCoeff q 2 = -(1 / 6) := by
        have h := bCoeff_eq_neg_inv_mul hq2 (k := 2) (by omega) (by omega)
        norm_num at h ⊢; exact h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hb0, hb1, hb2]
      push_cast; ring
    rwa [h4] at hs
  · rcases eq_or_lt_of_le hq2 with rfl | hq3
    · rw [bCoeff_two_three]; norm_num
    · rw [bCoeff_ge_three_three hq3]; norm_num

end PartialTheoremErratum

/-! ### 3. Remarks 1, 2, and 3 and Joint Non-Vacuity -/

section RemarksAndNonVacuity

/-- For `1 ≤ q` and `1 ≤ n`, the radius `n ^ (1 / q)` lies in
`discreteAverageSet d q (lqBall d q 1)` (Remark 1). -/
theorem mem_discreteAverageSet_lqBall_pow {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (q : ℝ)) ∈ discreteAverageSet d q (lqBall d q 1) := by
  rw [discreteAverageSet_def]
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg n) _, ?_⟩
  rw [dilationLatticeSet_lqBall_one hq hn]
  refine ⟨0, ?_⟩
  rw [Finset.mem_coe, mem_lqBallLattice_iff hq]
  simp [Nat.zero_pow (by omega : 0 < q)]

private lemma approxEquiv_inv {α : Type*} {P : α → Prop} {Γ Δ : α → ℝ}
    (hΓ : ∀ a, P a → 0 < Γ a) (hΔ : ∀ a, P a → 0 < Δ a)
    (h : approxEquiv P Γ Δ) : approxEquiv P (fun a ↦ (Γ a)⁻¹) (fun a ↦ (Δ a)⁻¹) := by
  rw [approxEquiv_def] at h ⊢
  obtain ⟨C, hC, hbd⟩ := h
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd a ha
  exact ⟨(by rw [show C⁻¹ * (Γ a)⁻¹ = (C * Γ a)⁻¹ by ring]; exact inv_anti₀ (hΔ a ha) h2),
    (inv_anti₀ (mul_pos (inv_pos.mpr hC0) (hΓ a ha)) h1).trans_eq (by rw [mul_inv, inv_inv])⟩

/-- Remark 1 (`main.tex:153-163`): uniform two-sided equivalence of the discrete averaging
denominator `|(n^{1/q} B^q) ∩ ℤ^d|⁻¹` and `(expTarget d q n)⁻¹`, linked directly to
`discreteAverageOp`. -/
theorem discreteAverageOp_lqBall_denominator_equiv :
    let P : ℕ × ℕ × ℕ → Prop :=
      fun x ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * x.1
    approxEquiv P
        (fun x ↦ ((dilationLatticeSet x.1 x.2.1 (lqBall x.1 x.2.1 1)
          ((x.2.2 : ℝ) ^ (1 / (x.2.1 : ℝ)))).ncard : ℝ)⁻¹)
        (fun x ↦ (expTarget x.1 x.2.1 x.2.2)⁻¹) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (d q n : ℕ), P (d, q, n) →
        ∀ (f : (Fin d → ℤ) → ℝ), (∀ z, 0 ≤ f z) → ∀ y : Fin d → ℤ,
          discreteAverageOp d q (lqBall d q 1) ((n : ℝ) ^ (1 / (q : ℝ))) f y =
            ((dilationLatticeSet d q (lqBall d q 1)
              ((n : ℝ) ^ (1 / (q : ℝ)))).ncard : ℝ)⁻¹ *
              ∑ z ∈ lqBallLattice d q n, f (y - z) ∧
          C⁻¹ * ((expTarget d q n)⁻¹ * ∑ z ∈ lqBallLattice d q n, f (y - z)) ≤
            discreteAverageOp d q (lqBall d q 1) ((n : ℝ) ^ (1 / (q : ℝ))) f y ∧
          discreteAverageOp d q (lqBall d q 1) ((n : ℝ) ^ (1 / (q : ℝ))) f y ≤
            C * ((expTarget d q n)⁻¹ * ∑ z ∈ lqBallLattice d q n, f (y - z)) := by
  intro P
  have hncard_eq : ∀ x : ℕ × ℕ × ℕ, P x →
      (lqBallCount x.1 x.2.1 x.2.2 : ℝ) =
        ((dilationLatticeSet x.1 x.2.1 (lqBall x.1 x.2.1 1)
          ((x.2.2 : ℝ) ^ (1 / (x.2.1 : ℝ)))).ncard : ℝ) := by
    rintro ⟨d, q, n⟩ hx
    rw [dilationLatticeSet_lqBall_one (le_trans (by decide : 1 ≤ 2) hx.1) hx.2.1,
      Set.ncard_coe_finset, lqBallCount_def]
  have hball_pos : ∀ x : ℕ × ℕ × ℕ, P x → 0 < (lqBallCount x.1 x.2.1 x.2.2 : ℝ) :=
    fun ⟨_, _, n⟩ hx ↦ Nat.cast_pos.mpr (lqBallCount_pos (by omega) n)
  have hexp_pos : ∀ x : ℕ × ℕ × ℕ, P x → 0 < expTarget x.1 x.2.1 x.2.2 := by
    rintro ⟨d, q, n⟩ hx
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hx.2.1
    have hd0 : (0 : ℝ) < d := by dsimp only [P] at hx; nlinarith
    exact expTarget_pos (Nat.cast_pos.mp hd0) hx.2.1
  have hinv_ball := approxEquiv_inv hball_pos hexp_pos expform_approx.1
  have hinv_ncard :=
    approxEquiv_congr_left (fun x hx ↦ congrArg Inv.inv (hncard_eq x hx)) hinv_ball
  have hsymm := approxEquiv_symm hinv_ball
  rw [approxEquiv_def] at hsymm
  obtain ⟨C, hC, hC_bd⟩ := hsymm
  refine ⟨hinv_ncard, C, hC, fun d q n hP f hf y ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ z ∈ lqBallLattice d q n, f (y - z) :=
    Finset.sum_nonneg fun z _ ↦ hf (y - z)
  have hop := discreteAverageOp_lqBall_one (le_trans (by decide : 1 ≤ 2) hP.1) hP.2.1 f y
  obtain ⟨hlo, hhi⟩ := hC_bd (d, q, n) hP
  refine ⟨by rw [hop, ← hncard_eq (d, q, n) hP],
    by rw [hop, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlo hsum_nn,
    by rw [hop, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhi hsum_nn⟩

/-- Remark 2 (`main.tex:165-167`): for any `K > 0` and `q > K`, the first `2^K - 1` Taylor
coefficients of `b_q` stabilize and are independent of `q`, tying `bCoeff_indep_of_gt` into
the `thm_3_4` expansion. -/
theorem remark_2_coefficient_stabilization {K : ℝ} (hK : 0 < K) :
    (∀ {q₁ q₂ : ℕ}, 2 ≤ q₁ → 2 ≤ q₂ → K < (q₁ : ℝ) → K < (q₂ : ℝ) →
      ∀ {k : ℕ}, (k : ℝ) < (2 : ℝ) ^ K - 1 → bCoeff q₁ k = bCoeff q₂ k) ∧
    (∀ {q : ℕ}, 2 ≤ q → K < (q : ℝ) → ∀ {k : ℕ}, (k : ℝ) < (2 : ℝ) ^ K - 1 →
      bCoeff q k = if k = 0 then 1 else -((k * (k + 1) : ℕ) : ℝ)⁻¹) ∧
    (∀ {q M : ℕ}, 2 ≤ q → K < (q : ℝ) → (∀ k < M, (k : ℝ) < (2 : ℝ) ^ K - 1) →
      ∀ {α : ℂ}, ‖α‖ < (1 / 64 : ℝ) ^ 3 →
        bq q α =
          (∑ k ∈ Finset.range M,
            (if k = 0 then (1 : ℂ) else -((k * (k + 1) : ℕ) : ℂ)⁻¹) * α ^ k) +
            ∑' j : ℕ, (bCoeff q (j + M) : ℂ) * α ^ (j + M)) := by
  have hformula : ∀ {q : ℕ}, 2 ≤ q → K < (q : ℝ) → ∀ {k : ℕ}, (k : ℝ) < (2 : ℝ) ^ K - 1 →
      bCoeff q k = if k = 0 then 1 else -((k * (k + 1) : ℕ) : ℝ)⁻¹ := by
    intro q hq2 hKq k hk
    have hpow_lt : (2 : ℝ) ^ K < (2 : ℝ) ^ (q : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hKq
    have hpow_nat : (2 : ℝ) ^ (q : ℝ) = ((2 ^ q : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    have hlt_real : (k : ℝ) < ((2 ^ q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_pow q 2 (by norm_num)), Nat.cast_one]; linarith
    have hk_le : k ≤ 2 ^ q - 2 := by have := Nat.cast_lt.mp hlt_real; omega
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [bCoeff_zero hq2]
    · rw [ite_eq_right hk0]
      exact bCoeff_eq_neg_inv_mul hq2 (Nat.pos_of_ne_zero hk0) hk_le
  refine ⟨fun {q₁ q₂} hq₁ hq₂ hKq₁ hKq₂ {k} hk ↦ bCoeff_indep_of_gt hK hq₁ hq₂ hKq₁ hKq₂ hk,
    hformula, fun {q M} hq2 hKq hM {α} hα ↦ ?_⟩
  have hs := hasSum_bCoeff_mul_pow_bq hq2 hα
  have hsplit := hs.summable.sum_add_tsum_nat_add M
  rw [hs.tsum_eq] at hsplit; rw [← hsplit]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hformula hq2 hKq (hM k (Finset.mem_range.mp hk))]
  split_ifs <;> push_cast <;> rfl

/-- Remark 3 (`main.tex:249-251`): for every truncation order `K : ℕ`, in the regime
`1 ≤ n ≤ d ^ ((K + 1) / (K + 2))` and `n / d ≤ (1 / 64) ^ 3 / 4`, both `lqBallCount` and
`lqSphereCount` are uniformly `approxEquiv` (with `K`-dependent constant) to the truncated
exponential asymptotic formula. -/
theorem remark_3_truncated_expform (K : ℕ) :
    let P : ℕ × ℕ × ℕ → Prop := fun x ↦
      2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
        (x.2.2 : ℝ) / x.1 ≤ (1 / 64 : ℝ) ^ 3 / 4 ∧
        (x.2.2 : ℝ) ≤ (x.1 : ℝ) ^ (((K : ℝ) + 1) / ((K : ℝ) + 2))
    let truncTarget : ℕ × ℕ × ℕ → ℝ := fun x ↦
      (2 : ℝ) ^ x.2.2 * ((x.2.2 : ℝ) / x.1) ^ (-(x.2.2 : ℤ)) / Real.sqrt x.2.2 *
        Real.exp ((x.2.2 : ℝ) *
          ∑ k ∈ Finset.range (K + 1), bCoeff x.2.1 k * ((x.2.2 : ℝ) / x.1) ^ k)
    approxEquiv P (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ)) truncTarget ∧
      approxEquiv P truncTarget (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) := by
  intro P truncTarget
  have hd_pos_of_P : ∀ {d q n : ℕ}, P (d, q, n) → 1 ≤ d := fun {d q n} hP ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hpow_pos : (0 : ℝ) < ((K : ℝ) + 1) / ((K : ℝ) + 2) := by positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hP.2.1
      have h0 : ((0 : ℕ) : ℝ) ^ (((K : ℝ) + 1) / ((K : ℝ) + 2)) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow hpow_pos.ne']
      linarith [hP.2.2.2]
    · exact hd
  have hsub_quarter : ∀ x : ℕ × ℕ × ℕ, P x →
      2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ ((1 / 64 : ℝ) ^ 3 / 4) * x.1 := by
    rintro ⟨d, q, n⟩ hP
    exact ⟨hP.1, hP.2.1, (div_le_iff₀ (Nat.cast_pos.mpr (hd_pos_of_P hP))).mp hP.2.2.1⟩
  have hexp_q :=
    expform_approx_of_lt (by norm_num : (1 / 64 : ℝ) ^ 3 / 4 < (1 / 64 : ℝ) ^ 3)
  have hexp_ball : approxEquiv P (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
      (fun x ↦ expTarget x.1 x.2.1 x.2.2) := approxEquiv_mono hsub_quarter hexp_q.1
  have hexp_sph : approxEquiv P (fun x ↦ expTarget x.1 x.2.1 x.2.2)
      (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) := approxEquiv_mono hsub_quarter hexp_q.2
  obtain ⟨C_K, hC_K_nn, htrunc⟩ := bq_truncation_error_le K
  have hmul_le_one : ∀ {d q n : ℕ}, P (d, q, n) →
      (n : ℝ) * ((n : ℝ) / d) ^ (K + 1) ≤ 1 := fun {d q n} hP ↦ by
    have hd1 : 1 ≤ d := hd_pos_of_P hP
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hP.2.1
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hle : (n : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by simpa using hP.2.2.2
      have hsq : (n : ℝ) ^ 2 ≤ (d : ℝ) := by
        calc
          (n : ℝ) ^ 2 ≤ ((d : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hn0.le hle 2
          _ = (d : ℝ) ^ (((1 : ℝ) / 2) * (2 : ℕ)) :=
              (Real.rpow_natCast _ 2).symm.trans (Real.rpow_mul hd0.le _ _).symm
          _ = (d : ℝ) := by norm_num
      rw [zero_add, pow_one, mul_div_assoc', ← sq, div_le_one hd0]; exact hsq
    · have hrp := (nat_le_rpow_iff_mul_rpow_le_one hd1 hP.2.1
        (Nat.cast_pos.mpr hK_pos)).mpr hP.2.2.2
      rwa [show (K : ℝ) + 1 = ((K + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hrp
  have hexp_trunc : approxEquiv P (fun x ↦ expTarget x.1 x.2.1 x.2.2) truncTarget := by
    rw [approxEquiv_def]
    refine ⟨Real.exp C_K, Real.one_le_exp hC_K_nn, fun ⟨d, q, n⟩ hP ↦ ?_⟩
    have hd1 : 1 ≤ d := hd_pos_of_P hP
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hP.2.1
    obtain ⟨hlo, hhi⟩ := abs_le.mp (htrunc hP.1 hd1 hP.2.1 hP.2.2.1 (hmul_le_one hP))
    let pref : ℝ := (2 : ℝ) ^ n * ((n : ℝ) / d) ^ (-(n : ℤ)) / Real.sqrt n
    have hpref_nn : 0 ≤ pref := by
      have : 0 < (n : ℝ) / d := div_pos hn0 hd0
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
      dsimp only [pref]; positivity
    dsimp only [truncTarget]; rw [expTarget_def]
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_neg, mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hpref_nn
    · rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hpref_nn
  exact ⟨approxEquiv_trans hexp_ball hexp_trunc,
    approxEquiv_trans (approxEquiv_symm hexp_trunc) hexp_sph⟩

private lemma witness_nonvacuous {d q n : ℕ} (hq2 : 2 ≤ q) (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
    (hd64 : 64 ^ 4 ≤ d) (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * d) :
    2 ≤ q ∧ 1 ≤ n ∧ 1 ≤ d ∧ (n : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * d ∧
      (∀ K : ℕ, (n : ℝ) ≤ (d : ℝ) ^ (((K : ℝ) + 1) / ((K : ℝ) + 2))) ∧
      (lqSphere d q n ∩ Set.range (intLatticePoint d q)).Nonempty ∧
      (lqBall d q n ∩ Set.range (intLatticePoint d q)).Nonempty ∧
      0 < lqSphereCount d q n ∧ 0 < lqBallCount d q n ∧
      saddlePoint q ((n : ℝ) / d) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < expTarget d q n ∧
      (n : ℝ) ^ (1 / (q : ℝ)) ∈ discreteAverageSet d q (lqBall d q 1) := by
  have hd1 : 1 ≤ d := (by norm_num : 1 ≤ 64 ^ 4).trans hd64
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrpow_bd : ∀ K : ℕ, (n : ℝ) ≤ (d : ℝ) ^ (((K : ℝ) + 1) / ((K : ℝ) + 2)) := fun K ↦ by
    have hd_real : (64 ^ 4 : ℝ) ≤ d := by exact_mod_cast hd64
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hK_half : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) / ((K : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hpow_half : (2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      have h64 : (2 : ℝ) ≤ ((64 ^ 4 : ℝ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (64 ^ 4 : ℝ) = (64 ^ 2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num
      exact h64.trans (Real.rpow_le_rpow (by norm_num) hd_real (by norm_num))
    exact (by exact_mod_cast hn2 : (n : ℝ) ≤ 2).trans
      (hpow_half.trans (Real.rpow_le_rpow_of_exponent_le hd_ge1 hK_half))
  have hnd_nat : n ≤ d := hn2.trans ((by norm_num : 2 ≤ 64 ^ 4).trans hd64)
  let z : Fin d → ℤ := fun i ↦ if (i : ℕ) < n then 1 else 0
  have hz_sph : z ∈ lqSphereLattice d q n := by
    rw [mem_lqSphereLattice_iff (by omega : 1 ≤ q)]
    have hterm : ∀ i : Fin d, (z i).natAbs ^ q = if (i : ℕ) < n then 1 else 0 := fun i ↦ by
      dsimp only [z]; split_ifs <;> simp [Nat.zero_pow (by omega : 0 < q)]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i),
      Fin.sum_univ_eq_sum_range (fun k ↦ if k < n then 1 else 0) d,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
      show (Finset.range d).filter (· < n) = Finset.range n by ext k; simp; omega,
      Finset.card_range]
  have hz_ball : z ∈ lqBallLattice d q n :=
    lqSphereLattice_subset_lqBallLattice (by omega : 1 ≤ q) hz_sph
  exact ⟨hq2, hn1, hd1, hnd, hrpow_bd,
    ⟨intLatticePoint d q z, (intLatticePoint_mem_lqSphere_iff (by omega)).mpr hz_sph, z, rfl⟩,
    ⟨intLatticePoint d q z, (intLatticePoint_mem_lqBall_iff (by omega)).mpr hz_ball, z, rfl⟩,
    by rw [lqSphereCount_def]; exact Finset.card_pos.mpr ⟨z, hz_sph⟩,
    lqBallCount_pos (by omega) n,
    saddlePoint_mem_Ioo (by omega) (div_pos hn0 hd0),
    expTarget_pos hd1 hn1, mem_discreteAverageSet_lqBall_pow (by omega) hn1⟩

/-- Joint non-vacuity of `thm_3_4`, `thm_3_4_partial_repaired`, and `remark_3_truncated_expform`
across both `q = 2` and `q = 3` (`n = 1` at `d = 64 ^ 4`, and `n = 2` at `d = 2 * 64 ^ 4`):
all scale inequalities, nonempty `PiLp` lattice sets, positive counts, saddle-point membership,
exponential target positivity, and discrete averaging radius membership hold simultaneously. -/
theorem main_hypotheses_nonvacuous :
    let ok : ℕ → ℕ → ℕ → Prop := fun d q n ↦
      2 ≤ q ∧ 1 ≤ n ∧ 1 ≤ d ∧ (n : ℝ) ≤ (1 / 64 : ℝ) ^ 4 * d ∧
        (∀ K : ℕ, (n : ℝ) ≤ (d : ℝ) ^ (((K : ℝ) + 1) / ((K : ℝ) + 2))) ∧
        (lqSphere d q n ∩ Set.range (intLatticePoint d q)).Nonempty ∧
        (lqBall d q n ∩ Set.range (intLatticePoint d q)).Nonempty ∧
        0 < lqSphereCount d q n ∧ 0 < lqBallCount d q n ∧
        saddlePoint q ((n : ℝ) / d) ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < expTarget d q n ∧
        (n : ℝ) ^ (1 / (q : ℝ)) ∈ discreteAverageSet d q (lqBall d q 1)
    ok (64 ^ 4) 2 1 ∧ ok (64 ^ 4) 3 1 ∧
      ok (2 * 64 ^ 4) 2 2 ∧ ok (2 * 64 ^ 4) 3 2 := by
  intro ok
  exact ⟨witness_nonvacuous le_rfl le_rfl (by omega) le_rfl (by norm_num),
    witness_nonvacuous (by omega) le_rfl (by omega) le_rfl (by norm_num),
    witness_nonvacuous le_rfl (by omega) le_rfl (by norm_num) (by norm_num),
    witness_nonvacuous (by omega) (by omega) le_rfl (by norm_num) (by norm_num)⟩

end RemarksAndNonVacuity

end Papers.arxiv_2608_28249
