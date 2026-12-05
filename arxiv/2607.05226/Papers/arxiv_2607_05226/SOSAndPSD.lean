module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import PaperLib.AlgebraicGeometry.Real.BinarySumSq

/-!
# Univariate Sum-of-Squares Representations and Exact PSD Criteria

Formalization of the univariate sum-of-squares representation lemmas and the exact
positive-semidefiniteness criteria from Appendix A and Appendix I of
*The Exact Worst-Case Tail Probability under Bounded Kurtosis* (`arXiv:2607.05226`):

1. **Global univariate sum-of-squares (`lem:sos-line`)**: every real polynomial
   $p \in \mathbb{R}[X]$ with $p(x) \ge 0$ on $\mathbb{R}$ is a sum of two squares
   $g_1^2 + g_2^2$ with $2 \deg g_i \le \deg p$ (and belongs to
   `Optimization.SumOfSquares.IsUniBoundedSOS (p.natDegree / 2)`).
2. **Half-line sum-of-squares representation (`lem:sos-ray`)**: every real polynomial
   $p \in \mathbb{R}[X]$ nonnegative on $[a, \infty)$ decomposes as
   $p = \sigma_0 + (X - a)\,\sigma_1$ with $\sigma_0 \in \Sigma_{2\lfloor \deg p / 2 \rfloor}$,
   $\sigma_1 \in \Sigma_{2\lfloor (\deg p - 1) / 2 \rfloor}$, $\deg \sigma_0 \le \deg p$, and
   $\deg \sigma_1 \le \deg p - 1$ (for $p \ne 0$), together with the degree-$\le 4$ specialization
   (and equivalence) and the mirrored representation on $(-\infty, a]$ with multiplier $(a - X)$.
3. **Real spectrum and shifted characteristic-polynomial criterion (`item:spec`, `lem:charpoly`)**:
   real symmetric matrices have real eigenvalues (`eigenvalue_im_eq_zero_of_isSymm`,
   `real_symm_eigenvalues`), and a symmetric matrix $G$ is positive semidefinite if and only if
   every coefficient of $s \mapsto \det(G + sI)$ (`charpolyShift G`) is nonnegative.
4. **Pivot / Gaussian elimination criterion without pivoting (`lem:ldlt`)**: recursive $LDL^\top$
   elimination predicate `ldltElimPass` and the exact equivalence
   `G.PosSemidef ↔ ldltElimPass G` for symmetric real matrices.

## Main declarations

- `Papers.arxiv_2607_05226.exists_sq_add_sq_of_eval_nonneg`,
  `Papers.arxiv_2607_05226.eval_nonneg_iff_exists_sq_add_sq`,
  `Papers.arxiv_2607_05226.isUniBoundedSOS_of_eval_nonneg`,
  `Papers.arxiv_2607_05226.isUniBoundedSOS_of_natDegree_le_of_eval_nonneg`.
- `Papers.arxiv_2607_05226.exists_raySOS_of_eval_nonneg_Ici`,
  `Papers.arxiv_2607_05226.exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four`,
  `Papers.arxiv_2607_05226.eval_nonneg_Ici_iff_exists_raySOS_of_natDegree_le_four`,
  `Papers.arxiv_2607_05226.natDegree_le_four_and_eval_nonneg_Ici_iff_exists_raySOS`,
  `Papers.arxiv_2607_05226.exists_raySOS_of_eval_nonneg_Iic`,
  `Papers.arxiv_2607_05226.exists_raySOS_of_eval_nonneg_Iic_of_natDegree_le_four`,
  `Papers.arxiv_2607_05226.eval_nonneg_Iic_iff_exists_raySOS_of_natDegree_le_four`,
  `Papers.arxiv_2607_05226.natDegree_le_four_and_eval_nonneg_Iic_iff_exists_raySOS`.
- `Papers.arxiv_2607_05226.eigenvalue_im_eq_zero_of_isSymm`,
  `Papers.arxiv_2607_05226.real_symm_eigenvalues`,
  `Papers.arxiv_2607_05226.charpolyShift`,
  `Papers.arxiv_2607_05226.charpolyShift_def`,
  `Papers.arxiv_2607_05226.charpolyShift_eval`,
  `Papers.arxiv_2607_05226.posSemidef_iff_charpolyShift_coeff_nonneg`.
- `Papers.arxiv_2607_05226.ldltElimPass`,
  `Papers.arxiv_2607_05226.ldltElimPass_def`,
  `Papers.arxiv_2607_05226.ldltElimPass_zero`,
  `Papers.arxiv_2607_05226.ldltElimPass_succ`,
  `Papers.arxiv_2607_05226.ldltElimPass_succ_of_lt_zero`,
  `Papers.arxiv_2607_05226.ldltElimPass_succ_of_eq_zero`,
  `Papers.arxiv_2607_05226.ldltElimPass_succ_of_pos`,
  `Papers.arxiv_2607_05226.posSemidef_iff_ldltElimPass`.

## Source correspondence

- `sections/9a_mlfacts.tex`:
  - `\label{lem:sos-line}` (lines 9–20): `exists_sq_add_sq_of_eval_nonneg`,
    `eval_nonneg_iff_exists_sq_add_sq`, `isUniBoundedSOS_of_eval_nonneg`,
    `isUniBoundedSOS_of_natDegree_le_of_eval_nonneg`.
  - `\label{lem:sos-ray}` (lines 22–54): `exists_raySOS_of_eval_nonneg_Ici`,
    `exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four`,
    `eval_nonneg_Ici_iff_exists_raySOS_of_natDegree_le_four`,
    `natDegree_le_four_and_eval_nonneg_Ici_iff_exists_raySOS`,
    `exists_raySOS_of_eval_nonneg_Iic`,
    `exists_raySOS_of_eval_nonneg_Iic_of_natDegree_le_four`,
    `eval_nonneg_Iic_iff_exists_raySOS_of_natDegree_le_four`,
    `natDegree_le_four_and_eval_nonneg_Iic_iff_exists_raySOS`.
- `sections/9j_register.tex`:
  - `\label{item:spec}` (lines 92–100): `eigenvalue_im_eq_zero_of_isSymm`,
    `real_symm_eigenvalues`.
- `sections/9i_psd.tex`:
  - `\label{lem:ldlt}` (lines 9–28): `ldltElimPass`, `ldltElimPass_def`,
    `ldltElimPass_zero`, `ldltElimPass_succ`, `ldltElimPass_succ_of_lt_zero`,
    `ldltElimPass_succ_of_eq_zero`, `ldltElimPass_succ_of_pos`, `posSemidef_iff_ldltElimPass`.
  - `\label{lem:charpoly}` (lines 30–42): `charpolyShift`, `charpolyShift_def`,
    `charpolyShift_eval`, `posSemidef_iff_charpolyShift_coeff_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05226

open Polynomial

/-! ### Part 1: Global Univariate Sums of Squares (`lem:sos-line`) -/

section LineSOS

/-- Every real polynomial `p` that is everywhere nonnegative on `ℝ` is a sum of two squares
`p = g₁ ^ 2 + g₂ ^ 2` with `2 * g₁.natDegree ≤ p.natDegree` and
`2 * g₂.natDegree ≤ p.natDegree`. -/
theorem exists_sq_add_sq_of_eval_nonneg {p : ℝ[X]} (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ g₁ g₂ : ℝ[X],
      2 * g₁.natDegree ≤ p.natDegree ∧ 2 * g₂.natDegree ≤ p.natDegree ∧
        p = g₁ ^ 2 + g₂ ^ 2 :=
  Polynomial.eval_nonneg_iff_exists_sq_add_sq.mp hp

/-- Equivalence between global nonnegativity of `p : ℝ[X]` on `ℝ` and a degree-bounded
two-square decomposition `p = g₁ ^ 2 + g₂ ^ 2`. -/
theorem eval_nonneg_iff_exists_sq_add_sq {p : ℝ[X]} :
    (∀ x : ℝ, 0 ≤ p.eval x) ↔
      ∃ g₁ g₂ : ℝ[X],
        2 * g₁.natDegree ≤ p.natDegree ∧ 2 * g₂.natDegree ≤ p.natDegree ∧
          p = g₁ ^ 2 + g₂ ^ 2 :=
  Polynomial.eval_nonneg_iff_exists_sq_add_sq

/-- Every everywhere-nonnegative polynomial `p : ℝ[X]` is a bounded-degree sum of squares of
half-degree `p.natDegree / 2`. -/
theorem isUniBoundedSOS_of_eval_nonneg {p : ℝ[X]} (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    Optimization.SumOfSquares.IsUniBoundedSOS (p.natDegree / 2) p := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hp_eq⟩ := exists_sq_add_sq_of_eval_nonneg hp
  exact Optimization.SumOfSquares.isUniBoundedSOS_iff_exists_sq_add_sq.mpr
    ⟨g₁, g₂, by omega, by omega, hp_eq⟩

/-- Every everywhere-nonnegative polynomial `p : ℝ[X]` of degree at most `2 * k` satisfies
`Optimization.SumOfSquares.IsUniBoundedSOS k p`. -/
theorem isUniBoundedSOS_of_natDegree_le_of_eval_nonneg {k : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 2 * k) (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    Optimization.SumOfSquares.IsUniBoundedSOS k p :=
  Optimization.SumOfSquares.isUniBoundedSOS_iff_eval_nonneg.mpr ⟨hdeg, hp⟩

end LineSOS

/-! ### Part 2: Half-Line Sum-of-Squares Representations (`lem:sos-ray`) -/

section RaySOS

private lemma exists_even_odd_comp_sq (g : ℝ[X]) :
    ∃ a d : ℝ[X], g = a.comp (X ^ 2) + X * d.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨ap, dp, rfl⟩ := ihp
    obtain ⟨aq, dq, rfl⟩ := ihq
    exact ⟨ap + aq, dp + dq, by simp only [add_comp]; ring⟩
  | monomial n r =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨C r * X ^ k, 0, ?_⟩
      rw [← C_mul_X_pow_eq_monomial]
      simp [mul_comp, pow_comp, C_comp, X_comp, ← pow_mul]
    · refine ⟨0, C r * X ^ k, ?_⟩
      rw [← C_mul_X_pow_eq_monomial]
      simp [mul_comp, pow_comp, C_comp, X_comp, ← pow_mul]
      ring

private lemma natDegree_sq_add_sq (u v : ℝ[X]) :
    (u ^ 2 + v ^ 2).natDegree = 2 * max u.natDegree v.natDegree := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hdu : (u ^ 2).natDegree = 2 * u.natDegree := by simp
  have hdv : (v ^ 2).natDegree = 2 * v.natDegree := by simp
  rcases lt_trichotomy u.natDegree v.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le,
      natDegree_add_eq_right_of_natDegree_lt (by omega : (u ^ 2).natDegree < (v ^ 2).natDegree),
      hdv]
  · rw [heq, max_self]
    have hduv : (u ^ 2).natDegree = (v ^ 2).natDegree := by omega
    refine le_antisymm ((natDegree_add_le _ _).trans (by rw [hdu, hdv, heq]; simp)) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, ← hdv, ← hduv, coeff_natDegree, hduv, coeff_natDegree,
      leadingCoeff_pow, leadingCoeff_pow]
    have hpos : 0 < u.leadingCoeff ^ 2 + v.leadingCoeff ^ 2 :=
      add_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu))
        (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hv))
    exact hpos.ne'
  · rw [max_eq_left hgt.le,
      natDegree_add_eq_left_of_natDegree_lt (by omega : (v ^ 2).natDegree < (u ^ 2).natDegree),
      hdu]

private lemma isUniBoundedSOS_comp_of_natDegree_le_one {k : ℕ} {s q : ℝ[X]}
    (hs : Optimization.SumOfSquares.IsUniBoundedSOS k s) (hq : q.natDegree ≤ 1) :
    Optimization.SumOfSquares.IsUniBoundedSOS k (s.comp q) := by
  rw [Optimization.SumOfSquares.isUniBoundedSOS_iff_eval_nonneg] at hs ⊢
  refine ⟨natDegree_comp_le.trans (by nlinarith [hs.1]), fun x ↦ ?_⟩
  rw [eval_comp]
  exact hs.2 (q.eval x)

/-- Every real polynomial `p` nonnegative on `[a, ∞)` admits a bounded-degree half-line
sum-of-squares decomposition `p = σ₀ + (X - C a) * σ₁` with `IsUniBoundedSOS (p.natDegree / 2) σ₀`,
`IsUniBoundedSOS ((p.natDegree - 1) / 2) σ₁`, `σ₀.natDegree ≤ p.natDegree`,
`p ≠ 0 → σ₁.natDegree ≤ p.natDegree - 1`, and `p = 0 → σ₁ = 0`. -/
theorem exists_raySOS_of_eval_nonneg_Ici {a : ℝ} {p : ℝ[X]}
    (hp : ∀ x : ℝ, a ≤ x → 0 ≤ p.eval x) :
    ∃ σ₀ σ₁ : ℝ[X],
      Optimization.SumOfSquares.IsUniBoundedSOS (p.natDegree / 2) σ₀ ∧
      Optimization.SumOfSquares.IsUniBoundedSOS ((p.natDegree - 1) / 2) σ₁ ∧
      σ₀.natDegree ≤ p.natDegree ∧
      (p ≠ 0 → σ₁.natDegree ≤ p.natDegree - 1) ∧
      (p = 0 → σ₁ = 0) ∧
      p = σ₀ + (X - C a) * σ₁ := by
  by_cases hp0 : p = 0
  · refine ⟨0, 0, .zero _, .zero _, by simp, fun h ↦ (h hp0).elim, fun _ ↦ rfl, ?_⟩
    simp [hp0]
  let q : ℝ[X] := p.comp (X + C a)
  have hq_comp : q.comp (X - C a) = p := by
    dsimp only [q]
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [← hq_comp, h0, zero_comp])
  have hq_deg : q.natDegree = p.natDegree := by
    have h1 : q.natDegree ≤ p.natDegree :=
      natDegree_comp_le.trans (by simp)
    have h2 : p.natDegree ≤ q.natDegree := by
      conv_lhs => rw [← hq_comp]
      exact natDegree_comp_le.trans (by simp)
    omega
  have hq_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ q.eval u := fun u hu ↦ by
    rw [eval_comp, eval_add, eval_X, eval_C]
    exact hp (u + a) (by linarith)
  obtain ⟨g₁, g₂, -, -, hg⟩ :=
    exists_sq_add_sq_of_eval_nonneg (p := q.comp (X ^ 2)) fun t : ℝ ↦ by
      rw [eval_comp, eval_pow, eval_X]
      exact hq_nn (t ^ 2) (sq_nonneg t)
  obtain ⟨a₁, d₁, hg₁⟩ := exists_even_odd_comp_sq g₁
  obtain ⟨a₂, d₂, hg₂⟩ := exists_even_odd_comp_sq g₂
  let s₀ : ℝ[X] := a₁ ^ 2 + a₂ ^ 2
  let s₁ : ℝ[X] := d₁ ^ 2 + d₂ ^ 2
  have hq_split : q = s₀ + X * s₁ := by
    apply sub_eq_zero.mp
    let r : ℝ[X] := q - (s₀ + X * s₁)
    have hr_nn : ∀ u : ℝ, 0 ≤ u → r.eval u = 0 := fun u hu ↦ by
      have hpos := congrArg (eval (Real.sqrt u)) hg
      have hneg := congrArg (eval (-Real.sqrt u)) hg
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
      have hnsq : (-Real.sqrt u) ^ 2 = u := by rw [neg_sq, hsq]
      simp only [hg₁, hg₂, eval_comp, eval_add, eval_mul, eval_pow, eval_X, hsq, hnsq]
        at hpos hneg
      simp only [r, s₀, s₁, eval_sub, eval_add, eval_mul, eval_pow, eval_X]
      nlinarith [hsq]
    let S : Finset ℝ := (Finset.range (r.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hcard : r.natDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r S (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hr_nn k (Nat.cast_nonneg k)) hcard
  have hs_deg : s₀.natDegree ≤ p.natDegree ∧ s₁.natDegree ≤ p.natDegree - 1 := by
    rw [← hq_deg]
    by_cases hs₀0 : s₀ = 0
    · have hq_eq : q = X * s₁ := by simpa [hs₀0] using hq_split
      have hs₁0 : s₁ ≠ 0 := fun h0 ↦ hq0 (by simp [hq_eq, h0])
      rw [hs₀0, natDegree_zero, hq_eq, natDegree_X_mul hs₁0]
      exact ⟨Nat.zero_le _, by omega⟩
    by_cases hs₁0 : s₁ = 0
    · have hq_eq : q = s₀ := by simpa [hs₁0] using hq_split
      rw [hs₁0, natDegree_zero, hq_eq]
      exact ⟨le_rfl, Nat.zero_le _⟩
    have hev0 : s₀.natDegree = 2 * max a₁.natDegree a₂.natDegree := natDegree_sq_add_sq a₁ a₂
    have hev1 : s₁.natDegree = 2 * max d₁.natDegree d₂.natDegree := natDegree_sq_add_sq d₁ d₂
    have hXs₁ : (X * s₁).natDegree = s₁.natDegree + 1 := natDegree_X_mul hs₁0
    have hne : s₀.natDegree ≠ (X * s₁).natDegree := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq_eq : q.natDegree = (X * s₁).natDegree := by
        rw [hq_split, natDegree_add_eq_right_of_natDegree_lt hlt]
      omega
    · have hq_eq : q.natDegree = s₀.natDegree := by
        rw [hq_split, natDegree_add_eq_left_of_natDegree_lt hgt]
      omega
  have hs₀_sos : Optimization.SumOfSquares.IsUniBoundedSOS (p.natDegree / 2) s₀ := by
    have hmax : 2 * max a₁.natDegree a₂.natDegree ≤ p.natDegree := by
      rw [← natDegree_sq_add_sq a₁ a₂]
      exact hs_deg.1
    exact Optimization.SumOfSquares.isUniBoundedSOS_iff_exists_sq_add_sq.mpr
      ⟨a₁, a₂, by omega, by omega, rfl⟩
  have hs₁_sos : Optimization.SumOfSquares.IsUniBoundedSOS ((p.natDegree - 1) / 2) s₁ := by
    have hmax : 2 * max d₁.natDegree d₂.natDegree ≤ p.natDegree - 1 := by
      rw [← natDegree_sq_add_sq d₁ d₂]
      exact hs_deg.2
    exact Optimization.SumOfSquares.isUniBoundedSOS_iff_exists_sq_add_sq.mpr
      ⟨d₁, d₂, by omega, by omega, rfl⟩
  have hlin : (X - C a).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
  refine ⟨s₀.comp (X - C a), s₁.comp (X - C a),
    isUniBoundedSOS_comp_of_natDegree_le_one hs₀_sos hlin,
    isUniBoundedSOS_comp_of_natDegree_le_one hs₁_sos hlin,
    natDegree_comp_le.trans (by nlinarith [hs_deg.1]),
    fun _ ↦ natDegree_comp_le.trans (by nlinarith [hs_deg.2]),
    fun h ↦ (hp0 h).elim, ?_⟩
  conv_lhs => rw [← hq_comp, hq_split]
  simp only [add_comp, mul_comp, X_comp]

/-- Degree-bounded specialization (`natDegree ≤ 4`) of `exists_raySOS_of_eval_nonneg_Ici`:
every real polynomial `p` of degree at most `4` nonnegative on `[a, ∞)` decomposes as
`p = σ₀ + (X - C a) * σ₁` with `IsUniBoundedSOS 2 σ₀` and `IsUniBoundedSOS 1 σ₁`. -/
theorem exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four {a : ℝ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 4) (hp : ∀ x : ℝ, a ≤ x → 0 ≤ p.eval x) :
    ∃ σ₀ σ₁ : ℝ[X],
      Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
      Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
      p = σ₀ + (X - C a) * σ₁ := by
  obtain ⟨σ₀, σ₁, hs₀, hs₁, -, -, -, hp_eq⟩ := exists_raySOS_of_eval_nonneg_Ici hp
  exact ⟨σ₀, σ₁, hs₀.mono (by omega), hs₁.mono (by omega), hp_eq⟩

/-- Equivalence for degree `≤ 4` polynomials between nonnegativity on `[a, ∞)` and an exact
ray sum-of-squares decomposition `p = σ₀ + (X - C a) * σ₁` with half-degree bounds `2` and `1`. -/
theorem eval_nonneg_Ici_iff_exists_raySOS_of_natDegree_le_four {a : ℝ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 4) :
    (∀ x : ℝ, a ≤ x → 0 ≤ p.eval x) ↔
      ∃ σ₀ σ₁ : ℝ[X],
        Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
        Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
        p = σ₀ + (X - C a) * σ₁ := by
  refine ⟨exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four hdeg, ?_⟩
  rintro ⟨σ₀, σ₁, hs₀, hs₁, rfl⟩ x hx
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  exact add_nonneg (hs₀.eval_nonneg x) (mul_nonneg (sub_nonneg.mpr hx) (hs₁.eval_nonneg x))

/-- Unconditional degree-`≤ 4` equivalence between `p.natDegree ≤ 4 ∧ ∀ x ≥ a, 0 ≤ p.eval x` and
a half-line sum-of-squares decomposition `p = σ₀ + (X - C a) * σ₁`. -/
theorem natDegree_le_four_and_eval_nonneg_Ici_iff_exists_raySOS {a : ℝ} {p : ℝ[X]} :
    (p.natDegree ≤ 4 ∧ ∀ x : ℝ, a ≤ x → 0 ≤ p.eval x) ↔
      ∃ σ₀ σ₁ : ℝ[X],
        Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
        Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
        p = σ₀ + (X - C a) * σ₁ := by
  refine ⟨fun ⟨hdeg, hp⟩ ↦ exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four hdeg hp, ?_⟩
  rintro ⟨σ₀, σ₁, hs₀, hs₁, rfl⟩
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simpa using hs₀.natDegree_le) ?_), fun x hx ↦ ?_⟩
  · have hmul := natDegree_mul_le (p := X - C a) (q := σ₁)
    have hx_deg : (X - C a).natDegree = 1 := natDegree_X_sub_C a
    have hs₁_deg := hs₁.natDegree_le
    omega
  · simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₀.eval_nonneg x) (mul_nonneg (sub_nonneg.mpr hx) (hs₁.eval_nonneg x))

/-- Mirrored half-line sum-of-squares decomposition on `(-∞, a]`: every real polynomial `p`
nonnegative on `(-∞, a]` decomposes as `p = σ₀ + (C a - X) * σ₁` with
`IsUniBoundedSOS (p.natDegree / 2) σ₀`, `IsUniBoundedSOS ((p.natDegree - 1) / 2) σ₁`,
`σ₀.natDegree ≤ p.natDegree`, `p ≠ 0 → σ₁.natDegree ≤ p.natDegree - 1`, and
`p = 0 → σ₁ = 0`. -/
theorem exists_raySOS_of_eval_nonneg_Iic {a : ℝ} {p : ℝ[X]}
    (hp : ∀ x : ℝ, x ≤ a → 0 ≤ p.eval x) :
    ∃ σ₀ σ₁ : ℝ[X],
      Optimization.SumOfSquares.IsUniBoundedSOS (p.natDegree / 2) σ₀ ∧
      Optimization.SumOfSquares.IsUniBoundedSOS ((p.natDegree - 1) / 2) σ₁ ∧
      σ₀.natDegree ≤ p.natDegree ∧
      (p ≠ 0 → σ₁.natDegree ≤ p.natDegree - 1) ∧
      (p = 0 → σ₁ = 0) ∧
      p = σ₀ + (C a - X) * σ₁ := by
  let q : ℝ[X] := p.comp (-X)
  have hq_comp : q.comp (-X) = p := by
    dsimp only [q]
    rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
  have hq_deg : q.natDegree = p.natDegree := by
    have hneg_deg : (-X : ℝ[X]).natDegree ≤ 1 := by simp
    have h1 : q.natDegree ≤ p.natDegree := natDegree_comp_le.trans (by nlinarith)
    have h2 : p.natDegree ≤ q.natDegree := by
      conv_lhs => rw [← hq_comp]
      exact natDegree_comp_le.trans (by nlinarith)
    omega
  have hq_nn : ∀ y : ℝ, -a ≤ y → 0 ≤ q.eval y := fun y hy ↦ by
    rw [eval_comp, eval_neg, eval_X]
    exact hp (-y) (by linarith)
  obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hτ₀_deg, hτ₁_deg, hτ₁_zero, hq_eq⟩ :=
    exists_raySOS_of_eval_nonneg_Ici hq_nn
  have hnegX : (-X : ℝ[X]).natDegree ≤ 1 := by simp
  refine ⟨τ₀.comp (-X), τ₁.comp (-X),
    hq_deg ▸ isUniBoundedSOS_comp_of_natDegree_le_one hτ₀ hnegX,
    hq_deg ▸ isUniBoundedSOS_comp_of_natDegree_le_one hτ₁ hnegX,
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hnegX)).trans (by
      rw [mul_one, ← hq_deg]
      exact hτ₀_deg),
    fun hp0 ↦ ?_,
    fun hp0 ↦ by
      have hq0 : q = 0 := by simp [q, hp0]
      simp [hτ₁_zero hq0],
    ?_⟩
  · have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [← hq_comp, h0, zero_comp])
    exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hnegX)).trans (by
      rw [mul_one, ← hq_deg]
      exact hτ₁_deg hq0)
  · conv_lhs => rw [← hq_comp, hq_eq]
    rw [add_comp, mul_comp, sub_comp, X_comp, C_comp, map_neg]
    ring

/-- Degree-bounded specialization (`natDegree ≤ 4`) of `exists_raySOS_of_eval_nonneg_Iic` on
`(-∞, a]`. -/
theorem exists_raySOS_of_eval_nonneg_Iic_of_natDegree_le_four {a : ℝ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 4) (hp : ∀ x : ℝ, x ≤ a → 0 ≤ p.eval x) :
    ∃ σ₀ σ₁ : ℝ[X],
      Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
      Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
      p = σ₀ + (C a - X) * σ₁ := by
  obtain ⟨σ₀, σ₁, hs₀, hs₁, -, -, -, hp_eq⟩ := exists_raySOS_of_eval_nonneg_Iic hp
  exact ⟨σ₀, σ₁, hs₀.mono (by omega), hs₁.mono (by omega), hp_eq⟩

/-- Equivalence for degree `≤ 4` polynomials between nonnegativity on `(-∞, a]` and a half-line
sum-of-squares decomposition `p = σ₀ + (C a - X) * σ₁` with half-degree bounds `2` and `1`. -/
theorem eval_nonneg_Iic_iff_exists_raySOS_of_natDegree_le_four {a : ℝ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 4) :
    (∀ x : ℝ, x ≤ a → 0 ≤ p.eval x) ↔
      ∃ σ₀ σ₁ : ℝ[X],
        Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
        Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
        p = σ₀ + (C a - X) * σ₁ := by
  refine ⟨exists_raySOS_of_eval_nonneg_Iic_of_natDegree_le_four hdeg, ?_⟩
  rintro ⟨σ₀, σ₁, hs₀, hs₁, rfl⟩ x hx
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  exact add_nonneg (hs₀.eval_nonneg x) (mul_nonneg (sub_nonneg.mpr hx) (hs₁.eval_nonneg x))

/-- Unconditional degree-`≤ 4` equivalence between `p.natDegree ≤ 4 ∧ ∀ x ≤ a, 0 ≤ p.eval x` and
a half-line sum-of-squares decomposition `p = σ₀ + (C a - X) * σ₁`. -/
theorem natDegree_le_four_and_eval_nonneg_Iic_iff_exists_raySOS {a : ℝ} {p : ℝ[X]} :
    (p.natDegree ≤ 4 ∧ ∀ x : ℝ, x ≤ a → 0 ≤ p.eval x) ↔
      ∃ σ₀ σ₁ : ℝ[X],
        Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
        Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
        p = σ₀ + (C a - X) * σ₁ := by
  refine ⟨fun ⟨hdeg, hp⟩ ↦ exists_raySOS_of_eval_nonneg_Iic_of_natDegree_le_four hdeg hp, ?_⟩
  rintro ⟨σ₀, σ₁, hs₀, hs₁, rfl⟩
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simpa using hs₀.natDegree_le) ?_), fun x hx ↦ ?_⟩
  · have hmul := natDegree_mul_le (p := C a - X) (q := σ₁)
    have hca : (C a - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hs₁_deg := hs₁.natDegree_le
    omega
  · simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₀.eval_nonneg x) (mul_nonneg (sub_nonneg.mpr hx) (hs₁.eval_nonneg x))

end RaySOS

/-! ### Part 3: Real Spectrum and Charpoly Criterion (`item:spec`, `lem:charpoly`) -/

section SpectralAndCharpoly

open Matrix
open scoped Matrix

/-- Any complex eigenvalue `μ` of a real symmetric matrix `G` is real (`μ.im = 0`). -/
theorem eigenvalue_im_eq_zero_of_isSymm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (hmul : (G.map Complex.ofRealHom) *ᵥ v = μ • v) : μ.im = 0 := by
  have hH_real : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  have hH_complex : (G.map Complex.ofRealHom).IsHermitian :=
    hH_real.map Complex.ofRealHom fun x ↦ by simp
  have hself : star (star v ⬝ᵥ (G.map Complex.ofRealHom) *ᵥ v) =
      star v ⬝ᵥ (G.map Complex.ofRealHom) *ᵥ v :=
    hH_complex.star_dotProduct_mulVec_comm v v
  have hquad : star v ⬝ᵥ (G.map Complex.ofRealHom) *ᵥ v = μ * (star v ⬝ᵥ v) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      (star v j * v j).re = (v j).re * (v j).re + (v j).im * (v j).im ∧
      (star v j * v j).im = 0 := fun j ↦ by
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact ⟨by ring, by ring⟩
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    rw [dotProduct, Complex.re_sum]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos'
      (fun j _ ↦ by rw [(hterm j).1]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, ?_⟩
    rw [(hterm i).1]
    rcases eq_or_ne (v i).re 0 with hre | hre
    · have him : (v i).im ≠ 0 := fun h ↦ hi (Complex.ext hre h)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr him)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre) (mul_self_nonneg _)
  have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
    rw [dotProduct, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ ↦ (hterm j).2
  have him_zero : (μ * (star v ⬝ᵥ v)).im = 0 := by
    have him := congrArg Complex.im (hquad ▸ hself)
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [Complex.mul_im, hnorm_im, mul_zero, zero_add] at him_zero
  exact (mul_eq_zero.mp him_zero).resolve_right hnorm_pos.ne'

/-- Every real symmetric matrix `G : Matrix (Fin n) (Fin n) ℝ` has real eigenvalues
`lam : Fin n → ℝ` (coming from `Matrix.IsHermitian.eigenvalues` via
`Matrix.isHermitian_iff_isSymm`) such that `G.charpoly = ∏ i, (X - C (lam i))`,
`(-G).charpoly = ∏ i, (X + C (lam i))`, and `G.PosSemidef ↔ ∀ i, 0 ≤ lam i`. -/
theorem real_symm_eigenvalues {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) :
    ∃ lam : Fin n → ℝ,
      G.charpoly = ∏ i : Fin n, (X - C (lam i)) ∧
      (-G).charpoly = ∏ i : Fin n, (X + C (lam i)) ∧
      (G.PosSemidef ↔ ∀ i : Fin n, 0 ≤ lam i) := by
  have hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  refine ⟨hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa using hH.charpoly_eq
  · have hneg_char : (-G).charpoly = ∏ i : Fin n, (X - C (-hH.eigenvalues i)) := by
      conv_lhs =>
        rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Matrix.neg_mul,
          ← Matrix.mul_neg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      simp [Matrix.charpoly_diagonal, Matrix.diagonal_neg]
    simpa [map_neg, sub_neg_eq_add] using hneg_char
  · simpa [Pi.le_def] using hH.posSemidef_iff_eigenvalues_nonneg

/-- The shifted determinant polynomial `s ↦ det (G + s • I)` of a real square matrix `G`,
defined as `(-G).charpoly`. -/
noncomputable def charpolyShift {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  (-G).charpoly

/-- Definitional unfolding of `charpolyShift`. -/
lemma charpolyShift_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    charpolyShift G = (-G).charpoly :=
  rfl

/-- Evaluation of `charpolyShift G` at `s : ℝ` equals `det (G + s • 1)`. -/
@[simp]
theorem charpolyShift_eval {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    (charpolyShift G).eval s = (G + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  rw [charpolyShift_def, Matrix.eval_charpoly, Matrix.scalar_apply]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]

/-- `charpolyShift G` is monic of degree `n`. -/
theorem charpolyShift_monic {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    (charpolyShift G).Monic :=
  (-G).charpoly_monic

/-- The natural degree of `charpolyShift G` equals the matrix dimension `n`. -/
@[simp]
theorem charpolyShift_natDegree {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    (charpolyShift G).natDegree = n := by
  simp [charpolyShift_def]

private lemma coeff_nonneg_prod_X_add_C {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (f i))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)
    rw [coeff_add, coeff_X, coeff_C]
    have ha0 := hf a (Finset.mem_insert_self a s)
    split_ifs <;> linarith

/-- **Characteristic-polynomial coefficient criterion**: a real symmetric matrix `G` is positive
semidefinite if and only if every coefficient of `charpolyShift G` (i.e., `s ↦ det (G + s • I)`)
is nonnegative. -/
theorem posSemidef_iff_charpolyShift_coeff_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsSymm) :
    G.PosSemidef ↔ ∀ k : ℕ, 0 ≤ (charpolyShift G).coeff k := by
  obtain ⟨lam, -, hchar, hpsd⟩ := real_symm_eigenvalues hG
  have hshift : charpolyShift G = ∏ i : Fin n, (X + C (lam i)) := by
    rw [charpolyShift_def, hchar]
  constructor
  · intro h k
    rw [hshift]
    exact coeff_nonneg_prod_X_add_C Finset.univ lam (fun i _ ↦ (hpsd.mp h) i) k
  · intro hcoeff
    rw [hpsd]
    intro j
    by_contra hj
    have hj_lt : lam j < 0 := not_le.mp hj
    set s : ℝ := -lam j
    have hs_pos : 0 < s := neg_pos.mpr hj_lt
    have heval_zero : (charpolyShift G).eval s = 0 := by
      rw [hshift, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [s]
    have hmonic : (charpolyShift G).coeff n = 1 := by
      have hlc := (charpolyShift_monic G).leadingCoeff
      rwa [leadingCoeff, charpolyShift_natDegree] at hlc
    have heval_pos : 0 < (charpolyShift G).eval s := by
      rw [eval_eq_sum_range' (lt_of_eq_of_lt (charpolyShift_natDegree G) (Nat.lt_succ_self n))]
      have hsplit := Finset.add_sum_erase (Finset.range (n + 1))
        (fun k ↦ (charpolyShift G).coeff k * s ^ k) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      rw [← hsplit, hmonic, one_mul]
      refine add_pos_of_pos_of_nonneg (pow_pos hs_pos n) (Finset.sum_nonneg fun k _ ↦ ?_)
      exact mul_nonneg (hcoeff k) (pow_nonneg hs_pos.le k)
    exact heval_pos.ne' heval_zero

end SpectralAndCharpoly

/-! ### Part 4: Exact Pivot / Elimination Criterion (`lem:ldlt`) -/

section LDLT

open scoped Matrix

/-- Recursive Gaussian elimination without pivoting on a real square matrix:
- for `n = 0`, passes trivially;
- for `n = m + 1`, fails if `G 0 0 < 0`; if `G 0 0 = 0`, requires the first row `G 0 j` to be
  identically zero and recurses on the trailing principal submatrix `G.submatrix Fin.succ Fin.succ`;
  if `G 0 0 > 0`, eliminates the first row and column and recurses on the Schur complement
  `(i, j) ↦ G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0`. -/
noncomputable def ldltElimPass : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Prop
  | 0, _ => True
  | m + 1, G =>
    if G 0 0 < 0 then False
    else if G 0 0 = 0 then
      (∀ j : Fin (m + 1), G 0 j = 0) ∧ ldltElimPass (G.submatrix Fin.succ Fin.succ)
    else
      ldltElimPass (Matrix.of fun i j : Fin m ↦
        G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0)

/-- Definitional unfolding of `ldltElimPass`. -/
lemma ldltElimPass_def {n : ℕ} :
    (ldltElimPass (n := n)) =
      match n with
      | 0 => fun _ ↦ True
      | m + 1 => fun G ↦
        if G 0 0 < 0 then False
        else if G 0 0 = 0 then
          (∀ j : Fin (m + 1), G 0 j = 0) ∧ ldltElimPass (G.submatrix Fin.succ Fin.succ)
        else
          ldltElimPass (Matrix.of fun i j : Fin m ↦
            G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) := by
  cases n <;> rfl

/-- On `0 × 0` matrices, `ldltElimPass` always holds. -/
@[simp]
theorem ldltElimPass_zero (G : Matrix (Fin 0) (Fin 0) ℝ) : ldltElimPass G :=
  trivial

/-- Step unfolding of `ldltElimPass` on `(m + 1) × (m + 1)` matrices. -/
@[simp]
theorem ldltElimPass_succ {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ldltElimPass G ↔
      if G 0 0 < 0 then False
      else if G 0 0 = 0 then
        (∀ j : Fin (m + 1), G 0 j = 0) ∧ ldltElimPass (G.submatrix Fin.succ Fin.succ)
      else
        ldltElimPass (Matrix.of fun i j : Fin m ↦
          G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) :=
  Iff.rfl

/-- When the leading diagonal entry is strictly negative, `ldltElimPass` fails. -/
theorem ldltElimPass_succ_of_lt_zero {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : G 0 0 < 0) : ¬ ldltElimPass G := by
  rw [ldltElimPass_succ]
  simp [h]

/-- When the leading diagonal entry is zero, `ldltElimPass` holds iff the first row vanishes and
the trailing principal block passes. -/
theorem ldltElimPass_succ_of_eq_zero {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : G 0 0 = 0) :
    ldltElimPass G ↔
      (∀ j : Fin (m + 1), G 0 j = 0) ∧ ldltElimPass (G.submatrix Fin.succ Fin.succ) := by
  rw [ldltElimPass_succ]
  simp [h]

/-- When the leading diagonal entry is strictly positive, `ldltElimPass` holds iff the Schur
complement passes. -/
theorem ldltElimPass_succ_of_pos {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : 0 < G 0 0) :
    ldltElimPass G ↔
      ldltElimPass (Matrix.of fun i j : Fin m ↦
        G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) := by
  rw [ldltElimPass_succ]
  simp [h.not_gt, h.ne']

private lemma isSymm_schur_succ {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G.IsSymm) :
    (Matrix.of fun i j : Fin m ↦ G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hG.apply i.succ j.succ, hG.apply 0 i.succ, hG.apply j.succ 0]
  ring

private lemma dotProduct_mulVec_succ_split {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G.IsSymm) (x : Fin (m + 1) → ℝ) :
    let y : Fin m → ℝ := fun i ↦ x i.succ
    let b : Fin m → ℝ := fun i ↦ G i.succ 0
    x ⬝ᵥ (G *ᵥ x) =
      G 0 0 * (x 0) ^ 2 + 2 * x 0 * (b ⬝ᵥ y) +
        y ⬝ᵥ ((G.submatrix Fin.succ Fin.succ) *ᵥ y) := by
  intro y b
  simp only [dotProduct, Matrix.mulVec]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, Matrix.submatrix_apply]
  have h00 : x 0 * (G 0 0 * x 0 + ∑ j : Fin m, G 0 j.succ * x j.succ) =
      G 0 0 * (x 0) ^ 2 + x 0 * ∑ j : Fin m, G j.succ 0 * x j.succ := by
    rw [mul_add]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hG.apply 0 j.succ]
  have hswap : (∑ i : Fin m, x i.succ * (G i.succ 0 * x 0)) =
      x 0 * ∑ i : Fin m, G i.succ 0 * x i.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrest :
      ∑ i : Fin m, x i.succ * (G i.succ 0 * x 0 + ∑ j : Fin m, G i.succ j.succ * x j.succ) =
        x 0 * ∑ i : Fin m, G i.succ 0 * x i.succ +
          ∑ i : Fin m, x i.succ * ∑ j : Fin m, G i.succ j.succ * x j.succ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]
  rw [h00, hrest]
  simp only [y, b]
  ring

private lemma dotProduct_mulVec_schur {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G.IsSymm) (hd : G 0 0 ≠ 0) (y : Fin m → ℝ) :
    let S : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j : Fin m ↦ G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0
    let b : Fin m → ℝ := fun i ↦ G i.succ 0
    y ⬝ᵥ (S *ᵥ y) =
      y ⬝ᵥ ((G.submatrix Fin.succ Fin.succ) *ᵥ y) - (b ⬝ᵥ y) ^ 2 / G 0 0 := by
  intro S b
  simp only [dotProduct, Matrix.mulVec, S, b, Matrix.of_apply, Matrix.submatrix_apply]
  have hsub : ∑ i : Fin m, y i * ∑ j : Fin m,
        (G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) * y j =
      (∑ i : Fin m, y i * ∑ j : Fin m, G i.succ j.succ * y j) -
        ∑ i : Fin m, y i * ∑ j : Fin m, G i.succ 0 * G 0 j.succ / G 0 0 * y j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  congr 1
  have hprod : (∑ i : Fin m, G i.succ 0 * y i) ^ 2 / G 0 0 =
      ∑ i : Fin m, y i * ∑ j : Fin m, G i.succ 0 * G 0 j.succ / G 0 0 * y j := by
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hG.apply 0 j.succ]
    field_simp [hd]
  exact hprod.symm

/-- **Pivot / LDLᵀ elimination criterion**: a real symmetric matrix `G` is positive semidefinite if
and only if Gaussian elimination without pivoting succeeds (`ldltElimPass G`). -/
theorem posSemidef_iff_ldltElimPass {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) :
    G.PosSemidef ↔ ldltElimPass G := by
  induction n with
  | zero =>
    simp only [ldltElimPass_zero, iff_true]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hG)
      fun x ↦ ?_
    simp
  | succ m ih =>
    have hGh : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
    rcases lt_trichotomy (G 0 0) 0 with hneg | hzero | hpos
    · rw [ldltElimPass_succ]
      split_ifs
      · refine ⟨fun hpsd ↦ ?_, False.elim⟩
        linarith [hpsd.diag_nonneg (i := 0)]
      · contradiction
    · rw [ldltElimPass_succ]
      split_ifs
      · linarith
      · have hS_symm : (G.submatrix Fin.succ Fin.succ).IsSymm := hG.submatrix Fin.succ
        rw [← ih hS_symm]
        constructor
        · intro hpsd
          refine ⟨fun j ↦ ?_, hpsd.submatrix Fin.succ⟩
          by_cases hj0 : j = 0
          · subst hj0; exact hzero
          · by_contra hne
            let v : Fin (m + 1) → ℝ :=
              -(G j j + 1) • Pi.single (0 : Fin (m + 1)) (1 : ℝ) +
                (2 * G 0 j) • Pi.single j (1 : ℝ)
            have hv0 : v 0 = -(G j j + 1) := by
              simp [v, Ne.symm hj0]
            have hvj : v j = 2 * G 0 j := by
              simp [v, hj0]
            have hv_other : ∀ k : Fin (m + 1), k ≠ 0 → k ≠ j → v k = 0 := by
              intro k hk0 hkj
              simp [v, hk0, hkj]
            have hnonneg := hpsd.dotProduct_mulVec_nonneg v
            have hquad_v : star v ⬝ᵥ (G *ᵥ v) = -4 * (G 0 j) ^ 2 := by
              have hsum_single : ∀ w : Fin (m + 1) → ℝ,
                  (∑ k : Fin (m + 1), v k * w k) =
                    v 0 * w 0 + v j * w j := fun w ↦ by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
                congr 1
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)]
                have hrest0 : ∑ k ∈ (Finset.univ.erase 0).erase j, v k * w k = 0 := by
                  refine Finset.sum_eq_zero fun k hk ↦ ?_
                  rw [Finset.mem_erase, Finset.mem_erase] at hk
                  rw [hv_other k hk.2.1 hk.1, zero_mul]
                rw [hrest0, add_zero]
              have hsum_single_right : ∀ w : Fin (m + 1) → ℝ,
                  (∑ k : Fin (m + 1), w k * v k) =
                    w 0 * v 0 + w j * v j := fun w ↦ by
                simp_rw [mul_comm (w _) (v _)]
                rw [hsum_single w]
              simp only [star_trivial, dotProduct, Matrix.mulVec]
              rw [hsum_single]
              simp_rw [hsum_single_right]
              rw [hv0, hvj, hzero, hG.apply 0 j]
              ring
            rw [hquad_v] at hnonneg
            have hsq_pos : 0 < (G 0 j) ^ 2 := sq_pos_of_ne_zero hne
            linarith
        · rintro ⟨hrow0, hS_psd⟩
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGh fun x ↦ ?_
          have hcol0 : ∀ i : Fin (m + 1), G i 0 = 0 := fun i ↦ by rw [hG.apply 0 i, hrow0 i]
          rw [star_trivial, dotProduct_mulVec_succ_split hG x]
          have hb0 : (fun i : Fin m ↦ G i.succ 0) = 0 := funext fun i ↦ hcol0 i.succ
          rw [hzero, zero_mul, hb0, zero_dotProduct, mul_zero, zero_add, zero_add]
          simpa using hS_psd.dotProduct_mulVec_nonneg (fun i ↦ x i.succ)
    · rw [ldltElimPass_succ]
      split_ifs
      · linarith
      · linarith
      · let S : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.of fun i j : Fin m ↦ G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0
        have hS_symm : S.IsSymm := isSymm_schur_succ hG
        rw [← ih hS_symm]
        let b : Fin m → ℝ := fun i ↦ G i.succ 0
        have hquad : ∀ x : Fin (m + 1) → ℝ,
            let y : Fin m → ℝ := fun i ↦ x i.succ
            x ⬝ᵥ (G *ᵥ x) = G 0 0 * (x 0 + (b ⬝ᵥ y) / G 0 0) ^ 2 + y ⬝ᵥ (S *ᵥ y) := by
          intro x y
          rw [dotProduct_mulVec_succ_split hG x, dotProduct_mulVec_schur hG hpos.ne' y]
          change G 0 0 * (x 0) ^ 2 + 2 * x 0 * (b ⬝ᵥ y) +
              y ⬝ᵥ ((G.submatrix Fin.succ Fin.succ) *ᵥ y) =
            G 0 0 * (x 0 + (b ⬝ᵥ y) / G 0 0) ^ 2 +
              (y ⬝ᵥ ((G.submatrix Fin.succ Fin.succ) *ᵥ y) - (b ⬝ᵥ y) ^ 2 / G 0 0)
          field_simp [hpos.ne']
          ring
        constructor
        · intro hpsd
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            (Matrix.isHermitian_iff_isSymm.mpr hS_symm) fun y ↦ ?_
          let x : Fin (m + 1) → ℝ := Fin.cons (-(b ⬝ᵥ y) / G 0 0) y
          have hnonneg := hpsd.dotProduct_mulVec_nonneg x
          rw [star_trivial, hquad x] at hnonneg
          have hx0 : x 0 = -(b ⬝ᵥ y) / G 0 0 := rfl
          have hxy : (fun i : Fin m ↦ x i.succ) = y := funext fun i ↦ rfl
          rw [hx0, hxy] at hnonneg
          have hcancel : -(b ⬝ᵥ y) / G 0 0 + (b ⬝ᵥ y) / G 0 0 = 0 := by ring
          simpa [hcancel] using hnonneg
        · intro hS_psd
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGh fun x ↦ ?_
          rw [star_trivial, hquad x]
          refine add_nonneg (mul_nonneg hpos.le (sq_nonneg _)) ?_
          simpa using hS_psd.dotProduct_mulVec_nonneg (fun i ↦ x i.succ)

end LDLT

/-! ### Non-vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive PSD witness tested by `ldltElimPass`: the rank-`1` `2 × 2` all-ones matrix is
positive semidefinite. -/
theorem gramRankOneTwo_posSemidef :
    (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ))).PosSemidef := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hsymm : G.IsSymm := by ext i j; rfl
  change G.PosSemidef
  rw [posSemidef_iff_ldltElimPass hsymm]
  simp [G]

/-- Positive PSD witness exercising the zero-pivot skip branch in `ldltElimPass`: `diag(0, 1)` is
positive semidefinite. -/
theorem gramZeroPivotGood_posSemidef :
    (Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0)).PosSemidef := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hsymm : G.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  change G.PosSemidef
  rw [posSemidef_iff_ldltElimPass hsymm]
  simp [G]

/-- Negative witness for the zero-pivot rule in `ldltElimPass`: a symmetric `2 × 2` matrix with
`G 0 0 = 0` and `G 0 1 = 1` fails `ldltElimPass` and is not positive semidefinite. -/
theorem gramZeroPivotBad_not_posSemidef :
    ¬ (Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (0 : ℝ) else 1)).PosSemidef := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  have hsymm : G.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  change ¬ G.PosSemidef
  rw [posSemidef_iff_ldltElimPass hsymm]
  simp only [ldltElimPass_succ, G, Matrix.of_apply]
  norm_num
  exact ⟨1, by simp⟩

/-- Negative witness via `charpolyShift`: the symmetric matrix `[[1, 2], [2, 1]]` has constant
coefficient `-3 < 0` in `charpolyShift`, hence is not positive semidefinite. -/
theorem gramIndefTwo_not_posSemidef :
    ¬ (Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2)).PosSemidef := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hsymm : G.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  change ¬ G.PosSemidef
  rw [posSemidef_iff_charpolyShift_coeff_nonneg hsymm]
  push Not
  refine ⟨0, ?_⟩
  rw [coeff_zero_eq_eval_zero, charpolyShift_eval, zero_smul, add_zero, Matrix.det_fin_two]
  simp only [G, Matrix.of_apply]
  norm_num

/-- Concrete degree-`4` half-line SOS witness on `[1, ∞)`: `X ^ 4 - 1` decomposes as
`σ₀ + (X - 1) * σ₁` with `IsUniBoundedSOS 2 σ₀` and `IsUniBoundedSOS 1 σ₁`. -/
theorem exists_raySOS_X_pow_four_sub_one :
    ∃ σ₀ σ₁ : ℝ[X],
      Optimization.SumOfSquares.IsUniBoundedSOS 2 σ₀ ∧
      Optimization.SumOfSquares.IsUniBoundedSOS 1 σ₁ ∧
      (X ^ 4 - 1 : ℝ[X]) = σ₀ + (X - C 1) * σ₁ := by
  refine (eval_nonneg_Ici_iff_exists_raySOS_of_natDegree_le_four (a := 1) ?_).mp fun x hx ↦ ?_
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp only [eval_sub, eval_pow, eval_X, eval_one]
    have hx4 : (1 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ zero_le_one hx 4
    linarith

end Witnesses

end Papers.arxiv_2607_05226
