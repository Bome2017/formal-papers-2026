module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Feng, Xiao Tang, "Higher regularity
   of solutions of an iterative functional equation", arXiv:2604.14244 (v1),
   https://arxiv.org/abs/2604.14244. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FaaDiBruno
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_14244.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operators, Parameter Selection, and Higher-Order Jet Expressions

This module formalizes the reformulation of the iterative functional equation, parameter selection,
the base contraction operator $\Lambda$, the inductive Faà di Bruno jet operators $H_k$ and
$\Psi_k$, their uniform fiber contractivity `(A2)`, and their continuity `(A3)` from Section 3 of
Liang Feng and Xiao Tang, *Higher regularity of solutions of an iterative functional equation*
(`arXiv:2604.14244v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `eq_iter_iff_eq_symm_comp`: equivalence between $\phi^2(x) = h(\phi(f(x))) + g(x)$ and the
  fixed-point equation $\phi(x) = h^{-1}(\phi^2(f^{-1}(x)) - g(f^{-1}(x)))$.
- `exists_small_beta_params`, `exists_rho_k_of_bound`: existence of $L, \rho_1, \dots, \rho_n > 0$
  satisfying inequalities `\eqref{3}`, `\eqref{44}`, `\eqref{55}`, and `\eqref{8}` when $\beta > 0$
  is sufficiently small.
- `lambdaOp`, `contractingWith_lambdaOp`, `isFixedPt_lambdaOp_iff`: the base operator
  $\Lambda : C_b^{0,1}(\mathbb{R}; L) \to C_b^{0,1}(\mathbb{R}; L)$ and assertion `(A1)`.
- `JetExpr`, `evalJetExpr`, `jetExprBound`, `norm_evalJetExpr_le`, `continuous_evalJetExpr`:
  inductive algebraic-composition syntax tree built from constants, $\mathcal{F}_j$,
  $\mathcal{G}$, $\mathcal{B}$, $\oplus$, $\bullet$, and $\odot$ with uniform supremum bounds and
  joint continuity.
- `hkExpr`, `psiOp`, `abs_psiOp_sub_le`, `continuous_psiOp_fixed_last`,
  `iteratedDeriv_lambdaOp_eq_psiOp`: exact Faà di Bruno construction of $H_k$ and $\Psi_k$,
  uniform fiber contractivity `(A2)`, fiber continuity `(A3)`, and the derivative identity
  $(\Lambda(\phi))^{(k)} = \Psi_k(\phi, \phi', \dots, \phi^{(k)})$.

## Source correspondence

- `Smooth_solu._func._equa.-latex-FT.tex`:
  - Section 1 Remark `\label{remark}` and Section 3 `\eqref{3}`–`\eqref{8}` (lines 163, 395–422):
    `exists_small_beta_params`, `exists_rho_k_of_bound`.
  - Section 3 `\eqref{11}` (lines 338–350): `eq_iter_iff_eq_symm_comp`.
  - Section 3 `\eqref{qq}` and `(A1)` (lines 361–364, 429, 448, 470): `lambdaOp`,
    `contractingWith_lambdaOp`, `isFixedPt_lambdaOp_iff`.
  - Section 3 `\eqref{psik}`, `\eqref{H_k}`, `(A2)`, `(A3)` (lines 365–393, 427–496):
    `JetExpr`, `hkExpr`, `psiOp`, `abs_psiOp_sub_le`, `continuous_psiOp_fixed_last`,
    `iteratedDeriv_lambdaOp_eq_psiOp` (see `README.md#formalization-notes` and
    `Papers/arxiv_2604_14244/Errata.lean` for the exact Faà di Bruno summation weights in
    `\eqref{H_k}` and the $k = 1$ specialization of `\eqref{psik}`).
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace Papers.arxiv_2604_14244

/-! ### 1. Equivalence of the Iterative Functional Equation -/

/-- Under the global diffeomorphism hypotheses on $h$ and $f$ (`\eqref{o}`, `\eqref{oo}`), a
function $\phi : \mathbb{R} \to \mathbb{R}$ solves $\phi^2(x) = h(\phi(f(x))) + g(x)$
(`\eqref{o4}`) if and only if it solves
$\phi(x) = h^{-1}(\phi^2(f^{-1}(x)) - g(f^{-1}(x)))$ (`\eqref{11}`). -/
theorem eq_iter_iff_eq_symm_comp {h f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) (hf : ContDiff ℝ n f) {m α : ℝ}
    (hm_pos : 0 < m) (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|)
    (hα_pos : 0 < α) (hα : ∀ x : ℝ, α ≤ |iteratedDeriv 1 f x|)
    (g φ : ℝ → ℝ) :
    (∀ x : ℝ, φ (φ x) = h (φ (f x)) + g x) ↔
      (∀ x : ℝ, φ x =
        (globalDiffeoOfDerivBound hn hh hm_pos hm).symm
          (φ (φ ((globalDiffeoOfDerivBound hn hf hα_pos hα).symm x)) -
            g ((globalDiffeoOfDerivBound hn hf hα_pos hα).symm x))) := by
  set eh := globalDiffeoOfDerivBound hn hh hm_pos hm
  set ef := globalDiffeoOfDerivBound hn hf hα_pos hα
  constructor
  · intro hsol x
    have hx := hsol (ef.symm x)
    have hfx : f (ef.symm x) = x := ef.apply_symm_apply x
    rw [hfx] at hx
    have hsub : h (φ x) = φ (φ (ef.symm x)) - g (ef.symm x) := by linarith
    calc
      φ x = eh.symm (eh (φ x)) := (eh.symm_apply_apply (φ x)).symm
      _ = eh.symm (h (φ x)) := rfl
      _ = eh.symm (φ (φ (ef.symm x)) - g (ef.symm x)) := by rw [hsub]
  · intro hfix x
    have hfx := hfix (f x)
    have hefx : ef.symm (f x) = x := ef.symm_apply_apply x
    rw [hefx] at hfx
    have happ : h (φ (f x)) = φ (φ x) - g x := by
      calc
        h (φ (f x)) = eh (φ (f x)) := rfl
        _ = eh (eh.symm (φ (φ x) - g x)) := by rw [hfx]
        _ = φ (φ x) - g x := eh.apply_symm_apply (φ (φ x) - g x)
    linarith

/-! ### 2. Parameter Selection (`\eqref{3}`, `\eqref{44}`, `\eqref{55}`, `\eqref{8}`) -/

/-- Any real number $x$ lying between the quadratic roots
$\frac{B - \sqrt{D}}{2} \le x \le \frac{B + \sqrt{D}}{2}$ where $D = B^2 - 4C \ge 0$ satisfies
$x^2 - Bx + C \le 0$. -/
lemma sq_sub_mul_add_le_zero_of_mem_roots {B C D x : ℝ} (hD_nonneg : 0 ≤ D)
    (hD : D = B ^ 2 - 4 * C)
    (hlo : (B - Real.sqrt D) / 2 ≤ x) (hhi : x ≤ (B + Real.sqrt D) / 2) :
    x ^ 2 - B * x + C ≤ 0 := by
  have h1 : -(Real.sqrt D) ≤ 2 * x - B := by linarith
  have h2 : 2 * x - B ≤ Real.sqrt D := by linarith
  have hsq : (2 * x - B) ^ 2 ≤ (Real.sqrt D) ^ 2 := by nlinarith
  rw [Real.sq_sqrt hD_nonneg, hD] at hsq
  linarith

/-- Whenever $m > 1$, $\alpha > 0$, and $n \ge 2$, there exists a threshold $\beta_0 > 0$ such that
for every $0 < \beta < \beta_0$, there exist $L > 0$ and $\rho_1 > 0$ satisfying `\eqref{3}`,
`\eqref{44}`, and `\eqref{55}` simultaneously. -/
theorem exists_small_beta_params {n : ℕ} (hn : 2 ≤ n) {m α : ℝ}
    (hm : 1 < m) (hα : 0 < α) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∃ L ρ₁ : ℝ, 0 < L ∧ 0 < ρ₁ ∧
        (m * α - Real.sqrt (m ^ 2 * α ^ 2 - 4 * β)) / 2 ≤ L ∧
        L ≤ (m * α + Real.sqrt (m ^ 2 * α ^ 2 - 4 * β)) / 2 ∧
        L < m - 1 ∧
        (m * α - Real.sqrt (m ^ 2 * α ^ 2 - 4 * β)) / 2 ≤ ρ₁ ∧
        ρ₁ ≤ (m * α + Real.sqrt (m ^ 2 * α ^ 2 - 4 * β)) / 2 ∧
        ρ₁ < m * α / 2 ∧
        ∀ k ∈ Finset.Icc 1 n, ρ₁ ^ k + ρ₁ < m * α ^ k := by
  have _ := hn
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hma_pos : 0 < m * α := mul_pos hm_pos hα
  let amin : ℝ := min 1 α
  have hamin_pos : 0 < amin := lt_min zero_lt_one hα
  have hamin_le_one : amin ≤ 1 := min_le_left 1 α
  have hamin_le_a : amin ≤ α := min_le_right 1 α
  let β₁ : ℝ := m ^ 2 * α ^ 2 / 4
  let β₂ : ℝ := m * α * (m - 1) / 2
  let β₃ : ℝ := m * α / 2
  let β₄ : ℝ := m ^ 2 * α * amin ^ n / 4
  let β₀ : ℝ := min (min β₁ β₂) (min β₃ β₄)
  have hβ₁ : 0 < β₁ := by dsimp [β₁]; positivity
  have hm1_pos : 0 < m - 1 := by linarith
  have hβ₂ : 0 < β₂ := by dsimp [β₂]; positivity
  have hβ₃ : 0 < β₃ := by dsimp [β₃]; positivity
  have hβ₄ : 0 < β₄ := by dsimp [β₄]; positivity
  refine ⟨β₀, lt_min (lt_min hβ₁ hβ₂) (lt_min hβ₃ hβ₄), fun β hβ_pos hβ_lt ↦ ?_⟩
  have hβ_lt₁ : β < β₁ := lt_of_lt_of_le hβ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hβ_lt₂ : β < β₂ := lt_of_lt_of_le hβ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hβ_lt₃ : β < β₃ := lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt₄ : β < β₄ := lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_right _ _))
  let D : ℝ := m ^ 2 * α ^ 2 - 4 * β
  have hD_pos : 0 < D := by dsimp [D, β₁] at *; linarith
  let s : ℝ := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hs_lt : s < m * α := by
    have hsq_lt : s ^ 2 < (m * α) ^ 2 := by dsimp [D] at hs_sq; linarith
    nlinarith
  have hs_ge : m * α - 4 * β / (m * α) ≤ s := by
    by_cases hneg : m * α - 4 * β / (m * α) ≤ 0
    · exact hneg.trans hs_pos.le
    · push Not at hneg
      have hdiff : (m * α - 4 * β / (m * α)) ^ 2 ≤ s ^ 2 := by
        have hdiv : (4 * β / (m * α)) * (m * α) = 4 * β := div_mul_cancel₀ _ hma_pos.ne'
        have hsq_id : (m * α - 4 * β / (m * α)) ^ 2 =
            (m * α) ^ 2 - 8 * β + (4 * β / (m * α)) ^ 2 := by
          calc
            (m * α - 4 * β / (m * α)) ^ 2 =
                (m * α) ^ 2 - 2 * (4 * β / (m * α) * (m * α)) + (4 * β / (m * α)) ^ 2 := by ring
            _ = (m * α) ^ 2 - 8 * β + (4 * β / (m * α)) ^ 2 := by rw [hdiv]; ring
        have hratio : 4 * β / (m * α) < m * α := by
          rw [div_lt_iff₀ hma_pos]
          dsimp [β₁] at hβ_lt₁
          nlinarith
        have hterm_le : (4 * β / (m * α)) ^ 2 ≤ 4 * β := by
          have hpos_q : 0 < 4 * β / (m * α) := div_pos (by linarith) hma_pos
          calc
            (4 * β / (m * α)) ^ 2 = (4 * β / (m * α)) * (4 * β / (m * α)) := sq _
            _ ≤ (m * α) * (4 * β / (m * α)) := mul_le_mul_of_nonneg_right hratio.le hpos_q.le
            _ = 4 * β := mul_div_cancel₀ _ hma_pos.ne'
        dsimp [D] at hs_sq
        linarith
      nlinarith
  let r : ℝ := (m * α - s) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_le_plus : r ≤ (m * α + s) / 2 := by dsimp [r]; linarith
  have hr_lt_half : r < m * α / 2 := by dsimp [r]; linarith
  have hr_le_div : r ≤ 2 * β / (m * α) := by
    dsimp [r]
    have : 4 * β / (m * α) = 2 * (2 * β / (m * α)) := by ring
    linarith
  have hr_lt_m1 : r < m - 1 := by
    have hdiv_lt : 2 * β / (m * α) < m - 1 := by
      rw [div_lt_iff₀ hma_pos]
      dsimp [β₂] at hβ_lt₂
      linarith
    exact hr_le_div.trans_lt hdiv_lt
  have hr_le_one : r ≤ 1 := by
    have hdiv_le : 2 * β / (m * α) ≤ 1 := by
      rw [div_le_iff₀ hma_pos]
      dsimp [β₃] at hβ_lt₃
      linarith
    exact hr_le_div.trans hdiv_le
  refine ⟨r, r, hr_pos, hr_pos, le_rfl, hr_le_plus, hr_lt_m1, le_rfl, hr_le_plus, hr_lt_half, ?_⟩
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hrk_le : r ^ k ≤ r := pow_le_of_le_one hr_pos.le hr_le_one (by omega)
  have hak_ge : amin ^ n ≤ α ^ k := by
    calc
      amin ^ n ≤ amin ^ k := pow_le_pow_of_le_one hamin_pos.le hamin_le_one hkn
      _ ≤ α ^ k := pow_le_pow_left₀ hamin_pos.le hamin_le_a k
  have h2r_lt : 2 * r < m * amin ^ n := by
    have hdiv_lt : 4 * β / (m * α) < m * amin ^ n := by
      rw [div_lt_iff₀ hma_pos]
      dsimp [β₄] at hβ_lt₄
      nlinarith
    dsimp [r]
    linarith
  have hma_pow : m * amin ^ n ≤ m * α ^ k := mul_le_mul_of_nonneg_left hak_ge hm_pos.le
  linarith

/-- Given $m > 0$, $\alpha > 0$, $0 \le \rho_1$ with $\rho_1^k + \rho_1 < m\alpha^k$, and
$\lambda_k \ge 0$, there exists $\rho_k > 0$ satisfying condition `\eqref{8}`, i.e.
$\frac{\rho_k \rho_1^k + \rho_k \rho_1}{m\alpha^k} + \lambda_k \le \rho_k$. -/
theorem exists_rho_k_of_bound {k : ℕ} {m α ρ₁ lam_k : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hρ₁ : ρ₁ ^ k + ρ₁ < m * α ^ k) (_hlam : 0 ≤ lam_k) :
    ∃ ρk : ℝ, 0 < ρk ∧ (ρk * ρ₁ ^ k + ρk * ρ₁) / (m * α ^ k) + lam_k ≤ ρk := by
  have hma_pos : 0 < m * α ^ k := mul_pos hm_pos (pow_pos hα_pos k)
  have hden_pos : 0 < m * α ^ k - ρ₁ ^ k - ρ₁ := by linarith
  let ρk : ℝ := max 1 (m * α ^ k * lam_k / (m * α ^ k - ρ₁ ^ k - ρ₁))
  refine ⟨ρk, zero_lt_one.trans_le (le_max_left 1 _), ?_⟩
  have hge : m * α ^ k * lam_k / (m * α ^ k - ρ₁ ^ k - ρ₁) ≤ ρk := le_max_right 1 _
  rw [div_le_iff₀ hden_pos] at hge
  rw [div_add' _ _ _ hma_pos.ne', div_le_iff₀ hma_pos]
  nlinarith

/-! ### 3. Base Contraction Operator $\Lambda$ (`\eqref{qq}`) and Assertion `(A1)` -/

/-- The base operator $\Lambda : C_b^{0,1}(\mathbb{R}; L) \to C_b^{0,1}(\mathbb{R}; L)$ defined by
$\Lambda(\phi) := h^{-1} \circ (\phi^2 - g) \circ f^{-1}$ (`\eqref{qq}`). -/
def lambdaOp {n : ℕ} (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (φ : LipBcf L) : LipBcf L :=
  have hcont : Continuous (fun x : ℝ ↦ eh.symm (φ (φ (ef.symm x)) - g (ef.symm x))) :=
    eh.symm.continuous.comp
      ((φ.1.continuous.comp (φ.1.continuous.comp ef.symm.continuous)).sub
        (g.continuous.comp ef.symm.continuous))
  have hbound : ∀ x : ℝ,
      |eh.symm (φ (φ (ef.symm x)) - g (ef.symm x))| ≤ |eh.symm 0| + m⁻¹ * (‖φ.1‖ + ‖g‖) := by
    intro x
    set y : ℝ := φ (φ (ef.symm x)) - g (ef.symm x)
    have hlip_y : |eh.symm y - eh.symm 0| ≤ m⁻¹ * |y| := by
      have h1 := heh_lip.dist_le_mul y 0
      simpa [Real.dist_eq, Real.coe_toNNReal m⁻¹ (inv_nonneg.2 hm_pos.le)] using h1
    have hy_le : |y| ≤ ‖φ.1‖ + ‖g‖ := by
      have h1 : |φ (φ (ef.symm x))| ≤ ‖φ.1‖ := by
        simpa [Real.norm_eq_abs] using φ.1.norm_coe_le_norm (φ (ef.symm x))
      have h2 : |g (ef.symm x)| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (ef.symm x)
      calc
        |y| ≤ |φ (φ (ef.symm x))| + |g (ef.symm x)| := abs_sub _ _
        _ ≤ ‖φ.1‖ + ‖g‖ := add_le_add h1 h2
    have htri : |eh.symm y| ≤ |eh.symm y - eh.symm 0| + |eh.symm 0| := by
      simpa using abs_add_le (eh.symm y - eh.symm 0) (eh.symm 0)
    have hmul : m⁻¹ * |y| ≤ m⁻¹ * (‖φ.1‖ + ‖g‖) :=
      mul_le_mul_of_nonneg_left hy_le (inv_nonneg.2 hm_pos.le)
    linarith
  let bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ eh.symm (φ (φ (ef.symm x)) - g (ef.symm x)))
    hcont (|eh.symm 0| + m⁻¹ * (‖φ.1‖ + ‖g‖))
    (fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
  ⟨bcf, by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL_nonneg]
    change |eh.symm (φ (φ (ef.symm x₁)) - g (ef.symm x₁)) -
      eh.symm (φ (φ (ef.symm x₂)) - g (ef.symm x₂))| ≤ L * |x₁ - x₂|
    have h1 : |eh.symm (φ (φ (ef.symm x₁)) - g (ef.symm x₁)) -
        eh.symm (φ (φ (ef.symm x₂)) - g (ef.symm x₂))| ≤
        m⁻¹ * |(φ (φ (ef.symm x₁)) - g (ef.symm x₁)) - (φ (φ (ef.symm x₂)) - g (ef.symm x₂))| := by
      have h := heh_lip.dist_le_mul (φ (φ (ef.symm x₁)) - g (ef.symm x₁))
        (φ (φ (ef.symm x₂)) - g (ef.symm x₂))
      simpa only [Real.dist_eq, Real.coe_toNNReal m⁻¹ (inv_nonneg.2 hm_pos.le)] using h
    have h2 : |(φ (φ (ef.symm x₁)) - g (ef.symm x₁)) - (φ (φ (ef.symm x₂)) - g (ef.symm x₂))| ≤
        |φ (φ (ef.symm x₁)) - φ (φ (ef.symm x₂))| + |g (ef.symm x₁) - g (ef.symm x₂)| := by
      have hrew : (φ (φ (ef.symm x₁)) - g (ef.symm x₁)) - (φ (φ (ef.symm x₂)) - g (ef.symm x₂)) =
          (φ (φ (ef.symm x₁)) - φ (φ (ef.symm x₂))) - (g (ef.symm x₁) - g (ef.symm x₂)) := by ring
      rw [hrew]
      exact abs_sub _ _
    have hef_x : |ef.symm x₁ - ef.symm x₂| ≤ α⁻¹ * |x₁ - x₂| := by
      have h := hef_lip.dist_le_mul x₁ x₂
      simpa only [Real.dist_eq, Real.coe_toNNReal α⁻¹ (inv_nonneg.2 hα_pos.le)] using h
    have hφ_x : |φ (φ (ef.symm x₁)) - φ (φ (ef.symm x₂))| ≤ L ^ 2 * α⁻¹ * |x₁ - x₂| := by
      calc
        |φ (φ (ef.symm x₁)) - φ (φ (ef.symm x₂))|
          ≤ L * |φ (ef.symm x₁) - φ (ef.symm x₂)| := φ.abs_sub_apply_le hL_nonneg _ _
        _ ≤ L * (L * |ef.symm x₁ - ef.symm x₂|) :=
            mul_le_mul_of_nonneg_left (φ.abs_sub_apply_le hL_nonneg _ _) hL_nonneg
        _ ≤ L * (L * (α⁻¹ * |x₁ - x₂|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hef_x hL_nonneg) hL_nonneg
        _ = L ^ 2 * α⁻¹ * |x₁ - x₂| := by ring
    have hg_x : |g (ef.symm x₁) - g (ef.symm x₂)| ≤ β * α⁻¹ * |x₁ - x₂| := by
      have hg1 : |g (ef.symm x₁) - g (ef.symm x₂)| ≤ β * |ef.symm x₁ - ef.symm x₂| := by
        have h := hg_lip.dist_le_mul (ef.symm x₁) (ef.symm x₂)
        simpa only [Real.dist_eq, Real.coe_toNNReal β hβ_nonneg] using h
      calc
        |g (ef.symm x₁) - g (ef.symm x₂)| ≤ β * |ef.symm x₁ - ef.symm x₂| := hg1
        _ ≤ β * (α⁻¹ * |x₁ - x₂|) := mul_le_mul_of_nonneg_left hef_x hβ_nonneg
        _ = β * α⁻¹ * |x₁ - x₂| := by ring
    have hcoeff : m⁻¹ * (L ^ 2 * α⁻¹ + β * α⁻¹) ≤ L := by
      have hma_pos : 0 < m * α := mul_pos hm_pos hα_pos
      have hdiv : m⁻¹ * (L ^ 2 * α⁻¹ + β * α⁻¹) = (L ^ 2 + β) / (m * α) := by
        field_simp
      rw [hdiv, div_le_iff₀ hma_pos]
      linarith
    calc
      |eh.symm (φ (φ (ef.symm x₁)) - g (ef.symm x₁)) -
          eh.symm (φ (φ (ef.symm x₂)) - g (ef.symm x₂))|
        ≤ m⁻¹ * |(φ (φ (ef.symm x₁)) - g (ef.symm x₁)) -
            (φ (φ (ef.symm x₂)) - g (ef.symm x₂))| := h1
      _ ≤ m⁻¹ * (L ^ 2 * α⁻¹ * |x₁ - x₂| + β * α⁻¹ * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left (h2.trans (add_le_add hφ_x hg_x)) (inv_nonneg.2 hm_pos.le)
      _ = (m⁻¹ * (L ^ 2 * α⁻¹ + β * α⁻¹)) * |x₁ - x₂| := by ring
      _ ≤ L * |x₁ - x₂| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)⟩

/-- Pointwise evaluation of `lambdaOp`. -/
@[simp, grind =] lemma lambdaOp_apply {n : ℕ} (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (φ : LipBcf L) (x : ℝ) :
    lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad φ x =
      eh.symm (φ (φ (ef.symm x)) - g (ef.symm x)) :=
  rfl

/-- Assertion `(A1)`: $\Lambda$ is a contraction on $C_b^{0,1}(\mathbb{R}; L)$ with contraction
factor $\frac{L + 1}{m} < 1$. -/
theorem contractingWith_lambdaOp {n : ℕ} (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L : ℝ}
    (hm : 1 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hL_lt : L < m - 1) :
    ContractingWith (Real.toNNReal ((L + 1) / m))
      (lambdaOp eh ef g (zero_lt_one.trans hm) hα_pos hβ_nonneg heh_lip hef_lip hg_lip
        hL_nonneg hL_quad) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hc_nonneg : 0 ≤ (L + 1) / m := div_nonneg (by linarith) hm_pos.le
  have hc_lt : Real.toNNReal ((L + 1) / m) < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hc_nonneg, NNReal.coe_one, div_lt_one hm_pos]
    linarith
  refine ⟨hc_lt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro φ₁ φ₂
  rw [LipBcf.dist_eq, LipBcf.dist_eq, Real.coe_toNNReal _ hc_nonneg]
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg hc_nonneg (norm_nonneg _))).2 fun x ↦ ?_
  rw [Real.norm_eq_abs]
  simp only [FunLike.coe_sub, Pi.sub_apply, lambdaOp_apply]
  have h1 : |eh.symm (φ₁ (φ₁ (ef.symm x)) - g (ef.symm x)) -
      eh.symm (φ₂ (φ₂ (ef.symm x)) - g (ef.symm x))| ≤
      m⁻¹ * |φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))| := by
    have h := heh_lip.dist_le_mul (φ₁ (φ₁ (ef.symm x)) - g (ef.symm x))
      (φ₂ (φ₂ (ef.symm x)) - g (ef.symm x))
    have hrew : (φ₁ (φ₁ (ef.symm x)) - g (ef.symm x)) - (φ₂ (φ₂ (ef.symm x)) - g (ef.symm x)) =
        φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x)) := by ring
    simpa [Real.dist_eq, Real.coe_toNNReal m⁻¹ (inv_nonneg.2 hm_pos.le), hrew] using h
  have hrew2 : φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x)) =
      (φ₁ (φ₁ (ef.symm x)) - φ₁ (φ₂ (ef.symm x))) +
        (φ₁ (φ₂ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))) := by ring
  have hdiff1 : |φ₁ (ef.symm x) - φ₂ (ef.symm x)| ≤ ‖φ₁.1 - φ₂.1‖ := by
    simpa [Real.norm_eq_abs] using (φ₁.1 - φ₂.1).norm_coe_le_norm (ef.symm x)
  have hdiff2 : |φ₁ (φ₂ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))| ≤ ‖φ₁.1 - φ₂.1‖ := by
    simpa [Real.norm_eq_abs] using (φ₁.1 - φ₂.1).norm_coe_le_norm (φ₂ (ef.symm x))
  have h2 : |φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))| ≤ (L + 1) * ‖φ₁.1 - φ₂.1‖ := by
    calc
      |φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))|
        ≤ |φ₁ (φ₁ (ef.symm x)) - φ₁ (φ₂ (ef.symm x))| +
            |φ₁ (φ₂ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))| := by rw [hrew2]; exact abs_add_le _ _
      _ ≤ L * |φ₁ (ef.symm x) - φ₂ (ef.symm x)| + ‖φ₁.1 - φ₂.1‖ :=
          add_le_add (φ₁.abs_sub_apply_le hL_nonneg _ _) hdiff2
      _ ≤ L * ‖φ₁.1 - φ₂.1‖ + ‖φ₁.1 - φ₂.1‖ := by gcongr
      _ = (L + 1) * ‖φ₁.1 - φ₂.1‖ := by ring
  calc
    |eh.symm (φ₁ (φ₁ (ef.symm x)) - g (ef.symm x)) -
        eh.symm (φ₂ (φ₂ (ef.symm x)) - g (ef.symm x))|
      ≤ m⁻¹ * |φ₁ (φ₁ (ef.symm x)) - φ₂ (φ₂ (ef.symm x))| := h1
    _ ≤ m⁻¹ * ((L + 1) * ‖φ₁.1 - φ₂.1‖) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hm_pos.le)
    _ = (L + 1) / m * ‖φ₁.1 - φ₂.1‖ := by ring

/-- A fixed point of `lambdaOp` in $C_b^{0,1}(\mathbb{R}; L)$ solves the functional equation
$\phi(\phi(x)) = h(\phi(f(x))) + g(x)$ everywhere on $\mathbb{R}$. -/
theorem isFixedPt_lambdaOp_iff {n : ℕ} (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) {m α β L : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (φ : LipBcf L) :
    Function.IsFixedPt
        (lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad) φ ↔
      ∀ x : ℝ, φ (φ x) = eh (φ (ef x)) + g x := by
  constructor
  · intro hfix x
    have hx : lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip
        hL_nonneg hL_quad φ (ef x) = φ (ef x) :=
      congrFun (congrArg DFunLike.coe (congrArg Subtype.val hfix)) (ef x)
    rw [lambdaOp_apply, ef.symm_apply_apply] at hx
    have happ : eh (φ (ef x)) = φ (φ x) - g x := by
      calc
        eh (φ (ef x)) = eh (eh.symm (φ (φ x) - g x)) := by rw [hx]
        _ = φ (φ x) - g x := eh.apply_symm_apply _
    linarith
  · intro hsol
    ext x
    rw [lambdaOp_apply]
    have hx := hsol (ef.symm x)
    rw [ef.apply_symm_apply] at hx
    have hsub : eh (φ x) = φ (φ (ef.symm x)) - g (ef.symm x) := by linarith
    rw [← hsub]
    exact eh.symm_apply_apply (φ x)

/-! ### 4. Inductive Jet Expressions (`JetExpr`) for $H_k$ -/

/-- Inductive syntax tree representing algebraic-composition operators in
$(\phi, \phi_1, \dots, \phi_k) \in C_b^{0,1}(\mathbb{R}; L) \times \prod_{i=0}^{k-1}
C_{b,\rho_i}^0(\mathbb{R})$ built from fixed $C_b^0(\mathbb{R})$ functions,
$\mathcal{F}_j(\phi) = (h^{-1})^{(j)} \circ (\phi^2 - g) \circ f^{-1}$,
$\mathcal{G}(\phi_i, \phi) = \phi_i \circ \phi \circ f^{-1}$,
$\mathcal{B}(\phi_i) = \phi_i \circ f^{-1}$, $\oplus$, $\bullet$, and $\odot$. -/
inductive JetExpr (k : ℕ) : Type
  | const : (ℝ →ᵇ ℝ) → JetExpr k
  | fTerm : ℕ → JetExpr k
  | gTerm : Fin k → JetExpr k
  | bTerm : Fin k → JetExpr k
  | add : JetExpr k → JetExpr k → JetExpr k
  | smul : (ℝ →ᵇ ℝ) → JetExpr k → JetExpr k
  | mul : JetExpr k → JetExpr k → JetExpr k

/-- Finite list sum of `JetExpr k` under `JetExpr.add`. -/
def jetExprListSum {k : ℕ} : List (JetExpr k) → JetExpr k
  | [] => JetExpr.const 0
  | e :: es => JetExpr.add e (jetExprListSum es)

/-- Finite sum of `JetExpr k` over a `Finset`. -/
def jetExprSum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → JetExpr k) : JetExpr k := by
  classical
  exact jetExprListSum (s.toList.map f)

/-- Natural-number power of a `JetExpr k` under pointwise multiplication $\odot$. -/
def jetExprPow {k : ℕ} (e : JetExpr k) : ℕ → JetExpr k
  | 0 => JetExpr.const 1
  | d + 1 => JetExpr.mul (jetExprPow e d) e

/-- Finite list product of `JetExpr k` under `JetExpr.mul`. -/
def jetExprListProd {k : ℕ} : List (JetExpr k) → JetExpr k
  | [] => JetExpr.const 1
  | e :: es => JetExpr.mul e (jetExprListProd es)

/-- Finite product of `JetExpr k` over a `Finset`. -/
def jetExprProd {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → JetExpr k) : JetExpr k := by
  classical
  exact jetExprListProd (s.toList.map f)

/-- Evaluate a `JetExpr k` on $(\phi, \phi_1, \dots, \phi_k)$ in $C_b^0(\mathbb{R})$. -/
def evalJetExpr {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) :
    JetExpr k → LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) → (ℝ →ᵇ ℝ)
  | .const G, _ => G
  | .fTerm j, p => fOp (hInvDeriv j) g f_inv hf_cont p.1
  | .gTerm i, p => (gOp (hρ i) f_inv hf_cont (p.2 i, p.1)).1
  | .bTerm i, p => (bOp (hρ i) f_inv hf_cont (p.2 i)).1
  | .add e₁ e₂, p =>
      opAdd (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₁)
        (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₂) p
  | .smul G e, p =>
      opScalarMul G (evalJetExpr hρ hInvDeriv g f_inv hf_cont e) p
  | .mul e₁ e₂, p =>
      opMul (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₁)
        (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₂) p

@[simp] lemma evalJetExpr_const {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (G : ℝ →ᵇ ℝ) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.const G) p = G := rfl

@[simp] lemma evalJetExpr_fTerm {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (j : ℕ) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.fTerm j) p =
      fOp (hInvDeriv j) g f_inv hf_cont p.1 := rfl

@[simp] lemma evalJetExpr_gTerm {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (i : Fin k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.gTerm i) p =
      (gOp (hρ i) f_inv hf_cont (p.2 i, p.1)).1 := rfl

@[simp] lemma evalJetExpr_bTerm {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (i : Fin k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.bTerm i) p =
      (bOp (hρ i) f_inv hf_cont (p.2 i)).1 := rfl

@[simp] lemma evalJetExpr_add {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (e₁ e₂ : JetExpr k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.add e₁ e₂) p =
      opAdd (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₁)
        (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₂) p := rfl

@[simp] lemma evalJetExpr_smul {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (G : ℝ →ᵇ ℝ) (e : JetExpr k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.smul G e) p =
      opScalarMul G (evalJetExpr hρ hInvDeriv g f_inv hf_cont e) p := rfl

@[simp] lemma evalJetExpr_mul {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (e₁ e₂ : JetExpr k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (.mul e₁ e₂) p =
      opMul (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₁)
        (evalJetExpr hρ hInvDeriv g f_inv hf_cont e₂) p := rfl

private lemma evalJetExpr_jetExprListSum {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) (l : List (JetExpr k))
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (jetExprListSum l) p =
      (l.map fun e ↦ evalJetExpr hρ hInvDeriv g f_inv hf_cont e p).sum := by
  induction l with
  | nil => simp [jetExprListSum]
  | cons e es ih => simp [jetExprListSum, ih]

@[simp] lemma evalJetExpr_jetExprSum {ι : Type*} {k : ℕ} {L : ℝ}
    {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (s : Finset ι) (f : ι → JetExpr k)
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (jetExprSum s f) p =
      ∑ x ∈ s, evalJetExpr hρ hInvDeriv g f_inv hf_cont (f x) p := by
  classical
  rw [jetExprSum, evalJetExpr_jetExprListSum, List.map_map]
  exact Finset.sum_map_toList s (fun x ↦ evalJetExpr hρ hInvDeriv g f_inv hf_cont (f x) p)

@[simp] lemma evalJetExpr_jetExprPow {k : ℕ} {L : ℝ}
    {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (e : JetExpr k) (d : ℕ)
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (jetExprPow e d) p =
      (evalJetExpr hρ hInvDeriv g f_inv hf_cont e p) ^ d := by
  induction d with
  | zero => simp [jetExprPow]
  | succ d ih => simp [jetExprPow, pow_succ, ih]

private lemma evalJetExpr_jetExprListProd {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) (l : List (JetExpr k))
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (jetExprListProd l) p =
      (l.map fun e ↦ evalJetExpr hρ hInvDeriv g f_inv hf_cont e p).prod := by
  induction l with
  | nil => simp [jetExprListProd]
  | cons e es ih => simp [jetExprListProd, ih]

@[simp] lemma evalJetExpr_jetExprProd {ι : Type*} {k : ℕ} {L : ℝ}
    {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (s : Finset ι) (f : ι → JetExpr k)
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (jetExprProd s f) p =
      ∏ x ∈ s, evalJetExpr hρ hInvDeriv g f_inv hf_cont (f x) p := by
  classical
  rw [jetExprProd, evalJetExpr_jetExprListProd, List.map_map]
  exact Finset.prod_map_toList s (fun x ↦ evalJetExpr hρ hInvDeriv g f_inv hf_cont (f x) p)

private lemma bcf_norm_mul_le (f₁ f₂ : ℝ →ᵇ ℝ) : ‖f₁ * f₂‖ ≤ ‖f₁‖ * ‖f₂‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f₁) (norm_nonneg f₂))).2
    fun x ↦ ?_
  have h1 : |f₁ x| ≤ ‖f₁‖ := by simpa [Real.norm_eq_abs] using f₁.norm_coe_le_norm x
  have h2 : |f₂ x| ≤ ‖f₂‖ := by simpa [Real.norm_eq_abs] using f₂.norm_coe_le_norm x
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg f₁)

/-- Explicit nonnegative uniform supremum bound $\lambda(e)$ for any `e : JetExpr k`. -/
def jetExprBound {k : ℕ} (ρ : Fin k → ℝ) (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) : JetExpr k → ℝ
  | .const G => ‖G‖
  | .fTerm j => ‖hInvDeriv j‖
  | .gTerm i => ρ i
  | .bTerm i => ρ i
  | .add e₁ e₂ => jetExprBound ρ hInvDeriv e₁ + jetExprBound ρ hInvDeriv e₂
  | .smul G e => ‖G‖ * jetExprBound ρ hInvDeriv e
  | .mul e₁ e₂ => jetExprBound ρ hInvDeriv e₁ * jetExprBound ρ hInvDeriv e₂

/-- `jetExprBound` is always nonnegative when all `ρ i ≥ 0`. -/
lemma jetExprBound_nonneg {k : ℕ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (e : JetExpr k) :
    0 ≤ jetExprBound ρ hInvDeriv e := by
  induction e with
  | const G => exact norm_nonneg G
  | fTerm j => exact norm_nonneg (hInvDeriv j)
  | gTerm i => exact hρ i
  | bTerm i => exact hρ i
  | add e₁ e₂ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | smul G e ih => exact mul_nonneg (norm_nonneg G) ih
  | mul e₁ e₂ ih₁ ih₂ => exact mul_nonneg ih₁ ih₂

/-- Uniform supremum norm bound `‖evalJetExpr ... e p‖ ≤ jetExprBound ... e` across the entire
domain $C_b^{0,1}(\mathbb{R}; L) \times \prod_{i=0}^{k-1} C_{b,\rho_i}^0(\mathbb{R})$. -/
theorem norm_evalJetExpr_le {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (e : JetExpr k) (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    ‖evalJetExpr hρ hInvDeriv g f_inv hf_cont e p‖ ≤ jetExprBound ρ hInvDeriv e := by
  induction e with
  | const G => exact le_rfl
  | fTerm j =>
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
      simpa [evalJetExpr] using (hInvDeriv j).norm_coe_le_norm (p.1 (p.1 (f_inv x)) - g (f_inv x))
  | gTerm i => exact (gOp (hρ i) f_inv hf_cont (p.2 i, p.1)).2
  | bTerm i => exact (bOp (hρ i) f_inv hf_cont (p.2 i)).2
  | add e₁ e₂ ih₁ ih₂ =>
      exact (norm_add_le _ _).trans (add_le_add ih₁ ih₂)
  | smul G e ih =>
      exact (bcf_norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg G))
  | mul e₁ e₂ ih₁ ih₂ =>
      exact (bcf_norm_mul_le _ _).trans
        (mul_le_mul ih₁ ih₂ (norm_nonneg _) (jetExprBound_nonneg hρ hInvDeriv e₁))

/-- Joint continuity of `evalJetExpr ... e` on
$C_b^{0,1}(\mathbb{R}; L) \times \prod_{i=0}^{k-1} C_{b,\rho_i}^0(\mathbb{R})$, proved by
structural induction via Lemmas 3 and 4 (`\label{lm-operation}` and `\label{coninuous of fg}`). -/
theorem continuous_evalJetExpr {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (e : JetExpr k) :
    Continuous (evalJetExpr (L := L) hρ hInvDeriv g f_inv hf_cont e) := by
  induction e with
  | const G => exact continuous_const
  | fTerm j => exact (continuous_fOp (hInvDeriv j) g f_inv hf_cont).comp continuous_fst
  | gTerm i =>
      have harg : Continuous (fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
          (p.2 i, p.1)) :=
        ((continuous_apply i).comp continuous_snd).prodMk continuous_fst
      exact continuous_subtype_val.comp ((continuous_gOp (hρ i) f_inv hf_cont).comp harg)
  | bTerm i =>
      have harg : Continuous (fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
          p.2 i) := (continuous_apply i).comp continuous_snd
      exact continuous_subtype_val.comp ((continuous_bOp (hρ i) f_inv hf_cont).comp harg)
  | add e₁ e₂ ih₁ ih₂ => exact continuous_opAdd ih₁ ih₂
  | smul G e ih => exact continuous_opScalarMul G ih
  | mul e₁ e₂ ih₁ ih₂ => exact continuous_opMul ih₁ ih₂

/-! ### 5. Exact Faà di Bruno Construction of $H_k$ and $\Psi_k$ -/

/-- For $2 \le m$, any partition multiplicity tuple $\ell \in \mathrm{Part}(m)$ with $\ell_1 \ne m$
and $\ell_m = 0$ satisfies $1 \le \mathrm{ord}(\ell) \le m - 1$. -/
lemma faaDiBrunoOrder_bounds_of_ne_principal {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Fin (m + 1) → ℕ} (hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions m)
    (hl1 : ℓ ⟨1, by omega⟩ ≠ m) :
    1 ≤ Analysis.faaDiBrunoOrder m ℓ ∧ Analysis.faaDiBrunoOrder m ℓ ≤ m - 1 := by
  obtain ⟨h0, hsum⟩ := Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ
  have hge1 : 1 ≤ Analysis.faaDiBrunoOrder m ℓ := by
    by_contra hlt
    push Not at hlt
    have hord0 : Analysis.faaDiBrunoOrder m ℓ = 0 := Nat.lt_one_iff.mp hlt
    have hall0 : ∀ y ∈ (Finset.Icc 1 m).attach,
        ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
      Finset.sum_eq_zero_iff.mp hord0
    have hzero : ∑ y ∈ (Finset.Icc 1 m).attach,
        y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
    omega
  refine ⟨hge1, ?_⟩
  by_contra hgt
  push Not at hgt
  have hord_le : Analysis.faaDiBrunoOrder m ℓ ≤ m := by
    rw [Analysis.faaDiBrunoOrder_def]
    calc ∑ y ∈ (Finset.Icc 1 m).attach,
          ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
        ≤ ∑ y ∈ (Finset.Icc 1 m).attach,
            y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hy1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
          exact Nat.le_mul_of_pos_left _ (by omega)
      _ = m := hsum
  have hord_eq : Analysis.faaDiBrunoOrder m ℓ = m := by omega
  have hdiff_zero : ∑ y ∈ (Finset.Icc 1 m).attach,
      (y.1 - 1) * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 := by
    have h1 : ∑ y ∈ (Finset.Icc 1 m).attach,
        ((y.1 - 1) * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ +
          ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) = m := by
      convert hsum using 2 with y
      rcases y with ⟨_ | d, hy⟩
      · have hy1 := (Finset.mem_Icc.mp hy).1
        omega
      · simp [Nat.succ_mul]
    rw [Finset.sum_add_distrib] at h1
    change _ + Analysis.faaDiBrunoOrder m ℓ = m at h1
    omega
  have hall_ge2 : ∀ y ∈ (Finset.Icc 1 m).attach, y.1 ≠ 1 →
      ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 := by
    intro y hy hy1
    have h0' := Finset.sum_eq_zero_iff.mp hdiff_zero y hy
    simp only [mul_eq_zero] at h0'
    have hy_ge1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
    exact h0'.resolve_left (by omega)
  have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single ⟨1, h1mem⟩] at hsum
  · simp only [one_mul] at hsum
    exact hl1 hsum
  · intro y _ hy
    have hy1 : y.1 ≠ 1 := fun h ↦ hy (Subtype.ext h)
    rw [hall_ge2 y (Finset.mem_attach _ y) hy1, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_attach _ ⟨1, h1mem⟩) hnot

/-- `JetExpr k` representing $(\phi \circ f^{-1})^{(u)}$ for $1 \le u \le k$. -/
def innerCompExpr (k : ℕ) (fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (u : ℕ) (hu1 : 1 ≤ u) (huk : u ≤ k) :
    JetExpr k :=
  jetExprSum (Analysis.faaDiBrunoPartitions u) fun ℓ ↦
    if hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions u then
      have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder u ℓ := by
        by_contra hlt
        push Not at hlt
        have h0 : Analysis.faaDiBrunoOrder u ℓ = 0 := Nat.lt_one_iff.mp hlt
        have hall0 := Finset.sum_eq_zero_iff.mp h0
        have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
        have hzero : ∑ y ∈ (Finset.Icc 1 u).attach,
            y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
        omega
      have hord_le : Analysis.faaDiBrunoOrder u ℓ ≤ u := by
        have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
        rw [Analysis.faaDiBrunoOrder_def]
        calc ∑ y ∈ (Finset.Icc 1 u).attach,
              ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
            ≤ ∑ y ∈ (Finset.Icc 1 u).attach,
                y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ :=
              Finset.sum_le_sum fun y _ ↦
                Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp y.2).1; omega)
          _ = u := hsum
      let idx : Fin k := ⟨Analysis.faaDiBrunoOrder u ℓ - 1, by omega⟩
      let coeffBcf : ℝ →ᵇ ℝ :=
        (Analysis.faaDiBrunoCoeff u ℓ : ℝ) •
          ∏ y ∈ (Finset.Icc 1 u).attach,
            (fInvDeriv y.1) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)
      JetExpr.smul coeffBcf (JetExpr.bTerm idx)
    else
      JetExpr.const 0

lemma innerCompExpr_def (k : ℕ) (fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (u : ℕ) (hu1 : 1 ≤ u) (huk : u ≤ k) :
    innerCompExpr k fInvDeriv u hu1 huk =
      jetExprSum (Analysis.faaDiBrunoPartitions u) fun ℓ ↦
        if hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions u then
          have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder u ℓ := by
            by_contra hlt
            push Not at hlt
            have h0 : Analysis.faaDiBrunoOrder u ℓ = 0 := Nat.lt_one_iff.mp hlt
            have hall0 := Finset.sum_eq_zero_iff.mp h0
            have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
            have hzero : ∑ y ∈ (Finset.Icc 1 u).attach,
                y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
              Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
            omega
          have hord_le : Analysis.faaDiBrunoOrder u ℓ ≤ u := by
            have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
            rw [Analysis.faaDiBrunoOrder_def]
            calc ∑ y ∈ (Finset.Icc 1 u).attach,
                  ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
                ≤ ∑ y ∈ (Finset.Icc 1 u).attach,
                    y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ :=
                  Finset.sum_le_sum fun y _ ↦
                    Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp y.2).1; omega)
              _ = u := hsum
          JetExpr.smul
            ((Analysis.faaDiBrunoCoeff u ℓ : ℝ) •
              ∏ y ∈ (Finset.Icc 1 u).attach,
                (fInvDeriv y.1) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
            (JetExpr.bTerm ⟨Analysis.faaDiBrunoOrder u ℓ - 1, by omega⟩)
        else
          JetExpr.const 0 := rfl

/-- `JetExpr k` representing $(\phi \circ (\phi \circ f^{-1}))^{(i)}$ for $1 \le i \le k$. -/
def doubleCompExpr (k : ℕ) (fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    JetExpr k :=
  jetExprSum (Analysis.faaDiBrunoPartitions i) fun ℓ ↦
    if hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions i then
      have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder i ℓ := by
        by_contra hlt
        push Not at hlt
        have h0 : Analysis.faaDiBrunoOrder i ℓ = 0 := Nat.lt_one_iff.mp hlt
        have hall0 := Finset.sum_eq_zero_iff.mp h0
        have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
        have hzero : ∑ y ∈ (Finset.Icc 1 i).attach,
            y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
        omega
      have hord_le : Analysis.faaDiBrunoOrder i ℓ ≤ i := by
        have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
        rw [Analysis.faaDiBrunoOrder_def]
        calc ∑ y ∈ (Finset.Icc 1 i).attach,
              ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
            ≤ ∑ y ∈ (Finset.Icc 1 i).attach,
                y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ :=
              Finset.sum_le_sum fun y _ ↦
                Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp y.2).1; omega)
          _ = i := hsum
      let idx : Fin k := ⟨Analysis.faaDiBrunoOrder i ℓ - 1, by omega⟩
      let cBcf : ℝ →ᵇ ℝ := (Analysis.faaDiBrunoCoeff i ℓ : ℝ) • (1 : ℝ →ᵇ ℝ)
      let prodExpr : JetExpr k := jetExprProd (Finset.Icc 1 i).attach fun y ↦
        have hy1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
        have hyk : y.1 ≤ k := (Finset.mem_Icc.mp y.2).2.trans hik
        jetExprPow (innerCompExpr k fInvDeriv y.1 hy1 hyk)
          (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)
      JetExpr.smul cBcf (JetExpr.mul (JetExpr.gTerm idx) prodExpr)
    else
      JetExpr.const 0

lemma doubleCompExpr_def (k : ℕ) (fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    doubleCompExpr k fInvDeriv i hi1 hik =
      jetExprSum (Analysis.faaDiBrunoPartitions i) fun ℓ ↦
        if hℓ : ℓ ∈ Analysis.faaDiBrunoPartitions i then
          have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder i ℓ := by
            by_contra hlt
            push Not at hlt
            have h0 : Analysis.faaDiBrunoOrder i ℓ = 0 := Nat.lt_one_iff.mp hlt
            have hall0 := Finset.sum_eq_zero_iff.mp h0
            have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
            have hzero : ∑ y ∈ (Finset.Icc 1 i).attach,
                y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
              Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
            omega
          have hord_le : Analysis.faaDiBrunoOrder i ℓ ≤ i := by
            have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
            rw [Analysis.faaDiBrunoOrder_def]
            calc ∑ y ∈ (Finset.Icc 1 i).attach,
                  ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
                ≤ ∑ y ∈ (Finset.Icc 1 i).attach,
                    y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ :=
                  Finset.sum_le_sum fun y _ ↦
                    Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp y.2).1; omega)
              _ = i := hsum
          JetExpr.smul ((Analysis.faaDiBrunoCoeff i ℓ : ℝ) • (1 : ℝ →ᵇ ℝ))
            (JetExpr.mul (JetExpr.gTerm ⟨Analysis.faaDiBrunoOrder i ℓ - 1, by omega⟩)
              (jetExprProd (Finset.Icc 1 i).attach fun y ↦
                jetExprPow
                  (innerCompExpr k fInvDeriv y.1 (Finset.mem_Icc.mp y.2).1
                    ((Finset.mem_Icc.mp y.2).2.trans hik))
                  (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)))
        else
          JetExpr.const 0 := rfl

/-- `JetExpr k` representing
$u^{(i)} = (\phi \circ (\phi \circ f^{-1}))^{(i)} - (g \circ f^{-1})^{(i)}$
for $1 \le i \le k$. -/
def uJetExpr (k : ℕ) (fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) : JetExpr k :=
  JetExpr.add (doubleCompExpr k fInvDeriv i hi1 hik) (JetExpr.const (-(gFinvDeriv i)))

@[simp] lemma uJetExpr_def (k : ℕ) (fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    uJetExpr k fInvDeriv gFinvDeriv i hi1 hik =
      JetExpr.add (doubleCompExpr k fInvDeriv i hi1 hik) (JetExpr.const (-(gFinvDeriv i))) := rfl

/-- Explicit `JetExpr k` encoding $H_{k+1}(\phi, \phi_1, \dots, \phi_k)$ for $k + 1 \ge 2$
(i.e. $k \ge 1$), isolating every lower-order Faà di Bruno term of $(\Lambda(\phi))^{(k+1)}$
(`\eqref{H_k}`). -/
def hkExpr (k : ℕ) (hk : 1 ≤ k) (fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) : JetExpr k :=
  let m : ℕ := k + 1
  have hm : 2 ≤ m := by omega
  let idx0 : Fin k := ⟨0, hk⟩
  -- 1. Non-principal inner sum in `(ϕ ∘ f⁻¹)^(k+1)` (`h₁ ≠ k + 1`)
  let innerRem : JetExpr k :=
    jetExprSum ((Analysis.faaDiBrunoPartitions m).filter fun h ↦ h ⟨1, by omega⟩ ≠ m) fun h ↦
      if hh : h ∈ Analysis.faaDiBrunoPartitions m ∧ h ⟨1, by omega⟩ ≠ m then
        have hbnd := faaDiBrunoOrder_bounds_of_ne_principal hm hh.1 hh.2
        let idx : Fin k := ⟨Analysis.faaDiBrunoOrder m h - 1, by omega⟩
        let coeffBcf : ℝ →ᵇ ℝ :=
          (Analysis.faaDiBrunoCoeff m h : ℝ) •
            ∏ y ∈ (Finset.Icc 1 m).attach,
              (fInvDeriv y.1) ^ (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)
        JetExpr.smul coeffBcf (JetExpr.bTerm idx)
      else
        JetExpr.const 0
  -- 2. Non-principal outer sum in `(ϕ ∘ (ϕ ∘ f⁻¹))^(k+1)` (`t_{k+1} = 0` and `t₁ ≠ k + 1`)
  let midRem : JetExpr k :=
    jetExprSum ((Analysis.faaDiBrunoPartitions m).filter fun t ↦
        t ⟨m, Nat.lt_succ_self m⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ m) fun t ↦
      if ht : t ∈ Analysis.faaDiBrunoPartitions m ∧
          t ⟨m, Nat.lt_succ_self m⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ m then
        have hbnd := faaDiBrunoOrder_bounds_of_ne_principal hm ht.1 ht.2.2
        let idx : Fin k := ⟨Analysis.faaDiBrunoOrder m t - 1, by omega⟩
        let cBcf : ℝ →ᵇ ℝ := (Analysis.faaDiBrunoCoeff m t : ℝ) • (1 : ℝ →ᵇ ℝ)
        let prodExpr : JetExpr k := jetExprProd (Finset.Icc 1 k).attach fun y ↦
          have hy1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
          have hyk : y.1 ≤ k := (Finset.mem_Icc.mp y.2).2
          jetExprPow (innerCompExpr k fInvDeriv y.1 hy1 hyk)
            (t ⟨y.1, Nat.lt_succ_of_le (by omega)⟩)
        JetExpr.smul cBcf (JetExpr.mul (JetExpr.gTerm idx) prodExpr)
      else
        JetExpr.const 0
  -- 3. First main block multiplied by `F₁(ϕ) = (h⁻¹)' ∘ (ϕ² - g) ∘ f⁻¹`
  let block1 : JetExpr k :=
    JetExpr.mul (JetExpr.fTerm 1)
      (JetExpr.add
        (JetExpr.add (JetExpr.mul (JetExpr.gTerm idx0) innerRem)
          (JetExpr.const (-(gFinvDeriv m))))
        midRem)
  -- 4. Second main block: outer Faà di Bruno remainder (`ℓ_{k+1} = 0`)
  let block2 : JetExpr k :=
    jetExprSum ((Analysis.faaDiBrunoPartitions m).filter fun ℓ ↦
        ℓ ⟨m, Nat.lt_succ_self m⟩ = 0) fun ℓ ↦
      let cBcf : ℝ →ᵇ ℝ := (Analysis.faaDiBrunoCoeff m ℓ : ℝ) • (1 : ℝ →ᵇ ℝ)
      let prodExpr : JetExpr k := jetExprProd (Finset.Icc 1 k).attach fun y ↦
        have hy1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
        have hyk : y.1 ≤ k := (Finset.mem_Icc.mp y.2).2
        jetExprPow (uJetExpr k fInvDeriv gFinvDeriv y.1 hy1 hyk)
          (ℓ ⟨y.1, Nat.lt_succ_of_le (by omega)⟩)
      JetExpr.smul cBcf (JetExpr.mul (JetExpr.fTerm (Analysis.faaDiBrunoOrder m ℓ)) prodExpr)
  JetExpr.add block1 block2

lemma hkExpr_def (k : ℕ) (hk : 1 ≤ k) (fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) :
    hkExpr k hk fInvDeriv gFinvDeriv =
      JetExpr.add
        (JetExpr.mul (JetExpr.fTerm 1)
          (JetExpr.add
            (JetExpr.add
              (JetExpr.mul (JetExpr.gTerm ⟨0, hk⟩)
                (jetExprSum ((Analysis.faaDiBrunoPartitions (k + 1)).filter fun h ↦
                    h ⟨1, by omega⟩ ≠ k + 1) fun h ↦
                  if hh : h ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧ h ⟨1, by omega⟩ ≠ k + 1 then
                    have hbnd := faaDiBrunoOrder_bounds_of_ne_principal (by omega) hh.1 hh.2
                    JetExpr.smul
                      ((Analysis.faaDiBrunoCoeff (k + 1) h : ℝ) •
                        ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
                          (fInvDeriv y.1) ^ (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
                      (JetExpr.bTerm ⟨Analysis.faaDiBrunoOrder (k + 1) h - 1, by omega⟩)
                  else JetExpr.const 0))
              (JetExpr.const (-(gFinvDeriv (k + 1)))))
            (jetExprSum ((Analysis.faaDiBrunoPartitions (k + 1)).filter fun t ↦
                t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1) fun t ↦
              if ht : t ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧
                  t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1 then
                have hbnd := faaDiBrunoOrder_bounds_of_ne_principal (by omega) ht.1 ht.2.2
                JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) t : ℝ) • (1 : ℝ →ᵇ ℝ))
                  (JetExpr.mul
                    (JetExpr.gTerm ⟨Analysis.faaDiBrunoOrder (k + 1) t - 1, by omega⟩)
                    (jetExprProd (Finset.Icc 1 k).attach fun y ↦
                      jetExprPow
                        (innerCompExpr k fInvDeriv y.1 (Finset.mem_Icc.mp y.2).1
                          (Finset.mem_Icc.mp y.2).2)
                        (t ⟨y.1, Nat.lt_succ_of_le (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩)))
              else JetExpr.const 0)))
        (jetExprSum ((Analysis.faaDiBrunoPartitions (k + 1)).filter fun ℓ ↦
            ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0) fun ℓ ↦
          JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) • (1 : ℝ →ᵇ ℝ))
            (JetExpr.mul (JetExpr.fTerm (Analysis.faaDiBrunoOrder (k + 1) ℓ))
              (jetExprProd (Finset.Icc 1 k).attach fun y ↦
                jetExprPow
                  (uJetExpr k fInvDeriv gFinvDeriv y.1 (Finset.mem_Icc.mp y.2).1
                    (Finset.mem_Icc.mp y.2).2)
                  (ℓ ⟨y.1, Nat.lt_succ_of_le
                    (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩)))) := rfl

/-! ### 6. Operator $\Psi_{k+1}$ (`\eqref{psik}`), Uniform Contractivity `(A2)`, Continuity `(A3)`,
and Derivative Identity -/

/-- The $(k + 1)$-th coordinate map
$\Psi_{k+1} : C_b^{0,1}(\mathbb{R}; L) \times \prod_{i=0}^{k-1} C_{b,\rho_i}^0(\mathbb{R})
\times C_{b,\rho_{\mathrm{last}}}^0(\mathbb{R}) \to C_b^0(\mathbb{R})$ (`\eqref{psik}`),
defined for $k = 0$ by
$\Psi_1(\phi, \phi_1) =
\mathcal{F}_1(\phi) \odot (\mathcal{G}(\phi_1, \phi) \odot \mathcal{B}(\phi_1) \odot (f^{-1})'
\oplus (-(g \circ f^{-1})'))$
and for $k \ge 1$ ($m = k + 1 \ge 2$) by
$\Psi_m(\phi, \phi_1, \dots, \phi_m) =
\mathcal{F}_1(\phi) \odot ((\mathcal{G}(\phi_m, \phi) \odot \mathcal{B}(\phi_1)^m)
\oplus (\mathcal{G}(\phi_1, \phi) \odot \mathcal{B}(\phi_m))) \odot ((f^{-1})')^m
\oplus H_m(\phi, \phi_1, \dots, \phi_{m-1})$. -/
def psiOp (k : ℕ) {L ρ_last : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (q : (LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) × ClosedBallBcf ρ_last) :
    ℝ →ᵇ ℝ :=
  let φ := q.1.1
  let φ_vec := q.1.2
  let φ_last := q.2
  let f1 := fOp (hInvDeriv 1) g f_inv hf_cont φ
  let g_last := (gOp hρ_last f_inv hf_cont (φ_last, φ)).1
  let b_last := (bOp hρ_last f_inv hf_cont φ_last).1
  if hk : k = 0 then
    f1 * (g_last * b_last * fInvDeriv 1 - gFinvDeriv 1)
  else
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let idx0 : Fin k := ⟨0, hk1⟩
    let g_1 := (gOp (hρ idx0) f_inv hf_cont (φ_vec idx0, φ)).1
    let b_1 := (bOp (hρ idx0) f_inv hf_cont (φ_vec idx0)).1
    let hk_val := evalJetExpr hρ hInvDeriv g f_inv hf_cont
      (hkExpr k hk1 fInvDeriv gFinvDeriv) q.1
    f1 * (g_last * b_1 ^ (k + 1) + g_1 * b_last) * (fInvDeriv 1) ^ (k + 1) + hk_val

@[simp] lemma psiOp_zero {L ρ_last : ℝ} {ρ : Fin 0 → ℝ}
    (hρ : ∀ i : Fin 0, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (q : (LipBcf L × (∀ i : Fin 0, ClosedBallBcf (ρ i))) × ClosedBallBcf ρ_last) :
    psiOp 0 hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont q =
      fOp (hInvDeriv 1) g f_inv hf_cont q.1.1 *
        ((gOp hρ_last f_inv hf_cont (q.2, q.1.1)).1 *
          (bOp hρ_last f_inv hf_cont q.2).1 * fInvDeriv 1 - gFinvDeriv 1) := rfl

lemma psiOp_of_ne_zero {k : ℕ} (hk : k ≠ 0) {L ρ_last : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (q : (LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) × ClosedBallBcf ρ_last) :
    psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont q =
      fOp (hInvDeriv 1) g f_inv hf_cont q.1.1 *
        ((gOp hρ_last f_inv hf_cont (q.2, q.1.1)).1 *
          (bOp (hρ ⟨0, Nat.pos_of_ne_zero hk⟩) f_inv hf_cont
            (q.1.2 ⟨0, Nat.pos_of_ne_zero hk⟩)).1 ^ (k + 1) +
         (gOp (hρ ⟨0, Nat.pos_of_ne_zero hk⟩) f_inv hf_cont
            (q.1.2 ⟨0, Nat.pos_of_ne_zero hk⟩, q.1.1)).1 *
          (bOp hρ_last f_inv hf_cont q.2).1) *
        (fInvDeriv 1) ^ (k + 1) +
      evalJetExpr hρ hInvDeriv g f_inv hf_cont
        (hkExpr k (Nat.pos_of_ne_zero hk) fInvDeriv gFinvDeriv) q.1 := by
  simp [psiOp, hk]

@[simp] private lemma gOp_val_apply {ρ L : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (p : ClosedBallBcf ρ × LipBcf L) (x : ℝ) :
    (gOp hρ f_inv hf_cont p).1 x = p.1 (p.2 (f_inv x)) :=
  rfl

@[simp] private lemma bOp_val_apply {ρ : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (ψ : ClosedBallBcf ρ) (x : ℝ) :
    (bOp hρ f_inv hf_cont ψ).1 x = ψ (f_inv x) :=
  rfl

/-- Assertion `(A2)`: uniform fiber Lipschitz bound for $\Psi_{k+1}$ in the last coordinate
$\phi_{k+1}$, with contraction constant $\frac{\rho_1^{k+1} + \rho_1}{m\alpha^{k+1}}$. -/
theorem norm_psiOp_sub_le (k : ℕ) {L ρ_last m α : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (ρ₁ : ℝ) (hρ₁_eq : ∀ hk : 1 ≤ k, ρ ⟨0, hk⟩ = ρ₁) (hρ₁_first : k = 0 → ρ_last = ρ₁)
    (hm_pos : 0 < m) (hα_pos : 0 < α)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hh1_bound : ∀ y : ℝ, |hInvDeriv 1 y| ≤ m⁻¹)
    (hf1_bound : ∀ x : ℝ, |fInvDeriv 1 x| ≤ α⁻¹)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)))
    (ψ₁ ψ₂ : ClosedBallBcf ρ_last) :
    ‖psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont (p, ψ₁) -
      psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont (p, ψ₂)‖ ≤
      (ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)) * ‖ψ₁.1 - ψ₂.1‖ := by
  have hρ₁_nonneg : 0 ≤ ρ₁ := by
    by_cases hk : k = 0
    · rw [← hρ₁_first hk]; exact hρ_last
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [← hρ₁_eq hk1]; exact hρ ⟨0, hk1⟩
  have hcoeff_nonneg : 0 ≤ (ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)) := by positivity
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg hcoeff_nonneg (norm_nonneg _))).2 fun x ↦ ?_
  rw [Real.norm_eq_abs]
  have hdiff_g : |ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))| ≤ ‖ψ₁.1 - ψ₂.1‖ := by
    simpa [Real.norm_eq_abs] using (ψ₁.1 - ψ₂.1).norm_coe_le_norm (p.1 (f_inv x))
  have hdiff_b : |ψ₁ (f_inv x) - ψ₂ (f_inv x)| ≤ ‖ψ₁.1 - ψ₂.1‖ := by
    simpa [Real.norm_eq_abs] using (ψ₁.1 - ψ₂.1).norm_coe_le_norm (f_inv x)
  have hf1_x : |fOp (hInvDeriv 1) g f_inv hf_cont p.1 x| ≤ m⁻¹ := hh1_bound _
  have hdf1_x : |fInvDeriv 1 x| ≤ α⁻¹ := hf1_bound x
  by_cases hk : k = 0
  · subst hk
    simp only [psiOp, ↓reduceDIte, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_mul, Pi.mul_apply, gOp_val_apply, bOp_val_apply, zero_add, pow_one]
    have hrew : (fOp (hInvDeriv 1) g f_inv hf_cont p.1 x *
        (ψ₁ (p.1 (f_inv x)) * ψ₁ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x)) -
        (fOp (hInvDeriv 1) g f_inv hf_cont p.1 x *
        (ψ₂ (p.1 (f_inv x)) * ψ₂ (f_inv x) * fInvDeriv 1 x - gFinvDeriv 1 x)) =
        fOp (hInvDeriv 1) g f_inv hf_cont p.1 x * fInvDeriv 1 x *
          ((ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * ψ₁ (f_inv x) +
            ψ₂ (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))) := by ring
    rw [hrew, abs_mul, abs_mul]
    have hψ₁_b : |ψ₁ (f_inv x)| ≤ ρ₁ := by
      rw [← hρ₁_first rfl]; exact ψ₁.abs_apply_le (f_inv x)
    have hψ₂_g : |ψ₂ (p.1 (f_inv x))| ≤ ρ₁ := by
      rw [← hρ₁_first rfl]; exact ψ₂.abs_apply_le (p.1 (f_inv x))
    have hmid : |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * ψ₁ (f_inv x) +
        ψ₂ (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))| ≤ (ρ₁ + ρ₁) * ‖ψ₁.1 - ψ₂.1‖ := by
      calc
        |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * ψ₁ (f_inv x) +
            ψ₂ (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))|
          ≤ |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * ψ₁ (f_inv x)| +
              |ψ₂ (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))| := abs_add_le _ _
        _ = |ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))| * |ψ₁ (f_inv x)| +
              |ψ₂ (p.1 (f_inv x))| * |ψ₁ (f_inv x) - ψ₂ (f_inv x)| := by rw [abs_mul, abs_mul]
        _ ≤ ‖ψ₁.1 - ψ₂.1‖ * ρ₁ + ρ₁ * ‖ψ₁.1 - ψ₂.1‖ := by gcongr
        _ = (ρ₁ + ρ₁) * ‖ψ₁.1 - ψ₂.1‖ := by ring
    calc
      |fOp (hInvDeriv 1) g f_inv hf_cont p.1 x| * |fInvDeriv 1 x| *
          |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * ψ₁ (f_inv x) +
            ψ₂ (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))|
        ≤ m⁻¹ * α⁻¹ * ((ρ₁ + ρ₁) * ‖ψ₁.1 - ψ₂.1‖) := by gcongr
      _ = (ρ₁ + ρ₁) / (m * α) * ‖ψ₁.1 - ψ₂.1‖ := by field_simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let idx0 : Fin k := ⟨0, hk1⟩
    simp only [psiOp, hk, ↓reduceDIte, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_mul, Pi.mul_apply,
      FunLike.coe_pow, Pi.pow_apply, gOp_val_apply, bOp_val_apply]
    have hrew : (fOp (hInvDeriv 1) g f_inv hf_cont p.1 x *
        (ψ₁ (p.1 (f_inv x)) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
          p.2 idx0 (p.1 (f_inv x)) * ψ₁ (f_inv x)) * (fInvDeriv 1 x) ^ (k + 1) +
        evalJetExpr hρ hInvDeriv g f_inv hf_cont
          (hkExpr k hk1 fInvDeriv gFinvDeriv) p x) -
        (fOp (hInvDeriv 1) g f_inv hf_cont p.1 x *
        (ψ₂ (p.1 (f_inv x)) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
          p.2 idx0 (p.1 (f_inv x)) * ψ₂ (f_inv x)) * (fInvDeriv 1 x) ^ (k + 1) +
        evalJetExpr hρ hInvDeriv g f_inv hf_cont
          (hkExpr k hk1 fInvDeriv gFinvDeriv) p x) =
        fOp (hInvDeriv 1) g f_inv hf_cont p.1 x * (fInvDeriv 1 x) ^ (k + 1) *
          ((ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
            p.2 idx0 (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))) := by ring
    rw [hrew, abs_mul, abs_mul, abs_pow]
    have hp_b : |p.2 idx0 (f_inv x)| ≤ ρ₁ := by
      rw [← hρ₁_eq hk1]; exact (p.2 idx0).abs_apply_le (f_inv x)
    have hp_g : |p.2 idx0 (p.1 (f_inv x))| ≤ ρ₁ := by
      rw [← hρ₁_eq hk1]; exact (p.2 idx0).abs_apply_le (p.1 (f_inv x))
    have hpow_b : |(p.2 idx0 (f_inv x)) ^ (k + 1)| ≤ ρ₁ ^ (k + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp_b (k + 1)
    have hpow_df : |fInvDeriv 1 x| ^ (k + 1) ≤ (α⁻¹) ^ (k + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hdf1_x (k + 1)
    have hmid : |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
        p.2 idx0 (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))| ≤
        (ρ₁ ^ (k + 1) + ρ₁) * ‖ψ₁.1 - ψ₂.1‖ := by
      calc
        |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
            p.2 idx0 (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))|
          ≤ |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * (p.2 idx0 (f_inv x)) ^ (k + 1)| +
              |p.2 idx0 (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))| := abs_add_le _ _
        _ = |ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))| * |(p.2 idx0 (f_inv x)) ^ (k + 1)| +
              |p.2 idx0 (p.1 (f_inv x))| * |ψ₁ (f_inv x) - ψ₂ (f_inv x)| := by rw [abs_mul, abs_mul]
        _ ≤ ‖ψ₁.1 - ψ₂.1‖ * ρ₁ ^ (k + 1) + ρ₁ * ‖ψ₁.1 - ψ₂.1‖ := by gcongr
        _ = (ρ₁ ^ (k + 1) + ρ₁) * ‖ψ₁.1 - ψ₂.1‖ := by ring
    calc
      |fOp (hInvDeriv 1) g f_inv hf_cont p.1 x| * |fInvDeriv 1 x| ^ (k + 1) *
          |(ψ₁ (p.1 (f_inv x)) - ψ₂ (p.1 (f_inv x))) * (p.2 idx0 (f_inv x)) ^ (k + 1) +
            p.2 idx0 (p.1 (f_inv x)) * (ψ₁ (f_inv x) - ψ₂ (f_inv x))|
        ≤ m⁻¹ * (α⁻¹) ^ (k + 1) * ((ρ₁ ^ (k + 1) + ρ₁) * ‖ψ₁.1 - ψ₂.1‖) := by gcongr
      _ = (ρ₁ ^ (k + 1) + ρ₁) / (m * α ^ (k + 1)) * ‖ψ₁.1 - ψ₂.1‖ := by
          rw [inv_pow]
          field_simp

/-- Assertion `(A3)`: for fixed
$\phi_{\mathrm{last}} \in C_{b,\rho_{\mathrm{last}}}^0(\mathbb{R})$,
$(\phi, \phi_1, \dots, \phi_k) \mapsto
\Psi_{k+1}(\phi, \phi_1, \dots, \phi_k, \phi_{\mathrm{last}})$
is continuous into $C_b^0(\mathbb{R})$. -/
theorem continuous_psiOp_fixed_last (k : ℕ) {L ρ_last : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (φ_last : ClosedBallBcf ρ_last) :
    Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g f_inv hf_cont (p, φ_last) := by
  have hf1 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      fOp (hInvDeriv 1) g f_inv hf_cont p.1 :=
    (continuous_fOp (hInvDeriv 1) g f_inv hf_cont).comp continuous_fst
  have hg_last : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      (gOp hρ_last f_inv hf_cont (φ_last, p.1)).1 :=
    continuous_subtype_val.comp
      ((continuous_gOp hρ_last f_inv hf_cont).comp (continuous_const.prodMk continuous_fst))
  by_cases hk : k = 0
  · subst hk
    simp only [psiOp, ↓reduceDIte]
    exact hf1.mul (((hg_last.mul continuous_const).mul continuous_const).sub continuous_const)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let idx0 : Fin k := ⟨0, hk1⟩
    have hg_1 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        (gOp (hρ idx0) f_inv hf_cont (p.2 idx0, p.1)).1 :=
      continuous_subtype_val.comp ((continuous_gOp (hρ idx0) f_inv hf_cont).comp
        (((continuous_apply idx0).comp continuous_snd).prodMk continuous_fst))
    have hb_1 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        (bOp (hρ idx0) f_inv hf_cont (p.2 idx0)).1 :=
      continuous_subtype_val.comp ((continuous_bOp (hρ idx0) f_inv hf_cont).comp
        ((continuous_apply idx0).comp continuous_snd))
    have hhk : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        evalJetExpr hρ hInvDeriv g f_inv hf_cont
          (hkExpr k hk1 fInvDeriv gFinvDeriv) p :=
      continuous_evalJetExpr hρ hInvDeriv g f_inv hf_cont _
    simp only [psiOp, hk, ↓reduceDIte]
    exact (hf1.mul ((hg_last.mul (hb_1.pow (k + 1))).add
      (hg_1.mul continuous_const))).mul continuous_const |>.add hhk

end Papers.arxiv_2604_14244

end
