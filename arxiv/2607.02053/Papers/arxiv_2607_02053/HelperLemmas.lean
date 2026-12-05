module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Polynomial.Markov
import PaperLib.Analysis.Polynomial.PositiveRayBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Appendix B: Polynomial Approximation and Layer-Cake Helper Lemmas

Formalization under standard Lean axioms of the polynomial infinity norm, Chebyshev polynomials
of the first kind, extremal polynomial bounds with value or derivative normalized at zero, the
shifted Markov brothers' inequality, and the layer-cake representation from
`helper_lemmas.tex` and the notation paragraph of
`introduction.tex`.

## Main declarations

- `Papers.arxiv_2607_02053.polyInfNorm`: infinity norm $\|p\|_{[a, b]}$ on $[a, b]$.
- `Papers.arxiv_2607_02053.chebyshev_T_eval_piecewise`,
  `Papers.arxiv_2607_02053.chebyshev_T_eval_of_abs_le_one`,
  `Papers.arxiv_2607_02053.chebyshev_T_eval_of_one_lt`,
  `Papers.arxiv_2607_02053.chebyshev_T_eval_of_lt_neg_one`,
  `Papers.arxiv_2607_02053.chebyshev_T_natDegree`: three-branch evaluation formula and degree
  of the Chebyshev polynomial $T_n$.
- `Papers.arxiv_2607_02053.condRatio`, `Papers.arxiv_2607_02053.minNormPoly`,
  `Papers.arxiv_2607_02053.polyInfNorm_minNormPoly`,
  `Papers.arxiv_2607_02053.two_div_condRatio_le_polyInfNorm`,
  `Papers.arxiv_2607_02053.sInf_polyInfNorm_eq`,
  `Papers.arxiv_2607_02053.sInf_polyInfNorm_eq_of_natDegree_le`: Chebyshev minimum-norm
  polynomial on $[\mu, L]$ normalized by $p(0) = 1$.
- `Papers.arxiv_2607_02053.polyInfNorm_derivative_le`: shifted Markov brothers' inequality
  on $[\mu, L]$.
- `Papers.arxiv_2607_02053.condRatio_deriv_bound_le_polyInfNorm`,
  `Papers.arxiv_2607_02053.le_sInf_polyInfNorm_of_derivative_eval_zero`,
  `Papers.arxiv_2607_02053.le_sInf_polyInfNorm_of_derivative_eval_zero_of_natDegree_le`:
  minimum-norm lower bound on $[\mu, L]$ normalized by $p'(0) = 1$.
- `Papers.arxiv_2607_02053.lintegral_eq_layer_cake`,
  `Papers.arxiv_2607_02053.integral_eq_layer_cake`: layer-cake representation on $\mathbb{R}$.

## Source correspondence

- `introduction.tex` (Notation paragraph): `polyInfNorm`.
- `helper_lemmas.tex`:
  - `\label{def:chebyshev_polynomial}`: `chebyshev_T_eval_piecewise`,
    `chebyshev_T_eval_of_abs_le_one`, `chebyshev_T_eval_of_one_lt`,
    `chebyshev_T_eval_of_lt_neg_one`, `chebyshev_T_natDegree`.
  - `\label{lem:minimum_norm_polynomial}`: `condRatio`, `minNormPoly`,
    `polyInfNorm_minNormPoly`, `two_div_condRatio_le_polyInfNorm`,
    `sInf_polyInfNorm_eq`, `sInf_polyInfNorm_eq_of_natDegree_le`.
  - `\label{lem:markov_brother}`: `polyInfNorm_derivative_le`.
  - `\label{lem:minimum_norm_polynomial_derivative}`: `condRatio_deriv_bound_le_polyInfNorm`,
    `le_sInf_polyInfNorm_of_derivative_eval_zero`,
    `le_sInf_polyInfNorm_of_derivative_eval_zero_of_natDegree_le`.
  - `\label{lem:layer_cake}`: `lintegral_eq_layer_cake`, `integral_eq_layer_cake`.

## Formalization Notes

In `helper_lemmas.tex` line 41,
the display equation writes $b - a$ in the denominator on $[\mu, L]$, whereas the proof on
line 54 writes and proves the intended $L - \mu$, which is formalized in
`polyInfNorm_derivative_le`.
-/

public section

namespace Papers.arxiv_2607_02053

open scoped ENNReal MeasureTheory Polynomial

section PolyInfNorm

/-- The polynomial infinity norm $\|p\|_{[a, b]} := \sup_{x \in [a, b]} |p(x)|$. -/
@[expose] noncomputable def polyInfNorm (a b : ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b)

/-- Unfolding identity for `polyInfNorm`. -/
theorem polyInfNorm_def (a b : ℝ) (p : ℝ[X]) :
    polyInfNorm a b p = sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) := rfl

/-- The image of $x \mapsto |p(x)|$ on any compact interval $[a, b]$ is bounded above. -/
theorem bddAbove_abs_eval_image_Icc (a b : ℝ) (p : ℝ[X]) :
    BddAbove ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) :=
  (isCompact_Icc.image p.continuous.abs).bddAbove

/-- Pointwise evaluation is bounded by the polynomial infinity norm on $[a, b]$. -/
theorem abs_eval_le_polyInfNorm {a b : ℝ} {p : ℝ[X]} {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |p.eval x| ≤ polyInfNorm a b p :=
  le_csSup (bddAbove_abs_eval_image_Icc a b p) ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `polyInfNorm a b p` for nonempty intervals $a \le b$. -/
theorem polyInfNorm_le_iff {a b M : ℝ} {p : ℝ[X]} (hab : a ≤ b) :
    polyInfNorm a b p ≤ M ↔ ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M := by
  refine ⟨fun h x hx ↦ (abs_eval_le_polyInfNorm hx).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, hab⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- The polynomial infinity norm on a nonempty interval $a \le b$ is nonnegative. -/
theorem polyInfNorm_nonneg {a b : ℝ} {p : ℝ[X]} (hab : a ≤ b) :
    0 ≤ polyInfNorm a b p :=
  (abs_nonneg (p.eval a)).trans (abs_eval_le_polyInfNorm ⟨le_rfl, hab⟩)

/-- Every polynomial attains its infinity norm on a nonempty compact interval $[a, b]$. -/
theorem exists_mem_Icc_abs_eval_eq_polyInfNorm {a b : ℝ} {p : ℝ[X]} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, |p.eval x| = polyInfNorm a b p := by
  obtain ⟨x, hx, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ p.continuous.abs.continuousOn
  refine ⟨x, hx, le_antisymm (abs_eval_le_polyInfNorm hx) ?_⟩
  exact (polyInfNorm_le_iff hab).mpr fun y hy ↦ hmax hy

end PolyInfNorm

section Chebyshev

/-- The $n$-th Chebyshev polynomial of the first kind over $\mathbb{R}$ has degree $n$. -/
theorem chebyshev_T_natDegree (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).natDegree = n := by
  simp [Polynomial.Chebyshev.natDegree_T]

/-- On $[-1, 1]$, the $n$-th Chebyshev polynomial satisfies
$T_n(x) = \cos(n \arccos x)$. -/
theorem chebyshev_T_eval_of_abs_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (Polynomial.Chebyshev.T ℝ n).eval x = Real.cos ((n : ℝ) * Real.arccos x) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  nth_rw 1 [← Real.cos_arccos hx1 hx2]
  rw [Polynomial.Chebyshev.T_real_cos]
  norm_cast

/-- For $x \ge 1$, the $n$-th Chebyshev polynomial satisfies
$T_n(x) = \cosh(n \mathrm{arcosh}\, x)$. -/
theorem chebyshev_T_eval_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Polynomial.Chebyshev.T ℝ n).eval x = Real.cosh ((n : ℝ) * Real.arcosh x) := by
  nth_rw 1 [← Real.cosh_arcosh hx]
  rw [Polynomial.Chebyshev.T_real_cosh]
  norm_cast

/-- For $x > 1$, the $n$-th Chebyshev polynomial satisfies
$T_n(x) = \cosh(n \mathrm{arcosh}\, x)$. -/
theorem chebyshev_T_eval_of_one_lt (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (Polynomial.Chebyshev.T ℝ n).eval x = Real.cosh ((n : ℝ) * Real.arcosh x) :=
  chebyshev_T_eval_of_one_le n hx.le

/-- For $x < -1$, the $n$-th Chebyshev polynomial satisfies
$T_n(x) = (-1)^n \cosh(n \mathrm{arcosh}(-x))$. -/
theorem chebyshev_T_eval_of_lt_neg_one (n : ℕ) {x : ℝ} (hx : x < -1) :
    (Polynomial.Chebyshev.T ℝ n).eval x =
      (-1 : ℝ) ^ n * Real.cosh ((n : ℝ) * Real.arcosh (-x)) := by
  have hneg : 1 < -x := by linarith
  have hev : (Polynomial.Chebyshev.T ℝ n).eval x =
      ((n : ℤ).negOnePow : ℝ) * (Polynomial.Chebyshev.T ℝ n).eval (-x) := by
    simpa using Polynomial.Chebyshev.T_eval_neg (R := ℝ) n (-x)
  rw [hev, chebyshev_T_eval_of_one_lt n hneg]
  simp

/-- Piecewise three-branch characterization of $T_n(x)$ across $|x| \le 1$, $x > 1$, and
$x < -1$. -/
theorem chebyshev_T_eval_piecewise (n : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ n).eval x =
      if |x| ≤ 1 then Real.cos ((n : ℝ) * Real.arccos x)
      else if 1 < x then Real.cosh ((n : ℝ) * Real.arcosh x)
      else (-1 : ℝ) ^ n * Real.cosh ((n : ℝ) * Real.arcosh (-x)) := by
  split_ifs with h1 h2
  · exact chebyshev_T_eval_of_abs_le_one n h1
  · exact chebyshev_T_eval_of_one_lt n h2
  · have hlt : x < -1 := by
      rcases lt_abs.mp (not_le.mp h1) with hpos | hneg
      · exact (h2 hpos).elim
      · linarith
    exact chebyshev_T_eval_of_lt_neg_one n hlt

end Chebyshev

section MinimumNormPolynomial

/-- Condition-number ratio $\xi = (\sqrt{L} + \sqrt{\mu}) / (\sqrt{L} - \sqrt{\mu})$. -/
@[expose] noncomputable def condRatio (μ L : ℝ) : ℝ :=
  (Real.sqrt L + Real.sqrt μ) / (Real.sqrt L - Real.sqrt μ)

/-- Unfolding identity for `condRatio`. -/
theorem condRatio_def (μ L : ℝ) :
    condRatio μ L = (Real.sqrt L + Real.sqrt μ) / (Real.sqrt L - Real.sqrt μ) := rfl

/-- For $0 < \mu < L$, the condition-number ratio satisfies $1 < \xi$. -/
theorem one_lt_condRatio {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) : 1 < condRatio μ L := by
  rw [condRatio_def]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsL : Real.sqrt μ < Real.sqrt L := Real.sqrt_lt_sqrt hμ.le hμL
  exact (one_lt_div (sub_pos.mpr hsL)).mpr (by linarith)

private lemma condRatio_add_inv_div_two {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    (condRatio μ L + (condRatio μ L)⁻¹) / 2 = (L + μ) / (L - μ) := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsL : Real.sqrt μ < Real.sqrt L := Real.sqrt_lt_sqrt hμ.le hμL
  have hsub : Real.sqrt L - Real.sqrt μ ≠ 0 := (sub_pos.mpr hsL).ne'
  have hadd : Real.sqrt L + Real.sqrt μ ≠ 0 := by positivity
  have hL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (hμ.trans hμL).le
  have hμ_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [condRatio_def, inv_div]
  calc
    ((Real.sqrt L + Real.sqrt μ) / (Real.sqrt L - Real.sqrt μ) +
        (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) / 2
      = ((Real.sqrt L + Real.sqrt μ) ^ 2 + (Real.sqrt L - Real.sqrt μ) ^ 2) /
          (2 * ((Real.sqrt L - Real.sqrt μ) * (Real.sqrt L + Real.sqrt μ))) := by
        field_simp [hsub, hadd]
    _ = (2 * (L + μ)) / (2 * (L - μ)) := by
        have h1 : (Real.sqrt L + Real.sqrt μ) ^ 2 + (Real.sqrt L - Real.sqrt μ) ^ 2 =
            2 * (L + μ) := by nlinarith [hL_sq, hμ_sq]
        have h2 : (Real.sqrt L - Real.sqrt μ) * (Real.sqrt L + Real.sqrt μ) = L - μ := by
          nlinarith [hL_sq, hμ_sq]
        rw [h1, h2]
    _ = (L + μ) / (L - μ) := mul_div_mul_left (L + μ) (L - μ) two_ne_zero

private lemma eval_T_add_div_sub {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval ((L + μ) / (L - μ)) =
      (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) / 2 := by
  have hξ : condRatio μ L ≠ 0 := (zero_lt_one.trans (one_lt_condRatio hμ hμL)).ne'
  rw [← condRatio_add_inv_div_two hμ hμL, Polynomial.eval_T_real_half_add_inv n hξ, inv_pow]

private lemma eval_T_neg_add_div_sub {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)) =
      (-1 : ℝ) ^ n * ((condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) / 2) := by
  rw [show -(L + μ) / (L - μ) = -((L + μ) / (L - μ)) by ring,
    Polynomial.Chebyshev.T_eval_neg, eval_T_add_div_sub hμ hμL n]
  simp

private lemma eval_T_neg_add_div_sub_ne_zero {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)) ≠ 0 := by
  rw [eval_T_neg_add_div_sub hμ hμL n]
  have hξ_pos : 0 < condRatio μ L := zero_lt_one.trans (one_lt_condRatio hμ hμL)
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (by positivity)

private lemma abs_eval_T_neg_add_div_sub {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    |(Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ))| =
      (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) / 2 := by
  have hξ_pos : 0 < condRatio μ L := zero_lt_one.trans (one_lt_condRatio hμ hμL)
  rw [eval_T_neg_add_div_sub hμ hμL n, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos (by positivity)]

/-- Extremal Chebyshev polynomial
$p(x) = T_n\bigl((2x - (L + \mu)) / (L - \mu)\bigr) / T_n\bigl(-(L + \mu) / (L - \mu)\bigr)$
minimizing $\|p\|_{[\mu, L]}$ subject to $p(0) = 1$. -/
@[expose] noncomputable def minNormPoly (μ L : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C ((Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)))⁻¹ *
    (Polynomial.Chebyshev.T ℝ n).comp
      (Polynomial.C (2 / (L - μ)) * Polynomial.X - Polynomial.C ((L + μ) / (L - μ)))

/-- Unfolding identity for `minNormPoly`. -/
theorem minNormPoly_def (μ L : ℝ) (n : ℕ) :
    minNormPoly μ L n =
      Polynomial.C ((Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)))⁻¹ *
        (Polynomial.Chebyshev.T ℝ n).comp
          (Polynomial.C (2 / (L - μ)) * Polynomial.X - Polynomial.C ((L + μ) / (L - μ))) := rfl

/-- The extremal polynomial `minNormPoly μ L n` satisfies $p(0) = 1$ for $0 < \mu < L$. -/
theorem minNormPoly_eval_zero {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    (minNormPoly μ L n).eval 0 = 1 := by
  rw [minNormPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, mul_zero, zero_sub, ← neg_div]
  exact inv_mul_cancel₀ (eval_T_neg_add_div_sub_ne_zero hμ hμL n)

/-- The extremal polynomial `minNormPoly μ L n` has exact degree $n$ for $0 < \mu < L$. -/
theorem minNormPoly_natDegree {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    (minNormPoly μ L n).natDegree = n := by
  have hc : ((Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)))⁻¹ ≠ 0 :=
    inv_ne_zero (eval_T_neg_add_div_sub_ne_zero hμ hμL n)
  have ha : (2 / (L - μ)) ≠ 0 := div_ne_zero two_ne_zero (sub_pos.mpr hμL).ne'
  have hlin : (Polynomial.C (2 / (L - μ)) * Polynomial.X -
      Polynomial.C ((L + μ) / (L - μ)) : ℝ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ ha]
  rw [minNormPoly_def, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp, hlin, mul_one,
    chebyshev_T_natDegree]

/-- Exact infinity norm on $[\mu, L]$ of `minNormPoly μ L n` in `(ξ ^ n)⁻¹` form. -/
theorem polyInfNorm_minNormPoly_inv {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    polyInfNorm μ L (minNormPoly μ L n) =
      2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) := by
  have hξ_pos : 0 < condRatio μ L := zero_lt_one.trans (one_lt_condRatio hμ hμL)
  have habs_inv : |((Polynomial.Chebyshev.T ℝ n).eval (-(L + μ) / (L - μ)))⁻¹| =
      2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) := by
    rw [abs_inv, abs_eval_T_neg_add_div_sub hμ hμL n, inv_div]
  refine le_antisymm ((polyInfNorm_le_iff hμL.le).mpr fun x hx ↦ ?_) ?_
  · rw [minNormPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C, abs_mul, habs_inv]
    set u := 2 / (L - μ) * x - (L + μ) / (L - μ)
    have hLμ : 0 < L - μ := sub_pos.mpr hμL
    have hu : |u| ≤ 1 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -1 * (L - μ) ≤ 2 * x - (L + μ) := by linarith [hx.1]
        dsimp only [u]
        rw [show 2 / (L - μ) * x - (L + μ) / (L - μ) = (2 * x - (L + μ)) / (L - μ) by ring]
        exact (le_div_iff₀ hLμ).mpr h1
      · have h2 : 2 * x - (L + μ) ≤ 1 * (L - μ) := by linarith [hx.2]
        dsimp only [u]
        rw [show 2 / (L - μ) * x - (L + μ) / (L - μ) = (2 * x - (L + μ)) / (L - μ) by ring]
        exact (div_le_iff₀ hLμ).mpr h2
    rw [chebyshev_T_eval_of_abs_le_one n hu]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have hL_mem : L ∈ Set.Icc μ L := ⟨hμL.le, le_rfl⟩
    have hLμ : L - μ ≠ 0 := (sub_pos.mpr hμL).ne'
    have hL_eval : |(minNormPoly μ L n).eval L| =
        2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) := by
      rw [minNormPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, abs_mul, habs_inv,
        show 2 / (L - μ) * L - (L + μ) / (L - μ) = 1 by field_simp; ring,
        Polynomial.Chebyshev.T_eval_one, abs_one, mul_one]
    exact hL_eval ▸ abs_eval_le_polyInfNorm hL_mem

/-- Exact infinity norm on $[\mu, L]$ of `minNormPoly μ L n`: $2 / (\xi^n + \xi^{-n})$. -/
theorem polyInfNorm_minNormPoly {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    polyInfNorm μ L (minNormPoly μ L n) =
      2 / (condRatio μ L ^ n + (condRatio μ L)⁻¹ ^ n) := by
  rw [polyInfNorm_minNormPoly_inv hμ hμL n, inv_pow]

/-- Exact infinity norm on $[\mu, L]$ of `minNormPoly μ L n` in integer-power form. -/
theorem polyInfNorm_minNormPoly_zpow {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    polyInfNorm μ L (minNormPoly μ L n) =
      2 / (condRatio μ L ^ n + condRatio μ L ^ (-(n : ℤ))) := by
  rw [polyInfNorm_minNormPoly_inv hμ hμL n, zpow_neg, zpow_natCast]

/-- Pointwise Chebyshev lower bound: every polynomial $p$ of degree at most $n$ with $p(0) = 1$
satisfies $\|p\|_{[\mu, L]} \ge 2 / (\xi^n + \xi^{-n})$. -/
theorem two_div_condRatio_le_polyInfNorm {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ n) (hp0 : p.eval 0 = 1) :
    2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) ≤ polyInfNorm μ L p := by
  have hξ_pos : 0 < condRatio μ L := zero_lt_one.trans (one_lt_condRatio hμ hμL)
  have hcoeff : ∀ j > n, p.coeff j = 0 := Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg
  have hmarkov := Polynomial.abs_eval_le_T_subinterval_of_mem_Icc hcoeff (a := 0) (b := L)
    (c := μ) (d := L) (M := polyInfNorm μ L p) hμ.le hμL le_rfl
    (fun _ hs ↦ abs_eval_le_polyInfNorm hs) (t := 0) ⟨le_rfl, (hμ.trans hμL).le⟩
  have hLμ : L - μ ≠ 0 := (sub_pos.mpr hμL).ne'
  rw [hp0, abs_one, show 2 * (L - 0) / (L - μ) - 1 = (L + μ) / (L - μ) by field_simp; ring,
    eval_T_add_div_sub hμ hμL n] at hmarkov
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Minimum infinity norm on $[\mu, L]$ over exact-degree-$n$ polynomials with $p(0) = 1$. -/
theorem sInf_polyInfNorm_eq {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    sInf ((polyInfNorm μ L) '' {p : ℝ[X] | p.natDegree = n ∧ p.eval 0 = 1}) =
      2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) := by
  set S : Set ℝ[X] := {p : ℝ[X] | p.natDegree = n ∧ p.eval 0 = 1}
  have hmem : minNormPoly μ L n ∈ S :=
    ⟨minNormPoly_natDegree hμ hμL n, minNormPoly_eval_zero hμ hμL n⟩
  have hbdd : BddBelow ((polyInfNorm μ L) '' S) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact polyInfNorm_nonneg hμL.le⟩
  refine le_antisymm ?_ ?_
  · rw [← polyInfNorm_minNormPoly_inv hμ hμL n]
    exact csInf_le hbdd ⟨minNormPoly μ L n, hmem, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨minNormPoly μ L n, hmem⟩) ?_
    rintro _ ⟨p, ⟨hdeg, hp0⟩, rfl⟩
    exact two_div_condRatio_le_polyInfNorm hμ hμL hdeg.le hp0

/-- Minimum infinity norm on $[\mu, L]$ over polynomials of degree $\le n$ with $p(0) = 1$. -/
theorem sInf_polyInfNorm_eq_of_natDegree_le {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (n : ℕ) :
    sInf ((polyInfNorm μ L) '' {p : ℝ[X] | p.natDegree ≤ n ∧ p.eval 0 = 1}) =
      2 / (condRatio μ L ^ n + (condRatio μ L ^ n)⁻¹) := by
  set S : Set ℝ[X] := {p : ℝ[X] | p.natDegree ≤ n ∧ p.eval 0 = 1}
  have hmem : minNormPoly μ L n ∈ S :=
    ⟨(minNormPoly_natDegree hμ hμL n).le, minNormPoly_eval_zero hμ hμL n⟩
  have hbdd : BddBelow ((polyInfNorm μ L) '' S) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact polyInfNorm_nonneg hμL.le⟩
  refine le_antisymm ?_ ?_
  · rw [← polyInfNorm_minNormPoly_inv hμ hμL n]
    exact csInf_le hbdd ⟨minNormPoly μ L n, hmem, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨minNormPoly μ L n, hmem⟩) ?_
    rintro _ ⟨p, ⟨hdeg, hp0⟩, rfl⟩
    exact two_div_condRatio_le_polyInfNorm hμ hμL hdeg hp0

end MinimumNormPolynomial

section MarkovAndDerivativeNorm

/-- Shifted Markov brothers' inequality on $[\mu, L]$ ($\mu < L$):
$\|p'\|_{[\mu, L]} \le \frac{2n^2}{L - \mu} \|p\|_{[\mu, L]}$ whenever $\deg p \le n$. -/
theorem polyInfNorm_derivative_le {μ L : ℝ} (hμL : μ < L) {n : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ n) :
    polyInfNorm μ L p.derivative ≤ 2 * (n : ℝ) ^ 2 / (L - μ) * polyInfNorm μ L p := by
  refine (polyInfNorm_le_iff hμL.le).mpr fun t ht ↦ ?_
  exact Polynomial.abs_eval_derivative_le_two_mul_sq_div_sub_mul
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg) hμL
    (fun _ hs ↦ abs_eval_le_polyInfNorm hs) ht

/-- Pointwise lower bound on $\|p\|_{[\mu, L]}$ for polynomials of degree $\le n$ ($n \ge 1$)
satisfying $p'(0) = 1$: $\|p\|_{[\mu, L]} \ge \frac{L - \mu}{2 n^2} \xi^{-(n - 1)}$. -/
theorem condRatio_deriv_bound_le_polyInfNorm {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hdeg : p.natDegree ≤ n)
    (hp0 : p.derivative.eval 0 = 1) :
    (L - μ) / (2 * (n : ℝ) ^ 2) * (condRatio μ L ^ (n - 1))⁻¹ ≤ polyInfNorm μ L p := by
  have hξ_gt : 1 < condRatio μ L := one_lt_condRatio hμ hμL
  have hξ_pow : 1 ≤ condRatio μ L ^ (n - 1) := one_le_pow₀ hξ_gt.le
  have hξ_pow_pos : 0 < condRatio μ L ^ (n - 1) := zero_lt_one.trans_le hξ_pow
  have hdeg' : p.derivative.natDegree ≤ n - 1 :=
    (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le_sub_right hdeg 1)
  have hlower := two_div_condRatio_le_polyInfNorm hμ hμL hdeg' hp0
  have hinv_le : (condRatio μ L ^ (n - 1))⁻¹ ≤
      2 / (condRatio μ L ^ (n - 1) + (condRatio μ L ^ (n - 1))⁻¹) := by
    have hmul_id : (condRatio μ L ^ (n - 1))⁻¹ * condRatio μ L ^ (n - 1) = 1 :=
      inv_mul_cancel₀ hξ_pow_pos.ne'
    have hinv_le1 : (condRatio μ L ^ (n - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ_pow
    have hinv_nn : 0 ≤ (condRatio μ L ^ (n - 1))⁻¹ := inv_nonneg.mpr hξ_pow_pos.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hupper := polyInfNorm_derivative_le hμL hdeg
  have hcomb : (condRatio μ L ^ (n - 1))⁻¹ ≤
      2 * (n : ℝ) ^ 2 / (L - μ) * polyInfNorm μ L p :=
    hinv_le.trans (hlower.trans hupper)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hLμ.le hn_pos.le)
  refine hmul.trans_eq ?_
  field_simp [hLμ.ne', hn_pos.ne']

/-- Integer-power variant of `condRatio_deriv_bound_le_polyInfNorm`. -/
theorem condRatio_deriv_bound_zpow_le_polyInfNorm {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hdeg : p.natDegree ≤ n)
    (hp0 : p.derivative.eval 0 = 1) :
    (L - μ) / (2 * (n : ℝ) ^ 2) * condRatio μ L ^ (-((n - 1 : ℕ) : ℤ)) ≤
      polyInfNorm μ L p := by
  simpa [zpow_neg, zpow_natCast] using
    condRatio_deriv_bound_le_polyInfNorm hμ hμL hn hdeg hp0

/-- Nonemptiness witness for exact-degree-$n$ polynomials with $p'(0) = 1$ when $n \ge 1$. -/
theorem nonempty_natDegree_eq_and_derivative_eval_zero {n : ℕ} (hn : 1 ≤ n) :
    {p : ℝ[X] | p.natDegree = n ∧ p.derivative.eval 0 = 1}.Nonempty := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp⟩
  · refine ⟨Polynomial.X + Polynomial.X ^ n, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
      · simp
      · simpa using hn2
    · have hn1 : n - 1 ≠ 0 := by omega
      simp [Polynomial.derivative_X_pow, hn1]

/-- Minimum-norm lower bound over exact-degree-$n$ polynomials ($n \ge 1$) with $p'(0) = 1$. -/
theorem le_sInf_polyInfNorm_of_derivative_eval_zero {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {n : ℕ} (hn : 1 ≤ n) :
    (L - μ) / (2 * (n : ℝ) ^ 2) * (condRatio μ L ^ (n - 1))⁻¹ ≤
      sInf ((polyInfNorm μ L) '' {p : ℝ[X] | p.natDegree = n ∧ p.derivative.eval 0 = 1}) := by
  refine le_csInf ((nonempty_natDegree_eq_and_derivative_eval_zero hn).image _) ?_
  rintro _ ⟨p, ⟨hdeg, hp0⟩, rfl⟩
  exact condRatio_deriv_bound_le_polyInfNorm hμ hμL hn hdeg.le hp0

/-- Minimum-norm lower bound over polynomials of degree $\le n$ ($n \ge 1$) with $p'(0) = 1$. -/
theorem le_sInf_polyInfNorm_of_derivative_eval_zero_of_natDegree_le {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) {n : ℕ} (hn : 1 ≤ n) :
    (L - μ) / (2 * (n : ℝ) ^ 2) * (condRatio μ L ^ (n - 1))⁻¹ ≤
      sInf ((polyInfNorm μ L) '' {p : ℝ[X] | p.natDegree ≤ n ∧ p.derivative.eval 0 = 1}) := by
  obtain ⟨p₀, hp₀_deg, hp₀_deriv⟩ := nonempty_natDegree_eq_and_derivative_eval_zero hn
  refine le_csInf (Set.Nonempty.image _ ⟨p₀, hp₀_deg.le, hp₀_deriv⟩) ?_
  rintro _ ⟨p, ⟨hdeg, hp0⟩, rfl⟩
  exact condRatio_deriv_bound_le_polyInfNorm hμ hμL hn hdeg hp0

end MarkovAndDerivativeNorm

section LayerCake

/-- Layer-cake representation on $\mathbb{R}$ for Lebesgue integrals on a measurable set $A$. -/
theorem lintegral_eq_layer_cake {μ : MeasureTheory.Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ}
    (hA : MeasurableSet A) (hF_mble : Measurable F) (hF_nn : ∀ x ∈ A, 0 ≤ F x) :
    ∫⁻ x in A, ENNReal.ofReal (F x) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {x ∈ A | t < F x} ∂MeasureTheory.volume := by
  have h_ae_nn : 0 ≤ᵐ[μ.restrict A] F := by
    filter_upwards [MeasureTheory.ae_restrict_mem hA] with x hx
    exact hF_nn x hx
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt (μ.restrict A) h_ae_nn hF_mble.aemeasurable]
  refine MeasureTheory.lintegral_congr fun t ↦ ?_
  rw [MeasureTheory.Measure.restrict_apply' hA]
  congr 1
  ext x
  simp [and_comm]

/-- Layer-cake representation on $\mathbb{R}$ for Bochner integrals on a measurable set $A$. -/
theorem integral_eq_layer_cake {μ : MeasureTheory.Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ}
    (hA : MeasurableSet A) (hF_int : MeasureTheory.IntegrableOn F A μ)
    (hF_nn : ∀ x ∈ A, 0 ≤ F x) :
    ∫ x in A, F x ∂μ = ∫ t in Set.Ioi (0 : ℝ), μ.real {x ∈ A | t < F x} := by
  have h_ae_nn : 0 ≤ᵐ[μ.restrict A] F := by
    filter_upwards [MeasureTheory.ae_restrict_mem hA] with x hx
    exact hF_nn x hx
  rw [MeasureTheory.Integrable.integral_eq_integral_meas_lt hF_int h_ae_nn]
  congr 1
  funext t
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply' hA]
  congr 2
  ext x
  simp [and_comm]

end LayerCake

end Papers.arxiv_2607_02053
