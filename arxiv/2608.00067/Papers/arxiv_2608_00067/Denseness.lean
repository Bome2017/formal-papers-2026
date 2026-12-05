module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "On non-symmetric
   $t$-convexity", arXiv:2608.00067 (v1), https://arxiv.org/abs/2608.00067. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_00067/README.md.
-/

public import Papers.arxiv_2608_00067.Criterion
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry and Denseness of $\mathcal{T}$ in $(0, 1)$

This module formalizes Section 3 of Paolo Leonetti, *On non-symmetric $t$-convexity*
(`arXiv:2608.00067v1`), establishing $\frac{1}{2} \in \mathcal{T}$, reflection symmetry
$t \in \mathcal{T} \implies 1 - t \in \mathcal{T}$, denseness of $\mathcal{T}$ in $(0, 1)$ via
the word-polynomial family $p_w \in \mathbb{Z}[X]$ and iterated function system contractions
(`tConvexEquivSet_dense`), explicit membership of $\frac{\sqrt{5} - 1}{2}$ and
$\frac{3 - \sqrt{5}}{2}$ in $\mathcal{T}$, and the concluding open question on algebraic
parameters.

## Main declarations

* `Papers.arxiv_2608_00067.half_mem_tConvexEquivSet`,
  `Papers.arxiv_2608_00067.one_sub_mem_tConvexEquivSet`:
  membership of $\frac{1}{2}$ in $\mathcal{T}$ and symmetry of $\mathcal{T}$ around
  $\frac{1}{2}$.
* `Papers.arxiv_2608_00067.Letter`, `Papers.arxiv_2608_00067.wordPoly`,
  `Papers.arxiv_2608_00067.wordEval`, `Papers.arxiv_2608_00067.phiEval`:
  two-letter alphabet $\{A, B\}$, recursively defined polynomials $p_w \in \mathbb{Z}[X]$, and
  strictly increasing root-defining functions $\Phi_w(x) = p_w(x) + x - 1$.
* `Papers.arxiv_2608_00067.tConvexEquivSet_dense`,
  `Papers.arxiv_2608_00067.Ioo_subset_closure_tConvexEquivSet`:
  denseness of $\mathcal{T}$ in $(0, 1)$.
* `Papers.arxiv_2608_00067.goldenRatioConj_mem_tConvexEquivSet`,
  `Papers.arxiv_2608_00067.one_sub_goldenRatioConj_mem_tConvexEquivSet`:
  explicit quadratic irrationals $\frac{\sqrt{5} - 1}{2} \in \mathcal{T}$ and
  $\frac{3 - \sqrt{5}}{2} \in \mathcal{T}$ arising from the words $BB$ and $BA$.
* `Papers.arxiv_2608_00067.AlgebraicTConvexConjecture`:
  the concluding open question asking whether $\mathcal{T}$ contains every algebraic
  $t \in (0, 1)$.

## Source correspondence

*  (`pales.tex:446`):
  `tConvexEquivSet_dense`, `Ioo_subset_closure_tConvexEquivSet`.
* Section 3 remarks (`pales.tex:436-444`, `553-557`):
  `half_mem_tConvexEquivSet`, `one_sub_mem_tConvexEquivSet`,
  `goldenRatioConj_mem_tConvexEquivSet`, `one_sub_goldenRatioConj_mem_tConvexEquivSet`,
  `AlgebraicTConvexConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2608_00067

/-! ### Symmetry of $\mathcal{T}$ Around $\frac{1}{2}$ -/

/-- $\frac{1}{2} \in \mathcal{T}$. -/
theorem half_mem_tConvexEquivSet : (1 / 2 : ℝ) ∈ tConvexEquivSet :=
  ⟨by norm_num, fun _ hf ↦ Real.tConvex_half_iff_nonSymmTConvex_half.mpr hf⟩

/-- The set $\mathcal{T}$ is symmetric around $\frac{1}{2}$: if $t \in \mathcal{T}$, then
$1 - t \in \mathcal{T}$. -/
theorem one_sub_mem_tConvexEquivSet {t : ℝ} (ht : t ∈ tConvexEquivSet) :
    1 - t ∈ tConvexEquivSet := by
  rcases ht with ⟨⟨ht0, ht1⟩, hmem⟩
  refine ⟨⟨sub_pos.mpr ht1, sub_lt_self 1 ht0⟩, fun f hf ↦ ?_⟩
  have hg : Real.NonSymmTConvex t (fun x ↦ f (-x)) :=
    Real.nonSymmTConvex_one_sub_iff_comp_neg.mp hf
  exact Real.tConvex_one_sub_iff_comp_neg.mpr (hmem _ hg)

/-! ### Word Polynomials $p_w \in \mathbb{Z}[X]$ and Convexity Propagation -/

/-- Two-letter alphabet $\{A, B\}$ indexing the recursive word polynomials $p_w$. -/
inductive Letter : Type
  | A : Letter
  | B : Letter
  deriving DecidableEq

/-- Single-letter polynomial update step: $p \mapsto X p$ for $B$, and
$p \mapsto X + (1 - X) p$ for $A$. -/
noncomputable def wordStep (p : Polynomial ℤ) : Letter → Polynomial ℤ
  | Letter.B => Polynomial.X * p
  | Letter.A => Polynomial.X + (1 - Polynomial.X) * p

/-- The polynomial $p_w \in \mathbb{Z}[X]$ associated with a word $w \in \{A, B\}^{<\mathbb{N}}$,
defined recursively by $p_\emptyset(X) = 1$, $p_{wB}(X) = X p_w(X)$, and
$p_{wA}(X) = X + (1 - X) p_w(X)$. -/
noncomputable def wordPoly (w : List Letter) : Polynomial ℤ :=
  w.foldl wordStep 1

/-- Real evaluation $p_w(x)$ of the word polynomial $p_w \in \mathbb{Z}[X]$. -/
noncomputable def wordEval (w : List Letter) (x : ℝ) : ℝ :=
  Polynomial.aeval x (wordPoly w)

/-- Evaluation of $p_\emptyset$ is identically $1$. -/
@[simp]
theorem wordEval_nil (x : ℝ) : wordEval [] x = 1 := by
  simp [wordEval, wordPoly]

/-- Appending $B$ multiplies $p_w(x)$ by $x$. -/
@[simp]
theorem wordEval_append_B (w : List Letter) (x : ℝ) :
    wordEval (w ++ [Letter.B]) x = x * wordEval w x := by
  simp [wordEval, wordPoly, wordStep, List.foldl_append]

/-- Appending $A$ sends $p_w(x)$ to $x + (1 - x) p_w(x)$. -/
@[simp]
theorem wordEval_append_A (w : List Letter) (x : ℝ) :
    wordEval (w ++ [Letter.A]) x = x + (1 - x) * wordEval w x := by
  simp [wordEval, wordPoly, wordStep, List.foldl_append]

/-- Evaluation of the single-letter word $p_B(x)$ equals $x$. -/
@[simp]
theorem wordEval_singleton_B (x : ℝ) : wordEval [Letter.B] x = x := by
  simpa using wordEval_append_B [] x

/-- For every $x \in [0, 1]$ and every word $w$, $0 \le p_w(x) \le 1$. -/
theorem wordEval_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (w : List Letter) :
    0 ≤ wordEval w x ∧ wordEval w x ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton w l ih =>
    rcases ih with ⟨h0, h1⟩
    cases l with
    | B =>
      rw [wordEval_append_B]
      refine ⟨mul_nonneg hx0 h0, ?_⟩
      nlinarith
    | A =>
      rw [wordEval_append_A]
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith

/-- If $s \in (0, 1)$, $f : \mathbb{R} \to \mathbb{R}$ is non-symmetric $s$-convex, and $a \le b$,
then $f(p_w(s) a + (1 - p_w(s)) b) \le p_w(s) f(a) + (1 - p_w(s)) f(b)$ for every word $w$. -/
theorem nonSymmTConvex_wordEval_combo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : ℝ → ℝ} (hf : Real.NonSymmTConvex s f) (w : List Letter)
    {a b : ℝ} (hab : a ≤ b) :
    f (wordEval w s * a + (1 - wordEval w s) * b) ≤
      wordEval w s * f a + (1 - wordEval w s) * f b := by
  induction w using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton w l ih =>
    obtain ⟨hp0, hp1⟩ := wordEval_mem_Icc hs0.le hs1.le w
    set p : ℝ := wordEval w s
    have hz_le_b : p * a + (1 - p) * b ≤ b := by nlinarith
    have ha_le_z : a ≤ p * a + (1 - p) * b := by nlinarith
    cases l with
    | B =>
      rw [wordEval_append_B]
      have hstep := hf hz_le_b
      have harg : s * (p * a + (1 - p) * b) + (1 - s) * b =
          s * p * a + (1 - s * p) * b := by ring
      rw [harg] at hstep
      have hmul : s * f (p * a + (1 - p) * b) ≤ s * (p * f a + (1 - p) * f b) :=
        mul_le_mul_of_nonneg_left ih hs0.le
      linarith
    | A =>
      rw [wordEval_append_A]
      have hstep := hf ha_le_z
      have harg : s * a + (1 - s) * (p * a + (1 - p) * b) =
          (s + (1 - s) * p) * a + (1 - (s + (1 - s) * p)) * b := by ring
      rw [harg] at hstep
      have hmul : (1 - s) * f (p * a + (1 - p) * b) ≤
          (1 - s) * (p * f a + (1 - p) * f b) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hs1.le)
      linarith

/-- If $s \in (0, 1)$ satisfies $p_w(s) = 1 - s$ for some word $w$, then $s \in \mathcal{T}$. -/
theorem mem_tConvexEquivSet_of_wordEval_eq_one_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (w : List Letter) (hfp : wordEval w s = 1 - s) :
    s ∈ tConvexEquivSet := by
  refine ⟨⟨hs0, hs1⟩, fun f hf x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · exact hf hxy
  · have h := nonSymmTConvex_wordEval_combo hs0 hs1 hf w hyx
    rw [hfp] at h
    have harg1 : (1 - s) * y + (1 - (1 - s)) * x = s * x + (1 - s) * y := by ring
    have harg2 : (1 - s) * f y + (1 - (1 - s)) * f x = s * f x + (1 - s) * f y := by ring
    rwa [harg1, harg2] at h

/-! ### Monotonicity and Unique Root of $\Phi_w(x) = p_w(x) + x - 1$ -/

/-- For every word $w$ beginning with $B$, $p_w(0) = 0$. -/
theorem wordEval_B_cons_zero (σ : List Letter) :
    wordEval (Letter.B :: σ) 0 = 0 := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ l ih =>
    rw [← List.cons_append]
    cases l with
    | B => rw [wordEval_append_B, ih, zero_mul]
    | A => rw [wordEval_append_A, ih]; ring

/-- For every word $w$ beginning with $B$, $p_w(1) = 1$. -/
theorem wordEval_B_cons_one (σ : List Letter) :
    wordEval (Letter.B :: σ) 1 = 1 := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ l ih =>
    rw [← List.cons_append]
    cases l with
    | B => rw [wordEval_append_B, ih, one_mul]
    | A => rw [wordEval_append_A, ih]; ring

/-- For every word $w$ beginning with $B$, $x \mapsto p_w(x)$ is monotone nondecreasing on
$[0, 1]$. -/
theorem monotoneOn_wordEval_B_cons (σ : List Letter) :
    MonotoneOn (wordEval (Letter.B :: σ)) (Set.Icc 0 1) := by
  induction σ using List.reverseRecOn with
  | nil =>
    intro x _ y _ hxy
    simpa using hxy
  | append_singleton σ l ih =>
    intro x hx y hy hxy
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    rw [← List.cons_append]
    obtain ⟨hpx0, hpx1⟩ := wordEval_mem_Icc hx0 hx1 (Letter.B :: σ)
    obtain ⟨hpy0, hpy1⟩ := wordEval_mem_Icc hy0 hy1 (Letter.B :: σ)
    have hmono := ih ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
    cases l with
    | B =>
      rw [wordEval_append_B, wordEval_append_B]
      nlinarith
    | A =>
      rw [wordEval_append_A, wordEval_append_A]
      nlinarith

/-- The auxiliary function $\Phi_w(x) := p_w(x) + x - 1$. -/
noncomputable def phiEval (w : List Letter) (x : ℝ) : ℝ :=
  wordEval w x + x - 1

/-- Continuity of $\Phi_w$. -/
theorem continuous_phiEval (w : List Letter) : Continuous (phiEval w) :=
  ((wordPoly w).continuous_aeval.add continuous_id).sub continuous_const

/-- For every word $w = B \sigma$, $\Phi_w(0) = -1$. -/
theorem phiEval_B_cons_zero (σ : List Letter) : phiEval (Letter.B :: σ) 0 = -1 := by
  simp [phiEval, wordEval_B_cons_zero]

/-- For every word $w = B \sigma$, $\Phi_w(1) = 1$. -/
theorem phiEval_B_cons_one (σ : List Letter) : phiEval (Letter.B :: σ) 1 = 1 := by
  simp [phiEval, wordEval_B_cons_one]

/-- On $[0, 1]$, $\Phi_{B\sigma}$ has slope at least $1$:
$\Phi_{B\sigma}(y) - \Phi_{B\sigma}(x) \ge y - x$ for $0 \le x \le y \le 1$. -/
theorem sub_le_phiEval_sub (σ : List Letter) {x y : ℝ}
    (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    y - x ≤ phiEval (Letter.B :: σ) y - phiEval (Letter.B :: σ) x := by
  have hm := monotoneOn_wordEval_B_cons σ ⟨hx0, hxy.trans hy1⟩ ⟨hx0.trans hxy, hy1⟩ hxy
  dsimp [phiEval]
  linarith

/-- For every word $w = B \sigma$, $\Phi_w$ has a unique zero $t_w \in (0, 1)$, and
$t_w \in \mathcal{T}$ with $|t_w - \alpha| \le |\Phi_w(\alpha)|$ for all $\alpha \in [0, 1]$. -/
theorem exists_unique_root_phiEval (σ : List Letter) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ phiEval (Letter.B :: σ) t = 0 := by
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_phiEval (Letter.B :: σ)).continuousOn
  rw [phiEval_B_cons_zero, phiEval_B_cons_one] at hivt
  obtain ⟨t, ht_icc, ht_zero⟩ := hivt (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [phiEval_B_cons_zero] at ht_zero
    norm_num at ht_zero
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [phiEval_B_cons_one] at ht_zero
    norm_num at ht_zero
  refine ⟨t, ⟨⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩, ht_zero⟩, ?_⟩
  rintro s ⟨hs_ioo, hs_zero⟩
  rcases le_total s t with hst | hts
  · have h1 := sub_le_phiEval_sub σ hs_ioo.1.le ht_icc.2 hst
    linarith
  · have h1 := sub_le_phiEval_sub σ ht_icc.1 hs_ioo.2.le hts
    linarith

/-! ### Contraction Iterated Function System and Denseness of $\mathcal{T}$ -/

/-- One step of the contraction IFS on $[0, 1]$: $B_\alpha(y) = \alpha y$ and
$A_\alpha(y) = \alpha + (1 - \alpha) y$. -/
def ifsStep (α : ℝ) : Letter → ℝ → ℝ
  | Letter.B => fun y ↦ α * y
  | Letter.A => fun y ↦ α + (1 - α) * y

/-- Composition $F_\sigma = F_{\sigma_n} \circ \dots \circ F_{\sigma_1}$ along a word $\sigma$. -/
def ifsMap (α : ℝ) (σ : List Letter) (y : ℝ) : ℝ :=
  σ.foldl (fun acc l ↦ ifsStep α l acc) y

@[simp]
theorem ifsMap_nil (α y : ℝ) : ifsMap α [] y = y := rfl

@[simp]
theorem ifsMap_append_B (α : ℝ) (σ : List Letter) (y : ℝ) :
    ifsMap α (σ ++ [Letter.B]) y = α * ifsMap α σ y := by
  simp [ifsMap, ifsStep, List.foldl_append]

@[simp]
theorem ifsMap_append_A (α : ℝ) (σ : List Letter) (y : ℝ) :
    ifsMap α (σ ++ [Letter.A]) y = α + (1 - α) * ifsMap α σ y := by
  simp [ifsMap, ifsStep, List.foldl_append]

/-- The key identity $p_{B\sigma}(\alpha) = F_\sigma(\alpha)$ connecting word polynomials and
IFS compositions. -/
theorem wordEval_B_cons_eq_ifsMap (α : ℝ) (σ : List Letter) :
    wordEval (Letter.B :: σ) α = ifsMap α σ α := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ l ih =>
    rw [← List.cons_append]
    cases l with
    | B => rw [wordEval_append_B, ifsMap_append_B, ih]
    | A => rw [wordEval_append_A, ifsMap_append_A, ih]

/-- For every $\alpha \in [0, 1]$ and word $\sigma$, $y \mapsto F_\sigma(y)$ is monotone
nondecreasing on $\mathbb{R}$. -/
theorem monotone_ifsMap {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List Letter) :
    Monotone (ifsMap α σ) := by
  induction σ using List.reverseRecOn with
  | nil => exact monotone_id
  | append_singleton σ l ih =>
    intro x y hxy
    have hm := ih hxy
    cases l with
    | B =>
      rw [ifsMap_append_B, ifsMap_append_B]
      exact mul_le_mul_of_nonneg_left hm hα0
    | A =>
      rw [ifsMap_append_A, ifsMap_append_A]
      have h1 : (1 - α) * ifsMap α σ x ≤ (1 - α) * ifsMap α σ y :=
        mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hα1)
      linarith

/-- For every $\alpha \in (0, 1)$ and every $n \in \mathbb{N}$, the intervals $F_\sigma([0, 1])$
for words $\sigma$ of length $n$ cover $[0, 1]$ and each has length at most
$c^n$, where $c = \max\{\alpha, 1 - \alpha\}$. -/
theorem exists_ifsMap_covering {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ σ : List Letter, σ.length = n ∧
      ifsMap α σ 0 ≤ y ∧ y ≤ ifsMap α σ 1 ∧
      ifsMap α σ 1 - ifsMap α σ 0 ≤ (max α (1 - α)) ^ n := by
  let c : ℝ := max α (1 - α)
  have hc_nn : 0 ≤ c := le_trans hα0.le (le_max_left _ _)
  induction n generalizing y with
  | zero =>
    refine ⟨[], rfl, hy0, hy1, ?_⟩
    simp
  | succ k ih =>
    by_cases hya : y ≤ α
    · have hy'0 : 0 ≤ y / α := div_nonneg hy0 hα0.le
      have hy'1 : y / α ≤ 1 := (div_le_one hα0).mpr hya
      obtain ⟨σ, hlen, hlo, hhi, hdiam⟩ := ih hy'0 hy'1
      refine ⟨σ ++ [Letter.B], by simp [hlen], ?_, ?_, ?_⟩
      · rw [ifsMap_append_B]
        have hmul := mul_le_mul_of_nonneg_left hlo hα0.le
        rwa [mul_div_cancel₀ y hα0.ne'] at hmul
      · rw [ifsMap_append_B]
        have hmul := mul_le_mul_of_nonneg_left hhi hα0.le
        rwa [mul_div_cancel₀ y hα0.ne'] at hmul
      · rw [ifsMap_append_B, ifsMap_append_B]
        have hdiff_nn : 0 ≤ ifsMap α σ 1 - ifsMap α σ 0 :=
          sub_nonneg.mpr (monotone_ifsMap hα0.le hα1.le σ zero_le_one)
        calc
          α * ifsMap α σ 1 - α * ifsMap α σ 0
            = α * (ifsMap α σ 1 - ifsMap α σ 0) := by ring
          _ ≤ c * (ifsMap α σ 1 - ifsMap α σ 0) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff_nn
          _ ≤ c * c ^ k := mul_le_mul_of_nonneg_left hdiam hc_nn
          _ = c ^ (k + 1) := by ring
    · push Not at hya
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have hy'0 : 0 ≤ (y - α) / (1 - α) := div_nonneg (sub_nonneg.mpr hya.le) h1α.le
      have hy'1 : (y - α) / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
      obtain ⟨σ, hlen, hlo, hhi, hdiam⟩ := ih hy'0 hy'1
      refine ⟨σ ++ [Letter.A], by simp [hlen], ?_, ?_, ?_⟩
      · rw [ifsMap_append_A]
        have hmul := mul_le_mul_of_nonneg_left hlo h1α.le
        rw [mul_div_cancel₀ (y - α) h1α.ne'] at hmul
        linarith
      · rw [ifsMap_append_A]
        have hmul := mul_le_mul_of_nonneg_left hhi h1α.le
        rw [mul_div_cancel₀ (y - α) h1α.ne'] at hmul
        linarith
      · rw [ifsMap_append_A, ifsMap_append_A]
        have hdiff_nn : 0 ≤ ifsMap α σ 1 - ifsMap α σ 0 :=
          sub_nonneg.mpr (monotone_ifsMap hα0.le hα1.le σ zero_le_one)
        calc
          α + (1 - α) * ifsMap α σ 1 - (α + (1 - α) * ifsMap α σ 0)
            = (1 - α) * (ifsMap α σ 1 - ifsMap α σ 0) := by ring
          _ ≤ c * (ifsMap α σ 1 - ifsMap α σ 0) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff_nn
          _ ≤ c * c ^ k := mul_le_mul_of_nonneg_left hdiam hc_nn
          _ = c ^ (k + 1) := by ring

/-- **Denseness of $\mathcal{T}$ in $(0, 1)$.**
For every $\alpha \in (0, 1)$ and every $\varepsilon > 0$, there exists $t \in \mathcal{T}$ with
$|t - \alpha| < \varepsilon$. -/
theorem tConvexEquivSet_dense {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ tConvexEquivSet, |t - α| < ε := by
  rcases hα with ⟨hα0, hα1⟩
  let c : ℝ := max α (1 - α)
  have hc0 : 0 ≤ c := le_trans hα0.le (le_max_left _ _)
  have hc1 : c < 1 := max_lt hα1 (sub_lt_self 1 hα0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc1
  obtain ⟨σ, _, hlo, hhi, hdiam⟩ :=
    exists_ifsMap_covering hα0 hα1 n (sub_nonneg.mpr hα1.le) (sub_le_self 1 hα0.le)
  have hmono := monotone_ifsMap hα0.le hα1.le σ
  have hFα_lo : ifsMap α σ 0 ≤ ifsMap α σ α := hmono hα0.le
  have hFα_hi : ifsMap α σ α ≤ ifsMap α σ 1 := hmono hα1.le
  have hphi_lt : |phiEval (Letter.B :: σ) α| < ε := by
    dsimp [phiEval]
    rw [wordEval_B_cons_eq_ifsMap, abs_lt]
    constructor <;> linarith
  obtain ⟨t, ⟨ht_ioo, ht_zero⟩, _⟩ := exists_unique_root_phiEval σ
  have ht_mem : t ∈ tConvexEquivSet := by
    refine mem_tConvexEquivSet_of_wordEval_eq_one_sub ht_ioo.1 ht_ioo.2 (Letter.B :: σ) ?_
    dsimp [phiEval] at ht_zero
    linarith
  have hdist : |t - α| ≤ |phiEval (Letter.B :: σ) α| := by
    rcases le_total α t with hαt | htα
    · have h1 := sub_le_phiEval_sub σ hα0.le ht_ioo.2.le hαt
      rw [ht_zero] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hαt)]
      have hneg : phiEval (Letter.B :: σ) α ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith
    · have h1 := sub_le_phiEval_sub σ ht_ioo.1.le hα1.le htα
      rw [ht_zero] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr htα)]
      have hpos : 0 ≤ phiEval (Letter.B :: σ) α := by linarith
      rw [abs_of_nonneg hpos]
      linarith
  exact ⟨t, ht_mem, lt_of_le_of_lt hdist hphi_lt⟩

/-- Topological closure form of Proposition `\ref{prop:denseness}`:
$(0, 1) \subseteq \overline{\mathcal{T}}$. -/
theorem Ioo_subset_closure_tConvexEquivSet :
    Set.Ioo (0 : ℝ) 1 ⊆ closure tConvexEquivSet := by
  intro α hα
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, hdist⟩ := tConvexEquivSet_dense hα hε
  refine ⟨t, ht, ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact hdist

/-! ### Explicit Quadratic Irrationals in $\mathcal{T}$ and Concluding Open Question -/

/-- For the word $w = BB$, $p_{BB}(x) = x^2$. -/
theorem wordEval_BB (x : ℝ) : wordEval [Letter.B, Letter.B] x = x ^ 2 := by
  have h : [Letter.B, Letter.B] = [Letter.B] ++ [Letter.B] := rfl
  rw [h, wordEval_append_B, wordEval_singleton_B]
  ring

/-- The conjugate golden ratio $\frac{\sqrt{5} - 1}{2}$ belongs to $\mathcal{T}$
(arising from the word $w = BB$). -/
theorem goldenRatioConj_mem_tConvexEquivSet :
    (Real.sqrt 5 - 1) / 2 ∈ tConvexEquivSet := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine mem_tConvexEquivSet_of_wordEval_eq_one_sub
    (by linarith) (by linarith) [Letter.B, Letter.B] ?_
  rw [wordEval_BB]
  nlinarith

/-- The symmetric partner $\frac{3 - \sqrt{5}}{2} = 1 - \frac{\sqrt{5} - 1}{2}$ belongs to
$\mathcal{T}$ (arising from the word $w = BA$). -/
theorem one_sub_goldenRatioConj_mem_tConvexEquivSet :
    (3 - Real.sqrt 5) / 2 ∈ tConvexEquivSet := by
  have h : (3 - Real.sqrt 5) / 2 = 1 - (Real.sqrt 5 - 1) / 2 := by ring
  rw [h]
  exact one_sub_mem_tConvexEquivSet goldenRatioConj_mem_tConvexEquivSet

/-- **Concluding Open Question (`pales.tex:555-557`).**
Does $\mathcal{T}$ contain every algebraic number $t \in (0, 1)$ over $\mathbb{Q}$? -/
def AlgebraicTConvexConjecture : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsAlgebraic ℚ t → t ∈ tConvexEquivSet

end Papers.arxiv_2608_00067
