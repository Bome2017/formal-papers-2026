module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01637.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Butterfly $\ell_p$ Operator Norms, Clarkson Equality Analysis, and Layer Norm Propagation

Formalizes Sections 3.2 and 4 together with Appendix B of Gorgi Pavlov, *The Banach-Butterfly
Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions*
(`arXiv:2605.01637v1`), proved under standard Lean axioms on canonical `PiLp` and
`ContinuousLinearMap` carriers:

- Scalar Clarkson inequalities for $1 \le p \le 2$ and $2 \le p < \infty$, together with complete
  equality-case characterizations for $1 \le p < 2$ and $2 < p < \infty$.
- Exact $\ell_p \to \ell_p$ operator norm $\|A\|_{p \to p} = \max(2^{1/p}, 2^{1 - 1/p})$ of the
  $2 \times 2$ butterfly operator across the entire range $1 \le p \le \infty$, including endpoints
  $p \in \{1, 2, \infty\}$ and real-exponent specializations.
- Inverse butterfly operator $A^{-1} = \frac{1}{2} A$ and exact contraction norm
  $\|A^{-1}\|_{p \to p} = 2^{-1 + 1/p} = 2^{-(p-1)/p}$ on $p \in [1, 2]$, yielding
  $2^{-\mathrm{Inf}_\ell(f)/(1 + \mathrm{Inf}_\ell(f))}$ at $p_\ell = 1 + \mathrm{Inf}_\ell(f)$.
- Sparse $2^n$-dimensional butterfly layer operators $B_\ell$ and $B_\ell^{-1}$ on `PiLp`, exact
  operator-norm preservation $\|B_\ell\|_{p \to p} = \|A\|_{p \to p}$ and
  $\|B_\ell^{-1}\|_{p \to p} = \|A^{-1}\|_{p \to p}$, unconditional norm propagation
  $\|B_\ell^{-1} v\|_{p_\ell} \le 2^{-\mathrm{Inf}_\ell(f)/(1 + \mathrm{Inf}_\ell(f))}
  \|v\|_{p_\ell}$, and the pair cancellation ratio $\rho(a, b)$ and layer cancellation index
  $\rho_\ell$.

## Main declarations

- `Papers.arxiv_2605_01637.clarkson_le_two_mul`,
  `Papers.arxiv_2605_01637.clarkson_le_two_mul_eq_iff`,
  `Papers.arxiv_2605_01637.clarkson_le_two_rpow_sub_one`,
  `Papers.arxiv_2605_01637.clarkson_two_mul_le`,
  `Papers.arxiv_2605_01637.clarkson_lower_strict_at_equal_nonzero`,
  `Papers.arxiv_2605_01637.clarkson_two_mul_le_eq_iff`,
  `Papers.arxiv_2605_01637.clarkson_upper_eq_iff`.
- `Papers.arxiv_2605_01637.butterflyCLM`, `Papers.arxiv_2605_01637.norm_butterflyCLM`,
  `Papers.arxiv_2605_01637.norm_butterflyCLM_of_le_two`,
  `Papers.arxiv_2605_01637.norm_butterflyCLM_of_two_le`,
  `Papers.arxiv_2605_01637.butterflyRealCLM`, `Papers.arxiv_2605_01637.norm_butterflyRealCLM`.
- `Papers.arxiv_2605_01637.butterflyInvMatrix`, `Papers.arxiv_2605_01637.butterflyInvCLM`,
  `Papers.arxiv_2605_01637.norm_butterflyInvCLM_of_le_two`,
  `Papers.arxiv_2605_01637.butterflyInvRealCLM`,
  `Papers.arxiv_2605_01637.norm_butterflyInvRealCLM_of_mem_Icc`,
  `Papers.arxiv_2605_01637.norm_butterflyInvRealCLM_bbtExp`.
- `Papers.arxiv_2605_01637.butterflyLayerCLM`,
  `Papers.arxiv_2605_01637.butterflyLayerInvCLM`,
  `Papers.arxiv_2605_01637.norm_butterflyLayerCLM`,
  `Papers.arxiv_2605_01637.norm_butterflyLayerInvCLM`,
  `Papers.arxiv_2605_01637.butterflyLayerInvRealCLM`,
  `Papers.arxiv_2605_01637.butterflyLayerInv_norm_le_bbt`,
  `Papers.arxiv_2605_01637.pairCancellation`,
  `Papers.arxiv_2605_01637.layerCancellationIndex`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Appendix B (`\label{app:clarkson}`, L912–923): `clarkson_le_two_mul`,
    `clarkson_le_two_mul_eq_of_mul_eq_zero`, `clarkson_le_two_mul_eq_iff`,
    `clarkson_le_two_rpow_sub_one`, `clarkson_two_mul_le`,
    `clarkson_lower_strict_at_equal_nonzero`, `clarkson_two_mul_le_eq_iff`,
    `clarkson_upper_eq_iff`.
  - Section 3.2, Lemma 3.2 (`\label{lem:butterfly_norm}`, L192–223): `butterflyCLM`,
    `norm_butterflyCLM`, `norm_butterflyCLM_of_le_two`, `norm_butterflyCLM_of_two_le`,
    `norm_butterflyCLM_one`, `norm_butterflyCLM_two`, `norm_butterflyCLM_top`, `butterflyRealCLM`,
    `norm_butterflyRealCLM`, `norm_butterflyRealCLM_of_mem_Icc`, `norm_butterflyRealCLM_of_two_le`.
  - Section 3.2, Lemma 3.3 & Remark (`\label{lem:contraction}`, L225–244): `butterflyInvMatrix`,
    `butterflyInvCLM`, `norm_butterflyInvCLM_of_le_two`, `norm_butterflyInvCLM_one`,
    `norm_butterflyInvCLM_two`, `butterflyInvRealCLM`, `norm_butterflyInvRealCLM_of_mem_Icc`,
    `norm_butterflyInvRealCLM_bbtExp`.
  - Section 4, Lemma 4.1 (`\label{lem:norm_prop}`, L336–343): `butterflyLayerCLM`,
    `butterflyLayerInvCLM`, `norm_butterflyLayerCLM`, `norm_butterflyLayerInvCLM`,
    `butterflyLayerInvRealCLM`, `butterflyLayerInvRealCLM_norm_le`,
    `norm_butterflyLayerInvRealCLM_bbtExp`, `butterflyLayerInv_norm_le_bbt`.
  - Section 4, Definition 4.2 (`\label{def:cancellation}`, L347–360): `pairCancellation`,
    `pairCancellation_zero_one_zero`, `pairCancellation_one_zero`, `pairCancellation_one_one`,
    `pairCancellation_one_neg_one`, `pairCancellation_mem_Icc`, `layerCancellationIndex`,
    `layerCancellationIndex_mem_Icc`.

## Formalization Notes

- Appendix B (`\label{app:clarkson}`, `bbt_paper.tex:919, 922`): For $2 < p < \infty$, the lower
  Clarkson inequality $|a + b|^p + |a - b|^p \ge 2(|a|^p + |b|^p)$ attains equality iff $ab = 0$,
  not at $|a| = |b|$: at $a = b = 2^{-1/p}$ (`clarkson_lower_strict_at_equal_nonzero`), the left
  side equals $2^{p - 1}$ while the right side equals $2 < 2^{p - 1}$. Equality iff $|a| = |b|$
  (`clarkson_upper_eq_iff`) belongs to the upper Clarkson inequality
  $|a + b|^p + |a - b|^p \le 2^{p - 1}(|a|^p + |b|^p)$ governing $\|A\|_{p \to p} = 2^{1 - 1/p}$,
  while equality in the lower inequality is characterized by `clarkson_two_mul_le_eq_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01637

open scoped BigOperators ENNReal NNReal
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true)

/-! ### Appendix B: Scalar Clarkson Inequalities and Equality Characterizations -/

private lemma abs_rpow_eq_sq_rpow_half {p : ℝ} (x : ℝ) :
    |x| ^ p = (x ^ 2) ^ (p / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

private lemma clarkson_eq_two_mul_of_pos {p : ℝ} (hp0 : 0 < p) {a b : ℝ} (hab : a * b = 0) :
    |a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p) := by
  rcases mul_eq_zero.mp hab with rfl | rfl <;> simp [Real.zero_rpow hp0.ne', two_mul]

/-- **First scalar Clarkson inequality** ($1 \le p \le 2$):
$|a + b|^p + |a - b|^p \le 2(|a|^p + |b|^p)$ for all $a, b \in \mathbb{R}$. -/
theorem clarkson_le_two_mul {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p) := by
  have hr0 : 0 ≤ p / 2 := by linarith
  have hr1 : p / 2 ≤ 1 := by linarith
  have hc := (Real.concaveOn_rpow hr0 hr1).2
    (Set.mem_Ici.mpr (sq_nonneg (a + b))) (Set.mem_Ici.mpr (sq_nonneg (a - b)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hpar : (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 = a ^ 2 + b ^ 2 := by ring
  rw [hpar] at hc
  have hsub : (a ^ 2 + b ^ 2) ^ (p / 2) ≤ (a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2) :=
    Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b) hr0 hr1
  rw [abs_rpow_eq_sq_rpow_half (a + b), abs_rpow_eq_sq_rpow_half (a - b),
    abs_rpow_eq_sq_rpow_half a, abs_rpow_eq_sq_rpow_half b]
  linarith

/-- Whenever $ab = 0$ and $1 \le p$, equality $|a + b|^p + |a - b|^p = 2(|a|^p + |b|^p)$ holds. -/
theorem clarkson_le_two_mul_eq_of_mul_eq_zero {p : ℝ} (hp1 : 1 ≤ p) {a b : ℝ}
    (hab : a * b = 0) :
    |a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p) :=
  clarkson_eq_two_mul_of_pos (zero_lt_one.trans_le hp1) hab

/-- For $1 \le p < 2$, equality in $|a + b|^p + |a - b|^p \le 2(|a|^p + |b|^p)$ holds if and only
if $ab = 0$. -/
theorem clarkson_le_two_mul_eq_iff {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p) ↔ a * b = 0 := by
  refine ⟨fun heq ↦ ?_, clarkson_le_two_mul_eq_of_mul_eq_zero hp1⟩
  by_contra hab
  have hne : (a + b) ^ 2 ≠ (a - b) ^ 2 := fun hsq ↦ hab <| by
    have hdiff : 4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2 := by ring
    linarith
  have hr0 : 0 < p / 2 := by linarith
  have hr1 : p / 2 < 1 := by linarith
  have hsc := (Real.strictConcaveOn_rpow hr0 hr1).2
    (Set.mem_Ici.mpr (sq_nonneg (a + b))) (Set.mem_Ici.mpr (sq_nonneg (a - b))) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have hpar : (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 = a ^ 2 + b ^ 2 := by ring
  rw [hpar] at hsc
  have hsub : (a ^ 2 + b ^ 2) ^ (p / 2) ≤ (a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2) :=
    Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b) hr0.le hr1.le
  rw [abs_rpow_eq_sq_rpow_half (a + b), abs_rpow_eq_sq_rpow_half (a - b),
    abs_rpow_eq_sq_rpow_half a, abs_rpow_eq_sq_rpow_half b] at heq
  linarith

/-- **Upper scalar Clarkson inequality** ($2 \le p < \infty$):
$|a + b|^p + |a - b|^p \le 2^{p - 1}(|a|^p + |b|^p)$ for all $a, b \in \mathbb{R}$. -/
theorem clarkson_le_two_rpow_sub_one {p : ℝ} (hp2 : 2 ≤ p) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  simpa [Real.norm_eq_abs] using TauCeti.norm_add_rpow_add_norm_sub_rpow_le (E := ℝ) hp2 a b

private lemma clarkson_dual_identity {p : ℝ} (a b : ℝ) :
    (2 : ℝ) ^ (p - 1) * (|(a + b) / 2| ^ p + |(a - b) / 2| ^ p) =
      (1 / 2 : ℝ) * (|a + b| ^ p + |a - b| ^ p) := by
  have hdiv : ∀ x : ℝ, |x / 2| ^ p = |x| ^ p / (2 : ℝ) ^ p := fun x ↦ by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, Real.div_rpow (abs_nonneg x) two_pos.le]
  have hpow : (2 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p = 1 / 2 := by
    rw [← Real.rpow_sub two_pos, show p - 1 - p = -1 by ring]
    norm_num [Real.rpow_neg_one]
  rw [hdiv, hdiv, ← add_div, mul_div_left_comm, hpow]
  ring

/-- **Lower scalar Clarkson inequality** ($2 \le p < \infty$):
$2(|a|^p + |b|^p) \le |a + b|^p + |a - b|^p$ for all $a, b \in \mathbb{R}$. -/
theorem clarkson_two_mul_le {p : ℝ} (hp2 : 2 ≤ p) (a b : ℝ) :
    2 * (|a| ^ p + |b| ^ p) ≤ |a + b| ^ p + |a - b| ^ p := by
  have hu := clarkson_le_two_rpow_sub_one hp2 ((a + b) / 2) ((a - b) / 2)
  have hsum : (a + b) / 2 + (a - b) / 2 = a := by ring
  have hsub : (a + b) / 2 - (a - b) / 2 = b := by ring
  rw [hsum, hsub, clarkson_dual_identity] at hu
  linarith

/-- **Strict inequality in the lower Clarkson bound at equal nonzero magnitudes**: for every
$p > 2$, at $a = b = 2^{-1/p} > 0$, $2(|a|^p + |a|^p) = 2$ while
$|a + a|^p + |a - a|^p = 2^{p - 1} > 2$, so equality in
$2(|a|^p + |b|^p) \le |a + b|^p + |a - b|^p$ fails along $|a| = |b| \neq 0$. -/
theorem clarkson_lower_strict_at_equal_nonzero {p : ℝ} (hp2 : 2 < p) :
    let a := (2 : ℝ) ^ (-1 / p)
    0 < a ∧ 2 * (|a| ^ p + |a| ^ p) = 2 ∧
      |a + a| ^ p + |a - a| ^ p = (2 : ℝ) ^ (p - 1) ∧
      2 * (|a| ^ p + |a| ^ p) < |a + a| ^ p + |a - a| ^ p := by
  dsimp only
  set a := (2 : ℝ) ^ (-1 / p)
  have hp0 : p ≠ 0 := by linarith
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hap : |a| ^ p = 1 / 2 := by
    rw [abs_of_pos ha_pos, ← Real.rpow_mul two_pos.le, neg_div, neg_mul, div_mul_cancel₀ 1 hp0]
    norm_num [Real.rpow_neg_one]
  have hrhs : 2 * (|a| ^ p + |a| ^ p) = 2 := by rw [hap]; norm_num
  have hlhs : |a + a| ^ p + |a - a| ^ p = (2 : ℝ) ^ (p - 1) := by
    have h2a : |a + a| = 2 * |a| := by
      rw [← two_mul, abs_of_pos (by positivity), abs_of_pos ha_pos]
    rw [sub_self, abs_zero, Real.zero_rpow hp0, add_zero, h2a,
      Real.mul_rpow two_pos.le (abs_nonneg a), hap,
      show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one],
      ← Real.rpow_add two_pos, sub_eq_add_neg]
  have hlt : (2 : ℝ) < (2 : ℝ) ^ (p - 1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < p - 1)
  exact ⟨ha_pos, hrhs, hlhs, by linarith⟩

/-- **Sharp equality characterization for the upper Clarkson inequality** ($2 < p < \infty$):
$|a + b|^p + |a - b|^p = 2^{p - 1}(|a|^p + |b|^p)$ holds if and only if $|a| = |b|$. -/
theorem clarkson_upper_eq_iff {p : ℝ} (hp2 : 2 < p) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) ↔ |a| = |b| := by
  have hp0 : p ≠ 0 := by linarith
  refine ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩
  · by_contra hab
    have hsq_ne : a ^ 2 ≠ b ^ 2 := fun hsq ↦ hab <| by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
    have hr1 : 1 < p / 2 := by linarith
    have hstep1 : ((a + b) ^ 2) ^ (p / 2) + ((a - b) ^ 2) ^ (p / 2) ≤
        ((a + b) ^ 2 + (a - b) ^ 2) ^ (p / 2) :=
      Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hr1.le
    have hpar : (a + b) ^ 2 + (a - b) ^ 2 = 4 * ((1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) := by
      ring
    have h4 : (4 : ℝ) ^ (p / 2) = (2 : ℝ) ^ p := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    have hsc := (strictConvexOn_rpow hr1).2
      (Set.mem_Ici.mpr (sq_nonneg a)) (Set.mem_Ici.mpr (sq_nonneg b)) hsq_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
    have h2p_half : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one],
        ← Real.rpow_add two_pos, sub_eq_add_neg]
    have hmid_nn : 0 ≤ (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by positivity
    rw [hpar, Real.mul_rpow (by norm_num) hmid_nn, h4] at hstep1
    have hstep2 : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) ^ (p / 2) <
        (2 : ℝ) ^ (p - 1) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) := by
      calc
        (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) ^ (p / 2) <
            (2 : ℝ) ^ p *
              ((1 / 2 : ℝ) * (a ^ 2) ^ (p / 2) + (1 / 2 : ℝ) * (b ^ 2) ^ (p / 2)) :=
          mul_lt_mul_of_pos_left hsc h2p_pos
        _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) := by ring
        _ = (2 : ℝ) ^ (p - 1) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) := by rw [h2p_half]
    rw [abs_rpow_eq_sq_rpow_half (a + b), abs_rpow_eq_sq_rpow_half (a - b),
      abs_rpow_eq_sq_rpow_half a, abs_rpow_eq_sq_rpow_half b] at heq
    linarith
  · have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      calc
        (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by simp
        _ = (2 : ℝ) ^ p := by rw [← Real.rpow_add two_pos]; ring_nf
    rcases abs_eq_abs.mp hab with rfl | rfl
    · have h2a : |a + a| ^ p = (2 : ℝ) ^ p * |a| ^ p := by
        rw [← two_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
          Real.mul_rpow two_pos.le (abs_nonneg a)]
      rw [sub_self, abs_zero, Real.zero_rpow hp0, add_zero, h2a]
      calc
        (2 : ℝ) ^ p * |a| ^ p = ((2 : ℝ) ^ (p - 1) * 2) * |a| ^ p := by rw [h2p]
        _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |a| ^ p) := by ring
    · have h2b : |-b - b| ^ p = (2 : ℝ) ^ p * |b| ^ p := by
        rw [show -b - b = -(2 * b) by ring, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
          Real.mul_rpow two_pos.le (abs_nonneg b)]
      rw [neg_add_cancel, abs_zero, Real.zero_rpow hp0, zero_add, abs_neg, h2b]
      calc
        (2 : ℝ) ^ p * |b| ^ p = ((2 : ℝ) ^ (p - 1) * 2) * |b| ^ p := by rw [h2p]
        _ = (2 : ℝ) ^ (p - 1) * (|b| ^ p + |b| ^ p) := by ring

/-- **Sharp equality characterization for the lower Clarkson inequality** ($2 < p < \infty$):
$|a + b|^p + |a - b|^p = 2(|a|^p + |b|^p)$ holds if and only if $ab = 0$. -/
theorem clarkson_two_mul_le_eq_iff {p : ℝ} (hp2 : 2 < p) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p) ↔ a * b = 0 := by
  refine ⟨fun heq ↦ ?_, clarkson_eq_two_mul_of_pos (by linarith)⟩
  have hsum : (a + b) / 2 + (a - b) / 2 = a := by ring
  have hsub : (a + b) / 2 - (a - b) / 2 = b := by ring
  have hdual : |((a + b) / 2) + ((a - b) / 2)| ^ p + |((a + b) / 2) - ((a - b) / 2)| ^ p =
      (2 : ℝ) ^ (p - 1) * (|(a + b) / 2| ^ p + |(a - b) / 2| ^ p) := by
    rw [hsum, hsub, clarkson_dual_identity]
    linarith
  have habs := (clarkson_upper_eq_iff hp2 ((a + b) / 2) ((a - b) / 2)).mp hdual
  simp only [abs_div, show |(2 : ℝ)| = 2 by norm_num] at habs
  have habs2 : |a + b| = |a - b| := by linarith
  have hsq : (a + b) ^ 2 = (a - b) ^ 2 := by rw [← sq_abs (a + b), ← sq_abs (a - b), habs2]
  have hdiff : 4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2 := by ring
  linarith

/-! ### Section 3.2, Lemma 3.2: Butterfly $\ell_p$ Operator Norm -/

/-- Continuous linear operator $A : \ell_p(\mathrm{Fin}\,2) \to \ell_p(\mathrm{Fin}\,2)$ induced by
`butterflyMatrix` ($A(v_0, v_1) = (v_0 + v_1, v_0 - v_1)$). -/
def butterflyCLM (p : ℝ≥0∞) :
    PiLp p (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 ↦ ℝ) where
  toFun v := WithLp.toLp p (butterflyMatrix.mulVec v.ofLp)
  map_add' u v := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec_smul]
  cont := by
    refine (PiLp.continuous_toLp p (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := PiLp.continuous_apply p (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply p (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop

lemma butterflyCLM_def (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    butterflyCLM p v = WithLp.toLp p (butterflyMatrix.mulVec v.ofLp) := by rfl

lemma butterflyCLM_apply_eq_mulVec (p : ℝ≥0∞)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyCLM p v i = (butterflyMatrix.mulVec v.ofLp) i := by rfl

@[simp, grind =] lemma butterflyCLM_apply (p : ℝ≥0∞)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyCLM p v i = if i = 0 then v 0 + v 1 else v 0 - v 1 := by
  fin_cases i <;>
    simp [butterflyCLM_apply_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]

lemma butterflyCLM_apply_zero (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    butterflyCLM p v 0 = v 0 + v 1 := by simp

lemma butterflyCLM_apply_one (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    butterflyCLM p v 1 = v 0 - v 1 := by simp

private lemma piLp_fin2_norm_eq {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    ‖v‖ = (|v 0| ^ p.toReal + |v 1| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Butterfly $\ell_p$ operator norm for $1 \le p \le 2$**: $\|A\|_{p \to p} = 2^{1/p}$. -/
theorem norm_butterflyCLM_of_le_two (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ‖butterflyCLM p‖ = (2 : ℝ) ^ (p⁻¹).toReal := by
  have hpt : p ≠ ⊤ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  rcases p.dichotomy with rfl | hq1
  · exact absurd rfl hpt
  · have hq2 : p.toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp2
    have hq_pos : 0 < p.toReal := zero_lt_one.trans_le hq1
    have hinv : (p⁻¹).toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [hinv]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [piLp_fin2_norm_eq hq_pos, piLp_fin2_norm_eq hq_pos, butterflyCLM_apply_zero,
        butterflyCLM_apply_one, ← Real.mul_rpow two_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (clarkson_le_two_mul hq1 hq2 (v 0) (v 1))
        (by positivity)
    · let e₀ : PiLp p (fun _ : Fin 2 ↦ ℝ) := PiLp.single p 0 1
      have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
      have he0_img : ‖butterflyCLM p e₀‖ = (2 : ℝ) ^ (1 / p.toReal) := by
        rw [piLp_fin2_norm_eq hq_pos, butterflyCLM_apply_zero, butterflyCLM_apply_one]
        simp [e₀, Real.one_rpow, one_add_one_eq_two]
      have hle := (butterflyCLM p).le_opNorm e₀
      rw [he0_norm, mul_one, he0_img] at hle
      exact hle

/-- **Butterfly $\ell_\infty$ operator norm**: $\|A\|_{\infty \to \infty} = 2$. -/
theorem norm_butterflyCLM_top : ‖butterflyCLM ⊤‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    fin_cases i
    · simp only [Fin.zero_eta, butterflyCLM_apply_zero, Real.norm_eq_abs]
      linarith [abs_add_le (v 0) (v 1)]
    · simp only [Fin.mk_one, butterflyCLM_apply_one, Real.norm_eq_abs]
      linarith [abs_sub (v 0) (v 1)]
  · let u : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ (fun _ ↦ 1)
    have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_eq_ciSup]
    have hu_img : (2 : ℝ) ≤ ‖butterflyCLM ⊤ u‖ := by
      have h0 := PiLp.norm_apply_le (butterflyCLM ⊤ u) 0
      simp only [u, butterflyCLM_apply_zero, Real.norm_eq_abs] at h0
      norm_num at h0
      exact h0
    have hle := (butterflyCLM ⊤).le_opNorm u
    rw [hu_norm, mul_one] at hle
    linarith

/-- **Butterfly $\ell_p$ operator norm for $2 \le p \le \infty$**:
$\|A\|_{p \to p} = 2^{1 - 1/p}$. -/
theorem norm_butterflyCLM_of_two_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ‖butterflyCLM p‖ = (2 : ℝ) ^ (1 - (p⁻¹).toReal) := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp [norm_butterflyCLM_top]
  · have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
    have hq_pos : 0 < p.toReal := by linarith
    have hinv : (p⁻¹).toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [hinv]
    have hexp : (2 : ℝ) ^ (1 - 1 / p.toReal) = ((2 : ℝ) ^ (p.toReal - 1)) ^ (1 / p.toReal) := by
      rw [← Real.rpow_mul two_pos.le]
      congr 1
      field_simp [hq_pos.ne']
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [piLp_fin2_norm_eq hq_pos, piLp_fin2_norm_eq hq_pos, butterflyCLM_apply_zero,
        butterflyCLM_apply_one, hexp, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (clarkson_le_two_rpow_sub_one hq2 (v 0) (v 1))
        (by positivity)
    · let a := (2 : ℝ) ^ (- (1 / p.toReal))
      let u : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p (fun _ ↦ a)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
      have ha_q : a ^ p.toReal = 1 / 2 := by
        dsimp only [a]
        rw [← Real.rpow_mul two_pos.le, neg_mul, one_div_mul_cancel hq_pos.ne']
        norm_num [Real.rpow_neg_one]
      have hu_norm : ‖u‖ = 1 := by
        rw [piLp_fin2_norm_eq hq_pos]
        change (|a| ^ p.toReal + |a| ^ p.toReal) ^ (1 / p.toReal) = 1
        rw [abs_of_pos ha_pos, ha_q]
        norm_num
      have hu_img : ‖butterflyCLM p u‖ = (2 : ℝ) ^ (1 - 1 / p.toReal) := by
        rw [piLp_fin2_norm_eq hq_pos, butterflyCLM_apply_zero, butterflyCLM_apply_one]
        change (|a + a| ^ p.toReal + |a - a| ^ p.toReal) ^ (1 / p.toReal) =
          (2 : ℝ) ^ (1 - 1 / p.toReal)
        have h2u : |a + a| = (2 : ℝ) ^ (1 - 1 / p.toReal) := by
          rw [← two_mul, abs_of_pos (by positivity)]
          dsimp only [a]
          calc
            (2 : ℝ) * (2 : ℝ) ^ (- (1 / p.toReal)) =
                (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (- (1 / p.toReal)) := by simp
            _ = (2 : ℝ) ^ (1 - 1 / p.toReal) := by
                rw [← Real.rpow_add two_pos, sub_eq_add_neg]
        rw [sub_self, abs_zero, Real.zero_rpow hq_pos.ne', add_zero, h2u,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      have hle := (butterflyCLM p).le_opNorm u
      rw [hu_norm, mul_one, hu_img] at hle
      exact hle

/-- **Butterfly $\ell_p$ operator norm**: for all $1 \le p \le \infty$,
$\|A\|_{p \to p} = \max(2^{1/p}, 2^{1 - 1/p})$. -/
theorem norm_butterflyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖butterflyCLM p‖ = max ((2 : ℝ) ^ (p⁻¹).toReal) ((2 : ℝ) ^ (1 - (p⁻¹).toReal)) := by
  rcases le_total p 2 with hp2 | hp2
  · rw [norm_butterflyCLM_of_le_two p hp2, eq_comm, max_eq_left_iff]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hinv_ge : (1 / 2 : ℝ) ≤ (p⁻¹).toReal := by
      have hle : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2
      have htr := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp0) hle
      simpa [ENNReal.toReal_inv] using htr
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rw [norm_butterflyCLM_of_two_le p hp2, eq_comm, max_eq_right_iff]
    have hinv_le : (p⁻¹).toReal ≤ 1 / 2 := by
      have hle : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp2
      have htr := ENNReal.toReal_mono (by norm_num) hle
      simpa [ENNReal.toReal_inv] using htr
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- **Butterfly $\ell_1$ operator norm**: $\|A\|_{1 \to 1} = 2$. -/
theorem norm_butterflyCLM_one : ‖butterflyCLM 1‖ = 2 := by
  simpa using norm_butterflyCLM_of_le_two 1 (by norm_num)

/-- **Butterfly $\ell_2$ operator norm**: $\|A\|_{2 \to 2} = \sqrt{2}$. -/
theorem norm_butterflyCLM_two : ‖butterflyCLM 2‖ = Real.sqrt 2 := by
  rw [norm_butterflyCLM_of_le_two 2 le_rfl, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow, one_div]

/-- Real-exponent $2 \times 2$ butterfly operator on $\ell_p(\mathrm{Fin}\,2)$. -/
def butterflyRealCLM (p : ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ) →L[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ) :=
  butterflyCLM (ENNReal.ofReal p)

lemma butterflyRealCLM_def (p : ℝ) :
    butterflyRealCLM p = butterflyCLM (ENNReal.ofReal p) := by rfl

@[simp, grind =] lemma butterflyRealCLM_apply (p : ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyRealCLM p v i = if i = 0 then v 0 + v 1 else v 0 - v 1 :=
  butterflyCLM_apply (ENNReal.ofReal p) v i

private lemma inv_ofReal_toReal {p : ℝ} (hp : 1 ≤ p) :
    ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), one_div]

/-- Real-exponent butterfly operator norm: for $p \ge 1$,
$\|A\|_{p \to p} = \max(2^{1/p}, 2^{1 - 1/p})$. -/
theorem norm_butterflyRealCLM {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖butterflyRealCLM p‖ = max ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 - 1 / p)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [butterflyRealCLM_def, inv_ofReal_toReal hp] using
    norm_butterflyCLM (ENNReal.ofReal p)

/-- Real-exponent butterfly operator norm on $p \in [1, 2]$: $\|A\|_{p \to p} = 2^{1/p}$. -/
theorem norm_butterflyRealCLM_of_mem_Icc {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ‖butterflyRealCLM p‖ = (2 : ℝ) ^ (1 / p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hp2' : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp2
  simpa only [butterflyRealCLM_def, inv_ofReal_toReal hp1] using
    norm_butterflyCLM_of_le_two (ENNReal.ofReal p) hp2'

/-- Real-exponent butterfly operator norm on $p \ge 2$: $\|A\|_{p \to p} = 2^{1 - 1/p}$. -/
theorem norm_butterflyRealCLM_of_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ‖butterflyRealCLM p‖ = (2 : ℝ) ^ (1 - 1 / p) := by
  have hp1 : 1 ≤ p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hp2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp2
  simpa only [butterflyRealCLM_def, inv_ofReal_toReal hp1] using
    norm_butterflyCLM_of_two_le (ENNReal.ofReal p) hp2'

/-! ### Section 3.2, Lemma 3.3 & Remark: Inverse Butterfly Contraction -/

/-- Inverse $2 \times 2$ butterfly matrix $A^{-1} = \frac{1}{2} A$. -/
def butterflyInvMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • butterflyMatrix

lemma butterflyInvMatrix_def :
    butterflyInvMatrix = (1 / 2 : ℝ) • butterflyMatrix := by rfl

@[simp, grind =] lemma butterflyInvMatrix_apply (i j : Fin 2) :
    butterflyInvMatrix i j = (1 / 2 : ℝ) * (if i = 1 ∧ j = 1 then -1 else 1) := by
  simp [butterflyInvMatrix_def]

/-- Left-inverse identity $A^{-1} A = I_2$. -/
@[simp] theorem butterflyInvMatrix_mul_butterflyMatrix :
    butterflyInvMatrix * butterflyMatrix = 1 := by
  rw [butterflyInvMatrix_def, Matrix.smul_mul, butterflyMatrix_mul_self, smul_smul]
  norm_num

/-- Right-inverse identity $A A^{-1} = I_2$. -/
@[simp] theorem butterflyMatrix_mul_butterflyInvMatrix :
    butterflyMatrix * butterflyInvMatrix = 1 := by
  rw [butterflyInvMatrix_def, Matrix.mul_smul, butterflyMatrix_mul_self, smul_smul]
  norm_num

/-- Inverse $2 \times 2$ butterfly continuous linear operator $A^{-1} = \frac{1}{2} A$ on
$\ell_p(\mathrm{Fin}\,2)$. -/
def butterflyInvCLM (p : ℝ≥0∞) :
    PiLp p (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 ↦ ℝ) where
  toFun v := WithLp.toLp p (butterflyInvMatrix.mulVec v.ofLp)
  map_add' u v := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec_smul]
  cont := by
    refine (PiLp.continuous_toLp p (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := PiLp.continuous_apply p (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply p (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop

lemma butterflyInvCLM_def (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    butterflyInvCLM p v = WithLp.toLp p (butterflyInvMatrix.mulVec v.ofLp) := by rfl

lemma butterflyInvCLM_apply_eq_mulVec (p : ℝ≥0∞)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyInvCLM p v i = (butterflyInvMatrix.mulVec v.ofLp) i := by rfl

@[simp, grind =] lemma butterflyInvCLM_apply (p : ℝ≥0∞)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyInvCLM p v i =
      (1 / 2 : ℝ) * (if i = 0 then v 0 + v 1 else v 0 - v 1) := by
  fin_cases i <;>
    norm_num [butterflyInvCLM_apply_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      butterflyInvMatrix_apply] <;> ring

/-- Scalar-multiple identity $A^{-1} = \frac{1}{2} A$ on $\ell_p(\mathrm{Fin}\,2)$ for $1 \le p$. -/
theorem butterflyInvCLM_eq_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    butterflyInvCLM p = (1 / 2 : ℝ) • butterflyCLM p := by
  ext v i
  fin_cases i <;> simp

/-- Left-inverse composition identity $A^{-1} \circ A = \mathrm{id}$ on
$\ell_p(\mathrm{Fin}\,2)$. -/
@[simp] theorem butterflyInvCLM_comp_butterflyCLM (p : ℝ≥0∞) :
    butterflyInvCLM p ∘L butterflyCLM p =
      ContinuousLinearMap.id ℝ (PiLp p (fun _ : Fin 2 ↦ ℝ)) := by
  ext v i
  change (butterflyInvMatrix.mulVec (butterflyMatrix.mulVec v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, butterflyInvMatrix_mul_butterflyMatrix, Matrix.one_mulVec]

/-- Right-inverse composition identity $A \circ A^{-1} = \mathrm{id}$ on
$\ell_p(\mathrm{Fin}\,2)$. -/
@[simp] theorem butterflyCLM_comp_butterflyInvCLM (p : ℝ≥0∞) :
    butterflyCLM p ∘L butterflyInvCLM p =
      ContinuousLinearMap.id ℝ (PiLp p (fun _ : Fin 2 ↦ ℝ)) := by
  ext v i
  change (butterflyMatrix.mulVec (butterflyInvMatrix.mulVec v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, butterflyMatrix_mul_butterflyInvMatrix, Matrix.one_mulVec]

/-- Operator norm scaling $\|A^{-1}\|_{p \to p} = \frac{1}{2} \|A\|_{p \to p}$. -/
theorem norm_butterflyInvCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖butterflyInvCLM p‖ = (1 / 2 : ℝ) * ‖butterflyCLM p‖ := by
  rw [butterflyInvCLM_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- **Inverse butterfly contraction norm**: for $1 \le p \le 2$,
$\|A^{-1}\|_{p \to p} = 2^{-1 + 1/p}$. -/
theorem norm_butterflyInvCLM_of_le_two (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ‖butterflyInvCLM p‖ = (2 : ℝ) ^ (-1 + (p⁻¹).toReal) := by
  rw [norm_butterflyInvCLM, norm_butterflyCLM_of_le_two p hp2,
    show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one],
    ← Real.rpow_add two_pos]

/-- **Inverse butterfly $\ell_1$ norm**: $\|A^{-1}\|_{1 \to 1} = 1$. -/
theorem norm_butterflyInvCLM_one : ‖butterflyInvCLM 1‖ = 1 := by
  rw [norm_butterflyInvCLM, norm_butterflyCLM_one]
  norm_num

/-- **Inverse butterfly $\ell_2$ norm**: $\|A^{-1}\|_{2 \to 2} = 1 / \sqrt{2}$. -/
theorem norm_butterflyInvCLM_two : ‖butterflyInvCLM 2‖ = 1 / Real.sqrt 2 := by
  rw [norm_butterflyInvCLM, norm_butterflyCLM_two]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp [hne]
  linarith

/-- Real-exponent inverse $2 \times 2$ butterfly operator on $\ell_p(\mathrm{Fin}\,2)$. -/
def butterflyInvRealCLM (p : ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ) →L[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ) :=
  butterflyInvCLM (ENNReal.ofReal p)

lemma butterflyInvRealCLM_def (p : ℝ) :
    butterflyInvRealCLM p = butterflyInvCLM (ENNReal.ofReal p) := by rfl

@[simp, grind =] lemma butterflyInvRealCLM_apply (p : ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    butterflyInvRealCLM p v i =
      (1 / 2 : ℝ) * (if i = 0 then v 0 + v 1 else v 0 - v 1) :=
  butterflyInvCLM_apply (ENNReal.ofReal p) v i

@[simp] theorem butterflyInvRealCLM_comp_butterflyRealCLM (p : ℝ) :
    butterflyInvRealCLM p ∘L butterflyRealCLM p =
      ContinuousLinearMap.id ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ)) :=
  butterflyInvCLM_comp_butterflyCLM (ENNReal.ofReal p)

@[simp] theorem butterflyRealCLM_comp_butterflyInvRealCLM (p : ℝ) :
    butterflyRealCLM p ∘L butterflyInvRealCLM p =
      ContinuousLinearMap.id ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ ℝ)) :=
  butterflyCLM_comp_butterflyInvCLM (ENNReal.ofReal p)

/-- **Inverse butterfly contraction on $p \in [1, 2]$**:
$\|A^{-1}\|_{p \to p} = 2^{-1 + 1/p} = 2^{-(p - 1)/p}$. -/
theorem norm_butterflyInvRealCLM_of_mem_Icc {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ‖butterflyInvRealCLM p‖ = (2 : ℝ) ^ (-1 + 1 / p) ∧
      ‖butterflyInvRealCLM p‖ = (2 : ℝ) ^ (- ((p - 1) / p)) := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hp2' : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp2
  have h1 : ‖butterflyInvRealCLM p‖ = (2 : ℝ) ^ (-1 + 1 / p) := by
    simpa only [butterflyInvRealCLM_def, inv_ofReal_toReal hp1] using
      norm_butterflyInvCLM_of_le_two (ENNReal.ofReal p) hp2'
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  have hp0 : p ≠ 0 := by linarith
  field_simp [hp0]
  ring

/-- **Influence-adaptive inverse butterfly contraction norm**: at
$p_\ell = 1 + \mathrm{Inf}_\ell(f)$ for Boolean-valued $f$,
$\|A^{-1}\|_{p_\ell \to p_\ell} = 2^{-\mathrm{Inf}_\ell(f) / (1 + \mathrm{Inf}_\ell(f))}$. -/
theorem norm_butterflyInvRealCLM_bbtExp {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (ℓ : Fin n) :
    let _ : Fact (1 ≤ ENNReal.ofReal (bbtExp ℓ f)) :=
      ⟨ENNReal.one_le_ofReal.mpr (bbtExp_mem_Icc hf ℓ).1⟩
    ‖butterflyInvRealCLM (bbtExp ℓ f)‖ =
      (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f))) := by
  dsimp only
  obtain ⟨hp1, hp2⟩ := bbtExp_mem_Icc hf ℓ
  have : Fact (1 ≤ ENNReal.ofReal (bbtExp ℓ f)) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  rw [(norm_butterflyInvRealCLM_of_mem_Icc hp1 hp2).2]
  simp [bbtExp_apply]

/-! ### Section 4: Layer Norm Propagation (Lemma 4.1) and Cancellation (Definition 4.2) -/

/-- Continuous linear sparse butterfly operator $B_\ell$ at layer $\ell \in \mathrm{Fin}\,n$ on
$\ell_p((\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R})$. -/
def butterflyLayerCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) :
    PiLp p (fun _ : (Fin n → Bool) ↦ ℝ) →L[ℝ] PiLp p (fun _ : (Fin n → Bool) ↦ ℝ) where
  toFun v := WithLp.toLp p (butterflyLayer n ℓ v.ofLp)
  map_add' u v := by
    ext x
    simp only [butterflyLayer_apply, PiLp.add_apply]
    ring
  map_smul' c v := by
    ext x
    simp only [butterflyLayer_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by
    refine (PiLp.continuous_toLp p (fun _ : (Fin n → Bool) ↦ ℝ)).comp (continuous_pi fun x ↦ ?_)
    simp only [butterflyLayer_apply]
    have h0 := PiLp.continuous_apply p (fun _ : (Fin n → Bool) ↦ ℝ) (Function.update x ℓ false)
    have h1 := PiLp.continuous_apply p (fun _ : (Fin n → Bool) ↦ ℝ) (Function.update x ℓ true)
    fun_prop

lemma butterflyLayerCLM_def (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) :
    butterflyLayerCLM n ℓ p v = WithLp.toLp p (butterflyLayer n ℓ v.ofLp) := by rfl

@[simp, grind =] lemma butterflyLayerCLM_apply (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) (x : Fin n → Bool) :
    butterflyLayerCLM n ℓ p v x =
      v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true) := by
  simp [butterflyLayerCLM_def]

/-- Continuous linear inverse butterfly layer operator $B_\ell^{-1} = \frac{1}{2} B_\ell$ on
$\ell_p((\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R})$. -/
def butterflyLayerInvCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) :
    PiLp p (fun _ : (Fin n → Bool) ↦ ℝ) →L[ℝ] PiLp p (fun _ : (Fin n → Bool) ↦ ℝ) where
  toFun v := WithLp.toLp p (butterflyLayerInv n ℓ v.ofLp)
  map_add' u v := by
    ext x
    simp only [butterflyLayerInv_apply, butterflyLayer_apply, PiLp.add_apply]
    ring
  map_smul' c v := by
    ext x
    simp only [butterflyLayerInv_apply, butterflyLayer_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  cont := by
    refine (PiLp.continuous_toLp p (fun _ : (Fin n → Bool) ↦ ℝ)).comp (continuous_pi fun x ↦ ?_)
    simp only [butterflyLayerInv_apply, butterflyLayer_apply]
    have h0 := PiLp.continuous_apply p (fun _ : (Fin n → Bool) ↦ ℝ) (Function.update x ℓ false)
    have h1 := PiLp.continuous_apply p (fun _ : (Fin n → Bool) ↦ ℝ) (Function.update x ℓ true)
    fun_prop

lemma butterflyLayerInvCLM_def (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) :
    butterflyLayerInvCLM n ℓ p v = WithLp.toLp p (butterflyLayerInv n ℓ v.ofLp) := by rfl

@[simp, grind =] lemma butterflyLayerInvCLM_apply (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) (x : Fin n → Bool) :
    butterflyLayerInvCLM n ℓ p v x =
      (1 / 2 : ℝ) *
        (v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true)) := by
  simp [butterflyLayerInvCLM_def]

/-- Scalar-multiple identity $B_\ell^{-1} = \frac{1}{2} B_\ell$ on `PiLp` for $1 \le p$. -/
theorem butterflyLayerInvCLM_eq_smul (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    butterflyLayerInvCLM n ℓ p = (1 / 2 : ℝ) • butterflyLayerCLM n ℓ p := by
  ext v x
  simp

/-- Left-inverse composition identity $B_\ell^{-1} \circ B_\ell = \mathrm{id}$ on `PiLp`. -/
@[simp] theorem butterflyLayerInvCLM_comp_butterflyLayerCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) :
    butterflyLayerInvCLM n ℓ p ∘L butterflyLayerCLM n ℓ p =
      ContinuousLinearMap.id ℝ (PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) := by
  ext v x
  simp [butterflyLayerInvCLM_def, butterflyLayerCLM_def]

/-- Right-inverse composition identity $B_\ell \circ B_\ell^{-1} = \mathrm{id}$ on `PiLp`. -/
@[simp] theorem butterflyLayerCLM_comp_butterflyLayerInvCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) :
    butterflyLayerCLM n ℓ p ∘L butterflyLayerInvCLM n ℓ p =
      ContinuousLinearMap.id ℝ (PiLp p (fun _ : (Fin n → Bool) ↦ ℝ)) := by
  ext v x
  simp [butterflyLayerCLM_def, butterflyLayerInvCLM_def]

private lemma sum_add_flipCoord_eq {n : ℕ} (ℓ : Fin n) (g : (Fin n → Bool) → ℝ) :
    2 * (∑ x : Fin n → Bool, g x) =
      ∑ x : Fin n → Bool,
        (g (Function.update x ℓ false) + g (Function.update x ℓ true)) := by
  have hinv : Function.Involutive (flipCoord ℓ : (Fin n → Bool) → (Fin n → Bool)) := fun x ↦ by
    ext j
    by_cases hj : j = ℓ <;> simp [flipCoord_def, hj]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := flipCoord ℓ
      invFun := flipCoord ℓ
      left_inv := hinv
      right_inv := hinv }
  have hflip : (∑ x : Fin n → Bool, g (flipCoord ℓ x)) = ∑ x : Fin n → Bool, g x :=
    Equiv.sum_comp e g
  calc
    2 * (∑ x : Fin n → Bool, g x)
      = (∑ x : Fin n → Bool, g x) + ∑ x : Fin n → Bool, g (flipCoord ℓ x) := by
          rw [hflip, two_mul]
    _ = ∑ x : Fin n → Bool, (g x + g (flipCoord ℓ x)) := Finset.sum_add_distrib.symm
    _ = ∑ x : Fin n → Bool,
          (g (Function.update x ℓ false) + g (Function.update x ℓ true)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        cases hx : x ℓ
        · have h0 : Function.update x ℓ false = x := by
            rw [← hx, Function.update_eq_self]
          have h1 : flipCoord ℓ x = Function.update x ℓ true := by
            simp [flipCoord_def, hx]
          rw [h0, h1]
        · have h0 : flipCoord ℓ x = Function.update x ℓ false := by
            simp [flipCoord_def, hx]
          have h1 : Function.update x ℓ true = x := by
            rw [← hx, Function.update_eq_self]
          rw [h0, h1, add_comm]

private def layerPairEmbed (n : ℕ) (ℓ : Fin n) : Fin 2 ↪ (Fin n → Bool) where
  toFun i := if i = 0 then (fun _ ↦ false) else Function.update (fun _ ↦ false) ℓ true
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h := congr_fun hij ℓ
      simp at h
    · exfalso
      have h := congr_fun hij ℓ
      simp at h
    · rfl

/-- Exact $\ell_p$ operator-norm preservation across layers: for every $n$, coordinate
$\ell \in \mathrm{Fin}\,n$, and $1 \le p \le \infty$,
$\|B_\ell\|_{p \to p} = \|A\|_{p \to p}$. -/
theorem norm_butterflyLayerCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖butterflyLayerCLM n ℓ p‖ = ‖butterflyCLM p‖ := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [norm_butterflyCLM_top]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun x ↦ ?_
      have h0 : |v (Function.update x ℓ false)| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Function.update x ℓ false)
      have h1 : |v (Function.update x ℓ true)| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Function.update x ℓ true)
      rw [butterflyLayerCLM_apply, Real.norm_eq_abs]
      cases x ℓ
      · simp only [boolSign_false, one_mul]
        linarith [abs_add_le (v (Function.update x ℓ false)) (v (Function.update x ℓ true))]
      · simp only [boolSign_true, neg_one_mul, ← sub_eq_add_neg]
        linarith [abs_sub (v (Function.update x ℓ false)) (v (Function.update x ℓ true))]
    · have hq_pos : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hpt
      refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
      have hpair : ∀ x : Fin n → Bool,
          |butterflyLayerCLM n ℓ p v (Function.update x ℓ false)| ^ p.toReal +
            |butterflyLayerCLM n ℓ p v (Function.update x ℓ true)| ^ p.toReal ≤
          ‖butterflyCLM p‖ ^ p.toReal *
            (|v (Function.update x ℓ false)| ^ p.toReal +
              |v (Function.update x ℓ true)| ^ p.toReal) := fun x ↦ by
        let ux : PiLp p (fun _ : Fin 2 ↦ ℝ) :=
          WithLp.toLp p (fun i ↦ if i = 0 then v (Function.update x ℓ false)
            else v (Function.update x ℓ true))
        have hux_norm : ‖ux‖ ^ p.toReal =
            |v (Function.update x ℓ false)| ^ p.toReal +
              |v (Function.update x ℓ true)| ^ p.toReal := by
          rw [piLp_fin2_norm_eq hq_pos, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          simp [ux]
        have hux_img : ‖butterflyCLM p ux‖ ^ p.toReal =
            |butterflyLayerCLM n ℓ p v (Function.update x ℓ false)| ^ p.toReal +
              |butterflyLayerCLM n ℓ p v (Function.update x ℓ true)| ^ p.toReal := by
          rw [piLp_fin2_norm_eq hq_pos, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          simp [ux, sub_eq_add_neg]
        have hle := Real.rpow_le_rpow (norm_nonneg _) ((butterflyCLM p).le_opNorm ux) hq_pos.le
        rw [Real.mul_rpow (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _),
          hux_norm, hux_img] at hle
        exact hle
      have hsum_le : (∑ x : Fin n → Bool, |butterflyLayerCLM n ℓ p v x| ^ p.toReal) ≤
          ‖butterflyCLM p‖ ^ p.toReal * ∑ x : Fin n → Bool, |v x| ^ p.toReal := by
        have hl := sum_add_flipCoord_eq ℓ (fun x ↦ |butterflyLayerCLM n ℓ p v x| ^ p.toReal)
        have hr := sum_add_flipCoord_eq ℓ (fun x ↦ |v x| ^ p.toReal)
        have hmid : (∑ x : Fin n → Bool,
            (|butterflyLayerCLM n ℓ p v (Function.update x ℓ false)| ^ p.toReal +
              |butterflyLayerCLM n ℓ p v (Function.update x ℓ true)| ^ p.toReal)) ≤
            ‖butterflyCLM p‖ ^ p.toReal * ∑ x : Fin n → Bool,
              (|v (Function.update x ℓ false)| ^ p.toReal +
                |v (Function.update x ℓ true)| ^ p.toReal) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ ↦ hpair x
        rw [← hl, ← hr] at hmid
        have hmid' : 2 * ∑ x : Fin n → Bool, |butterflyLayerCLM n ℓ p v x| ^ p.toReal ≤
            2 * (‖butterflyCLM p‖ ^ p.toReal * ∑ x : Fin n → Bool, |v x| ^ p.toReal) := by
          linarith
        linarith
      rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
      simp_rw [Real.norm_eq_abs]
      have hc_nn : 0 ≤ ‖butterflyCLM p‖ ^ p.toReal :=
        Real.rpow_nonneg (ContinuousLinearMap.opNorm_nonneg _) _
      have hs_nn : 0 ≤ ∑ x : Fin n → Bool, |v x| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hsl_nn : 0 ≤ ∑ x : Fin n → Bool, |butterflyLayerCLM n ℓ p v x| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hc : (‖butterflyCLM p‖ ^ p.toReal) ^ (1 / p.toReal) = ‖butterflyCLM p‖ := by
        rw [← Real.rpow_mul (ContinuousLinearMap.opNorm_nonneg _),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      rw [← hc, ← Real.mul_rpow hc_nn hs_nn]
      exact Real.rpow_le_rpow hsl_nn hsum_le (by positivity)
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun u ↦ ?_
    let emb := LinearIsometry.piLpExtendByZero p ℝ ℝ (layerPairEmbed n ℓ)
    let z₀ : Fin n → Bool := fun _ ↦ false
    let z₁ : Fin n → Bool := Function.update z₀ ℓ true
    have hemb_at : ∀ (w : PiLp p (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2),
        emb w (layerPairEmbed n ℓ i) = w i := fun w i ↦
      (layerPairEmbed n ℓ).injective.extend_apply w.ofLp 0 i
    have hz0 : ∀ w : PiLp p (fun _ : Fin 2 ↦ ℝ), emb w z₀ = w 0 := fun w ↦ hemb_at w 0
    have hz1 : ∀ w : PiLp p (fun _ : Fin 2 ↦ ℝ), emb w z₁ = w 1 := fun w ↦ hemb_at w 1
    have hnot : ∀ (w : PiLp p (fun _ : Fin 2 ↦ ℝ)) (x : Fin n → Bool),
        x ≠ z₀ → x ≠ z₁ → emb w x = 0 := fun w x hx0 hx1 ↦ by
      refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ w
      rintro ⟨i, rfl⟩
      fin_cases i
      · exact hx0 rfl
      · exact hx1 rfl
    have hintertwine : butterflyLayerCLM n ℓ p (emb u) = emb (butterflyCLM p u) := by
      ext x
      by_cases hother : ∀ j : Fin n, j ≠ ℓ → x j = false
      · cases hxℓ : x ℓ
        · have hxz0 : x = z₀ := by
            ext j
            by_cases hj : j = ℓ
            · subst hj; exact hxℓ
            · exact hother j hj
          subst hxz0
          have hup0 : Function.update z₀ ℓ false = z₀ := Function.update_eq_self ℓ z₀
          rw [hz0 (butterflyCLM p u), butterflyCLM_apply_zero, butterflyLayerCLM_apply, hup0,
            hz0 u, hz1 u, show z₀ ℓ = false from rfl, boolSign_false, one_mul]
        · have hxz1 : x = z₁ := by
            ext j
            by_cases hj : j = ℓ
            · subst hj; simpa [z₁] using hxℓ
            · simpa [z₁, Function.update_of_ne hj] using hother j hj
          subst hxz1
          have hup0 : Function.update z₁ ℓ false = z₀ := by
            ext j
            by_cases hj : j = ℓ
            · subst hj; simp [z₀]
            · simp [z₁, z₀, hj]
          have hup1 : Function.update z₁ ℓ true = z₁ := by
            ext j
            by_cases hj : j = ℓ
            · subst hj; simp [z₁]
            · simp [z₁, hj]
          have hz1_true : z₁ ℓ = true := by simp [z₁]
          rw [hz1 (butterflyCLM p u), butterflyCLM_apply_one, butterflyLayerCLM_apply, hup0, hup1,
            hz0 u, hz1 u, hz1_true, boolSign_true, neg_one_mul, sub_eq_add_neg]
      · push Not at hother
        obtain ⟨j, hjℓ, hjx⟩ := hother
        have hne_upd : ∀ b : Bool,
            Function.update x ℓ b ≠ z₀ ∧ Function.update x ℓ b ≠ z₁ := fun b ↦ by
          refine ⟨fun h ↦ hjx ?_, fun h ↦ hjx ?_⟩
          · have hj := congr_fun h j
            simpa [z₀, Function.update_of_ne hjℓ] using hj
          · have hj := congr_fun h j
            simpa [z₁, z₀, Function.update_of_ne hjℓ] using hj
        have hne_x : x ≠ z₀ ∧ x ≠ z₁ := by
          refine ⟨fun h ↦ hjx ?_, fun h ↦ hjx ?_⟩
          · exact congr_fun h j
          · have hj := congr_fun h j
            simpa [z₁, z₀, Function.update_of_ne hjℓ] using hj
        rw [hnot (butterflyCLM p u) x hne_x.1 hne_x.2, butterflyLayerCLM_apply,
          hnot u _ (hne_upd false).1 (hne_upd false).2,
          hnot u _ (hne_upd true).1 (hne_upd true).2]
        ring
    calc
      ‖butterflyCLM p u‖ = ‖emb (butterflyCLM p u)‖ := (emb.norm_map _).symm
      _ = ‖butterflyLayerCLM n ℓ p (emb u)‖ := by rw [hintertwine]
      _ ≤ ‖butterflyLayerCLM n ℓ p‖ * ‖emb u‖ := (butterflyLayerCLM n ℓ p).le_opNorm _
      _ = ‖butterflyLayerCLM n ℓ p‖ * ‖u‖ := by rw [emb.norm_map]

/-- Exact $\ell_p$ operator-norm preservation for the inverse layer operator:
$\|B_\ell^{-1}\|_{p \to p} = \|A^{-1}\|_{p \to p}$. -/
theorem norm_butterflyLayerInvCLM (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖butterflyLayerInvCLM n ℓ p‖ = ‖butterflyInvCLM p‖ := by
  rw [butterflyLayerInvCLM_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    norm_butterflyLayerCLM, norm_butterflyInvCLM]

/-- For $1 \le p \le 2$, $\|B_\ell^{-1}\|_{p \to p} = 2^{-1 + 1/p}$. -/
theorem norm_butterflyLayerInvCLM_of_le_two (n : ℕ) (ℓ : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) :
    ‖butterflyLayerInvCLM n ℓ p‖ = (2 : ℝ) ^ (-1 + (p⁻¹).toReal) := by
  rw [norm_butterflyLayerInvCLM, norm_butterflyInvCLM_of_le_two p hp2]

/-- Real-exponent sparse butterfly layer operator $B_\ell$ on `PiLp`. -/
def butterflyLayerRealCLM (n : ℕ) (ℓ : Fin n) (p : ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ) →L[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ) :=
  butterflyLayerCLM n ℓ (ENNReal.ofReal p)

lemma butterflyLayerRealCLM_def (n : ℕ) (ℓ : Fin n) (p : ℝ) :
    butterflyLayerRealCLM n ℓ p = butterflyLayerCLM n ℓ (ENNReal.ofReal p) := by rfl

@[simp, grind =] lemma butterflyLayerRealCLM_apply (n : ℕ) (ℓ : Fin n) (p : ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ)) (x : Fin n → Bool) :
    butterflyLayerRealCLM n ℓ p v x =
      v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true) :=
  butterflyLayerCLM_apply n ℓ (ENNReal.ofReal p) v x

/-- Real-exponent inverse sparse butterfly layer operator $B_\ell^{-1}$ on `PiLp`. -/
def butterflyLayerInvRealCLM (n : ℕ) (ℓ : Fin n) (p : ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ) →L[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ) :=
  butterflyLayerInvCLM n ℓ (ENNReal.ofReal p)

lemma butterflyLayerInvRealCLM_def (n : ℕ) (ℓ : Fin n) (p : ℝ) :
    butterflyLayerInvRealCLM n ℓ p = butterflyLayerInvCLM n ℓ (ENNReal.ofReal p) := by rfl

@[simp, grind =] lemma butterflyLayerInvRealCLM_apply (n : ℕ) (ℓ : Fin n) (p : ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ)) (x : Fin n → Bool) :
    butterflyLayerInvRealCLM n ℓ p v x =
      (1 / 2 : ℝ) *
        (v (Function.update x ℓ false) + boolSign (x ℓ) * v (Function.update x ℓ true)) :=
  butterflyLayerInvCLM_apply n ℓ (ENNReal.ofReal p) v x

/-- Exact $\ell_p$ operator norm $\|B_\ell^{-1}\|_{p \to p} = 2^{-(p - 1)/p}$ for real
$p \in [1, 2]$. -/
theorem norm_butterflyLayerInvRealCLM_of_mem_Icc (n : ℕ) (ℓ : Fin n) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ‖butterflyLayerInvRealCLM n ℓ p‖ = (2 : ℝ) ^ (- ((p - 1) / p)) := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  rw [butterflyLayerInvRealCLM_def, norm_butterflyLayerInvCLM]
  exact (norm_butterflyInvRealCLM_of_mem_Icc hp1 hp2).2

/-- **Layer norm propagation on $p \in [1, 2]$**: for any real $p \in [1, 2]$ and any
vector $v \in \ell_p((\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R})$,
$\|B_\ell^{-1} v\|_p \le 2^{-(p - 1)/p} \|v\|_p$. -/
theorem butterflyLayerInvRealCLM_norm_le (n : ℕ) (ℓ : Fin n) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (v : PiLp (ENNReal.ofReal p) (fun _ : (Fin n → Bool) ↦ ℝ)) :
    ‖butterflyLayerInvRealCLM n ℓ p v‖ ≤ (2 : ℝ) ^ (- ((p - 1) / p)) * ‖v‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hnorm := norm_butterflyLayerInvRealCLM_of_mem_Icc n ℓ hp1 hp2
  simpa only [hnorm] using (butterflyLayerInvRealCLM n ℓ p).le_opNorm v

/-- Exact operator norm $\|B_\ell^{-1}\|_{p_\ell \to p_\ell} =
2^{-\mathrm{Inf}_\ell(f) / (1 + \mathrm{Inf}_\ell(f))}$ at the influence-adaptive exponent
$p_\ell(f) = 1 + \mathrm{Inf}_\ell(f)$. -/
theorem norm_butterflyLayerInvRealCLM_bbtExp {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (ℓ : Fin n) :
    let _ : Fact (1 ≤ ENNReal.ofReal (bbtExp ℓ f)) :=
      ⟨ENNReal.one_le_ofReal.mpr (bbtExp_mem_Icc hf ℓ).1⟩
    ‖butterflyLayerInvRealCLM n ℓ (bbtExp ℓ f)‖ =
      (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f))) := by
  dsimp only
  obtain ⟨hp1, hp2⟩ := bbtExp_mem_Icc hf ℓ
  have : Fact (1 ≤ ENNReal.ofReal (bbtExp ℓ f)) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  rw [norm_butterflyLayerInvRealCLM_of_mem_Icc n ℓ hp1 hp2]
  simp [bbtExp_apply]

/-- **Influence-adaptive layer norm propagation**: for any Boolean-valued function $f$,
coordinate $\ell \in \mathrm{Fin}\,n$, and vector $v \in \ell_{p_\ell}$,
$\|B_\ell^{-1} v\|_{p_\ell} \le
2^{-\mathrm{Inf}_\ell(f) / (1 + \mathrm{Inf}_\ell(f))} \|v\|_{p_\ell}$. -/
theorem butterflyLayerInv_norm_le_bbt {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (ℓ : Fin n) (v : PiLp (ENNReal.ofReal (bbtExp ℓ f)) (fun _ : (Fin n → Bool) ↦ ℝ)) :
    ‖butterflyLayerInvRealCLM n ℓ (bbtExp ℓ f) v‖ ≤
      (2 : ℝ) ^ (- (coordInf ℓ f / (1 + coordInf ℓ f))) * ‖v‖ := by
  obtain ⟨hp1, hp2⟩ := bbtExp_mem_Icc hf ℓ
  simpa [bbtExp_apply] using butterflyLayerInvRealCLM_norm_le n ℓ hp1 hp2 v

/-! ### Definition 4.2: Layerwise Pair Cancellation Ratio and Cancellation Index -/

/-- **Pair cancellation ratio**
$\rho_\varepsilon(a, b) = \frac{\min(|a + b|, |a - b|)}{|a| + |b| + \varepsilon}$. -/
def pairCancellation (ε a b : ℝ) : ℝ :=
  min |a + b| |a - b| / (|a| + |b| + ε)

lemma pairCancellation_def (ε a b : ℝ) :
    pairCancellation ε a b = min |a + b| |a - b| / (|a| + |b| + ε) := by rfl

@[simp, grind =] lemma pairCancellation_apply (ε a b : ℝ) :
    pairCancellation ε a b = min |a + b| |a - b| / (|a| + |b| + ε) := by rfl

/-- Symmetry $\rho_\varepsilon(a, b) = \rho_\varepsilon(b, a)$ of the pair cancellation ratio. -/
theorem pairCancellation_comm (ε a b : ℝ) :
    pairCancellation ε a b = pairCancellation ε b a := by
  simp only [pairCancellation_apply, add_comm a b, abs_sub_comm a b, add_comm |a| |b|]

/-- Sign-invariance $\rho_\varepsilon(a, -b) = \rho_\varepsilon(a, b)$ in the second entry. -/
theorem pairCancellation_neg_right (ε a b : ℝ) :
    pairCancellation ε a (-b) = pairCancellation ε a b := by
  simp only [pairCancellation_apply, ← sub_eq_add_neg, sub_neg_eq_add, abs_neg, min_comm]

/-- Unregularized ternary evaluation $\rho_0(1, 0) = 1$ (no cancellation). -/
theorem pairCancellation_zero_one_zero : pairCancellation 0 1 0 = 1 := by
  norm_num [pairCancellation_apply]

/-- Regularized ternary evaluation $\rho_\varepsilon(1, 0) = \frac{1}{1 + \varepsilon}$ whenever
$1 + \varepsilon \neq 0$, with $(1 + \varepsilon) \rho_\varepsilon(1, 0) = 1$. -/
theorem pairCancellation_one_zero {ε : ℝ} (hε : 1 + ε ≠ 0) :
    pairCancellation ε 1 0 = 1 / (1 + ε) ∧ (1 + ε) * pairCancellation ε 1 0 = 1 := by
  have h : pairCancellation ε 1 0 = 1 / (1 + ε) := by simp [pairCancellation_apply]
  exact ⟨h, by rw [h, mul_one_div_cancel hε]⟩

/-- Ternary evaluation $\rho_\varepsilon(1, 1) = 0$ (complete subtraction cancellation). -/
theorem pairCancellation_one_one (ε : ℝ) : pairCancellation ε 1 1 = 0 := by
  norm_num [pairCancellation_apply]

/-- Ternary evaluation $\rho_\varepsilon(1, -1) = 0$ (complete addition cancellation). -/
theorem pairCancellation_one_neg_one (ε : ℝ) : pairCancellation ε 1 (-1) = 0 := by
  norm_num [pairCancellation_apply]

/-- For $\varepsilon > 0$ and all $a, b \in \mathbb{R}$, the pair cancellation ratio lies in
$[0, 1]$. -/
theorem pairCancellation_mem_Icc {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    pairCancellation ε a b ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < |a| + |b| + ε := by positivity
  have hnum_nn : 0 ≤ min |a + b| |a - b| := le_min (abs_nonneg _) (abs_nonneg _)
  have hnum_le : min |a + b| |a - b| ≤ |a| + |b| + ε :=
    (min_le_left _ _).trans ((abs_add_le a b).trans (by linarith))
  rw [pairCancellation_apply]
  exact ⟨div_nonneg hnum_nn hden.le, (div_le_one hden).mpr hnum_le⟩

/-- **Layer cancellation index**
$\rho_\ell = \min_{x \in \{-1, +1\}^n}
\rho_\varepsilon(v^{(\ell)}_0(x), v^{(\ell)}_1(x))$ across all coordinate-$\ell$ butterfly pairs in
$v^{(\ell)} = B_{\ell - 1} \cdots B_0 w$. -/
def layerCancellationIndex (n : ℕ) (ℓ : Fin n) (ε : ℝ) (w : (Fin n → Bool) → ℝ) : ℝ :=
  (@Finset.univ (Fin n → Bool) instFintypeBoolCube).inf'
    (@Finset.univ_nonempty (Fin n → Bool) instFintypeBoolCube ⟨fun _ ↦ false⟩)
    (fun x ↦ pairCancellation ε
      (butterflyCascade n ℓ.val w (Function.update x ℓ false))
      (butterflyCascade n ℓ.val w (Function.update x ℓ true)))

lemma layerCancellationIndex_def (n : ℕ) (ℓ : Fin n) (ε : ℝ) (w : (Fin n → Bool) → ℝ) :
    layerCancellationIndex n ℓ ε w =
      (@Finset.univ (Fin n → Bool) instFintypeBoolCube).inf'
        (@Finset.univ_nonempty (Fin n → Bool) instFintypeBoolCube ⟨fun _ ↦ false⟩)
        (fun x ↦ pairCancellation ε
          (butterflyCascade n ℓ.val w (Function.update x ℓ false))
          (butterflyCascade n ℓ.val w (Function.update x ℓ true))) := by rfl

lemma layerCancellationIndex_le (n : ℕ) (ℓ : Fin n) (ε : ℝ) (w : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    layerCancellationIndex n ℓ ε w ≤
      pairCancellation ε
        (butterflyCascade n ℓ.val w (Function.update x ℓ false))
        (butterflyCascade n ℓ.val w (Function.update x ℓ true)) :=
  Finset.inf'_le _ (@Finset.mem_univ (Fin n → Bool) instFintypeBoolCube x)

lemma le_layerCancellationIndex_iff (n : ℕ) (ℓ : Fin n) (ε : ℝ) (w : (Fin n → Bool) → ℝ)
    (c : ℝ) :
    c ≤ layerCancellationIndex n ℓ ε w ↔
      ∀ x : Fin n → Bool, c ≤
        pairCancellation ε
          (butterflyCascade n ℓ.val w (Function.update x ℓ false))
          (butterflyCascade n ℓ.val w (Function.update x ℓ true)) := by
  rw [layerCancellationIndex_def, Finset.le_inf'_iff]
  exact ⟨fun h x ↦ h x (@Finset.mem_univ (Fin n → Bool) instFintypeBoolCube x), fun h x _ ↦ h x⟩

/-- For $\varepsilon > 0$, the layer cancellation index $\rho_\ell$ lies in $[0, 1]$. -/
theorem layerCancellationIndex_mem_Icc (n : ℕ) (ℓ : Fin n) {ε : ℝ} (hε : 0 < ε)
    (w : (Fin n → Bool) → ℝ) :
    layerCancellationIndex n ℓ ε w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [le_layerCancellationIndex_iff]
    exact fun x ↦ (pairCancellation_mem_Icc hε _ _).1
  · exact (layerCancellationIndex_le n ℓ ε w (fun _ ↦ false)).trans
      (pairCancellation_mem_Icc hε _ _).2

end Papers.arxiv_2605_01637
end
