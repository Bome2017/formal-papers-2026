module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Statistics.HypothesisTesting.StudentT
import PaperLib.Statistics.LinearModel.StudentTCritical
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.StudentT.Cdf

/-!
# Student's $t$ Hypergeometric Kernel, Contiguous Reduction, Gaussian Limit, and $y \in (0, 1]$

Establishes the structural reductions at the start of Section 3 of `arXiv:2602.06758v1`:
- **(3.1)** Representation of the Student's $t$ cumulative distribution function $F_v(x)$ via
  Gauss's hypergeometric function and its Pfaff analytic continuation across all $x \in \mathbb{R}$.
- **Rainville's contiguous relation** `[P. 71, 21(13)]` and $F(a, b; a; z) = (1 - z)^{-b}$ on the
  half-line $z \le 0$.
- **(3.2)** Exact equivalence $J_{v+2}(y) < J_v(y) \iff 1 < G(v, y)$ (and its dual
  $J_v(y) < J_{v+2}(y) \iff G(v, y) < 1$) for $v > 2$ and $y > 0$.
- **Gaussian limit**: $\lim_{v \to +\infty} F_v\left(y\sqrt{\frac{v}{v-2}}\right) = \Phi(y)$,
  upgraded from pointwise CDF convergence via monotonicity and continuity of $\Phi$.
- **Small-parameter regime $y \in (0, 1]$**: unconditional convexity proof that $G(v, 1) > 1$ and
  hence $G(v, y) > 1$ for all $v \ge 3$ and $y \in (0, 1]$.

## Main declarations

- `Papers.arxiv_2602_06758.ordinaryHypergeometricPfaff_self_left`,
  `Papers.arxiv_2602_06758.ordinaryHypergeometricPfaff_rainville_contiguous`,
  `Papers.arxiv_2602_06758.ordinaryHypergeometricPfaff_half_student_shift`: Pfaff-extension
  versions of Rainville's contiguous identity `21(13)` and the parameter-cancellation identity.
- `Papers.arxiv_2602_06758.cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff`,
  `Papers.arxiv_2602_06758.cdf_studentTMeasure_eq_ordinaryHypergeometric`: `(3.1)` for all
  `x : ℝ` (via `Real.ordinaryHypergeometricPfaff`) and for `|x| < √v` (via
  `ordinaryHypergeometric`).
- `Papers.arxiv_2602_06758.studentTJ_succ_two_lt_iff`,
  `Papers.arxiv_2602_06758.studentTJ_lt_succ_two_iff`: `(3.2)` equivalence.
- `Papers.arxiv_2602_06758.tendsto_cdf_studentTMeasure_scaled_atTop`,
  `Papers.arxiv_2602_06758.tendsto_studentTJ_nat_atTop`: Gaussian limit.
- `Papers.arxiv_2602_06758.studentTG_one_gt_one`,
  `Papers.arxiv_2602_06758.studentTG_gt_one_of_mem_Ioc`: monotonicity comparison kernel
  lower bound for $y \in (0, 1]$ and $v \ge 3$.

## Source correspondence

- `(3.1)` (`Hu-Hu-Huang-Li-2026-2-6.tex:345-353`):
  `cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff`,
  `cdf_studentTMeasure_eq_ordinaryHypergeometric`.
- Rainville `21(13)` & `(3.2)` (`Hu-Hu-Huang-Li-2026-2-6.tex:360-427`):
  `ordinaryHypergeometricPfaff_self_left`, `ordinaryHypergeometricPfaff_rainville_contiguous`,
  `studentTJ_succ_two_lt_iff`, `studentTJ_lt_succ_two_iff`.
- Gaussian limit (`Hu-Hu-Huang-Li-2026-2-6.tex:438-442`):
  `tendsto_cdf_studentTMeasure_scaled_atTop`, `tendsto_studentTJ_nat_atTop`.
- Subsection 3.1 (`Hu-Hu-Huang-Li-2026-2-6.tex:446-481`): `studentTG_one_gt_one`,
  `studentTG_ge_of_mem_Ioc`, `studentTG_gt_one_of_mem_Ioc`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2602_06758

private lemma ascPochhammer_eval_succ_left (n : ℕ) (r : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval r = r * (ascPochhammer ℝ n).eval (r + 1) := by
  simp [ascPochhammer_succ_left]

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) :
    (ascPochhammer ℝ k).eval c ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hc k)

private lemma half_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℝ) + n ≠ 0 := by positivity

private lemma one_half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℝ) + n ≠ 0 := by positivity

/-! ### Rainville's Contiguous Identity and Parameter Cancellation on Pfaff Extensions -/

/-- Parameter-cancellation identity `F(a, b; a; z) = (1 - z) ^ (-b)` for
`Real.ordinaryHypergeometricPfaff` across all `z < 1 / 2` whenever `∀ n : ℕ, a + n ≠ 0`. -/
theorem ordinaryHypergeometricPfaff_self_left (a b : ℝ) (ha : ∀ n : ℕ, a + n ≠ 0)
    {z : ℝ} (hz : z < 1 / 2) :
    Real.ordinaryHypergeometricPfaff a b a z = (1 - z) ^ (-b) := by
  rw [Real.ordinaryHypergeometricPfaff_symm a b ha hz, Real.ordinaryHypergeometricPfaff_def,
    sub_self]
  have h1 : ordinaryHypergeometric b (0 : ℝ) a (z / (z - 1)) = 1 := by
    rw [ordinaryHypergeometric_eq_tsum]
    refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.succ_eq_add_one, ascPochhammer_eval_succ_left k 0, zero_mul, mul_zero, zero_mul,
        zero_smul]
    · simp
  rw [h1, mul_one]

/-- **Rainville's contiguous relation** (`[Rai60, P. 71, 21(13)]`) for
`Real.ordinaryHypergeometricPfaff` on `z ≤ 0`:
`(b - a) * F(a, b; c; z) + a * F(a + 1, b; c; z) = b * F(a, b + 1; c; z)`
whenever `∀ n : ℕ, c + n ≠ 0`. -/
theorem ordinaryHypergeometricPfaff_rainville_contiguous (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ} (hz : z ≤ 0) :
    (b - a) * Real.ordinaryHypergeometricPfaff a b c z +
        a * Real.ordinaryHypergeometricPfaff (a + 1) b c z =
      b * Real.ordinaryHypergeometricPfaff a (b + 1) c z := by
  let w : ℝ := z / (z - 1)
  have h1z : 0 < 1 - z := by linarith
  have hw0 : 0 ≤ w := div_nonneg_of_nonpos hz (by linarith)
  have hw1 : w < 1 := by
    dsimp only [w]
    have hneg : z / (z - 1) = (-z) / (1 - z) := by
      field_simp [h1z.ne', (by linarith : z - 1 ≠ 0)]
      ring
    rw [hneg]
    exact (div_lt_one h1z).mpr (by linarith)
  have hnw : ‖w‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hw0]
    exact hw1
  have h1w : 1 - w = (1 - z) ^ (-1 : ℝ) := by
    dsimp only [w]
    rw [Real.rpow_neg_one]
    field_simp [h1z.ne', (by linarith : z - 1 ≠ 0)]
    ring
  let d : ℕ → ℝ := fun k ↦
    (b - a) * ordinaryHypergeometricCoefficient a (c - b) c k +
      a * ordinaryHypergeometricCoefficient (a + 1) (c - b) c k -
      b * ordinaryHypergeometricCoefficient a (c - b - 1) c k
  have hsum_d : HasSum (fun k : ℕ ↦ d k * w ^ k)
      ((b - a) * ordinaryHypergeometric a (c - b) c w +
        a * ordinaryHypergeometric (a + 1) (c - b) c w -
        b * ordinaryHypergeometric a (c - b - 1) c w) := by
    have h1 := (hasSum_ordinaryHypergeometric a (c - b) c hnw).mul_left (b - a)
    have h2 := (hasSum_ordinaryHypergeometric (a + 1) (c - b) c hnw).mul_left a
    have h3 := (hasSum_ordinaryHypergeometric a (c - b - 1) c hnw).mul_left b
    refine ((h1.add h2).sub h3).congr_fun fun k ↦ ?_
    dsimp only [d]
    ring
  have hd0 : d 0 = 0 := by
    simp only [d, ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
      ascPochhammer_zero, Polynomial.eval_one, mul_one]
    ring
  rw [← hasSum_nat_add_iff' 1, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hd0,
    sub_zero] at hsum_d
  have hsum_rhs : HasSum (fun k : ℕ ↦ a * ordinaryHypergeometricCoefficient (a + 1) (c - b) c k *
      w ^ (k + 1)) (a * w * ordinaryHypergeometric (a + 1) (c - b) c w) := by
    refine ((hasSum_ordinaryHypergeometric (a + 1) (c - b) c hnw).mul_left (a * w)).congr_fun
      fun k ↦ ?_
    rw [pow_succ']
    ring
  have hterm : ∀ k : ℕ, d (k + 1) * w ^ (k + 1) =
      a * ordinaryHypergeometricCoefficient (a + 1) (c - b) c k * w ^ (k + 1) := by
    intro k
    congr 1
    have hck : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc k
    have hck1 : c + (k : ℝ) ≠ 0 := hc k
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hpa1 : a * (ascPochhammer ℝ (k + 1)).eval (a + 1) =
        (ascPochhammer ℝ k).eval a * (a + k) * (a + k + 1) := by
      have h1 := ascPochhammer_eval_succ_left (k + 1) a
      have h2 : (ascPochhammer ℝ (k + 2)).eval a =
          (ascPochhammer ℝ k).eval a * (a + k) * (a + k + 1) := by
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        push_cast
        ring
      linarith
    have hpa0 : a * (ascPochhammer ℝ k).eval (a + 1) = (ascPochhammer ℝ k).eval a * (a + k) := by
      rw [← ascPochhammer_eval_succ_left k a, ascPochhammer_succ_eval]
    have hpb : (ascPochhammer ℝ (k + 1)).eval (c - b - 1) =
        (c - b - 1) * (ascPochhammer ℝ k).eval (c - b) := by
      rw [ascPochhammer_eval_succ_left k (c - b - 1), sub_add_cancel]
    dsimp only [d, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_succ_eval k a, ascPochhammer_succ_eval k (c - b),
      ascPochhammer_succ_eval k c, hpb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hmain :
        (b - a) * (((((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ * ((ascPochhammer ℝ k).eval a * (a + k)) *
          ((ascPochhammer ℝ k).eval (c - b) * (c - b + k)) *
          ((ascPochhammer ℝ k).eval c * (c + k))⁻¹)) +
        a * (((((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ * (ascPochhammer ℝ (k + 1)).eval (a + 1) *
          ((ascPochhammer ℝ k).eval (c - b) * (c - b + k)) *
          ((ascPochhammer ℝ k).eval c * (c + k))⁻¹)) -
        b * (((((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ * ((ascPochhammer ℝ k).eval a * (a + k)) *
          ((c - b - 1) * (ascPochhammer ℝ k).eval (c - b)) *
          ((ascPochhammer ℝ k).eval c * (c + k))⁻¹)) =
        a * (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (a + 1) *
          (ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹)) := by
      have h1' : a * ((((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ *
          (ascPochhammer ℝ (k + 1)).eval (a + 1) *
          ((ascPochhammer ℝ k).eval (c - b) * (c - b + k)) *
          ((ascPochhammer ℝ k).eval c * (c + k))⁻¹) =
          ((((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ * (a * (ascPochhammer ℝ (k + 1)).eval (a + 1)) *
          ((ascPochhammer ℝ k).eval (c - b) * (c - b + k)) *
          ((ascPochhammer ℝ k).eval c * (c + k))⁻¹) := by ring
      have h2' : a * ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (a + 1) *
          (ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹) =
          ((k.factorial : ℝ)⁻¹ * (a * (ascPochhammer ℝ k).eval (a + 1)) *
          (ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹) := by ring
      rw [h1', h2', hpa1, hpa0]
      field_simp [hck, hck1, hkf, hk1]
      ring
    exact hmain
  have huniq := (hsum_d.congr_fun fun k ↦ (hterm k).symm).unique hsum_rhs
  have h2f1 : (b - a) * ordinaryHypergeometric a (c - b) c w +
      a * (1 - w) * ordinaryHypergeometric (a + 1) (c - b) c w =
      b * ordinaryHypergeometric a (c - b - 1) c w := by
    linarith
  have hpow : (1 - z) ^ (-(a + 1)) = (1 - z) ^ (-a) * (1 - w) := by
    rw [h1w, show -(a + 1) = -a + (-1 : ℝ) by ring, Real.rpow_add h1z]
  rw [Real.ordinaryHypergeometricPfaff_def, Real.ordinaryHypergeometricPfaff_def,
    Real.ordinaryHypergeometricPfaff_def, show c - (b + 1) = c - b - 1 by ring]
  change (b - a) * ((1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c w) +
      a * ((1 - z) ^ (-(a + 1)) * ordinaryHypergeometric (a + 1) (c - b) c w) =
    b * ((1 - z) ^ (-a) * ordinaryHypergeometric a (c - b - 1) c w)
  rw [hpow]
  calc (b - a) * ((1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c w) +
        a * ((1 - z) ^ (-a) * (1 - w) * ordinaryHypergeometric (a + 1) (c - b) c w)
      = (1 - z) ^ (-a) * ((b - a) * ordinaryHypergeometric a (c - b) c w +
          a * (1 - w) * ordinaryHypergeometric (a + 1) (c - b) c w) := by ring
    _ = (1 - z) ^ (-a) * (b * ordinaryHypergeometric a (c - b - 1) c w) := by rw [h2f1]
    _ = b * ((1 - z) ^ (-a) * ordinaryHypergeometric a (c - b - 1) c w) := by ring

/-- Exact contiguous shift used in Section 3 (`Hu-Hu-Huang-Li-2026-2-6.tex:387-397`):
for `v > 0` and `y : ℝ`,
`((v + 1) / 2) * F(1/2, (v + 3)/2; 3/2; -y^2 / v) =`
`(v / 2) * F(1/2, (v + 1)/2; 3/2; -y^2 / v) + (1 / 2) * (v / (v + y^2)) ^ ((v + 1) / 2)`. -/
theorem ordinaryHypergeometricPfaff_half_student_shift {v : ℝ} (hv : 0 < v) (y : ℝ) :
    (v + 1) / 2 * Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 3) / 2) (3 / 2) (-y ^ 2 / v) =
      v / 2 * Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / v) +
        1 / 2 * (v / (v + y ^ 2)) ^ ((v + 1) / 2) := by
  have hz : -y ^ 2 / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) hv.le
  have hrc := ordinaryHypergeometricPfaff_rainville_contiguous (1 / 2) ((v + 1) / 2)
    half_add_nat_ne_zero hz
  rw [show (v + 1) / 2 - (1 / 2 : ℝ) = v / 2 by ring,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    show (v + 1) / 2 + 1 = (v + 3) / 2 by ring] at hrc
  have hself := ordinaryHypergeometricPfaff_self_left (3 / 2) ((v + 1) / 2) half_add_nat_ne_zero
    (by linarith : -y ^ 2 / v < 1 / 2)
  have h1z : (1 - (-y ^ 2 / v)) ^ (-((v + 1) / 2)) = (v / (v + y ^ 2)) ^ ((v + 1) / 2) := by
    have hpos : 0 < (v + y ^ 2) / v := by positivity
    have heq : 1 - (-y ^ 2 / v) = (v + y ^ 2) / v := by
      field_simp [hv.ne']
      ring
    rw [heq, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]
  rw [hself, h1z] at hrc
  exact hrc.symm

/-! ### `(3.1)`: Hypergeometric Expression for Student's $t$ CDF -/

/-- Equation `(3.1)` (`Hu-Hu-Huang-Li-2026-2-6.tex:352`) via `Real.ordinaryHypergeometricPfaff`,
valid for all `0 < v` and all `x : ℝ`. -/
theorem cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff {v : ℝ} (hv : 0 < v) (x : ℝ) :
    cdf (studentTMeasure v) x =
      1 / 2 + x * Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2)) *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-x ^ 2 / v) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t →
      cdf (studentTMeasure v) t =
        1 / 2 + t * Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2)) *
          Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-t ^ 2 / v) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · have hneg := cdf_studentTMeasure_neg hv x
      rw [hnonneg (-x) (by linarith), neg_sq] at hneg
      have hneg' : 1 / 2 + (-x) * Real.Gamma ((v + 1) / 2) /
            (√(v * Real.pi) * Real.Gamma (v / 2)) *
            Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-x ^ 2 / v) =
          1 / 2 - x * Real.Gamma ((v + 1) / 2) /
            (√(v * Real.pi) * Real.Gamma (v / 2)) *
            Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-x ^ 2 / v) := by ring
      linarith
  intro t ht
  let u : ℝ := t ^ 2 / (v + t ^ 2)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp only [u]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have h1u : 1 - u = v / (v + t ^ 2) := by
    dsimp only [u]
    field_simp [(by positivity : v + t ^ 2 ≠ 0)]
    ring
  have hzt : -t ^ 2 / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) hv.le
  have hzlt : -t ^ 2 / v < 1 / 2 := by linarith
  have hpf : Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-t ^ 2 / v) =
      (1 - (-t ^ 2 / v)) ^ (-((v + 1) / 2)) *
        ordinaryHypergeometric ((v + 1) / 2) 1 (3 / 2) u := by
    rw [Real.ordinaryHypergeometricPfaff_symm (1 / 2) ((v + 1) / 2) half_add_nat_ne_zero hzlt,
      Real.ordinaryHypergeometricPfaff_def]
    have hden : -t ^ 2 / v - 1 = -(v + t ^ 2) / v := by
      field_simp [hv.ne']
      ring
    have harg : (-t ^ 2 / v) / (-t ^ 2 / v - 1) = u := by
      dsimp only [u]
      rw [hden]
      field_simp [hv.ne', (by positivity : v + t ^ 2 ≠ 0)]
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, harg]
  have h1z : 1 - (-t ^ 2 / v) = (1 - u)⁻¹ := by
    rw [h1u, inv_div]
    field_simp [hv.ne']
    ring
  have h1u_pos : 0 < 1 - u := by linarith
  have hpow : u ^ (1 / 2 : ℝ) * (1 - u) ^ (v / 2) =
      t / √v * (1 - (-t ^ 2 / v)) ^ (-((v + 1) / 2)) := by
    rw [h1z, Real.inv_rpow h1u_pos.le, Real.rpow_neg h1u_pos.le, inv_inv,
      show (v + 1) / 2 = v / 2 + 1 / 2 by ring, Real.rpow_add h1u_pos,
      ← Real.sqrt_eq_rpow u, ← Real.sqrt_eq_rpow (1 - u)]
    have hsu : √u = t / √(v + t ^ 2) := by
      dsimp only [u]
      rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht]
    have hs1u : √(1 - u) = √v / √(v + t ^ 2) := by
      rw [h1u, Real.sqrt_div hv.le]
    rw [hsu, hs1u]
    have hsv : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
    have hsvt : √(v + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hsv, hsvt]
  have hbeta : ProbabilityTheory.beta (1 / 2) (v / 2) =
      √Real.pi * Real.Gamma (v / 2) / Real.Gamma ((v + 1) / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + v / 2 = (v + 1) / 2 by ring]
  have hv2 : 0 < v / 2 := half_pos hv
  have hsym := regularizedIncompleteBeta_symm one_half_pos hv2 u
  rw [h1u] at hsym
  rw [cdf_studentTMeasure_eq hv t, ite_eq_right (not_lt.mpr ht)]
  have hreg := TauCeti.regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric
    one_half_pos hv2 hu0 hu1
  rw [show (1 / 2 : ℝ) + v / 2 = (v + 1) / 2 by ring,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hreg
  have hsub : 1 - regularizedIncompleteBeta (v / 2) (1 / 2) (v / (v + t ^ 2)) / 2 =
      1 / 2 + regularizedIncompleteBeta (1 / 2) (v / 2) u / 2 := by linarith
  rw [hsub, hreg, hpow, hbeta, hpf, Real.sqrt_mul hv.le]
  have hG1 : Real.Gamma ((v + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (v / 2) ≠ 0 := (Real.Gamma_pos_of_pos hv2).ne'
  have hsv : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
  have hsp : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hG1, hG2, hsv, hsp]

/-- Equation `(3.1)` (`Hu-Hu-Huang-Li-2026-2-6.tex:352`) directly with the power series
`ordinaryHypergeometric` when `|x| < √v` (i.e. `|-x ^ 2 / v| < 1`). -/
theorem cdf_studentTMeasure_eq_ordinaryHypergeometric {v : ℝ} (hv : 0 < v) {x : ℝ}
    (hx : |x| < √v) :
    cdf (studentTMeasure v) x =
      1 / 2 + x * Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2)) *
        ordinaryHypergeometric (1 / 2) ((v + 1) / 2) (3 / 2) (-x ^ 2 / v) := by
  have hx2 : x ^ 2 < v := by
    have hlt : |x| < |√v| := by rwa [abs_of_pos (Real.sqrt_pos.mpr hv)]
    have hsq := sq_lt_sq.mpr hlt
    simpa [Real.sq_sqrt hv.le] using hsq
  have hgt : -1 < -x ^ 2 / v := by
    rw [lt_div_iff₀ hv, neg_one_mul]
    linarith
  have hlt : -x ^ 2 / v < 1 / 2 := by
    have hle : -x ^ 2 / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hv.le
    linarith
  rw [cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff hv x,
    Real.ordinaryHypergeometricPfaff_eq_of_Ioo (1 / 2) ((v + 1) / 2) half_add_nat_ne_zero hgt hlt]

/-! ### `(3.2)`: Equivalence $J_{v+2} < J_v \iff 1 < G(v, y)$ -/

/-- Exact concentration probability in terms of `studentTJ` (`Hu-Hu-Huang-Li-2026-2-6.tex:363`). -/
theorem studentTJ_eq_measureReal_abs_le {v y : ℝ} (hv : 2 < v) (hy : 0 ≤ y) :
    studentTJ v y = (studentTMeasure v).real {x | |x| ≤ y * √(v / (v - 2))} := by
  have hv0 : 0 < v := by linarith
  let _ := isProbabilityMeasure_studentTMeasure hv0
  let r : ℝ := y * √(v / (v - 2))
  have hr : 0 ≤ r := by positivity
  have hmap := (studentTMeasure v).cdf_map_abs_of_isNegInvariant hr
  rw [Measure.cdf_map _ _ continuous_abs.measurable.aemeasurable] at hmap
  have hpre : (|·|) ⁻¹' Iic r = {x : ℝ | |x| ≤ r} := rfl
  rw [hpre] at hmap
  rw [studentTJ_def]
  exact hmap.symm

/-- `studentTJ v y > 0` for all `v > 2` and `y > 0`. -/
theorem studentTJ_pos {v y : ℝ} (hv : 2 < v) (hy : 0 < y) : 0 < studentTJ v y := by
  have hv0 : 0 < v := by linarith
  have harg : 0 < y * √(v / (v - 2)) := mul_pos hy (Real.sqrt_pos.mpr (div_pos hv0 (by linarith)))
  have h0 : cdf (studentTMeasure v) 0 = 1 / 2 := by
    have hn := cdf_studentTMeasure_neg hv0 0
    rw [neg_zero] at hn
    linarith
  rw [studentTJ_def]
  linarith [strictMono_cdf_studentTMeasure hv0 harg, h0]

/-- Representation of `studentTJ` via `Real.ordinaryHypergeometricPfaff`
(`Hu-Hu-Huang-Li-2026-2-6.tex:365`). -/
theorem studentTJ_eq_ordinaryHypergeometricPfaff {v y : ℝ} (hv : 2 < v) :
    studentTJ v y =
      2 * y * √(v / (v - 2)) * Real.Gamma ((v + 1) / 2) /
          (√(v * Real.pi) * Real.Gamma (v / 2)) *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / (v - 2)) := by
  have hv0 : 0 < v := by linarith
  have hsq : -(y * √(v / (v - 2))) ^ 2 / v = -y ^ 2 / (v - 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv0.le (by linarith))]
    field_simp [hv0.ne', (by linarith : v - 2 ≠ 0)]
  rw [studentTJ_def, cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff hv0, hsq]
  ring

/-- For `v > 0` and `0 ≤ x`,
`cdf (studentTMeasure v) x - 1 / 2 = ∫ t in 0..x, studentTPDFReal v t`. -/
theorem cdf_studentTMeasure_sub_half_eq_integral {v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) :
    cdf (studentTMeasure v) x - 1 / 2 = ∫ t in (0 : ℝ)..x, studentTPDFReal v t := by
  let _ := isProbabilityMeasure_studentTMeasure hv
  have h0 : cdf (studentTMeasure v) 0 = 1 / 2 := by
    have hn := cdf_studentTMeasure_neg hv 0
    rw [neg_zero] at hn
    linarith
  rw [← h0, ← Measure.measureReal_Ioc_eq_cdf_sub (studentTMeasure v) hx,
    measureReal_studentTMeasure, ← intervalIntegral.integral_of_le hx]

private lemma studentTJ_sub_succ_two_eq {v y : ℝ} (hv : 2 < v) (hy : 0 < y) :
    studentTJ v y - studentTJ (v + 2) y =
      (2 * (Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2))) *
        (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2))) * (studentTG v y - 1) := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v - 2 := by linarith
  have hv2pos : 2 < v + 2 := by linarith
  have hG1 : Real.Gamma ((v + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (v / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma ((v + 3) / 2) = (v + 1) / 2 * Real.Gamma ((v + 1) / 2) := by
    rw [show (v + 3) / 2 = (v + 1) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG4 : Real.Gamma ((v + 2) / 2) = v / 2 * Real.Gamma (v / 2) := by
    rw [show (v + 2) / 2 = v / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  let C : ℝ := Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2))
  have hJv : studentTJ v y =
      2 * y * √(v / (v - 2)) * C *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / (v - 2)) := by
    rw [studentTJ_eq_ordinaryHypergeometricPfaff hv]
    dsimp only [C]
    ring
  have hJv2 : studentTJ (v + 2) y =
      2 * y * ((v + 1) / v) * C *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 3) / 2) (3 / 2) (-y ^ 2 / v) := by
    rw [studentTJ_eq_ordinaryHypergeometricPfaff hv2pos,
      show v + 2 + 1 = v + 3 by ring, show v + 2 - 2 = v by ring, hG3, hG4]
    have hsp : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsv : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv0
    have hsv2 : √(v + 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
    dsimp only [C]
    rw [Real.sqrt_div (by linarith : 0 ≤ v + 2), Real.sqrt_mul hv0.le,
      Real.sqrt_mul (by linarith : 0 ≤ v + 2)]
    field_simp [hG1, hG2, hsp, hsv, hsv2, hv0.ne']
  have hshift := ordinaryHypergeometricPfaff_half_student_shift hv0 y
  have hint_y : y * C *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / v) =
      ∫ t in (0 : ℝ)..y, studentTPDFReal v t := by
    have hc := cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff hv0 y
    have hi := @cdf_studentTMeasure_sub_half_eq_integral v y hv0 hy.le
    have hc' : cdf (studentTMeasure v) y = 1 / 2 + y * C *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / v) := by
      rw [hc]
      dsimp only [C]
      ring
    linarith
  have hint_yu : y * √(v / (v - 2)) * C *
        Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / (v - 2)) =
      ∫ t in (0 : ℝ)..(y * √(v / (v - 2))), studentTPDFReal v t := by
    have hsq : -(y * √(v / (v - 2))) ^ 2 / v = -y ^ 2 / (v - 2) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hv0.le hv2.le)]
      field_simp [hv0.ne', hv2.ne']
    have hc := cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff hv0 (y * √(v / (v - 2)))
    have hi := @cdf_studentTMeasure_sub_half_eq_integral v (y * √(v / (v - 2))) hv0
      (by positivity)
    rw [hsq] at hc
    have hc' : cdf (studentTMeasure v) (y * √(v / (v - 2))) =
        1 / 2 + y * √(v / (v - 2)) * C *
          Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / (v - 2)) := by
      rw [hc]
      dsimp only [C]
      ring
    linarith
  have hint_diff : ∫ t in y..(y * √(v / (v - 2))), studentTPDFReal v t =
      (∫ t in (0 : ℝ)..(y * √(v / (v - 2))), studentTPDFReal v t) -
        ∫ t in (0 : ℝ)..y, studentTPDFReal v t := by
    have h1 : IntervalIntegrable (studentTPDFReal v) volume 0 y :=
      (integrable_studentTPDFReal v).intervalIntegrable
    have h2 : IntervalIntegrable (studentTPDFReal v) volume y (y * √(v / (v - 2))) :=
      (integrable_studentTPDFReal v).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint_eq : ∫ t in y..(y * √(v / (v - 2))), studentTPDFReal v t =
      C * ∫ t in y..(y * √(v / (v - 2))), (v / (v + t ^ 2)) ^ ((v + 1) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [studentTPDFReal_of_pos hv0]
    dsimp only [C]
    congr 1
    have h1 : 0 < 1 + t ^ 2 / v := by positivity
    have heq : (1 + t ^ 2 / v)⁻¹ = v / (v + t ^ 2) := by
      field_simp [hv0.ne']
    rw [Real.rpow_neg h1.le, ← Real.inv_rpow h1.le, heq]
  have hG_eq : C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) * studentTG v y =
      ∫ t in y..(y * √(v / (v - 2))), studentTPDFReal v t := by
    rw [hint_eq, studentTG_def, studentTU_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (v / (v + t ^ 2)) ^ ((v + 1) / 2)) hy.ne' (a := 1) (b := √(v / (v - 2)))
    rw [mul_one, smul_eq_mul] at hcomp
    have hker : ∫ x in (1 : ℝ)..√(v / (v - 2)), studentTKer (y ^ 2) v x =
        (v / (v + y ^ 2)) ^ (-((v + 1) / 2)) *
          ∫ x in (1 : ℝ)..√(v / (v - 2)), (v / (v + (y * x) ^ 2)) ^ ((v + 1) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [studentTKer_def, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        inv_div, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hvy : v + y ^ 2 ≠ 0 := by positivity
      have hvyx : v + y ^ 2 * x ^ 2 ≠ 0 := by positivity
      field_simp [hvy, hvyx, hv0.ne']
    rw [hker]
    have hinv : (v / (v + y ^ 2)) ^ ((v + 1) / 2) * (v / (v + y ^ 2)) ^ (-((v + 1) / 2)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) *
          (v * ((v / (v + y ^ 2)) ^ (-((v + 1) / 2)) *
            ∫ x in (1 : ℝ)..√(v / (v - 2)), (v / (v + (y * x) ^ 2)) ^ ((v + 1) / 2)))
        = C * ((v / (v + y ^ 2)) ^ ((v + 1) / 2) * (v / (v + y ^ 2)) ^ (-((v + 1) / 2))) *
            (y * ∫ x in (1 : ℝ)..√(v / (v - 2)), (v / (v + (y * x) ^ 2)) ^ ((v + 1) / 2)) := by
          field_simp [hv0.ne']
      _ = C * ∫ t in y..(y * √(v / (v - 2))), (v / (v + t ^ 2)) ^ ((v + 1) / 2) := by
          rw [hinv, mul_one, hcomp, ← mul_assoc y, mul_inv_cancel₀ hy.ne', one_mul]
  have hsplit : studentTJ (v + 2) y =
      2 * (∫ t in (0 : ℝ)..y, studentTPDFReal v t) +
        2 * C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) := by
    calc studentTJ (v + 2) y
        = 2 * y * ((v + 1) / v) * C *
            Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 3) / 2) (3 / 2) (-y ^ 2 / v) := hJv2
      _ = 4 * y * C / v *
            ((v + 1) / 2 *
              Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 3) / 2) (3 / 2) (-y ^ 2 / v)) := by
          ring
      _ = 4 * y * C / v *
            (v / 2 * Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2) (-y ^ 2 / v) +
              1 / 2 * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) := by
          rw [hshift]
      _ = 2 * (y * C * Real.ordinaryHypergeometricPfaff (1 / 2) ((v + 1) / 2) (3 / 2)
              (-y ^ 2 / v)) +
            2 * C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) := by
          field_simp [hv0.ne']
          ring
      _ = 2 * (∫ t in (0 : ℝ)..y, studentTPDFReal v t) +
            2 * C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) := by
          rw [hint_y]
  have hJv_int :
      studentTJ v y = 2 * (∫ t in (0 : ℝ)..(y * √(v / (v - 2))), studentTPDFReal v t) := by
    rw [hJv, ← hint_yu]
    ring
  rw [hJv_int, hsplit]
  have hsub : 2 * (∫ t in (0 : ℝ)..(y * √(v / (v - 2))), studentTPDFReal v t) -
      (2 * (∫ t in (0 : ℝ)..y, studentTPDFReal v t) +
        2 * C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2))) =
      2 * ((∫ t in y..(y * √(v / (v - 2))), studentTPDFReal v t) -
        C * (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2))) := by
    rw [hint_diff]
    ring
  rw [hsub, ← hG_eq]
  dsimp only [C]
  ring

private lemma studentT_scale_fac_pos {v y : ℝ} (hv : 2 < v) (hy : 0 < y) :
    0 < 2 * (Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2))) *
      (y / v * (v / (v + y ^ 2)) ^ ((v + 1) / 2)) := by
  have hv0 : 0 < v := by linarith
  have hC : 0 < Real.Gamma ((v + 1) / 2) / (√(v * Real.pi) * Real.Gamma (v / 2)) :=
    studentT_const_pos hv0
  have hvp : 0 < (v / (v + y ^ 2)) ^ ((v + 1) / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Equivalence `(3.2)` (`Hu-Hu-Huang-Li-2026-2-6.tex:373-421`):
for all `v > 2` and `y > 0`, `studentTJ (v + 2) y < studentTJ v y ↔ 1 < studentTG v y`. -/
theorem studentTJ_succ_two_lt_iff {v y : ℝ} (hv : 2 < v) (hy : 0 < y) :
    studentTJ (v + 2) y < studentTJ v y ↔ 1 < studentTG v y := by
  have hdiff := studentTJ_sub_succ_two_eq hv hy
  have hpos := studentT_scale_fac_pos hv hy
  rw [← sub_pos, hdiff]
  constructor <;> intro h <;> nlinarith

/-- Dual equivalence of `(3.2)` (`Hu-Hu-Huang-Li-2026-2-6.tex:423-427`):
for `v > 2` and `y > 0`, `studentTJ v y < studentTJ (v + 2) y ↔ studentTG v y < 1`. -/
theorem studentTJ_lt_succ_two_iff {v y : ℝ} (hv : 2 < v) (hy : 0 < y) :
    studentTJ v y < studentTJ (v + 2) y ↔ studentTG v y < 1 := by
  have hdiff := studentTJ_sub_succ_two_eq hv hy
  have hpos := studentT_scale_fac_pos hv hy
  rw [← sub_neg, hdiff]
  constructor <;> intro h <;> nlinarith

/-! ### Gaussian Limit (`Hu-Hu-Huang-Li-2026-2-6.tex:438-442`) -/

/-- Upgraded Gaussian limit `F_v(y * √(v / (v - 2))) → Φ(y)` as `v → +∞`. -/
theorem tendsto_cdf_studentTMeasure_scaled_atTop (y : ℝ) :
    Tendsto (fun v : ℝ ↦ cdf (studentTMeasure v) (y * √(v / (v - 2)))) atTop
      (𝓝 (cdf (gaussianReal 0 1) y)) := by
  have harg : Tendsto (fun v : ℝ ↦ y * √(v / (v - 2))) atTop (𝓝 y) := by
    have hratio : Tendsto (fun v : ℝ ↦ v / (v - 2)) atTop (𝓝 1) := by
      have h1 : (fun v : ℝ ↦ v / (v - 2)) =ᶠ[atTop] (fun v : ℝ ↦ 1 + 2 / (v - 2)) := by
        filter_upwards [eventually_gt_atTop (2 : ℝ)] with v hv
        field_simp [(by linarith : v - 2 ≠ 0)]
        ring
      refine Tendsto.congr' h1.symm ?_
      have hsub : Tendsto (fun v : ℝ ↦ v - 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun v hv ↦ by linarith⟩
      have h2 : Tendsto (fun v : ℝ ↦ (2 : ℝ) / (v - 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub
      simpa using tendsto_const_nhds.add h2
    have hsqrt : Tendsto (fun v : ℝ ↦ √(v / (v - 2))) atTop (𝓝 1) := by
      simpa [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hratio
    simpa [mul_one] using tendsto_const_nhds.mul hsqrt
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hPhi_cont : ContinuousAt (cdf (gaussianReal 0 1)) y :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).continuousAt
  obtain ⟨δ, hδ, hPhi_ball⟩ := Metric.continuousAt_iff.mp hPhi_cont (ε / 2) (half_pos hε)
  let a : ℝ := y - δ / 2
  let b : ℝ := y + δ / 2
  have ha_lt : a < y := by dsimp only [a]; linarith
  have hb_gt : y < b := by dsimp only [b]; linarith
  have hPhi_a : cdf (gaussianReal 0 1) y - ε / 2 < cdf (gaussianReal 0 1) a := by
    have hd := @hPhi_ball a (by dsimp only [a]; rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hPhi_b : cdf (gaussianReal 0 1) b < cdf (gaussianReal 0 1) y + ε / 2 := by
    have hd := @hPhi_ball b (by dsimp only [b]; rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.2]
  have hlim_a := (ProbabilityTheory.tendsto_cdf_studentTMeasure_atTop a).eventually
    (lt_mem_nhds (by linarith : cdf (gaussianReal 0 1) y - ε < cdf (gaussianReal 0 1) a))
  have hlim_b := (ProbabilityTheory.tendsto_cdf_studentTMeasure_atTop b).eventually
    (gt_mem_nhds (by linarith : cdf (gaussianReal 0 1) b < cdf (gaussianReal 0 1) y + ε))
  have harg_mem : ∀ᶠ v : ℝ in atTop, a ≤ y * √(v / (v - 2)) ∧ y * √(v / (v - 2)) ≤ b := by
    have h1 := (harg.eventually (lt_mem_nhds ha_lt)).mono fun _ h ↦ h.le
    have h2 := (harg.eventually (gt_mem_nhds hb_gt)).mono fun _ h ↦ h.le
    exact h1.and h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_a.and (hlim_b.and harg_mem))
  refine ⟨N, fun v hv ↦ ?_⟩
  obtain ⟨hFa, hFb, hlo, hhi⟩ := hN v hv
  have hmono := monotone_cdf (studentTMeasure v)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmono hlo], by linarith [hmono hhi]⟩

/-- Convergence of `studentTJ v y` to `2 * Φ(y) - 1` along `v : ℕ`. -/
theorem tendsto_studentTJ_nat_atTop (y : ℝ) :
    Tendsto (fun v : ℕ ↦ studentTJ (v : ℝ) y) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) y - 1)) := by
  have h : Tendsto (fun v : ℝ ↦ studentTJ v y) atTop (𝓝 (2 * cdf (gaussianReal 0 1) y - 1)) := by
    simp_rw [studentTJ_def]
    exact (tendsto_const_nhds.mul (tendsto_cdf_studentTMeasure_scaled_atTop y)).sub
      tendsto_const_nhds
  exact h.comp tendsto_natCast_atTop_atTop

/-! ### Subsection 3.1: The Case $y \in (0, 1]$ (`Hu-Hu-Huang-Li-2026-2-6.tex:446-481`) -/

private lemma continuousOn_studentTKer {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (s : Set ℝ) :
    ContinuousOn (studentTKer a v) s := by
  have heq : studentTKer a v = fun x ↦ ((v + a) / (v + a * x ^ 2)) ^ ((v + 1) / 2) := by
    ext x
    exact studentTKer_def a v x
  rw [heq]
  have hden : ∀ x : ℝ, v + a * x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hq : ContinuousOn (fun x : ℝ ↦ (v + a) / (v + a * x ^ 2)) s :=
    (Continuous.div continuous_const
      (continuous_const.add (continuous_const.mul (continuous_pow 2))) hden).continuousOn
  exact hq.rpow_const fun x _ ↦ Or.inl (by positivity)

private lemma studentTKer_one_gt_two_sub {v x : ℝ} (hv : 0 < v) (hx : 1 < x) :
    2 - x < studentTKer 1 v x := by
  let g : ℝ → ℝ := fun t ↦ studentTKer 1 v t
  let gp : ℝ → ℝ := fun t ↦ -((v + 1) * t / (v + t ^ 2)) * g t
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ by
    dsimp only [g]
    rw [studentTKer_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hg_exp : ∀ t : ℝ, g t =
      Real.exp (((v + 1) / 2) * (Real.log (v + 1) - Real.log (v + t ^ 2))) := by
    intro t
    dsimp only [g]
    rw [studentTKer_def, Real.rpow_def_of_pos (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring_nf
  have hderiv_g : ∀ t : ℝ, HasDerivAt g (gp t) t := by
    intro t
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (v + s ^ 2)) (2 * t / (v + t ^ 2)) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ v + s ^ 2) (0 + 2 * t) t :=
        (hasDerivAt_const t v).add (by simpa using (hasDerivAt_pow 2 t))
      simpa using hinner.log (by positivity)
    have hexp_arg : HasDerivAt
        (fun s : ℝ ↦ ((v + 1) / 2) * (Real.log (v + 1) - Real.log (v + s ^ 2)))
        (-((v + 1) * t / (v + t ^ 2))) t := by
      have hsub := ((hasDerivAt_const t (Real.log (v + 1))).sub hlog).const_mul ((v + 1) / 2)
      convert hsub using 1
      field_simp [(by positivity : v + t ^ 2 ≠ 0)]
      ring
    have he := hexp_arg.exp
    have heq :
        (fun s : ℝ ↦ Real.exp (((v + 1) / 2) * (Real.log (v + 1) - Real.log (v + s ^ 2)))) =
          g :=
      funext (fun s ↦ (hg_exp s).symm)
    rw [heq, ← hg_exp t] at he
    convert he using 1
    dsimp only [gp]
    ring
  have hderiv_gp : ∀ t : ℝ,
      HasDerivAt gp (g t * (v + 1) / (v + t ^ 2) ^ 2 * ((v + 2) * t ^ 2 - v)) t := by
    intro t
    have hden : v + t ^ 2 ≠ 0 := by positivity
    have hfrac : HasDerivAt (fun s : ℝ ↦ -((v + 1) * s / (v + s ^ 2)))
        (-((v + 1) * (v - t ^ 2) / (v + t ^ 2) ^ 2)) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ (v + 1) * s) ((v + 1) * 1) t :=
        (hasDerivAt_id t).const_mul (v + 1)
      have hden_d : HasDerivAt (fun s : ℝ ↦ v + s ^ 2) (0 + 2 * t) t :=
        (hasDerivAt_const t v).add (by simpa using (hasDerivAt_pow 2 t))
      have hd := (hnum.div hden_d hden).neg
      convert hd using 1
      field_simp [hden]
      ring
    have hprod := hfrac.mul (hderiv_g t)
    convert hprod using 1
    dsimp only [gp]
    field_simp [hden]
    ring
  have hgp_mono : StrictMonoOn gp (Ici 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun t _ ↦ (hderiv_gp t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_gp t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hgt : 0 < (v + 2) * t ^ 2 - v := by
      have ht2 : 1 < t ^ 2 := by nlinarith [ht.out]
      nlinarith
    exact mul_pos (div_pos (mul_pos (hg_pos t) (by linarith)) (by positivity)) hgt
  have hgp1 : gp 1 = -1 := by
    dsimp only [gp, g]
    rw [studentTKer_def]
    norm_num
    rw [div_self (by positivity)]
    norm_num
  let h : ℝ → ℝ := fun t ↦ g t - (2 - t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (gp t + 1) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 - s) (0 - 1) t :=
      (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
    convert (hderiv_g t).sub hlin using 1
    ring
  have hh_mono : StrictMonoOn h (Ici 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hlt : gp 1 < gp t := hgp_mono (mem_Ici.mpr le_rfl) ht.out.le ht.out
    linarith [hgp1]
  have hh1 : h 1 = 0 := by
    dsimp only [h, g]
    rw [studentTKer_def, one_pow, mul_one, div_self (by positivity), Real.one_rpow]
    norm_num
  have hpos := hh_mono (mem_Ici.mpr le_rfl) hx.le hx
  dsimp only [h] at hpos
  linarith

/-- Unconditional elementary lower bound replacing the citation of `[SHS24b, Theorem 1.3 (vii)]`
(`Hu-Hu-Huang-Li-2026-2-6.tex:456-459`): for all `v ≥ 3`, `1 < studentTG v 1`. -/
theorem studentTG_one_gt_one {v : ℝ} (hv : 3 ≤ v) : 1 < studentTG v 1 := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v - 2 := by linarith
  let u : ℝ := studentTU v
  have hu1 : 1 < u := by
    dsimp only [u]
    rw [studentTU_def, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hv2]
    linarith
  have hker_cont : ContinuousOn (fun x : ℝ ↦ studentTKer 1 v x) (Icc 1 u) :=
    continuousOn_studentTKer zero_le_one hv0 (Icc 1 u)
  have hlin_cont : ContinuousOn (fun x : ℝ ↦ (2 - x : ℝ)) (Icc 1 u) := by fun_prop
  have hlt_int : ∫ x in (1 : ℝ)..u, (2 - x) < ∫ x in (1 : ℝ)..u, studentTKer 1 v x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu1
      hlin_cont hker_cont ?_ ⟨u, right_mem_Icc.mpr hu1.le, studentTKer_one_gt_two_sub hv0 hu1⟩
    intro x hx
    exact (studentTKer_one_gt_two_sub hv0 hx.1).le
  have hint_lin : ∫ x in (1 : ℝ)..u, (2 - x) = 2 * u - u ^ 2 / 2 - 3 / 2 := by
    let F : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2 / 2
    have hF : ∀ x ∈ uIcc (1 : ℝ) u, HasDerivAt F (2 - x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      have h2 := (hasDerivAt_pow 2 x).div_const 2
      convert h1.sub h2 using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((uIcc_of_le hu1.le ▸ hlin_cont).intervalIntegrable)]
    dsimp only [F]
    ring
  have hlin_gt : 1 < v * (2 * u - u ^ 2 / 2 - 3 / 2) := by
    have hu2 : u ^ 2 = v / (v - 2) := by
      dsimp only [u]
      rw [studentTU_def]
      exact Real.sq_sqrt (div_nonneg hv0.le hv2.le)
    have hlhs_pos : 0 < 2 * v * (v - 2) * u := by positivity
    have hrhs_pos : 0 < 2 * v ^ 2 - 2 * v - 2 := by nlinarith
    have hsq_lt : (2 * v ^ 2 - 2 * v - 2) ^ 2 < (2 * v * (v - 2) * u) ^ 2 := by
      rw [mul_pow, hu2]
      have hpow_eq : (2 * v * (v - 2)) ^ 2 * (v / (v - 2)) = 4 * v ^ 3 * (v - 2) := by
        field_simp [hv2.ne']
        ring
      rw [hpow_eq]
      nlinarith [show 0 < v ^ 2 - 2 * v - 1 by nlinarith]
    have hlt_prod : 2 * v ^ 2 - 2 * v - 2 < 2 * v * (v - 2) * u :=
      (abs_lt_of_sq_lt_sq' hsq_lt hlhs_pos.le).2
    have heq_alg : v * (2 * u - u ^ 2 / 2 - 3 / 2) - 1 =
        (2 * v * (v - 2) * u - (2 * v ^ 2 - 2 * v - 2)) / (v - 2) := by
      rw [hu2]
      field_simp [hv2.ne']
      ring
    linarith [div_pos (sub_pos.mpr hlt_prod) hv2]
  rw [studentTG_def, one_pow]
  exact hlin_gt.trans (by rw [← hint_lin]; exact mul_lt_mul_of_pos_left hlt_int hv0)

/-- Monotonicity of the comparison kernel for `y ∈ (0, 1]`
(`Hu-Hu-Huang-Li-2026-2-6.tex:448-455`): `studentTG v 1 ≤ studentTG v y`. -/
theorem studentTG_ge_of_mem_Ioc {v y : ℝ} (hv : 3 ≤ v) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    studentTG v 1 ≤ studentTG v y := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v - 2 := by linarith
  have hu1 : 1 ≤ studentTU v := by
    rw [studentTU_def, Real.le_sqrt (by norm_num) (div_nonneg hv0.le hv2.le), one_pow,
      le_div_iff₀ hv2]
    linarith
  rw [studentTG_def, studentTG_def, one_pow]
  refine mul_le_mul_of_nonneg_left ?_ hv0.le
  refine intervalIntegral.integral_mono_on hu1 ?_ ?_ fun x hx ↦ ?_
  · exact (continuousOn_studentTKer zero_le_one hv0 (uIcc 1 (studentTU v))).intervalIntegrable
  · exact (continuousOn_studentTKer (sq_nonneg y) hv0 (uIcc 1 (studentTU v))).intervalIntegrable
  · rw [studentTKer_def, studentTKer_def]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hx2)]

/-- Key inequality for `y ∈ (0, 1]` (`Hu-Hu-Huang-Li-2026-2-6.tex:460-464`): `1 < studentTG v y`
and `studentTJ (v + 2) y < studentTJ v y` for all `v ≥ 3`. -/
theorem studentTG_gt_one_of_mem_Ioc {v y : ℝ} (hv : 3 ≤ v) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    1 < studentTG v y ∧ studentTJ (v + 2) y < studentTJ v y := by
  have hgt : 1 < studentTG v y :=
    (studentTG_one_gt_one hv).trans_le (studentTG_ge_of_mem_Ioc hv hy0 hy1)
  exact ⟨hgt, (studentTJ_succ_two_lt_iff (by linarith) hy0).mpr hgt⟩

end Papers.arxiv_2602_06758
