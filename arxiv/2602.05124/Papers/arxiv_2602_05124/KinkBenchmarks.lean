module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Stanley Osher, "Scalable
   Fixed-Point Framework for High-Dimensional Hamilton-Jacobi Equations", arXiv:2602.05124 (v1),
   https://arxiv.org/abs/2602.05124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05124.MultiInit
public import Papers.arxiv_2602_05124.SmoothBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Smooth Initial Data and Multi-Initialization Kink Benchmarks

Formalizes Sections 3.2 and 3.3 (`\label{sec:experiments}`) of Yesom Park and Stanley Osher,
*Scalable Fixed-Point Framework for High-Dimensional Hamilton--Jacobi Equations*
(`arXiv:2602.05124v1`):

1. **Non-smooth / non-convex initial data** (`\label{fig:non_smooth}`, `\label{fig:non_smooth_log}`,
   `main.tex` lines 991--1028): `absQuadInit` (`g(x) = x |x|`, `HasDerivAt` `2 * |x|`,
   `LipschitzWith 2`, non-convexity, coercive Bolza `IsGLB` for `0 < t < 1 / 2`), `logQuadInit`
   (`g(x) = x ^ 2 * log (2 + |x|)`), and `logOneQuadInit` (`g(x) = x ^ 2 * log (1 + |x|)`,
   Figure 2 caption on line 1025 of `main.tex`), with continuity, evenness, nonnegativity,
   `HasDerivAt` `0` at `0`, and global Bolza `IsGLB` for all `0 < t`.
2. **Multi-initialization steady and unsteady kinks** (`\label{tab:comparison_steady_kink}`,
   `\label{tab:comparison_unsteady_kink}`, `main.tex` lines 1030--1138): global
   `√d`-Lipschitz continuity and evolutionary Crandall--Lions viscosity solution properties
   (`isEvolutiveHJSolutionOn_steadyKinkInit`, `isEvolutiveHJSolutionOn_unsteadyKinkInit`), exact
   `d`-dimensional Hopf--Lax value `-(∑ i, |x i|) - d * t / 2` for `steadyKinkInit`
   (non-differentiable at `0`) and `∑_{x_i < t / 2} (x_i - t / 2)` for `unsteadyKinkInit`
   (non-differentiable at `(t / 2, …, t / 2)`), characterization of all `2 ^ d` locally
   `0`-contracting orthant fixed points in the overlapping characteristic regions `(-t, t)^d` and
   `(0, t)^d`, and almost-sure multi-initialization recovery on `[-α, α]^d` via
   `probabilistic_completeness_uniformHypercube`.

## Main declarations

- Non-smooth initial data: `absQuadInit`, `hasDerivAt_absQuadInit`, `lipschitzWith_two_mul_abs`,
  `not_convexOn_absQuadInit`, `isGLB_optimalControlCost_absQuadInit`, `logQuadInit`,
  `continuous_logQuadInit`, `logQuadInit_neg`, `logQuadInit_nonneg`, `hasDerivAt_logQuadInit_zero`,
  `isGLB_optimalControlCost_logQuadInit`, `logOneQuadInit`, `continuous_logOneQuadInit`,
  `logOneQuadInit_neg`, `logOneQuadInit_nonneg`, `hasDerivAt_logOneQuadInit_zero`,
  `isGLB_optimalControlCost_logOneQuadInit`.
- Multi-initialization kinks: `boolVecEquivFin`, `orthantBasin`, `steadyKinkInit`,
  `lipschitzWith_steadyKinkInit`, `steadyKinkOp`, `steadyKinkCorner`, `hopfLax_steadyKinkInit`,
  `hopfLaxVal_steadyKinkInit`, `isEvolutiveHJSolutionOn_steadyKinkInit`,
  `not_differentiableAt_steadyKink_zero`, `steadyKinkOp_eq_picardHopfLaxOp`,
  `isLocalContractionAt_steadyKinkOp`, `steadyKink_multiInit_completeness`, `unsteadyKinkInit`,
  `lipschitzWith_unsteadyKinkInit`, `unsteadyKinkOp`, `unsteadyKinkCorner`,
  `hopfLax_unsteadyKinkInit`, `hopfLaxVal_unsteadyKinkInit`,
  `isEvolutiveHJSolutionOn_unsteadyKinkInit`, `not_differentiableAt_unsteadyKink`,
  `unsteadyKinkOp_eq_picardHopfLaxOp`, `isLocalContractionAt_unsteadyKinkOp`,
  `unsteadyKink_multiInit_completeness`.

## Source correspondence

- `main.tex`:
  - `\label{fig:non_smooth}` (Section 3.2.1, lines 992--1010): `absQuadInit`,
    `hasDerivAt_absQuadInit`, `lipschitzWith_two_mul_abs`, `not_convexOn_absQuadInit`,
    `isGLB_optimalControlCost_absQuadInit`.
  - `\label{fig:non_smooth_log}` (Section 3.2.2, lines 1012--1027): `logQuadInit`,
    `continuous_logQuadInit`, `logQuadInit_neg`, `logQuadInit_nonneg`,
    `hasDerivAt_logQuadInit_zero`, `isGLB_optimalControlCost_logQuadInit`, `logOneQuadInit`,
    `continuous_logOneQuadInit`, `logOneQuadInit_neg`, `logOneQuadInit_nonneg`,
    `hasDerivAt_logOneQuadInit_zero`, `isGLB_optimalControlCost_logOneQuadInit`.
  - `\label{tab:comparison_steady_kink}` (Section 3.3.1, lines 1033--1084): `steadyKinkInit`,
    `lipschitzWith_steadyKinkInit`, `hopfLax_steadyKinkInit`, `hopfLaxVal_steadyKinkInit`,
    `isEvolutiveHJSolutionOn_steadyKinkInit`, `not_differentiableAt_steadyKink_zero`,
    `steadyKinkOp`, `steadyKinkCorner`, `steadyKinkOp_eq_picardHopfLaxOp`,
    `isLocalContractionAt_steadyKinkOp`, `steadyKink_multiInit_completeness`.
  - `\label{tab:comparison_unsteady_kink}` (Section 3.3.2, lines 1086--1138): `unsteadyKinkInit`,
    `lipschitzWith_unsteadyKinkInit`, `hopfLax_unsteadyKinkInit`, `hopfLaxVal_unsteadyKinkInit`,
    `isEvolutiveHJSolutionOn_unsteadyKinkInit`, `not_differentiableAt_unsteadyKink`,
    `unsteadyKinkOp`, `unsteadyKinkCorner`, `unsteadyKinkOp_eq_picardHopfLaxOp`,
    `isLocalContractionAt_unsteadyKinkOp`, `unsteadyKink_multiInit_completeness`.

## Formalization notes

Note minor caption discrepancy in `fig:non_smooth_log` (`main.tex`, line 1025 vs line 1015),
documented in `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_05124

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Non-Smooth Initial Data Benchmarks -/

section NonSmoothBenchmarks

/-- Signed quadratic initial datum `absQuadInit x = x * |x|` on `ℝ`. -/
def absQuadInit (x : ℝ) : ℝ := x * |x|
theorem absQuadInit_def : absQuadInit = fun x : ℝ ↦ x * |x| := by funext x; rw [absQuadInit]
@[simp, grind =] theorem absQuadInit_apply (x : ℝ) : absQuadInit x = x * |x| := by rw [absQuadInit]

/-- Exact derivative `HasDerivAt absQuadInit (2 * |x|) x` at every `x : ℝ`. -/
theorem hasDerivAt_absQuadInit (x : ℝ) : HasDerivAt absQuadInit (2 * |x|) x := by
  rw [hasDerivAt_iff_tendsto]; have hzero : Tendsto (fun z : ℝ ↦ |z - x|) (𝓝 x) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun z : ℝ ↦ |z - x|).tendsto x
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hzero
  by_cases hzx : z = x
  · subst hzx; simp
  · have hpos : 0 < |z - x| := abs_pos.2 (sub_ne_zero.2 hzx)
    have hrem : |absQuadInit z - absQuadInit x - (z - x) * (2 * |x|)| ≤ |z - x| ^ 2 := by
      rw [absQuadInit_apply, absQuadInit_apply, sq_abs]
      rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hx, abs_of_nonneg hz, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [abs_of_nonneg hx, abs_of_neg hz, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [abs_of_neg hx, abs_of_nonneg hz, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [abs_of_neg hx, abs_of_neg hz, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
    simp only [Real.norm_eq_abs, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hrem (inv_nonneg.2 hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

/-- The derivative `x ↦ 2 * |x|` of `absQuadInit` is globally `2`-Lipschitz (`C^{1,1}`). -/
theorem lipschitzWith_two_mul_abs : LipschitzWith 2 (fun x : ℝ ↦ 2 * |x|) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_ofNat, Real.dist_eq, ← mul_sub, abs_mul, Nat.abs_ofNat]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) zero_le_two

/-- `absQuadInit` is not convex on `ℝ`. -/
theorem not_convexOn_absQuadInit : ¬ ConvexOn ℝ univ absQuadInit := by
  intro hconv; have h := hconv.2 (mem_univ (-2 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [absQuadInit_apply, smul_eq_mul] at h; norm_num at h

/-- Coercive Bolza optimal control representation for `absQuadInit` in the regime `0 < t < 1 / 2`:
`TauCeti.hopfLax burgersQuad absQuadInit t x` equals `hopfLaxVal` and is the greatest lower bound of
`optimalControlCost burgersQuad absQuadInit t` over all steering controls on `[0, t]`. -/
theorem isGLB_optimalControlCost_absQuadInit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (x : ℝ) :
    IsGLB {c : ℝ | ∃ (y₀ : ℝ) (q : ℝ → ℝ),
      IntegrableOn q (Icc 0 t) ∧ IntegrableOn (burgersQuad ∘ q) (Icc 0 t) ∧
        y₀ + (∫ s in Icc 0 t, q s) = x ∧
        optimalControlCost burgersQuad absQuadInit t y₀ q = c}
      (TauCeti.hopfLax burgersQuad absQuadInit t x) ∧
      hopfLaxVal burgersQuad absQuadInit t x = TauCeti.hopfLax burgersQuad absQuadInit t x := by
  have h12 : 0 < 1 - 2 * t := by linarith
  have hcoerc (y : ℝ) : -(x ^ 2 / (1 - 2 * t)) ≤
      absQuadInit y + t * burgersQuad (t⁻¹ • (x - y)) := by
    have hy_lo : -y ^ 2 ≤ absQuadInit y := by
      rw [absQuadInit_apply]; rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg y]
      · rw [abs_of_neg hy]; linarith
    have hpen : t * burgersQuad (t⁻¹ • (x - y)) = (x - y) ^ 2 / (2 * t) := by
      rw [burgersQuad_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; have := ht0.ne'; field_simp
    have hid : (x - y) ^ 2 / (2 * t) - y ^ 2 - (-(x ^ 2 / (1 - 2 * t))) =
        ((1 - 2 * t) / (2 * t)) * (y - x / (1 - 2 * t)) ^ 2 := by
      have := ht0.ne'; have := h12.ne'; field_simp; ring
    linarith [show 0 ≤ ((1 - 2 * t) / (2 * t)) * (y - x / (1 - 2 * t)) ^ 2 by positivity]
  have hbdd : BddBelow (range fun y : ℝ ↦ absQuadInit y + t * burgersQuad (t⁻¹ • (x - y))) :=
    ⟨-(x ^ 2 / (1 - 2 * t)), forall_mem_range.2 hcoerc⟩
  refine ⟨⟨fun _ ⟨y₀, q, hq, hLq, hs, hEq⟩ ↦ hEq ▸ ?_, fun b hb ↦ TauCeti.le_hopfLax fun y₀ ↦ ?_⟩,
    ?_⟩
  · have hle : TauCeti.hopfLax burgersQuad absQuadInit t x ≤
        absQuadInit y₀ + t * burgersQuad (t⁻¹ • (x - y₀)) := by
      rw [TauCeti.hopfLax_def]; exact ciInf_le hbdd y₀
    exact hle.trans ((add_comm (absQuadInit y₀) _).trans_le
      (mul_add_le_optimalControlCost ht0 convexOn_burgersQuad continuous_burgersQuad hq hLq hs))
  · obtain ⟨hq, hLq, hs, hcost⟩ := constant_control_spec (burgersQuad : ℝ → ℝ) absQuadInit ht0 x y₀
    exact (hb ⟨y₀, fun _ ↦ t⁻¹ • (x - y₀), hq, hLq, hs, hcost⟩).trans_eq (add_comm _ _)
  · have hcoe (y : ℝ) : hopfLaxConjugateObj burgersQuad absQuadInit t x y =
        ((absQuadInit y + t * burgersQuad (t⁻¹ • (x - y)) : ℝ) : EReal) := by
      rw [hopfLaxConjugateObj_apply, fenchelConjugate_burgersQuad, ← EReal.coe_mul,
        ← EReal.coe_add, add_comm]
    have hlo : (TauCeti.hopfLax burgersQuad absQuadInit t x : EReal) ≤
        hopfLaxConjugateVal burgersQuad absQuadInit t x :=
      le_hopfLaxConjugateVal_iff.2 fun y ↦ by
        rw [hcoe y, EReal.coe_le_coe_iff, TauCeti.hopfLax_def]; exact ciInf_le hbdd y
    have htop : hopfLaxConjugateVal burgersQuad absQuadInit t x ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _)
        ((hopfLaxConjugateVal_le burgersQuad absQuadInit t x x).trans_eq (hcoe x))
    have hbot : hopfLaxConjugateVal burgersQuad absQuadInit t x ≠ ⊥ :=
      fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hb ▸ hlo))
    have heq : hopfLaxConjugateVal burgersQuad absQuadInit t x =
        (TauCeti.hopfLax burgersQuad absQuadInit t x : EReal) := by
      refine le_antisymm ?_ hlo; rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      exact TauCeti.le_hopfLax fun y ↦ EReal.coe_le_coe_iff.1
        (by rw [EReal.coe_toReal htop hbot, ← hcoe y]; exact hopfLaxConjugateVal_le _ _ t x y)
    rw [hopfLaxVal_apply, heq, EReal.toReal_coe]

/-- Logarithmic quadratic initial datum `logQuadInit x = x ^ 2 * Real.log (2 + |x|)` on `ℝ`. -/
def logQuadInit (x : ℝ) : ℝ := x ^ 2 * Real.log (2 + |x|)
theorem logQuadInit_def : logQuadInit = fun x : ℝ ↦ x ^ 2 * Real.log (2 + |x|) := by
  funext x; rw [logQuadInit]
@[simp, grind =] theorem logQuadInit_apply (x : ℝ) :
    logQuadInit x = x ^ 2 * Real.log (2 + |x|) := by rw [logQuadInit]

/-- `logQuadInit` is continuous on `ℝ`. -/
theorem continuous_logQuadInit : Continuous logQuadInit := by
  rw [logQuadInit_def]; exact (continuous_pow 2).mul
    ((continuous_const.add continuous_abs).log fun x ↦ by dsimp; linarith [abs_nonneg x])

/-- `logQuadInit` is an even function on `ℝ`. -/
theorem logQuadInit_neg (x : ℝ) : logQuadInit (-x) = logQuadInit x := by
  simp [logQuadInit_apply]

/-- `logQuadInit` is nonnegative everywhere on `ℝ`. -/
theorem logQuadInit_nonneg (x : ℝ) : 0 ≤ logQuadInit x := by
  rw [logQuadInit_apply]
  exact mul_nonneg (sq_nonneg x) (Real.log_nonneg (by linarith [abs_nonneg x]))

/-- `logQuadInit` is differentiable at `0` with `HasDerivAt logQuadInit 0 0`. -/
theorem hasDerivAt_logQuadInit_zero : HasDerivAt logQuadInit 0 0 := by
  rw [hasDerivAt_iff_tendsto]; have hcont : Continuous (fun z : ℝ ↦ |z| * |Real.log (2 + |z|)|) :=
    continuous_abs.mul (((continuous_const.add continuous_abs).log
      fun x ↦ by dsimp; linarith [abs_nonneg x]).abs)
  have hzero : Tendsto (fun z : ℝ ↦ |z| * |Real.log (2 + |z|)|) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hzero
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < |z| := abs_pos.2 hz
    simp only [sub_zero, logQuadInit_apply, smul_zero, Real.norm_eq_abs]
    rw [zero_pow two_ne_zero, zero_mul, sub_zero, abs_mul, abs_pow]
    exact le_of_eq (by field_simp [hpos.ne'])

/-- Global Bolza `IsGLB` representation for `logQuadInit` at all `0 < t`. -/
theorem isGLB_optimalControlCost_logQuadInit {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IsGLB {c : ℝ | ∃ (y₀ : ℝ) (q : ℝ → ℝ),
      IntegrableOn q (Icc 0 t) ∧ IntegrableOn (burgersQuad ∘ q) (Icc 0 t) ∧
        y₀ + (∫ s in Icc 0 t, q s) = x ∧
        optimalControlCost burgersQuad logQuadInit t y₀ q = c}
      (TauCeti.hopfLax burgersQuad logQuadInit t x) :=
  isGLB_optimalControlCost_hopfLax ht convexOn_burgersQuad continuous_burgersQuad
    ⟨0, forall_mem_range.2 logQuadInit_nonneg⟩ ⟨0, forall_mem_range.2 burgersQuad_nonneg⟩ x

/-- Logarithmic quadratic initial datum `logOneQuadInit x = x ^ 2 * Real.log (1 + |x|)` on `ℝ`
(matching Figure 2's caption `g(x) = x^2 \log(1 + |x|)` on line 1025 of `main.tex`). -/
def logOneQuadInit (x : ℝ) : ℝ := x ^ 2 * Real.log (1 + |x|)
theorem logOneQuadInit_def : logOneQuadInit = fun x : ℝ ↦ x ^ 2 * Real.log (1 + |x|) := by
  funext x; rw [logOneQuadInit]
@[simp, grind =] theorem logOneQuadInit_apply (x : ℝ) :
    logOneQuadInit x = x ^ 2 * Real.log (1 + |x|) := by rw [logOneQuadInit]

/-- `logOneQuadInit` is continuous on `ℝ`. -/
theorem continuous_logOneQuadInit : Continuous logOneQuadInit := by
  rw [logOneQuadInit_def]; exact (continuous_pow 2).mul
    ((continuous_const.add continuous_abs).log fun x ↦ by dsimp; linarith [abs_nonneg x])

/-- `logOneQuadInit` is an even function on `ℝ`. -/
theorem logOneQuadInit_neg (x : ℝ) : logOneQuadInit (-x) = logOneQuadInit x := by
  simp [logOneQuadInit_apply]

/-- `logOneQuadInit` is nonnegative everywhere on `ℝ`. -/
theorem logOneQuadInit_nonneg (x : ℝ) : 0 ≤ logOneQuadInit x := by
  rw [logOneQuadInit_apply]
  exact mul_nonneg (sq_nonneg x) (Real.log_nonneg (by linarith [abs_nonneg x]))

/-- `logOneQuadInit` is differentiable at `0` with `HasDerivAt logOneQuadInit 0 0`. -/
theorem hasDerivAt_logOneQuadInit_zero : HasDerivAt logOneQuadInit 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  have hcont : Continuous (fun z : ℝ ↦ |z| * |Real.log (1 + |z|)|) :=
    continuous_abs.mul (((continuous_const.add continuous_abs).log
      fun x ↦ by dsimp; linarith [abs_nonneg x]).abs)
  have hzero : Tendsto (fun z : ℝ ↦ |z| * |Real.log (1 + |z|)|) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hzero
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < |z| := abs_pos.2 hz
    simp only [sub_zero, logOneQuadInit_apply, smul_zero, Real.norm_eq_abs]
    rw [zero_pow two_ne_zero, zero_mul, sub_zero, abs_mul, abs_pow]
    exact le_of_eq (by field_simp [hpos.ne'])

/-- Global Bolza `IsGLB` representation for `logOneQuadInit` at all `0 < t`. -/
theorem isGLB_optimalControlCost_logOneQuadInit {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IsGLB {c : ℝ | ∃ (y₀ : ℝ) (q : ℝ → ℝ),
      IntegrableOn q (Icc 0 t) ∧ IntegrableOn (burgersQuad ∘ q) (Icc 0 t) ∧
        y₀ + (∫ s in Icc 0 t, q s) = x ∧
        optimalControlCost burgersQuad logOneQuadInit t y₀ q = c}
      (TauCeti.hopfLax burgersQuad logOneQuadInit t x) :=
  isGLB_optimalControlCost_hopfLax ht convexOn_burgersQuad continuous_burgersQuad
    ⟨0, forall_mem_range.2 logOneQuadInit_nonneg⟩ ⟨0, forall_mem_range.2 burgersQuad_nonneg⟩ x
end NonSmoothBenchmarks

/-! ### 2. Multi-Initialization Steady Kink and Unsteady Kink Benchmarks -/

section KinkBenchmarks
private lemma l1_norm_le_sqrt_dim_mul_norm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, |z i|) ≤ Real.sqrt d * ‖z‖ := by
  let sgn : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ if 0 ≤ z i then (1 : ℝ) else -1
  have hsgn_apply (i : Fin d) : sgn i = if 0 ≤ z i then (1 : ℝ) else -1 := rfl
  have hinner : ⟪sgn, z⟫_ℝ = ∑ i : Fin d, |z i| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_trivial, hsgn_apply]
    split_ifs with hi
    · rw [mul_one, abs_of_nonneg hi]
    · push Not at hi; rw [mul_neg_one, abs_of_neg hi]
  have hnorm_sq : ‖sgn‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin d) : sgn i ^ 2 = (1 : ℝ) := by
      rw [hsgn_apply]; split_ifs <;> norm_num
    simp [Real.norm_eq_abs, hterm]
  have hnorm : ‖sgn‖ = Real.sqrt d :=
    ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg d) (norm_nonneg sgn)).2 hnorm_sq.symm).symm
  exact hinner ▸ hnorm ▸ real_inner_le_norm sgn z

private lemma tendsto_burgersQuad_div_norm {d : ℕ} :
    Tendsto (fun p : EuclideanSpace ℝ (Fin d) ↦ burgersQuad p / ‖p‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  have hlim : Tendsto (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖p‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    tendsto_norm_cocompact_atTop.const_mul_atTop (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_ne : ‖p‖ ≠ 0 := by linarith
  rw [burgersQuad_apply]; field_simp

/-- Canonical equivalence `Fin (2 ^ d) ≃ (Fin d → Bool)` indexing all `2 ^ d` sign configurations
via `(Fintype.equivFinOfCardEq _).symm`. -/
def boolVecEquivFin (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Open coordinate orthant `{y | ∀ i : Fin d, if b i then 0 < y i else y i < 0}`. -/
def orthantBasin {d : ℕ} (b : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, if b i then 0 < y i else y i < 0}
theorem orthantBasin_def {d : ℕ} (b : Fin d → Bool) :
    orthantBasin b = {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
      if b i then 0 < y i else y i < 0} := by ext y; rw [orthantBasin]
@[simp, grind =] theorem mem_orthantBasin_iff {d : ℕ} {b : Fin d → Bool}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ orthantBasin b ↔ ∀ i : Fin d, if b i then 0 < y i else y i < 0 := by
  rw [orthantBasin]; exact Iff.rfl

private lemma isOpen_orthantBasin {d : ℕ} (b : Fin d → Bool) : IsOpen (orthantBasin b) := by
  have hEq : orthantBasin b = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹'
      (if b i then Ioi (0 : ℝ) else Iio (0 : ℝ)) := by
    ext y; simp only [mem_orthantBasin_iff, mem_iInter, mem_preimage]
    refine forall_congr' fun i ↦ ?_
    change (if b i then 0 < y i else y i < 0) ↔ y i ∈ if b i then Ioi (0 : ℝ) else Iio (0 : ℝ)
    cases b i <;> simp
  rw [hEq]; refine isOpen_iInter_of_finite fun i ↦
    IsOpen.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      (by cases b i <;> simp [isOpen_Ioi, isOpen_Iio])

private lemma burgers_penalty_sum {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    t * burgersQuad (t⁻¹ • (x - y)) = ∑ i : Fin d, (x i - y i) ^ 2 / (2 * t) := by
  rw [burgersQuad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hmul : t * ((1 / 2) * (t⁻¹ ^ 2 * ∑ i : Fin d, (x i - y i) ^ 2)) =
      (2 * t)⁻¹ * ∑ i : Fin d, (x i - y i) ^ 2 := by have := ht.ne'; field_simp
  rw [hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hopfLax_and_val_of_realObj_glb {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x yOpt : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hle : ∀ y : EuclideanSpace ℝ (Fin d), v ≤ hopfLaxRealObj burgersQuad g t x y)
    (hatt : hopfLaxRealObj burgersQuad g t x yOpt = v) :
    TauCeti.hopfLax burgersQuad g t x = v ∧ hopfLaxVal burgersQuad g t x = v ∧
      IsMinOn (hopfLaxRealObj burgersQuad g t x) univ yOpt := by
  have hpen_eq (y : EuclideanSpace ℝ (Fin d)) :
      g y + t * burgersQuad (t⁻¹ • (x - y)) = hopfLaxRealObj burgersQuad g t x y := by
    rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_burgersQuad, add_comm]
  have hbdd : BddBelow (range fun y ↦ g y + t * burgersQuad (t⁻¹ • (x - y))) :=
    ⟨v, forall_mem_range.2 fun y ↦ (hle y).trans_eq (hpen_eq y).symm⟩
  have hhl : TauCeti.hopfLax burgersQuad g t x = v := by
    rw [TauCeti.hopfLax_def]
    exact le_antisymm ((ciInf_le hbdd yOpt).trans_eq ((hpen_eq yOpt).trans hatt))
      (le_ciInf fun y ↦ (hle y).trans_eq (hpen_eq y).symm)
  have hcoe (y : EuclideanSpace ℝ (Fin d)) :
      hopfLaxConjugateObj burgersQuad g t x y = (hopfLaxRealObj burgersQuad g t x y : EReal) := by
    rw [hopfLaxConjugateObj_apply, hopfLaxRealObj_apply, fenchelConjugate_burgersQuad,
      EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]
  have hcval : hopfLaxConjugateVal burgersQuad g t x = (v : EReal) :=
    le_antisymm ((hopfLaxConjugateVal_le _ _ t x yOpt).trans_eq (by rw [hcoe, hatt]))
      (le_hopfLaxConjugateVal_iff.2 fun y ↦ by rw [hcoe, EReal.coe_le_coe_iff]; exact hle y)
  exact ⟨hhl, by rw [hopfLaxVal_apply, hcval, EReal.toReal_coe], fun y _ ↦ hatt.trans_le (hle y)⟩
private lemma kinks_multiInit_spec {d : ℕ}
    (op : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d))
    (hmem : ∀ b, corner b ∈ orthantBasin b)
    (hconst : ∀ b {y}, y ∈ orthantBasin b → op y = corner b)
    (hinj : Function.Injective corner) (hfix : ∀ y, op y = y → ∃ b, corner b = y) :
    Function.Injective corner ∧ {y | op y = y} = range corner ∧
      (∀ m : Fin (2 ^ d), IsLocalContractionAt op (corner (boolVecEquivFin d m))
        (orthantBasin (boolVecEquivFin d m)) 0) :=
  ⟨hinj, Set.ext fun y ↦ ⟨hfix y, fun ⟨b, hb⟩ ↦ hb ▸ hconst b (hmem b)⟩, fun m ↦ by
    set b := boolVecEquivFin d m; rw [isLocalContractionAt_iff]
    exact ⟨hconst b (hmem b), isOpen_orthantBasin b, hmem b, le_rfl, zero_lt_one,
      fun y hy z hz ↦ by rw [hconst b hy, hconst b hz, dist_self, zero_mul]⟩⟩
private lemma kink_op_eq_picard {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x y gVec : EuclideanSpace ℝ (Fin d)) (op_y : EuclideanSpace ℝ (Fin d))
    (hy : ∀ i : Fin d, y i ≠ 0)
    (hgrad_eq : ∀ z ∈ orthantBasin (fun i ↦ decide (0 ≤ y i)), g z = ⟪gVec, z⟫_ℝ)
    (hcoord : op_y = x - t • gVec) :
    op_y = picardHopfLaxOp burgersQuad g t x y := by
  let b : Fin d → Bool := fun i ↦ decide (0 ≤ y i); have hy_mem : y ∈ orthantBasin b := fun i ↦ by
    dsimp only [b]; rcases lt_or_gt_of_ne (hy i) with hlt | hgt
    · simp [not_le.2 hlt, hlt]
    · simp [hgt.le, hgt]
  have hgrad : HasGradientAt g gVec y := by
    have hlin : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪gVec, z⟫_ℝ) gVec y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (show (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪gVec, z⟫_ℝ) = ⇑(toDual ℝ _ gVec) from
        funext fun z ↦ by simp) ▸ (toDual ℝ _ gVec).hasFDerivAt
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_orthantBasin b).mem_nhds hy_mem] with z hz; exact hgrad_eq z hz
  rw [picardHopfLaxOp_apply, hgrad.gradient, gradient_burgersQuad, hcoord]

section SteadyKink

/-- Negative `ℓ¹`-norm initial datum `steadyKinkInit x = -∑ i : Fin d, |x i|`. -/
def steadyKinkInit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := -∑ i : Fin d, |x i|
theorem steadyKinkInit_def {d : ℕ} :
    steadyKinkInit = fun x : EuclideanSpace ℝ (Fin d) ↦ -∑ i : Fin d, |x i| := by
  funext x; rw [steadyKinkInit]
@[simp, grind =] theorem steadyKinkInit_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    steadyKinkInit x = -∑ i : Fin d, |x i| := by rw [steadyKinkInit]

/-- `steadyKinkInit` is globally `√d`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_steadyKinkInit (d : ℕ) :
    LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg d⟩
      (steadyKinkInit : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, steadyKinkInit_apply, steadyKinkInit_apply, dist_eq_norm]
  calc |(-∑ i : Fin d, |x i|) - (-∑ i : Fin d, |y i|)|
      = |∑ i : Fin d, (|y i| - |x i|)| := by
          rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin d, |(|y i|) - (|x i|)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |(x - y) i| := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, abs_sub_comm (x i)]; exact abs_abs_sub_abs_le_abs_sub (y i) (x i)
    _ ≤ Real.sqrt d * ‖x - y‖ := l1_norm_le_sqrt_dim_mul_norm (x - y)

/-- Piecewise constant multi-initialization operator for the steady kink benchmark:
`(steadyKinkOp t x y) i = x i + t * (if 0 ≤ y i then 1 else -1)`. -/
def steadyKinkOp {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ x i + t * (if 0 ≤ y i then 1 else -1)
theorem steadyKinkOp_def {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    steadyKinkOp t x y = (EuclideanSpace.equiv (Fin d) ℝ).symm
      fun i ↦ x i + t * (if 0 ≤ y i then 1 else -1) := by
  rw [steadyKinkOp]
@[simp, grind =] theorem steadyKinkOp_apply {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : steadyKinkOp t x y i = x i + t * (if 0 ≤ y i then 1 else -1) := by
  rw [steadyKinkOp]; rfl

/-- Sign-corner candidate `steadyKinkCorner t x b` with coordinate
`x i + t * (if b i then 1 else -1)`. -/
def steadyKinkCorner {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ x i + t * (if b i then 1 else -1)
theorem steadyKinkCorner_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Fin d → Bool) :
    steadyKinkCorner t x b = (EuclideanSpace.equiv (Fin d) ℝ).symm
      fun i ↦ x i + t * (if b i then 1 else -1) := by
  rw [steadyKinkCorner]
@[simp, grind =] theorem steadyKinkCorner_apply {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (b : Fin d → Bool) (i : Fin d) :
    steadyKinkCorner t x b i = x i + t * (if b i then 1 else -1) := by
  rw [steadyKinkCorner]; rfl

private lemma steadyKink_1d_min {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    -|a| - t / 2 ≤ (a - b) ^ 2 / (2 * t) - |b| ∧
      (a - (a + t * if 0 ≤ a then 1 else -1)) ^ 2 / (2 * t) -
        |a + t * if 0 ≤ a then 1 else -1| = -|a| - t / 2 := by
  constructor
  · have htri : 0 ≤ |a| + |a - b| - |b| := by
      have := abs_sub_abs_le_abs_sub b a; rw [abs_sub_comm] at this; linarith
    have hid : (a - b) ^ 2 / (2 * t) - |b| - (-|a| - t / 2) =
        (|a - b| - t) ^ 2 / (2 * t) + (|a| + |a - b| - |b|) := by
      have h1 : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _; have := ht.ne'; field_simp; linarith
    linarith [show 0 ≤ (|a - b| - t) ^ 2 / (2 * t) by positivity]
  · split_ifs with ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]; have := ht.ne'; field_simp; ring
    · push Not at ha; rw [abs_of_neg ha, abs_of_neg (by linarith)]
      have := ht.ne'; field_simp; ring

private lemma steadyKink_variational {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    let bOpt : Fin d → Bool := fun i ↦ decide (0 ≤ x i)
    TauCeti.hopfLax burgersQuad steadyKinkInit t x = -(∑ i : Fin d, |x i|) - d * t / 2 ∧
      hopfLaxVal burgersQuad steadyKinkInit t x = -(∑ i : Fin d, |x i|) - d * t / 2 ∧
      IsMinOn (hopfLaxRealObj burgersQuad steadyKinkInit t x) univ
        (steadyKinkCorner t x bOpt) := by
  intro bOpt
  have hobj (y : EuclideanSpace ℝ (Fin d)) :
      hopfLaxRealObj burgersQuad steadyKinkInit t x y =
        ∑ i : Fin d, ((x i - y i) ^ 2 / (2 * t) - |y i|) := by
    rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_burgersQuad, burgers_penalty_sum ht,
      steadyKinkInit_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hval_sum : (∑ i : Fin d, (-|x i| - t / 2)) = -(∑ i : Fin d, |x i|) - d * t / 2 := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine hopfLax_and_val_of_realObj_glb (yOpt := steadyKinkCorner t x bOpt) (fun y ↦ ?_) ?_
  · rw [hobj y, ← hval_sum]; exact Finset.sum_le_sum fun i _ ↦ (steadyKink_1d_min ht (x i) (y i)).1
  · rw [hobj, ← hval_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [steadyKinkCorner_apply, bOpt, decide_eq_true_eq]
    exact (steadyKink_1d_min ht (x i) (x i)).2

/-- Exact closed-form `TauCeti.hopfLax` value `-(∑ i, |x i|) - d * t / 2` for `steadyKinkInit` at
all `0 < t`. -/
theorem hopfLax_steadyKinkInit {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hopfLax burgersQuad steadyKinkInit t x = -(∑ i : Fin d, |x i|) - d * t / 2 :=
  (steadyKink_variational ht x).1

/-- Exact closed-form `hopfLaxVal` value `-(∑ i, |x i|) - d * t / 2` for `steadyKinkInit` at all
`0 < t`. -/
theorem hopfLaxVal_steadyKinkInit {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxVal burgersQuad steadyKinkInit t x = -(∑ i : Fin d, |x i|) - d * t / 2 :=
  (steadyKink_variational ht x).2.1

/-- Evolutionary Crandall--Lions viscosity solution property for the `d`-dimensional steady kink
Hopf--Lax value `fun t x ↦ hopfLaxVal burgersQuad steadyKinkInit t x` on `(0, ∞) × ℝ^d`. -/
theorem isEvolutiveHJSolutionOn_steadyKinkInit (d : ℕ) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ (p : EuclideanSpace ℝ (Fin d)) ↦ burgersQuad p)
      (Set.Ioi 0) Set.univ (fun t x ↦ hopfLaxVal burgersQuad steadyKinkInit t x) :=
  isEvolutiveHJSolutionOn_hopfLaxVal continuous_burgersQuad convexOn_burgersQuad
    tendsto_burgersQuad_div_norm (lipschitzWith_steadyKinkInit d)

/-- Non-differentiability (steady kink) of `x ↦ hopfLaxVal burgersQuad steadyKinkInit t x` at `0`
whenever `0 < d` and `0 < t`. -/
theorem not_differentiableAt_steadyKink_zero {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    ¬ DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ hopfLaxVal burgersQuad steadyKinkInit t x) 0 := by
  intro hdiff
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ hopfLaxVal burgersQuad steadyKinkInit t z
  have hu : DifferentiableAt ℝ u ((0 : ℝ) • e₀) := by rw [zero_smul]; exact hdiff
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ u (s • e₀)) 0 :=
    DifferentiableAt.fun_comp' (x := (0 : ℝ)) hu (differentiableAt_id.smul_const e₀)
  have heval (s : ℝ) : u (s • e₀) = -|s| - d * t / 2 := by
    dsimp only [u]; rw [hopfLaxVal_steadyKinkInit ht]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [e₀, hne])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [e₀]
  exact not_differentiableAt_abs_zero (((hline.add_const (d * t / 2)).neg).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only [Pi.neg_apply]; rw [heval s]; ring))

/-- Away from the coordinate hyperplanes (`∀ i, y i ≠ 0`), `steadyKinkOp` coincides with
`picardHopfLaxOp burgersQuad steadyKinkInit t x y`. -/
theorem steadyKinkOp_eq_picardHopfLaxOp {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i : Fin d, y i ≠ 0) :
    steadyKinkOp t x y = picardHopfLaxOp burgersQuad steadyKinkInit t x y := by
  let gVec : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ -(if 0 ≤ y i then (1 : ℝ) else -1)
  refine kink_op_eq_picard steadyKinkInit t x y gVec (steadyKinkOp t x y) hy (fun z hz ↦ ?_)
    (by ext i; simp [steadyKinkOp_apply, gVec])
  rw [steadyKinkInit_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; have hzi := hz i; by_cases h0 : 0 ≤ y i
  · simp only [h0, decide_true, ↓reduceIte] at hzi; simp [gVec, h0, abs_of_pos hzi]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hzi
    simp [gVec, h0, abs_of_neg hzi]

/-- In the overlapping-characteristic region `∀ i, -t < x i ∧ x i < t` (`0 < t`), all `2 ^ d`
corners `steadyKinkCorner t x b` are pairwise distinct fixed points of `steadyKinkOp t x`, exhaust
all fixed points, satisfy `IsLocalContractionAt` with `κ = 0` on `orthantBasin b`, and include a
global minimizer of `hopfLaxRealObj burgersQuad steadyKinkInit t x`. -/
theorem isLocalContractionAt_steadyKinkOp {d : ℕ} {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, -t < x i ∧ x i < t) :
    Function.Injective (steadyKinkCorner t x) ∧
      {y | steadyKinkOp t x y = y} = range (steadyKinkCorner t x) ∧
      (∀ m : Fin (2 ^ d),
        IsLocalContractionAt (steadyKinkOp t x)
          (steadyKinkCorner t x (boolVecEquivFin d m))
          (orthantBasin (boolVecEquivFin d m)) 0) ∧
      ∃ mOpt : Fin (2 ^ d),
        IsMinOn (hopfLaxRealObj burgersQuad steadyKinkInit t x) univ
          (steadyKinkCorner t x (boolVecEquivFin d mOpt)) ∧
        hopfLaxRealObj burgersQuad steadyKinkInit t x
          (steadyKinkCorner t x (boolVecEquivFin d mOpt)) =
          hopfLaxVal burgersQuad steadyKinkInit t x := by
  have hspec := kinks_multiInit_spec (steadyKinkOp t x) (steadyKinkCorner t x)
    (fun b i ↦ by cases hb : b i <;> simp [steadyKinkCorner_apply, hb] <;> linarith [hx i])
    (fun b y hy ↦ by
      ext i; have hyi := hy i
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hyi
        simp [steadyKinkOp_apply, steadyKinkCorner_apply, hb, not_le.2 hyi]
      · simp only [hb, ↓reduceIte] at hyi
        simp [steadyKinkOp_apply, steadyKinkCorner_apply, hb, hyi.le])
    (fun b₁ b₂ heq ↦ funext fun i ↦ by
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) heq
      simp only [steadyKinkCorner_apply] at hi
      cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢ <;> linarith)
    (fun y hy ↦ ⟨fun i ↦ decide (0 ≤ y i), by
      ext i; simpa [steadyKinkCorner_apply, steadyKinkOp_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hy⟩)
  let bOpt : Fin d → Bool := fun i ↦ decide (0 ≤ x i)
  let mOpt : Fin (2 ^ d) := (boolVecEquivFin d).symm bOpt
  have hmOpt_eq : boolVecEquivFin d mOpt = bOpt := (boolVecEquivFin d).apply_symm_apply bOpt
  have hval_eq : hopfLaxRealObj burgersQuad steadyKinkInit t x (steadyKinkCorner t x bOpt) =
      hopfLaxVal burgersQuad steadyKinkInit t x := by
    rw [hopfLaxVal_steadyKinkInit ht, hopfLaxRealObj_apply, toReal_fenchelConjugate_burgersQuad,
      burgers_penalty_sum ht, steadyKinkInit_apply, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    have hsum : (∑ i : Fin d, (-|x i| - t / 2)) = -(∑ i : Fin d, |x i|) - d * t / 2 := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [steadyKinkCorner_apply, bOpt, decide_eq_true_eq]
    linarith [(steadyKink_1d_min ht (x i) (x i)).2]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, mOpt, hmOpt_eq ▸ (steadyKink_variational ht x).2.2,
    hmOpt_eq ▸ hval_eq⟩

/-- Probabilistic completeness on `[-α, α]^d` (`0 < α`) for the steady kink benchmark. -/
theorem steadyKink_multiInit_completeness {d : ℕ} {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, -t < x i ∧ x i < t)
    (hBox : ∀ i : Fin d, |x i| + t < α) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α)
        {ω : ℕ → EuclideanSpace ℝ (Fin d) | ∀ m : Fin (2 ^ d), ∃ j < N,
          Tendsto (fun k ↦ (steadyKinkOp t x)^[k] (ω j)) atTop
            (𝓝 (steadyKinkCorner t x (boolVecEquivFin d m)))}) atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α),
        ∀ m : Fin (2 ^ d), ∃ j : ℕ,
          Tendsto (fun k ↦ (steadyKinkOp t x)^[k] (ω j)) atTop
            (𝓝 (steadyKinkCorner t x (boolVecEquivFin d m)))) := by
  refine probabilistic_completeness_uniformHypercube hα
    (isLocalContractionAt_steadyKinkOp ht hx).2.2.1 fun m i ↦ ?_
  have habs := le_abs_self (x i); have hneg := neg_le_abs (x i); have hb := hBox i
  rw [steadyKinkCorner_apply]; cases hbi : boolVecEquivFin d m i
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]; exact ⟨by linarith, by linarith⟩
  · simp only [↓reduceIte, mul_one]; exact ⟨by linarith, by linarith⟩

end SteadyKink

section UnsteadyKink
/-- Ramp initial datum `unsteadyKinkInit x = ∑ i : Fin d, min (x i) 0`. -/
def unsteadyKinkInit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, min (x i) 0
theorem unsteadyKinkInit_def {d : ℕ} :
    unsteadyKinkInit = fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, min (x i) 0 := by
  funext x; rw [unsteadyKinkInit]
@[simp, grind =] theorem unsteadyKinkInit_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unsteadyKinkInit x = ∑ i : Fin d, min (x i) 0 := by rw [unsteadyKinkInit]

/-- `unsteadyKinkInit` is globally `√d`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_unsteadyKinkInit (d : ℕ) :
    LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg d⟩
      (unsteadyKinkInit : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, unsteadyKinkInit_apply, unsteadyKinkInit_apply, dist_eq_norm]
  calc |∑ i : Fin d, min (x i) 0 - ∑ i : Fin d, min (y i) 0|
      = |∑ i : Fin d, (min (x i) 0 - min (y i) 0)| := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin d, |min (x i) 0 - min (y i) 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |(x - y) i| := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, abs_le]
          rcases le_total (x i) 0 with hx | hx <;> rcases le_total (y i) 0 with hy | hy <;>
            simp only [min_eq_left, min_eq_right, hx, hy, sub_zero, zero_sub, sub_self] <;>
            constructor <;>
            linarith [neg_abs_le (x i - y i), le_abs_self (x i - y i), abs_nonneg (x i - y i)]
    _ ≤ Real.sqrt d * ‖x - y‖ := l1_norm_le_sqrt_dim_mul_norm (x - y)

/-- Piecewise constant multi-initialization operator for the unsteady kink benchmark:
`(unsteadyKinkOp t x y) i = x i - t * (if y i < 0 then 1 else 0)`. -/
def unsteadyKinkOp {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ x i - t * (if y i < 0 then 1 else 0)
theorem unsteadyKinkOp_def {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    unsteadyKinkOp t x y = (EuclideanSpace.equiv (Fin d) ℝ).symm
      fun i ↦ x i - t * (if y i < 0 then 1 else 0) := by
  rw [unsteadyKinkOp]
@[simp, grind =] theorem unsteadyKinkOp_apply {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : unsteadyKinkOp t x y i = x i - t * (if y i < 0 then 1 else 0) := by
  rw [unsteadyKinkOp]; rfl

/-- Candidate fixed-point corner `unsteadyKinkCorner t x b` with coordinate
`if b i then x i else x i - t`. -/
def unsteadyKinkCorner {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ if b i then x i else x i - t
theorem unsteadyKinkCorner_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Fin d → Bool) :
    unsteadyKinkCorner t x b = (EuclideanSpace.equiv (Fin d) ℝ).symm
      fun i ↦ if b i then x i else x i - t := by
  rw [unsteadyKinkCorner]
@[simp, grind =] theorem unsteadyKinkCorner_apply {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (b : Fin d → Bool) (i : Fin d) :
    unsteadyKinkCorner t x b i = if b i then x i else x i - t := by
  rw [unsteadyKinkCorner]; rfl

private lemma unsteadyKink_1d_min {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    min (a - t / 2) 0 ≤ (a - b) ^ 2 / (2 * t) + min b 0 ∧
      (a - (if t / 2 ≤ a then a else a - t)) ^ 2 / (2 * t) +
        min (if t / 2 ≤ a then a else a - t) 0 = min (a - t / 2) 0 := by
  constructor
  · rcases le_or_gt 0 b with hb | hb
    · rw [min_eq_right hb]; exact (min_le_right _ 0).trans (by positivity)
    · rw [min_eq_left hb.le]
      have hid : (a - b) ^ 2 / (2 * t) + b = (b - (a - t)) ^ 2 / (2 * t) + (a - t / 2) := by
        have := ht.ne'; field_simp; ring
      rw [hid]
      linarith [min_le_left (a - t / 2) 0, show 0 ≤ (b - (a - t)) ^ 2 / (2 * t) by positivity]
  · split_ifs with ha
    · rw [sub_self, min_eq_right (by linarith : 0 ≤ a), min_eq_right (by linarith)]; ring
    · push Not at ha; rw [min_eq_left (by linarith : a - t ≤ 0), min_eq_left (by linarith)]
      have := ht.ne'; field_simp; ring
private lemma unsteadyKink_variational {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    let bOpt : Fin d → Bool := fun i ↦ decide (t / 2 ≤ x i)
    TauCeti.hopfLax burgersQuad unsteadyKinkInit t x = ∑ i : Fin d, min (x i - t / 2) 0 ∧
      hopfLaxVal burgersQuad unsteadyKinkInit t x = ∑ i : Fin d, min (x i - t / 2) 0 ∧
      IsMinOn (hopfLaxRealObj burgersQuad unsteadyKinkInit t x) univ
        (unsteadyKinkCorner t x bOpt) := by
  intro bOpt
  have hobj (y : EuclideanSpace ℝ (Fin d)) :
      hopfLaxRealObj burgersQuad unsteadyKinkInit t x y =
        ∑ i : Fin d, ((x i - y i) ^ 2 / (2 * t) + min (y i) 0) := by
    rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_burgersQuad, burgers_penalty_sum ht,
      unsteadyKinkInit_apply, ← Finset.sum_add_distrib]
  refine hopfLax_and_val_of_realObj_glb (yOpt := unsteadyKinkCorner t x bOpt) (fun y ↦ ?_) ?_
  · rw [hobj y]; exact Finset.sum_le_sum fun i _ ↦ (unsteadyKink_1d_min ht (x i) (y i)).1
  · rw [hobj]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [unsteadyKinkCorner_apply, bOpt, decide_eq_true_eq]
    exact (unsteadyKink_1d_min ht (x i) (x i)).2

/-- Exact closed-form `TauCeti.hopfLax` value `∑ i : Fin d, min (x i - t / 2) 0` for
`unsteadyKinkInit` at all `0 < t`. -/
theorem hopfLax_unsteadyKinkInit {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hopfLax burgersQuad unsteadyKinkInit t x = ∑ i : Fin d, min (x i - t / 2) 0 :=
  (unsteadyKink_variational ht x).1

/-- Exact closed-form `hopfLaxVal` value `∑_{x_i < t / 2} (x_i - t / 2)` (and
`∑ i, min (x i - t / 2) 0`) for `unsteadyKinkInit` at all `0 < t`. -/
theorem hopfLaxVal_unsteadyKinkInit {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxVal burgersQuad unsteadyKinkInit t x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ x i < t / 2), (x i - t / 2) ∧
      hopfLaxVal burgersQuad unsteadyKinkInit t x = ∑ i : Fin d, min (x i - t / 2) 0 := by
  have hval := (unsteadyKink_variational ht x).2.1
  refine ⟨hval.trans ?_, hval⟩; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

/-- Evolutionary Crandall--Lions viscosity solution property for the `d`-dimensional unsteady kink
Hopf--Lax value `fun t x ↦ hopfLaxVal burgersQuad unsteadyKinkInit t x` on `(0, ∞) × ℝ^d`. -/
theorem isEvolutiveHJSolutionOn_unsteadyKinkInit (d : ℕ) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ (p : EuclideanSpace ℝ (Fin d)) ↦ burgersQuad p)
      (Set.Ioi 0) Set.univ (fun t x ↦ hopfLaxVal burgersQuad unsteadyKinkInit t x) :=
  isEvolutiveHJSolutionOn_hopfLaxVal continuous_burgersQuad convexOn_burgersQuad
    tendsto_burgersQuad_div_norm (lipschitzWith_unsteadyKinkInit d)

/-- Non-differentiability at the moving kink point `(t / 2, …, t / 2)` when `0 < d` and `0 < t`. -/
theorem not_differentiableAt_unsteadyKink {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    ¬ DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ hopfLaxVal burgersQuad unsteadyKinkInit t x)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm fun _ ↦ t / 2) := by
  intro hdiff; let i₀ : Fin d := ⟨0, hd⟩
  let xK : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm fun _ ↦ t / 2
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ hopfLaxVal burgersQuad unsteadyKinkInit t z
  have hu : DifferentiableAt ℝ u (xK + (0 : ℝ) • e₀) := by rw [zero_smul, add_zero]; exact hdiff
  have haff : DifferentiableAt ℝ (fun s : ℝ ↦ xK + s • e₀) 0 :=
    (differentiableAt_id.smul_const e₀).const_add xK
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ u (xK + s • e₀)) 0 :=
    DifferentiableAt.fun_comp' (x := (0 : ℝ)) hu haff
  have heval (s : ℝ) : u (xK + s • e₀) = min s 0 := by
    dsimp only [u]; rw [(hopfLaxVal_unsteadyKinkInit ht _).2]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [xK, e₀, hne])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [xK, e₀]
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
    (differentiableAt_id.sub (hline.const_mul (2 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [Pi.sub_apply, id_eq]; rw [heval s]; rcases le_or_gt 0 s with hs | hs
        · rw [min_eq_right hs, abs_of_nonneg hs]; ring
        · rw [min_eq_left hs.le, abs_of_neg hs]; ring)
  exact not_differentiableAt_abs_zero habs

/-- Away from the coordinate hyperplanes (`∀ i, y i ≠ 0`), `unsteadyKinkOp` coincides with
`picardHopfLaxOp burgersQuad unsteadyKinkInit t x y`. -/
theorem unsteadyKinkOp_eq_picardHopfLaxOp {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i : Fin d, y i ≠ 0) :
    unsteadyKinkOp t x y = picardHopfLaxOp burgersQuad unsteadyKinkInit t x y := by
  let gVec : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ if y i < 0 then (1 : ℝ) else 0
  refine kink_op_eq_picard unsteadyKinkInit t x y gVec (unsteadyKinkOp t x y) hy (fun z hz ↦ ?_)
    (by ext i; simp [unsteadyKinkOp_apply, gVec])
  rw [unsteadyKinkInit_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi := hz i; rcases lt_or_gt_of_ne (hy i) with hlt | hgt
  · simp only [not_le.2 hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hzi
    simp [gVec, hlt, min_eq_left hzi.le]
  · simp only [hgt.le, decide_true, ↓reduceIte] at hzi
    simp [gVec, not_lt.2 hgt.le, min_eq_right hzi.le]

/-- In the overlapping-characteristic region `∀ i, 0 < x i ∧ x i < t` (`0 < t`), all `2 ^ d`
candidate fixed points `unsteadyKinkCorner t x b` (`y i ∈ {x i - t, x i}`) are pairwise distinct,
exhaust all fixed points of `unsteadyKinkOp t x`, satisfy `IsLocalContractionAt` with `κ = 0` on
`orthantBasin b`, and include a global minimizer of `hopfLaxRealObj`. -/
theorem isLocalContractionAt_unsteadyKinkOp {d : ℕ} {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, 0 < x i ∧ x i < t) :
    Function.Injective (unsteadyKinkCorner t x) ∧
      {y | unsteadyKinkOp t x y = y} = range (unsteadyKinkCorner t x) ∧
      (∀ m : Fin (2 ^ d),
        IsLocalContractionAt (unsteadyKinkOp t x)
          (unsteadyKinkCorner t x (boolVecEquivFin d m))
          (orthantBasin (boolVecEquivFin d m)) 0) ∧
      ∃ mOpt : Fin (2 ^ d),
        IsMinOn (hopfLaxRealObj burgersQuad unsteadyKinkInit t x) univ
          (unsteadyKinkCorner t x (boolVecEquivFin d mOpt)) ∧
        hopfLaxRealObj burgersQuad unsteadyKinkInit t x
          (unsteadyKinkCorner t x (boolVecEquivFin d mOpt)) =
          hopfLaxVal burgersQuad unsteadyKinkInit t x := by
  have hspec := kinks_multiInit_spec (unsteadyKinkOp t x) (unsteadyKinkCorner t x)
    (fun b i ↦ by cases hb : b i <;> simp [unsteadyKinkCorner_apply, hb] <;> linarith [hx i])
    (fun b y hy ↦ by
      ext i; have hyi := hy i
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hyi
        simp [unsteadyKinkOp_apply, unsteadyKinkCorner_apply, hb, hyi]
      · simp only [hb, ↓reduceIte] at hyi
        simp [unsteadyKinkOp_apply, unsteadyKinkCorner_apply, hb, not_lt.2 hyi.le])
    (fun b₁ b₂ heq ↦ funext fun i ↦ by
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) heq
      simp only [unsteadyKinkCorner_apply] at hi
      cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢ <;> linarith)
    (fun y hy ↦ ⟨fun i ↦ decide (0 ≤ y i), by
      ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hy
      simp only [unsteadyKinkOp_apply, unsteadyKinkCorner_apply, decide_eq_true_eq] at hi ⊢
      rcases lt_or_ge (y i) 0 with hlt | hge
      · simp only [hlt, ↓reduceIte, mul_one, not_le.2 hlt] at hi ⊢; exact hi
      · simp only [not_lt.2 hge, ↓reduceIte, mul_zero, sub_zero, hge] at hi ⊢; exact hi⟩)
  let bOpt : Fin d → Bool := fun i ↦ decide (t / 2 ≤ x i)
  let mOpt : Fin (2 ^ d) := (boolVecEquivFin d).symm bOpt
  have hmOpt_eq : boolVecEquivFin d mOpt = bOpt := (boolVecEquivFin d).apply_symm_apply bOpt
  have hval_eq : hopfLaxRealObj burgersQuad unsteadyKinkInit t x (unsteadyKinkCorner t x bOpt) =
      hopfLaxVal burgersQuad unsteadyKinkInit t x := by
    rw [(hopfLaxVal_unsteadyKinkInit ht x).2, hopfLaxRealObj_apply,
      toReal_fenchelConjugate_burgersQuad, burgers_penalty_sum ht, unsteadyKinkInit_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [unsteadyKinkCorner_apply, bOpt, decide_eq_true_eq]
    exact (unsteadyKink_1d_min ht (x i) (x i)).2
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, mOpt, hmOpt_eq ▸ (unsteadyKink_variational ht x).2.2,
    hmOpt_eq ▸ hval_eq⟩

/-- Probabilistic completeness on `[-α, α]^d` (`0 < α`) for the unsteady kink benchmark. -/
theorem unsteadyKink_multiInit_completeness {d : ℕ} {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, 0 < x i ∧ x i < t)
    (hBox : ∀ i : Fin d, max (x i) (t - x i) < α) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α)
        {ω : ℕ → EuclideanSpace ℝ (Fin d) | ∀ m : Fin (2 ^ d), ∃ j < N,
          Tendsto (fun k ↦ (unsteadyKinkOp t x)^[k] (ω j)) atTop
            (𝓝 (unsteadyKinkCorner t x (boolVecEquivFin d m)))}) atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α),
        ∀ m : Fin (2 ^ d), ∃ j : ℕ,
          Tendsto (fun k ↦ (unsteadyKinkOp t x)^[k] (ω j)) atTop
            (𝓝 (unsteadyKinkCorner t x (boolVecEquivFin d m)))) := by
  refine probabilistic_completeness_uniformHypercube hα
    (isLocalContractionAt_unsteadyKinkOp ht hx).2.2.1 fun m i ↦ ?_
  have h1 : x i < α := (le_max_left _ _).trans_lt (hBox i)
  have h2 : t - x i < α := (le_max_right _ _).trans_lt (hBox i)
  have hxi := hx i; rw [unsteadyKinkCorner_apply]; cases hbi : boolVecEquivFin d m i
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
  · simp only [↓reduceIte]; exact ⟨by linarith, h1⟩
end UnsteadyKink
end KinkBenchmarks
end Papers.arxiv_2602_05124
