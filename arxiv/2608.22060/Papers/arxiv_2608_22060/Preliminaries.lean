module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanwar Ahmad, Joy Watson, Mohammad
   Tabanjeh, "On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations",
   arXiv:2608.22060 (v1), https://arxiv.org/abs/2608.22060, DOI:
   https://doi.org/10.3390/appliedmath6110190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton

/-!
# Preliminaries on Q-Order Convergence, Classical Newton Error, and Fixed-Point Criteria

Formalizes the preliminary definitions and error relations from Sections 2 and 3 of Sanwar Ahmad,
Joy Watson, and Mohammad Tabanjeh, *On Convergence of an Accelerated Modified Newton Method for
Nonlinear Equations* (`arXiv:2608.22060v1`):

- Convergence with `q`-order at least `p` (`ConvergesWithQOrderAtLeast`) and its equivalence with
  `Optimization.ConvergesQLinearlyTo` at `p = 1` and implication of
  `Optimization.ConvergesQSuperlinearlyTo` at `p = 2`.
- The empirical order-of-convergence estimator (`empiricalConvergenceRate`) from consecutive step
  norms and its exact asymptotic value on power-law error sequences.
- The classical scalar Newton iteration (`scalarClassicalNewtonStep`,
  `scalarClassicalNewtonIter`) together with its second-order Taylor error identity and
  second-derivative bound.
- The scalar fixed-point derivative criterion `|1 - d / d₀| < 1 → (1 / 2) * |d| < |d₀|` (and
  equivalence when `d` and `d₀` have the same sign).

## Main declarations

- `Papers.arxiv_2608_22060.ConvergesWithQOrderAtLeast`
- `Papers.arxiv_2608_22060.convergesWithQOrderAtLeast_one_iff_exists_convergesQLinearlyTo`
- `Papers.arxiv_2608_22060.ConvergesWithQOrderAtLeast.convergesQSuperlinearlyTo_of_two`
- `Papers.arxiv_2608_22060.empiricalConvergenceRate`
- `Papers.arxiv_2608_22060.empiricalConvergenceRate_eq_of_pow_law`
- `Papers.arxiv_2608_22060.scalarClassicalNewtonStep`
- `Papers.arxiv_2608_22060.scalarClassicalNewtonIter`
- `Papers.arxiv_2608_22060.scalarClassicalNewtonStep_sub_root_eq`
- `Papers.arxiv_2608_22060.norm_scalarClassicalNewtonStep_sub_le`
- `Papers.arxiv_2608_22060.scalarModifiedNewton_deriv_lt_one_imp`
- `Papers.arxiv_2608_22060.scalarModifiedNewton_deriv_lt_one_iff_of_mul_pos`

## Source correspondence

- `TemplateIJMCS.tex`: Section 2 Definition 2.1 (lines 67–73), Definition 2.2 eq. (2.2)
  (lines 74–79), classical Newton iteration eqs. (1.1) and (2.4) (lines 58–60, 85–88), Taylor
  error analysis eq. (2.6) (lines 90–106), and Section 3 fixed-point derivative criterion eq. (3.9)
  (lines 238–245).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 Theorem 3.1 (`δ` at
`h = 0`) and Corollary 3.2(b).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_22060

/-! ### Q-order convergence and empirical rate estimator -/

section QOrder

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence `x : ℕ → E` converges to `α` with `q`-order at least `p` if `x k → α` and there
exist `c ≥ 0` and `K : ℕ` such that `‖x (k + 1) - α‖ ≤ c * ‖x k - α‖ ^ p` for all `k ≥ K`. -/
@[expose] def ConvergesWithQOrderAtLeast (x : ℕ → E) (α : E) (p : ℝ) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖x (k + 1) - α‖ ≤ c * ‖x k - α‖ ^ p

/-- Definitional unfolding of `ConvergesWithQOrderAtLeast`. -/
lemma convergesWithQOrderAtLeast_def (x : ℕ → E) (α : E) (p : ℝ) :
    ConvergesWithQOrderAtLeast x α p =
      (Tendsto x atTop (𝓝 α) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖x (k + 1) - α‖ ≤ c * ‖x k - α‖ ^ p) :=
  rfl

/-- Simplification characterization of `ConvergesWithQOrderAtLeast`. -/
lemma convergesWithQOrderAtLeast_iff {x : ℕ → E} {α : E} {p : ℝ} :
    ConvergesWithQOrderAtLeast x α p ↔
      Tendsto x atTop (𝓝 α) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖x (k + 1) - α‖ ≤ c * ‖x k - α‖ ^ p :=
  Iff.rfl

/-- If `x` converges to `α` with `q`-order at least `1` and contraction factor `r ∈ (0, 1)`, then
`Optimization.ConvergesQLinearlyTo x α r` holds. -/
theorem ConvergesWithQOrderAtLeast.convergesQLinearlyTo {x : ℕ → E} {α : E} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1)
    (hstep : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖x (k + 1) - α‖ ≤ r * ‖x k - α‖) :
    Optimization.ConvergesQLinearlyTo x α r := by
  rcases hstep with ⟨K, hK⟩
  refine ⟨hr₀, hr₁, eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩⟩
  simpa only [dist_eq_norm, Real.rpow_one] using hK k hk

/-- Conversely, `Optimization.ConvergesQLinearlyTo x α r` implies `ConvergesWithQOrderAtLeast x α 1`
with contraction constant `r`. -/
theorem convergesWithQOrderAtLeast_one_of_convergesQLinearlyTo {x : ℕ → E} {α : E} {r : ℝ}
    (hlin : Optimization.ConvergesQLinearlyTo x α r) :
    ConvergesWithQOrderAtLeast x α 1 := by
  refine ⟨hlin.tendsto, r, hlin.1.le, ?_⟩
  rcases eventually_atTop.mp hlin.2.2 with ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ by simpa only [dist_eq_norm, Real.rpow_one] using hK k hk⟩

/-- Equivalence between `q`-order at least `1` with factor `< 1` and the existence of a Q-linear
convergence rate `r ∈ (0, 1)`. -/
theorem convergesWithQOrderAtLeast_one_iff_exists_convergesQLinearlyTo {x : ℕ → E} {α : E} :
    (Tendsto x atTop (𝓝 α) ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖x (k + 1) - α‖ ≤ r * ‖x k - α‖) ↔
      ∃ r : ℝ, Optimization.ConvergesQLinearlyTo x α r := by
  constructor
  · rintro ⟨_, r, hr₀, hr₁, hstep⟩
    exact ⟨r, ConvergesWithQOrderAtLeast.convergesQLinearlyTo hr₀ hr₁ hstep⟩
  · rintro ⟨r, hlin⟩
    rcases eventually_atTop.mp hlin.2.2 with ⟨K, hK⟩
    exact ⟨hlin.tendsto, r, hlin.1, hlin.2.1, K,
      fun k hk ↦ by simpa only [dist_eq_norm] using hK k hk⟩

/-- Any sequence converging to `α` with `q`-order at least `2` converges Q-superlinearly in the
sense of `Optimization.ConvergesQSuperlinearlyTo`. -/
theorem ConvergesWithQOrderAtLeast.convergesQSuperlinearlyTo_of_two {x : ℕ → E} {α : E}
    (hq : ConvergesWithQOrderAtLeast x α 2) :
    Optimization.ConvergesQSuperlinearlyTo x α := by
  rcases hq with ⟨htend, c, hc, K, hK⟩
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := c) htend ?_
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  simpa only [dist_eq_norm, Real.rpow_two] using hK k hk

/-- Computational / empirical convergence-rate estimator from consecutive step norms at index `k`
(`k ≥ 2`): `log (‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) /
log (‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖)`. -/
@[expose] noncomputable def empiricalConvergenceRate (x : ℕ → E) (k : ℕ) : ℝ :=
  Real.log (‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) /
    Real.log (‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖)

/-- Definitional unfolding of `empiricalConvergenceRate`. -/
lemma empiricalConvergenceRate_def (x : ℕ → E) (k : ℕ) :
    empiricalConvergenceRate x k =
      Real.log (‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) /
        Real.log (‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖) :=
  rfl

/-- On an exact power-law step sequence `‖x (m + 1) - x m‖ = c * ‖x m - x (m - 1)‖ ^ p` with
`c > 0` and strictly positive distinct consecutive step norms, `empiricalConvergenceRate x k`
recovers the exact exponent `p`. -/
theorem empiricalConvergenceRate_eq_of_pow_law {x : ℕ → E} {k : ℕ}
    {c p : ℝ} (hc : 0 < c)
    (hd₀ : 0 < ‖x (k - 1) - x (k - 2)‖) (hd₁ : 0 < ‖x k - x (k - 1)‖)
    (hpow₁ : ‖x k - x (k - 1)‖ = c * ‖x (k - 1) - x (k - 2)‖ ^ p)
    (hpow₂ : ‖x (k + 1) - x k‖ = c * ‖x k - x (k - 1)‖ ^ p)
    (hneq : ‖x k - x (k - 1)‖ ≠ ‖x (k - 1) - x (k - 2)‖) :
    empiricalConvergenceRate x k = p := by
  set d₀ : ℝ := ‖x (k - 1) - x (k - 2)‖
  set d₁ : ℝ := ‖x k - x (k - 1)‖
  set d₂ : ℝ := ‖x (k + 1) - x k‖
  have hratio_pos : 0 < d₁ / d₀ := div_pos hd₁ hd₀
  have hratio_ne_one : d₁ / d₀ ≠ 1 := fun h1 ↦ hneq ((div_eq_one_iff_eq hd₀.ne').mp h1)
  have hlog_ne : Real.log (d₁ / d₀) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hratio_pos hratio_ne_one
  have hquot : d₂ / d₁ = (d₁ / d₀) ^ p := by
    calc
      d₂ / d₁ = (c * d₁ ^ p) / (c * d₀ ^ p) := by rw [hpow₂, hpow₁]
      _ = d₁ ^ p / d₀ ^ p := mul_div_mul_left _ _ hc.ne'
      _ = (d₁ / d₀) ^ p := (Real.div_rpow hd₁.le hd₀.le p).symm
  rw [empiricalConvergenceRate_def]
  change Real.log (d₂ / d₁) / Real.log (d₁ / d₀) = p
  rw [hquot, Real.log_rpow hratio_pos, mul_div_cancel_right₀ p hlog_ne]

end QOrder

/-! ### Classical scalar Newton step and second-order Taylor error bound -/

section ClassicalNewton

/-- Classical scalar Newton step `x ↦ x - f x / f' x`. -/
@[expose] noncomputable def scalarClassicalNewtonStep (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / f' x

/-- Definitional unfolding of `scalarClassicalNewtonStep`. -/
lemma scalarClassicalNewtonStep_def (f f' : ℝ → ℝ) :
    scalarClassicalNewtonStep f f' = fun x ↦ x - f x / f' x :=
  rfl

/-- Application lemma for `scalarClassicalNewtonStep`. -/
@[simp, grind =]
lemma scalarClassicalNewtonStep_apply (f f' : ℝ → ℝ) (x : ℝ) :
    scalarClassicalNewtonStep f f' x = x - f x / f' x :=
  rfl

/-- Classical scalar Newton iterate sequence starting from `x₀`. -/
@[expose] noncomputable def scalarClassicalNewtonIter (f f' : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) : ℝ :=
  (scalarClassicalNewtonStep f f')^[k] x₀

/-- Definitional unfolding of `scalarClassicalNewtonIter`. -/
lemma scalarClassicalNewtonIter_def (f f' : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    scalarClassicalNewtonIter f f' x₀ k = (scalarClassicalNewtonStep f f')^[k] x₀ :=
  rfl

/-- Base case `k = 0` of `scalarClassicalNewtonIter`. -/
@[simp, grind =]
lemma scalarClassicalNewtonIter_zero (f f' : ℝ → ℝ) (x₀ : ℝ) :
    scalarClassicalNewtonIter f f' x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `scalarClassicalNewtonIter`. -/
@[simp, grind =]
lemma scalarClassicalNewtonIter_succ (f f' : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    scalarClassicalNewtonIter f f' x₀ (k + 1) =
      scalarClassicalNewtonStep f f' (scalarClassicalNewtonIter f f' x₀ k) :=
  Function.iterate_succ_apply' (scalarClassicalNewtonStep f f') k x₀

/-- Exact algebraic Taylor error identity for classical Newton's method at a root `α`:
when `f α = 0` and `f' x ≠ 0`, `scalarClassicalNewtonStep f f' x - α =
(f α - f x - f' x * (α - x)) / f' x`. -/
theorem scalarClassicalNewtonStep_sub_root_eq {f f' : ℝ → ℝ} {α x : ℝ}
    (hroot : f α = 0) (hf' : f' x ≠ 0) :
    scalarClassicalNewtonStep f f' x - α = (f α - f x - f' x * (α - x)) / f' x := by
  rw [scalarClassicalNewtonStep_apply, hroot]
  field_simp [hf']
  ring

/-- Quadratic Taylor error bound for classical scalar Newton's method: if `f` has Lipschitz
derivative `f'` with constant `L` on a convex set `s` containing `α` and `x`, `f α = 0`, and
`f' x ≠ 0`, then `|scalarClassicalNewtonStep f f' x - α| ≤ (L / (2 * |f' x|)) * |x - α| ^ 2`. -/
theorem norm_scalarClassicalNewtonStep_sub_le {f f' : ℝ → ℝ} {s : Set ℝ} {L : NNReal}
    (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hf' : LipschitzOnWith L f' s)
    {α x : ℝ} (hα : α ∈ s) (hx : x ∈ s) (hroot : f α = 0) (hfx : f' x ≠ 0) :
    |scalarClassicalNewtonStep f f' x - α| ≤ ((L : ℝ) / (2 * |f' x|)) * |x - α| ^ 2 := by
  have hF : ∀ z ∈ s, HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' z)) z :=
    fun z hz ↦ (hf z hz).hasFDerivAt
  have hJ : LipschitzOnWith L
      (fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' z)) s := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, Real.norm_eq_abs, ← mul_sub]
    rw [abs_mul, mul_comm |w|]
    exact mul_le_mul_of_nonneg_right (hf'.norm_sub_le hu hv) (abs_nonneg w)
  have htaylor :=
    NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
      hs hF hJ hx hα
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    Real.norm_eq_abs] at htaylor
  rw [mul_comm (α - x) (f' x)] at htaylor
  rw [scalarClassicalNewtonStep_sub_root_eq hroot hfx, abs_div]
  calc
    |f α - f x - f' x * (α - x)| / |f' x|
        ≤ (((L : ℝ) / 2) * |α - x| ^ 2) / |f' x| :=
          div_le_div_of_nonneg_right htaylor (abs_nonneg _)
    _ = ((L : ℝ) / (2 * |f' x|)) * |x - α| ^ 2 := by
          rw [abs_sub_comm α x]
          ring

end ClassicalNewton

/-! ### Scalar fixed-point derivative criterion for modified Newton -/

section FixedPointCriterion

/-- Forward implication from the fixed-point contraction condition `|1 - d / d₀| < 1` of the
modified Newton map `g(x) = x - f(x) / d₀` to `(1 / 2) * |d| < |d₀|`. -/
theorem scalarModifiedNewton_deriv_lt_one_imp {d₀ d : ℝ} (hd₀ : d₀ ≠ 0)
    (hlt : |1 - d / d₀| < 1) :
    (1 / 2 : ℝ) * |d| < |d₀| := by
  have h1 : |d / d₀| < 2 := by
    calc
      |d / d₀| = |1 - (1 - d / d₀)| := by ring_nf
      _ ≤ |1| + |1 - d / d₀| := abs_sub _ _
      _ < 1 + 1 := by simpa using hlt
      _ = 2 := by norm_num
  rw [abs_div, div_lt_iff₀ (abs_pos.mpr hd₀)] at h1
  linarith

/-- When `d` and `d₀` have the same strict sign (`0 < d * d₀`), the modified Newton fixed-point
derivative condition `|1 - d / d₀| < 1` is equivalent to `(1 / 2) * |d| < |d₀|`. -/
theorem scalarModifiedNewton_deriv_lt_one_iff_of_mul_pos {d₀ d : ℝ} (hpos : 0 < d * d₀) :
    |1 - d / d₀| < 1 ↔ (1 / 2 : ℝ) * |d| < |d₀| := by
  have hd₀ : d₀ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ⟨scalarModifiedNewton_deriv_lt_one_imp hd₀, fun hhalf ↦ ?_⟩
  have hdiv_pos : 0 < d / d₀ := by
    have heq : d / d₀ = (d * d₀) / d₀ ^ 2 := by field_simp [hd₀]
    rw [heq]
    exact div_pos hpos (sq_pos_of_ne_zero hd₀)
  have hdiv_lt : d / d₀ < 2 := by
    have hlt' : |d| / |d₀| < 2 := (div_lt_iff₀ (abs_pos.mpr hd₀)).mpr (by linarith)
    rw [← abs_div, abs_of_pos hdiv_pos] at hlt'
    exact hlt'
  rw [abs_lt]
  constructor <;> linarith

end FixedPointCriterion

end Papers.arxiv_2608_22060
