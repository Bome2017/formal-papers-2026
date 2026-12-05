module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local Truncation Error Estimates for $\zeta$-Methods

This module formalizes the single-step local truncation error estimates for $\zeta$-methods and
their associated time-regularity constants from Eddy de Leon and Caroline Lasser, *Residual-Based
Time Discretization on Nonlinear Approximation Manifolds: Analysis and Gaussian Applications*
(`arXiv:2607.15086v1`), in arbitrary real Banach spaces without finite-dimensionality assumptions
on the state space. All declarations in this module are proved unconditionally under standard Lean
axioms.

1. **Single-step $\zeta$-method local error and time-regularity constants**:
   - `Papers.arxiv_2607_15086.zetaLocalError`: the single-step $\zeta$-method local error
     $e_k = \psi(t_{k+1}) - \psi(t_k)
       - h(\zeta f(t_k, \psi(t_k)) + (1 - \zeta) f(t_{k+1}, \psi(t_{k+1})))$
     in an arbitrary real module / Banach space `E`.
   - `Papers.arxiv_2607_15086.firstOrderTimeConst` and
     `Papers.arxiv_2607_15086.midpointThirdOrderConst`: the time-regularity constants $c_1, c_2$
     defined via `iteratedDerivWithin` on $[0, T]$, together with `ContDiff ℝ` identities
     (`firstOrderTimeConst_eq_of_contDiff`, `midpointThirdOrderConst_eq_of_contDiff`) in terms of
     global `iteratedDeriv`.
2. **Peano integral representations and local truncation error bounds**:
   - `Papers.arxiv_2607_15086.zetaLocalError_eq_integral` and
     `Papers.arxiv_2607_15086.zetaLocalError_midpoint_eq_integral`: Peano kernel integral
     representations obtained directly via Banach-space interval integration by parts.
   - `Papers.arxiv_2607_15086.norm_zetaLocalError_le_firstOrder`,
     `Papers.arxiv_2607_15086.norm_zetaLocalError_midpoint_le_thirdOrder`, and their
     `ContDiff ℝ` corollaries (`norm_zetaLocalError_le_firstOrder_of_contDiff`,
     `norm_zetaLocalError_midpoint_le_thirdOrder_of_contDiff`): the $O(h^2)$ bound for general
     $\zeta$ and the $O(h^3)$ midpoint bound for $\zeta = 1/2$.

## Main declarations

- `Papers.arxiv_2607_15086.zetaLocalError`, `Papers.arxiv_2607_15086.zetaLocalError_def`
- `Papers.arxiv_2607_15086.firstOrderTimeConst`,
  `Papers.arxiv_2607_15086.firstOrderTimeConst_def`
- `Papers.arxiv_2607_15086.midpointThirdOrderConst`,
  `Papers.arxiv_2607_15086.midpointThirdOrderConst_def`
- `Papers.arxiv_2607_15086.zetaLocalError_eq_integral`,
  `Papers.arxiv_2607_15086.zetaLocalError_midpoint_eq_integral`
- `Papers.arxiv_2607_15086.norm_zetaLocalError_le_firstOrder`,
  `Papers.arxiv_2607_15086.norm_zetaLocalError_midpoint_le_thirdOrder`
- `Papers.arxiv_2607_15086.norm_zetaLocalError_le_firstOrder_of_contDiff`,
  `Papers.arxiv_2607_15086.norm_zetaLocalError_midpoint_le_thirdOrder_of_contDiff`
- `Papers.arxiv_2607_15086.exists_trapezoidal_peano_sign_counterexample`,
  `Papers.arxiv_2607_15086.exists_lp_trapezoidal_peano_sign_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2607.15086v1`):
  - Equation `(4.3)`:
    `Papers.arxiv_2607_15086.firstOrderTimeConst`,
    `Papers.arxiv_2607_15086.midpointThirdOrderConst`,
    `Papers.arxiv_2607_15086.firstOrderTimeConst_eq_of_contDiff`,
    `Papers.arxiv_2607_15086.midpointThirdOrderConst_eq_of_contDiff`.
  - Appendix A, Lemma A.1:
    `Papers.arxiv_2607_15086.zetaLocalError`,
    `Papers.arxiv_2607_15086.zetaLocalError_eq_integral`,
    `Papers.arxiv_2607_15086.zetaLocalError_midpoint_eq_integral`,
    `Papers.arxiv_2607_15086.norm_zetaLocalError_le_firstOrder`,
    `Papers.arxiv_2607_15086.norm_zetaLocalError_midpoint_le_thirdOrder`,
    `Papers.arxiv_2607_15086.norm_zetaLocalError_le_firstOrder_of_contDiff`,
    `Papers.arxiv_2607_15086.norm_zetaLocalError_midpoint_le_thirdOrder_of_contDiff`,
    `Papers.arxiv_2607_15086.exists_trapezoidal_peano_sign_counterexample`,
    `Papers.arxiv_2607_15086.exists_lp_trapezoidal_peano_sign_counterexample`.

## Formalization Notes

- In Appendix A (`\label{lem:local_error}` proof, `arXiv:2607.15086v1`, line 1714), the first
  integral remainder is written as $I_1 = \int_{t_k}^{t_{k+1}} (t - m_k) \psi''(t)\,dt$;
  integration by parts yields the opposite sign
  $I_1 = -\int_{t_k}^{t_{k+1}} (t - m_k) \psi''(t)\,dt$ (witnessed by
  `exists_trapezoidal_peano_sign_counterexample` and
  `exists_lp_trapezoidal_peano_sign_counterexample`), which does not affect the norm estimate or
  lemma statement.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2607_15086

/-! ### Single-Step Local Error Definition and Specializations -/

section LocalErrorDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single-step local truncation error of the $\zeta$-method with step size `h` at time `t`
for a trajectory `ψ : ℝ → E` and vector field `f : ℝ → E → E`. -/
noncomputable def zetaLocalError (f : ℝ → E → E) (ψ : ℝ → E) (ζ h t : ℝ) : E :=
  ψ (t + h) - ψ t - h • (ζ • f t (ψ t) + (1 - ζ) • f (t + h) (ψ (t + h)))

/-- Definitional unfolding of `zetaLocalError`. -/
lemma zetaLocalError_def (f : ℝ → E → E) (ψ : ℝ → E) (ζ h t : ℝ) :
    zetaLocalError f ψ ζ h t =
      ψ (t + h) - ψ t - h • (ζ • f t (ψ t) + (1 - ζ) • f (t + h) (ψ (t + h))) := by rfl

/-- At zero step size `h = 0`, the single-step $\zeta$-method local error vanishes. -/
@[simp, grind =]
lemma zetaLocalError_zero_step (f : ℝ → E → E) (ψ : ℝ → E) (ζ t : ℝ) :
    zetaLocalError f ψ ζ 0 t = 0 := by
  simp [zetaLocalError_def]

/-- Specialization of `zetaLocalError` to the implicit Euler parameter `ζ = 0`. -/
@[simp, grind =]
lemma zetaLocalError_zero (f : ℝ → E → E) (ψ : ℝ → E) (h t : ℝ) :
    zetaLocalError f ψ 0 h t = ψ (t + h) - ψ t - h • f (t + h) (ψ (t + h)) := by
  simp [zetaLocalError_def]

/-- Specialization of `zetaLocalError` to the explicit Euler parameter `ζ = 1`. -/
@[simp, grind =]
lemma zetaLocalError_one (f : ℝ → E → E) (ψ : ℝ → E) (h t : ℝ) :
    zetaLocalError f ψ 1 h t = ψ (t + h) - ψ t - h • f t (ψ t) := by
  simp [zetaLocalError_def]

/-- Simplified form of the local error for the midpoint / Crank–Nicolson method (`ζ = 1 / 2`). -/
lemma zetaLocalError_midpoint (f : ℝ → E → E) (ψ : ℝ → E) (h t : ℝ) :
    zetaLocalError f ψ (1 / 2) h t =
      ψ (t + h) - ψ t - (h / 2) • (f t (ψ t) + f (t + h) (ψ (t + h))) := by
  rw [zetaLocalError_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← smul_add, smul_smul]
  have hmul : h * (1 / 2) = h / 2 := by ring
  rw [hmul]

end LocalErrorDefs

/-! ### Time-Regularity Constants -/

section TimeConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order time-regularity constant
`(|1 / 2 - ζ| + 1 / 4) * sup_{t ∈ [0, T]} ‖ψ''(t)‖` using `iteratedDerivWithin` on `[0, T]`. -/
noncomputable def firstOrderTimeConst (ζ T : ℝ) (ψ : ℝ → E) : ℝ :=
  (|1 / 2 - ζ| + 1 / 4) *
    sSup ((fun t ↦ ‖iteratedDerivWithin 2 ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T)

/-- Definitional unfolding of `firstOrderTimeConst`. -/
lemma firstOrderTimeConst_def (ζ T : ℝ) (ψ : ℝ → E) :
    firstOrderTimeConst ζ T ψ =
      (|1 / 2 - ζ| + 1 / 4) *
        sSup ((fun t ↦ ‖iteratedDerivWithin 2 ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T) := by rfl

/-- Nonnegativity of `firstOrderTimeConst`. -/
lemma firstOrderTimeConst_nonneg (ζ T : ℝ) (ψ : ℝ → E) : 0 ≤ firstOrderTimeConst ζ T ψ := by
  rw [firstOrderTimeConst_def]
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg _

/-- Third-order time-regularity constant
`(1 / 12) * sup_{t ∈ [0, T]} ‖ψ'''(t)‖` for the midpoint rule `ζ = 1 / 2`, using
`iteratedDerivWithin` on `[0, T]`. -/
noncomputable def midpointThirdOrderConst (T : ℝ) (ψ : ℝ → E) : ℝ :=
  (1 / 12) * sSup ((fun t ↦ ‖iteratedDerivWithin 3 ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T)

/-- Definitional unfolding of `midpointThirdOrderConst`. -/
lemma midpointThirdOrderConst_def (T : ℝ) (ψ : ℝ → E) :
    midpointThirdOrderConst T ψ =
      (1 / 12) *
        sSup ((fun t ↦ ‖iteratedDerivWithin 3 ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T) := by rfl

/-- Nonnegativity of `midpointThirdOrderConst`. -/
lemma midpointThirdOrderConst_nonneg (T : ℝ) (ψ : ℝ → E) : 0 ≤ midpointThirdOrderConst T ψ := by
  rw [midpointThirdOrderConst_def]
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg _

private lemma sSup_norm_iteratedDerivWithin_eq {n : ℕ} {T : ℝ} {ψ : ℝ → E}
    (hT : 0 < T) (hψ : ContDiff ℝ n ψ) :
    sSup ((fun t ↦ ‖iteratedDerivWithin n ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T) =
      sSup ((fun t ↦ ‖iteratedDeriv n ψ t‖) '' Set.Icc 0 T) := by
  have hU : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  congr 1
  ext y
  constructor <;> rintro ⟨t, ht, rfl⟩
  · refine ⟨t, ht, ?_⟩
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hψ.contDiffAt) ht]
  · refine ⟨t, ht, ?_⟩
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hψ.contDiffAt) ht]

/-- For a globally `C^2` function `ψ` on `[0, T]` (`0 < T`), `firstOrderTimeConst` agrees with
the global `iteratedDeriv 2` expression. -/
lemma firstOrderTimeConst_eq_of_contDiff {ζ T : ℝ} {ψ : ℝ → E}
    (hT : 0 < T) (hψ : ContDiff ℝ 2 ψ) :
    firstOrderTimeConst ζ T ψ =
      (|1 / 2 - ζ| + 1 / 4) * sSup ((fun t ↦ ‖iteratedDeriv 2 ψ t‖) '' Set.Icc 0 T) := by
  rw [firstOrderTimeConst_def, sSup_norm_iteratedDerivWithin_eq hT hψ]

/-- For a globally `C^3` function `ψ` on `[0, T]` (`0 < T`), `midpointThirdOrderConst` agrees
with the global `iteratedDeriv 3` expression. -/
lemma midpointThirdOrderConst_eq_of_contDiff {T : ℝ} {ψ : ℝ → E}
    (hT : 0 < T) (hψ : ContDiff ℝ 3 ψ) :
    midpointThirdOrderConst T ψ =
      (1 / 12) * sSup ((fun t ↦ ‖iteratedDeriv 3 ψ t‖) '' Set.Icc 0 T) := by
  rw [midpointThirdOrderConst_def, sSup_norm_iteratedDerivWithin_eq hT hψ]

end TimeConstants

/-! ### Auxiliary Calculus and Kernel Integral Lemmas -/

section LocalErrorAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iteratedDerivWithin_one_eq_of_hasDerivWithinAt {f : ℝ → E → E} {ψ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 1 ψ (Set.Icc 0 T) t = f t (ψ t) := by
  rw [iteratedDerivWithin_one]
  exact (hf t ht).derivWithin ((uniqueDiffOn_Icc hT) t ht)

private lemma hasDerivWithinAt_iteratedDerivWithin_succ {n m : ℕ} {ψ : ℝ → E} {T a b : ℝ}
    (hT : 0 < T) (hm : m < n) (hψ : ContDiffOn ℝ n ψ (Set.Icc 0 T))
    (hab : [[a, b]] ⊆ Set.Icc 0 T) :
    ∀ t ∈ [[a, b]],
      HasDerivWithinAt (iteratedDerivWithin m ψ (Set.Icc 0 T))
        (iteratedDerivWithin (m + 1) ψ (Set.Icc 0 T) t) [[a, b]] t := by
  intro t ht
  have htT : t ∈ Set.Icc 0 T := hab ht
  have hdiff := hψ.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm)
    (uniqueDiffOn_Icc hT) t htT
  rw [iteratedDerivWithin_succ]
  exact hdiff.hasDerivWithinAt.mono hab

private lemma continuousOn_iteratedDerivWithin_uIcc {n m : ℕ} {ψ : ℝ → E} {T a b : ℝ}
    (hT : 0 < T) (hm : m ≤ n) (hψ : ContDiffOn ℝ n ψ (Set.Icc 0 T))
    (hab : [[a, b]] ⊆ Set.Icc 0 T) :
    ContinuousOn (iteratedDerivWithin m ψ (Set.Icc 0 T)) [[a, b]] :=
  (hψ.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Icc hT)).mono hab

private lemma intervalIntegral_abs_sub_midpoint {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, |t - (a + b) / 2| = (b - a) ^ 2 / 4 := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp only [m]; linarith
  have hmb : m ≤ b := by dsimp only [m]; linarith
  have hint : IntervalIntegrable (fun t ↦ |t - m|) volume a b :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable a b
  have hleft : ∫ t in a..m, |t - m| = ∫ t in a..m, (m - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ham, Set.mem_Icc] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring
  have hright : ∫ t in m..b, |t - m| = ∫ t in m..b, (t - m) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hmb, Set.mem_Icc] at ht
    exact abs_of_nonneg (by linarith [ht.1])
  have hL : ∫ t in a..m, (m - t) = (m - a) ^ 2 / 2 := by
    have hderiv : ∀ t ∈ [[a, m]], HasDerivAt (fun s : ℝ ↦ -(m - s) ^ 2 / 2) (m - t) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ ↦ m - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub m
      convert (((hsub.pow 2).neg).div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable a m)]
    ring
  have hR : ∫ t in m..b, (t - m) = (b - m) ^ 2 / 2 := by
    have hderiv : ∀ t ∈ [[m, b]], HasDerivAt (fun s : ℝ ↦ (s - m) ^ 2 / 2) (t - m) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ ↦ s - m) 1 t := (hasDerivAt_id t).sub_const m
      convert ((hsub.pow 2).div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable m b)]
    ring
  have hab_sub₁ : [[a, m]] ⊆ [[a, b]] := by
    rw [uIcc_of_le ham, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right hmb
  have hab_sub₂ : [[m, b]] ⊆ [[a, b]] := by
    rw [uIcc_of_le hmb, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_left ham
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hab_sub₁)
    (hint.mono_set hab_sub₂), hleft, hright, hL, hR]
  dsimp only [m]
  ring

private lemma intervalIntegral_midpoint_kernel {a b : ℝ} :
    ∫ t in a..b, (t - a) * (b - t) / 2 = (b - a) ^ 3 / 12 := by
  let F : ℝ → ℝ := fun t ↦ (-t ^ 3 / 3 + (a + b) / 2 * t ^ 2 - a * b * t) / 2
  have hderiv : ∀ t ∈ [[a, b]], HasDerivAt F ((t - a) * (b - t) / 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 3 / 3) (-(t ^ 2)) t := by
      convert ((hasDerivAt_pow 3 t).neg.div_const 3) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (a + b) / 2 * s ^ 2) ((a + b) * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((a + b) / 2)) using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ ↦ a * b * s) (a * b) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (a * b)
    convert (((h1.add h2).sub h3).div_const 2) using 1
    ring
  have hint : IntervalIntegrable (fun t ↦ (t - a) * (b - t) / 2) volume a b :=
    (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const
      2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma norm_integral_smul_le_sSup {g : ℝ → ℝ} {ψn : ℝ → E} {a b M : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (hψn : ContinuousOn ψn (Set.Icc a b))
    (hM : ∀ s ∈ Set.Icc a b, ‖ψn s‖ ≤ M) :
    ‖∫ s in a..b, g s • ψn s‖ ≤ (∫ s in a..b, |g s|) * M := by
  have hint_norm : IntervalIntegrable (fun s ↦ |g s| * ‖ψn s‖) volume a b :=
    (hg.abs.mul hψn.norm).intervalIntegrable_of_Icc hab
  have hint_rhs : IntervalIntegrable (fun s ↦ |g s| * M) volume a b :=
    (hg.abs.mul continuousOn_const).intervalIntegrable_of_Icc hab
  calc ‖∫ s in a..b, g s • ψn s‖
      ≤ ∫ s in a..b, ‖g s • ψn s‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ s in a..b, |g s| * ‖ψn s‖ := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∫ s in a..b, |g s| * M := by
        refine intervalIntegral.integral_mono_on hab hint_norm hint_rhs fun s hs ↦ ?_
        exact mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg _)
    _ = (∫ s in a..b, |g s|) * M := by
        rw [intervalIntegral.integral_mul_const]

private lemma bddAbove_image_norm_iteratedDerivWithin {n : ℕ} {T : ℝ} {ψ : ℝ → E}
    (hT : 0 < T) (hψ : ContDiffOn ℝ n ψ (Set.Icc 0 T)) :
    BddAbove ((fun t ↦ ‖iteratedDerivWithin n ψ (Set.Icc 0 T) t‖) '' Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun t ↦ ‖iteratedDerivWithin n ψ (Set.Icc 0 T) t‖) (Set.Icc 0 T) :=
    (hψ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)).norm
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

end LocalErrorAux

/-! ### Peano Integral Representations and Local Error Bounds -/

section LocalErrorProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_eq_sub_of_hasDerivWithinAt {f f' : ℝ → E} {a b : ℝ}
    (hf : ∀ x ∈ [[a, b]], HasDerivWithinAt f (f' x) [[a, b]] x)
    (hf' : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hf x hx).continuousWithinAt)
    (fun x hx ↦ ((hf x (mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    hf'

private lemma sub_sub_trapezoidal_eq_neg_integral {ψ : ℝ → E} {T a b : ℝ}
    (hT : 0 < T) (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T)) (hab : [[a, b]] ⊆ Set.Icc 0 T) :
    ψ b - ψ a - ((b - a) / 2) •
        (iteratedDerivWithin 1 ψ (Set.Icc 0 T) a + iteratedDerivWithin 1 ψ (Set.Icc 0 T) b) =
      -∫ t in a..b, (t - (a + b) / 2) • iteratedDerivWithin 2 ψ (Set.Icc 0 T) t := by
  let ψ₁ := iteratedDerivWithin 1 ψ (Set.Icc 0 T)
  let ψ₂ := iteratedDerivWithin 2 ψ (Set.Icc 0 T)
  have hψ₀ : ∀ t ∈ [[a, b]], HasDerivWithinAt ψ (ψ₁ t) [[a, b]] t := by
    intro t ht
    have htT : t ∈ Set.Icc 0 T := hab ht
    have hdiff := hψ.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
      (uniqueDiffOn_Icc hT) t htT
    rw [iteratedDerivWithin_zero] at hdiff
    have hdw : HasDerivWithinAt ψ (derivWithin ψ (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
      hdiff.hasDerivWithinAt
    rw [← iteratedDerivWithin_one] at hdw
    exact hdw.mono hab
  have hψ₁_int : IntervalIntegrable ψ₁ volume a b :=
    (continuousOn_iteratedDerivWithin_uIcc hT (by norm_num) hψ hab).intervalIntegrable
  have hftc₀ : ∫ t in a..b, ψ₁ t = ψ b - ψ a :=
    integral_eq_sub_of_hasDerivWithinAt hψ₀ hψ₁_int
  have hψ₁_deriv : ∀ t ∈ [[a, b]], HasDerivWithinAt ψ₁ (ψ₂ t) [[a, b]] t :=
    hasDerivWithinAt_iteratedDerivWithin_succ hT (by norm_num) hψ hab
  have hψ₂_int : IntervalIntegrable ψ₂ volume a b :=
    (continuousOn_iteratedDerivWithin_uIcc hT (by norm_num) hψ hab).intervalIntegrable
  have hu : ∀ t ∈ [[a, b]], HasDerivWithinAt (fun s : ℝ ↦ s - (a + b) / 2) 1 [[a, b]] t :=
    fun t _ ↦ ((hasDerivAt_id t).sub_const ((a + b) / 2)).hasDerivWithinAt
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    hu hψ₁_deriv intervalIntegrable_const hψ₂_int
  simp only [one_smul] at hibp
  rw [hftc₀] at hibp
  have hbdry : (b - (a + b) / 2) • ψ₁ b - (a - (a + b) / 2) • ψ₁ a =
      ((b - a) / 2) • (ψ₁ a + ψ₁ b) := by
    have hb : b - (a + b) / 2 = (b - a) / 2 := by ring
    have ha : a - (a + b) / 2 = -((b - a) / 2) := by ring
    rw [hb, ha, neg_smul, sub_neg_eq_add, smul_add, add_comm]
  rw [hbdry] at hibp
  rw [hibp]
  abel

/-- Peano-type integral representation of the $\zeta$-method local error on `[t, t + h]`:
`zetaLocalError f ψ ζ h t =
  (-∫ s in t..(t + h), (s - (t + (t + h)) / 2) • ψ'' s) -
    (h * (1 / 2 - ζ)) • ∫ s in t..(t + h), ψ'' s`. -/
theorem zetaLocalError_eq_integral {f : ℝ → E → E} {ψ : ℝ → E} {ζ T h t : ℝ}
    (hT : 0 < T) (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f s (ψ s)) (Set.Icc 0 T) s)
    (ht : t ∈ Set.Icc 0 T) (hth : t + h ∈ Set.Icc 0 T) :
    zetaLocalError f ψ ζ h t =
      (-∫ s in t..(t + h), (s - (t + (t + h)) / 2) • iteratedDerivWithin 2 ψ (Set.Icc 0 T) s) -
        (h * (1 / 2 - ζ)) • ∫ s in t..(t + h), iteratedDerivWithin 2 ψ (Set.Icc 0 T) s := by
  let ψ₁ := iteratedDerivWithin 1 ψ (Set.Icc 0 T)
  let ψ₂ := iteratedDerivWithin 2 ψ (Set.Icc 0 T)
  have hab : [[t, t + h]] ⊆ Set.Icc 0 T := uIcc_subset_Icc ht hth
  have hfa : f t (ψ t) = ψ₁ t := (iteratedDerivWithin_one_eq_of_hasDerivWithinAt hT hf ht).symm
  have hfb : f (t + h) (ψ (t + h)) = ψ₁ (t + h) :=
    (iteratedDerivWithin_one_eq_of_hasDerivWithinAt hT hf hth).symm
  have htrap := sub_sub_trapezoidal_eq_neg_integral hT hψ hab
  have hftc₁ : ∫ s in t..(t + h), ψ₂ s = ψ₁ (t + h) - ψ₁ t :=
    integral_eq_sub_of_hasDerivWithinAt
      (hasDerivWithinAt_iteratedDerivWithin_succ hT (by norm_num) hψ hab)
      (continuousOn_iteratedDerivWithin_uIcc hT (by norm_num) hψ hab).intervalIntegrable
  rw [zetaLocalError_def, hfa, hfb, hftc₁, ← htrap]
  have hsub : (t + h - t) / 2 = h / 2 := by ring
  rw [hsub]
  have halg : h • (ζ • ψ₁ t + (1 - ζ) • ψ₁ (t + h)) =
      (h / 2) • (ψ₁ t + ψ₁ (t + h)) + (h * (1 / 2 - ζ)) • (ψ₁ (t + h) - ψ₁ t) := by
    simp only [smul_add, smul_sub, smul_smul]
    have c1 : h * ζ = h / 2 - h * (1 / 2 - ζ) := by ring
    have c2 : h * (1 - ζ) = h / 2 + h * (1 / 2 - ζ) := by ring
    rw [c1, c2, sub_smul, add_smul]
    abel
  rw [halg]
  abel

/-- Second-order Peano integral representation of the midpoint (`ζ = 1 / 2`) local error on
`[t, t + h]`:
`zetaLocalError f ψ (1 / 2) h t =
  ∫ s in t..(t + h), ((s - t) * (s - (t + h)) / 2) • ψ''' s`. -/
theorem zetaLocalError_midpoint_eq_integral {f : ℝ → E → E} {ψ : ℝ → E} {T h t : ℝ}
    (hT : 0 < T) (hψ : ContDiffOn ℝ 3 ψ (Set.Icc 0 T))
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f s (ψ s)) (Set.Icc 0 T) s)
    (ht : t ∈ Set.Icc 0 T) (hth : t + h ∈ Set.Icc 0 T) :
    zetaLocalError f ψ (1 / 2) h t =
      ∫ s in t..(t + h),
        ((s - t) * (s - (t + h)) / 2) • iteratedDerivWithin 3 ψ (Set.Icc 0 T) s := by
  let ψ₁ := iteratedDerivWithin 1 ψ (Set.Icc 0 T)
  let ψ₂ := iteratedDerivWithin 2 ψ (Set.Icc 0 T)
  let ψ₃ := iteratedDerivWithin 3 ψ (Set.Icc 0 T)
  have hab : [[t, t + h]] ⊆ Set.Icc 0 T := uIcc_subset_Icc ht hth
  have hfa : f t (ψ t) = ψ₁ t := (iteratedDerivWithin_one_eq_of_hasDerivWithinAt hT hf ht).symm
  have hfb : f (t + h) (ψ (t + h)) = ψ₁ (t + h) :=
    (iteratedDerivWithin_one_eq_of_hasDerivWithinAt hT hf hth).symm
  have htrap := sub_sub_trapezoidal_eq_neg_integral hT (hψ.of_le (by norm_num)) hab
  have hsub : (t + h - t) / 2 = h / 2 := by ring
  rw [hsub] at htrap
  have hw : ∀ s ∈ [[t, t + h]],
      HasDerivWithinAt (fun r : ℝ ↦ (r - t) * (r - (t + h)) / 2) (s - (t + (t + h)) / 2)
        [[t, t + h]] s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := (hasDerivAt_id s).sub_const t
    have h2 : HasDerivAt (fun r : ℝ ↦ r - (t + h)) 1 s := (hasDerivAt_id s).sub_const (t + h)
    have hmul : HasDerivAt (fun r : ℝ ↦ (r - t) * (r - (t + h)) / 2)
        ((1 * (s - (t + h)) + (s - t) * 1) / 2) s := (h1.mul h2).div_const 2
    convert hmul.hasDerivWithinAt using 1
    ring
  have hw' : IntervalIntegrable (fun s : ℝ ↦ s - (t + (t + h)) / 2) volume t (t + h) :=
    (continuous_id.sub continuous_const).intervalIntegrable t (t + h)
  have hψ₂_deriv : ∀ s ∈ [[t, t + h]], HasDerivWithinAt ψ₂ (ψ₃ s) [[t, t + h]] s :=
    hasDerivWithinAt_iteratedDerivWithin_succ hT (by norm_num) hψ hab
  have hψ₃_int : IntervalIntegrable ψ₃ volume t (t + h) :=
    (continuousOn_iteratedDerivWithin_uIcc hT (by norm_num) hψ hab).intervalIntegrable
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    hw hψ₂_deriv hw' hψ₃_int
  have hbdry : ((t + h - t) * (t + h - (t + h)) / 2) • ψ₂ (t + h) -
      ((t - t) * (t - (t + h)) / 2) • ψ₂ t = 0 := by simp
  rw [hbdry, zero_sub] at hibp
  rw [zetaLocalError_midpoint, hfa, hfb, htrap, ← hibp]

private lemma step_interval_mem_Icc {T h : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    (k : ℝ) * h ∈ Set.Icc 0 T ∧ (k : ℝ) * h + h ∈ Set.Icc 0 T ∧
      Set.Icc ((k : ℝ) * h) ((k : ℝ) * h + h) ⊆ Set.Icc 0 T := by
  have ha0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
  have hab : (k : ℝ) * h ≤ (k : ℝ) * h + h := by linarith
  have hbT : (k : ℝ) * h + h ≤ T := by
    calc (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h := by rw [Nat.cast_add, Nat.cast_one]; ring
      _ ≤ T := hk
  exact ⟨⟨ha0, hab.trans hbT⟩, ⟨ha0.trans hab, hbT⟩, Set.Icc_subset_Icc ha0 hbT⟩

/-- **First-order local truncation error of $\zeta$-methods**: for a $C^2$ trajectory `ψ` solving
`ψ'(t) = f(t, ψ(t))` on `[0, T]` (`0 < T`), step size `h > 0`, and `((k + 1 : ℕ) : ℝ) * h ≤ T`,
the local error at `t_k = k * h` satisfies
`‖zetaLocalError f ψ ζ h (k * h)‖ ≤ firstOrderTimeConst ζ T ψ * h ^ 2`. -/
theorem norm_zetaLocalError_le_firstOrder {f : ℝ → E → E} {ψ : ℝ → E} {ζ T h : ℝ} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖zetaLocalError f ψ ζ h (k * h)‖ ≤ firstOrderTimeConst ζ T ψ * h ^ 2 := by
  set a : ℝ := (k : ℝ) * h
  set b : ℝ := a + h
  have hab : a ≤ b := by dsimp only [b]; linarith
  obtain ⟨haT, hbT_mem, hab_sub⟩ := step_interval_mem_Icc hh hk
  have hsub_uIcc : [[a, b]] ⊆ Set.Icc 0 T := by rwa [uIcc_of_le hab]
  let ψ₂ := iteratedDerivWithin 2 ψ (Set.Icc 0 T)
  let S₂ : ℝ := sSup ((fun t ↦ ‖ψ₂ t‖) '' Set.Icc 0 T)
  have hbdd := bddAbove_image_norm_iteratedDerivWithin hT hψ
  have hM : ∀ s ∈ Set.Icc a b, ‖ψ₂ s‖ ≤ S₂ := fun s hs ↦ le_csSup hbdd ⟨s, hab_sub hs, rfl⟩
  have hψ₂_cont : ContinuousOn ψ₂ (Set.Icc a b) := by
    simpa only [uIcc_of_le hab] using
      continuousOn_iteratedDerivWithin_uIcc hT le_rfl hψ hsub_uIcc
  have hI1 : ‖-∫ s in a..b, (s - (a + b) / 2) • ψ₂ s‖ ≤ (1 / 4) * S₂ * h ^ 2 := by
    rw [norm_neg]
    have hg_cont : ContinuousOn (fun s : ℝ ↦ s - (a + b) / 2) (Set.Icc a b) :=
      (continuous_id.sub continuous_const).continuousOn
    have hle := norm_integral_smul_le_sSup hab hg_cont hψ₂_cont hM
    rw [intervalIntegral_abs_sub_midpoint hab] at hle
    have hba : (b - a) ^ 2 / 4 = h ^ 2 / 4 := by dsimp only [b]; ring
    rw [hba] at hle
    linarith
  have hI2 : ‖(h * (1 / 2 - ζ)) • ∫ s in a..b, ψ₂ s‖ ≤ |1 / 2 - ζ| * S₂ * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    have hle : ‖∫ s in a..b, ψ₂ s‖ ≤ S₂ * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hab] at hs
        exact hM s (Set.Ioc_subset_Icc_self hs)
    have hba : |b - a| = h := by dsimp only [b]; rw [add_sub_cancel_left, abs_of_pos hh]
    rw [hba] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg hh.le (abs_nonneg (1 / 2 - ζ)))
    linarith
  calc ‖zetaLocalError f ψ ζ h a‖
      = ‖(-∫ s in a..b, (s - (a + b) / 2) • ψ₂ s) -
          (h * (1 / 2 - ζ)) • ∫ s in a..b, ψ₂ s‖ := by
          rw [zetaLocalError_eq_integral hT hψ hf haT hbT_mem]
    _ ≤ ‖-∫ s in a..b, (s - (a + b) / 2) • ψ₂ s‖ +
          ‖(h * (1 / 2 - ζ)) • ∫ s in a..b, ψ₂ s‖ := norm_sub_le _ _
    _ ≤ (1 / 4) * S₂ * h ^ 2 + |1 / 2 - ζ| * S₂ * h ^ 2 := add_le_add hI1 hI2
    _ = firstOrderTimeConst ζ T ψ * h ^ 2 := by
        rw [firstOrderTimeConst_def]
        change _ = (|1 / 2 - ζ| + 1 / 4) * S₂ * h ^ 2
        ring

/-- **Third-order local truncation error of the midpoint method (`ζ = 1 / 2`)**: for a $C^3$
trajectory `ψ` solving `ψ'(t) = f(t, ψ(t))` on `[0, T]` (`0 < T`), step size `h > 0`, and
`((k + 1 : ℕ) : ℝ) * h ≤ T`, the local error at `t_k = k * h` satisfies
`‖zetaLocalError f ψ (1 / 2) h (k * h)‖ ≤ midpointThirdOrderConst T ψ * h ^ 3`. -/
theorem norm_zetaLocalError_midpoint_le_thirdOrder {f : ℝ → E → E} {ψ : ℝ → E} {T h : ℝ} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hψ : ContDiffOn ℝ 3 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖zetaLocalError f ψ (1 / 2) h (k * h)‖ ≤ midpointThirdOrderConst T ψ * h ^ 3 := by
  set a : ℝ := (k : ℝ) * h
  set b : ℝ := a + h
  have hab : a ≤ b := by dsimp only [b]; linarith
  obtain ⟨haT, hbT_mem, hab_sub⟩ := step_interval_mem_Icc hh hk
  have hsub_uIcc : [[a, b]] ⊆ Set.Icc 0 T := by rwa [uIcc_of_le hab]
  let ψ₃ := iteratedDerivWithin 3 ψ (Set.Icc 0 T)
  let S₃ : ℝ := sSup ((fun t ↦ ‖ψ₃ t‖) '' Set.Icc 0 T)
  have hbdd := bddAbove_image_norm_iteratedDerivWithin hT hψ
  have hM : ∀ s ∈ Set.Icc a b, ‖ψ₃ s‖ ≤ S₃ := fun s hs ↦ le_csSup hbdd ⟨s, hab_sub hs, rfl⟩
  have hψ₃_cont : ContinuousOn ψ₃ (Set.Icc a b) := by
    simpa only [uIcc_of_le hab] using
      continuousOn_iteratedDerivWithin_uIcc hT le_rfl hψ hsub_uIcc
  have hg_cont : ContinuousOn (fun s : ℝ ↦ (s - a) * (s - b) / 2) (Set.Icc a b) :=
    (((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).div_const 2).continuousOn
  have hle := norm_integral_smul_le_sSup hab hg_cont hψ₃_cont hM
  have habs : ∫ s in a..b, |(s - a) * (s - b) / 2| = ∫ s in a..b, (s - a) * (b - s) / 2 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab, Set.mem_Icc] at hs
    have hnonpos : (s - a) * (s - b) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1) (sub_nonpos.mpr hs.2))
        zero_le_two
    rw [abs_of_nonpos hnonpos]
    ring
  rw [habs, intervalIntegral_midpoint_kernel] at hle
  have hba : (b - a) ^ 3 / 12 = h ^ 3 / 12 := by dsimp only [b]; ring
  rw [hba] at hle
  calc ‖zetaLocalError f ψ (1 / 2) h a‖
      = ‖∫ s in a..b, ((s - a) * (s - b) / 2) • ψ₃ s‖ := by
          rw [zetaLocalError_midpoint_eq_integral hT hψ hf haT hbT_mem]
    _ ≤ h ^ 3 / 12 * S₃ := hle
    _ = midpointThirdOrderConst T ψ * h ^ 3 := by
        rw [midpointThirdOrderConst_def]
        change _ = (1 / 12) * S₃ * h ^ 3
        ring

/-- Global `ContDiff ℝ 2` version of `norm_zetaLocalError_le_firstOrder` expressed directly via
`iteratedDeriv 2` on `[0, T]`. -/
theorem norm_zetaLocalError_le_firstOrder_of_contDiff {f : ℝ → E → E} {ψ : ℝ → E} {ζ T h : ℝ}
    {k : ℕ} (hT : 0 < T) (hh : 0 < h) (hψ : ContDiff ℝ 2 ψ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖zetaLocalError f ψ ζ h (k * h)‖ ≤
      ((|1 / 2 - ζ| + 1 / 4) * sSup ((fun t ↦ ‖iteratedDeriv 2 ψ t‖) '' Set.Icc 0 T)) *
        h ^ 2 := by
  rw [← firstOrderTimeConst_eq_of_contDiff hT hψ]
  exact norm_zetaLocalError_le_firstOrder hT hh hψ.contDiffOn hf hk

/-- Global `ContDiff ℝ 3` version of `norm_zetaLocalError_midpoint_le_thirdOrder` expressed
directly via `iteratedDeriv 3` on `[0, T]`. -/
theorem norm_zetaLocalError_midpoint_le_thirdOrder_of_contDiff {f : ℝ → E → E} {ψ : ℝ → E}
    {T h : ℝ} {k : ℕ} (hT : 0 < T) (hh : 0 < h) (hψ : ContDiff ℝ 3 ψ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖zetaLocalError f ψ (1 / 2) h (k * h)‖ ≤
      ((1 / 12) * sSup ((fun t ↦ ‖iteratedDeriv 3 ψ t‖) '' Set.Icc 0 T)) * h ^ 3 := by
  rw [← midpointThirdOrderConst_eq_of_contDiff hT hψ]
  exact norm_zetaLocalError_midpoint_le_thirdOrder hT hh hψ.contDiffOn hf hk

end LocalErrorProofs

section PeanoSignCounterexample

private lemma trapezoidal_peano_sign_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E} (hv : v ≠ 0) :
    ∃ (f : ℝ → E → E) (ψ : ℝ → E),
      ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 1) t) ∧
      (let ℓ : ℝ → E := fun t ↦ deriv ψ 0 + ((t - 0) / 1) • (deriv ψ 1 - deriv ψ 0)
       let I₁ : E := ∫ t in (0 : ℝ)..1, (deriv ψ t - ℓ t)
       let I₁_plus : E := ∫ t in (0 : ℝ)..1, (t - 1 / 2) • iteratedDeriv 2 ψ t
       I₁ = -I₁_plus ∧ I₁ ≠ I₁_plus ∧
       ∀ ζ : ℝ, zetaLocalError f ψ ζ 1 0 =
         I₁ - (1 * (1 / 2 - ζ)) • ∫ t in (0 : ℝ)..1, iteratedDeriv 2 ψ t) := by
  let ψ : ℝ → E := fun t ↦ (t ^ 3 / 3 : ℝ) • v
  let f : ℝ → E → E := fun t _ ↦ (t ^ 2 : ℝ) • v
  have hψ_cd : ContDiff ℝ 3 ψ :=
    (((contDiff_id.pow 3).div_const 3).smul contDiff_const)
  have hψ_deriv_at : ∀ t : ℝ, HasDerivAt ψ ((t ^ 2 : ℝ) • v) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    exact hpoly.smul_const v
  have hderiv1 : deriv ψ = fun t : ℝ ↦ (t ^ 2 : ℝ) • v :=
    funext fun t ↦ (hψ_deriv_at t).deriv
  have hψ₂_at : ∀ t : ℝ, HasDerivAt (deriv ψ) ((2 * t : ℝ) • v) t := fun t ↦ by
    rw [hderiv1]
    have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hpoly.smul_const v
  have hderiv2 : iteratedDeriv 2 ψ = fun t : ℝ ↦ (2 * t : ℝ) • v := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hψ₂_at t).deriv
  have hI1 : (∫ t in (0 : ℝ)..1, (deriv ψ t -
        (deriv ψ 0 + ((t - 0) / 1) • (deriv ψ 1 - deriv ψ 0)))) =
      (-1 / 6 : ℝ) • v := by
    simp_rw [hderiv1]
    have hsimp : (fun t : ℝ ↦ (t ^ 2 : ℝ) • v -
        ((0 ^ 2 : ℝ) • v + ((t - 0) / 1) • ((1 ^ 2 : ℝ) • v - (0 ^ 2 : ℝ) • v))) =
        fun t : ℝ ↦ (t ^ 2 - t) • v := by
      ext t; simp [sub_smul]
    rw [hsimp, intervalIntegral.integral_smul_const]
    have hint : (∫ t in (0 : ℝ)..1, (t ^ 2 - t)) = (-1 / 6 : ℝ) := by
      have hi1 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
      have hi2 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by rw [integral_id]; norm_num
      rw [intervalIntegral.integral_sub
        (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ t)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), hi1, hi2]
      norm_num
    rw [hint]
  have hI1_plus : (∫ t in (0 : ℝ)..1, (t - 1 / 2) • iteratedDeriv 2 ψ t) =
      (1 / 6 : ℝ) • v := by
    simp_rw [hderiv2, smul_smul]
    rw [intervalIntegral.integral_smul_const]
    have hint : (∫ t in (0 : ℝ)..1, (t - 1 / 2) * (2 * t)) = (1 / 6 : ℝ) := by
      have hfun : (fun t : ℝ ↦ (t - 1 / 2) * (2 * t)) = fun t : ℝ ↦ 2 * t ^ 2 - t := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_sub
        (f := fun t : ℝ ↦ 2 * t ^ 2) (g := fun t : ℝ ↦ t)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), intervalIntegral.integral_const_mul]
      have hi1 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
      have hi2 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by rw [integral_id]; norm_num
      rw [hi1, hi2]
      norm_num
    rw [hint]
  refine ⟨f, ψ, hψ_cd, fun t _ ↦ (hψ_deriv_at t).hasDerivWithinAt, ?_⟩
  dsimp only
  refine ⟨?_, ?_, fun ζ ↦ ?_⟩
  · rw [hI1, hI1_plus, ← neg_smul]
    norm_num
  · intro heq
    rw [hI1, hI1_plus, ← sub_eq_zero, ← sub_smul] at heq
    exact smul_ne_zero (by norm_num : (-1 / 6 - 1 / 6 : ℝ) ≠ 0) hv heq
  · have heq := zetaLocalError_eq_integral (f := f) (ψ := ψ) (ζ := ζ) (T := 1) (h := 1) (t := 0)
      zero_lt_one (hψ_cd.of_le (by norm_num)).contDiffOn
      (fun s _ ↦ (hψ_deriv_at s).hasDerivWithinAt) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    simp only [zero_add] at heq
    have hiter2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        iteratedDerivWithin 2 ψ (Set.Icc 0 1) s = iteratedDeriv 2 ψ s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hψ_cd.of_le (by norm_num)).contDiffAt hs
    have hi_mid : (∫ s in (0 : ℝ)..1,
          (s - 1 / 2) • iteratedDerivWithin 2 ψ (Set.Icc 0 1) s) =
        ∫ s in (0 : ℝ)..1, (s - 1 / 2) • iteratedDeriv 2 ψ s :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [hiter2 s hs]
    have hi_full : (∫ s in (0 : ℝ)..1, iteratedDerivWithin 2 ψ (Set.Icc 0 1) s) =
        ∫ s in (0 : ℝ)..1, iteratedDeriv 2 ψ s :=
      intervalIntegral.integral_congr fun s hs ↦ hiter2 s hs
    rw [hi_mid, hi_full, hI1_plus] at heq
    rw [heq, hI1, ← neg_smul]
    congr 2
    ring

/-- Concrete counterexample in any nontrivial real Banach space `E` demonstrating that the sign of
the Peano trapezoidal error integral in Appendix A is negative:
`I₁ = ∫ t in 0..1, (ψ'(t) - ℓ(t)) = -∫ t in 0..1, (t - 1/2) • ψ''(t) ≠ +∫ t in 0..1, ...`. -/
theorem exists_trapezoidal_peano_sign_counterexample
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (f : ℝ → E → E) (ψ : ℝ → E),
      ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 1) t) ∧
      (let ℓ : ℝ → E := fun t ↦ deriv ψ 0 + ((t - 0) / 1) • (deriv ψ 1 - deriv ψ 0)
       let I₁ : E := ∫ t in (0 : ℝ)..1, (deriv ψ t - ℓ t)
       let I₁_plus : E := ∫ t in (0 : ℝ)..1, (t - 1 / 2) • iteratedDeriv 2 ψ t
       I₁ = -I₁_plus ∧ I₁ ≠ I₁_plus ∧
       ∀ ζ : ℝ, zetaLocalError f ψ ζ 1 0 =
         I₁ - (1 * (1 / 2 - ζ)) • ∫ t in (0 : ℝ)..1, iteratedDeriv 2 ψ t) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact trapezoidal_peano_sign_of_ne_zero hv

private lemma memLp_gaussian_localError :
    MemLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hfn : (fun x : ℝ ↦ ‖Complex.exp (-((x : ℂ) ^ 2))‖ ^ 2) =
      fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := by
    ext x
    have hre : (-((x : ℂ) ^ 2)).re = -(x ^ 2) := by
      rw [show -((x : ℂ) ^ 2) = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.norm_exp, hre, ← Real.exp_nat_mul, show (2 : ℕ) * -(x ^ 2) = -2 * x ^ 2 by ring]
  rw [hfn]
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)

private lemma lpGaussian_localError_ne_zero :
    memLp_gaussian_localError.toLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) ≠ 0 := by
  intro hzero
  have hae : (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
    memLp_gaussian_localError.coeFn_toLp.symm.trans
      (by rw [hzero]; exact Lp.coeFn_zero ℂ 2 volume)
  have huniv : {x : ℝ | Complex.exp (-((x : ℂ) ^ 2)) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Complex.exp_ne_zero _
  have hnull := ae_iff.mp hae
  rw [huniv, Real.volume_univ] at hnull
  exact ENNReal.top_ne_zero hnull

/-- Explicit Gaussian-carrier counterexample on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)`
demonstrating the minus sign in the Appendix A trapezoidal remainder `I₁` using `ψ(t) = (t ^ 3 /
3 : ℝ) • g₀` where `g₀(x) = exp (-x ^ 2)`. -/
theorem exists_lp_trapezoidal_peano_sign_counterexample :
    ∃ (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)),
      ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 1) t) ∧
      (let ℓ : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
          fun t ↦ deriv ψ 0 + ((t - 0) / 1) • (deriv ψ 1 - deriv ψ 0)
       let I₁ : Lp ℂ 2 (volume : Measure ℝ) := ∫ t in (0 : ℝ)..1, (deriv ψ t - ℓ t)
       let I₁_plus : Lp ℂ 2 (volume : Measure ℝ) :=
          ∫ t in (0 : ℝ)..1, (t - 1 / 2) • iteratedDeriv 2 ψ t
       I₁ = -I₁_plus ∧ I₁ ≠ I₁_plus ∧
       ∀ ζ : ℝ, zetaLocalError f ψ ζ 1 0 =
         I₁ - (1 * (1 / 2 - ζ)) • ∫ t in (0 : ℝ)..1, iteratedDeriv 2 ψ t) :=
  trapezoidal_peano_sign_of_ne_zero lpGaussian_localError_ne_zero

end PeanoSignCounterexample

end Papers.arxiv_2607_15086
