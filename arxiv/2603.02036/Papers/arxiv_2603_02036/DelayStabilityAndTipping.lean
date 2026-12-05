module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Joan
   Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés, "Lag-Induced Critical Transitions
   to Extinction in Replicating Systems", arXiv:2603.02036 (v1),
   https://arxiv.org/abs/2603.02036v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02036.Models
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lag-Dependent Spectral Stability and Lag-Induced Extinction (`τ`-Tipping)

Analytical formalization of Appendices 3–4 and the lag-induced extinction mechanism (`τ`-tipping)
for the minimal replicator–polymerase delay differential equation (DDE) system `\eqref{eq:simpler}`
in Turner, Crespo, Gimeno, Fontich, Elena, and Sardanyés (`arXiv:2603.02036v1`), proved under
standard Lean axioms:

1. **Linearized DDE characteristic determinant (`\eqref{eq:char}`, Appendix 3)**:
   `det_minimalLinear_eq_charFun`, `minimalCharFun_simplifies_at_eq`.
2. **Implicit delay derivative `dλ / dτ` (Appendix 3)**:
   `hasDerivAt_minimalCharFun_along`, `implicit_deriv_minimalCharFun`.
3. **Universal lag-dependent spectral stability for all `τ ≥ 0` (Appendix 4)**:
   `minimalOrigin_char_roots_all_lags`, `minimalEqMinus_exists_pos_root_all_lags`,
   `minimalEqMinus_pos_root_deriv_neg`, `minimalEqPlus_all_roots_re_neg_all_lags`.
4. **Analytical lag-induced extinction (`τ`-tipping) for DDE trajectories**:
   `minimalDDE_method_of_steps_on_initial_delay`, `minimalDDE_subthreshold_exponential_extinction`,
   `minimal_tau_tipping_extinction`.

## Source correspondence

- `Sardanyes_et_al_PRE.tex`:
  - Main text (`\eqref{eq:simpler}`, lines 182–215): `minimalDDE_method_of_steps_on_initial_delay`,
    `minimalDDE_subthreshold_exponential_extinction`, `minimal_tau_tipping_extinction`.
  - Appendix 3 (`\eqref{eq:char}`, lines 247–266): `det_minimalLinear_eq_charFun`,
    `minimalCharFun_simplifies_at_eq`, `hasDerivAt_minimalCharFun_along`,
    `implicit_deriv_minimalCharFun`.
  - Appendix 4 (lines 270–272): `minimalOrigin_char_roots_all_lags`,
    `minimalEqMinus_exists_pos_root_all_lags`, `minimalEqMinus_pos_root_deriv_neg`,
    `minimalEqPlus_all_roots_re_neg_all_lags`.
-/

namespace Papers.arxiv_2603_02036

public section

open Filter Set Topology

/-! ### 1. Linearized DDE Characteristic Determinant (Appendix 3) -/

/-- The characteristic determinant `det(λ I - A₀ - e^{-λ τ} A₁)` of the linearized minimal DDE
around `(x*, y*)` equals `minimalCharFun ε xStar yStar lam τ` (`\eqref{eq:char}`). -/
theorem det_minimalLinear_eq_charFun (ε xStar yStar : ℝ) (lam τ : ℂ) :
    Matrix.det
        (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - minimalLinearA0 ε xStar yStar -
          Complex.exp (-lam * τ) • minimalLinearA1 xStar) =
      minimalCharFun ε xStar yStar lam τ := by
  rw [Matrix.det_fin_two, minimalLinearA0_def, minimalLinearA1_def, minimalCharFun_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Fin.isValue,
    Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, sub_zero]
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  push_cast; ring

/-- At any nontrivial equilibrium `(x*, y*)` (`x* ≠ 0`, `0 < ε`), the steady-state relations give
`y* = x* / (x* + ε)`, `y*(1 - x*) = ε`, `a = y*(1 - 2x*) - ε = -x* y*`, and
`K = x*(1 - x*)(1 - y*) = ε x*(1 - x*) / (x* + ε)` (Appendix 3, lines 262–263). -/
theorem minimalCharFun_simplifies_at_eq {ε xStar yStar : ℝ}
    (hx : xStar ≠ 0) (hε : 0 < ε) (heq : IsMinimalEquilibrium ε xStar yStar) :
    yStar = xStar / (xStar + ε) ∧
      yStar * (1 - xStar) = ε ∧
      yStar * (1 - 2 * xStar) - ε = -xStar * yStar ∧
      xStar * (1 - xStar) * (1 - yStar) = ε * xStar * (1 - xStar) / (xStar + ε) := by
  rw [isMinimalEquilibrium_iff] at heq
  rcases heq with ⟨heq1, heq2⟩
  have hy1 : yStar * (1 - xStar) = ε := by
    rcases mul_eq_zero.mp (show xStar * (yStar * (1 - xStar) - ε) = 0 by linarith) with h0 | h0
    · exact absurd h0 hx
    · linarith
  have hy_pos : 0 < yStar := by
    by_contra hy_le; push Not at hy_le
    rcases eq_or_lt_of_le hy_le with rfl | hy_neg
    · simp at hy1; linarith
    · have : 1 - xStar < 0 := by
        by_contra h1x_nn; push Not at h1x_nn
        linarith [mul_nonpos_of_nonpos_of_nonneg hy_le h1x_nn]
      nlinarith
  have hx_pos : 0 < xStar := by
    by_contra hx_le; push Not at hx_le
    have hx_neg : xStar < 0 := lt_of_le_of_ne hx_le hx
    have : yStar < 1 := by
      have : 0 < ε * yStar := mul_pos hε hy_pos
      nlinarith
    nlinarith
  have hden_ne : xStar + ε ≠ 0 := by linarith
  have hy_eq : yStar = xStar / (xStar + ε) := by rw [eq_div_iff hden_ne]; linarith
  have h1y : 1 - yStar = ε / (xStar + ε) := by rw [hy_eq]; field_simp [hden_ne]; ring
  exact ⟨hy_eq, hy1, by linarith, by rw [h1y]; ring⟩

/-! ### 2. Implicit Delay Derivative `dλ / dτ` (Appendix 3) -/

/-- Chain-rule derivative of `s ↦ minimalCharFun ε xStar yStar (lam s) s` along a differentiable
complex eigenvalue curve `lam : ℂ → ℂ` at `τ` (Appendix 3, lines 264–265). -/
theorem hasDerivAt_minimalCharFun_along (ε xStar yStar : ℝ) {lam : ℂ → ℂ} {lam' τ : ℂ}
    (hlam : HasDerivAt lam lam' τ) :
    let a : ℂ := ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
    let d : ℂ := ((-(xStar + ε) : ℝ) : ℂ)
    let K : ℂ := ((xStar * (1 - xStar) * (1 - yStar) : ℝ) : ℂ)
    HasDerivAt (fun s ↦ minimalCharFun ε xStar yStar (lam s) s)
      ((2 * lam τ - (a + d) + K * τ * Complex.exp (-lam τ * τ)) * lam' +
        K * lam τ * Complex.exp (-lam τ * τ)) τ := by
  intro a d K
  have htot := ((hlam.sub_const a).mul (hlam.sub_const d)).sub
    (((hlam.neg.mul (hasDerivAt_id τ)).cexp).const_mul K)
  have hfun : (fun s ↦ minimalCharFun ε xStar yStar (lam s) s) =
      fun s ↦ (lam s - a) * (lam s - d) - K * Complex.exp (-lam s * s) := by
    ext s; rw [minimalCharFun_def]
  have hval : (2 * lam τ - (a + d) + K * τ * Complex.exp (-lam τ * τ)) * lam' +
      K * lam τ * Complex.exp (-lam τ * τ) =
      (lam' * (lam τ - d) + (lam τ - a) * lam') -
        K * (Complex.exp (-lam τ * τ) * ((-lam') * τ + (-lam τ) * 1)) := by ring
  rw [hfun, hval]; exact htot

/-- Implicit delay derivative `dλ / dτ` along a branch of characteristic roots satisfying
`F(λ(s), s) = 0` (Appendix 3, lines 264–265). -/
theorem implicit_deriv_minimalCharFun (ε xStar yStar : ℝ) {lam : ℂ → ℂ} {lam' τ : ℂ}
    (hroot : ∀ s, minimalCharFun ε xStar yStar (lam s) s = 0)
    (hlam : HasDerivAt lam lam' τ)
    (hden :
      let a : ℂ := ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
      let d : ℂ := ((-(xStar + ε) : ℝ) : ℂ)
      let K : ℂ := ((xStar * (1 - xStar) * (1 - yStar) : ℝ) : ℂ)
      2 * lam τ - (a + d) + K * τ * Complex.exp (-lam τ * τ) ≠ 0) :
    let a : ℂ := ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
    let d : ℂ := ((-(xStar + ε) : ℝ) : ℂ)
    let K : ℂ := ((xStar * (1 - xStar) * (1 - yStar) : ℝ) : ℂ)
    lam' =
      -(K * lam τ * Complex.exp (-lam τ * τ)) /
        (2 * lam τ - (a + d) + K * τ * Complex.exp (-lam τ * τ)) := by
  intro a d K
  have hconst : HasDerivAt (fun s ↦ minimalCharFun ε xStar yStar (lam s) s) 0 τ :=
    (hasDerivAt_const τ (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hroot)
  have heq := (hasDerivAt_minimalCharFun_along ε xStar yStar hlam).unique hconst
  have hden' : 2 * lam τ - (a + d) + K * τ * Complex.exp (-lam τ * τ) ≠ 0 := hden
  rw [eq_div_iff hden', mul_comm]
  linear_combination heq

/-! ### 3. Universal Lag-Dependent Spectral Stability for All `τ ≥ 0` (Appendix 4) -/

/-- At the extinction equilibrium `P₀ = (0, 0)`, the characteristic equation `F(λ, τ) = 0` reduces
to `(λ + ε)² = 0` for all `τ`, so the unique root is `λ = -ε` with `Re(λ) = -ε < 0`. -/
theorem minimalOrigin_char_roots_all_lags {ε : ℝ} (_hε : 0 < ε) (lam τ : ℂ) :
    minimalCharFun ε 0 0 lam τ = 0 ↔ lam = -ε := by
  rw [minimalCharFun_def]
  simp only [mul_zero, zero_mul, zero_add, zero_sub, sub_zero, Complex.ofReal_zero,
    Complex.ofReal_neg, sub_neg_eq_add]
  exact ⟨fun h ↦ by rcases mul_eq_zero.mp h with h1 | h1 <;> exact eq_neg_of_add_eq_zero_left h1,
    by rintro rfl; simp⟩

private lemma minimalDiscriminant_pos_of_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    0 < minimalDiscriminant ε := by
  rw [minimalDiscriminant_def, show 1 - 2 * ε - 3 * ε ^ 2 = (1 - 3 * ε) * (1 + ε) by ring]
  exact mul_pos (by linarith) (by linarith)

private lemma minimalEqMinus_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    let xM := (minimalEqMinus ε).1
    let yM := (minimalEqMinus ε).2
    0 < xM ∧ xM < ε ∧ xM < 1 ∧ 0 < yM ∧ yM < 1 ∧ IsMinimalEquilibrium ε xM yM := by
  have hdisc_pos := minimalDiscriminant_pos_of_lt hε0 hε1
  have hsqrt_sq : Real.sqrt (minimalDiscriminant ε) ^ 2 = 1 - 2 * ε - 3 * ε ^ 2 := by
    rw [Real.sq_sqrt hdisc_pos.le, minimalDiscriminant_def]
  have hsqrt_lt : Real.sqrt (minimalDiscriminant ε) < 1 - ε := by
    rw [Real.sqrt_lt' (by linarith), minimalDiscriminant_def]; nlinarith
  have hsqrt_gt : 1 - 3 * ε < Real.sqrt (minimalDiscriminant ε) := by
    rw [Real.lt_sqrt (by linarith), minimalDiscriminant_def]; nlinarith
  rw [minimalEqMinus_def]; dsimp only
  set xM := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
  have hxM_pos : 0 < xM := by change 0 < ((1 - ε) - _) / 2; linarith
  have hxM_lt_ε : xM < ε := by change ((1 - ε) - _) / 2 < ε; linarith
  have hden_pos : 0 < xM + ε := by linarith
  have hxM_quad : xM ^ 2 - (1 - ε) * xM + ε ^ 2 = 0 := by
    change (((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2) ^ 2 - _ + _ = 0
    linear_combination (1 / 4 : ℝ) * hsqrt_sq
  have heq : IsMinimalEquilibrium ε xM (xM / (xM + ε)) := by
    rw [isMinimalEquilibrium_iff]
    exact ⟨by field_simp [hden_pos.ne']; linear_combination -xM * hxM_quad,
      by field_simp [hden_pos.ne']; ring⟩
  exact ⟨hxM_pos, hxM_lt_ε, by linarith, div_pos hxM_pos hden_pos,
    (div_lt_one hden_pos).mpr (by linarith), heq⟩

private lemma minimalEqPlus_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    let xP := (minimalEqPlus ε).1
    let yP := (minimalEqPlus ε).2
    ε < xP ∧ xP < 1 ∧ 0 < yP ∧ yP < 1 ∧ IsMinimalEquilibrium ε xP yP := by
  have hdisc_pos := minimalDiscriminant_pos_of_lt hε0 hε1
  have hsqrt_pos : 0 < Real.sqrt (minimalDiscriminant ε) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_sq : Real.sqrt (minimalDiscriminant ε) ^ 2 = 1 - 2 * ε - 3 * ε ^ 2 := by
    rw [Real.sq_sqrt hdisc_pos.le, minimalDiscriminant_def]
  have hsqrt_lt : Real.sqrt (minimalDiscriminant ε) < 1 - ε := by
    rw [Real.sqrt_lt' (by linarith), minimalDiscriminant_def]; nlinarith
  rw [minimalEqPlus_def]; dsimp only
  set xP := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
  have hxP_gt_ε : ε < xP := by change ε < ((1 - ε) + _) / 2; linarith
  have hxP_lt_one : xP < 1 := by change ((1 - ε) + _) / 2 < 1; linarith
  have hden_pos : 0 < xP + ε := by linarith
  have hxP_quad : xP ^ 2 - (1 - ε) * xP + ε ^ 2 = 0 := by
    change (((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2) ^ 2 - _ + _ = 0
    linear_combination (1 / 4 : ℝ) * hsqrt_sq
  have heq : IsMinimalEquilibrium ε xP (xP / (xP + ε)) := by
    rw [isMinimalEquilibrium_iff]
    exact ⟨by field_simp [hden_pos.ne']; linear_combination -xP * hxP_quad,
      by field_simp [hden_pos.ne']; ring⟩
  exact ⟨hxP_gt_ε, hxP_lt_one, div_pos (by linarith) hden_pos,
    (div_lt_one hden_pos).mpr (by linarith), heq⟩

private lemma minimalChar_ad_sub_K_at_eq {ε xStar yStar : ℝ}
    (hx : xStar ≠ 0) (hε : 0 < ε) (heq : IsMinimalEquilibrium ε xStar yStar) :
    (yStar * (1 - 2 * xStar) - ε) * (-(xStar + ε)) - xStar * (1 - xStar) * (1 - yStar) =
      (xStar - ε) * (xStar + ε) := by
  obtain ⟨hy_eq, hy1, ha_eq, hK_eq⟩ := minimalCharFun_simplifies_at_eq hx hε heq
  have hden_ne : xStar + ε ≠ 0 := by
    intro h0; rw [h0, div_zero] at hy_eq; rw [hy_eq, zero_mul] at hy1; linarith
  have hK_sq : ε * xStar * (1 - xStar) / (xStar + ε) = ε ^ 2 := by
    calc
      ε * xStar * (1 - xStar) / (xStar + ε) = ε * ((xStar / (xStar + ε)) * (1 - xStar)) := by ring
      _ = ε * (yStar * (1 - xStar)) := by rw [← hy_eq]
      _ = ε * ε := by rw [hy1]
      _ = ε ^ 2 := by ring
  have had_sq : (-xStar * yStar) * (-(xStar + ε)) = xStar ^ 2 := by
    rw [hy_eq]; field_simp [hden_ne]
  rw [ha_eq, hK_eq, had_sq, hK_sq]; ring

/-- For every `0 < ε < 1 / 3` and every lag `τ ≥ 0`, the saddle equilibrium `P₋` admits a strictly
positive real characteristic root `s > 0` (`minimalCharFun ε x₋ y₋ s τ = 0`), proving that `P₋`
remains spectrally unstable for all delays `τ ≥ 0` (Appendix 4). -/
theorem minimalEqMinus_exists_pos_root_all_lags {ε τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hτ : 0 ≤ τ) :
    ∃ s : ℝ, 0 < s ∧
      minimalCharFun ε (minimalEqMinus ε).1 (minimalEqMinus ε).2 (s : ℂ) (τ : ℂ) = 0 := by
  obtain ⟨hxM_pos, hxM_lt_ε, hxM_lt_one, hyM_pos, hyM_lt_one, heq⟩ :=
    minimalEqMinus_bounds hε0 hε1
  set xM := (minimalEqMinus ε).1; set yM := (minimalEqMinus ε).2
  obtain ⟨_, _, ha_eq, _⟩ := minimalCharFun_simplifies_at_eq hxM_pos.ne' hε0 heq
  set a := yM * (1 - 2 * xM) - ε; set d := -(xM + ε); set K := xM * (1 - xM) * (1 - yM)
  have ha_neg : a < 0 := by have : a = -xM * yM := ha_eq; nlinarith
  have hd_neg : d < 0 := by change -(xM + ε) < 0; linarith
  have hK_pos : 0 < K := mul_pos (mul_pos hxM_pos (by linarith)) (by linarith)
  have had_sub_K : a * d - K < 0 := by
    have hform : a * d - K = (xM - ε) * (xM + ε) := minimalChar_ad_sub_K_at_eq hxM_pos.ne' hε0 heq
    rw [hform]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  set f : ℝ → ℝ := fun s ↦ (s - a) * (s - d) - K * Real.exp (-s * τ)
  have hf0 : f 0 < 0 := by
    simp only [f, zero_sub, neg_zero, zero_mul, Real.exp_zero, mul_one]; linarith
  set R : ℝ := K + 1
  have h1R : 1 < R := by change 1 < K + 1; linarith
  have hfR : 0 ≤ f R := by
    simp only [f]
    have hexp_le : Real.exp (-R * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ)
    have hKexp_le : K * Real.exp (-R * τ) ≤ K := mul_le_of_le_one_right hK_pos.le hexp_le
    nlinarith
  have hf_cont : Continuous f :=
    ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))
  obtain ⟨s, hs_mem, hfs⟩ :=
    intermediate_value_Icc (by positivity : 0 ≤ R) hf_cont.continuousOn ⟨hf0.le, hfR⟩
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hlt; · linarith
    exact hlt
  refine ⟨s, hs_pos, ?_⟩
  rw [minimalCharFun_def]
  have hcast :
      ((s : ℂ) - ((yM * (1 - 2 * xM) - ε : ℝ) : ℂ)) *
          ((s : ℂ) - ((-(xM + ε) : ℝ) : ℂ)) -
        ((xM * (1 - xM) * (1 - yM) : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * (τ : ℂ)) =
      ((f s : ℝ) : ℂ) := by
    simp only [f, a, d, K]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    push_cast; ring
  rw [hcast, hfs, Complex.ofReal_zero]

/-- At any positive real characteristic root `s > 0` around the saddle `P₋`, the real eigenvalue
sensitivity `dλ / dτ = -(K s e^{-s τ}) / (2s - (a + d) + K τ e^{-s τ})` is strictly negative for
all `τ ≥ 0`, meaning the unstable real eigenvalue weakens monotonically as `τ` increases while
remaining strictly positive (Appendix 4). -/
theorem minimalEqMinus_pos_root_deriv_neg {ε τ s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hτ : 0 ≤ τ) (hs : 0 < s) :
    let xStar := (minimalEqMinus ε).1
    let yStar := (minimalEqMinus ε).2
    let a := yStar * (1 - 2 * xStar) - ε
    let d := -(xStar + ε)
    let K := xStar * (1 - xStar) * (1 - yStar);
    -(K * s * Real.exp (-s * τ)) / (2 * s - (a + d) + K * τ * Real.exp (-s * τ)) < 0 := by
  intro xStar yStar a d K
  obtain ⟨hxM_pos, _, hxM_lt_one, hyM_pos, hyM_lt_one, heq⟩ := minimalEqMinus_bounds hε0 hε1
  obtain ⟨_, _, ha_eq, _⟩ := minimalCharFun_simplifies_at_eq hxM_pos.ne' hε0 heq
  have ha_neg : a < 0 := by have : a = -xStar * yStar := ha_eq; nlinarith
  have hd_neg : d < 0 := by change -(xStar + ε) < 0; linarith
  have hK_pos : 0 < K := mul_pos (mul_pos hxM_pos (by linarith)) (by linarith)
  have hexp_pos : 0 < Real.exp (-s * τ) := Real.exp_pos _
  have hKτ_nn : 0 ≤ K * τ * Real.exp (-s * τ) := mul_nonneg (mul_nonneg hK_pos.le hτ) hexp_pos.le
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hK_pos hs) hexp_pos)) (by linarith)

/-- For every `0 < ε < 1 / 3` and every lag `τ ≥ 0`, every complex characteristic root `λ ∈ ℂ` at
the persistence equilibrium `P₊` satisfies `Re(λ) < 0`: `P₊` undergoes no delay-induced local
bifurcation and remains spectrally stable across the entire delay range `τ ≥ 0` (Appendix 4). -/
theorem minimalEqPlus_all_roots_re_neg_all_lags {ε τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hτ : 0 ≤ τ) (lam : ℂ)
    (hroot : minimalCharFun ε (minimalEqPlus ε).1 (minimalEqPlus ε).2 lam (τ : ℂ) = 0) :
    lam.re < 0 := by
  by_contra hre_nonneg; push Not at hre_nonneg
  obtain ⟨hxP_gt_ε, hxP_lt_one, hyP_pos, hyP_lt_one, heq⟩ := minimalEqPlus_bounds hε0 hε1
  set xP := (minimalEqPlus ε).1; set yP := (minimalEqPlus ε).2
  have hxP_pos : 0 < xP := by linarith
  obtain ⟨_, _, ha_eq, _⟩ := minimalCharFun_simplifies_at_eq hxP_pos.ne' hε0 heq
  set a := yP * (1 - 2 * xP) - ε; set d := -(xP + ε); set K := xP * (1 - xP) * (1 - yP)
  have ha_neg : a < 0 := by have : a = -xP * yP := ha_eq; nlinarith
  have hd_neg : d < 0 := by change -(xP + ε) < 0; linarith
  have hK_pos : 0 < K := mul_pos (mul_pos hxP_pos (by linarith)) (by linarith)
  have had_gt_K : K < a * d := by
    have hform : a * d - K = (xP - ε) * (xP + ε) := minimalChar_ad_sub_K_at_eq hxP_pos.ne' hε0 heq
    have : 0 < a * d - K := by rw [hform]; exact mul_pos (by linarith) (by linarith)
    linarith
  rw [minimalCharFun_def] at hroot
  have hnorm_eq :
      ‖(lam - (a : ℂ)) * (lam - (d : ℂ))‖ = ‖(K : ℂ) * Complex.exp (-lam * (τ : ℂ))‖ :=
    congrArg Norm.norm (sub_eq_zero.mp hroot)
  have hnorm_a : -a ≤ ‖lam - (a : ℂ)‖ := by
    have : (lam - (a : ℂ)).re = lam.re - a := by simp
    linarith [Complex.re_le_norm (lam - (a : ℂ))]
  have hnorm_d : -d ≤ ‖lam - (d : ℂ)‖ := by
    have : (lam - (d : ℂ)).re = lam.re - d := by simp
    linarith [Complex.re_le_norm (lam - (d : ℂ))]
  have hlhs_ge : a * d ≤ ‖(lam - (a : ℂ)) * (lam - (d : ℂ))‖ := by
    rw [norm_mul]; linarith [mul_le_mul hnorm_a hnorm_d (by linarith) (norm_nonneg _)]
  have hrhs_le : ‖(K : ℂ) * Complex.exp (-lam * (τ : ℂ))‖ ≤ K := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_pos.le, Complex.norm_exp,
      show (-lam * (τ : ℂ)).re = -lam.re * τ by simp]
    exact mul_le_of_le_one_right hK_pos.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ))
  linarith

/-! ### 4. Analytical Lag-Induced Extinction (`τ`-Tipping) for DDE Trajectories -/

private lemma eq_const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Icc a b) :
    f t = f a := by
  have hcont : ContinuousOn f (Icc a b) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun s hs ↦
    (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun s hs ↦ by
    rw [(hf s (interior_subset hs)).deriv]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun s hs ↦ by
    rw [(hf s (interior_subset hs)).deriv]
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ht ht.1) (hmono ⟨le_rfl, hab⟩ ht ht.1)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'_nonpos : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hf s (Ioo_subset_Icc_self hs)).deriv]
  exact hf'_nonpos s hs

private lemma tendsto_const_mul_exp_neg_sub_atTop (C r t₀ : ℝ) (hr : 0 < r) :
    Tendsto (fun t ↦ C * Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t ↦ r * (t - t₀)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hr
  have hmul := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
  simp only [mul_zero] at hmul
  exact hmul.congr fun t ↦ by simp only [Function.comp_apply]; congr 2; ring

/-- **Method of steps on the initial lag interval `[0, τ]`**: when the initial polymerase history
vanishes (`y(ξ) = 0` for `ξ ∈ [-τ, 0]`), any non-negative solution `(x, y)` of the minimal DDE
satisfies `x(t) = x(0) e^{-ε t}` and `y(t) ≤ x(0) t e^{-ε t}` for all `t ∈ [0, τ]`. -/
theorem minimalDDE_method_of_steps_on_initial_delay {ε τ : ℝ} {x y : ℝ → ℝ}
    (_hε : 0 < ε) (hτ : 0 ≤ τ) (hdde : IsMinimalDDE ε τ x y)
    (_hx0_nonneg : 0 ≤ x 0) (_hx0_le_one : x 0 ≤ 1)
    (hy_hist : ∀ ξ ∈ Icc (-τ) 0, y ξ = 0)
    (hbounds : ∀ t ∈ Icc 0 τ, 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t) :
    ∀ t ∈ Icc 0 τ,
      x t = x 0 * Real.exp (-ε * t) ∧ y t ≤ x 0 * t * Real.exp (-ε * t) := by
  rw [isMinimalDDE_iff] at hdde
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (ε * u)) (ε * Real.exp (ε * s)) s :=
    fun s ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul ε).exp
  set g : ℝ → ℝ := fun s ↦ x s * Real.exp (ε * s)
  have hg_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt g 0 s := by
    intro s hs
    have hxd := (hdde s hs.1).1
    rw [hy_hist (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hxd
    convert hxd.mul (hexp_d s) using 1; ring
  have hx_eq : ∀ s ∈ Icc 0 τ, x s = x 0 * Real.exp (-ε * s) := by
    intro s hs
    have hgs := eq_const_on_Icc_of_hasDerivAt_zero hτ hg_deriv hs
    simp only [g, mul_zero, Real.exp_zero, mul_one] at hgs
    calc
      x s = x s * Real.exp (ε * s) * Real.exp (-ε * s) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ = x 0 * Real.exp (-ε * s) := by rw [hgs]
  set h : ℝ → ℝ := fun s ↦ y s * Real.exp (ε * s) - x 0 * s
  have hh_deriv : ∀ s ∈ Icc 0 τ,
      HasDerivAt h (x s * (1 - y s) * Real.exp (ε * s) - x 0) s := by
    intro s hs
    have h1 := ((hdde s hs.1).2.mul (hexp_d s)).sub ((hasDerivAt_id s).const_mul (x 0))
    have hval : x s * (1 - y s) * Real.exp (ε * s) - x 0 =
        (x s * (1 - y s) - ε * y s) * Real.exp (ε * s) + y s * (ε * Real.exp (ε * s)) -
          x 0 * 1 := by ring
    rw [show h = fun u ↦ y u * Real.exp (ε * u) - x 0 * u from rfl, hval]; exact h1
  have hh_anti : AntitoneOn h (Icc 0 τ) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hh_deriv fun s hs ↦ ?_
    have hs_cc := Ioo_subset_Icc_self hs
    obtain ⟨hxs_nn, _, hys_nn⟩ := hbounds s hs_cc
    have hprod_eq : x s * Real.exp (ε * s) = x 0 := by
      rw [hx_eq s hs_cc, mul_assoc, ← Real.exp_add]; simp
    have hle : x s * (1 - y s) * Real.exp (ε * s) ≤ x s * 1 * Real.exp (ε * s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hxs_nn) (Real.exp_pos _).le
    linarith
  intro t ht
  refine ⟨hx_eq t ht, ?_⟩
  have hht : h t ≤ h 0 := hh_anti ⟨le_rfl, hτ⟩ ht ht.1
  simp only [h, hy_hist 0 ⟨by linarith, le_rfl⟩, zero_mul, mul_zero, sub_zero] at hht
  calc
    y t = y t * Real.exp (ε * t) * Real.exp (-ε * t) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (x 0 * t) * Real.exp (-ε * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma minimalDDE_y_step_bound {ε τ c t₁ t₂ : ℝ} {x y : ℝ → ℝ}
    (hε : 0 < ε) (hdde : IsMinimalDDE ε τ x y) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hx_le : ∀ s ∈ Icc t₁ t₂, x s ≤ c)
    (hbounds : ∀ s ∈ Icc t₁ t₂, 0 ≤ x s ∧ 0 ≤ y s) :
    (y t₂ - c / ε) * Real.exp (ε * (t₂ - t₁)) ≤ y t₁ - c / ε := by
  have hdde_iff := (isMinimalDDE_iff ε τ x y).mp hdde
  have hε0 : ε ≠ 0 := hε.ne'
  set fy : ℝ → ℝ := fun s ↦ (y s - c / ε) * Real.exp (ε * (s - t₁))
  have hfy_deriv : ∀ s ∈ Icc t₁ t₂,
      HasDerivAt fy ((x s * (1 - y s) - c) * Real.exp (ε * (s - t₁))) s := by
    intro s hs
    have hyd := ((hdde_iff s (by change 0 ≤ s; linarith [hs.1])).2).sub_const (c / ε)
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (ε * (u - t₁))) (ε * Real.exp (ε * (s - t₁))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₁).const_mul ε).exp
    have hval : (x s * (1 - y s) - c) * Real.exp (ε * (s - t₁)) =
        (x s * (1 - y s) - ε * y s) * Real.exp (ε * (s - t₁)) +
          (y s - c / ε) * (ε * Real.exp (ε * (s - t₁))) := by field_simp [hε0]; ring
    rw [hval]; exact hyd.mul hexp_d
  have hfy_anti : AntitoneOn fy (Icc t₁ t₂) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hfy_deriv fun s hs ↦ ?_
    have hs_cc := Ioo_subset_Icc_self hs
    obtain ⟨hxs_nn, hys_nn⟩ := hbounds s hs_cc
    have : x s * (1 - y s) ≤ x s * 1 := mul_le_mul_of_nonneg_left (by linarith) hxs_nn
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx_le s hs_cc]) (Real.exp_pos _).le
  simpa [fy] using hfy_anti ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂

private lemma minimalDDE_x_exp_bound {ε τ α t₁ t₂ : ℝ} {x y : ℝ → ℝ}
    (hdde : IsMinimalDDE ε τ x y) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hα : 0 ≤ α)
    (hy_del : ∀ s ∈ Ioo t₁ t₂, y (s - τ) ≤ α)
    (hbounds : ∀ t ≥ t₁, 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t) :
    ∀ t ∈ Icc t₁ t₂, x t ≤ x t₁ * Real.exp ((α - ε) * (t - t₁)) := by
  have hdde_iff := (isMinimalDDE_iff ε τ x y).mp hdde
  set fx : ℝ → ℝ := fun s ↦ x s * Real.exp ((ε - α) * (s - t₁))
  have hfx_deriv : ∀ s ∈ Icc t₁ t₂,
      HasDerivAt fx (x s * (y (s - τ) * (1 - x s) - α) * Real.exp ((ε - α) * (s - t₁))) s := by
    intro s hs
    have hxd := (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).1
    have hexp_d : HasDerivAt (fun u ↦ Real.exp ((ε - α) * (u - t₁)))
        ((ε - α) * Real.exp ((ε - α) * (s - t₁))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₁).const_mul (ε - α)).exp
    have hval : x s * (y (s - τ) * (1 - x s) - α) * Real.exp ((ε - α) * (s - t₁)) =
        (x s * y (s - τ) * (1 - x s) - ε * x s) * Real.exp ((ε - α) * (s - t₁)) +
          x s * ((ε - α) * Real.exp ((ε - α) * (s - t₁))) := by ring
    rw [hval]; exact hxd.mul hexp_d
  have hfx_anti : AntitoneOn fx (Icc t₁ t₂) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hfx_deriv fun s hs ↦ ?_
    obtain ⟨hxs_nn, hxs_le1, _⟩ := hbounds s (Ioo_subset_Icc_self hs).1
    have hprod_le : y (s - τ) * (1 - x s) ≤ α := by
      calc
        y (s - τ) * (1 - x s) ≤ α * (1 - x s) :=
          mul_le_mul_of_nonneg_right (hy_del s hs) (by linarith)
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith) hα
        _ = α := mul_one α
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hxs_nn (by linarith)) (Real.exp_pos _).le
  intro t ht
  have hle : fx t ≤ fx t₁ := hfx_anti ⟨le_rfl, ht₁₂⟩ ht ht.1
  simp only [fx, sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  calc
    x t = x t * Real.exp ((ε - α) * (t - t₁)) * Real.exp ((α - ε) * (t - t₁)) := by
      rw [mul_assoc, ← Real.exp_add, show (ε - α) * (t - t₁) + (α - ε) * (t - t₁) = 0 by ring,
        Real.exp_zero, mul_one]
    _ ≤ x t₁ * Real.exp ((α - ε) * (t - t₁)) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma minimalDDE_interval_box_decay {ε τ xBar yBar t₁ t₂ : ℝ} {x y : ℝ → ℝ}
    (hε : 0 < ε) (hdde : IsMinimalDDE ε τ x y)
    (hyBar_lt : yBar < ε) (hxBar_lt : xBar < ε * yBar)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hx_init : x t₁ ≤ xBar) (hy_init : y t₁ ≤ yBar)
    (hy_del_le : ∀ s ∈ Ioo t₁ t₂, y (s - τ) ≤ yBar)
    (hbounds : ∀ t ≥ t₁, 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t) :
    ∀ t ∈ Icc t₁ t₂,
      x t ≤ x t₁ * Real.exp (-(ε - yBar) * (t - t₁)) ∧ x t ≤ xBar ∧ y t ≤ yBar := by
  have hyBar_nn : 0 ≤ yBar := by have := (hbounds t₁ le_rfl).1; nlinarith
  have hx_dec := minimalDDE_x_exp_bound hdde ht₁ ht₁₂ hyBar_nn hy_del_le hbounds
  have hx_bar : ∀ s ∈ Icc t₁ t₂, x s ≤ xBar := by
    intro s hs
    have hexp_le1 : Real.exp ((yBar - ε) * (s - t₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.1]))
    calc
      x s ≤ x t₁ * Real.exp ((yBar - ε) * (s - t₁)) := hx_dec s hs
      _ ≤ x t₁ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (hbounds t₁ le_rfl).1
      _ ≤ xBar := by linarith
  intro t ht
  have hneg : (yBar - ε) * (t - t₁) = -(ε - yBar) * (t - t₁) := by ring
  refine ⟨by rw [← hneg]; exact hx_dec t ht, hx_bar t ht, ?_⟩
  have hystep := minimalDDE_y_step_bound (c := ε * yBar) hε hdde ht₁ ht.1
    (fun s hs ↦ (hx_bar s ⟨hs.1, hs.2.trans ht.2⟩).trans hxBar_lt.le)
    (fun s hs ↦ ⟨(hbounds s hs.1).1, (hbounds s hs.1).2.2⟩)
  rw [mul_div_cancel_left₀ yBar hε.ne'] at hystep
  by_contra hgt; push Not at hgt
  linarith [mul_pos (by linarith : 0 < y t - yBar) (Real.exp_pos (ε * (t - t₁)))]

/-- **Subthreshold trapping and exponential extinction**: if at some `t₀ ≥ 0` a non-negative
solution `(x, y)` of `IsMinimalDDE ε τ x y` lies in a subthreshold history box
`[0, x̄] × [0, ȳ]` across `[t₀ - τ, t₀]` with `ȳ < ε` and `x̄ < ε ȳ`, then for all `t ≥ t₀`
one has `x(t) ≤ x(t₀) e^{-(ε - ȳ)(t - t₀)}` and `(x(t), y(t)) → (0, 0)` as `t → ∞`. -/
theorem minimalDDE_subthreshold_exponential_extinction {ε τ xBar yBar t₀ : ℝ} {x y : ℝ → ℝ}
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hdde : IsMinimalDDE ε τ x y) (ht₀ : 0 ≤ t₀)
    (_hyBar_nonneg : 0 ≤ yBar) (hyBar_lt : yBar < ε)
    (_hxBar_nonneg : 0 ≤ xBar) (hxBar_lt : xBar < ε * yBar)
    (hbox : ∀ t ∈ Icc (t₀ - τ) t₀, 0 ≤ x t ∧ x t ≤ xBar ∧ 0 ≤ y t ∧ y t ≤ yBar)
    (hbounds : ∀ t ≥ t₀, 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t) :
    (∀ t ≥ t₀, x t ≤ x t₀ * Real.exp (-(ε - yBar) * (t - t₀))) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  have hy_all : ∀ t ≥ t₀ - τ, y t ≤ yBar ∧ (t ≥ t₀ →
      x t ≤ x t₀ * Real.exp (-(ε - yBar) * (t - t₀)) ∧ x t ≤ xBar) := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · intro t ht
      simp only [sub_zero] at ht hbox
      have ht0_mem : t₀ ∈ Icc t₀ t₀ := ⟨le_rfl, le_rfl⟩
      have hdde_iff := (isMinimalDDE_iff ε 0 x y).mp hdde
      have hy_le_zero : ∀ T ≥ t₀, y T ≤ yBar := by
        intro T hT; by_contra hgt_T; push Not at hgt_T
        set S : Set ℝ := {s ∈ Icc t₀ T | yBar < y s}
        have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hgt_T⟩
        have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
        set sStar := sInf S
        have hsStar_ge : t₀ ≤ sStar := le_csInf hS_ne fun s hs ↦ hs.1.1
        have hsStar_le : sStar ≤ T := csInf_le hS_bdd ⟨⟨hT, le_rfl⟩, hgt_T⟩
        have hy_before : ∀ s ∈ Ico t₀ sStar, y s ≤ yBar := fun s hs ↦ by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hsStar_le⟩, hgt⟩) hs.2
        have hyd_star := (hdde_iff sStar (by change 0 ≤ sStar; linarith)).2
        have hysStar_le : y sStar ≤ yBar := by
          by_cases hs0 : t₀ = sStar
          · rw [← hs0]; exact (hbox t₀ ht0_mem).2.2.2
          · by_contra hgt; push Not at hgt
            obtain ⟨δ, hδ_pos, hδ⟩ :=
              Metric.eventually_nhds_iff.mp (hyd_star.continuousAt.eventually (Ioi_mem_nhds hgt))
            set u := max t₀ (sStar - δ / 2)
            have hu_lt : u < sStar := max_lt (lt_of_le_of_ne hsStar_ge hs0) (by linarith)
            have hu_dist : dist u sStar < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]
              linarith [le_max_right t₀ (sStar - δ / 2)]
            exact absurd (hy_before u ⟨le_max_left _ _, hu_lt⟩) (not_le_of_gt (hδ hu_dist))
        have hxsStar_le : x sStar ≤ xBar :=
          (minimalDDE_interval_box_decay hε hdde hyBar_lt hxBar_lt ht₀ hsStar_ge
            (hbox t₀ ht0_mem).2.1 (hbox t₀ ht0_mem).2.2.2
            (fun s hs ↦ by simp only [sub_zero]; exact hy_before s ⟨hs.1.le, hs.2⟩) hbounds
            sStar ⟨hsStar_ge, le_rfl⟩).2.1
        have hexists_right : ∃ δ > 0, ∀ s ∈ Ico sStar (sStar + δ), y s ≤ yBar := by
          rcases lt_or_eq_of_le hysStar_le with hlt_bar | heq_bar
          · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
              (hyd_star.continuousAt.eventually (Iio_mem_nhds hlt_bar))
            refine ⟨δ, hδ_pos, fun s hs ↦ (hδ ?_).le⟩
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
          · have hv_neg : x sStar * (1 - y sStar) - ε * y sStar < 0 := by
              rw [heq_bar]
              linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - yBar ≤ 1)
                (hbounds sStar hsStar_ge).1]
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
              ((hasDerivAt_iff_tendsto_slope_zero.mp hyd_star).eventually (Iio_mem_nhds hv_neg)))
            refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
            by_cases hse : sStar = s
            · rw [← hse, heq_bar]
            · have hd_pos : 0 < s - sStar := sub_pos.mpr (lt_of_le_of_ne hs.1 hse)
              have hdist : dist (s - sStar) 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]; linarith [hs.2]
              have hslope := hδ hdist (ne_of_gt hd_pos)
              simp only [smul_eq_mul, add_sub_cancel] at hslope
              by_contra hgt; push Not at hgt
              linarith [mul_pos (inv_pos.mpr hd_pos) (show 0 < y s - y sStar by linarith [heq_bar])]
        obtain ⟨δ, hδ_pos, hδ_le⟩ := hexists_right
        have hsStar_lt_T : sStar < T :=
          lt_of_le_of_ne hsStar_le fun heq_T ↦ by rw [heq_T] at hysStar_le; linarith
        obtain ⟨s, hs_S, hs_lt⟩ :=
          exists_lt_of_csInf_lt hS_ne (lt_min hsStar_lt_T (by linarith : sStar < sStar + δ / 2))
        exact absurd hs_S.2 (not_lt_of_ge (hδ_le s ⟨csInf_le hS_bdd hs_S,
          hs_lt.trans ((min_le_right _ _).trans_lt (by linarith))⟩))
      obtain ⟨hdec, hxb, hyb⟩ := minimalDDE_interval_box_decay hε hdde hyBar_lt hxBar_lt ht₀ ht
        (hbox t₀ ht0_mem).2.1 (hbox t₀ ht0_mem).2.2.2
        (fun s hs ↦ by simp only [sub_zero]; exact hy_le_zero s hs.1.le) hbounds t ⟨ht, le_rfl⟩
      exact ⟨hyb, fun _ ↦ ⟨hdec, hxb⟩⟩
    · have hstep_ind : ∀ n : ℕ, ∀ t ∈ Icc (t₀ + ((n : ℝ) - 1) * τ) (t₀ + (n : ℝ) * τ),
          y t ≤ yBar ∧ (t ≥ t₀ →
            x t ≤ x t₀ * Real.exp (-(ε - yBar) * (t - t₀)) ∧ x t ≤ xBar) := by
        intro n; induction n with
        | zero =>
          intro t ht
          simp only [Nat.cast_zero, zero_sub, neg_one_mul, zero_mul, add_zero] at ht
          have ht_mem : t ∈ Icc (t₀ - τ) t₀ := ⟨by linarith [ht.1], ht.2⟩
          refine ⟨(hbox t ht_mem).2.2.2, fun ht_ge ↦ ?_⟩
          have ht_eq : t = t₀ := le_antisymm ht.2 ht_ge
          subst ht_eq; simp [(hbox t ht_mem).2.1]
        | succ n ih =>
          set t₁ := t₀ + (n : ℝ) * τ
          have ht₁_ge_t0 : t₀ ≤ t₁ := by linarith [mul_nonneg (Nat.cast_nonneg n) hτ_pos.le]
          have hprev := ih t₁ ⟨by simp only [t₁]; linarith, le_rfl⟩
          have hinv := minimalDDE_interval_box_decay hε hdde hyBar_lt hxBar_lt
            (ht₀.trans ht₁_ge_t0) (by linarith : t₁ ≤ t₁ + τ) (hprev.2 ht₁_ge_t0).2 hprev.1
            (fun s hs ↦ (ih (s - τ)
              ⟨by simp only [t₁] at hs ⊢; linarith [hs.1], by linarith [hs.2]⟩).1)
            (fun s hs ↦ hbounds s (ht₁_ge_t0.trans hs))
          intro t ht
          simp only [Nat.cast_succ, add_sub_cancel_right] at ht
          obtain ⟨hxt_step, hxt_bar, hyt_bar⟩ := hinv t ⟨ht.1, by simp only [t₁]; linarith [ht.2]⟩
          refine ⟨hyt_bar, fun _ ↦ ⟨?_, hxt_bar⟩⟩
          calc
            x t ≤ x t₁ * Real.exp (-(ε - yBar) * (t - t₁)) := hxt_step
            _ ≤ (x t₀ * Real.exp (-(ε - yBar) * (t₁ - t₀))) *
                  Real.exp (-(ε - yBar) * (t - t₁)) :=
                mul_le_mul_of_nonneg_right (hprev.2 ht₁_ge_t0).1 (Real.exp_pos _).le
            _ = x t₀ * Real.exp (-(ε - yBar) * (t - t₀)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      intro t ht
      by_cases ht_le : t ≤ t₀
      · exact hstep_ind 0 t ⟨by simp; linarith, by simp [ht_le]⟩
      · push Not at ht_le
        set k : ℕ := ⌊(t - t₀) / τ⌋₊
        have hk_le : (k : ℝ) * τ ≤ t - t₀ :=
          (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg (by linarith) hτ_pos.le))
        have hk_gt : t - t₀ < ((k : ℝ) + 1) * τ :=
          (div_lt_iff₀ hτ_pos).mp (Nat.lt_floor_add_one ((t - t₀) / τ))
        exact hstep_ind (k + 1) t ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hx_decay_all : ∀ t ≥ t₀, x t ≤ x t₀ * Real.exp (-(ε - yBar) * (t - t₀)) :=
    fun t ht ↦ ((hy_all t (by linarith)).2 ht).1
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_sub_atTop (x t₀) (ε - yBar) t₀ (by linarith)) ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht using (hbounds t ht).1
    · filter_upwards [eventually_ge_atTop t₀] with t ht using hx_decay_all t ht
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη_pos
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hx_tendsto) (ε * (η / 2)) (by positivity)
    set T₂ := max t₀ T₁
    have hT₂_t0 : t₀ ≤ T₂ := le_max_left _ _
    have hy_decay : ∀ t ≥ T₂, y t ≤ η / 2 + y T₂ * Real.exp (-ε * (t - T₂)) := by
      intro t ht
      have hystep := minimalDDE_y_step_bound (c := ε * (η / 2)) hε hdde (ht₀.trans hT₂_t0) ht
        (fun s hs ↦ by
          have hd := hT₁ s ((le_max_right _ _).trans hs.1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbounds s (hT₂_t0.trans hs.1)).1] at hd
          exact hd.le)
        (fun s hs ↦ ⟨(hbounds s (hT₂_t0.trans hs.1)).1, (hbounds s (hT₂_t0.trans hs.1)).2.2⟩)
      rw [mul_div_cancel_left₀ (η / 2) hε.ne'] at hystep
      have hsub : y t - η / 2 ≤ (y T₂ - η / 2) * Real.exp (-ε * (t - T₂)) := by
        calc
          y t - η / 2 = (y t - η / 2) * Real.exp (ε * (t - T₂)) * Real.exp (-ε * (t - T₂)) := by
            rw [mul_assoc, ← Real.exp_add, show ε * (t - T₂) + -ε * (t - T₂) = 0 by ring,
              Real.exp_zero, mul_one]
          _ ≤ (y T₂ - η / 2) * Real.exp (-ε * (t - T₂)) :=
            mul_le_mul_of_nonneg_right hystep (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right (by linarith : y T₂ - η / 2 ≤ y T₂)
        (Real.exp_pos (-ε * (t - T₂))).le]
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp
      (tendsto_const_mul_exp_neg_sub_atTop (y T₂) ε T₂ hε)) (η / 2) (by positivity)
    refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
    have ht_T2 : T₂ ≤ t := (le_max_left _ _).trans ht
    have hd := hT₃ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbounds t (hT₂_t0.trans ht_T2)).2.2]
    linarith [hy_decay t ht_T2, (le_abs_self (y T₂ * Real.exp (-ε * (t - T₂)))).trans_lt hd]
  exact ⟨hx_decay_all, hx_tendsto, hy_tendsto⟩

/-- **Analytical lag-induced extinction (`τ`-tipping)**: for any degradation rate `0 < ε` and any
initial genome density `x₀ ∈ (0, 1)` (even well above `x₊`), there exists a critical maturation lag
`τCrit > 0` such that for all `τ ≥ τCrit`, every non-negative DDE trajectory `(x, y)` of
`\eqref{eq:simpler}` starting from `x(0) = x₀` with zero initial polymerase history
`y|_{[-τ, 0]} = 0` collapses asymptotically to the extinction equilibrium `(0, 0)`. -/
theorem minimal_tau_tipping_extinction {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : x₀ ∈ Ioo 0 1) :
    ∃ τCrit > 0, ∀ τ ≥ τCrit, ∀ x y : ℝ → ℝ,
      IsMinimalDDE ε τ x y → x 0 = x₀ →
      (∀ ξ ∈ Icc (-τ) 0, y ξ = 0) →
      (∀ t ≥ 0, 0 ≤ x t ∧ x t ≤ 1 ∧ 0 ≤ y t) →
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  set yBar : ℝ := ε / 2; set xBar : ℝ := ε ^ 2 / 4
  have hyBar_pos : 0 < yBar := by positivity
  have hyBar_lt : yBar < ε := by simp [yBar]; linarith
  have hxBar_pos : 0 < xBar := by positivity
  have hxBar_lt : xBar < ε * yBar := by simp [xBar, yBar]; nlinarith
  have hexp_lim : Tendsto (fun s ↦ x₀ * Real.exp (-ε * s)) atTop (𝓝 0) := by
    simpa [sub_zero] using tendsto_const_mul_exp_neg_sub_atTop x₀ ε 0 hε
  have hmul_exp_lim : Tendsto (fun s ↦ x₀ * s * Real.exp (-ε * s)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hε)).const_mul (x₀ / ε)
    simp only [mul_zero] at h1
    refine h1.congr fun s ↦ ?_
    simp only [Function.comp_apply, pow_one, id_eq]
    rw [show x₀ / ε * (ε * s * Real.exp (-(ε * s))) = x₀ * s * Real.exp (-(ε * s)) by
      field_simp [hε.ne']]
    congr 2; ring
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hexp_lim) xBar hxBar_pos
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hmul_exp_lim) yBar hyBar_pos
  set M : ℝ := max 1 (max T₁ T₂)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_T1 : T₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_T2 : T₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hbridge_lim : Tendsto (fun τ ↦ x₀ * Real.exp (M ^ 2) * Real.exp (-ε * τ)) atTop (𝓝 0) := by
    simpa [sub_zero] using tendsto_const_mul_exp_neg_sub_atTop (x₀ * Real.exp (M ^ 2)) ε 0 hε
  obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp hbridge_lim) xBar hxBar_pos
  refine ⟨max (2 * M) T₃, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun τ hτ x y hdde hx0_eq hy_hist hbounds ↦ ?_⟩
  have hτ_2M : 2 * M ≤ τ := (le_max_left _ _).trans hτ
  have hτ_T3 : T₃ ≤ τ := (le_max_right _ _).trans hτ
  have hτ_nn : 0 ≤ τ := by linarith
  have hsteps := minimalDDE_method_of_steps_on_initial_delay hε hτ_nn hdde
    (hx0_eq ▸ hx₀.1.le) (hx0_eq ▸ hx₀.2.le) hy_hist (fun t ht ↦ hbounds t ht.1)
  have hbox_M_τ : ∀ t ∈ Icc M τ, x t ≤ xBar ∧ y t ≤ yBar := by
    intro t ht
    obtain ⟨hxt_eq, hyt_le⟩ := hsteps t ⟨by linarith [ht.1], ht.2⟩
    rw [hx0_eq] at hxt_eq hyt_le
    have hd1 := hT₁ t (hM_T1.trans ht.1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hx₀.1 (Real.exp_pos _))] at hd1
    have hd2 := hT₂ t (hM_T2.trans ht.1)
    have hpos2 : 0 < x₀ * t * Real.exp (-ε * t) :=
      mul_pos (mul_pos hx₀.1 (lt_of_lt_of_le hM_pos ht.1)) (Real.exp_pos _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos2] at hd2
    exact ⟨(hxt_eq.trans_lt hd1).le, hyt_le.trans hd2.le⟩
  have hy_le_M : ∀ u ∈ Icc 0 M, y u ≤ M := by
    intro u hu
    have hyu := (hsteps u ⟨hu.1, hu.2.trans (by linarith)⟩).2
    rw [hx0_eq] at hyu
    have hexp_le1 : Real.exp (-ε * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1)
    calc
      y u ≤ x₀ * u * Real.exp (-ε * u) := hyu
      _ ≤ x₀ * u * 1 := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hx₀.1.le hu.1)
      _ = x₀ * u := mul_one _
      _ ≤ 1 * M := mul_le_mul hx₀.2.le hu.2 hu.1 zero_le_one
      _ = M := one_mul M
  have hbox_τ_τM : ∀ t ∈ Icc τ (τ + M), x t ≤ xBar ∧ y t ≤ yBar := by
    have hx_exp := minimalDDE_x_exp_bound (α := M) hdde hτ_nn (by linarith : τ ≤ τ + M) hM_pos.le
      (fun s hs ↦ hy_le_M (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun t ht ↦ hbounds t (by linarith))
    have hx_bridge : ∀ s ∈ Icc τ (τ + M), x s ≤ xBar := by
      intro s hs
      have hxτ_eq : x τ = x₀ * Real.exp (-ε * τ) := by
        rw [← hx0_eq]; exact (hsteps τ ⟨hτ_nn, le_rfl⟩).1
      have hexp_M2 : Real.exp ((M - ε) * (s - τ)) ≤ Real.exp (M ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
      have hd3 := hT₃ τ hτ_T3
      have hpos3 : 0 < x₀ * Real.exp (M ^ 2) * Real.exp (-ε * τ) :=
        mul_pos (mul_pos hx₀.1 (Real.exp_pos _)) (Real.exp_pos _)
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos3] at hd3
      calc
        x s ≤ x τ * Real.exp ((M - ε) * (s - τ)) := hx_exp s hs
        _ ≤ x τ * Real.exp (M ^ 2) := mul_le_mul_of_nonneg_left hexp_M2 (hbounds τ hτ_nn).1
        _ = x₀ * Real.exp (M ^ 2) * Real.exp (-ε * τ) := by rw [hxτ_eq]; ring
        _ ≤ xBar := hd3.le
    intro t ht
    refine ⟨hx_bridge t ht, ?_⟩
    have hystep := minimalDDE_y_step_bound (c := ε * yBar) hε hdde hτ_nn ht.1
      (fun s hs ↦ (hx_bridge s ⟨hs.1, hs.2.trans ht.2⟩).trans hxBar_lt.le)
      (fun s hs ↦ ⟨(hbounds s (by linarith [hs.1])).1, (hbounds s (by linarith [hs.1])).2.2⟩)
    rw [mul_div_cancel_left₀ yBar hε.ne'] at hystep
    have hyτ_le : y τ ≤ yBar := (hbox_M_τ τ ⟨by linarith, le_rfl⟩).2
    by_contra hgt; push Not at hgt
    linarith [mul_pos (by linarith : 0 < y t - yBar) (Real.exp_pos (ε * (t - τ)))]
  have hbox_full : ∀ t ∈ Icc ((τ + M) - τ) (τ + M),
      0 ≤ x t ∧ x t ≤ xBar ∧ 0 ≤ y t ∧ y t ≤ yBar := by
    intro t ht
    have ht_M : M ≤ t := by linarith [ht.1]
    obtain ⟨hxt_nn, _, hyt_nn⟩ := hbounds t (by linarith)
    by_cases ht_le : t ≤ τ
    · exact ⟨hxt_nn, (hbox_M_τ t ⟨ht_M, ht_le⟩).1, hyt_nn, (hbox_M_τ t ⟨ht_M, ht_le⟩).2⟩
    · push Not at ht_le
      exact ⟨hxt_nn, (hbox_τ_τM t ⟨ht_le.le, ht.2⟩).1, hyt_nn, (hbox_τ_τM t ⟨ht_le.le, ht.2⟩).2⟩
  have hext := minimalDDE_subthreshold_exponential_extinction hε hτ_nn hdde (by linarith)
    hyBar_pos.le hyBar_lt hxBar_pos.le hxBar_lt hbox_full (fun t ht ↦ hbounds t (by linarith))
  exact ⟨hext.2.1, hext.2.2⟩

end

end Papers.arxiv_2603_02036
