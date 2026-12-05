module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_25586.Asymptotics
public import Papers.arxiv_2607_25586.LevelSets
public import Papers.arxiv_2607_25586.Model
public import Papers.arxiv_2607_25586.Transient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Transient Witnesses and Source Discrepancies

Concrete rational non-vacuity witnesses for the supercritical phase-space partition and
compiling counterexamples to the three source discrepancies in `arXiv:2607.25586v1`, proved under
standard Lean axioms:

1. **Supercritical phase-space partition witnesses** (`exists_phase_partition_witnesses`): concrete
   rational states in `stateSet` inhabiting `basinAs`, `regionAPlus`, `regionAMinus`, and
   `regionABar` (with `x₀ < 1`) across both `(β, γ) = (2, 1)` (`β ≥ 1`) and
   `(β, γ) = (1 / 2, 1 / 4)` (`β < 1`).
2. **Source discrepancy counterexamples**:
   - `erratum_critX_deriv_counterexample`: critical-point derivative formula vanishes at
     `ε = thresholdEps (1 / 2) (1 / 4)` and is strictly negative at `ε = 2`.
   - `erratum_below_threshold_counterexample`: at `β = γ = 1 / 2`, `p₀ = (3 / 4, 3 / 4)` has
     `x₀ < 1` and `H_{1/2}(3 / 4, 3 / 4) = 1 > 0`, so no `xStar ∈ [0, 1)` satisfies
     `H_{1/2}(xStar, 0) = H_{1/2}(3 / 4, 3 / 4)` and the trajectory converges to `(1, 0)`.
   - `erratum_regionABar_boundary_counterexample`: at `(β, γ) = (1, 1 / 2)`, `p₀ = (1, 3 / 4)`
     lies in `regionABar 1 (1 / 2)` and its advocacy level decreases strictly to `1 / 2` without
     attaining a finite-time minimum.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 4 (`\label{lemma:g}`(iii), `\eqref{der1:xy}`): `erratum_critX_deriv_counterexample`.
* Section 5.1 (first proposition): `erratum_below_threshold_counterexample`.
* Section 5.2: `exists_phase_partition_witnesses`,
  `erratum_regionABar_boundary_counterexample`.

## Formalization Notes

* In `draft_R2.tex` (`arXiv:2607.25586v1`), Section 4, Lemma 4.1(iii) (`\label{lemma:g}`(iii)),
  the statement asserts $\partial \hat{x}_\varepsilon / \partial \varepsilon =
  \partial \hat{y}_\varepsilon / \partial \varepsilon > 0$ for every $\varepsilon \ge 0$. For
  $(\beta, \gamma) = (1/2, 1/4)$, the formula
  $1 - ((1 - \beta) C_{\varepsilon,\beta})^{1/(1-\beta)}$ has derivative $0$ at
  $\varepsilon = \varepsilon_\beta$ and negative derivative at $\varepsilon = 2$ (see
  `erratum_critX_deriv_counterexample`).
* In Section 5.1, the first proposition asserts convergence to an interior zero-advocacy
  equilibrium $(x^*, 0)$ whenever $\beta \le \gamma$ and $x_0 < 1$. When $\beta = \gamma = 1/2$
  and $(x_0, y_0) = (3/4, 3/4) \in A$, no $x^* \in [0, 1)$ satisfies
  $H_{1/2}(x^*, 0) = H_{1/2}(3/4, 3/4) = 1$ and $(x(t), y(t)) \to (1, 0)$ (see
  `erratum_below_threshold_counterexample`).
* In Section 5.2, Proposition 5.4(iii) (`\label{prop:y_der}`(iii)) asserts that every trajectory
  starting in $\bar{A}$ decreases to a minimum and then increases. When $\beta \ge 1$, the right
  boundary segment $\{(1, y_0) : 1 - \gamma/\beta \le y_0 \le 1\}$ lies in $\bar{A}$ since
  $A_- = \emptyset$, and for $\beta = 1, \gamma = 1/2, (x_0, y_0) = (1, 3/4) \in \bar{A}$, $y(t)$
  is strictly decreasing for all $t \ge 0$ and converges to $1/2$ without attaining a finite-time
  minimum (see `erratum_regionABar_boundary_counterexample`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_25586

private lemma rpow_neg_nat_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : a ^ (-(n : ℝ)) = (a ^ n)⁻¹ := by
  rw [Real.rpow_neg ha, Real.rpow_natCast]

/-- Joint non-vacuity benchmark witnesses across both supercritical regimes `(β, γ) = (2, 1)`
(`β ≥ 1`) and `(β, γ) = (1 / 2, 1 / 4)` (`β < 1`), showing that `basinAs`, `regionAPlus`,
`regionAMinus`, and `regionABar` (with `x₀ < 1`) are all inhabited by concrete rational states in
`stateSet`. -/
theorem exists_phase_partition_witnesses :
    ((1 / 4 : ℝ), (1 / 8 : ℝ)) ∈ basinAs 2 1 ∧
    ((3 / 4 : ℝ), (1 / 8 : ℝ)) ∈ regionAPlus 2 1 ∧
    ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ regionABar 2 1 ∧
    ((1 / 4 : ℝ), (1 / 64 : ℝ)) ∈ basinAs (1 / 2) (1 / 4) ∧
    ((3 / 4 : ℝ), (1 / 8 : ℝ)) ∈ regionAPlus (1 / 2) (1 / 4) ∧
    ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ regionAMinus (1 / 2) (1 / 4) ∧
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ regionABar (1 / 2) (1 / 4) := by
  have hlc_2_1_quarter : levelCurve 2 1 0 (1 / 4) = 1 / 8 := by
    symm
    rw [← invariantH_eq_iff_eq_levelCurve_of_lt (by norm_num) (by norm_num) (by norm_num),
      invariantH_ne_one (by norm_num), invariantH_ne_one (by norm_num)]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num,
      rpow_neg_nat_eq (by norm_num) 2, rpow_neg_nat_eq (by norm_num) 1,
      rpow_neg_nat_eq (by norm_num) 2, rpow_neg_nat_eq (by norm_num) 1]
    norm_num
  have hlc_2_1_half : levelCurve 2 1 0 (1 / 2) = 0 := by
    simpa using levelCurve_zero_at_div (β := 2) (γ := 1) (by norm_num) (by norm_num)
  have hbasin_2_1 : ((1 / 4 : ℝ), (1 / 8 : ℝ)) ∈ basinAs 2 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by rw [hlc_2_1_quarter]⟩⟩
  have hplus_2_1 : ((3 / 4 : ℝ), (1 / 8 : ℝ)) ∈ regionAPlus 2 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hbar_2_1 : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ regionABar 2 1 := by
    refine mem_regionABar_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨_, hle⟩ | heq⟩
      · rw [hlc_2_1_half] at hle; norm_num at hle
      · norm_num at heq
    · rintro ⟨_, _, hlt⟩; norm_num at hlt
    · intro hm; exact absurd (mem_regionAMinus_iff.mp hm).1 (by norm_num)
  have hthr_half :
      ∀ x, levelCurve (1 / 2) (1 / 4) (thresholdEps (1 / 2) (1 / 4)) x = 3 / 2 - x := by
    intro x
    rw [levelCurve_at_threshold (by norm_num)]
    ring
  have hlc_half_quarter : levelCurve (1 / 2) (1 / 4) 0 (1 / 4) = 5 / 4 - Real.sqrt (3 / 2) := by
    rw [levelCurve_ne_one (by norm_num), levelConst_eq_thresholdEps_sub, sub_zero, thresholdEps_def]
    have hbase : (1 - (1 / 4 : ℝ) / (1 / 2)) = (2 : ℝ)⁻¹ := by norm_num
    have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h1x : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rw [hbase, hexp, h1x, Real.inv_rpow (by norm_num), ← Real.sqrt_eq_rpow 2,
      ← Real.sqrt_eq_rpow (3 / 4)]
    have hmul_sqrt : (Real.sqrt 2)⁻¹ * Real.sqrt (3 / 4) = Real.sqrt (3 / 2) / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hprod : Real.sqrt (3 / 4) * Real.sqrt 2 = Real.sqrt (3 / 2) := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      field_simp [hne]
      calc Real.sqrt (3 / 4) * 2
          = Real.sqrt (3 / 4) * (Real.sqrt 2 * Real.sqrt 2) := by
              rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 * (Real.sqrt (3 / 4) * Real.sqrt 2) := by ring
        _ = Real.sqrt 2 * Real.sqrt (3 / 2) := by rw [hprod]
    calc (2 : ℝ)⁻¹ + (1 / 2) / (1 / 2) * (3 / 4) - ((Real.sqrt 2)⁻¹ / (1 / 2)) * Real.sqrt (3 / 4)
        = 5 / 4 - 2 * ((Real.sqrt 2)⁻¹ * Real.sqrt (3 / 4)) := by ring
      _ = 5 / 4 - Real.sqrt (3 / 2) := by rw [hmul_sqrt]; ring
  have hsqrt_lt : Real.sqrt (3 / 2) < 79 / 64 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 79 / 64)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbasin_half : ((1 / 4 : ℝ), (1 / 64 : ℝ)) ∈ basinAs (1 / 2) (1 / 4) :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩,
      Or.inl ⟨by norm_num, by rw [hlc_half_quarter]; linarith⟩⟩
  have hplus_half : ((3 / 4 : ℝ), (1 / 8 : ℝ)) ∈ regionAPlus (1 / 2) (1 / 4) :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hminus_half : ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ regionAMinus (1 / 2) (1 / 4) :=
    mem_regionAMinus_iff.mpr
      ⟨by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, by rw [hthr_half]; norm_num⟩
  have hlc_half_div : levelCurve (1 / 2) (1 / 4) 0 (1 / 2) = 0 := by
    have hdiv_eq : (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by norm_num
    have h := levelCurve_zero_at_div (β := 1 / 2) (γ := 1 / 4) (by norm_num) (by norm_num)
    rwa [hdiv_eq] at h
  have hbar_half : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ regionABar (1 / 2) (1 / 4) := by
    refine mem_regionABar_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨_, hle⟩ | heq⟩
      · rw [hlc_half_div] at hle; norm_num at hle
      · norm_num at heq
    · rintro ⟨_, _, hlt⟩; norm_num at hlt
    · intro hm
      have hle := (mem_regionAMinus_iff.mp hm).2.2
      rw [hthr_half] at hle
      norm_num at hle
  exact ⟨hbasin_2_1, hplus_2_1, hbar_2_1, hbasin_half, hplus_half, hminus_half, hbar_half⟩

/-- Counterexample to unrestricted derivative positivity of the critical-point formula: for
`(β, γ) = (1 / 2, 1 / 4)`, the expression
`ε ↦ 1 - ((1 - 1 / 2) * levelConst (1 / 2) (1 / 4) ε) ^ 2` agrees with `critX (1 / 2) (1 / 4) ε`
for all `ε ≤ thresholdEps (1 / 2) (1 / 4)`, has derivative `0` at
`ε = thresholdEps (1 / 2) (1 / 4)`, and has strictly negative derivative at `ε = 2`. -/
theorem erratum_critX_deriv_counterexample :
    let f : ℝ → ℝ := fun ε ↦ 1 - ((1 - 1 / 2 : ℝ) * levelConst (1 / 2) (1 / 4) ε) ^ 2
    (∀ ε ≤ thresholdEps (1 / 2) (1 / 4), f ε = critX (1 / 2) (1 / 4) ε) ∧
    HasDerivAt f 0 (thresholdEps (1 / 2) (1 / 4)) ∧
    ∃ d < 0, HasDerivAt f d 2 := by
  set T : ℝ := thresholdEps (1 / 2) (1 / 4)
  set f : ℝ → ℝ := fun ε ↦ 1 - ((1 - 1 / 2 : ℝ) * levelConst (1 / 2) (1 / 4) ε) ^ 2
  have hf_eq_crit : ∀ ε ≤ T, f ε = critX (1 / 2) (1 / 4) ε := by
    intro ε _
    dsimp [f]
    rw [critX_ne_one (by norm_num), show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
  have hf_deriv : ∀ ε : ℝ, HasDerivAt f ((1 / 2 : ℝ) * (T - ε)) ε := by
    intro ε
    have hlin : HasDerivAt (fun e : ℝ ↦ T - e) (-1) ε := by
      simpa using (hasDerivAt_id' ε).const_sub T
    have hmul : HasDerivAt (fun e : ℝ ↦ (1 / 2 : ℝ) * (T - e)) (-(1 / 2 : ℝ)) ε := by
      simpa using hlin.const_mul (1 / 2 : ℝ)
    have hsq : HasDerivAt (fun e : ℝ ↦ 1 - ((1 / 2 : ℝ) * (T - e)) ^ 2)
        (-(2 * ((1 / 2 : ℝ) * (T - ε)) ^ 1 * (-(1 / 2 : ℝ)))) ε :=
      (hmul.pow 2).const_sub 1
    refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ ?_) |>.congr_deriv ?_
    · dsimp [f]
      rw [levelConst_eq_thresholdEps_sub]
      ring
    · ring
  have hT_lt2 : T < 2 := by
    dsimp [T]
    rw [thresholdEps_def]
    have hbase : (1 - (1 / 4 : ℝ) / (1 / 2)) = (2 : ℝ)⁻¹ := by norm_num
    have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hbase, hexp, Real.inv_rpow (by norm_num), ← Real.sqrt_eq_rpow 2]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
    linarith
  exact ⟨hf_eq_crit, by simpa using hf_deriv T,
    (1 / 2 : ℝ) * (T - 2), by linarith, hf_deriv 2⟩

/-- Counterexample to below/at-threshold interior convergence: for `β = γ = 1 / 2` and
`p₀ = (3 / 4, 3 / 4) ∈ stateSet` (`p₀.1 < 1`), no `xStar ∈ [0, 1)` satisfies
`invariantH (1 / 2) (1 / 2) xStar 0 = invariantH (1 / 2) (1 / 2) (3 / 4) (3 / 4)`, and the
trajectory converges to `(1, 0)`. -/
theorem erratum_below_threshold_counterexample :
    ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ stateSet ∧
    (¬ ∃ xStar ∈ Ico 0 1,
      invariantH (1 / 2) (1 / 2) xStar 0 = invariantH (1 / 2) (1 / 2) (3 / 4) (3 / 4)) ∧
    Tendsto (sol (1 / 2) (1 / 2) (3 / 4, 3 / 4)) atTop (𝓝 (1, 0)) := by
  obtain ⟨_, _, hp₀, hH_pos⟩ := exists_nondegenerate_regime_witnesses
  exact ⟨hp₀,
    not_exists_invariantH_zero_eq_at_threshold_ge_zero
      (γ := 1 / 2) (p₀ := (3 / 4, 3 / 4)) (by norm_num) (by norm_num) hH_pos.le,
    tendsto_at_threshold_lt_one_ge_zero (by norm_num) (by norm_num) hp₀ (by norm_num) hH_pos.le⟩

/-- Counterexample to the unrestricted finite-time minimum and increasing-phase claim on
`regionABar`: for `β = 1`, `γ = 1 / 2`, and `p₀ = (1, 3 / 4) ∈ regionABar 1 (1 / 2)`, the
advocacy level `t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2` is strictly decreasing on `[0, ∞)`, converges
to `1 / 2`, and attains no finite-time minimum on `[0, ∞)`. -/
theorem erratum_regionABar_boundary_counterexample :
    ((1 : ℝ), (3 / 4 : ℝ)) ∈ regionABar 1 (1 / 2) ∧
    StrictAntiOn (fun t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2) (Ici 0) ∧
    Tendsto (fun t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2) atTop (𝓝 (1 / 2)) ∧
    ¬ ∃ tStar ≥ 0, IsMinOn (fun t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2) (Ici 0) tStar := by
  obtain ⟨hmem, _, hrest⟩ := snd_right_boundary_of_one_le (β := 1) (γ := 1 / 2) (y₀ := 3 / 4)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨hanti, hlim⟩ := hrest (by norm_num)
  have hno_min : ¬ ∃ tStar ≥ 0, IsMinOn (fun t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2) (Ici 0) tStar := by
    rintro ⟨tStar, htStar, hmin⟩
    have hlt := hanti htStar (by linarith : (0 : ℝ) ≤ tStar + 1) (by linarith : tStar < tStar + 1)
    exact absurd (hmin (by linarith : 0 ≤ tStar + 1)) (not_le_of_gt hlt)
  have hlim' : Tendsto (fun t ↦ (sol 1 (1 / 2) (1, 3 / 4) t).2) atTop (𝓝 (1 / 2)) := by
    convert hlim using 2
    norm_num
  exact ⟨hmem, hanti, hlim', hno_min⟩

end Papers.arxiv_2607_25586
