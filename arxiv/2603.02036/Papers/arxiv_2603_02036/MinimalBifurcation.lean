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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Replicator–Polymerase Equilibria, Stability, and Saddle-Node Bifurcation

Complete analytical characterization of the equilibria, existence threshold, saddle-node
bifurcation, and instantaneous (`τ = 0`) linear stability for the minimal two-variable
replicator–polymerase delay differential model (`\eqref{eq:simpler}`) of Turner, Crespo,
Gimeno, Fontich, Elena, and Sardanyés (`arXiv:2603.02036v1`).

## Main declarations

- `isMinimalDDE_const_iff`: Constant trajectories solve the minimal DDE system for arbitrary
  delay `τ` if and only if they satisfy the equilibrium equations.
- `minimalDiscriminant_factor`, `minimalDiscriminant_nonneg_iff`, `minimalDiscriminant_pos_iff`:
  Factorization `1 - 2ε - 3ε² = (1 - 3ε)(1 + ε)` and nonnegativity/positivity thresholds for
  `0 ≤ ε`.
- `isMinimalEquilibrium_origin`, `isMinimalEquilibrium_eqPlus`, `isMinimalEquilibrium_eqMinus`,
  `isMinimalEquilibrium_iff_cases`: Complete classification of equilibria for `0 < ε` into the
  extinction origin `P₀ = (0, 0)` and, when `ε ≤ 1/3`, the nontrivial equilibria `P₊` and `P₋`.
- `minimalEq_bounds`: Strict ordering `0 < x₋ < ε < 1/3 < x₊ < 1` and `0 < y₋ < y₊ < 1` for
  `0 < ε < 1/3`.
- `minimalEqMinus_at_critical`, `minimalEqPlus_at_critical`, `minimalBifurcation_jac`,
  `no_nontrivial_equilibrium_above_critical`: Coalescence of `P₋` and `P₊` at
  `x_c = (1/3, 1/2)` when `ε = ε_c = 1/3` with zero Jacobian determinant and trace `-5/6`,
  and absence of nontrivial equilibria for `ε > 1/3`.
- `minimalJac_det_formula`, `minimalJac_trace_formula`, `minimalOrigin_stability`,
  `minimalNontrivial_det_factor`, `minimalEqMinus_saddle`, `minimalEqPlus_stable_node`:
  Instantaneous Jacobian trace and determinant identities establishing that `P₀` is locally
  asymptotically stable (`0 < ε`), `P₋` is a saddle point (`0 < ε < 1/3`), and `P₊` is a
  stable node (`0 < ε < 1/3`).

## Source correspondence

- `Sardanyes_et_al_PRE.tex`:
  - Minimal lag model (`\eqref{eq:simpler}`, lines 183–190): all declarations in this module.
  - Appendix 3 (line 248): delay-independence of equilibria (`isMinimalDDE_const_iff`).
-/

namespace Papers.arxiv_2603_02036

public section

/-! ### Delay-Independence of Equilibria -/

/-- Constant trajectories `t ↦ x` and `t ↦ y` solve the minimal replicator–polymerase DDE
system for any delay `τ` if and only if `(x, y)` is an equilibrium. -/
theorem isMinimalDDE_const_iff (ε τ x y : ℝ) :
    IsMinimalDDE ε τ (fun _ ↦ x) (fun _ ↦ y) ↔ IsMinimalEquilibrium ε x y := by
  rw [isMinimalDDE_iff, isMinimalEquilibrium_iff]
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := h 0 (by simp)
    exact ⟨hx.unique (hasDerivAt_const 0 x), hy.unique (hasDerivAt_const 0 y)⟩
  · rintro ⟨hx, hy⟩ t _
    exact ⟨hx ▸ hasDerivAt_const t x, hy ▸ hasDerivAt_const t y⟩

/-! ### Discriminant Factorization and Existence Threshold -/

/-- Factorization of the minimal-model discriminant: `1 - 2ε - 3ε² = (1 - 3ε)(1 + ε)`. -/
theorem minimalDiscriminant_factor (ε : ℝ) :
    minimalDiscriminant ε = (1 - 3 * ε) * (1 + ε) := by
  rw [minimalDiscriminant_def]
  ring

/-- For `0 ≤ ε`, the minimal-model discriminant is nonnegative if and only if `ε ≤ 1 / 3`. -/
theorem minimalDiscriminant_nonneg_iff {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ minimalDiscriminant ε ↔ ε ≤ 1 / 3 := by
  rw [minimalDiscriminant_factor, mul_nonneg_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ ε`, the minimal-model discriminant is strictly positive if and only if `ε < 1 / 3`. -/
theorem minimalDiscriminant_pos_iff {ε : ℝ} (hε : 0 ≤ ε) :
    0 < minimalDiscriminant ε ↔ ε < 1 / 3 := by
  rw [minimalDiscriminant_factor, mul_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Classification and Strict Ordering of Equilibria -/

/-- The extinction origin `(0, 0)` is an equilibrium of the minimal model for every `ε`. -/
theorem isMinimalEquilibrium_origin (ε : ℝ) :
    IsMinimalEquilibrium ε 0 0 := by
  simp [isMinimalEquilibrium_iff]

private theorem minimalEqPlus_fst_props {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    let xPlus := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
    xPlus ^ 2 - (1 - ε) * xPlus + ε ^ 2 = 0 ∧ 0 < xPlus + ε := by
  intro xPlus
  have hΔ : 0 ≤ minimalDiscriminant ε := (minimalDiscriminant_nonneg_iff hε0).mpr hε1
  have hsq : Real.sqrt (minimalDiscriminant ε) ^ 2 = 1 - 2 * ε - 3 * ε ^ 2 := by
    rw [Real.sq_sqrt hΔ, minimalDiscriminant_def]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (minimalDiscriminant ε) := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · dsimp only [xPlus]
    linear_combination (1 / 4 : ℝ) * hsq
  · dsimp only [xPlus]
    linarith

private theorem minimalEqMinus_fst_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    let xMinus := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
    xMinus ^ 2 - (1 - ε) * xMinus + ε ^ 2 = 0 := by
  intro xMinus
  have hΔ : 0 ≤ minimalDiscriminant ε := (minimalDiscriminant_nonneg_iff hε0).mpr hε1
  have hsq : Real.sqrt (minimalDiscriminant ε) ^ 2 = 1 - 2 * ε - 3 * ε ^ 2 := by
    rw [Real.sq_sqrt hΔ, minimalDiscriminant_def]
  dsimp only [xMinus]
  linear_combination (1 / 4 : ℝ) * hsq

/-- For `0 ≤ ε ≤ 1 / 3`, the upper branch `P₊` is an equilibrium of the minimal model. -/
theorem isMinimalEquilibrium_eqPlus {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    IsMinimalEquilibrium ε (minimalEqPlus ε).1 (minimalEqPlus ε).2 := by
  rw [minimalEqPlus_def, isMinimalEquilibrium_iff]
  dsimp only
  set xPlus := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
  obtain ⟨hquad, hden_pos⟩ := minimalEqPlus_fst_props hε0 hε1
  have hden : xPlus + ε ≠ 0 := ne_of_gt hden_pos
  refine ⟨?_, ?_⟩
  · field_simp [hden]
    linear_combination -xPlus * hquad
  · field_simp [hden]
    ring

/-- For `0 ≤ ε ≤ 1 / 3`, the lower branch `P₋` is an equilibrium of the minimal model. -/
theorem isMinimalEquilibrium_eqMinus {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    IsMinimalEquilibrium ε (minimalEqMinus ε).1 (minimalEqMinus ε).2 := by
  rw [minimalEqMinus_def, isMinimalEquilibrium_iff]
  dsimp only
  set xMinus := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
  by_cases hden : xMinus + ε = 0
  · have hquad : xMinus ^ 2 - (1 - ε) * xMinus + ε ^ 2 = 0 := minimalEqMinus_fst_sq hε0 hε1
    have hx : xMinus = 0 := by
      have hx_eq : xMinus = -ε := eq_neg_of_add_eq_zero_left hden
      rw [hx_eq] at hquad
      nlinarith
    rw [hx]
    simp
  · have hquad := minimalEqMinus_fst_sq hε0 hε1
    refine ⟨?_, ?_⟩
    · field_simp [hden]
      linear_combination -xMinus * hquad
    · field_simp [hden]
      ring

/-- Complete classification of equilibria of the minimal model for `0 < ε`: `(x, y)` is an
equilibrium if and only if `(x, y) = P₀` or `ε ≤ 1 / 3` and `(x, y) ∈ {P₊, P₋}`. -/
theorem isMinimalEquilibrium_iff_cases {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    IsMinimalEquilibrium ε x y ↔
      (x, y) = minimalOrigin ∨
        (ε ≤ 1 / 3 ∧ ((x, y) = minimalEqPlus ε ∨ (x, y) = minimalEqMinus ε)) := by
  constructor
  · intro heq
    rw [isMinimalEquilibrium_iff] at heq
    obtain ⟨heq1, heq2⟩ := heq
    by_cases hx : x = 0
    · left
      have hy : y = 0 := by
        rw [hx] at heq2
        have hεy : ε * y = 0 := by linarith
        exact (mul_eq_zero.mp hεy).resolve_left (ne_of_gt hε)
      rw [minimalOrigin_def, hx, hy]
    · right
      have hy1 : y * (1 - x) - ε = 0 := by
        have hfac : x * (y * (1 - x) - ε) = 0 := by linear_combination heq1
        exact (mul_eq_zero.mp hfac).resolve_left hx
      have hden : x + ε ≠ 0 := by
        intro hzero
        have : x = 0 := by linear_combination heq2 + y * hzero
        exact hx this
      have hy_eq : y = x / (x + ε) := by
        rw [eq_div_iff hden]
        linear_combination -heq2
      have hquad : x ^ 2 - (1 - ε) * x + ε ^ 2 = 0 := by
        rw [hy_eq] at hy1
        have hy1' : (x / (x + ε)) * (1 - x) - ε = 0 := hy1
        field_simp [hden] at hy1'
        linarith
      have hsq_eq : (2 * x - (1 - ε)) ^ 2 = minimalDiscriminant ε := by
        rw [minimalDiscriminant_def]
        linear_combination 4 * hquad
      have hΔ : 0 ≤ minimalDiscriminant ε := by
        rw [← hsq_eq]
        positivity
      have hε1 : ε ≤ 1 / 3 := (minimalDiscriminant_nonneg_iff (le_of_lt hε)).mp hΔ
      refine ⟨hε1, ?_⟩
      have hsq_rt : (2 * x - (1 - ε)) ^ 2 = Real.sqrt (minimalDiscriminant ε) ^ 2 := by
        rw [hsq_eq, Real.sq_sqrt hΔ]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_rt with hplus | hminus
      · left
        have hx_plus : x = ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2 := by linarith
        rw [minimalEqPlus_def]
        dsimp only
        rw [← hx_plus, hy_eq]
      · right
        have hx_minus : x = ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2 := by linarith
        rw [minimalEqMinus_def]
        dsimp only
        rw [← hx_minus, hy_eq]
  · rintro (horig | ⟨hε1, hplus | hminus⟩)
    · rw [minimalOrigin_def, Prod.mk.injEq] at horig
      rw [horig.1, horig.2]
      exact isMinimalEquilibrium_origin ε
    · have hx : x = (minimalEqPlus ε).1 := congrArg Prod.fst hplus
      have hy : y = (minimalEqPlus ε).2 := congrArg Prod.snd hplus
      rw [hx, hy]
      exact isMinimalEquilibrium_eqPlus (le_of_lt hε) hε1
    · have hx : x = (minimalEqMinus ε).1 := congrArg Prod.fst hminus
      have hy : y = (minimalEqMinus ε).2 := congrArg Prod.snd hminus
      rw [hx, hy]
      exact isMinimalEquilibrium_eqMinus (le_of_lt hε) hε1

/-- Strict separation of the nontrivial equilibria for `0 < ε < 1 / 3`:
`0 < x₋ < ε < 1 / 3 < x₊ < 1` and `0 < y₋ < y₊ < 1`. -/
theorem minimalEq_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    0 < (minimalEqMinus ε).1 ∧
      (minimalEqMinus ε).1 < ε ∧
      ε < 1 / 3 ∧
      1 / 3 < (minimalEqPlus ε).1 ∧
      (minimalEqPlus ε).1 < 1 ∧
      0 < (minimalEqMinus ε).2 ∧
      (minimalEqMinus ε).2 < (minimalEqPlus ε).2 ∧
      (minimalEqPlus ε).2 < 1 := by
  have hΔ : 0 < minimalDiscriminant ε := (minimalDiscriminant_pos_iff (le_of_lt hε0)).mpr hε1
  have hrt_pos : 0 < Real.sqrt (minimalDiscriminant ε) := Real.sqrt_pos.mpr hΔ
  have hsq : Real.sqrt (minimalDiscriminant ε) ^ 2 = 1 - 2 * ε - 3 * ε ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hΔ), minimalDiscriminant_def]
  have hrt_lt_1m : Real.sqrt (minimalDiscriminant ε) < 1 - ε := by
    rw [Real.sqrt_lt' (by linarith), minimalDiscriminant_def]
    nlinarith
  have h1m3_lt_rt : 1 - 3 * ε < Real.sqrt (minimalDiscriminant ε) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [minimalDiscriminant_def]
    nlinarith
  have hrt_lt_1p : Real.sqrt (minimalDiscriminant ε) < 1 + ε := by
    rw [Real.sqrt_lt' (by linarith), minimalDiscriminant_def]
    nlinarith
  rw [minimalEqMinus_def, minimalEqPlus_def]
  dsimp only
  set xMinus := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
  set xPlus := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
  have hxMinus_pos : 0 < xMinus := by dsimp only [xMinus]; linarith
  have hxMinus_lt_ε : xMinus < ε := by dsimp only [xMinus]; linarith
  have hthird_lt_xPlus : 1 / 3 < xPlus := by dsimp only [xPlus]; linarith
  have hxPlus_lt_one : xPlus < 1 := by dsimp only [xPlus]; linarith
  have hxMinus_lt_xPlus : xMinus < xPlus := by linarith
  have hyMinus_pos : 0 < xMinus / (xMinus + ε) := div_pos hxMinus_pos (by linarith)
  have hyMinus_lt_hyPlus : xMinus / (xMinus + ε) < xPlus / (xPlus + ε) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hyPlus_lt_one : xPlus / (xPlus + ε) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨hxMinus_pos, hxMinus_lt_ε, hε1, hthird_lt_xPlus, hxPlus_lt_one,
    hyMinus_pos, hyMinus_lt_hyPlus, hyPlus_lt_one⟩

/-! ### Saddle-Node Bifurcation at `ε_c = 1/3` -/

/-- At `ε_c = 1 / 3`, the lower nontrivial equilibrium `P₋` coincides with `(1 / 3, 1 / 2)`. -/
theorem minimalEqMinus_at_critical :
    minimalEqMinus minimalCriticalDecay = minimalBifurcationPoint := by
  rw [minimalEqMinus_def, minimalCriticalDecay_def, minimalBifurcationPoint_def,
    minimalDiscriminant_def]
  have h0 : (1 - 2 * (1 / 3 : ℝ) - 3 * (1 / 3 : ℝ) ^ 2) = 0 := by norm_num
  rw [h0, Real.sqrt_zero]
  norm_num

/-- At `ε_c = 1 / 3`, the upper nontrivial equilibrium `P₊` coincides with `(1 / 3, 1 / 2)`. -/
theorem minimalEqPlus_at_critical :
    minimalEqPlus minimalCriticalDecay = minimalBifurcationPoint := by
  rw [minimalEqPlus_def, minimalCriticalDecay_def, minimalBifurcationPoint_def,
    minimalDiscriminant_def]
  have h0 : (1 - 2 * (1 / 3 : ℝ) - 3 * (1 / 3 : ℝ) ^ 2) = 0 := by norm_num
  rw [h0, Real.sqrt_zero]
  norm_num

/-- At the saddle-node bifurcation `(ε_c, x_c) = (1 / 3, (1 / 3, 1 / 2))`, the Jacobian has zero
determinant and trace `-5 / 6`. -/
theorem minimalBifurcation_jac :
    (minimalJac minimalCriticalDecay (1 / 3) (1 / 2)).det = 0 ∧
      (minimalJac minimalCriticalDecay (1 / 3) (1 / 2)).trace = -5 / 6 := by
  rw [minimalJac_def, minimalCriticalDecay_def, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.of_apply]
  norm_num

/-- Above the critical decay threshold (`ε > 1 / 3`), the extinction origin `(0, 0)` is the
unique equilibrium of the minimal model. -/
theorem no_nontrivial_equilibrium_above_critical {ε : ℝ} (hε : 1 / 3 < ε) {x y : ℝ}
    (heq : IsMinimalEquilibrium ε x y) :
    (x, y) = minimalOrigin := by
  rcases (isMinimalEquilibrium_iff_cases (by linarith) x y).mp heq with horig | ⟨hε1, _⟩
  · exact horig
  · linarith

/-! ### Instantaneous (`τ = 0`) Linear Stability -/

/-- Explicit determinant of the instantaneous (`τ = 0`) Jacobian `J(x, y)` of the minimal model. -/
theorem minimalJac_det_formula (ε x y : ℝ) :
    (minimalJac ε x y).det =
      (y * (1 - 2 * x) - ε) * (-(x + ε)) - x * (1 - x) * (1 - y) := by
  rw [minimalJac_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]

/-- Explicit trace of the instantaneous (`τ = 0`) Jacobian `J(x, y)` of the minimal model. -/
theorem minimalJac_trace_formula (ε x y : ℝ) :
    (minimalJac ε x y).trace = (y * (1 - 2 * x) - ε) - (x + ε) := by
  rw [minimalJac_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- For `0 < ε`, the extinction origin `P₀ = (0, 0)` has Jacobian trace `-2ε < 0` and determinant
`ε² > 0`, so it is locally asymptotically stable. -/
theorem minimalOrigin_stability {ε : ℝ} (hε : 0 < ε) :
    (minimalJac ε 0 0).trace = -2 * ε ∧
      (minimalJac ε 0 0).det = ε ^ 2 ∧
      (minimalJac ε 0 0).trace < 0 ∧
      0 < (minimalJac ε 0 0).det := by
  rw [minimalJac_trace_formula, minimalJac_det_formula]
  have htr : (0 * (1 - 2 * 0) - ε) - (0 + ε) = -2 * ε := by ring
  have hdet : (0 * (1 - 2 * 0) - ε) * (-(0 + ε)) - 0 * (1 - 0) * (1 - 0) = ε ^ 2 := by ring
  rw [htr, hdet]
  exact ⟨rfl, rfl, by linarith, sq_pos_of_pos hε⟩

/-- At any nontrivial equilibrium `(x, y)` (`x ≠ 0`) of the minimal model, the Jacobian determinant
factors as `(x - ε)(x + ε)` and the trace simplifies to `-xy - (x + ε)`. -/
theorem minimalNontrivial_det_factor {ε x y : ℝ} (hx : x ≠ 0)
    (heq : IsMinimalEquilibrium ε x y) :
    (minimalJac ε x y).det = (x - ε) * (x + ε) ∧
      (minimalJac ε x y).trace = -x * y - (x + ε) := by
  rw [isMinimalEquilibrium_iff] at heq
  obtain ⟨heq1, heq2⟩ := heq
  have hy1 : y * (1 - x) - ε = 0 := by
    have hfac : x * (y * (1 - x) - ε) = 0 := by linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left hx
  rw [minimalJac_det_formula, minimalJac_trace_formula]
  refine ⟨?_, ?_⟩
  · linear_combination -(x + 2 * ε) * hy1 - heq2
  · linear_combination hy1

/-- For `0 < ε < 1 / 3`, the lower nontrivial equilibrium `P₋` has negative Jacobian determinant
and is therefore a saddle point. -/
theorem minimalEqMinus_saddle {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (minimalJac ε (minimalEqMinus ε).1 (minimalEqMinus ε).2).det < 0 := by
  obtain ⟨hx_pos, hx_lt_ε, _, _, _, _, _, _⟩ := minimalEq_bounds hε0 hε1
  have heq := isMinimalEquilibrium_eqMinus (le_of_lt hε0) (le_of_lt hε1)
  rw [(minimalNontrivial_det_factor (ne_of_gt hx_pos) heq).1]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For `0 < ε < 1 / 3`, the upper nontrivial equilibrium `P₊` has positive Jacobian determinant,
negative trace, and positive characteristic discriminant `tr(J)² - 4 det(J) > 0`, and is
therefore a stable node. -/
theorem minimalEqPlus_stable_node {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    0 < (minimalJac ε (minimalEqPlus ε).1 (minimalEqPlus ε).2).det ∧
      (minimalJac ε (minimalEqPlus ε).1 (minimalEqPlus ε).2).trace < 0 ∧
      0 < ((minimalJac ε (minimalEqPlus ε).1 (minimalEqPlus ε).2).trace) ^ 2 -
        4 * (minimalJac ε (minimalEqPlus ε).1 (minimalEqPlus ε).2).det := by
  obtain ⟨_, _, _, hthird_lt_x, _, _, hyMinus_lt_y, _⟩ := minimalEq_bounds hε0 hε1
  have heq := isMinimalEquilibrium_eqPlus (le_of_lt hε0) (le_of_lt hε1)
  set xPlus := (minimalEqPlus ε).1
  set yPlus := (minimalEqPlus ε).2
  have hx_pos : 0 < xPlus := by linarith
  have hy_pos : 0 < yPlus := by
    have : 0 < (minimalEqMinus ε).2 := (minimalEq_bounds hε0 hε1).2.2.2.2.2.1
    linarith
  obtain ⟨hdet_eq, htr_eq⟩ := minimalNontrivial_det_factor (ne_of_gt hx_pos) heq
  have hdet_pos : 0 < (minimalJac ε xPlus yPlus).det := by
    rw [hdet_eq]
    exact mul_pos (by linarith) (by linarith)
  have htr_neg : (minimalJac ε xPlus yPlus).trace < 0 := by
    rw [htr_eq]
    have hxy_pos : 0 < xPlus * yPlus := mul_pos hx_pos hy_pos
    linarith
  have heq_pairs := heq
  rw [isMinimalEquilibrium_iff] at heq_pairs
  obtain ⟨heq1, heq2⟩ := heq_pairs
  have hy1 : yPlus * (1 - xPlus) - ε = 0 := by
    have hfac : xPlus * (yPlus * (1 - xPlus) - ε) = 0 := by linear_combination heq1
    exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hx_pos)
  have hden_pos : 0 < xPlus + ε := by linarith
  have hy_rel : yPlus * (xPlus + ε) - xPlus = 0 := by linear_combination -heq2
  have hquad : xPlus ^ 2 - (1 - ε) * xPlus + ε ^ 2 = 0 := by
    linear_combination -(xPlus + ε) * hy1 + (1 - xPlus) * hy_rel
  have hlin_tr : (xPlus + ε) * (xPlus * yPlus + xPlus + ε) = 2 * xPlus - ε ^ 2 := by
    linear_combination xPlus * hy_rel + 2 * hquad
  have hpoly_disc :
      (xPlus + ε) ^ 2 *
          (((minimalJac ε xPlus yPlus).trace) ^ 2 - 4 * (minimalJac ε xPlus yPlus).det) =
        ε ^ 2 * (4 * (2 + ε) * xPlus - 3 * ε ^ 2) := by
    rw [htr_eq, hdet_eq]
    have hsq_tr :
        ((xPlus + ε) * (xPlus * yPlus + xPlus + ε)) ^ 2 = (2 * xPlus - ε ^ 2) ^ 2 := by
      rw [hlin_tr]
    have hrem :
        (2 * xPlus - ε ^ 2) ^ 2 - 4 * (xPlus - ε) * (xPlus + ε) ^ 3 =
          ε ^ 2 * (4 * (2 + ε) * xPlus - 3 * ε ^ 2) := by
      linear_combination (-4 * xPlus ^ 2 - 4 * (1 + ε) * xPlus + 8 * ε ^ 2) * hquad
    linear_combination hsq_tr + hrem
  have hrhs_pos : 0 < ε ^ 2 * (4 * (2 + ε) * xPlus - 3 * ε ^ 2) := by
    apply mul_pos (sq_pos_of_pos hε0)
    nlinarith
  have hdisc_pos :
      0 < ((minimalJac ε xPlus yPlus).trace) ^ 2 - 4 * (minimalJac ε xPlus yPlus).det := by
    rw [← hpoly_disc] at hrhs_pos
    exact pos_of_mul_pos_right hrhs_pos (sq_nonneg _)
  exact ⟨hdet_pos, htr_neg, hdisc_pos⟩

end

end Papers.arxiv_2603_02036
