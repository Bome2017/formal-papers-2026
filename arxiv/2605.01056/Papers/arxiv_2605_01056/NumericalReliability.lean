module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.BooleanDeMorgan

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Numerical Reliability of Logistic vs. Hill Boolean-Derived ODE Systems

Formalizes Sections 4.1–4.5 (`sec:numerical_comparison`) of `arXiv:2605.01056v2`:
Boolean minimization invariants and the zero-measure integer-exponent property under
`U(1, 5)` (`subsec:protocol`, `tab:params`); multi-gene Hill vs. slope-matched logistic
systems (`eq:hill`, `eq:logistic`, `eq:ode_0`); the three Hill failure mechanisms (`0 < n < 1`
partial-derivative blow-up and non-Lipschitzness, `C^⌊n⌋` origin regularity breakdown,
non-integer complex branch corruption, odd-exponent negativity) and failure of the ad-hoc Hill
patches (`hillPosClamped`, `|x|^n`, post-step `clampNonneg`, input/output offsets, exponent
rounding) (`sec:hill_pathologies_empirical`, `sec:general_failure`); global `C^∞` smoothness
and Lipschitz continuity for slope-matched multi-gene logistic ODEs (`sec:logistic_stability`,
`sec:general_failure`); and the `tab:params` counterexample to the unguarded ceiling claim.

## Main declarations

- `propFormula_semEquiv_or_and_self`, `propFormula_semEquiv_or_neg_self`,
  `propFormula_semEquiv_disjList_replicate`, `additive_replicate_gt_one`,
  `deMorganPhi_disjList_replicate`: Boolean minimization invariants (`PropositionalLogic.SemEquiv`)
  and duplicate-clause inflation vs. De Morgan boundedness.
- `cooperativity_fixed_mem_Ioo_and_not_int`, `volume_restrict_Ioo_int_eq_zero`: non-integrality
  of `3.50918` and Lebesgue-null probability of integer exponents.
- `hillEval`, `multiGeneHillField`, `matchedLam`, `multiGeneLogisticMatchedField`:
  multi-gene Hill and slope-matched logistic ODE vector fields.
- `not_locallyLipschitz_multiGeneHillField_zero`,
  `tendsto_deriv_multiGeneHillField_atTop_of_lt_one`, `contDiffOn_multiGeneHillField_of_le`,
  `not_contDiffWithinAt_multiGeneHillField_zero`, `complexHillPos_im_ne_zero_of_neg_of_not_int`:
  Hill origin regularity breakdown and non-integer complex branch corruption.
- `not_differentiableAt_hillPos_clamp_zero`, `hillPosClamped`, `monotone_hillPosClamped`,
  `contDiff_hillPosClamped_of_lt`, `not_contDiffWithinAt_hillPosClamped_zero`, `hillPosAbs`,
  `not_monotone_hillPosAbs`, `clampNonneg`, `not_differentiableAt_clampNonneg`,
  `hillPos_inputOffset_props`, `hillPos_outputOffset_exceeds_one`,
  `hillCritAlpha_example_rounding_shift`: failure of the ad-hoc Hill patches.
- `lipschitzWith_multiGeneLogisticMatchedField`, `contDiff_multiGeneLogisticMatchedField`,
  `deMorganPhi_matchedLam_mem_Icc`, `multiGeneFlow_tabParams_unguarded_ceiling_false`:
  global smoothness/Lipschitz bounds and the `tab:params` unguarded-ceiling counterexample.

## Source correspondence

- `paper2.tex`: `sec:numerical_comparison`,
  `subsec:protocol`, `tab:params`, `eq:hill`, `eq:logistic`, `sec:hill_pathologies_empirical`,
  `sec:logistic_stability`, `sec:general_failure`.

## Formalization Notes

- **Section 4.1.2 (`paper2.tex`, line 1243)**: The paper writes *"By construction, all variables
  satisfy `x_i(t) ≤ κ_i / γ_i` for all `t ≥ 0`."* As in Proposition 4.1(i) (`paper2.tex`, line
  1590), where the paper uses the sharp ceiling `b_i = max {x_{0,i}, κ_i / γ_i}`, this bound
  requires the initial-box condition `x_i(0) ≤ κ_i / γ_i`. Table 1 (`tab:params`, lines 1278–1282)
  allows `κ_i ∈ [53.2, 99.6]`, `γ_i ∈ [0.28, 1.98]`, and `x_i(0) ∈ [0.47, 99.3]`, yielding
  `x_i(0) = 99.3 > 53.2 / 1.98 = κ_i / γ_i` (`multiGeneFlow_tabParams_unguarded_ceiling_false`).
  See `BooleanDeMorgan.lean` (`multiGeneFlow_le_sharp_ceiling`, `multiGeneFlow_box_invariant`,
  `multiGeneFlow_max_box_invariant`) for the sharp unconditional bound and invariant boxes.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function PropositionalLogic Real Set
open scoped NNReal Topology ContDiff

/-! ### 1. Boolean Minimization Invariants and Zero-Measure Integer Exponents -/

/-- Boolean absorption `C ∨ (C ∧ D) ≡ C`. -/
theorem propFormula_semEquiv_or_and_self {V : Type*} (C D : PropFormula V) :
    SemEquiv (.or C (.and C D)) C :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> cases hD : eval b D <;> simp [hC, hD]

/-- Dual Boolean absorption `C ∧ (C ∨ D) ≡ C`. -/
theorem propFormula_semEquiv_and_or_self {V : Type*} (C D : PropFormula V) :
    SemEquiv (.and C (.or C D)) C :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> cases hD : eval b D <;> simp [hC, hD]

/-- Excluded middle `C ∨ ¬ C ≡ ⊤`. -/
theorem propFormula_semEquiv_or_neg_self {V : Type*} (C : PropFormula V) :
    SemEquiv (.or C (.neg C)) .top :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

/-- Contradiction `C ∧ ¬ C ≡ ⊥`. -/
theorem propFormula_semEquiv_and_neg_self {V : Type*} (C : PropFormula V) :
    SemEquiv (.and C (.neg C)) .bot :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

/-- Constant propagation `C ∨ ⊤ ≡ ⊤`, `⊤ ∨ C ≡ ⊤`, `C ∨ ⊥ ≡ C`, `C ∧ ⊥ ≡ ⊥`, `⊥ ∧ C ≡ ⊥`, and
`C ∧ ⊤ ≡ C`. -/
theorem propFormula_semEquiv_or_top {V : Type*} (C : PropFormula V) :
    SemEquiv (.or C .top) .top :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

theorem propFormula_semEquiv_top_or {V : Type*} (C : PropFormula V) :
    SemEquiv (.or .top C) .top :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

theorem propFormula_semEquiv_or_bot {V : Type*} (C : PropFormula V) :
    SemEquiv (.or C .bot) C :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

theorem propFormula_semEquiv_and_bot {V : Type*} (C : PropFormula V) :
    SemEquiv (.and C .bot) .bot :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

theorem propFormula_semEquiv_bot_and {V : Type*} (C : PropFormula V) :
    SemEquiv (.and .bot C) .bot :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

theorem propFormula_semEquiv_and_top {V : Type*} (C : PropFormula V) :
    SemEquiv (.and C .top) C :=
  semEquiv_iff_eval.mpr fun b ↦ by cases hC : eval b C <;> simp [hC]

/-- Disjunction of `k ≥ 1` duplicate copies of `C` is semantically equivalent to `C`. -/
theorem propFormula_semEquiv_disjList_replicate {V : Type*} (C : PropFormula V)
    {k : ℕ} (hk : 1 ≤ k) :
    SemEquiv (disjList (List.replicate k C)) C := by
  rw [semEquiv_iff_eval]
  intro b
  apply Bool.eq_iff_iff.mpr
  rw [eval_disjList_eq_true_iff]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rw [List.mem_replicate] at hφ
    exact hφ.2 ▸ hev
  · intro hev
    exact ⟨C, List.mem_replicate.mpr ⟨by omega, rfl⟩, hev⟩

/-- Naive additive sum over `k` duplicate copies of `C` equals `k * Φ(C)`. -/
theorem additive_replicate_sum_eq {V : Type*} (θ lam : V → ℝ) (C : PropFormula V) (x : V → ℝ)
    (k : ℕ) :
    (∑ _ ∈ Finset.range k, deMorganPhi θ lam C x) = (k : ℝ) * deMorganPhi θ lam C x := by
  simp

/-- When `1 / k < Φ(C)` (`k ≥ 1`), naive additive summation over `k` copies exceeds `1`. -/
theorem additive_replicate_gt_one {V : Type*} (θ lam : V → ℝ) (C : PropFormula V) (x : V → ℝ)
    {k : ℕ} (hk : 0 < k) (hC : (k : ℝ)⁻¹ < deMorganPhi θ lam C x) :
    1 < ∑ _ ∈ Finset.range k, deMorganPhi θ lam C x := by
  rw [additive_replicate_sum_eq]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simpa [mul_inv_cancel₀ hkpos.ne'] using mul_lt_mul_of_pos_left hC hkpos

/-- For `k ≥ 2` duplicate copies of `.top`, additive summation equals `k > 1`. -/
theorem additive_replicate_top_gt_one {V : Type*} (θ lam : V → ℝ) (x : V → ℝ)
    {k : ℕ} (hk : 2 ≤ k) :
    (∑ _ ∈ Finset.range k, deMorganPhi θ lam (.top : PropFormula V) x) = (k : ℝ) ∧
      1 < ∑ _ ∈ Finset.range k, deMorganPhi θ lam (.top : PropFormula V) x := by
  rw [additive_replicate_sum_eq, deMorganPhi_top, mul_one]
  exact ⟨rfl, by exact_mod_cast (by omega : 1 < k)⟩

/-- De Morgan `disjList` of `k` copies of `C` equals `1 - (1 - Φ(C))^k` and stays in `[0, 1]`. -/
theorem deMorganPhi_disjList_replicate {V : Type*} (θ lam : V → ℝ) (C : PropFormula V)
    (x : V → ℝ) (k : ℕ) :
    deMorganPhi θ lam (disjList (List.replicate k C)) x =
      1 - (1 - deMorganPhi θ lam C x) ^ k := by
  rw [deMorganPhi_disjList, List.map_replicate, List.prod_replicate]

theorem deMorganPhi_disjList_replicate_mem_Icc {V : Type*} (θ lam : V → ℝ) (C : PropFormula V)
    (x : V → ℝ) (k : ℕ) :
    deMorganPhi θ lam (disjList (List.replicate k C)) x ∈ Set.Icc (0 : ℝ) 1 :=
  deMorganPhi_mem_Icc θ lam _ x

/-- The fixed cooperativity exponent `3.50918` lies strictly in `(3, 4)` and is non-integer. -/
theorem cooperativity_fixed_mem_Ioo_and_not_int :
    (3.50918 : ℝ) ∈ Set.Ioo (3 : ℝ) 4 ∧ ¬ ∃ m : ℤ, (3.50918 : ℝ) = m := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨m, hm⟩
  have h1 : (3 : ℤ) < m := by exact_mod_cast (by linarith : (3 : ℝ) < (m : ℝ))
  have h2 : m < (4 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (4 : ℝ))
  omega

/-- The set of integer real numbers has zero Lebesgue measure. -/
theorem volume_int_eq_zero :
    MeasureTheory.volume {n : ℝ | ∃ m : ℤ, n = m} = 0 := by
  have hEq : {n : ℝ | ∃ m : ℤ, n = m} = Set.range (Int.cast : ℤ → ℝ) := by
    ext n; simp [eq_comm]
  rw [hEq]
  exact (Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero MeasureTheory.volume

/-- Under the continuous uniform draw distribution on `(1, 5)`, drawing an integer cooperativity
exponent has Lebesgue measure zero. -/
theorem volume_restrict_Ioo_int_eq_zero :
    MeasureTheory.volume.restrict (Set.Ioo (1 : ℝ) 5) {n : ℝ | ∃ m : ℤ, n = m} = 0 :=
  le_antisymm
    ((MeasureTheory.Measure.restrict_le_self _).trans volume_int_eq_zero.le)
    bot_le

/-! ### 2. Multi-Gene Hill vs. Slope-Matched Logistic Systems -/

/-- Recursive De Morgan evaluation of a propositional regulatory formula with Hill kernels
`hillPos`. -/
noncomputable def hillEval {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ : PropFormula V) : ℝ :=
  deMorganEval (fun j ↦ hillPos (θ j) n (x j)) φ

theorem hillEval_def {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ : PropFormula V) :
    hillEval θ n x φ = deMorganEval (fun j ↦ hillPos (θ j) n (x j)) φ := by rfl

@[simp]
theorem hillEval_bot {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) :
    hillEval θ n x .bot = 0 :=
  deMorganEval_bot _

@[simp]
theorem hillEval_top {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) :
    hillEval θ n x .top = 1 :=
  deMorganEval_top _

@[simp]
theorem hillEval_var {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (j : V) :
    hillEval θ n x (.var j) = hillPos (θ j) n (x j) :=
  deMorganEval_var _ j

@[simp]
theorem hillEval_neg {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ : PropFormula V) :
    hillEval θ n x (.neg φ) = 1 - hillEval θ n x φ :=
  deMorganEval_neg _ φ

@[simp]
theorem hillEval_and {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ ψ : PropFormula V) :
    hillEval θ n x (.and φ ψ) = hillEval θ n x φ * hillEval θ n x ψ :=
  deMorganEval_and _ φ ψ

@[simp]
theorem hillEval_or {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ ψ : PropFormula V) :
    hillEval θ n x (.or φ ψ) =
      1 - (1 - hillEval θ n x φ) * (1 - hillEval θ n x ψ) :=
  deMorganEval_or _ φ ψ

/-- On `[0, ∞)` with `θ j > 0`, `hillEval` on a negative literal reduces to `hillNeg`. -/
theorem hillEval_regNegLit {V : Type*} {θ : V → ℝ} {n : ℝ} {x : V → ℝ} {j : V}
    (hθ : 0 < θ j) (hx : 0 ≤ x j) :
    hillEval θ n x (regNegLit j) = hillNeg (θ j) n (x j) := by
  rw [regNegLit_def, hillEval_neg, hillEval_var, hillNeg_eq_one_sub_hillPos hθ hx]

/-- On `[0, ∞)^V` with positive thresholds, `hillEval` remains in `[0, 1]`. -/
theorem hillEval_mem_Icc {V : Type*} {θ : V → ℝ} (hθ : ∀ j, 0 < θ j) (n : ℝ)
    {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) (φ : PropFormula V) :
    hillEval θ n x φ ∈ Set.Icc (0 : ℝ) 1 :=
  deMorganEval_mem_Icc (fun j ↦ ⟨hillPos_nonneg (hθ j) (hx j), (hillPos_lt_one (hθ j) (hx j)).le⟩)
    φ

/-- Multi-gene Hill ODE vector field. -/
noncomputable def multiGeneHillField {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) (x : V → ℝ) : V → ℝ :=
  fun i ↦ κ i * hillEval θ n x (rules i) - γ i * x i

theorem multiGeneHillField_def {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) :
    multiGeneHillField κ γ θ n rules =
      fun x i ↦ κ i * hillEval θ n x (rules i) - γ i * x i := by rfl

@[simp]
theorem multiGeneHillField_apply {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) (x : V → ℝ) (i : V) :
    multiGeneHillField κ γ θ n rules x i = κ i * hillEval θ n x (rules i) - γ i * x i := by rfl

/-- Slope-matched logistic steepness `λ_i = n / θ_i`. -/
noncomputable def matchedLam {V : Type*} (n : ℝ) (θ : V → ℝ) (i : V) : ℝ := n / θ i

theorem matchedLam_def {V : Type*} (n : ℝ) (θ : V → ℝ) :
    matchedLam n θ = fun i ↦ n / θ i := by rfl

@[simp]
theorem matchedLam_apply {V : Type*} (n : ℝ) (θ : V → ℝ) (i : V) :
    matchedLam n θ i = n / θ i := by rfl

/-- Multi-gene logistic ODE vector field under the slope matching `λ_i = n / θ_i`. -/
noncomputable def multiGeneLogisticMatchedField {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) : (V → ℝ) → (V → ℝ) :=
  multiGeneField κ γ θ (matchedLam n θ) rules

theorem multiGeneLogisticMatchedField_def {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) :
    multiGeneLogisticMatchedField κ γ θ n rules =
      multiGeneField κ γ θ (matchedLam n θ) rules := by rfl

@[simp]
theorem multiGeneLogisticMatchedField_apply {V : Type*} (κ γ θ : V → ℝ) (n : ℝ)
    (rules : V → PropFormula V) (x : V → ℝ) (i : V) :
    multiGeneLogisticMatchedField κ γ θ n rules x i =
      κ i * deMorganPhi θ (matchedLam n θ) (rules i) x - γ i * x i := by
  rw [multiGeneLogisticMatchedField_def, multiGeneField_apply]

/-- Threshold slope matching for activation: `f⁺'(θ_j) = h⁺'(θ_j)` when `λ_j = n / θ_j`. -/
theorem deriv_logisticPos_matchedLam_at_threshold {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V}
    (hθ : 0 < θ j) :
    deriv (logisticPos (θ j) (matchedLam n θ j)) (θ j) = deriv (hillPos (θ j) n) (θ j) :=
  (slope_match_iff hθ).mpr (matchedLam_apply n θ j)

/-- Threshold slope matching for repression: `f⁻'(θ_j) = h⁻'(θ_j)` when `λ_j = n / θ_j`. -/
theorem deriv_logisticNeg_matchedLam_at_threshold {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V}
    (hθ : 0 < θ j) :
    deriv (logisticNeg (θ j) (matchedLam n θ j)) (θ j) = deriv (hillNeg (θ j) n) (θ j) :=
  (slope_match_neg_iff hθ).mpr (matchedLam_apply n θ j)

/-- Strictly positive basal expression at zero under slope matching:
`f⁺(0; θ_j, n / θ_j) = (1 + exp n)⁻¹ > 0 = h⁺(0; θ_j, n)`. -/
theorem logisticPos_matchedLam_zero {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V} (hθ : 0 < θ j) :
    logisticPos (θ j) (matchedLam n θ j) 0 = (1 + Real.exp n)⁻¹ ∧
      0 < logisticPos (θ j) (matchedLam n θ j) 0 := by
  refine ⟨?_, logisticPos_pos _ _ _⟩
  rw [logisticPos_zero, matchedLam_apply, div_mul_cancel₀ _ hθ.ne']

theorem hillPos_zero_lt_logisticPos_matchedLam_zero {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V}
    (hθ : 0 < θ j) (hn : 0 < n) :
    hillPos (θ j) n 0 = 0 ∧ hillPos (θ j) n 0 < logisticPos (θ j) (matchedLam n θ j) 0 := by
  rw [hillPos_zero (θ j) hn]
  exact ⟨rfl, (logisticPos_matchedLam_zero hθ).2⟩

/-- Uniform derivative bound `|f⁺'(x; θ_j, n / θ_j)| ≤ |n| / (4 * θ_j)` for `0 < θ_j`. -/
theorem abs_deriv_logisticPos_matchedLam_le {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V}
    (hθ : 0 < θ j) (x : ℝ) :
    |deriv (logisticPos (θ j) (matchedLam n θ j)) x| ≤ |n| / (4 * θ j) := by
  refine (abs_deriv_logisticPos_le (θ j) (matchedLam n θ j) x).trans_eq ?_
  rw [matchedLam_apply, abs_div, abs_of_pos hθ]
  ring

/-- Uniform derivative bound `|f⁻'(x; θ_j, n / θ_j)| ≤ |n| / (4 * θ_j)` for `0 < θ_j`. -/
theorem abs_deriv_logisticNeg_matchedLam_le {V : Type*} {θ : V → ℝ} {n : ℝ} {j : V}
    (hθ : 0 < θ j) (x : ℝ) :
    |deriv (logisticNeg (θ j) (matchedLam n θ j)) x| ≤ |n| / (4 * θ j) := by
  refine (abs_deriv_logisticNeg_le (θ j) (matchedLam n θ j) x).trans_eq ?_
  rw [matchedLam_apply, abs_div, abs_of_pos hθ]
  ring

/-! ### 3. Hill Numerical Pathologies and Breakdown of the Four Ad-Hoc Patches -/

/-- Mechanism 2 (`k = 0`): for `0 < n < 1`, any active positive literal dependency renders
`multiGeneHillField` not locally Lipschitz on any right neighborhood of `0`. -/
theorem not_locallyLipschitz_multiGeneHillField_zero {V : Type*} [Fintype V] {κ γ θ : V → ℝ}
    {n : ℝ} {rules : V → PropFormula V} {i j : V} (hrule : rules i = .var j) (hκ : κ i ≠ 0)
    (hθ : 0 < θ j) (hn0 : 0 < n) (hn1 : n < 1) :
    ¬ ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (multiGeneHillField κ γ θ n rules)
        {x : V → ℝ | ∀ v, x v ∈ Set.Ico (0 : ℝ) r} := by
  classical
  rintro ⟨r, hr, L, hL⟩
  let e : ℝ → V → ℝ := fun t v ↦ if v = j then t else 0
  have he_mem : ∀ t ∈ Set.Ico (0 : ℝ) r, e t ∈ {x : V → ℝ | ∀ v, x v ∈ Set.Ico (0 : ℝ) r} := by
    intro t ht v
    by_cases hv : v = j
    · simpa [e, hv] using ht
    · simp [e, hv, hr]
  have he_dist : ∀ t₁ t₂ : ℝ, dist (e t₁) (e t₂) ≤ dist t₁ t₂ := fun t₁ t₂ ↦ by
    rw [dist_pi_le_iff dist_nonneg]
    intro v
    by_cases hv : v = j
    · simp [e, hv]
    · simp [e, hv]
  let L' : ℝ≥0 := ‖(κ i)⁻¹‖₊ * (L + ‖γ i‖₊)
  have hLipHill : LipschitzOnWith L' (hillPos (θ j) n) (Set.Ico (0 : ℝ) r) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hpi := hL.dist_le_mul (e t₁) (he_mem t₁ ht₁) (e t₂) (he_mem t₂ ht₂)
    have hcoord : dist (multiGeneHillField κ γ θ n rules (e t₁) i)
        (multiGeneHillField κ γ θ n rules (e t₂) i) ≤ (L : ℝ) * dist t₁ t₂ :=
      (dist_le_pi_dist _ _ i).trans
        (hpi.trans (mul_le_mul_of_nonneg_left (he_dist t₁ t₂) L.coe_nonneg))
    have hdiff : hillPos (θ j) n t₁ - hillPos (θ j) n t₂ =
        (κ i)⁻¹ * ((multiGeneHillField κ γ θ n rules (e t₁) i -
            multiGeneHillField κ γ θ n rules (e t₂) i) +
          γ i * (e t₁ i - e t₂ i)) := by
      simp only [multiGeneHillField_apply, hrule, hillEval_var, e, ↓reduceIte]
      field_simp [hκ]
      ring
    have h_e_i : dist (e t₁ i) (e t₂ i) ≤ dist t₁ t₂ := by
      by_cases hij : i = j
      · simp [e, hij]
      · simp [e, hij]
    rw [Real.dist_eq, hdiff, abs_mul]
    have htri : |(multiGeneHillField κ γ θ n rules (e t₁) i -
          multiGeneHillField κ γ θ n rules (e t₂) i) + γ i * (e t₁ i - e t₂ i)| ≤
        ((L : ℝ) + |γ i|) * dist t₁ t₂ := by
      have h1 : |multiGeneHillField κ γ θ n rules (e t₁) i -
          multiGeneHillField κ γ θ n rules (e t₂) i| ≤ (L : ℝ) * dist t₁ t₂ := by
        rw [← Real.dist_eq]
        exact hcoord
      have h2 : |γ i * (e t₁ i - e t₂ i)| ≤ |γ i| * dist t₁ t₂ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact h_e_i) (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith)
    calc |(κ i)⁻¹| * |(multiGeneHillField κ γ θ n rules (e t₁) i -
            multiGeneHillField κ γ θ n rules (e t₂) i) + γ i * (e t₁ i - e t₂ i)|
        ≤ |(κ i)⁻¹| * (((L : ℝ) + |γ i|) * dist t₁ t₂) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = (L' : ℝ) * dist t₁ t₂ := by
          simp only [L', NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
          ring
  exact not_locallyLipschitz_hillPos_zero hθ hn0 hn1 ⟨r, hr, L', hLipHill⟩

/-- For `(k : ℝ) ≤ n` and positive thresholds, `hillEval θ n · φ` is `C^k` on `[0, ∞)^V`. -/
theorem contDiffOn_hillEval_of_le {V : Type*} [Fintype V] {θ : V → ℝ} (hθ : ∀ v, 0 < θ v)
    {n : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ n) (φ : PropFormula V) :
    ContDiffOn ℝ k (fun x : V → ℝ ↦ hillEval θ n x φ) {x : V → ℝ | ∀ v, 0 ≤ x v} := by
  induction φ with
  | bot =>
    simpa only [hillEval_bot] using
      (contDiffOn_const : ContDiffOn ℝ k (fun _ : V → ℝ ↦ (0 : ℝ)) _)
  | top =>
    simpa only [hillEval_top] using
      (contDiffOn_const : ContDiffOn ℝ k (fun _ : V → ℝ ↦ (1 : ℝ)) _)
  | var j =>
    have hcomp : ContDiffOn ℝ k (fun x : V → ℝ ↦ hillPos (θ j) n (x j))
        {x : V → ℝ | ∀ v, 0 ≤ x v} :=
      (contDiffOn_hillPos_of_le (hθ j) hk).comp
        (contDiff_apply ℝ (fun _ : V ↦ ℝ) j).contDiffOn
        (fun x (hx : x ∈ {x : V → ℝ | ∀ v, 0 ≤ x v}) ↦ hx j)
    simpa only [hillEval_var] using hcomp
  | neg _ ih =>
    simpa only [hillEval_neg] using contDiffOn_const.sub ih
  | and _ _ ihφ ihψ =>
    simpa only [hillEval_and] using ihφ.mul ihψ
  | or _ _ ihφ ihψ =>
    simpa only [hillEval_or] using
      contDiffOn_const.sub ((contDiffOn_const.sub ihφ).mul (contDiffOn_const.sub ihψ))

/-- For `(k : ℝ) ≤ n` and positive thresholds, `multiGeneHillField` is `C^k` on `[0, ∞)^V`. -/
theorem contDiffOn_multiGeneHillField_of_le {V : Type*} [Fintype V] (κ γ : V → ℝ) {θ : V → ℝ}
    (hθ : ∀ v, 0 < θ v) {n : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ n) (rules : V → PropFormula V) :
    ContDiffOn ℝ k (multiGeneHillField κ γ θ n rules) {x : V → ℝ | ∀ v, 0 ≤ x v} := by
  rw [multiGeneHillField_def, contDiffOn_pi]
  intro i
  exact (contDiffOn_const.mul (contDiffOn_hillEval_of_le hθ hk (rules i))).sub
    (contDiffOn_const.mul (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).contDiffOn)

/-- Mechanism 2 (`n ∈ (k, k + 1)`): `multiGeneHillField` fails to be `C^{k+1}` on `[0, ∞)` at `0`
along any active positive literal coordinate. -/
theorem not_contDiffWithinAt_multiGeneHillField_zero {V : Type*} [DecidableEq V]
    {κ γ θ : V → ℝ} {n : ℝ} {rules : V → PropFormula V} {i j : V} {k : ℕ}
    (hrule : rules i = .var j) (hκ : κ i ≠ 0) (hθ : 0 < θ j)
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) :
    ¬ ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ multiGeneHillField κ γ θ n rules (Pi.single j t) i) (Set.Ici 0) 0 := by
  intro hcd
  have hlin : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ γ i * (Pi.single j t : V → ℝ) i) (Set.Ici 0) 0 := by
    by_cases hij : i = j
    · simpa [hij] using (contDiffWithinAt_const.mul contDiffWithinAt_id :
        ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ γ i * t) (Set.Ici 0) 0)
    · simpa [Pi.single_apply, hij] using
        (contDiffWithinAt_const : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) 0)
  have hscaled : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ κ i * hillPos (θ j) n t) (Set.Ici 0) 0 := by
    have hsum := hcd.add hlin
    have heq : (fun t : ℝ ↦ multiGeneHillField κ γ θ n rules (Pi.single j t) i +
        γ i * (Pi.single j t : V → ℝ) i) = fun t : ℝ ↦ κ i * hillPos (θ j) n t := by
      ext t
      simp [multiGeneHillField_apply, hrule, Pi.single_eq_same]
    rwa [heq] at hsum
  have hhill : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPos (θ j) n) (Set.Ici 0) 0 := by
    have hmul : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ (κ i)⁻¹ * (κ i * hillPos (θ j) n t)) (Set.Ici 0) 0 :=
      contDiffWithinAt_const.mul hscaled
    have heq : (fun t : ℝ ↦ (κ i)⁻¹ * (κ i * hillPos (θ j) n t)) = hillPos (θ j) n := by
      ext t
      rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rwa [heq] at hmul
  exact not_contDiffWithinAt_hillPos_zero hθ hnlo hnhi hhill

/-- Exact `C^3` vs. `C^4`-failure instantiation at the experiment parameter `n = 3.50918`. -/
theorem contDiffOn_multiGeneHillField_example {V : Type*} [Fintype V] (κ γ : V → ℝ)
    {θ : V → ℝ} (hθ : ∀ v, 0 < θ v) (rules : V → PropFormula V) :
    ContDiffOn ℝ (3 : ℕ) (multiGeneHillField κ γ θ 3.50918 rules) {x : V → ℝ | ∀ v, 0 ≤ x v} :=
  contDiffOn_multiGeneHillField_of_le κ γ hθ (k := 3) (by norm_num) rules

theorem not_contDiffWithinAt_multiGeneHillField_example_zero {V : Type*} [DecidableEq V]
    {κ γ θ : V → ℝ} {rules : V → PropFormula V} {i j : V}
    (hrule : rules i = .var j) (hκ : κ i ≠ 0) (hθ : 0 < θ j) :
    ¬ ContDiffWithinAt ℝ (4 : ℕ)
        (fun t : ℝ ↦ multiGeneHillField κ γ θ 3.50918 rules (Pi.single j t) i) (Set.Ici 0) 0 := by
  simpa using not_contDiffWithinAt_multiGeneHillField_zero hrule hκ hθ (k := 3)
    (by norm_num) (by norm_num)

/-- Complex-valued Hill activation function `z ^ n / (θ ^ n + z ^ n)` under the principal
complex power branch (complex branch-cut mechanism for non-integer exponents). -/
noncomputable def complexHillPos (θ n : ℝ) (z : ℂ) : ℂ :=
  z ^ (n : ℂ) / ((θ : ℂ) ^ (n : ℂ) + z ^ (n : ℂ))

theorem complexHillPos_def (θ n : ℝ) :
    complexHillPos θ n = fun z : ℂ ↦ z ^ (n : ℂ) / ((θ : ℂ) ^ (n : ℂ) + z ^ (n : ℂ)) := by rfl

@[simp]
theorem complexHillPos_apply (θ n : ℝ) (z : ℂ) :
    complexHillPos θ n z = z ^ (n : ℂ) / ((θ : ℂ) ^ (n : ℂ) + z ^ (n : ℂ)) := by rfl

/-- On `[0, ∞)` with `0 ≤ θ`, `complexHillPos` agrees with the real `hillPos`. -/
theorem complexHillPos_ofReal_of_nonneg {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (n : ℝ) :
    complexHillPos θ n (x : ℂ) = ((hillPos θ n x : ℝ) : ℂ) := by
  rw [complexHillPos_apply, hillPos_def, Complex.ofReal_div, Complex.ofReal_add,
    ← Complex.ofReal_cpow hθ, ← Complex.ofReal_cpow hx]

/-- Mechanism 1: for any `θ > 0`, negative concentration `x < 0`, and non-integer exponent
`n ∉ ℤ`, the complex denominator is nonzero and `complexHillPos θ n x` has strictly nonzero
imaginary part. -/
theorem complexHillPos_im_ne_zero_of_neg_of_not_int {θ n x : ℝ} (hθ : 0 < θ) (hx : x < 0)
    (hn : ¬ ∃ m : ℤ, n = m) :
    ((θ : ℂ) ^ (n : ℂ) + (x : ℂ) ^ (n : ℂ) ≠ 0) ∧ (complexHillPos θ n (x : ℂ)).im ≠ 0 := by
  set r : ℝ := θ ^ n
  have hr : 0 < r := Real.rpow_pos_of_pos hθ n
  have hθc : (θ : ℂ) ^ (n : ℂ) = (r : ℂ) := (Complex.ofReal_cpow hθ.le n).symm
  set w : ℂ := (x : ℂ) ^ (n : ℂ)
  have hw_im : w.im ≠ 0 := complex_cpow_im_ne_zero_of_neg_of_not_int hx hn
  have hden_im : ((r : ℂ) + w).im ≠ 0 := by simpa using hw_im
  have hden_ne : (θ : ℂ) ^ (n : ℂ) + w ≠ 0 := by
    rw [hθc]
    intro h0
    exact hden_im (by rw [h0]; rfl)
  refine ⟨hden_ne, ?_⟩
  rw [complexHillPos_apply, hθc, Complex.div_im, ← sub_div]
  have hnum_eq : w.im * ((r : ℂ) + w).re - w.re * ((r : ℂ) + w).im = r * w.im := by
    simp; ring
  have hnsq : 0 < Complex.normSq ((r : ℂ) + w) := Complex.normSq_pos.mpr (hθc ▸ hden_ne)
  change (w.im * ((r : ℂ) + w).re - w.re * ((r : ℂ) + w).im) / Complex.normSq ((r : ℂ) + w) ≠ 0
  rw [hnum_eq]
  exact div_ne_zero (mul_ne_zero hr.ne' hw_im) hnsq.ne'

/-- Complex branch corruption instantiated at the simulation exponent `n = 3.50918`. -/
theorem complexHillPos_im_ne_zero_example {θ x : ℝ} (hθ : 0 < θ) (hx : x < 0) :
    ((θ : ℂ) ^ ((3.50918 : ℝ) : ℂ) + (x : ℂ) ^ ((3.50918 : ℝ) : ℂ) ≠ 0) ∧
      (complexHillPos θ 3.50918 (x : ℂ)).im ≠ 0 :=
  complexHillPos_im_ne_zero_of_neg_of_not_int hθ hx cooperativity_fixed_mem_Ioo_and_not_int.2

/-- Odd integer exponents yield negative values `hillPos θ k x ∉ [0, 1]` on `(-θ, 0)`. -/
theorem hillPos_not_mem_Icc_of_odd_of_neg {θ x : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : Odd k)
    (hx_lo : -θ < x) (hx_hi : x < 0) :
    hillPos θ (k : ℝ) x < 0 ∧ hillPos θ (k : ℝ) x ∉ Set.Icc (0 : ℝ) 1 := by
  have hneg := hillPos_neg_of_odd_of_neg hθ hk hx_lo hx_hi
  exact ⟨hneg, fun hm ↦ not_lt_of_ge hm.1 hneg⟩

/-- State-clamping patch: clamping `x ↦ max x 0` creates a derivative corner at `x = 0`
(even for `n = 1`), destroying differentiability at `0`. -/
theorem not_differentiableAt_hillPos_clamp_zero {θ : ℝ} (hθ : 0 < θ) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ hillPos θ 1 (max x 0)) 0 := by
  intro hdiff
  set f : ℝ → ℝ := fun x ↦ hillPos θ 1 (max x 0)
  have hf0 : f 0 = 0 := by simp [f, hillPos_zero θ one_pos]
  have hslope := hdiff.hasDerivAt.tendsto_slope_zero
  have hleft_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 (deriv f 0)) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  have hleft_eq : (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[<] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < 0 := ht
    simp [f, hf0, max_eq_right hlt.le, hillPos_zero θ one_pos]
  have hderiv0 : deriv f 0 = 0 := by
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] 0) (𝓝 0) := tendsto_const_nhds
    exact tendsto_nhds_unique hleft_tend (h0.congr' hleft_eq.symm)
  have hright_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hright_eq : (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (θ + t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt : 0 < t := ht
    have hden : θ + t ≠ 0 := (add_pos hθ hgt).ne'
    rw [zero_add, hf0, sub_zero, smul_eq_mul]
    simp only [f, max_eq_left hgt.le, hillPos_def, Real.rpow_one]
    field_simp [hgt.ne', hden]
  have hlim_inv : Tendsto (fun t : ℝ ↦ (θ + t)⁻¹) (𝓝[>] 0) (𝓝 θ⁻¹) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (θ + t)⁻¹) 0 :=
      ((continuousAt_const.add continuousAt_id).inv₀ (by simpa using hθ.ne'))
    simpa using hc.continuousWithinAt.tendsto
  have hderiv_inv : deriv f 0 = θ⁻¹ :=
    tendsto_nhds_unique hright_tend (hlim_inv.congr' hright_eq.symm)
  exact (inv_pos.mpr hθ).ne' (hderiv_inv.symm.trans hderiv0)

/-- Absolute-value patch: replacement `|x|^n / (θ^n + |x|^n)` makes the Hill
function even and non-monotone across zero. -/
noncomputable def hillPosAbs (θ n x : ℝ) : ℝ :=
  |x| ^ n / (θ ^ n + |x| ^ n)

theorem hillPosAbs_def (θ n x : ℝ) :
    hillPosAbs θ n x = |x| ^ n / (θ ^ n + |x| ^ n) := by rfl

@[simp]
theorem hillPosAbs_even (θ n x : ℝ) : hillPosAbs θ n (-x) = hillPosAbs θ n x := by
  simp [hillPosAbs_def]

theorem hillPosAbs_zero (θ : ℝ) {n : ℝ} (hn : 0 < n) : hillPosAbs θ n 0 = 0 := by
  simp [hillPosAbs_def, Real.zero_rpow hn.ne']

theorem not_monotone_hillPosAbs {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    ¬ Monotone (hillPosAbs θ n) := by
  intro hmono
  have h0 : hillPosAbs θ n 0 = 0 := hillPosAbs_zero θ hn
  have hm1 : 0 < hillPosAbs θ n (-1) := by
    rw [hillPosAbs_def, abs_neg, abs_one, Real.one_rpow]
    exact div_pos one_pos (add_pos (Real.rpow_pos_of_pos hθ n) one_pos)
  linarith [hmono (by norm_num : (-1 : ℝ) ≤ 0)]

/-- Input-offset patch: `x ↦ hillPos θ n (x + ε)` introduces positive basal
expression and shifts the half-maximal threshold from `θ` to `θ - ε`. -/
theorem hillPos_inputOffset_props {θ n ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hεθ : ε < θ)
    (hn : 0 < n) :
    0 < hillPos θ n (0 + ε) ∧ hillPos θ n ((θ - ε) + ε) = 2⁻¹ ∧ 2⁻¹ < hillPos θ n (θ + ε) := by
  refine ⟨hillPos_pos_of_pos hθ (by linarith), ?_, ?_⟩
  · rw [sub_add_cancel]
    exact hillPos_at_threshold hθ
  · rw [← hillPos_at_threshold (n := n) hθ, hillPos_def, hillPos_def]
    have hlt : θ ^ n < (θ + ε) ^ n := Real.rpow_lt_rpow hθ.le (by linarith) hn
    have hp1 : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
    have hp2 : 0 < (θ + ε) ^ n := Real.rpow_pos_of_pos (by linarith) n
    rw [div_lt_div_iff₀ (add_pos hp1 hp1) (add_pos hp1 hp2)]
    nlinarith

/-- Output-offset patch: `x ↦ hillPos θ n x + ε` violates `[0, 1]` normalization
and shifts the midpoint value above `1 / 2`. -/
theorem hillPos_outputOffset_exceeds_one {θ n ε : ℝ} (hθ : 0 < θ) (hn : 0 < n) (hε : 0 < ε) :
    hillPos θ n θ + ε = 2⁻¹ + ε ∧ ∃ x ≥ (0 : ℝ), 1 < hillPos θ n x + ε := by
  refine ⟨by rw [hillPos_at_threshold hθ], ?_⟩
  set x : ℝ := (θ ^ n / ε + 1) ^ n⁻¹
  have hbase : 0 < θ ^ n / ε + 1 := by
    have hp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
    positivity
  have hx : 0 ≤ x := (Real.rpow_pos_of_pos hbase _).le
  refine ⟨x, hx, ?_⟩
  have hxn : x ^ n = θ ^ n / ε + 1 := Real.rpow_inv_rpow hbase.le hn.ne'
  have hp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hden : 0 < θ ^ n + x ^ n := by linarith [Real.rpow_nonneg hx n]
  have hfrac : θ ^ n / (θ ^ n + x ^ n) < ε := by
    rw [div_lt_iff₀ hden, hxn]
    have h1 : θ ^ n / ε * ε = θ ^ n := div_mul_cancel₀ _ hε.ne'
    nlinarith
  have hsub : 1 - hillPos θ n x = θ ^ n / (θ ^ n + x ^ n) := by
    rw [hillPos_def, one_sub_div hden.ne', add_sub_cancel_right]
  linarith

private lemma hillCritAlpha_upper_bound :
    (4 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) < 1.76 := by
  have h4eq : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (27 : ℝ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h4lt : (2.275 : ℝ) ^ (4 : ℕ) < ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [h4eq]
    norm_num
  have hpow4 : (2.275 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : 4 ≠ 0)).mp h4lt
  have h1 : (4 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) < 4 / 2.275 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpow4
  exact h1.trans (by norm_num)

/-- Exponent-rounding patch: rounding `n = 3.50918` to `4` shifts the saddle-node bifurcation
threshold `n * c / (n - 1)^((n - 1)/n)` across `α = 1.78`. -/
theorem hillCritAlpha_example_rounding_bounds :
    (4 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) < 1.76 ∧
      1.79 < (3.50918 : ℝ) / (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) := by
  have hupper : (4 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) < 1.76 := hillCritAlpha_upper_bound
  have h251_8 : (2.51 : ℝ) ^ (8 : ℕ) < 1586 := by
    have h2 : (2.51 : ℝ) ^ (2 : ℕ) < 6.31 := by norm_num
    have h4 : (2.51 : ℝ) ^ (4 : ℕ) < 39.82 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact (pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)).trans (by norm_num)
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact (pow_lt_pow_left₀ h4 (by positivity) (by norm_num : 2 ≠ 0)).trans (by norm_num)
  have h196_11 : (1586 : ℝ) < (1.96 : ℝ) ^ (11 : ℕ) := by
    have h2 : (3.84 : ℝ) < (1.96 : ℝ) ^ (2 : ℕ) := by norm_num
    have h4 : (14.74 : ℝ) < (1.96 : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 2 ≠ 0))
    have h8 : (217.2 : ℝ) < (1.96 : ℝ) ^ (8 : ℕ) := by
      rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ h4 (by norm_num) (by norm_num : 2 ≠ 0))
    have h11m : 217.2 * (3.84 * 1.96) <
        (1.96 : ℝ) ^ (8 : ℕ) * ((1.96 : ℝ) ^ (2 : ℕ) * (1.96 : ℝ)) := by gcongr
    rw [show (1.96 : ℝ) ^ (11 : ℕ) = (1.96 : ℝ) ^ (8 : ℕ) * ((1.96 : ℝ) ^ (2 : ℕ) * 1.96) by ring]
    exact lt_trans (by norm_num) h11m
  have hpow11 : (2.51 : ℝ) ^ (8 / 11 : ℝ) < (1.96 : ℝ) := by
    have h11eq : ((2.51 : ℝ) ^ (8 / 11 : ℝ)) ^ (11 : ℕ) = (2.51 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((2.51 : ℝ) ^ (8 / 11 : ℝ)) 11, ← Real.rpow_mul (by norm_num),
        show (8 / 11 : ℝ) * ((11 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h11lt : ((2.51 : ℝ) ^ (8 / 11 : ℝ)) ^ (11 : ℕ) < (1.96 : ℝ) ^ (11 : ℕ) := by
      rw [h11eq]
      exact h251_8.trans h196_11
    exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : 11 ≠ 0)).mp h11lt
  have hmono_exp :
      (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) ≤ (2.50918 : ℝ) ^ (8 / 11 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hmono_base : (2.50918 : ℝ) ^ (8 / 11 : ℝ) < (2.51 : ℝ) ^ (8 / 11 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hden_lt : (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) < 1.96 :=
    (hmono_exp.trans_lt hmono_base).trans hpow11
  have hlower : 1.79 < (3.50918 : ℝ) / (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) := by
    have hpos : 0 < (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (3.50918 : ℝ) / 1.96 <
        (3.50918 : ℝ) / (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) :=
      div_lt_div_of_pos_left (by norm_num) hpos hden_lt
    exact lt_trans (by norm_num) h1
  exact ⟨hupper, hlower⟩

theorem hillCritAlpha_example_rounding_shift :
    (3.50918 : ℝ) / (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) ≠ 4 / (3 : ℝ) ^ (3 / 4 : ℝ) := by
  have ⟨h1, h2⟩ := hillCritAlpha_example_rounding_bounds
  exact ne_of_gt ((h1.trans (by norm_num)).trans h2)

theorem hillCritAlpha_example_crosses_threshold :
    (4 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) < 1.78 ∧
      1.78 < (3.50918 : ℝ) / (2.50918 : ℝ) ^ ((2.50918 : ℝ) / 3.50918) := by
  have ⟨h1, h2⟩ := hillCritAlpha_example_rounding_bounds
  exact ⟨h1.trans (by norm_num), lt_trans (by norm_num) h2⟩

/-! ### 4. Logistic Global `C^∞` / Lipschitz Continuity and Additional `v2` Pathology Analysis -/

/-- Global Lipschitz continuity of `multiGeneLogisticMatchedField` on all of `V → ℝ`. -/
theorem lipschitzWith_multiGeneLogisticMatchedField {V : Type*} [Fintype V]
    (κ γ θ : V → ℝ) (n : ℝ) (rules : V → PropFormula V) :
    LipschitzWith (multiGeneLip κ γ (matchedLam n θ) rules)
      (multiGeneLogisticMatchedField κ γ θ n rules) :=
  lipschitzWith_multiGeneField κ γ θ (matchedLam n θ) rules

/-- Global `C^∞` (`ContDiff ℝ m`, in particular `m = ⊤`) smoothness of
`multiGeneLogisticMatchedField` on all of `V → ℝ` (including negative concentrations). -/
theorem contDiff_multiGeneLogisticMatchedField {V : Type*} [Fintype V]
    (κ γ θ : V → ℝ) (n : ℝ) (rules : V → PropFormula V) {m : WithTop ℕ∞} :
    ContDiff ℝ m (multiGeneLogisticMatchedField κ γ θ n rules) :=
  contDiff_multiGeneField κ γ θ (matchedLam n θ) rules

/-- Under slope matching, `deMorganPhi` stays strictly real and inside `[0, 1]` on all of `V → ℝ`,
including negative states arising from numerical overshoot. -/
theorem deMorganPhi_matchedLam_mem_Icc {V : Type*} (θ : V → ℝ) (n : ℝ) (φ : PropFormula V)
    (x : V → ℝ) :
    deMorganPhi θ (matchedLam n θ) φ x ∈ Set.Icc (0 : ℝ) 1 :=
  deMorganPhi_mem_Icc θ (matchedLam n θ) φ x

/-- Partial-derivative blow-up for `0 < n < 1`: along any active positive literal coordinate
`rules i = .var j`, `∂F_{H,i}/∂x_j → +∞` as `x_j → 0⁺`. -/
theorem tendsto_deriv_multiGeneHillField_atTop_of_lt_one {V : Type*} [DecidableEq V]
    {κ γ θ : V → ℝ} {n : ℝ} {rules : V → PropFormula V} {i j : V}
    (hrule : rules i = .var j) (hκ : 0 < κ i) (hθ : 0 < θ j) (hn0 : 0 < n) (hn1 : n < 1) :
    Tendsto (fun t ↦ deriv (fun s ↦ multiGeneHillField κ γ θ n rules (Pi.single j s) i) t)
      (𝓝[>] 0) atTop := by
  set c : ℝ := if i = j then γ i else 0
  have heq : (fun s : ℝ ↦ multiGeneHillField κ γ θ n rules (Pi.single j s) i) =
      fun s : ℝ ↦ κ i * hillPos (θ j) n s - c * s := by
    ext s; simp only [multiGeneHillField_apply, hrule, hillEval_var, Pi.single_apply]
    by_cases hij : i = j <;> simp [c, hij]
  have hderiv :
      (fun t ↦ deriv (fun s ↦ multiGeneHillField κ γ θ n rules (Pi.single j s) i) t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ κ i * (n * θ j ^ n / (θ j ^ n + t ^ n) ^ 2) * t ^ (n - 1) + (-c) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hd := ((hasDerivAt_hillPos_of_pos (n := n) hθ ht).const_mul (κ i)).sub
      ((hasDerivAt_id t).const_mul c)
    have hval : deriv (fun s : ℝ ↦ κ i * hillPos (θ j) n s - c * s) t =
        κ i * (n * θ j ^ n * t ^ (n - 1) / (θ j ^ n + t ^ n) ^ 2) - c * 1 := hd.deriv
    rw [heq, hval]; ring
  have hpow0 : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hn0.ne'] using (continuousAt_id.rpow_const (Or.inr hn0.le) :
      ContinuousAt (fun t : ℝ ↦ t ^ n) 0).continuousWithinAt.tendsto
  have hden : Tendsto (fun t : ℝ ↦ (θ j ^ n + t ^ n) ^ 2) (𝓝[>] 0) (𝓝 ((θ j ^ n) ^ 2)) := by
    simpa using (tendsto_const_nhds.add hpow0).pow 2
  have hθp : 0 < θ j ^ n := Real.rpow_pos_of_pos hθ n
  have hfac : Tendsto (fun t : ℝ ↦ κ i * (n * θ j ^ n / (θ j ^ n + t ^ n) ^ 2)) (𝓝[>] 0)
      (𝓝 (κ i * (n * θ j ^ n / (θ j ^ n) ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div hden (pow_ne_zero 2 hθp.ne'))
  exact ((hfac.pos_mul_atTop (by positivity)
    (tendsto_rpow_neg_nhdsGT_zero (by linarith))).atTop_add
      (tendsto_const_nhds (x := -c))).congr' hderiv.symm

/-- Domain-clamped Hill activation `h⁺(max x 0; θ, n)`: stays real and monotone on `ℝ`,
yet keeps the absorbing off-state `0` and fails `C^{k+1}` at `0` for `n ∈ (k, k + 1)`. -/
noncomputable def hillPosClamped (θ n x : ℝ) : ℝ := hillPos θ n (max x 0)
theorem hillPosClamped_def (θ n : ℝ) :
    hillPosClamped θ n = fun x : ℝ ↦ hillPos θ n (max x 0) := by rfl
@[simp] theorem hillPosClamped_apply (θ n x : ℝ) :
    hillPosClamped θ n x = hillPos θ n (max x 0) := by rfl
theorem hillPosClamped_zero (θ : ℝ) {n : ℝ} (hn : 0 < n) : hillPosClamped θ n 0 = 0 := by
  rw [hillPosClamped_apply, max_self, hillPos_zero θ hn]

theorem monotone_hillPosClamped {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    Monotone (hillPosClamped θ n) := by
  intro x y hxy; simp only [hillPosClamped_apply, hillPos_def]
  have ha : 0 ≤ max x 0 := le_max_right x 0
  have hpow : (max x 0) ^ n ≤ (max y 0) ^ n := Real.rpow_le_rpow ha (max_le_max hxy le_rfl) hn.le
  have hθp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hθp (Real.rpow_nonneg ha n))
    (add_pos_of_pos_of_nonneg hθp (Real.rpow_nonneg (le_max_right y 0) n))]; nlinarith

theorem not_contDiffWithinAt_hillPosClamped_zero {θ n : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) :
    ¬ ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPosClamped θ n) (Set.Ici 0) 0 := fun h ↦
  not_contDiffWithinAt_hillPos_zero hθ hnlo hnhi
    (h.congr (fun _ hx ↦ by rw [hillPosClamped_apply, max_eq_left hx])
      (by rw [hillPosClamped_apply, max_self]))

theorem not_contDiffAt_hillPosClamped_zero {θ n : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) :
    ¬ ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPosClamped θ n) 0 := fun h ↦
  not_contDiffWithinAt_hillPosClamped_zero hθ hnlo hnhi h.contDiffWithinAt

private lemma hasDerivAt_max_rpow_zero {n : ℝ} (hn : 1 < n) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ n) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t ^ (n - 1)| < c := by
    simpa [Real.dist_eq, Real.zero_rpow hn1.ne'] using Metric.tendsto_nhds.mp
      (continuousAt_id.rpow_const (Or.inr hn1.le) :
        ContinuousAt (fun t : ℝ ↦ t ^ (n - 1)) 0).tendsto c hc
  filter_upwards [hev] with t ht
  rw [zero_add, max_self, Real.zero_rpow (by linarith : n ≠ 0), sub_zero, smul_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt t 0 with hle | hgt
  · rw [max_eq_right hle, Real.zero_rpow (by linarith : n ≠ 0), abs_zero]; positivity
  · rw [max_eq_left hgt.le, abs_of_nonneg (Real.rpow_nonneg hgt.le n), abs_of_pos hgt,
      show t ^ n = t ^ (n - 1) * t by rw [← Real.rpow_add_one hgt.ne', sub_add_cancel]]
    nlinarith [(le_abs_self _).trans ht.le]

private lemma contDiff_max_rpow_of_lt :
    ∀ (k : ℕ) {n : ℝ}, (k : ℝ) < n → ContDiff ℝ k (fun x : ℝ ↦ (max x 0) ^ n)
  | 0, n, hn => by
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by simpa using hn.le)
  | k + 1, n, hn => by
    have hn1 : 1 < n := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos k) hn
    have hderiv_at : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ (max t 0) ^ n) (n * (max x 0) ^ (n - 1)) x := fun x ↦ by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hev : (fun t : ℝ ↦ (max t 0) ^ n) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx] with t ht
          rw [max_eq_right (le_of_lt ht), Real.zero_rpow (by linarith : n ≠ 0)]
        rw [max_eq_right hx.le, Real.zero_rpow (sub_ne_zero.mpr hn1.ne'), mul_zero]
        exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
      · simpa [Real.zero_rpow (sub_ne_zero.mpr hn1.ne')] using hasDerivAt_max_rpow_zero hn1
      · have hev : (fun t : ℝ ↦ (max t 0) ^ n) =ᶠ[𝓝 x] fun t ↦ t ^ n := by
          filter_upwards [Ioi_mem_nhds hx] with t ht; rw [max_eq_left (le_of_lt ht)]
        rw [max_eq_left hx.le]
        exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev
    have ih : ContDiff ℝ k (fun x : ℝ ↦ (max x 0) ^ (n - 1)) :=
      contDiff_max_rpow_of_lt k (by push_cast at hn; linarith)
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hderiv_at x).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
    rw [show deriv (fun t : ℝ ↦ (max t 0) ^ n) = fun x ↦ n * (max x 0) ^ (n - 1) from
      funext fun x ↦ (hderiv_at x).deriv]
    exact contDiff_const.mul ih

/-- When `(k : ℝ) < n`, `hillPosClamped θ n` is globally `C^k` on all of `ℝ`. -/
theorem contDiff_hillPosClamped_of_lt {θ n : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : (k : ℝ) < n) :
    ContDiff ℝ k (hillPosClamped θ n) := by
  have hfun : hillPosClamped θ n = fun x : ℝ ↦ (max x 0) ^ n / (θ ^ n + (max x 0) ^ n) := by
    ext x; rw [hillPosClamped_apply, hillPos_def]
  rw [hfun]; have hpow := contDiff_max_rpow_of_lt k hk
  exact hpow.div (contDiff_const.add hpow) fun x ↦ (add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos hθ n) (Real.rpow_nonneg (le_max_right x 0) n)).ne'

/-- Post-step orthant state-clamping operator `x ↦ (max (x i) 0)_i`: enforces non-negativity at
the cost of non-differentiability at every coordinate boundary. -/
def clampNonneg {V : Type*} (x : V → ℝ) : V → ℝ := fun i ↦ max (x i) 0
theorem clampNonneg_def {V : Type*} :
    (clampNonneg : (V → ℝ) → (V → ℝ)) = fun x i ↦ max (x i) 0 := by rfl
@[simp] theorem clampNonneg_apply {V : Type*} (x : V → ℝ) (i : V) :
    clampNonneg x i = max (x i) 0 := by rfl
theorem clampNonneg_nonneg {V : Type*} (x : V → ℝ) (i : V) : 0 ≤ clampNonneg x i :=
  le_max_right (x i) 0

theorem not_differentiableAt_clampNonneg {V : Type*} [DecidableEq V] (j : V) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ clampNonneg (Pi.single j t) j) 0 := by
  intro hdiff; set f : ℝ → ℝ := fun t ↦ clampNonneg (Pi.single j t) j
  have hslope := hdiff.hasDerivAt.tendsto_slope_zero
  have heq0 : (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[<] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); simp [f, max_eq_right ht.le]
  have heq1 : (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [f, max_eq_left ht.le, ht.ne']
  have h0 : deriv f 0 = 0 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht))
      (tendsto_const_nhds.congr' heq0.symm)
  have h1 : deriv f 0 = 1 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
      (tendsto_const_nhds.congr' heq1.symm)
  exact zero_ne_one (h0.symm.trans h1)

/-- Counterexample showing `x_i(t) ≤ κ_i / γ_i` fails on a parameter-table sample
(`κ i = 53.2 ∈ [50, 100]`, `γ i = 1.98 ∈ [0.25, 2]`, `x₀ i = 99.3 ∈ [0, 100]`, `rules i = .bot`)
whenever `κ i / γ i < x₀ i`; contrast `multiGeneFlow_max_box_invariant`. -/
theorem multiGeneFlow_tabParams_unguarded_ceiling_false {V : Type*} [Fintype V]
    (θ lam : V → ℝ) (i : V) :
    let κ : V → ℝ := fun _ ↦ 53.2; let γ : V → ℝ := fun _ ↦ 1.98
    let x₀ : V → ℝ := fun _ ↦ 99.3; let rules : V → PropFormula V := fun _ ↦ .bot
    κ i ∈ Set.Icc (50 : ℝ) 100 ∧ γ i ∈ Set.Icc (0.25 : ℝ) 2 ∧ x₀ i ∈ Set.Icc (0 : ℝ) 100 ∧
      κ i / γ i < x₀ i ∧ ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ,
        κ i / γ i < multiGeneFlow κ γ θ lam rules t x₀ i := by
  intro κ γ x₀ rules
  refine ⟨by norm_num [κ], by norm_num [γ], by norm_num [x₀], by norm_num [κ, γ, x₀],
    0.25, by norm_num, fun t ht ↦ ?_⟩
  have hbot := multiGene_coord_bot (V := V) (κ := κ) (γ := γ) (θ := θ) (lam := lam)
    (rules := rules) (i := i) rfl (fun s ↦ hasDerivAt_multiGeneFlow_coord κ γ θ lam rules x₀ s i) t
  have hexp : (0.505 : ℝ) ≤ Real.exp (-γ i * t) := by
    have h := Real.add_one_le_exp (-γ i * t); have ht2 : t ≤ 0.25 := ht.2
    norm_num [γ] at *; linarith
  rw [hbot, show multiGeneFlow κ γ θ lam rules 0 x₀ i = x₀ i by simp]
  exact (by norm_num [κ, γ, x₀] : κ i / γ i < x₀ i * (0.505 : ℝ)).trans_le
    (mul_le_mul_of_nonneg_left hexp (by norm_num [x₀]))

end Papers.arxiv_2605_01056
