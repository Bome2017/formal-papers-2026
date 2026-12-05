module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Cira E G Otiniano, Carolyne
   Brito, Enzo Brasil, "Conditional copula representations and extremal bounds for multivariate
   statistical functionals", arXiv:2607.26256, https://arxiv.org/abs/2607.26256. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26256.AntitonicClassification
public import Papers.arxiv_2607_26256.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Counterexamples and Repairs for Discrepancies in `arXiv:2607.26256`

This module constructs compiling, genuine-carrier counterexamples for every genuine mathematical
discrepancy in `arXiv:2607.26256` (*Conditional copula representations and extremal bounds for
multivariate statistical functionals*):

1. **Proposition `\ref{antitonic}` and Theorem `\ref{main-result-multivariate}` for `n = 3` under
   top-order `Δ`-antitonicity alone**:
   Using two `2 × 2 × 2` checkerboard `3`-copulas `checkerboardOdd3 ≤ checkerboardEven3`
   supported on odd-parity vs even-parity octants of `[0, 1]^3`, we prove:
   * For `g(x, y, z) = x * y * z`, `IsDeltaAntitonicTop g` holds while
     `π_g(checkerboardOdd3) = 9 / 64 > 7 / 64 = π_g(checkerboardEven3)`, refuting concordance
     monotonicity under `IsDeltaAntitonicTop` alone.
   * For `g'(x, y, z) = x * y * z - 2 * (x * y + x * z + y * z)`, `IsDeltaAntitonicTop g'` holds
     while `π_{g'}(checkerboardOdd3) = -87 / 64 > -7 / 4 = π_{g'}(M_3)`, refuting the
     comonotonic upper bound under `IsDeltaAntitonicTop` alone.
2. **Table 2, Row 6 (`ℙ(X / Y ≤ t)`)**:
   For independent `Uniform(1, 2)` random variables and `t = 2`, `ℙ(X / Y ≤ 2) = 1`, whereas the
   conditional integrand formula in Table 2 Row 6 vanishes on `(0, 1)` and integrates to `0`.
3. **Table 6, Row 7 (`𝔼|X - Y|^r`, `0 < r < 1`)**:
   On `[0, 1]^2`, `g(x, y) = |x - y| ^ (1 / 2 : ℝ)` has `iterFinDiff = -2 < 0`, so
   `¬ IsDeltaAntitonicTop g`.
4. **Table 7, Rows 1, 2, 3, 5, 6, 7**:
   Neither `g` nor `-g` is `IsDeltaAntitonicTop` for `𝟙_{x ≤ y}`, `𝟙_{x + y ≤ t}`,
   `𝟙_{x - y ≤ t}`, `𝟙_{x * y ≤ 1}`, `𝟙_{x / y ≤ 1}`, and `𝟙_{x / (x + y) ≤ 1 / 2}`.
5. **Table 10, Rows 2, 3, 5**:
   * `min {x, y, z}` satisfies `IsDeltaAntitonicTop g` (`iterFinDiff = 1` on `[0, 1]^3`) and
     `¬ IsDeltaAntitonicTop (-g)` (Table 10 Row 2 swaps `Yes`/`No`).
   * `max {x, y, z} - min {x, y, z}` has `iterFinDiff = 0` identically, so both `g` and `-g`
     satisfy `IsDeltaAntitonicTop` (Table 10 Row 3 lists `No`/`No`).
   * `𝟙_{x < y ∧ y < z}` satisfies neither `IsDeltaAntitonicTop g` nor
     `IsDeltaAntitonicTop (-g)` (Table 10 Row 5 lists `Yes`/`No`).

## Main declarations

* `Papers.«arxiv-2607.26256».checkerboardOdd3`,
  `Papers.«arxiv-2607.26256».checkerboardEven3`,
  `Papers.«arxiv-2607.26256».checkerboardOdd3_le_checkerboardEven3`: `2 × 2 × 2` checkerboard
  `3`-copulas ordered in concordance order.
* `Papers.«arxiv-2607.26256».erratum_proposition_antitonic_order_false`,
  `Papers.«arxiv-2607.26256».erratum_main_result_upper_bound_false`: trivariate counterexamples
  to Proposition `\ref{antitonic}` and Theorem `\ref{main-result-multivariate}`.
* `Papers.«arxiv-2607.26256».erratum_table2_row6_div_ratio`: counterexample to Table 2 Row 6.
* `Papers.«arxiv-2607.26256».erratum_table6_row7_sqrt_iterFinDiff_neg`,
  `Papers.«arxiv-2607.26256».erratum_table6_row7_not_isDeltaAntitonicTop`: Table 6 Row 7.
* `Papers.«arxiv-2607.26256».erratum_table10_row5_not_isDeltaAntitonicTop`,
  `Papers.«arxiv-2607.26256».erratum_table10_row5_not_isDeltaAntitonicTop_neg`: Table 10 Row 5.

## Source correspondence

* Section 2 (`\label{sect:2}`), Table `\label{Table-2}` Row 6, lines 474–488.
* Section 3 (`\label{sect:3}`), Proposition `\label{antitonic}` (lines 993–1041), Theorem
  `\label{main-result-multivariate}` (lines 1044–1130), and Tables `\label{tab:Delta-antitonic}`–
  `\label{tab:Delta-antitonic-Table5}` (lines 1182–1435).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_26256

/-! ### 1. Auxiliary Finite-Difference Refutation Helpers -/

@[simp] private lemma vec3_eval_zero (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 0 = x := rfl
@[simp] private lemma vec3_eval_one (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 1 = y := rfl
@[simp] private lemma vec3_eval_two (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

private theorem refutation_two_of_neg {g : (Fin 2 → ℝ) → ℝ}
    {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁)
    (hlt : g ![b₀, b₁] - g ![b₀, a₁] - g ![a₀, b₁] + g ![a₀, a₁] < 0) :
    ¬ IsDeltaAntitonicTop g := by
  rw [isDeltaAntitonicTop_def]
  intro h
  have hab : ∀ i : Fin 2, (![a₀, a₁] : Fin 2 → ℝ) i < (![b₀, b₁] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [ha₀, ha₁]
  have hdiff := h hab 0
  rw [iterFinDiff_two_eq] at hdiff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
  linarith

private theorem refutation_three_of_neg {g : (Fin 3 → ℝ) → ℝ}
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hlt : g ![b₀, b₁, b₂] - g ![b₀, b₁, a₂] - g ![b₀, a₁, b₂] + g ![b₀, a₁, a₂] -
      g ![a₀, b₁, b₂] + g ![a₀, b₁, a₂] + g ![a₀, a₁, b₂] - g ![a₀, a₁, a₂] < 0) :
    ¬ IsDeltaAntitonicTop g := by
  rw [isDeltaAntitonicTop_def]
  intro h
  have hab : ∀ i : Fin 3, (![a₀, a₁, a₂] : Fin 3 → ℝ) i < (![b₀, b₁, b₂] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [ha₀, ha₁, ha₂]
  have hdiff := h hab 0
  rw [iterFinDiff_three_eq] at hdiff
  simp only [vec3_eval_zero, vec3_eval_one, vec3_eval_two] at hdiff
  linarith

private theorem refutation_two_indicator_pm {s : Set (Fin 2 → ℝ)}
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : ℝ}
    (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁)
    (hbb : ![b₀, b₁] ∉ s) (hba : ![b₀, a₁] ∉ s) (hab : ![a₀, b₁] ∈ s) (haa : ![a₀, a₁] ∉ s)
    (hc₀ : c₀ < d₀) (hc₁ : c₁ < d₁)
    (hdd : ![d₀, d₁] ∈ s) (hdc : ![d₀, c₁] ∉ s) (hcd : ![c₀, d₁] ∈ s) (hcc : ![c₀, c₁] ∈ s) :
    ¬ IsDeltaAntitonicTop (Set.indicator s 1) ∧ ¬ IsDeltaAntitonicTop (-Set.indicator s 1) := by
  refine ⟨refutation_two_of_neg ha₀ ha₁ ?_, refutation_two_of_neg hc₀ hc₁ ?_⟩
  · simp only [Set.indicator_of_notMem hbb, Set.indicator_of_notMem hba,
      Set.indicator_of_mem hab, Set.indicator_of_notMem haa, Pi.one_apply]
    norm_num
  · simp only [Pi.neg_apply, Set.indicator_of_mem hdd, Set.indicator_of_notMem hdc,
      Set.indicator_of_mem hcd, Set.indicator_of_mem hcc, Pi.one_apply]
    norm_num

/-! ### 2. Checkerboard `3`-Copulas and Trivariate Counterexamples -/

/-- Piecewise-linear half-interval building block on `[0, 1]` for `2 × 2 × 2` checkerboard
`3`-copulas (`false` gives `min u (1/2)`, `true` gives `max (u - 1/2) 0`). -/
def halfPiece (b : Bool) (u : unitInterval) : ℝ :=
  cond b (max ((u : ℝ) - 1 / 2) 0) (min (u : ℝ) (1 / 2))

private lemma halfPiece_zero (b : Bool) : halfPiece b 0 = 0 := by
  cases b <;> simp [halfPiece]

private lemma halfPiece_one (b : Bool) : halfPiece b 1 = 1 / 2 := by
  cases b <;> simp [halfPiece] <;> norm_num

private lemma halfPiece_false_add_true (u : unitInterval) :
    halfPiece false u + halfPiece true u = (u : ℝ) := by
  simp only [halfPiece, Bool.cond_false, Bool.cond_true]
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

private lemma halfPiece_mono (b : Bool) : Monotone (halfPiece b) := by
  intro u v huv
  have huv' : (u : ℝ) ≤ (v : ℝ) := huv
  cases b <;> simp only [halfPiece, Bool.cond_false, Bool.cond_true]
  · exact min_le_min_right (1 / 2) huv'
  · exact max_le_max_right 0 (sub_le_sub_right huv' (1 / 2))

private lemma halfPiece_false_sub_true_nonneg (u : unitInterval) :
    0 ≤ halfPiece false u - halfPiece true u := by
  simp only [halfPiece, Bool.cond_false, Bool.cond_true]
  have hu0 : 0 ≤ (u : ℝ) := unitInterval.nonneg u
  have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    linarith

private lemma hyperrectVol_prod_halfPiece (ε : Fin 3 → Bool) (a b : Fin 3 → unitInterval) :
    hyperrectVol (fun u : Fin 3 → unitInterval ↦ ∏ i : Fin 3, halfPiece (ε i) (u i)) a b =
      ∏ i : Fin 3, (halfPiece (ε i) (b i) - halfPiece (ε i) (a i)) := by
  rw [Finset.prod_sub (fun i ↦ halfPiece (ε i) (b i)) (fun i ↦ halfPiece (ε i) (a i))
    Finset.univ, hyperrectVol_def, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin 3 ↦ halfPiece (ε i) (boxVertex a b S i))).symm
  rw [mul_assoc]
  congr 1; rw [hsplit]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hi.2])
    (Finset.prod_congr rfl fun i hi ↦ by simp [hi])

/-- Boolean parity `ε₀ ⊕ ε₁ ⊕ ε₂` indexing the octants of `[0, 1]^3`. -/
def octantParity (ε : Fin 3 → Bool) : Bool :=
  xor (xor (ε 0) (ε 1)) (ε 2)

/-- Octant density weight (`2` on odd-parity octants, `0` otherwise). -/
def oddOctantWeight (ε : Fin 3 → Bool) : ℝ :=
  if octantParity ε = true then 2 else 0

/-- Octant density weight (`2` on even-parity octants, `0` otherwise). -/
def evenOctantWeight (ε : Fin 3 → Bool) : ℝ :=
  if octantParity ε = false then 2 else 0

/-- Cumulative distribution function of a `2 × 2 × 2` checkerboard `3`-copula with octant
density weights `w : (Fin 3 → Bool) → ℝ`. -/
def checkerboard3Fun (w : (Fin 3 → Bool) → ℝ) (u : Fin 3 → unitInterval) : ℝ :=
  ∑ ε : Fin 3 → Bool, w ε * ∏ i : Fin 3, halfPiece (ε i) (u i)

private lemma checkerboard3Fun_grounded (w : (Fin 3 → Bool) → ℝ) (u : Fin 3 → unitInterval)
    (hu : ∃ i : Fin 3, u i = 0) :
    checkerboard3Fun w u = 0 := by
  rcases hu with ⟨i, hi⟩
  simp only [checkerboard3Fun]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  have hp : (∏ j : Fin 3, halfPiece (ε j) (u j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, halfPiece_zero])
  simp [hp]

private lemma checkerboard3Fun_hyperrectVol_nonneg {w : (Fin 3 → Bool) → ℝ}
    (hw : ∀ ε, 0 ≤ w ε) (a b : Fin 3 → unitInterval) (hab : a ≤ b) :
    0 ≤ hyperrectVol (checkerboard3Fun w) a b := by
  have hlin : hyperrectVol (checkerboard3Fun w) a b =
      ∑ ε : Fin 3 → Bool, w ε *
        hyperrectVol (fun u : Fin 3 → unitInterval ↦ ∏ i : Fin 3, halfPiece (ε i) (u i)) a b := by
    simp only [hyperrectVol_def, checkerboard3Fun, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hlin]
  refine Finset.sum_nonneg fun ε _ ↦ mul_nonneg (hw ε) ?_
  rw [hyperrectVol_prod_halfPiece]
  exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (halfPiece_mono (ε i) (hab i))

private def boolTripleEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ ε : Fin 3 → Bool, f ε =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  rw [← boolTripleEquiv.sum_comp f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolTripleEquiv, Equiv.coe_fn_mk]
  ring

private lemma oddOctantWeight_uniform_margin (i : Fin 3) (t : unitInterval) :
    checkerboard3Fun oddOctantWeight (Function.update 1 i t) = (t : ℝ) := by
  simp only [checkerboard3Fun, sum_fin3_bool, Fin.prod_univ_three]
  fin_cases i <;>
    simp [oddOctantWeight, octantParity, halfPiece_one] <;>
    linarith [halfPiece_false_add_true t]

private lemma evenOctantWeight_uniform_margin (i : Fin 3) (t : unitInterval) :
    checkerboard3Fun evenOctantWeight (Function.update 1 i t) = (t : ℝ) := by
  simp only [checkerboard3Fun, sum_fin3_bool, Fin.prod_univ_three]
  fin_cases i <;>
    simp [evenOctantWeight, octantParity, halfPiece_one] <;>
    linarith [halfPiece_false_add_true t]

private lemma isMultivariateCopula_oddOctant :
    IsMultivariateCopula 3 (checkerboard3Fun oddOctantWeight) := by
  rw [isMultivariateCopula_iff]
  exact ⟨checkerboard3Fun_grounded oddOctantWeight, oddOctantWeight_uniform_margin,
    fun a b hab ↦ checkerboard3Fun_hyperrectVol_nonneg
      (fun ε ↦ by simp only [oddOctantWeight]; split_ifs <;> norm_num) a b hab⟩

private lemma isMultivariateCopula_evenOctant :
    IsMultivariateCopula 3 (checkerboard3Fun evenOctantWeight) := by
  rw [isMultivariateCopula_iff]
  exact ⟨checkerboard3Fun_grounded evenOctantWeight, evenOctantWeight_uniform_margin,
    fun a b hab ↦ checkerboard3Fun_hyperrectVol_nonneg
      (fun ε ↦ by simp only [evenOctantWeight]; split_ifs <;> norm_num) a b hab⟩

/-- The `2 × 2 × 2` checkerboard `3`-copula `C₁` supported uniformly on the four odd-parity octants
`(0,0,1), (0,1,0), (1,0,0), (1,1,1)` of `[0, 1]^3`. -/
def checkerboardOdd3 : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula (checkerboard3Fun oddOctantWeight)
    isMultivariateCopula_oddOctant

/-- The `2 × 2 × 2` checkerboard `3`-copula `C₂` supported uniformly on the four even-parity octants
`(0,0,0), (0,1,1), (1,0,1), (1,1,0)` of `[0, 1]^3`. -/
def checkerboardEven3 : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula (checkerboard3Fun evenOctantWeight)
    isMultivariateCopula_evenOctant

/-- Pointwise evaluation of `checkerboardOdd3`. -/
@[simp, grind =]
theorem checkerboardOdd3_apply (u : Fin 3 → unitInterval) :
    checkerboardOdd3 u = checkerboard3Fun oddOctantWeight u :=
  MultivariateCopula.ofIsMultivariateCopula_apply _ _ u

/-- Pointwise evaluation of `checkerboardEven3`. -/
@[simp, grind =]
theorem checkerboardEven3_apply (u : Fin 3 → unitInterval) :
    checkerboardEven3 u = checkerboard3Fun evenOctantWeight u :=
  MultivariateCopula.ofIsMultivariateCopula_apply _ _ u

/-- Exact pointwise difference
`C₂(u) - C₁(u) = 2 ∏_{i=1}^3 (halfPiece false u_i - halfPiece true u_i)`. -/
theorem checkerboardEven3_sub_checkerboardOdd3 (u : Fin 3 → unitInterval) :
    checkerboardEven3 u - checkerboardOdd3 u =
      2 * ∏ i : Fin 3, (halfPiece false (u i) - halfPiece true (u i)) := by
  rw [checkerboardEven3_apply, checkerboardOdd3_apply]
  dsimp only [checkerboard3Fun]
  simp only [sum_fin3_bool, Fin.prod_univ_three, evenOctantWeight, oddOctantWeight, octantParity]
  norm_num
  ring

/-- `checkerboardOdd3 ≤ checkerboardEven3` in the concordance order on `MultivariateCopula 3`. -/
theorem checkerboardOdd3_le_checkerboardEven3 :
    checkerboardOdd3 ≤ checkerboardEven3 := by
  intro u
  have hdiff := checkerboardEven3_sub_checkerboardOdd3 u
  have hprod : 0 ≤ ∏ i : Fin 3, (halfPiece false (u i) - halfPiece true (u i)) :=
    Finset.prod_nonneg fun i _ ↦ halfPiece_false_sub_true_nonneg (u i)
  linarith

/-! ### 3. Measure and Expectation Computation for `checkerboardOdd3` and `checkerboardEven3` -/

private lemma toReal_ofReal_eq_max_zero (x : ℝ) : (ENNReal.ofReal x).toReal = max 0 x := by
  rcases le_total 0 x with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]

private def halfLowerMeasure : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))

private def halfUpperMeasure : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)

private def halfPieceMeasure (b : Bool) : Measure ℝ :=
  cond b halfUpperMeasure halfLowerMeasure

private instance instIsProbabilityMeasureHalfPiece (b : Bool) :
    IsProbabilityMeasure (halfPieceMeasure b) where
  measure_univ := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    cases b <;>
      simp only [halfPieceMeasure, Bool.cond_false, Bool.cond_true, halfLowerMeasure,
        halfUpperMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
        sub_zero]
    · rw [hhalf]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma halfPieceMeasure_real_Iic (b : Bool) (x : ℝ) :
    (halfPieceMeasure b).real (Set.Iic x) =
      2 * halfPiece b (Set.projIcc 0 1 zero_le_one x) := by
  cases b
  · simp only [halfPieceMeasure, Bool.cond_false, halfLowerMeasure, measureReal_def, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, halfPiece, Set.coe_projIcc]
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc 0 (min x (1 / 2)) := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
    rw [hinter, Real.volume_Ioc, toReal_ofReal_eq_max_zero]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · simp only [halfPieceMeasure, Bool.cond_true, halfUpperMeasure, measureReal_def, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, halfPiece, Set.coe_projIcc]
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic x ∩ Set.Ioc (1 / 2 : ℝ) 1 = Set.Ioc (1 / 2) (min x 1) := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
    rw [hinter, Real.volume_Ioc, toReal_ofReal_eq_max_zero]
    simp only [min_def, max_def]
    split_ifs <;> linarith

private def checkerboard3Measure (p : (Fin 3 → Bool) → ℝ≥0) : Measure (Fin 3 → ℝ) :=
  ∑ ε : Fin 3 → Bool, (p ε : ℝ≥0∞) • Measure.pi (fun i : Fin 3 ↦ halfPieceMeasure (ε i))

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma isProbabilityMeasure_checkerboard3Measure {p : (Fin 3 → Bool) → ℝ≥0}
    (hp : ∑ ε : Fin 3 → Bool, p ε = 1) :
    IsProbabilityMeasure (checkerboard3Measure p) where
  measure_univ := by
    simp only [checkerboard3Measure, finset_sum_measure_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact_mod_cast hp

private lemma checkerboard3Measure_real_Iic (p : (Fin 3 → Bool) → ℝ≥0) (x : Fin 3 → ℝ) :
    (checkerboard3Measure p).real (Set.Iic x) =
      checkerboard3Fun (fun ε ↦ 8 * (p ε : ℝ)) (fun i ↦ Set.projIcc 0 1 zero_le_one (x i)) := by
  have hset : Set.Iic x = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by ext y; simp
  rw [measureReal_def, checkerboard3Measure, finset_sum_measure_apply,
    ENNReal.toReal_sum (s := Finset.univ)
      (f := fun ε ↦ ((p ε : ℝ≥0∞) • Measure.pi fun i ↦ halfPieceMeasure (ε i)) (Set.Iic x))
      (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    hset, Measure.pi_pi, ENNReal.toReal_prod, checkerboard3Fun]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hprod : (∏ i : Fin 3, ((halfPieceMeasure (ε i)) (Set.Iic (x i))).toReal) =
      8 * ∏ i : Fin 3, halfPiece (ε i) (Set.projIcc 0 1 zero_le_one (x i)) := by
    simp only [Fin.prod_univ_three, ← measureReal_def, halfPieceMeasure_real_Iic]
    ring
  rw [hprod]
  ring

private def oddOctantProb (ε : Fin 3 → Bool) : ℝ≥0 :=
  if octantParity ε = true then 1 / 4 else 0

private def evenOctantProb (ε : Fin 3 → Bool) : ℝ≥0 :=
  if octantParity ε = false then 1 / 4 else 0

private lemma checkerboardOdd3_measure_eq :
    checkerboardOdd3.measure = checkerboard3Measure oddOctantProb := by
  have hsum_real : (∑ ε : Fin 3 → Bool, (oddOctantProb ε : ℝ)) = 1 := by
    rw [sum_fin3_bool]
    simp only [oddOctantProb, octantParity]
    norm_num
  have hsum : ∑ ε : Fin 3 → Bool, oddOctantProb ε = 1 := by
    exact_mod_cast hsum_real
  have : IsProbabilityMeasure (checkerboard3Measure oddOctantProb) :=
    isProbabilityMeasure_checkerboard3Measure hsum
  symm
  rw [MultivariateCopula.eq_measure_iff_forall_Iic]
  intro x
  rw [checkerboard3Measure_real_Iic, checkerboardOdd3_apply]
  dsimp only [checkerboard3Fun]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  refine congrArg (· * ∏ i : Fin 3, halfPiece (ε i) (Set.projIcc 0 1 zero_le_one (x i))) ?_
  simp only [oddOctantProb, oddOctantWeight]
  split_ifs <;> norm_num

private lemma checkerboardEven3_measure_eq :
    checkerboardEven3.measure = checkerboard3Measure evenOctantProb := by
  have hsum_real : (∑ ε : Fin 3 → Bool, (evenOctantProb ε : ℝ)) = 1 := by
    rw [sum_fin3_bool]
    simp only [evenOctantProb, octantParity]
    norm_num
  have hsum : ∑ ε : Fin 3 → Bool, evenOctantProb ε = 1 := by
    exact_mod_cast hsum_real
  have : IsProbabilityMeasure (checkerboard3Measure evenOctantProb) :=
    isProbabilityMeasure_checkerboard3Measure hsum
  symm
  rw [MultivariateCopula.eq_measure_iff_forall_Iic]
  intro x
  rw [checkerboard3Measure_real_Iic, checkerboardEven3_apply]
  dsimp only [checkerboard3Fun]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  refine congrArg (· * ∏ i : Fin 3, halfPiece (ε i) (Set.projIcc 0 1 zero_le_one (x i))) ?_
  simp only [evenOctantProb, evenOctantWeight]
  split_ifs <;> norm_num

private lemma integral_halfPieceMeasure_one (b : Bool) :
    ∫ _ : ℝ, (1 : ℝ) ∂(halfPieceMeasure b) = 1 := by
  simp

private lemma integral_halfPieceMeasure_id (b : Bool) :
    ∫ t : ℝ, t ∂(halfPieceMeasure b) = cond b (3 / 4) (1 / 4) := by
  cases b
  · simp only [halfPieceMeasure, Bool.cond_false, halfLowerMeasure, integral_smul_measure,
      ENNReal.toReal_ofNat, smul_eq_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_id]
    norm_num
  · simp only [halfPieceMeasure, Bool.cond_true, halfUpperMeasure, integral_smul_measure,
      ENNReal.toReal_ofNat, smul_eq_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), integral_id]
    norm_num

private lemma integrable_id_halfPieceMeasure (b : Bool) :
    Integrable (fun t : ℝ ↦ t) (halfPieceMeasure b) := by
  cases b
  · simp only [halfPieceMeasure, Bool.cond_false, halfLowerMeasure]
    exact (continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofNat_ne_top
  · simp only [halfPieceMeasure, Bool.cond_true, halfUpperMeasure]
    exact (continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofNat_ne_top

private lemma integrable_one_halfPieceMeasure (b : Bool) :
    Integrable (fun _ : ℝ ↦ (1 : ℝ)) (halfPieceMeasure b) :=
  integrable_const 1

private lemma integrable_checkerboard3Measure_prod (p : (Fin 3 → Bool) → ℝ≥0)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i : Fin 3, ∀ b : Bool, Integrable (f i) (halfPieceMeasure b)) :
    Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (x i)) (checkerboard3Measure p) := by
  have hsum : ∀ (s : Finset (Fin 3 → Bool)),
      Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (x i))
        (∑ ε ∈ s, (p ε : ℝ≥0∞) • Measure.pi (fun i : Fin 3 ↦ halfPieceMeasure (ε i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert ε s hε ih =>
      rw [Finset.sum_insert hε]
      exact ((Integrable.fintype_prod fun i ↦ hf i (ε i)).smul_measure
        ENNReal.coe_ne_top).add_measure ih
  exact hsum Finset.univ

private lemma integrable_sum_checkerboard3Measure (p : (Fin 3 → Bool) → ℝ≥0)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i : Fin 3, ∀ b : Bool, Integrable (f i) (halfPieceMeasure b))
    (s : Finset (Fin 3 → Bool)) :
    Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (x i))
      (∑ ε ∈ s, (p ε : ℝ≥0∞) • Measure.pi (fun i : Fin 3 ↦ halfPieceMeasure (ε i))) := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert ε s hε ih =>
    rw [Finset.sum_insert hε]
    exact ((Integrable.fintype_prod fun i ↦ hf i (ε i)).smul_measure
      ENNReal.coe_ne_top).add_measure ih

private lemma integral_checkerboard3Measure_prod (p : (Fin 3 → Bool) → ℝ≥0)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i : Fin 3, ∀ b : Bool, Integrable (f i) (halfPieceMeasure b)) :
    ∫ x : Fin 3 → ℝ, (∏ i : Fin 3, f i (x i)) ∂(checkerboard3Measure p) =
      ∑ ε : Fin 3 → Bool, (p ε : ℝ) * ∏ i : Fin 3, ∫ t : ℝ, f i t ∂(halfPieceMeasure (ε i)) := by
  have hsum : ∀ (s : Finset (Fin 3 → Bool)),
      ∫ x : Fin 3 → ℝ, (∏ i : Fin 3, f i (x i)) ∂
        (∑ ε ∈ s, (p ε : ℝ≥0∞) • Measure.pi (fun i : Fin 3 ↦ halfPieceMeasure (ε i))) =
      ∑ ε ∈ s, (p ε : ℝ) * ∏ i : Fin 3, ∫ t : ℝ, f i t ∂(halfPieceMeasure (ε i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ε s hε ih =>
      have h1 : Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (x i))
          ((p ε : ℝ≥0∞) • Measure.pi (fun i : Fin 3 ↦ halfPieceMeasure (ε i))) :=
        (Integrable.fintype_prod fun i ↦ hf i (ε i)).smul_measure ENNReal.coe_ne_top
      have h2 := integrable_sum_checkerboard3Measure p f hf s
      rw [Finset.sum_insert hε, Finset.sum_insert hε, integral_add_measure h1 h2,
        integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
        integral_fintype_prod_eq_prod, ih]
  exact hsum Finset.univ

private lemma unitUniformMeasure_quantile_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile t = t := by
  refine unitUniformMeasure.quantile_eq_of_cdf_eq ?_ ?_ ht
  · intro x hx y hy hxy
    simp only [Set.mem_preimage, cdf_unitUniformMeasure, Set.mem_Ioo] at hx hy
    have hx0 : 0 < x := by
      by_contra! h
      have : max (0 : ℝ) (min x 1) = 0 := max_eq_left (min_le_of_left_le h)
      linarith [hx.1]
    have hx1 : x < 1 := by
      by_contra! h
      have : max (0 : ℝ) (min x 1) = 1 := by rw [min_eq_right h, max_eq_right zero_le_one]
      linarith [hx.2]
    have hy0 : 0 < y := by
      by_contra! h
      have : max (0 : ℝ) (min y 1) = 0 := max_eq_left (min_le_of_left_le h)
      linarith [hy.1]
    have hy1 : y < 1 := by
      by_contra! h
      have : max (0 : ℝ) (min y 1) = 1 := by rw [min_eq_right h, max_eq_right zero_le_one]
      linarith [hy.2]
    rw [cdf_unitUniformMeasure, min_eq_left hx1.le, max_eq_right hx0.le,
      cdf_unitUniformMeasure, min_eq_left hy1.le, max_eq_right hy0.le]
    exact hxy
  · rw [cdf_unitUniformMeasure, min_eq_left ht.2.le, max_eq_right ht.1.le]

private lemma multivariateCopulaFunctional_unitUniform_eq_integral {d : ℕ} [NeZero d]
    (g : (Fin d → ℝ) → ℝ) (C : MultivariateCopula d) :
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure) g C = ∫ u, g u ∂C.measure := by
  rw [multivariateCopulaFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [C.ae_mem_Ioo_measure] with u hu
  congr 1; ext i
  exact unitUniformMeasure_quantile_eq_of_mem_Ioo (hu i)

/-- The modified trivariate integrand
`g'(x, y, z) = x y z - 2(xy + xz + yz)` satisfies `IsDeltaAntitonicTop g'`. -/
theorem isDeltaAntitonicTop_counterexampleKernel3 :
    IsDeltaAntitonicTop
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) := by
  rw [isDeltaAntitonicTop_def]
  intro a b hab x
  rw [iterFinDiff_three_eq]
  simp only [vec3_eval_zero, vec3_eval_one, vec3_eval_two]
  have hid :
      (b 0 * b 1 * b 2 - 2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2)) -
      (b 0 * b 1 * a 2 - 2 * (b 0 * b 1 + b 0 * a 2 + b 1 * a 2)) -
      (b 0 * a 1 * b 2 - 2 * (b 0 * a 1 + b 0 * b 2 + a 1 * b 2)) +
      (b 0 * a 1 * a 2 - 2 * (b 0 * a 1 + b 0 * a 2 + a 1 * a 2)) -
      (a 0 * b 1 * b 2 - 2 * (a 0 * b 1 + a 0 * b 2 + b 1 * b 2)) +
      (a 0 * b 1 * a 2 - 2 * (a 0 * b 1 + a 0 * a 2 + b 1 * a 2)) +
      (a 0 * a 1 * b 2 - 2 * (a 0 * a 1 + a 0 * b 2 + a 1 * b 2)) -
      (a 0 * a 1 * a 2 - 2 * (a 0 * a 1 + a 0 * a 2 + a 1 * a 2)) =
        (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2) := by ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hab 0).le) (sub_nonneg.mpr (hab 1).le))
    (sub_nonneg.mpr (hab 2).le)

/-- Under `Uniform(0, 1)` marginals and `C₁ = checkerboardOdd3`,
`π_{x y z}(C₁) = 9 / 64`. -/
theorem functional_mul_three_checkerboardOdd3 :
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) checkerboardOdd3 = 9 / 64 := by
  rw [multivariateCopulaFunctional_unitUniform_eq_integral, checkerboardOdd3_measure_eq]
  have hprod : (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) =
      (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (fun t : ℝ ↦ t) (x i)) := by
    ext x; simp [Fin.prod_univ_three]
  rw [hprod, integral_checkerboard3Measure_prod _ _ (fun _ b ↦ integrable_id_halfPieceMeasure b)]
  simp only [sum_fin3_bool, Fin.prod_univ_three, oddOctantProb, octantParity,
    integral_halfPieceMeasure_id]
  norm_num

/-- Under `Uniform(0, 1)` marginals and `C₂ = checkerboardEven3`,
`π_{x y z}(C₂) = 7 / 64`. -/
theorem functional_mul_three_checkerboardEven3 :
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) checkerboardEven3 = 7 / 64 := by
  rw [multivariateCopulaFunctional_unitUniform_eq_integral, checkerboardEven3_measure_eq]
  have hprod : (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) =
      (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (fun t : ℝ ↦ t) (x i)) := by
    ext x; simp [Fin.prod_univ_three]
  rw [hprod, integral_checkerboard3Measure_prod _ _ (fun _ b ↦ integrable_id_halfPieceMeasure b)]
  simp only [sum_fin3_bool, Fin.prod_univ_three, evenOctantProb, octantParity,
    integral_halfPieceMeasure_id]
  norm_num

/-- **Counterexample to Proposition `\ref{antitonic}` for `n = 3`**:
`g(x, y, z) = x y z` satisfies `IsDeltaAntitonicTop g` and `checkerboardOdd3 ≤ checkerboardEven3`,
yet `π_g(checkerboardEven3) = 7 / 64 < 9 / 64 = π_g(checkerboardOdd3)`. -/
theorem erratum_proposition_antitonic_order_false :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) ∧
      checkerboardOdd3 ≤ checkerboardEven3 ∧
      multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
        (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) checkerboardEven3 <
      multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
        (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) checkerboardOdd3 := by
  refine ⟨isDeltaAntitonicTop_mul_three, checkerboardOdd3_le_checkerboardEven3, ?_⟩
  rw [functional_mul_three_checkerboardEven3, functional_mul_three_checkerboardOdd3]
  norm_num

/-- Under `Uniform(0, 1)` marginals, `g'(x, y, z) = x y z - 2(xy + xz + yz)` evaluates to
`-87 / 64` at `checkerboardOdd3`. -/
theorem functional_counterexampleKernel3_checkerboardOdd3 :
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2))
      checkerboardOdd3 = -87 / 64 := by
  rw [multivariateCopulaFunctional_unitUniform_eq_integral, checkerboardOdd3_measure_eq]
  let f₀ : Fin 3 → ℝ → ℝ := fun _ t ↦ t
  let f₁ : Fin 3 → ℝ → ℝ := ![fun t ↦ t, fun t ↦ t, fun _ ↦ 1]
  let f₂ : Fin 3 → ℝ → ℝ := ![fun t ↦ t, fun _ ↦ 1, fun t ↦ t]
  let f₃ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t, fun t ↦ t]
  have hf₀ : ∀ i b, Integrable (f₀ i) (halfPieceMeasure b) :=
    fun _ b ↦ integrable_id_halfPieceMeasure b
  have hf₁ : ∀ i b, Integrable (f₁ i) (halfPieceMeasure b) := by
    intro i b; fin_cases i <;> simp [f₁, integrable_id_halfPieceMeasure]
  have hf₂ : ∀ i b, Integrable (f₂ i) (halfPieceMeasure b) := by
    intro i b; fin_cases i <;> simp [f₂, integrable_id_halfPieceMeasure]
  have hf₃ : ∀ i b, Integrable (f₃ i) (halfPieceMeasure b) := by
    intro i b; fin_cases i <;> simp [f₃, integrable_id_halfPieceMeasure]
  have int₀ := integrable_checkerboard3Measure_prod oddOctantProb f₀ hf₀
  have int₁ := integrable_checkerboard3Measure_prod oddOctantProb f₁ hf₁
  have int₂ := integrable_checkerboard3Measure_prod oddOctantProb f₂ hf₂
  have int₃ := integrable_checkerboard3Measure_prod oddOctantProb f₃ hf₃
  have hsub := integral_sub int₀ ((int₁.add int₂ |>.add int₃).const_mul 2)
  have hmul := integral_const_mul (μ := checkerboard3Measure oddOctantProb) (2 : ℝ)
    (fun x : Fin 3 → ℝ ↦ (∏ i, f₁ i (x i)) + (∏ i, f₂ i (x i)) + (∏ i, f₃ i (x i)))
  have hadd1 := integral_add (int₁.add int₂) int₃
  have hadd2 := integral_add int₁ int₂
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub hmul hadd1 hadd2
  have hrew : (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) =
      fun x ↦
        (∏ i, f₀ i (x i)) - 2 * ((∏ i, f₁ i (x i)) + (∏ i, f₂ i (x i)) + (∏ i, f₃ i (x i))) := by
    ext x; simp [f₀, f₁, f₂, f₃, Fin.prod_univ_three]
  rw [hrew, hsub, hmul, hadd1, hadd2,
    integral_checkerboard3Measure_prod oddOctantProb f₀ hf₀,
    integral_checkerboard3Measure_prod oddOctantProb f₁ hf₁,
    integral_checkerboard3Measure_prod oddOctantProb f₂ hf₂,
    integral_checkerboard3Measure_prod oddOctantProb f₃ hf₃]
  simp [sum_fin3_bool, Fin.prod_univ_three, f₀, f₁, f₂, f₃, oddOctantProb, octantParity,
    integral_halfPieceMeasure_id]
  norm_num

/-- Under `Uniform(0, 1)` marginals and the comonotonic copula
`M_3 = MultivariateCopula.frechetUpper 3`,
`g'(x, y, z) = x y z - 2(xy + xz + yz)` evaluates to `-7 / 4`. -/
theorem functional_counterexampleKernel3_frechetUpper3 :
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2))
      (MultivariateCopula.frechetUpper 3) = -7 / 4 := by
  rw [multivariateCopulaFunctional_unitUniform_eq_integral,
    MultivariateCopula.measure_frechetUpper 3]
  have hmeas : Measurable (fun (t : ℝ) (_ : Fin 3) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hcont : Continuous
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) := by
    fun_prop
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, integral_unitUniformMeasure]
  have hsimp : (fun t : ℝ ↦ t * t * t - 2 * (t * t + t * t + t * t)) =
      fun t : ℝ ↦ t ^ 3 - 6 * t ^ 2 := by
    ext t; ring
  rw [hsimp, intervalIntegral.integral_sub (continuous_pow 3 |>.intervalIntegrable 0 1)
    ((continuous_pow 2 |>.const_mul 6).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

/-- **Counterexample to Proposition `\ref{antitonic}` and Theorem `\ref{main-result-multivariate}`
for `n = 3`**:
`g'(x, y, z) = x y z - 2(xy + xz + yz)` satisfies `IsDeltaAntitonicTop g'`, yet
`π_{g'}(M_3) = -7 / 4 < -87 / 64 = π_{g'}(checkerboardOdd3)`. -/
theorem erratum_main_result_upper_bound_false :
    IsDeltaAntitonicTop
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) ∧
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2))
      (MultivariateCopula.frechetUpper 3) <
    multivariateCopulaFunctional (fun _ ↦ unitUniformMeasure)
      (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2 - 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2))
      checkerboardOdd3 := by
  refine ⟨isDeltaAntitonicTop_counterexampleKernel3, ?_⟩
  rw [functional_counterexampleKernel3_frechetUpper3,
    functional_counterexampleKernel3_checkerboardOdd3]
  norm_num

/-! ### 4. Counterexample to Table 2, Row 6 (`ℙ(X / Y ≤ t)`) -/

/-- The `Uniform(1, 2)` probability measure `volume.restrict (Set.Ioc 1 2)` on `ℝ`. -/
def uniformOneTwoMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (1 : ℝ) 2)

/-- `uniformOneTwoMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformOneTwo :
    IsProbabilityMeasure uniformOneTwoMeasure where
  measure_univ := by
    simp [uniformOneTwoMeasure, Real.volume_Ioc]
    norm_num

private lemma cdf_uniformOneTwoMeasure (x : ℝ) :
    cdf uniformOneTwoMeasure x = max 0 (min (x - 1) 1) := by
  rw [cdf_eq_real, measureReal_def, uniformOneTwoMeasure,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic x ∩ Set.Ioc (1 : ℝ) 2 = Set.Ioc 1 (min x 2) := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [hinter, Real.volume_Ioc]
  rcases le_total x 1 with hx1 | hx1
  · have h0 : min x 2 - 1 ≤ 0 := by
      rw [min_eq_left (by linarith : x ≤ 2)]
      linarith
    rw [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.toReal_zero,
      min_eq_left (by linarith : x - 1 ≤ 1), max_eq_left (by linarith)]
  · rcases le_total x 2 with hx2 | hx2
    · rw [min_eq_left hx2, ENNReal.toReal_ofReal (by linarith),
        min_eq_left (by linarith : x - 1 ≤ 1), max_eq_right (by linarith)]
    · rw [min_eq_right hx2, ENNReal.toReal_ofReal (by norm_num),
        min_eq_right (by linarith : 1 ≤ x - 1), max_eq_right zero_le_one]
      norm_num

private lemma uniformOneTwoMeasure_quantile_eq_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    uniformOneTwoMeasure.quantile u = 1 + u := by
  refine uniformOneTwoMeasure.quantile_eq_of_cdf_eq ?_ ?_ hu
  · intro x hx y hy hxy
    simp only [Set.mem_preimage, cdf_uniformOneTwoMeasure, Set.mem_Ioo] at hx hy
    have hx1 : 1 < x := by
      by_contra! h
      have : max (0 : ℝ) (min (x - 1) 1) = 0 := max_eq_left (min_le_of_left_le (by linarith))
      linarith [hx.1]
    have hx2 : x < 2 := by
      by_contra! h
      have : max (0 : ℝ) (min (x - 1) 1) = 1 := by
        rw [min_eq_right (by linarith), max_eq_right zero_le_one]
      linarith [hx.2]
    have hy1 : 1 < y := by
      by_contra! h
      have : max (0 : ℝ) (min (y - 1) 1) = 0 := max_eq_left (min_le_of_left_le (by linarith))
      linarith [hy.1]
    have hy2 : y < 2 := by
      by_contra! h
      have : max (0 : ℝ) (min (y - 1) 1) = 1 := by
        rw [min_eq_right (by linarith), max_eq_right zero_le_one]
      linarith [hy.2]
    rw [cdf_uniformOneTwoMeasure, min_eq_left (by linarith),
      max_eq_right (by linarith), cdf_uniformOneTwoMeasure,
      min_eq_left (by linarith), max_eq_right (by linarith)]
    exact sub_lt_sub_right hxy 1
  · rw [cdf_uniformOneTwoMeasure, min_eq_left (by linarith [hu.2]),
      max_eq_right (by linarith [hu.1])]
    ring

private lemma copula_indep_condCdf_zero {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Copula.indep.condCdf u 0 = 0 := by
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ ?_
    let q : ℚ := 1 / ((n : ℚ) + 1)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      simp only [q, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      positivity
    have hq_le : (q : ℝ) ≤ 1 := by
      simp only [q, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hderiv : deriv (fun x : ℝ ↦ Copula.indep.cdf x (q : ℝ)) u = (q : ℝ) := by
      have hev : (fun x : ℝ ↦ Copula.indep.cdf x (q : ℝ)) =ᶠ[𝓝 u] fun x : ℝ ↦ x * (q : ℝ) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
        rw [Copula.cdf_def, Copula.indep_apply,
          Set.coe_projIcc, Set.coe_projIcc,
          min_eq_right hx.2.le, max_eq_right hx.1.le,
          min_eq_right hq_le, max_eq_right hq_pos.le]
      rw [hev.deriv_eq]
      simp
    rw [Copula.condCdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr zero_lt_one))]
    have hbdd : BddBelow (Set.range fun r : {r : ℚ // (0 : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ 1} ↦
        max 0 (min (deriv (fun x ↦ Copula.indep.cdf x (r : ℝ)) u) 1)) :=
      ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ le_max_left _ _⟩
    have hle := ciInf_le hbdd ⟨q, hq_pos, hq_le⟩
    rw [hderiv, min_eq_left hq_le, max_eq_right hq_pos.le] at hle
    simpa [q] using hle
  · exact ((Copula.indep.isUnitCdf_condCdf u).mem_Icc 0).1

/-- The conditional integrand formula stated in Table 2, Row 6 of `arXiv:2607.26256` for
`ℙ(X / Y ≤ t)`:
`𝟙_{u ≤ F₁(0)} + (1 - 2 𝟙_{u ≤ F₁(0)}) C_{2|1}(F₂(F₁⁻¹(u) / t) | u)`. -/
def table2Row6Integrand (μ ν : Measure ℝ) (C : Copula) (t u : ℝ) : ℝ :=
  (Set.Iic (cdf μ 0)).indicator (1 : ℝ → ℝ) u +
    (1 - 2 * (Set.Iic (cdf μ 0)).indicator (1 : ℝ → ℝ) u) *
      C.condCdf u (cdf ν (μ.quantile u / t))

/-- **Counterexample to Table 2, Row 6 (`ℙ(X / Y ≤ t)`)**:
For independent `X, Y ~ Uniform(1, 2)` and `t = 2`, the true probability is
`ℙ(X / Y ≤ 2) = 1`, whereas the Table 2 Row 6 conditional formula vanishes on `(0, 1)` and
integrates to `0`. -/
theorem erratum_table2_row6_div_ratio :
    copulaFunctional uniformOneTwoMeasure uniformOneTwoMeasure
      (Set.indicator {p : ℝ × ℝ | p.1 / p.2 ≤ 2} (1 : ℝ × ℝ → ℝ)) Copula.indep = 1 ∧
    (∫ u in (0 : ℝ)..1,
      table2Row6Integrand uniformOneTwoMeasure uniformOneTwoMeasure Copula.indep 2 u) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [copulaFunctional_def, Copula.measure_indep, unitUniformMeasure_eq_Ioo,
      Measure.prod_restrict]
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1)),
        Set.indicator {q : ℝ × ℝ | q.1 / q.2 ≤ 2} (1 : ℝ × ℝ → ℝ)
          (uniformOneTwoMeasure.quantile p.1, uniformOneTwoMeasure.quantile p.2) = 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      rcases hp with ⟨hp1, hp2⟩
      rw [uniformOneTwoMeasure_quantile_eq_of_mem_Ioo hp1,
        uniformOneTwoMeasure_quantile_eq_of_mem_Ioo hp2, Set.indicator_of_mem]
      · rfl
      · simp only [Set.mem_ofPred_eq]
        rw [div_le_iff₀ (by linarith [hp2.1])]
        linarith [hp1.2, hp2.1]
    rw [integral_congr_ae hae]
    simp
  · rw [intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        table2Row6Integrand uniformOneTwoMeasure uniformOneTwoMeasure Copula.indep 2 u = 0 := by
      have hae' : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          table2Row6Integrand uniformOneTwoMeasure uniformOneTwoMeasure Copula.indep 2 u = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hF0 : cdf uniformOneTwoMeasure 0 = 0 := by
          rw [cdf_uniformOneTwoMeasure]; norm_num
        have hnot : u ∉ Set.Iic (cdf uniformOneTwoMeasure 0) := by
          rw [hF0, Set.mem_Iic]; linarith [hu.1]
        have hF2 : cdf uniformOneTwoMeasure (uniformOneTwoMeasure.quantile u / 2) = 0 := by
          rw [uniformOneTwoMeasure_quantile_eq_of_mem_Ioo hu, cdf_uniformOneTwoMeasure]
          have hle : (1 + u) / 2 - 1 ≤ 0 := by linarith [hu.2]
          have hmin : min ((1 + u) / 2 - 1) (1 : ℝ) = (1 + u) / 2 - 1 :=
            min_eq_left (by linarith)
          rw [hmin]
          exact @max_eq_left ℝ _ 0 ((1 + u) / 2 - 1) hle
        simp only [table2Row6Integrand, Set.indicator_of_notMem hnot (1 : ℝ → ℝ), hF2,
          copula_indep_condCdf_zero hu, mul_zero, add_zero]
      have hset : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc 0 1 := Ioo_ae_eq_Ioc
      exact (Measure.restrict_congr_set hset).symm ▸ hae'
    rw [integral_congr_ae hae, integral_zero]

/-! ### 5. Counterexample to Table 6, Row 7 (`𝔼|X - Y|^r`, `0 < r < 1`) -/

/-- **Counterexample to Table 6, Row 7 (`r = 1 / 2`)**:
On `[0, 1]^2`, the top-order finite difference of `g(x, y) = |x - y|^(1/2)` equals `-2 < 0`. -/
theorem erratum_table6_row7_sqrt_iterFinDiff_neg :
    iterFinDiff (![0, 0]) (![1, 1]) (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| ^ (1 / 2 : ℝ)) 0 = -2 := by
  rw [iterFinDiff_two_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, zero_sub, abs_neg, abs_one,
    Real.one_rpow]
  norm_num

/-- **Counterexample to Table 6, Row 7 (`r = 1 / 2`)**:
`g(x, y) = |x - y|^(1/2)` is not globally `Δ`-antitonic on `ℝ^2`. -/
theorem erratum_table6_row7_not_isDeltaAntitonicTop :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| ^ (1 / 2 : ℝ)) :=
  not_isDeltaAntitonicTop_abs_sub_rpow (by norm_num)

/-! ### 6. Counterexamples to Table 7, Rows 1, 2, 3, 5, 6, 7 -/

/-- **Counterexample to Table 7, Row 1 (`ℙ(X ≤ Y)`)**:
Neither `g(x, y) = 𝟙_{x ≤ y}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row1_indicator_le :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 ≤ x 1} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 ≤ x 1} 1) :=
  refutation_two_indicator_pm (a₀ := 1) (b₀ := 3) (a₁ := 0) (b₁ := 2)
    (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp) (by simp) (by simp)
    (c₀ := 0) (d₀ := 1) (c₁ := 0) (d₁ := 1)
    zero_lt_one zero_lt_one
    (by simp) (by simp) (by simp) (by simp)

/-- **Counterexample to Table 7, Row 2 (`ℙ(X + Y ≤ t)`)**:
For every `t : ℝ`, neither `g(x, y) = 𝟙_{x + y ≤ t}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row2_indicator_add_le (t : ℝ) :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} 1) := by
  refine ⟨refutation_two_of_neg (a₀ := t / 2 - 1) (b₀ := t / 2 + 1)
      (a₁ := t / 2 - 1) (b₁ := t / 2 + 1) (by linarith) (by linarith) ?_,
    refutation_two_of_neg (a₀ := t / 2) (b₀ := t / 2 + 1)
      (a₁ := t / 2) (b₁ := t / 2 + 1) (by linarith) (by linarith) ?_⟩
  · have h1 : (![t / 2 + 1, t / 2 + 1] : Fin 2 → ℝ) ∉ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h2 : (![t / 2 + 1, t / 2 - 1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h3 : (![t / 2 - 1, t / 2 + 1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h4 : (![t / 2 - 1, t / 2 - 1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
      Set.indicator_of_mem h4, Pi.one_apply]
    norm_num
  · have h1 : (![t / 2 + 1, t / 2 + 1] : Fin 2 → ℝ) ∉ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h2 : (![t / 2 + 1, t / 2] : Fin 2 → ℝ) ∉ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h3 : (![t / 2, t / 2 + 1] : Fin 2 → ℝ) ∉ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have h4 : (![t / 2, t / 2] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 0 + x 1 ≤ t} := by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    simp only [Pi.neg_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      Set.indicator_of_notMem h3, Set.indicator_of_mem h4, Pi.one_apply]
    norm_num

/-- **Counterexample to Table 7, Row 3 (`ℙ(X - Y ≤ t)`)**:
For every `t : ℝ`, neither `g(x, y) = 𝟙_{x - y ≤ t}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row3_indicator_sub_le (t : ℝ) :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 - x 1 ≤ t} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 - x 1 ≤ t} 1) :=
  refutation_two_indicator_pm
    (a₀ := t + 1) (b₀ := t + 3) (a₁ := 0) (b₁ := 2)
    (by linarith) (by norm_num)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (c₀ := t) (d₀ := t + 1) (c₁ := 0) (d₁ := 1)
    (by linarith) zero_lt_one
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    (by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)

/-- **Counterexample to Table 7, Row 5 (`ℙ(XY ≤ t)` for `t = 1`)**:
For `t = 1`, neither `g(x, y) = 𝟙_{x * y ≤ 1}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row5_indicator_mul :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 * x 1 ≤ 1} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 * x 1 ≤ 1} 1) :=
  ⟨not_isDeltaAntitonicTop_indicator_mul 1,
    not_isDeltaAntitonicTop_neg_indicator_mul_of_ne_zero one_ne_zero⟩

/-- **Counterexample to Table 7, Row 6 (`ℙ(X / Y ≤ t)` at `t = 1`)**:
Neither `g(x, y) = 𝟙_{x / y ≤ 1}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row6_indicator_div_le :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 / x 1 ≤ 1} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 / x 1 ≤ 1} 1) :=
  refutation_two_indicator_pm (a₀ := 2) (b₀ := 4) (a₁ := 1) (b₁ := 3)
    (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp) (by simp; norm_num) (by simp)
    (c₀ := 1) (d₀ := 2) (c₁ := 1) (d₁ := 2)
    one_lt_two one_lt_two
    (by simp) (by simp) (by simp; norm_num) (by simp)

/-- **Counterexample to Table 7, Row 7 (`ℙ(X / (X + Y) ≤ t)` at `t = 1 / 2`)**:
Neither `g(x, y) = 𝟙_{x / (x + y) ≤ 1 / 2}` nor `-g` is `IsDeltaAntitonicTop`. -/
theorem erratum_table7_row7_indicator_div_add_le :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 / (x 0 + x 1) ≤ 1 / 2} 1) ∧
      ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 / (x 0 + x 1) ≤ 1 / 2} 1) :=
  refutation_two_indicator_pm (a₀ := 2) (b₀ := 4) (a₁ := 1) (b₁ := 3)
    (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (c₀ := 1) (d₀ := 2) (c₁ := 1) (d₁ := 2)
    one_lt_two one_lt_two
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)

/-! ### 7. Counterexamples to Table 10, Rows 2, 3, 5 -/

private lemma range_three_eq_half_pairwise_abs (x y z : ℝ) :
    max (max x y) z - min (min x y) z = (|x - y| + |x - z| + |y - z|) / 2 := by
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (x - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (y - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h1, h2, h3] <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- **Counterexample to Table 10, Row 2 (expected minimum)**:
On `[0, 1]^3`, `iterFinDiff` of `min {x, y, z}` equals `1`, so `IsDeltaAntitonicTop g` holds
while `¬ IsDeltaAntitonicTop (-g)` (inverting Table 10 Row 2). -/
theorem erratum_table10_row2_min_three :
    iterFinDiff (![0, 0, 0]) (![1, 1, 1])
      (fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2)) 0 = 1 ∧
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2)) ∧
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2))) := by
  refine ⟨?_, isDeltaAntitonicTop_min_three, not_isDeltaAntitonicTop_neg_min_three⟩
  rw [iterFinDiff_three_eq]
  simp only [vec3_eval_zero, vec3_eval_one, vec3_eval_two]
  norm_num

/-- **Counterexample to Table 10, Row 3 (expected range)**:
The 3D top-order finite difference of `max {x, y, z} - min {x, y, z}` vanishes identically, so
both `g` and `-g` satisfy `IsDeltaAntitonicTop`. -/
theorem erratum_table10_row3_range_three :
    (∀ a b x : Fin 3 → ℝ,
      iterFinDiff a b (fun z : Fin 3 → ℝ ↦ max (max (z 0) (z 1)) (z 2) -
        min (min (z 0) (z 1)) (z 2)) x = 0) ∧
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) -
      min (min (x 0) (x 1)) (x 2)) ∧
    IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) -
      min (min (x 0) (x 1)) (x 2))) := by
  refine ⟨fun a b x ↦ ?_, isDeltaAntitonicTop_range_three⟩
  have hfun : (fun z : Fin 3 → ℝ ↦ max (max (z 0) (z 1)) (z 2) - min (min (z 0) (z 1)) (z 2)) =
      (fun z : Fin 3 → ℝ ↦ (|z 0 - z 1| + |z 0 - z 2| + |z 1 - z 2|) / 2) := by
    ext z; exact range_three_eq_half_pairwise_abs (z 0) (z 1) (z 2)
  rw [hfun, iterFinDiff_three_eq]
  simp only [vec3_eval_zero, vec3_eval_one, vec3_eval_two]
  linarith

/-- **Counterexample to Table 10, Row 5 (`ℙ(X < Y < Z)`)**:
`g(x, y, z) = 𝟙_{x < y ∧ y < z}` is not `IsDeltaAntitonicTop`, witnessed by
`[0, 3] × [1, 3] × [2, 4]`. -/
theorem erratum_table10_row5_not_isDeltaAntitonicTop :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 3 → ℝ | x 0 < x 1 ∧ x 1 < x 2} 1) := by
  refine refutation_three_of_neg (a₀ := 0) (b₀ := 3) (a₁ := 1) (b₁ := 3) (a₂ := 2) (b₂ := 4)
    (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    vec3_eval_zero, vec3_eval_one, vec3_eval_two]
  split_ifs <;> norm_num at *

/-- **Counterexample to Table 10, Row 5 (`ℙ(X < Y < Z)`)**:
`-g(x, y, z) = -𝟙_{x < y ∧ y < z}` is not `IsDeltaAntitonicTop`, witnessed by
`[1, 3] × [2, 4] × [2, 4]`. -/
theorem erratum_table10_row5_not_isDeltaAntitonicTop_neg :
    ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 3 → ℝ | x 0 < x 1 ∧ x 1 < x 2} 1) := by
  refine refutation_three_of_neg (a₀ := 1) (b₀ := 3) (a₁ := 2) (b₁ := 4) (a₂ := 2) (b₂ := 4)
    (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Pi.neg_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    vec3_eval_zero, vec3_eval_one, vec3_eval_two]
  split_ifs <;> norm_num at *

end Papers.arxiv_2607_26256
