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

public import PaperLib.Probability.ConvexOrder.SupermodularComparison
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_26256.Defs

/-!
# Classification of Statistical Functionals by Top-Order `Δ`-Antitonicity

This module formalizes the `Δ`-antitonicity classifications across Tables 6–10 of
`arXiv:2607.26256` (*Conditional copula representations and extremal bounds for multivariate
statistical functionals*), using the top-order finite difference operator `iterFinDiff` and
`IsDeltaAntitonicTop` from `Papers.«arxiv-2607.26256».Defs`:

* **Table 6 (`n = 2`, moment-based functionals)**:
  * `g(x, y) = x * y` and centered `g(x, y) = x * y - c`: `IsDeltaAntitonicTop g` and
    `¬ IsDeltaAntitonicTop (-g)`.
  * `g(x, y) = x / y` on positive `y` (`0 < a 1`): `IsDeltaAntitonicTop (-g)` on `(0, ∞)`
    hyperrectangles.
  * `g(x, y) = x / (x + y)` and `g(x, y) = y / (x + y)`: neither `g` nor `-g` is
    `IsDeltaAntitonicTop`, witnessed by explicit positive-quadrant hyperrectangles.
  * `g(x, y) = |x - y|` and `g(x, y) = |x - y|^r` (`1 ≤ r`): `IsDeltaAntitonicTop (-g)` and
    `¬ IsDeltaAntitonicTop g`.
  * `g(x, y) = |x - y|^r` (`0 < r < 1`): `0 ≤ iterFinDiff a b g x` holds on off-diagonal
    hyperrectangles (`b 0 ≤ a 1` or `b 1 ≤ a 0`), whereas global `IsDeltaAntitonicTop g` fails
    across the diagonal `x = y`.
* **Table 7 (`n = 2`, probability-based functionals)**:
  * `g(x, y) = 𝟙_{x ≤ s ∧ y ≤ t}`: `IsDeltaAntitonicTop g` and `¬ IsDeltaAntitonicTop (-g)`.
  * `g(x, y) = 𝟙_{x * y ≤ t}`: `IsDeltaAntitonicTop (-g)` holds at `t = 0` and fails for every
    `t ≠ 0`, while `¬ IsDeltaAntitonicTop g` holds for all `t : ℝ`.
* **Table 8 (`n = 2`, dependence and inequality measures)**:
  * Spearman's `ρ_s`, Kendall's `τ`, `Cov(X, F₂(Y))`, and Gini correlation `Γ_{X,Y}` (`c > 0`):
    `IsDeltaAntitonicTop g`.
  * Bivariate Gini index `G(X, Y) = |x - y| / c` (`c > 0`): `IsDeltaAntitonicTop (-g)`.
* **Table 9 (`n = 2`, entropy measures)**:
  * Univariate `g(x, y) = -Real.log (f₁ x)` satisfies both `IsDeltaAntitonicTop g` and
    `IsDeltaAntitonicTop (-g)`.
* **Table 10 (`n = 3`, trivariate functionals)**:
  * `max {x, y, z}` and `min {x, y, z}`: both satisfy `IsDeltaAntitonicTop g` and
    `¬ IsDeltaAntitonicTop (-g)` (repairing Table 10 Row 2).
  * `max {x, y, z} - min {x, y, z}`, `|x - y| + |x - z| + |y - z|`, and `|x| + |y| + |z|`:
    `iterFinDiff` vanishes identically, so both `IsDeltaAntitonicTop g` and
    `IsDeltaAntitonicTop (-g)` hold (repairing Table 10 Row 3).
  * `x * y * z`: `IsDeltaAntitonicTop g` and `¬ IsDeltaAntitonicTop (-g)`.

## Main declarations

* `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_mul_two`,
  `Papers.«arxiv-2607.26256».not_isDeltaAntitonicTop_neg_mul_two`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_cov_two`: product and covariance kernels.
* `Papers.«arxiv-2607.26256».iterFinDiff_neg_div_nonneg_of_pos`,
  `Papers.«arxiv-2607.26256».not_isDeltaAntitonicTop_div_add_left`,
  `Papers.«arxiv-2607.26256».not_isDeltaAntitonicTop_neg_div_add_left`: ratio kernels.
* `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_neg_abs_sub`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_neg_abs_sub_rpow`,
  `Papers.«arxiv-2607.26256».iterFinDiff_abs_sub_rpow_nonneg_of_offDiag`: power-difference kernels.
* `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_indicator_box`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_neg_indicator_mul_zero`,
  `Papers.«arxiv-2607.26256».not_isDeltaAntitonicTop_neg_indicator_mul_of_ne_zero`:
  indicator kernels.
* `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_spearman`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_kendall`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_giniCorr`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_neg_giniIndex`: dependence measures.
* `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_max_three`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_min_three`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_range_three`,
  `Papers.«arxiv-2607.26256».isDeltaAntitonicTop_mul_three`: trivariate classifications.

## Source correspondence

* Section 3 (`\label{sect:3}`),
  Tables `\label{tab:Delta-antitonic}`–`\label{tab:Delta-antitonic-Table5}`,
  lines 1182–1435 of `main_Roberto.tex`.
-/

public section

noncomputable section

open ProbabilityTheory Set

namespace Papers.arxiv_2607_26256

/-! ### 1. Auxiliary Finite-Difference Lemmas -/

private theorem not_isDeltaAntitonicTop_two_of_neg {g : (Fin 2 → ℝ) → ℝ}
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

/-- Explicit 3D alternating-sum expansion for `iterFinDiff`. -/
theorem iterFinDiff_three_eq (a b : Fin 3 → ℝ) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    iterFinDiff a b g x =
      g ![b 0, b 1, b 2] - g ![b 0, b 1, a 2] - g ![b 0, a 1, b 2] + g ![b 0, a 1, a 2] -
      g ![a 0, b 1, b 2] + g ![a 0, b 1, a 2] + g ![a 0, a 1, b 2] - g ![a 0, a 1, a 2] := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 (insert 2 ∅)) := by
    ext i; fin_cases i <;> simp
  rw [iterFinDiff_def, huniv, subsetFinDiff_insert (by simp)]
  simp only [finDiffCoord_def,
    subsetFinDiff_insert (by simp : (1 : Fin 3) ∉ insert (2 : Fin 3) ∅),
    subsetFinDiff_insert (by simp : (2 : Fin 3) ∉ (∅ : Finset (Fin 3))),
    subsetFinDiff_empty]
  have h000 : Function.update (Function.update (Function.update x 0 (b 0)) 1 (b 1)) 2 (b 2) =
      ![b 0, b 1, b 2] := by ext j; fin_cases j <;> simp
  have h001 : Function.update (Function.update (Function.update x 0 (b 0)) 1 (b 1)) 2 (a 2) =
      ![b 0, b 1, a 2] := by ext j; fin_cases j <;> simp
  have h010 : Function.update (Function.update (Function.update x 0 (b 0)) 1 (a 1)) 2 (b 2) =
      ![b 0, a 1, b 2] := by ext j; fin_cases j <;> simp
  have h011 : Function.update (Function.update (Function.update x 0 (b 0)) 1 (a 1)) 2 (a 2) =
      ![b 0, a 1, a 2] := by ext j; fin_cases j <;> simp
  have h100 : Function.update (Function.update (Function.update x 0 (a 0)) 1 (b 1)) 2 (b 2) =
      ![a 0, b 1, b 2] := by ext j; fin_cases j <;> simp
  have h101 : Function.update (Function.update (Function.update x 0 (a 0)) 1 (b 1)) 2 (a 2) =
      ![a 0, b 1, a 2] := by ext j; fin_cases j <;> simp
  have h110 : Function.update (Function.update (Function.update x 0 (a 0)) 1 (a 1)) 2 (b 2) =
      ![a 0, a 1, b 2] := by ext j; fin_cases j <;> simp
  have h111 : Function.update (Function.update (Function.update x 0 (a 0)) 1 (a 1)) 2 (a 2) =
      ![a 0, a 1, a 2] := by ext j; fin_cases j <;> simp
  rw [h000, h001, h010, h011, h100, h101, h110, h111]
  ring

@[simp] private lemma vec3_zero (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

private theorem not_isDeltaAntitonicTop_three_of_neg {g : (Fin 3 → ℝ) → ℝ}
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
  simp only [vec3_zero, vec3_one, vec3_two] at hdiff
  linarith

/-! ### 2. Table 6 (`n = 2`, Moment-Based Functionals) -/

/-- Table 6, Row 1 (`𝔼[XY]`): `g(x, y) = x * y` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_mul_two :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  exact isSupermodular2D_mul

/-- Table 6, Row 1 (`𝔼[XY]`): `-g(x, y) = -(x * y)` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_mul_two :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ x 0 * x 1)) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  exact not_isSupermodular2D_neg_mul

/-- Table 6, Row 2 (`Cov(X, Y)`): `g(x, y) = x * y - c` is `Δ`-antitonic for any constant `c`. -/
theorem isDeltaAntitonicTop_cov_two (c : ℝ) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 0 * x 1 - c) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  simpa [sub_eq_add_neg] using isSupermodular2D_mul.add (isSupermodular2D_const (-c))

/-- Table 6, Row 2 (`Cov(X, Y)`): `-g(x, y) = -(x * y - c)` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_cov_two (c : ℝ) :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ x 0 * x 1 - c)) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1)
    zero_lt_one zero_lt_one ?_
  simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Table 6, Row 3 (`𝔼[X / Y]`): on hyperrectangles with positive second coordinate (`0 < a 1`),
`-(x / y)` has nonnegative top-order finite difference. -/
theorem iterFinDiff_neg_div_nonneg_of_pos {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) (hy : 0 < a 1) (x : Fin 2 → ℝ) :
    0 ≤ iterFinDiff a b (-(fun z : Fin 2 → ℝ ↦ z 0 / z 1)) x := by
  rw [iterFinDiff_two_eq]
  simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hb₁ : 0 < b 1 := hy.trans ha₁
  have hnum : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (sub_pos.mpr ha₀) (sub_pos.mpr ha₁)
  have hden : 0 < a 1 * b 1 := mul_pos hy hb₁
  have hid :
      -(b 0 / b 1) - -(b 0 / a 1) - -(a 0 / b 1) + -(a 0 / a 1) =
        ((b 0 - a 0) * (b 1 - a 1)) / (a 1 * b 1) := by
    field_simp
    ring
  rw [hid]
  exact (div_pos hnum hden).le

/-- Table 6, Row 3 (`𝔼[X / Y]`): `g(x, y) = x / y` fails `Δ`-antitonicity even on `(0, ∞)^2`. -/
theorem not_isDeltaAntitonicTop_div :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 0 / x 1) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 2)
    one_lt_two one_lt_two ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 4 (`𝔼[X / (X + Y)]`): `g(x, y) = x / (x + y)` is not `Δ`-antitonic,
witnessed by `[1, 2] × [1, 3] ⊂ (0, ∞)^2`. -/
theorem not_isDeltaAntitonicTop_div_add_left :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 0 / (x 0 + x 1)) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 3)
    one_lt_two (by norm_num) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 4 (`𝔼[X / (X + Y)]`): `-g(x, y) = -(x / (x + y))` is not `Δ`-antitonic,
witnessed by `[1, 3] × [1, 2] ⊂ (0, ∞)^2`. -/
theorem not_isDeltaAntitonicTop_neg_div_add_left :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ x 0 / (x 0 + x 1))) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 3) (a₁ := 1) (b₁ := 2)
    (by norm_num) one_lt_two ?_
  simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 5 (`𝔼[Y / (X + Y)]`): `g(x, y) = y / (x + y)` is not `Δ`-antitonic,
witnessed by `[1, 3] × [1, 2] ⊂ (0, ∞)^2`. -/
theorem not_isDeltaAntitonicTop_div_add_right :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 1 / (x 0 + x 1)) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 3) (a₁ := 1) (b₁ := 2)
    (by norm_num) one_lt_two ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 5 (`𝔼[Y / (X + Y)]`): `-g(x, y) = -(y / (x + y))` is not `Δ`-antitonic,
witnessed by `[1, 2] × [1, 3] ⊂ (0, ∞)^2`. -/
theorem not_isDeltaAntitonicTop_neg_div_add_right :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ x 1 / (x 0 + x 1))) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 3)
    one_lt_two (by norm_num) ?_
  simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 6 (`𝔼|X - Y|`): `g(x, y) = -|x - y|` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_neg_abs_sub :
    IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ |x 0 - x 1|)) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  simpa using isSupermodular2D_neg_abs_sub_rpow le_rfl

/-- Table 6, Row 6 (`𝔼|X - Y|`): `g(x, y) = |x - y|` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_abs_sub :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1)
    zero_lt_one zero_lt_one ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Table 6, Row 8 (`𝔼|X - Y|^r`, `r ≥ 1`): `-|x - y|^r` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_neg_abs_sub_rpow {r : ℝ} (hr : 1 ≤ r) :
    IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ |x 0 - x 1| ^ r)) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  exact isSupermodular2D_neg_abs_sub_rpow hr

/-- Table 6, Row 7–8 (`𝔼|X - Y|^r`, `r > 0`): `|x - y|^r` is not globally `Δ`-antitonic across
the diagonal `x = y`. -/
theorem not_isDeltaAntitonicTop_abs_sub_rpow {r : ℝ} (hr : 0 < r) :
    ¬ IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| ^ r) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1)
    zero_lt_one zero_lt_one ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, sub_zero,
    zero_sub, abs_neg, abs_one, Real.one_rpow, Real.zero_rpow hr.ne']
  norm_num

private lemma rpow_concave_box_ineq {r u δ ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (hδ : 0 < δ) (hε : 0 < ε) :
    (u + δ + ε) ^ r - (u + δ) ^ r ≤ (u + ε) ^ r - u ^ r := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := Real.concaveOn_rpow hr0 hr1
  have hz : u + δ + ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hs1 := hconc.slope_anti_adjacent (x := u) (y := u + δ) (z := u + δ + ε)
    hu hz (by linarith) (by linarith)
  have hs2 := hconc.slope_anti_adjacent (x := u) (y := u + ε) (z := u + δ + ε)
    hu hz (by linarith) (by linarith)
  have hd1 : u + δ + ε - (u + δ) = ε := by ring
  have hd2 : u + δ - u = δ := by ring
  have hd3 : u + δ + ε - (u + ε) = δ := by ring
  have hd4 : u + ε - u = ε := by ring
  rw [hd1, hd2] at hs1
  rw [hd3, hd4] at hs2
  have h1 : δ * ((u + δ + ε) ^ r - (u + δ) ^ r) ≤ ε * ((u + δ) ^ r - u ^ r) := by
    have := (div_le_div_iff₀ hε hδ).mp hs1
    linarith [mul_comm δ ((u + δ + ε) ^ r - (u + δ) ^ r), mul_comm ε ((u + δ) ^ r - u ^ r)]
  have h2 : ε * ((u + δ + ε) ^ r - (u + ε) ^ r) ≤ δ * ((u + ε) ^ r - u ^ r) := by
    have := (div_le_div_iff₀ hδ hε).mp hs2
    linarith [mul_comm ε ((u + δ + ε) ^ r - (u + ε) ^ r), mul_comm δ ((u + ε) ^ r - u ^ r)]
  have hsum : (δ + ε) * ((u + δ + ε) ^ r - (u + δ) ^ r) ≤ (δ + ε) * ((u + ε) ^ r - u ^ r) := by
    linarith
  exact le_of_mul_le_mul_left hsum (by linarith)

/-- Table 6, Row 7 (`𝔼|X - Y|^r`, `0 < r < 1`): on off-diagonal hyperrectangles (`b 0 ≤ a 1` or
`b 1 ≤ a 0`), `|x - y|^r` has nonnegative top-order finite difference. -/
theorem iterFinDiff_abs_sub_rpow_nonneg_of_offDiag {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {a b : Fin 2 → ℝ} (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1)
    (hoff : b 0 ≤ a 1 ∨ b 1 ≤ a 0) (x : Fin 2 → ℝ) :
    0 ≤ iterFinDiff a b (fun z : Fin 2 → ℝ ↦ |z 0 - z 1| ^ r) x := by
  rw [iterFinDiff_two_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hoff with hle | hle
  · rw [abs_of_nonpos (by linarith : b 0 - b 1 ≤ 0),
      abs_of_nonpos (by linarith : b 0 - a 1 ≤ 0),
      abs_of_nonpos (by linarith : a 0 - b 1 ≤ 0),
      abs_of_nonpos (by linarith : a 0 - a 1 ≤ 0)]
    have hbox := rpow_concave_box_ineq hr0.le hr1
      (u := a 1 - b 0) (δ := b 0 - a 0) (ε := b 1 - a 1)
      (by linarith) (by linarith) (by linarith)
    have e1 : a 1 - b 0 + (b 0 - a 0) + (b 1 - a 1) = b 1 - a 0 := by ring
    have e2 : a 1 - b 0 + (b 0 - a 0) = a 1 - a 0 := by ring
    have e3 : a 1 - b 0 + (b 1 - a 1) = b 1 - b 0 := by ring
    rw [e1, e2, e3] at hbox
    have s1 : -(b 0 - b 1) = b 1 - b 0 := by ring
    have s2 : -(b 0 - a 1) = a 1 - b 0 := by ring
    have s3 : -(a 0 - b 1) = b 1 - a 0 := by ring
    have s4 : -(a 0 - a 1) = a 1 - a 0 := by ring
    rw [s1, s2, s3, s4]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ b 0 - b 1),
      abs_of_nonneg (by linarith : 0 ≤ b 0 - a 1),
      abs_of_nonneg (by linarith : 0 ≤ a 0 - b 1),
      abs_of_nonneg (by linarith : 0 ≤ a 0 - a 1)]
    have hbox := rpow_concave_box_ineq hr0.le hr1
      (u := a 0 - b 1) (δ := b 1 - a 1) (ε := b 0 - a 0)
      (by linarith) (by linarith) (by linarith)
    have e1 : a 0 - b 1 + (b 1 - a 1) + (b 0 - a 0) = b 0 - a 1 := by ring
    have e2 : a 0 - b 1 + (b 1 - a 1) = a 0 - a 1 := by ring
    have e3 : a 0 - b 1 + (b 0 - a 0) = b 0 - b 1 := by ring
    rw [e1, e2, e3] at hbox
    linarith

/-! ### 3. Table 7 (`n = 2`, Probability-Based Functionals) -/

/-- Table 7, Row 4 (`ℙ(X ≤ s, Y ≤ t)`): `g(x, y) = 𝟙_{x ≤ s ∧ y ≤ t}` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_indicator_box (s t : ℝ) :
    IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 ≤ s ∧ x 1 ≤ t} 1) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  have heq : (fun x y : ℝ ↦ Set.indicator {z : Fin 2 → ℝ | z 0 ≤ s ∧ z 1 ≤ t} 1 ![x, y]) =
      (fun x y : ℝ ↦ (Set.Iic s).indicator (1 : ℝ → ℝ) x *
        (Set.Iic t).indicator (1 : ℝ → ℝ) y) := by
    ext x y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx : x ≤ s <;> by_cases hy : y ≤ t <;> simp [hx, hy]
  rw [heq]
  exact isSupermodular2D_indicator_Iic s t

/-- Table 7, Row 4 (`ℙ(X ≤ s, Y ≤ t)`): `-𝟙_{x ≤ s ∧ y ≤ t}` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_indicator_box (s t : ℝ) :
    ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 ≤ s ∧ x 1 ≤ t} 1) := by
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := s) (b₀ := s + 1) (a₁ := t) (b₁ := t + 1)
    (by linarith) (by linarith) ?_
  simp only [Pi.neg_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> norm_num

/-- Table 7, Row 5 (`ℙ(XY ≤ t)` at `t = 0`): `-𝟙_{x * y ≤ 0}` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_neg_indicator_mul_zero :
    IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 * x 1 ≤ 0} 1) := by
  rw [isDeltaAntitonicTop_def]
  intro a b hab x
  rw [iterFinDiff_two_eq]
  simp only [Pi.neg_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha₀ : a 0 < b 0 := hab 0
  have ha₁ : a 1 < b 1 := hab 1
  have h_imp22 : b 0 * b 1 ≤ 0 → b 0 * a 1 ≤ 0 ∨ a 0 * b 1 ≤ 0 := by
    intro h22
    rcases lt_trichotomy (b 0) 0 with hbx | hbx | hbx
    · right
      have hby : 0 ≤ b 1 := nonneg_of_mul_nonpos_right h22 hbx
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hby
    · left; simp [hbx]
    · left
      have hby : b 1 ≤ 0 := nonpos_of_mul_nonpos_right h22 hbx
      exact mul_nonpos_of_nonneg_of_nonpos hbx.le (by linarith)
  have h_imp11 : a 0 * a 1 ≤ 0 → b 0 * a 1 ≤ 0 ∨ a 0 * b 1 ≤ 0 := by
    intro h11
    rcases lt_trichotomy (a 0) 0 with hx0 | hx0 | hx0
    · right
      have hy0 : 0 ≤ a 1 := nonneg_of_mul_nonpos_right h11 hx0
      exact mul_nonpos_of_nonpos_of_nonneg hx0.le (by linarith)
    · right; simp [hx0]
    · left
      have hy0 : a 1 ≤ 0 := nonpos_of_mul_nonpos_right h11 hx0
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
  have h_both : b 0 * b 1 ≤ 0 → a 0 * a 1 ≤ 0 → b 0 * a 1 ≤ 0 ∧ a 0 * b 1 ≤ 0 := by
    intro h22 h11
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy (a 0) 0 with hx0 | hx0 | hx0
      · have hy0 : 0 ≤ a 1 := nonneg_of_mul_nonpos_right h11 hx0
        rcases le_or_gt (b 0) 0 with hbx | hbx
        · exact mul_nonpos_of_nonpos_of_nonneg hbx hy0
        · have hby : b 1 ≤ 0 := nonpos_of_mul_nonpos_right h22 hbx
          linarith
      · have hby : b 1 ≤ 0 := nonpos_of_mul_nonpos_right h22 (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · have hy0 : a 1 ≤ 0 := nonpos_of_mul_nonpos_right h11 hx0
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
    · rcases lt_trichotomy (b 0) 0 with hbx | hbx | hbx
      · have hby : 0 ≤ b 1 := nonneg_of_mul_nonpos_right h22 hbx
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hby
      · have hy0 : 0 ≤ a 1 := nonneg_of_mul_nonpos_right h11 (by linarith : a 0 < 0)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have hby : b 1 ≤ 0 := nonpos_of_mul_nonpos_right h22 hbx
        rcases le_or_gt 0 (a 0) with hx0 | hx0
        · exact mul_nonpos_of_nonneg_of_nonpos hx0 hby
        · have hy0 : 0 ≤ a 1 := nonneg_of_mul_nonpos_right h11 hx0
          linarith
  by_cases h22 : b 0 * b 1 ≤ 0 <;> by_cases h11 : a 0 * a 1 ≤ 0 <;>
    by_cases h21 : b 0 * a 1 ≤ 0 <;> by_cases h12 : a 0 * b 1 ≤ 0 <;>
    simp only [h22, h11, h21, h12, ↓reduceIte] <;> norm_num
  · exact absurd (h_both h22 h11).2 h12
  · exact absurd (h_both h22 h11).1 h21
  · exact absurd (h_both h22 h11).1 h21
  · rcases h_imp22 h22 with h1 | h2
    · exact absurd h1 h21
    · exact absurd h2 h12
  · rcases h_imp11 h11 with h1 | h2
    · exact absurd h1 h21
    · exact absurd h2 h12

/-- Table 7, Row 5 (`ℙ(XY ≤ t)` for `t ≠ 0`): `-𝟙_{x * y ≤ t}` fails `Δ`-antitonicity whenever
`t ≠ 0`. -/
theorem not_isDeltaAntitonicTop_neg_indicator_mul_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ¬ IsDeltaAntitonicTop (-Set.indicator {x : Fin 2 → ℝ | x 0 * x 1 ≤ t} 1) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine not_isDeltaAntitonicTop_two_of_neg (a₀ := 1) (b₀ := 2) (a₁ := t) (b₁ := t / 2)
      one_lt_two (by linarith) ?_
    simp only [Pi.neg_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h1 : 2 * (t / 2) ≤ t <;> by_cases h2 : 2 * t ≤ t <;>
      by_cases h3 : 1 * (t / 2) ≤ t <;> by_cases h4 : 1 * t ≤ t <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;> linarith
  · refine not_isDeltaAntitonicTop_two_of_neg
      (a₀ := 1) (b₀ := 2) (a₁ := 3 / 4 * t) (b₁ := 3 / 2 * t)
      one_lt_two (by linarith) ?_
    simp only [Pi.neg_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h1 : 2 * (3 / 2 * t) ≤ t <;> by_cases h2 : 2 * (3 / 4 * t) ≤ t <;>
      by_cases h3 : 1 * (3 / 2 * t) ≤ t <;> by_cases h4 : 1 * (3 / 4 * t) ≤ t <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;> linarith

/-- Table 7, Row 5 (`ℙ(XY ≤ t)`): `𝟙_{x * y ≤ t}` is not `Δ`-antitonic for any `t : ℝ`. -/
theorem not_isDeltaAntitonicTop_indicator_mul (t : ℝ) :
    ¬ IsDeltaAntitonicTop (Set.indicator {x : Fin 2 → ℝ | x 0 * x 1 ≤ t} 1) := by
  set M : ℝ := |t| + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |t| := abs_nonneg t
    linarith
  have hMpos : 0 < M := by linarith
  have hMM : t < M * M := by
    have h1 : M ≤ M * M := le_mul_of_one_le_left hMpos.le hM1
    have h2 : t ≤ |t| := le_abs_self t
    linarith
  have hnegMM : -(M * M) ≤ t := by
    have h1 : M ≤ M * M := le_mul_of_one_le_left hMpos.le hM1
    have h2 : -|t| ≤ t := neg_abs_le t
    linarith
  refine not_isDeltaAntitonicTop_two_of_neg (a₀ := -M) (b₀ := M) (a₁ := -M) (b₁ := M)
    (by linarith) (by linarith) ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, neg_mul, neg_neg]
  have h1 : ¬ (M * M ≤ t) := not_le.mpr hMM
  simp [h1, hnegMM]

/-! ### 4. Table 8 (`n = 2`, Dependence and Inequality Measures) -/

/-- Table 8, Row 1 (Spearman's `ρ_s`): `g(x, y) = 12 F₁(x) F₂(y) - 3` is `Δ`-antitonic for
monotone marginals `F₁, F₂`. -/
theorem isDeltaAntitonicTop_spearman {F₁ F₂ : ℝ → ℝ} (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ 12 * F₁ (x 0) * F₂ (x 1) - 3) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  have hsm := ((isSupermodular2D_mul_of_monotone hF₁ hF₂).const_smul (c := 12) (by norm_num)).add
    (isSupermodular2D_const (-3))
  simpa [mul_assoc, sub_eq_add_neg] using hsm

/-- Table 8, Row 2 (Kendall's `τ`): `g(x, y) = 4 C(F₁(x), F₂(y)) - 1` is `Δ`-antitonic for
any bivariate copula `C` and monotone marginals `F₁, F₂`. -/
theorem isDeltaAntitonicTop_kendall (C : Copula) {F₁ F₂ : ℝ → ℝ}
    (hF₁ : Monotone F₁) (hF₂ : Monotone F₂) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ 4 * C.cdf (F₁ (x 0)) (F₂ (x 1)) - 1) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  have hsm := (((isSupermodular2D_copula_cdf C).comp_monotone hF₁ hF₂).const_smul
    (c := 4) (by norm_num)).add (isSupermodular2D_const (-1))
  simpa [sub_eq_add_neg] using hsm

/-- Table 8, Row 3 (`Cov(X, F₂(Y))`): `g(x, y) = x F₂(y) - μ_X / 2` is `Δ`-antitonic for
monotone `F₂`. -/
theorem isDeltaAntitonicTop_cov_cdf {F₂ : ℝ → ℝ} (hF₂ : Monotone F₂) (μX : ℝ) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ x 0 * F₂ (x 1) - μX / 2) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  simpa [sub_eq_add_neg] using
    (isSupermodular2D_mul_of_monotone monotone_id hF₂).add (isSupermodular2D_const (-(μX / 2)))

/-- Table 8, Row 4 (Gini correlation `Γ_{X,Y}`): `g(x, y) = (x F₂(y) - μ_X / 2) / c` is
`Δ`-antitonic for monotone `F₂` and `0 < c`. -/
theorem isDeltaAntitonicTop_giniCorr {F₂ : ℝ → ℝ} (hF₂ : Monotone F₂) (μX : ℝ)
    {c : ℝ} (hc : 0 < c) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ (x 0 * F₂ (x 1) - μX / 2) / c) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  have hbase : IsSupermodular2D (fun x y : ℝ ↦ x * F₂ y - μX / 2) := by
    simpa [sub_eq_add_neg] using
      (isSupermodular2D_mul_of_monotone monotone_id hF₂).add (isSupermodular2D_const (-(μX / 2)))
  simpa [div_eq_inv_mul] using hbase.const_smul (inv_nonneg.mpr hc.le)

/-- Table 8, Row 5 (bivariate Gini index `G(X, Y)`): `-(|x - y| / c)` is `Δ`-antitonic for
`0 < c`. -/
theorem isDeltaAntitonicTop_neg_giniIndex {c : ℝ} (hc : 0 < c) :
    IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ |x 0 - x 1| / c)) := by
  rw [isDeltaAntitonicTop_two_iff_isSupermodular2D]
  have hsm := (isSupermodular2D_neg_abs_sub_rpow le_rfl).const_smul (inv_nonneg.mpr hc.le)
  simpa [div_eq_inv_mul, neg_div] using hsm

/-! ### 5. Table 9 (`n = 2`, Entropy Measures) -/

/-- Table 9, Row 1 (Shannon entropy `H(X)`): a univariate integrand `g(x, y) = -log(f₁(x))` has
vanishing top-order finite difference, so both `g` and `-g` are `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_shannonEntropy (f₁ : ℝ → ℝ) :
    IsDeltaAntitonicTop (fun x : Fin 2 → ℝ ↦ -Real.log (f₁ (x 0))) ∧
      IsDeltaAntitonicTop (-(fun x : Fin 2 → ℝ ↦ -Real.log (f₁ (x 0)))) := by
  simp only [isDeltaAntitonicTop_def]
  constructor <;> intro a b _ x <;> rw [iterFinDiff_two_eq] <;> simp

/-! ### 6. Table 10 (`n = 3`, Trivariate Functionals) -/

private lemma monotone_sub_max (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂) :
    Monotone (fun z : ℝ ↦ max m₁ z - max m₂ z) := by
  intro z₁ z₂ hz
  rcases le_total z₁ m₁ with h1 | h1 <;> rcases le_total z₁ m₂ with h2 | h2 <;>
    rcases le_total z₂ m₁ with h3 | h3 <;> rcases le_total z₂ m₂ with h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> linarith

private lemma monotone_sub_min (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂) :
    Monotone (fun z : ℝ ↦ min m₂ z - min m₁ z) := by
  intro z₁ z₂ hz
  rcases le_total z₁ m₁ with h1 | h1 <;> rcases le_total z₁ m₂ with h2 | h2 <;>
    rcases le_total z₂ m₁ with h3 | h3 <;> rcases le_total z₂ m₂ with h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> linarith

/-- Table 10, Row 1 (expected maximum): `g(x, y, z) = max {x, y, z}` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_max_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2)) := by
  rw [isDeltaAntitonicTop_def]
  intro a b hab x
  rw [iterFinDiff_three_eq]
  simp only [vec3_zero, vec3_one, vec3_two]
  have ha₀ : a 0 ≤ b 0 := (hab 0).le
  have ha₁ : a 1 ≤ b 1 := (hab 1).le
  have ha₂ : a 2 ≤ b 2 := (hab 2).le
  set m₁₁ := max (a 0) (a 1)
  set m₁₂ := max (a 0) (b 1)
  set m₂₁ := max (b 0) (a 1)
  set m₂₂ := max (b 0) (b 1)
  have hm_max : max m₁₂ m₂₁ = m₂₂ := by
    dsimp [m₁₂, m₂₁, m₂₂]
    simp only [max_def]
    split_ifs <;> linarith
  have hm_le : m₁₁ ≤ min m₁₂ m₂₁ := by
    refine le_min ?_ ?_
    · exact max_le_max_left (a 0) ha₁
    · exact max_le_max_right (a 1) ha₀
  have hslice : ∀ z : ℝ,
      max m₂₂ z - max m₂₁ z - max m₁₂ z + max m₁₁ z = max m₁₁ z - max (min m₁₂ m₂₁) z := by
    intro z
    have h1 : max m₁₂ z + max m₂₁ z = max (min m₁₂ m₂₁) z + max (max m₁₂ m₂₁) z := by
      rcases le_total m₁₂ m₂₁ with h | h <;>
        simp [h, add_comm]
    rw [← hm_max]
    linarith
  have hmono := monotone_sub_max m₁₁ (min m₁₂ m₂₁) hm_le ha₂
  have hb₂ := hslice (b 2)
  have ha₂' := hslice (a 2)
  linarith

/-- Table 10, Row 1 (expected maximum): `-max {x, y, z}` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_max_three :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2))) := by
  refine not_isDeltaAntitonicTop_three_of_neg
    (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
    zero_lt_one zero_lt_one zero_lt_one ?_
  simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two]
  norm_num

/-- Table 10, Row 2 (expected minimum, repaired): `g(x, y, z) = min {x, y, z}` is
`Δ`-antitonic. -/
theorem isDeltaAntitonicTop_min_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2)) := by
  rw [isDeltaAntitonicTop_def]
  intro a b hab x
  rw [iterFinDiff_three_eq]
  simp only [vec3_zero, vec3_one, vec3_two]
  have ha₀ : a 0 ≤ b 0 := (hab 0).le
  have ha₁ : a 1 ≤ b 1 := (hab 1).le
  have ha₂ : a 2 ≤ b 2 := (hab 2).le
  set m₁₁ := min (a 0) (a 1)
  set m₁₂ := min (a 0) (b 1)
  set m₂₁ := min (b 0) (a 1)
  set m₂₂ := min (b 0) (b 1)
  have hm_min : min m₁₂ m₂₁ = m₁₁ := by
    dsimp [m₁₁, m₁₂, m₂₁]
    simp only [min_def]
    split_ifs <;> linarith
  have hm_le : max m₁₂ m₂₁ ≤ m₂₂ := by
    refine max_le ?_ ?_
    · exact min_le_min_right (b 1) ha₀
    · exact min_le_min_left (b 0) ha₁
  have hslice : ∀ z : ℝ,
      min m₂₂ z - min m₂₁ z - min m₁₂ z + min m₁₁ z = min m₂₂ z - min (max m₁₂ m₂₁) z := by
    intro z
    have h1 : min m₁₂ z + min m₂₁ z = min (min m₁₂ m₂₁) z + min (max m₁₂ m₂₁) z := by
      rcases le_total m₁₂ m₂₁ with h | h <;>
        simp [h, add_comm]
    rw [← hm_min]
    linarith
  have hmono := monotone_sub_min (max m₁₂ m₂₁) m₂₂ hm_le ha₂
  have hb₂ := hslice (b 2)
  have ha₂' := hslice (a 2)
  linarith

/-- Table 10, Row 2 (expected minimum, repaired): `-min {x, y, z}` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_min_three :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2))) := by
  refine not_isDeltaAntitonicTop_three_of_neg
    (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
    zero_lt_one zero_lt_one zero_lt_one ?_
  simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two]
  norm_num

private lemma max_sub_min_three_eq_half_pairwise_abs (x y z : ℝ) :
    max (max x y) z - min (min x y) z = (|x - y| + |x - z| + |y - z|) / 2 := by
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (x - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (y - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h1, h2, h3] <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Table 10, Row 4 (pairwise absolute difference): `g(x, y, z) = |x - y| + |x - z| + |y - z|`
has vanishing 3D top-order finite difference, so both `g` and `-g` are `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_pairwise_abs_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ |x 0 - x 1| + |x 0 - x 2| + |x 1 - x 2|) ∧
      IsDeltaAntitonicTop
        (-(fun x : Fin 3 → ℝ ↦ |x 0 - x 1| + |x 0 - x 2| + |x 1 - x 2|)) := by
  simp only [isDeltaAntitonicTop_def]
  constructor <;> intro a b _ x <;> rw [iterFinDiff_three_eq] <;>
    simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two] <;>
    linarith

/-- Table 10, Row 3 (expected range, repaired): `g(x, y, z) = max {x, y, z} - min {x, y, z}`
has vanishing 3D top-order finite difference, so both `g` and `-g` are `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_range_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) -
        min (min (x 0) (x 1)) (x 2)) ∧
      IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) -
        min (min (x 0) (x 1)) (x 2))) := by
  have hfun : (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) - min (min (x 0) (x 1)) (x 2)) =
      (fun x : Fin 3 → ℝ ↦ (|x 0 - x 1| + |x 0 - x 2| + |x 1 - x 2|) / 2) := by
    ext x; exact max_sub_min_three_eq_half_pairwise_abs (x 0) (x 1) (x 2)
  rw [hfun]
  simp only [isDeltaAntitonicTop_def]
  constructor <;> intro a b _ x <;> rw [iterFinDiff_three_eq] <;>
    simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two] <;>
    linarith

/-- Table 10, Row 6 (expected product): `g(x, y, z) = x * y * z` is `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_mul_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) := by
  rw [isDeltaAntitonicTop_def]
  intro a b hab x
  rw [iterFinDiff_three_eq]
  simp only [vec3_zero, vec3_one, vec3_two]
  have hid :
      b 0 * b 1 * b 2 - b 0 * b 1 * a 2 - b 0 * a 1 * b 2 + b 0 * a 1 * a 2 -
        a 0 * b 1 * b 2 + a 0 * b 1 * a 2 + a 0 * a 1 * b 2 - a 0 * a 1 * a 2 =
        (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2) := by ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hab 0).le) (sub_nonneg.mpr (hab 1).le))
    (sub_nonneg.mpr (hab 2).le)

/-- Table 10, Row 6 (expected product): `-x * y * z` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonicTop_neg_mul_three :
    ¬ IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2)) := by
  refine not_isDeltaAntitonicTop_three_of_neg
    (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
    zero_lt_one zero_lt_one zero_lt_one ?_
  simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two]
  norm_num

/-- Table 10, Row 7 (expected `L_1` norm): `g(x, y, z) = |x| + |y| + |z|` has vanishing 3D
top-order finite difference, so both `g` and `-g` are `Δ`-antitonic. -/
theorem isDeltaAntitonicTop_l1_norm_three :
    IsDeltaAntitonicTop (fun x : Fin 3 → ℝ ↦ |x 0| + |x 1| + |x 2|) ∧
      IsDeltaAntitonicTop (-(fun x : Fin 3 → ℝ ↦ |x 0| + |x 1| + |x 2|)) := by
  simp only [isDeltaAntitonicTop_def]
  constructor <;> intro a b _ x <;> rw [iterFinDiff_three_eq] <;>
    simp only [Pi.neg_apply, vec3_zero, vec3_one, vec3_two] <;>
    linarith

end Papers.arxiv_2607_26256
