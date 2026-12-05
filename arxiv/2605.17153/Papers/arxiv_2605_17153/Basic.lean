module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Verification Instances, Robustness Margins, and Matrix Norm Primitives

This module defines the foundational mathematical vocabulary for adversarial robustness
verification instances from `arXiv:2605.17153v1` (Section 2 and Appendix A):

1. **Verification instances and robustness margins**: per-class margins `perClassMargin f y k x`,
   overall classification margin `margin f y x`, $\ell_\infty$ closed balls `linftyClosedBall x₀ ε`,
   binary sign-constancy robustness `IsBinaryRobustOn`, and margin-certified robustness
   predicates `IsRobustOn` and `IsRobustWithMarginOn`.
2. **Vector and matrix norms**: finite-dimensional $\ell_1$ norm `l1Norm`, $\ell_2$ norm `l2Norm`,
   row-wise $(2,\infty)$-norm `matrixTwoInftyNorm`, Frobenius norm `matrixFrobeniusNorm`, and
   $\ell_2 \to \ell_2$ operator norm `matrixL2OpNorm` (via `Matrix.piLpCLM ℝ 2 2`), together with
   standard norm inequalities (Hölder $\ell_1$–$\ell_\infty$, $\ell_2 \le \sqrt{d}\,\ell_\infty$,
   Frobenius $\le \sqrt{n}\,(2,\infty)$, transpose invariance of `matrixL2OpNorm`, and matrix
   bilinear form bounds).

## Main declarations

- Margins and robustness: `perClassMargin`, `margin`, `linftyClosedBall`, `IsRobustOn`,
  `IsRobustWithMarginOn`, `IsBinaryRobustOn`, `isRobustOn_iff`, `isRobustWithMarginOn_iff`,
  `IsRobustWithMarginOn.isRobustOn`, `isBinaryRobustOn_of_pos_or_neg`.
- Vector and matrix norms: `l1Norm`, `l2Norm`, `matrixTwoInftyNorm`, `matrixFrobeniusNorm`,
  `matrixL2OpNorm`, `abs_dotProduct_le_l1Norm_mul_linfty`, `l2Norm_le_sqrt_mul_linfty`,
  `matrixFrobeniusNorm_le_sqrt_mul_twoInfty`, `matrixL2OpNorm_transpose`,
  `abs_dotProduct_mulVec_le_l2OpNorm`, `l2Norm_transpose_mulVec_le_l2OpNorm`.

## Source correspondence

From `main.tex`:

- Section 2 (`\label{sec:robust_constructions}`, L94–96): `perClassMargin`, `margin`,
  `linftyClosedBall`, `IsRobustOn`, `IsRobustWithMarginOn`.
- Appendix A.5–A.6:
  `matrixTwoInftyNorm`, `matrixFrobeniusNorm`, `matrixL2OpNorm`,
  `matrixFrobeniusNorm_le_sqrt_mul_twoInfty`, `abs_dotProduct_mulVec_le_l2OpNorm`,
  `l2Norm_transpose_mulVec_le_l2OpNorm`.
- Appendix A.7: `IsBinaryRobustOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17153

open scoped BigOperators NNReal RealInnerProductSpace
open Matrix

/-! ### Robustness Verification Instances and Margins -/

section Margins

/-- Per-class logit margin $\mu_k(x) = f(x)_y - f(x)_k$ comparing target class `y` against `k`. -/
def perClassMargin {X C : Type*} (f : X → C → ℝ) (y k : C) (x : X) : ℝ :=
  f x y - f x k

lemma perClassMargin_def {X C : Type*} (f : X → C → ℝ) (y k : C) (x : X) :
    perClassMargin f y k x = f x y - f x k := by rfl

@[simp]
lemma perClassMargin_apply {X C : Type*} (f : X → C → ℝ) (y k : C) (x : X) :
    perClassMargin f y k x = f x y - f x k := by rfl

/-- Overall classification margin $\mu(x) = \min_{k \neq y} (f(x)_y - f(x)_k)$ for a classifier
with finitely many classes `C` containing at least one competing class `k ≠ y`. When `C` is a
subsingleton, `margin` defaults to `0`. -/
noncomputable def margin {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) : ℝ :=
  if h : (Finset.univ.erase y).Nonempty then
    (Finset.univ.erase y).inf' h fun k ↦ perClassMargin f y k x
  else 0

lemma margin_def {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) :
    margin f y x =
      if h : (Finset.univ.erase y).Nonempty then
        (Finset.univ.erase y).inf' h fun k ↦ perClassMargin f y k x
      else 0 := by rfl

lemma margin_eq_inf' {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) (h : (Finset.univ.erase y).Nonempty) :
    margin f y x = (Finset.univ.erase y).inf' h fun k ↦ perClassMargin f y k x := by
  simp [margin_def, h]

lemma margin_le_perClassMargin {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) {k : C} (hk : k ≠ y) :
    margin f y x ≤ perClassMargin f y k x := by
  have hne : (Finset.univ.erase y).Nonempty := ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  rw [margin_eq_inf' f y x hne]
  exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

lemma le_margin_iff {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) (h : (Finset.univ.erase y).Nonempty) {γ : ℝ} :
    γ ≤ margin f y x ↔ ∀ k ≠ y, γ ≤ perClassMargin f y k x := by
  rw [margin_eq_inf' f y x h, Finset.le_inf'_iff]
  simp [Finset.mem_erase]

lemma lt_margin_iff {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (x : X) (h : (Finset.univ.erase y).Nonempty) {γ : ℝ} :
    γ < margin f y x ↔ ∀ k ≠ y, γ < perClassMargin f y k x := by
  rw [margin_eq_inf' f y x h, Finset.lt_inf'_iff]
  simp [Finset.mem_erase]

/-- Closed $\ell_\infty$ perturbation ball $\{x : \|x - x_0\|_\infty \le \varepsilon\}$ on any
finite-coordinate function space `ι → ℝ`. -/
def linftyClosedBall {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  Metric.closedBall x₀ ε

lemma linftyClosedBall_def {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) (ε : ℝ) :
    linftyClosedBall x₀ ε = Metric.closedBall x₀ ε := by rfl

@[simp]
lemma mem_linftyClosedBall_iff {ι : Type*} [Fintype ι] {x₀ x : ι → ℝ} {ε : ℝ} :
    x ∈ linftyClosedBall x₀ ε ↔ ‖x - x₀‖ ≤ ε := by
  simp [linftyClosedBall_def, Metric.mem_closedBall, dist_eq_norm]

lemma mem_linftyClosedBall_coord_iff {ι : Type*} [Fintype ι] {x₀ x : ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) :
    x ∈ linftyClosedBall x₀ ε ↔ ∀ i, |x i - x₀ i| ≤ ε := by
  rw [mem_linftyClosedBall_iff, pi_norm_le_iff_of_nonneg hε]
  simp [Real.norm_eq_abs]

lemma mem_linftyClosedBall_self {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    x₀ ∈ linftyClosedBall x₀ ε := by
  simp [hε]

/-- Robustness of a classifier `f : X → C → ℝ` for target class `y` on a perturbation set `B`:
every input `x ∈ B` strictly assigns top logit to `y` (`f x k < f x y` for all `k ≠ y`). -/
def IsRobustOn {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ k ≠ y, 0 < perClassMargin f y k x

lemma isRobustOn_def {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) :
    IsRobustOn f y B = (∀ x ∈ B, ∀ k ≠ y, 0 < perClassMargin f y k x) := by rfl

@[simp]
lemma isRobustOn_iff {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) :
    IsRobustOn f y B ↔ ∀ x ∈ B, ∀ k ≠ y, f x k < f x y := by
  simp [isRobustOn_def, perClassMargin_apply, sub_pos]

lemma isRobustOn_iff_margin_pos {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (B : Set X) (hne : (Finset.univ.erase y).Nonempty) :
    IsRobustOn f y B ↔ ∀ x ∈ B, 0 < margin f y x := by
  simp [lt_margin_iff f y _ hne]

/-- Robustness with margin at least `γ` (`0 < γ`) on a perturbation set `B`:
`γ ≤ f x y - f x k` for every `x ∈ B` and every `k ≠ y`. -/
def IsRobustWithMarginOn {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ x ∈ B, ∀ k ≠ y, γ ≤ perClassMargin f y k x

lemma isRobustWithMarginOn_def {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) (γ : ℝ) :
    IsRobustWithMarginOn f y B γ = (0 < γ ∧ ∀ x ∈ B, ∀ k ≠ y, γ ≤ perClassMargin f y k x) := by
  rfl

@[simp]
lemma isRobustWithMarginOn_iff {X C : Type*} (f : X → C → ℝ) (y : C) (B : Set X) (γ : ℝ) :
    IsRobustWithMarginOn f y B γ ↔ 0 < γ ∧ ∀ x ∈ B, ∀ k ≠ y, γ ≤ f x y - f x k := by
  rfl

lemma IsRobustWithMarginOn.isRobustOn {X C : Type*} {f : X → C → ℝ} {y : C} {B : Set X}
    {γ : ℝ} (h : IsRobustWithMarginOn f y B γ) : IsRobustOn f y B := by
  rw [isRobustWithMarginOn_def] at h
  rw [isRobustOn_def]
  exact fun x hx k hky ↦ lt_of_lt_of_le h.1 (h.2 x hx k hky)

lemma isRobustWithMarginOn_iff_margin {X C : Type*} [Fintype C] [DecidableEq C]
    (f : X → C → ℝ) (y : C) (B : Set X) (γ : ℝ) (hne : (Finset.univ.erase y).Nonempty) :
    IsRobustWithMarginOn f y B γ ↔ 0 < γ ∧ ∀ x ∈ B, γ ≤ margin f y x := by
  simp [le_margin_iff f y _ hne]

/-- Binary robustness on a set `B` containing `x₀`: the binary margin `μ(x) = f₁(x) - f₂(x)`
never vanishes and keeps the same strict sign as `μ(x₀)` across `B`. -/
def IsBinaryRobustOn {X : Type*} (μ : X → ℝ) (x₀ : X) (B : Set X) : Prop :=
  (0 < μ x₀ ∧ ∀ x ∈ B, 0 < μ x) ∨ (μ x₀ < 0 ∧ ∀ x ∈ B, μ x < 0)

lemma isBinaryRobustOn_def {X : Type*} (μ : X → ℝ) (x₀ : X) (B : Set X) :
    IsBinaryRobustOn μ x₀ B =
      ((0 < μ x₀ ∧ ∀ x ∈ B, 0 < μ x) ∨ (μ x₀ < 0 ∧ ∀ x ∈ B, μ x < 0)) := by rfl

lemma isBinaryRobustOn_of_pos_or_neg {X : Type*} {μ : X → ℝ} {x₀ : X} {B : Set X}
    (hx₀ : x₀ ∈ B) (hconst : (∀ x ∈ B, 0 < μ x) ∨ (∀ x ∈ B, μ x < 0)) :
    IsBinaryRobustOn μ x₀ B := by
  rw [isBinaryRobustOn_def]
  rcases hconst with hpos | hneg
  · exact Or.inl ⟨hpos x₀ hx₀, hpos⟩
  · exact Or.inr ⟨hneg x₀ hx₀, hneg⟩

end Margins

/-! ### Finite-Dimensional Vector and Matrix Norms -/

section Norms

/-- Finite-dimensional $\ell_1$ norm `∑ i, |v i|` on `ι → ℝ`. -/
def l1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, |v i|

lemma l1Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l1Norm v = ∑ i, |v i| := by rfl

lemma l1Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l1Norm v := by
  rw [l1Norm_def]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Finite-dimensional Euclidean ($\ell_2$) norm `‖WithLp.toLp 2 v‖` on `ι → ℝ`. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma l2Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2Norm v = ‖WithLp.toLp 2 v‖ := by rfl

lemma l2Norm_eq_sqrt {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2Norm v = √(∑ i, v i ^ 2) := by
  rw [l2Norm_def, PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

lemma l2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2Norm v := by
  rw [l2Norm_def]
  exact norm_nonneg _

lemma l2Norm_sub_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l2Norm (u - v) = ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by rfl

lemma l2Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  simpa [l2Norm_def] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma l2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  simpa [l2Norm_def, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 v)

/-- Matrix $(2, \infty)$-norm $\max_i \|Z[i,:]\|_2$ (returning `0` on empty row index type). -/
noncomputable def matrixTwoInftyNorm {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) : ℝ :=
  ((Finset.univ.sup fun i : m ↦ ‖WithLp.toLp 2 (Z i)‖₊ : ℝ≥0) : ℝ)

lemma matrixTwoInftyNorm_def {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    matrixTwoInftyNorm Z = ((Finset.univ.sup fun i : m ↦ ‖WithLp.toLp 2 (Z i)‖₊ : ℝ≥0) : ℝ) := by
  rfl

lemma matrixTwoInftyNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    0 ≤ matrixTwoInftyNorm Z := by
  rw [matrixTwoInftyNorm_def]
  exact NNReal.coe_nonneg _

lemma l2Norm_row_le_matrixTwoInftyNorm {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) (i : m) :
    l2Norm (Z i) ≤ matrixTwoInftyNorm Z := by
  rw [l2Norm_def, matrixTwoInftyNorm_def]
  exact_mod_cast Finset.le_sup (f := fun r : m ↦ ‖WithLp.toLp 2 (Z r)‖₊) (Finset.mem_univ i)

lemma matrixTwoInftyNorm_le_of_forall {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i, l2Norm (Z i) ≤ B) :
    matrixTwoInftyNorm Z ≤ B := by
  rw [matrixTwoInftyNorm_def]
  have hle : (Finset.univ.sup fun i : m ↦ ‖WithLp.toLp 2 (Z i)‖₊) ≤ Real.toNNReal B := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Real.le_toNNReal_iff_coe_le hB]
    simpa [l2Norm_def] using hrow i
  exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal B hB)

/-- Matrix Frobenius norm $\|Z\|_F = \sqrt{\sum_{i,j} Z_{ij}^2}$. -/
noncomputable def matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) : ℝ :=
  √(∑ i : m, ∑ j : n, Z i j ^ 2)

lemma matrixFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    matrixFrobeniusNorm Z = √(∑ i : m, ∑ j : n, Z i j ^ 2) := by rfl

lemma matrixFrobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    0 ≤ matrixFrobeniusNorm Z := by
  rw [matrixFrobeniusNorm_def]
  exact Real.sqrt_nonneg _

/-- Frobenius norm bound by $(2, \infty)$-norm: $\|Z\|_F \le \sqrt{|m|}\,\|Z\|_{2,\infty}$. -/
theorem matrixFrobeniusNorm_le_sqrt_mul_twoInfty {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) :
    matrixFrobeniusNorm Z ≤ √(Fintype.card m : ℝ) * matrixTwoInftyNorm Z := by
  rw [matrixFrobeniusNorm_def]
  have hsum :
      ∑ i : m, ∑ j : n, Z i j ^ 2 ≤ (Fintype.card m : ℝ) * matrixTwoInftyNorm Z ^ 2 := by
    calc ∑ i : m, ∑ j : n, Z i j ^ 2
        = ∑ i : m, l2Norm (Z i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [l2Norm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
      _ ≤ ∑ _i : m, matrixTwoInftyNorm Z ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact sq_le_sq' (by linarith [l2Norm_nonneg (Z i), matrixTwoInftyNorm_nonneg Z])
            (l2Norm_row_le_matrixTwoInftyNorm Z i)
      _ = (Fintype.card m : ℝ) * matrixTwoInftyNorm Z ^ 2 := by simp
  calc √(∑ i : m, ∑ j : n, Z i j ^ 2)
      ≤ √((Fintype.card m : ℝ) * matrixTwoInftyNorm Z ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(Fintype.card m : ℝ) * matrixTwoInftyNorm Z := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (matrixTwoInftyNorm_nonneg Z)]

/-- Euclidean ($\ell_2 \to \ell_2$) matrix operator norm `‖Matrix.piLpCLM ℝ 2 2 A‖`. -/
noncomputable def matrixL2OpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ‖Matrix.piLpCLM ℝ 2 2 A‖

lemma matrixL2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixL2OpNorm A = ‖Matrix.piLpCLM ℝ 2 2 A‖ := by rfl

lemma matrixL2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ matrixL2OpNorm A := by
  rw [matrixL2OpNorm_def]
  exact norm_nonneg _

lemma l2Norm_mulVec_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    l2Norm (A *ᵥ v) ≤ matrixL2OpNorm A * l2Norm v := by
  have h := (Matrix.piLpCLM ℝ 2 2 A).le_opNorm (WithLp.toLp 2 v)
  simpa [l2Norm_def, matrixL2OpNorm_def, Matrix.piLpCLM_def] using h

private lemma inner_piLpCLM_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, Matrix.piLpCLM ℝ 2 2 A v⟫ = dotProduct (WithLp.ofLp u) (A *ᵥ WithLp.ofLp v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.piLpCLM_apply,
    dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Cauchy--Schwarz / $\ell_2$ bilinear bound:
`|u ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖_op * ‖u‖_2 * ‖v‖_2`. -/
theorem abs_dotProduct_mulVec_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    |dotProduct u (A *ᵥ v)| ≤ matrixL2OpNorm A * l2Norm u * l2Norm v := by
  have hinner := inner_piLpCLM_eq_dotProduct A (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 u) (Matrix.piLpCLM ℝ 2 2 A (WithLp.toLp 2 v))
  rw [hinner] at hcs
  have hAv := l2Norm_mulVec_le_l2OpNorm A v
  calc |dotProduct u (A *ᵥ v)|
      ≤ l2Norm u * l2Norm (A *ᵥ v) := by simpa [l2Norm_def, Matrix.piLpCLM_def] using hcs
    _ ≤ l2Norm u * (matrixL2OpNorm A * l2Norm v) :=
        mul_le_mul_of_nonneg_left hAv (l2Norm_nonneg u)
    _ = matrixL2OpNorm A * l2Norm u * l2Norm v := by ring

private lemma matrixL2OpNorm_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : matrixL2OpNorm Aᵀ ≤ matrixL2OpNorm A := by
  rw [matrixL2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixL2OpNorm_nonneg A) fun u ↦ ?_
  set y : EuclideanSpace ℝ n := Matrix.piLpCLM ℝ 2 2 Aᵀ u
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]
    exact mul_nonneg (matrixL2OpNorm_nonneg A) (norm_nonneg u)
  · have hsq : ‖y‖ ^ 2 = ⟪u, Matrix.piLpCLM ℝ 2 2 A y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪y, Matrix.piLpCLM ℝ 2 2 Aᵀ u⟫ = ⟪u, Matrix.piLpCLM ℝ 2 2 A y⟫
      rw [inner_piLpCLM_eq_dotProduct, inner_piLpCLM_eq_dotProduct, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_comm]
    have hle : ‖y‖ ^ 2 ≤ ‖u‖ * (matrixL2OpNorm A * ‖y‖) := by
      calc ‖y‖ ^ 2
          = ⟪u, Matrix.piLpCLM ℝ 2 2 A y⟫ := hsq
        _ ≤ |⟪u, Matrix.piLpCLM ℝ 2 2 A y⟫| := le_abs_self _
        _ ≤ ‖u‖ * ‖Matrix.piLpCLM ℝ 2 2 A y‖ := abs_real_inner_le_norm u _
        _ ≤ ‖u‖ * (matrixL2OpNorm A * ‖y‖) := by
            gcongr
            exact (Matrix.piLpCLM ℝ 2 2 A).le_opNorm y
    nlinarith

/-- Transpose preserves the Euclidean operator norm:
`‖Aᵀ‖_op = ‖A‖_op`. -/
theorem matrixL2OpNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixL2OpNorm Aᵀ = matrixL2OpNorm A :=
  le_antisymm (matrixL2OpNorm_transpose_le A)
    (by simpa [Matrix.transpose_transpose] using matrixL2OpNorm_transpose_le Aᵀ)

/-- Row-vector multiplication bound: $\|A^\top v\|_2 \le \|A\|_{\mathrm{op}} \|v\|_2$. -/
theorem l2Norm_transpose_mulVec_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : m → ℝ) :
    l2Norm (Aᵀ *ᵥ v) ≤ matrixL2OpNorm A * l2Norm v := by
  rw [← matrixL2OpNorm_transpose A]
  exact l2Norm_mulVec_le_l2OpNorm Aᵀ v

/-- Hölder inequality for $\ell_1$ and $\ell_\infty$: $|w \cdot v| \le \|w\|_1 \|v\|_\infty$. -/
theorem abs_dotProduct_le_l1Norm_mul_linfty {ι : Type*} [Fintype ι] (w v : ι → ℝ) :
    |dotProduct w v| ≤ l1Norm w * ‖v‖ := by
  calc |dotProduct w v|
      = |∑ i, w i * v i| := rfl
    _ ≤ ∑ i, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i| * |v i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |w i| * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
            (abs_nonneg _)
    _ = l1Norm w * ‖v‖ := by rw [← Finset.sum_mul, l1Norm_def]

/-- Norm comparison on $\mathbb{R}^\iota$: $\|v\|_2 \le \sqrt{|\iota|} \|v\|_\infty$. -/
theorem l2Norm_le_sqrt_mul_linfty {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2Norm v ≤ √(Fintype.card ι : ℝ) * ‖v‖ := by
  rw [l2Norm_eq_sqrt]
  have hsum : ∑ i : ι, v i ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    calc ∑ i : ι, v i ^ 2
        ≤ ∑ _i : ι, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : |v i| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          exact sq_le_sq' (abs_le.mp hcoord).1 (abs_le.mp hcoord).2
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp
  calc √(∑ i : ι, v i ^ 2)
      ≤ √((Fintype.card ι : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(Fintype.card ι : ℝ) * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end Norms

end Papers.arxiv_2605_17153
