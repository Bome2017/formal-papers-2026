module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Signals, Slope-Restricted Nonlinearities, Doubly Hyperdominant Operators, and Lur'e Loops

This module formalizes the signal-space, nonlinearity, multiplier, and feedback-interconnection
foundations of Andrey Kharitenko's preprint
*Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails*
(`arXiv:2607.23599`).

## Main definitions

* `Papers.arxiv_2607_23599.Seq`, `Papers.arxiv_2607_23599.truncSeq`,
  `Papers.arxiv_2607_23599.L2`, `Papers.arxiv_2607_23599.truncL2`,
  `Papers.arxiv_2607_23599.basisL2`: the extended real signal space $\ell^{2e}$, finite-horizon
  truncation $P_T$, the Hilbert space $\ell^2$, and the standard orthonormal basis vectors $e_i$.
* `Papers.arxiv_2607_23599.IsMonotoneRel`, `Papers.arxiv_2607_23599.IsSlopeRestricted`,
  `Papers.arxiv_2607_23599.IsTotalRel`, `Papers.arxiv_2607_23599.InSlopeClass`,
  `Papers.arxiv_2607_23599.staticRel`: set-valued $(0, \kappa)$-slope-restricted and monotone
  relations $\boldsymbol{\Delta}_1(0, \kappa)$ on $\mathbb{R}$ and their static signal liftings.
* `Papers.arxiv_2607_23599.opEntry`, `Papers.arxiv_2607_23599.IsDoublyHyperdominantOp`:
  matrix entries and infinite-horizon doubly hyperdominant bounded operators $\mathcal{H}_\infty$
  on $\ell^2$.
* `Papers.arxiv_2607_23599.CausalL2System`, `Papers.arxiv_2607_23599.CausalL2System.ext`,
  `Papers.arxiv_2607_23599.rightShiftSystem`: causal $\ell^2$-bounded linear operators, their
  unique causal extension to $\ell^{2e}$, and the unit delay shift example.
* `Papers.arxiv_2607_23599.LureSolution`, `Papers.arxiv_2607_23599.IsWellPosedFor`,
  `Papers.arxiv_2607_23599.IsRobustlyStable`, `Papers.arxiv_2607_23599.ozfQuadForm`:
  Lur'e feedback interconnections, well-posedness, robust $\ell^2$-gain stability, and the
  O'Shea–Zames–Falb quadratic form.

## Main statements

* `Papers.arxiv_2607_23599.tendsto_truncL2`: finite-horizon truncations converge in $\ell^2$.
* `Papers.arxiv_2607_23599.IsSlopeRestricted.unique`,
  `Papers.arxiv_2607_23599.IsSlopeRestricted.abs_sub_le`: finite-slope relations are
  single-valued and $\kappa$-Lipschitz.
* `Papers.arxiv_2607_23599.inner_truncL2_op_eq_sum`: bilinear finite-horizon matrix formula.
* `Papers.arxiv_2607_23599.CausalL2System.norm_truncL2_ext_le`: finite-horizon $\ell^2$ gain
  bound for causal extensions.
* `Papers.arxiv_2607_23599.isRobustlyStable_zero_of_lt_top`: non-vacuity sanity check for the
  zero system against finite-slope nonlinearities.
* `Papers.arxiv_2607_23599.ozfQuadForm_eq_adjoint`: equivalence between `ozfQuadForm` and the
  symmetric block-multiplier inner product.

## Source correspondence

* Section 2 (Notation and Definitions) of `counterexample.tex`
  (`arXiv:2607.23599`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology InnerProductSpace ENNReal

namespace Papers.arxiv_2607_23599

/-! ### Section 1: Extended signals, finite-horizon truncation, and `ℓ²` -/

section Signals

/-- The extended discrete-time scalar signal space $\ell^{2e}_1 = \mathbb{R}^{\mathbb{N}_0}$. -/
abbrev Seq : Type := ℕ → ℝ

/-- Finite-horizon truncation $P_T x$ preserving coordinates `t < T` and zeroing `t ≥ T`. -/
def truncSeq (T : ℕ) (x : Seq) : Seq := fun t ↦ if t < T then x t else 0

lemma truncSeq_def (T : ℕ) (x : Seq) : truncSeq T x = fun t ↦ if t < T then x t else 0 := rfl

@[simp, grind =]
lemma truncSeq_apply (T : ℕ) (x : Seq) (t : ℕ) :
    truncSeq T x t = if t < T then x t else 0 := rfl

lemma truncSeq_apply_of_lt {T : ℕ} {x : Seq} {t : ℕ} (ht : t < T) : truncSeq T x t = x t := by
  simp [ht]

lemma truncSeq_apply_of_le {T : ℕ} {x : Seq} {t : ℕ} (ht : T ≤ t) : truncSeq T x t = 0 := by
  simp [not_lt.mpr ht]

@[simp] lemma truncSeq_zero (T : ℕ) : truncSeq T 0 = 0 := by ext t; simp

@[simp] lemma truncSeq_zero_left (x : Seq) : truncSeq 0 x = 0 := by ext t; simp

@[simp] lemma truncSeq_add (T : ℕ) (x y : Seq) :
    truncSeq T (x + y) = truncSeq T x + truncSeq T y := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncSeq_neg (T : ℕ) (x : Seq) : truncSeq T (-x) = -truncSeq T x := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncSeq_sub (T : ℕ) (x y : Seq) :
    truncSeq T (x - y) = truncSeq T x - truncSeq T y := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncSeq_smul (T : ℕ) (c : ℝ) (x : Seq) :
    truncSeq T (c • x) = c • truncSeq T x := by
  ext t; by_cases ht : t < T <;> simp [ht]

/-- Truncating consecutively at `T₁` and `T₂` equals truncating at `min T₁ T₂`. -/
lemma truncSeq_truncSeq_min (T₁ T₂ : ℕ) (x : Seq) :
    truncSeq T₁ (truncSeq T₂ x) = truncSeq (min T₁ T₂) x := by
  ext t; by_cases h1 : t < T₁ <;> by_cases h2 : t < T₂ <;> simp [h1, h2]

@[simp] lemma truncSeq_truncSeq (T : ℕ) (x : Seq) :
    truncSeq T (truncSeq T x) = truncSeq T x := by
  simpa using truncSeq_truncSeq_min T T x

/-- The real Hilbert space $\ell^2(\mathbb{N})$ of square-summable scalar sequences. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The `i`-th standard orthonormal basis vector $e_i$ in $\ell^2(\mathbb{N})$. -/
def basisL2 (i : ℕ) : L2 := lp.single 2 i 1

lemma basisL2_def (i : ℕ) : basisL2 i = lp.single 2 i 1 := rfl

@[simp, grind =]
lemma basisL2_apply (i j : ℕ) : basisL2 i j = if j = i then 1 else 0 := by
  rw [basisL2, lp.single_apply, Pi.single_apply]

/-- Inner product on the left with the `i`-th basis vector extracts the `i`-th coordinate. -/
lemma inner_basisL2_left (i : ℕ) (x : L2) : ⟪basisL2 i, x⟫_ℝ = x i := by
  simp [basisL2, lp.inner_single_left]

/-- Inner product on the right with the `i`-th basis vector extracts the `i`-th coordinate. -/
lemma inner_basisL2_right (i : ℕ) (x : L2) : ⟪x, basisL2 i⟫_ℝ = x i := by
  rw [real_inner_comm, inner_basisL2_left]

@[simp] lemma norm_basisL2 (i : ℕ) : ‖basisL2 i‖ = 1 := by simp [basisL2, lp.norm_single]

/-- Every truncated signal belongs to $\ell^2(\mathbb{N})$. -/
lemma memℓp_truncSeq (T : ℕ) (x : Seq) : Memℓp (truncSeq T x) 2 := by
  refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by simp)
  refine (Finset.finite_toSet (Finset.range T)).subset fun t ht ↦ ?_
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge fun hle ↦
    ht (truncSeq_apply_of_le hle)))

/-- Finite-horizon truncation $P_T x$ viewed as an element of $\ell^2(\mathbb{N})$. -/
def truncL2 (T : ℕ) (x : Seq) : L2 := ⟨truncSeq T x, memℓp_truncSeq T x⟩

lemma truncL2_coeFn (T : ℕ) (x : Seq) : (truncL2 T x : Seq) = truncSeq T x := rfl

@[simp, grind =]
lemma truncL2_apply (T : ℕ) (x : Seq) (t : ℕ) :
    truncL2 T x t = if t < T then x t else 0 := rfl

lemma truncL2_apply_of_lt {T : ℕ} {x : Seq} {t : ℕ} (ht : t < T) : truncL2 T x t = x t := by
  simp [ht]

lemma truncL2_apply_of_le {T : ℕ} {x : Seq} {t : ℕ} (ht : T ≤ t) : truncL2 T x t = 0 := by
  simp [not_lt.mpr ht]

/-- If two signals agree strictly before `T`, their `truncL2 T` projections are equal. -/
lemma truncL2_eq_of_forall_lt {T : ℕ} {x y : Seq} (h : ∀ t < T, x t = y t) :
    truncL2 T x = truncL2 T y := by
  ext t; by_cases ht : t < T <;> simp [ht, h]

@[simp] lemma truncL2_zero (T : ℕ) : truncL2 T 0 = 0 := by ext t; simp

@[simp] lemma truncL2_zero_left (x : Seq) : truncL2 0 x = 0 := by ext t; simp

@[simp] lemma truncL2_add (T : ℕ) (x y : Seq) : truncL2 T (x + y) = truncL2 T x + truncL2 T y := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncL2_neg (T : ℕ) (x : Seq) : truncL2 T (-x) = -truncL2 T x := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncL2_sub (T : ℕ) (x y : Seq) : truncL2 T (x - y) = truncL2 T x - truncL2 T y := by
  ext t; by_cases ht : t < T <;> simp [ht]

@[simp] lemma truncL2_smul (T : ℕ) (c : ℝ) (x : Seq) :
    truncL2 T (c • x) = c • truncL2 T x := by
  ext t; by_cases ht : t < T <;> simp [ht]

/-- Consecutive `truncL2` and `truncSeq` truncations collapse to the minimum horizon. -/
lemma truncL2_truncSeq_min (T₁ T₂ : ℕ) (x : Seq) :
    truncL2 T₁ (truncSeq T₂ x) = truncL2 (min T₁ T₂) x := by
  ext t; by_cases h1 : t < T₁ <;> by_cases h2 : t < T₂ <;> simp [h1, h2]

@[simp] lemma truncL2_truncSeq (T : ℕ) (x : Seq) :
    truncL2 T (truncSeq T x) = truncL2 T x := by
  simpa using truncL2_truncSeq_min T T x

@[simp] lemma truncL2_coe_truncL2 (T : ℕ) (x : Seq) : truncL2 T ⇑(truncL2 T x) = truncL2 T x :=
  truncL2_truncSeq T x

/-- Basis expansion of a finite-horizon truncation in $\ell^2(\mathbb{N})$. -/
lemma truncL2_eq_sum_basisL2 (T : ℕ) (x : Seq) :
    truncL2 T x = ∑ i ∈ Finset.range T, x i • basisL2 i := by
  ext t
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases ht : t < T
  · have hsum : (∑ i ∈ Finset.range T, (x i • basisL2 i) t) = x t := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hit; simp [hit.symm]
      · intro hnt; exact absurd (Finset.mem_range.mpr ht) hnt
    simp only [truncL2_apply, ht, ↓reduceIte, hsum]
  · have hsum : (∑ i ∈ Finset.range T, (x i • basisL2 i) t) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hit : t ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp ht))
      simp [hit]
    simp only [truncL2_apply, ht, ↓reduceIte, hsum]

/-- Inner product of a truncated signal with an $\ell^2$ vector as a finite sum. -/
lemma inner_truncL2_left (T : ℕ) (x : Seq) (y : L2) :
    ⟪truncL2 T x, y⟫_ℝ = ∑ i ∈ Finset.range T, x i * y i := by
  rw [truncL2_eq_sum_basisL2, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_basisL2_left]

/-- Inner product of an $\ell^2$ vector with a truncated signal as a finite sum. -/
lemma inner_truncL2_right (T : ℕ) (x : L2) (y : Seq) :
    ⟪x, truncL2 T y⟫_ℝ = ∑ i ∈ Finset.range T, x i * y i := by
  rw [real_inner_comm, inner_truncL2_left]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Squared $\ell^2$ norm of `truncL2 T x` equals the partial sum of squares. -/
lemma norm_sq_truncL2 (T : ℕ) (x : Seq) :
    ‖truncL2 T x‖ ^ 2 = ∑ t ∈ Finset.range T, x t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_truncL2_left]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  simp [Finset.mem_range.mp ht, sq]

/-- Truncation does not increase the $\ell^2$ norm of an $\ell^2$ vector. -/
lemma norm_truncL2_le_norm (T : ℕ) (x : L2) : ‖truncL2 T ⇑x‖ ≤ ‖x‖ := by
  have hsq : ‖truncL2 T ⇑x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_truncL2]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hsum := lp.sum_rpow_le_norm_rpow hp x (Finset.range T)
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- Truncation norm is monotone in the horizon `T`. -/
lemma norm_truncL2_mono {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) (x : Seq) :
    ‖truncL2 T₁ x‖ ≤ ‖truncL2 T₂ x‖ := by
  have hsq : ‖truncL2 T₁ x‖ ^ 2 ≤ ‖truncL2 T₂ x‖ ^ 2 := by
    rw [norm_sq_truncL2, norm_sq_truncL2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun t _ _ ↦ sq_nonneg (x t)
  rw [← Real.sqrt_sq (norm_nonneg (truncL2 T₁ x)), ← Real.sqrt_sq (norm_nonneg (truncL2 T₂ x))]
  exact Real.sqrt_le_sqrt hsq

/-- Finite-horizon truncations `truncL2 T x` converge to `x` in $\ell^2(\mathbb{N})$. -/
theorem tendsto_truncL2 (x : L2) :
    Tendsto (fun T ↦ truncL2 T ⇑x) atTop (𝓝 x) := by
  have hsum : HasSum (fun i : ℕ ↦ x i • basisL2 i) x := by
    have hs := lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) x
    convert hs using 1
    ext i
    rw [basisL2, ← lp.single_smul, smul_eq_mul, mul_one]
  simpa only [truncL2_eq_sum_basisL2] using hsum.tendsto_sum_nat

end Signals

/-! ### Section 2: Set-valued static nonlinearities `Δ₁(0, κ)` -/

section Nonlinearities

/-- A set-valued map $\phi : \mathbb{R} \rightrightarrows \mathbb{R}$ is monotone if
$(x_1 - x_2)(y_1 - y_2) \ge 0$ for all $y_i \in \phi(x_i)$. -/
def IsMonotoneRel (φ : ℝ → Set ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ → 0 ≤ (x₁ - x₂) * (y₁ - y₂)

lemma isMonotoneRel_def (φ : ℝ → Set ℝ) :
    IsMonotoneRel φ =
      (∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ → 0 ≤ (x₁ - x₂) * (y₁ - y₂)) := rfl

lemma isMonotoneRel_iff {φ : ℝ → Set ℝ} :
    IsMonotoneRel φ ↔
      ∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ → 0 ≤ (x₁ - x₂) * (y₁ - y₂) := Iff.rfl

/-- A set-valued map $\phi : \mathbb{R} \rightrightarrows \mathbb{R}$ is $(0, \kappa)$-slope
restricted if $0 \le (x_1 - x_2)(y_1 - y_2)$ and
$(y_1 - y_2)^2 \le \kappa (x_1 - x_2)(y_1 - y_2)$ for all $y_i \in \phi(x_i)$. -/
def IsSlopeRestricted (κ : ℝ) (φ : ℝ → Set ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ →
    0 ≤ (x₁ - x₂) * (y₁ - y₂) ∧ (y₁ - y₂) ^ 2 ≤ κ * (x₁ - x₂) * (y₁ - y₂)

lemma isSlopeRestricted_def (κ : ℝ) (φ : ℝ → Set ℝ) :
    IsSlopeRestricted κ φ =
      (∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ →
        0 ≤ (x₁ - x₂) * (y₁ - y₂) ∧ (y₁ - y₂) ^ 2 ≤ κ * (x₁ - x₂) * (y₁ - y₂)) := rfl

lemma isSlopeRestricted_iff {κ : ℝ} {φ : ℝ → Set ℝ} :
    IsSlopeRestricted κ φ ↔
      ∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ →
        0 ≤ (x₁ - x₂) * (y₁ - y₂) ∧ (y₁ - y₂) ^ 2 ≤ κ * (x₁ - x₂) * (y₁ - y₂) := Iff.rfl

/-- Every slope-restricted relation is monotone. -/
lemma IsSlopeRestricted.isMonotoneRel {κ : ℝ} {φ : ℝ → Set ℝ}
    (hφ : IsSlopeRestricted κ φ) : IsMonotoneRel φ :=
  fun x₁ x₂ y₁ y₂ hy₁ hy₂ ↦ (hφ x₁ x₂ y₁ y₂ hy₁ hy₂).1

/-- For `0 < κ`, slope restriction is equivalent to the loop-transformed monotonicity
inequality $0 \le ((x_1 - x_2) - \frac{1}{\kappa}(y_1 - y_2))(y_1 - y_2)$. -/
lemma isSlopeRestricted_iff_sub_inv_mul {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → Set ℝ} :
    IsSlopeRestricted κ φ ↔
      ∀ x₁ x₂ y₁ y₂, y₁ ∈ φ x₁ → y₂ ∈ φ x₂ →
        0 ≤ ((x₁ - x₂) - (1 / κ) * (y₁ - y₂)) * (y₁ - y₂) := by
  constructor
  · intro hφ x₁ x₂ y₁ y₂ hy₁ hy₂
    have h2 := (hφ x₁ x₂ y₁ y₂ hy₁ hy₂).2
    have hmul : 0 ≤ κ * (((x₁ - x₂) - (1 / κ) * (y₁ - y₂)) * (y₁ - y₂)) := by
      have heq :
          κ * (((x₁ - x₂) - (1 / κ) * (y₁ - y₂)) * (y₁ - y₂)) =
            κ * (x₁ - x₂) * (y₁ - y₂) - (y₁ - y₂) ^ 2 := by
        field_simp [hκ.ne']
      rw [heq]; linarith
    exact nonneg_of_mul_nonneg_right hmul hκ
  · intro hφ x₁ x₂ y₁ y₂ hy₁ hy₂
    have hmul : 0 ≤ κ * (((x₁ - x₂) - (1 / κ) * (y₁ - y₂)) * (y₁ - y₂)) :=
      mul_nonneg hκ.le (hφ x₁ x₂ y₁ y₂ hy₁ hy₂)
    have heq :
        κ * (((x₁ - x₂) - (1 / κ) * (y₁ - y₂)) * (y₁ - y₂)) =
          κ * (x₁ - x₂) * (y₁ - y₂) - (y₁ - y₂) ^ 2 := by
      field_simp [hκ.ne']
    rw [heq] at hmul
    have hbound : (y₁ - y₂) ^ 2 ≤ κ * (x₁ - x₂) * (y₁ - y₂) := by linarith
    have hpos : 0 ≤ κ * ((x₁ - x₂) * (y₁ - y₂)) := by nlinarith [sq_nonneg (y₁ - y₂)]
    exact ⟨nonneg_of_mul_nonneg_right hpos hκ, hbound⟩

/-- A set-valued relation $\phi : \mathbb{R} \rightrightarrows \mathbb{R}$ is total if
$\phi(x)$ is nonempty for every $x \in \mathbb{R}$. -/
def IsTotalRel (φ : ℝ → Set ℝ) : Prop := ∀ x, (φ x).Nonempty

lemma isTotalRel_def (φ : ℝ → Set ℝ) : IsTotalRel φ = (∀ x, (φ x).Nonempty) := rfl

lemma isTotalRel_iff {φ : ℝ → Set ℝ} : IsTotalRel φ ↔ ∀ x, (φ x).Nonempty := Iff.rfl

/-- Membership of a multifunction $\phi$ in the class $\boldsymbol{\Delta}_1(0, \kappa)$:
$\phi$ is total, $0 \in \phi(0)$, and $\phi$ is monotone (when $\kappa = \infty$) or
$(0, \kappa)$-slope-restricted with $0 < \kappa$ (when $\kappa \in \mathbb{R}$). -/
def InSlopeClass (κ : WithTop ℝ) (φ : ℝ → Set ℝ) : Prop :=
  IsTotalRel φ ∧ (0 : ℝ) ∈ φ 0 ∧
    match κ with
    | ⊤ => IsMonotoneRel φ
    | (k : ℝ) => 0 < k ∧ IsSlopeRestricted k φ

lemma inSlopeClass_def (κ : WithTop ℝ) (φ : ℝ → Set ℝ) :
    InSlopeClass κ φ =
      (IsTotalRel φ ∧ (0 : ℝ) ∈ φ 0 ∧
        match κ with
        | ⊤ => IsMonotoneRel φ
        | (k : ℝ) => 0 < k ∧ IsSlopeRestricted k φ) := rfl

@[simp, grind =]
lemma inSlopeClass_top_iff {φ : ℝ → Set ℝ} :
    InSlopeClass ⊤ φ ↔ IsTotalRel φ ∧ (0 : ℝ) ∈ φ 0 ∧ IsMonotoneRel φ := Iff.rfl

@[simp, grind =]
lemma inSlopeClass_coe_iff {k : ℝ} {φ : ℝ → Set ℝ} :
    InSlopeClass (k : WithTop ℝ) φ ↔
      IsTotalRel φ ∧ (0 : ℝ) ∈ φ 0 ∧ 0 < k ∧ IsSlopeRestricted k φ := Iff.rfl

lemma InSlopeClass.isTotalRel {κ : WithTop ℝ} {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ) :
    IsTotalRel φ := hφ.1

lemma InSlopeClass.zero_mem {κ : WithTop ℝ} {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ) :
    (0 : ℝ) ∈ φ 0 := hφ.2.1

/-- Every multifunction in `InSlopeClass κ φ` is monotone. -/
lemma InSlopeClass.isMonotoneRel {κ : WithTop ℝ} {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ) :
    IsMonotoneRel φ := by
  cases κ with
  | top => exact (inSlopeClass_top_iff.mp hφ).2.2
  | coe k => exact (inSlopeClass_coe_iff.mp hφ).2.2.2.isMonotoneRel

/-- Any graph point `(x, y)` of a relation in `InSlopeClass κ φ` satisfies `0 ≤ x * y`. -/
lemma InSlopeClass.nonneg_mul {κ : WithTop ℝ} {φ : ℝ → Set ℝ} (hφ : InSlopeClass κ φ)
    {x y : ℝ} (hy : y ∈ φ x) : 0 ≤ x * y := by
  simpa using hφ.isMonotoneRel x 0 y 0 hy hφ.zero_mem

/-- Monotonicity of `InSlopeClass` in the slope bound `κ`. -/
lemma InSlopeClass.mono {κ₁ κ₂ : WithTop ℝ} {φ : ℝ → Set ℝ}
    (hle : κ₁ ≤ κ₂) (hφ : InSlopeClass κ₁ φ) : InSlopeClass κ₂ φ := by
  cases κ₁ with
  | top =>
    have htop : κ₂ = ⊤ := top_unique hle
    subst htop; exact hφ
  | coe k₁ =>
    have h1 := inSlopeClass_coe_iff.mp hφ
    cases κ₂ with
    | top => exact inSlopeClass_top_iff.mpr ⟨h1.1, h1.2.1, h1.2.2.2.isMonotoneRel⟩
    | coe k₂ =>
      have hk : k₁ ≤ k₂ := WithTop.coe_le_coe.mp hle
      refine inSlopeClass_coe_iff.mpr ⟨h1.1, h1.2.1, lt_of_lt_of_le h1.2.2.1 hk, ?_⟩
      intro x₁ x₂ y₁ y₂ hy₁ hy₂
      have hsr := h1.2.2.2 x₁ x₂ y₁ y₂ hy₁ hy₂
      refine ⟨hsr.1, hsr.2.trans ?_⟩
      calc
        k₁ * (x₁ - x₂) * (y₁ - y₂) = k₁ * ((x₁ - x₂) * (y₁ - y₂)) := by ring
        _ ≤ k₂ * ((x₁ - x₂) * (y₁ - y₂)) := mul_le_mul_of_nonneg_right hk hsr.1
        _ = k₂ * (x₁ - x₂) * (y₁ - y₂) := by ring

/-- Pointwise lifting of a multifunction $\phi : \mathbb{R} \rightrightarrows \mathbb{R}$ to
a static relation $\Delta_\phi$ on extended signals. -/
def staticRel (φ : ℝ → Set ℝ) (x y : Seq) : Prop := ∀ t, y t ∈ φ (x t)

lemma staticRel_def (φ : ℝ → Set ℝ) (x y : Seq) :
    staticRel φ x y = (∀ t, y t ∈ φ (x t)) := rfl

lemma staticRel_iff {φ : ℝ → Set ℝ} {x y : Seq} :
    staticRel φ x y ↔ ∀ t, y t ∈ φ (x t) := Iff.rfl

/-- If `0 ∈ φ 0`, then `staticRel φ` is preserved by simultaneous horizon truncation. -/
lemma staticRel_truncSeq {φ : ℝ → Set ℝ} (h0 : (0 : ℝ) ∈ φ 0)
    {x y : Seq} (hxy : staticRel φ x y) (T : ℕ) :
    staticRel φ (truncSeq T x) (truncSeq T y) := by
  intro t; by_cases ht : t < T <;> simp [ht, hxy t, h0]

/-- A finite-slope relation `IsSlopeRestricted κ φ` is single-valued. -/
theorem IsSlopeRestricted.unique {κ : ℝ} {φ : ℝ → Set ℝ} (hφ : IsSlopeRestricted κ φ)
    {x y₁ y₂ : ℝ} (hy₁ : y₁ ∈ φ x) (hy₂ : y₂ ∈ φ x) : y₁ = y₂ := by
  have hsq : (y₁ - y₂) ^ 2 ≤ 0 := by simpa using (hφ x x y₁ y₂ hy₁ hy₂).2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- A total finite-slope relation assigns a unique output to each input. -/
theorem IsSlopeRestricted.existsUnique {κ : ℝ} {φ : ℝ → Set ℝ} (htot : IsTotalRel φ)
    (hφ : IsSlopeRestricted κ φ) (x : ℝ) : ∃! y, y ∈ φ x := by
  obtain ⟨y, hy⟩ := htot x
  exact ⟨y, hy, fun y' hy' ↦ hφ.unique hy' hy⟩

/-- A finite-slope relation with `0 ≤ κ` is `κ`-Lipschitz on its graph. -/
theorem IsSlopeRestricted.abs_sub_le {κ : ℝ} {φ : ℝ → Set ℝ} (hκ : 0 ≤ κ)
    (hφ : IsSlopeRestricted κ φ) {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : y₁ ∈ φ x₁) (hy₂ : y₂ ∈ φ x₂) :
    |y₁ - y₂| ≤ κ * |x₁ - x₂| := by
  by_cases hy : y₁ - y₂ = 0
  · rw [hy, abs_zero]; exact mul_nonneg hκ (abs_nonneg _)
  · have hpos : 0 < |y₁ - y₂| := abs_pos.mpr hy
    have h2 : (y₁ - y₂) ^ 2 ≤ κ * (x₁ - x₂) * (y₁ - y₂) := (hφ x₁ x₂ y₁ y₂ hy₁ hy₂).2
    have habs : |y₁ - y₂| * |y₁ - y₂| ≤ (κ * |x₁ - x₂|) * |y₁ - y₂| := by
      calc
        |y₁ - y₂| * |y₁ - y₂| = (y₁ - y₂) ^ 2 := by rw [← sq, sq_abs]
        _ ≤ κ * (x₁ - x₂) * (y₁ - y₂) := h2
        _ ≤ |κ * (x₁ - x₂) * (y₁ - y₂)| := le_abs_self _
        _ = κ * |x₁ - x₂| * |y₁ - y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hκ]
    exact le_of_mul_le_mul_right habs hpos

end Nonlinearities

/-! ### Section 3: Doubly hyperdominant operators `ℋ_∞` -/

section DoublyHyperdominant

/-- The `(i, j)`-th matrix entry $e_i^\top M e_j$ of a bounded operator $M : \ell^2 \to \ell^2$. -/
noncomputable def opEntry (M : L2 →L[ℝ] L2) (i j : ℕ) : ℝ :=
  ⟪basisL2 i, M (basisL2 j)⟫_ℝ

lemma opEntry_def (M : L2 →L[ℝ] L2) (i j : ℕ) :
    opEntry M i j = ⟪basisL2 i, M (basisL2 j)⟫_ℝ := rfl

lemma opEntry_eq_apply (M : L2 →L[ℝ] L2) (i j : ℕ) :
    opEntry M i j = M (basisL2 j) i :=
  inner_basisL2_left i (M (basisL2 j))

@[simp]
lemma opEntry_zero (i j : ℕ) : opEntry 0 i j = 0 := by simp [opEntry]

@[simp]
lemma opEntry_id (i j : ℕ) :
    opEntry (ContinuousLinearMap.id ℝ L2) i j = if i = j then 1 else 0 := by
  rw [opEntry_eq_apply, ContinuousLinearMap.id_apply, basisL2_apply]

@[simp]
lemma opEntry_add (M N : L2 →L[ℝ] L2) (i j : ℕ) :
    opEntry (M + N) i j = opEntry M i j + opEntry N i j := by
  simp [opEntry, inner_add_right]

@[simp]
lemma opEntry_smul (c : ℝ) (M : L2 →L[ℝ] L2) (i j : ℕ) :
    opEntry (c • M) i j = c * opEntry M i j := by
  simp [opEntry, real_inner_smul_right]

@[simp]
lemma opEntry_adjoint (M : L2 →L[ℝ] L2) (i j : ℕ) :
    opEntry (ContinuousLinearMap.adjoint M) i j = opEntry M j i := by
  rw [opEntry, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rfl

/-- An infinite-horizon bounded linear operator $M : \ell^2 \to \ell^2$ belongs to
$\mathcal{H}_\infty$ (doubly hyperdominant) if its off-diagonal entries are nonpositive and every
row and column sum converges to a nonnegative value. -/
def IsDoublyHyperdominantOp (M : L2 →L[ℝ] L2) : Prop :=
  (∀ i j, i ≠ j → opEntry M i j ≤ 0) ∧
    (∀ i, Summable (fun j ↦ opEntry M i j) ∧ 0 ≤ ∑' j, opEntry M i j) ∧
    (∀ j, Summable (fun i ↦ opEntry M i j) ∧ 0 ≤ ∑' i, opEntry M i j)

lemma isDoublyHyperdominantOp_def (M : L2 →L[ℝ] L2) :
    IsDoublyHyperdominantOp M =
      ((∀ i j, i ≠ j → opEntry M i j ≤ 0) ∧
        (∀ i, Summable (fun j ↦ opEntry M i j) ∧ 0 ≤ ∑' j, opEntry M i j) ∧
        (∀ j, Summable (fun i ↦ opEntry M i j) ∧ 0 ≤ ∑' i, opEntry M i j)) := rfl

lemma isDoublyHyperdominantOp_iff {M : L2 →L[ℝ] L2} :
    IsDoublyHyperdominantOp M ↔
      (∀ i j, i ≠ j → opEntry M i j ≤ 0) ∧
        (∀ i, Summable (fun j ↦ opEntry M i j) ∧ 0 ≤ ∑' j, opEntry M i j) ∧
        (∀ j, Summable (fun i ↦ opEntry M i j) ∧ 0 ≤ ∑' i, opEntry M i j) := Iff.rfl

lemma IsDoublyHyperdominantOp.offDiag_nonpos {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) {i j : ℕ} (hij : i ≠ j) : opEntry M i j ≤ 0 :=
  hM.1 i j hij

lemma IsDoublyHyperdominantOp.row_summable {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) (i : ℕ) : Summable (fun j ↦ opEntry M i j) :=
  (hM.2.1 i).1

lemma IsDoublyHyperdominantOp.row_tsum_nonneg {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) (i : ℕ) : 0 ≤ ∑' j, opEntry M i j :=
  (hM.2.1 i).2

lemma IsDoublyHyperdominantOp.col_summable {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) (j : ℕ) : Summable (fun i ↦ opEntry M i j) :=
  (hM.2.2 j).1

lemma IsDoublyHyperdominantOp.col_tsum_nonneg {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) (j : ℕ) : 0 ≤ ∑' i, opEntry M i j :=
  (hM.2.2 j).2

/-- Finite-horizon row sums of a doubly hyperdominant operator are nonnegative for `i < T`. -/
lemma IsDoublyHyperdominantOp.row_sum_range_nonneg {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) {T i : ℕ} (hi : i < T) :
    0 ≤ ∑ j ∈ Finset.range T, opEntry M i j := by
  have hsplit := Summable.sum_add_tsum_nat_add T (hM.row_summable i)
  have htail : ∑' k, opEntry M i (k + T) ≤ 0 :=
    tsum_nonpos fun k ↦ hM.offDiag_nonpos (ne_of_lt (lt_of_lt_of_le hi (Nat.le_add_left T k)))
  linarith [hM.row_tsum_nonneg i]

/-- Finite-horizon column sums of a doubly hyperdominant operator are nonnegative for `j < T`. -/
lemma IsDoublyHyperdominantOp.col_sum_range_nonneg {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) {T j : ℕ} (hj : j < T) :
    0 ≤ ∑ i ∈ Finset.range T, opEntry M i j := by
  have hsplit := Summable.sum_add_tsum_nat_add T (hM.col_summable j)
  have htail : ∑' k, opEntry M (k + T) j ≤ 0 :=
    tsum_nonpos fun k ↦ hM.offDiag_nonpos (ne_of_gt (lt_of_lt_of_le hj (Nat.le_add_left T k)))
  linarith [hM.col_tsum_nonneg j]

/-- Diagonal entries of a doubly hyperdominant operator are nonnegative. -/
lemma IsDoublyHyperdominantOp.diag_nonneg {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) (i : ℕ) : 0 ≤ opEntry M i i := by
  have hsplit := Finset.sum_range_succ (fun j ↦ opEntry M i j) i
  have hprev : ∑ j ∈ Finset.range i, opEntry M i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hM.offDiag_nonpos (ne_of_gt (Finset.mem_range.mp hj))
  linarith [hM.row_sum_range_nonneg (Nat.lt_succ_self i)]

/-- The identity operator on $\ell^2(\mathbb{N})$ is doubly hyperdominant. -/
theorem isDoublyHyperdominantOp_id :
    IsDoublyHyperdominantOp (ContinuousLinearMap.id ℝ L2) := by
  refine ⟨fun i j hij ↦ by simp [hij], ?_, ?_⟩
  · intro i
    refine ⟨summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hj; simp [Ne.symm hj]
    · rw [tsum_eq_single i]
      · simp
      · intro j hj; simp [hj.symm]
  · intro j
    refine ⟨summable_of_ne_finset_zero (s := {j}) fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hi; simp [hi]
    · rw [tsum_eq_single j]
      · simp
      · intro i hi; simp [hi]

/-- The Hilbert-space adjoint of a doubly hyperdominant operator is doubly hyperdominant. -/
theorem IsDoublyHyperdominantOp.adjoint {M : L2 →L[ℝ] L2}
    (hM : IsDoublyHyperdominantOp M) :
    IsDoublyHyperdominantOp (ContinuousLinearMap.adjoint M) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [opEntry_adjoint] using hM.offDiag_nonpos hij.symm
  · simpa [opEntry_adjoint] using hM.2.2 i
  · simpa [opEntry_adjoint] using hM.2.1 j

/-- Finite-horizon bilinear evaluation `⟪truncL2 T x, M (truncL2 T y)⟫_ℝ` expressed in terms of
`opEntry M i j`. -/
theorem inner_truncL2_op_eq_sum (M : L2 →L[ℝ] L2) (x y : Seq) (T : ℕ) :
    ⟪truncL2 T x, M (truncL2 T y)⟫_ℝ =
      ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range T, x i * opEntry M i j * y j := by
  rw [truncL2_eq_sum_basisL2 T x, truncL2_eq_sum_basisL2 T y, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_right, ← opEntry_def]
  ring

end DoublyHyperdominant

/-! ### Section 4: Causal `ℓ²`-stable linear systems and Lur'e interconnections -/

section CausalSystems

/-- A causal $\ell^2$-stable linear system: a bounded linear operator `op : L2 →L[ℝ] L2` whose
outputs before time `T` depend only on inputs before time `T`. -/
structure CausalL2System where
  /-- The underlying bounded linear operator on $\ell^2(\mathbb{N})$. -/
  op : L2 →L[ℝ] L2
  /-- Causality on $\ell^2(\mathbb{N})$: agreement on `[0, T)` implies output agreement on
  `[0, T)`. -/
  causal : ∀ (T : ℕ) (x y : L2), (∀ t < T, x t = y t) → ∀ t < T, op x t = op y t

/-- Extensionality for `CausalL2System` via the underlying operator `op`. -/
@[ext]
lemma CausalL2System.eq_of_op_eq {G₁ G₂ : CausalL2System} (h : G₁.op = G₂.op) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only [CausalL2System.mk.injEq]; exact h

lemma CausalL2System.eq_iff_op_eq {G₁ G₂ : CausalL2System} : G₁ = G₂ ↔ G₁.op = G₂.op :=
  ⟨fun h ↦ h ▸ rfl, CausalL2System.eq_of_op_eq⟩

namespace CausalL2System

noncomputable instance : Zero CausalL2System where
  zero := { op := 0, causal := fun _ _ _ _ _ _ ↦ rfl }

noncomputable instance : One CausalL2System where
  one := { op := ContinuousLinearMap.id ℝ L2, causal := fun _ _ _ h t ht ↦ h t ht }

noncomputable instance : Add CausalL2System where
  add G₁ G₂ :=
    { op := G₁.op + G₂.op
      causal := fun T x y h t ht ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, lp.coeFn_add]
        rw [G₁.causal T x y h t ht, G₂.causal T x y h t ht] }

noncomputable instance : Neg CausalL2System where
  neg G :=
    { op := -G.op
      causal := fun T x y h t ht ↦ by
        simp only [FunLike.coe_neg, Pi.neg_apply, lp.coeFn_neg]
        rw [G.causal T x y h t ht] }

noncomputable instance : Sub CausalL2System where
  sub G₁ G₂ :=
    { op := G₁.op - G₂.op
      causal := fun T x y h t ht ↦ by
        simp only [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub]
        rw [G₁.causal T x y h t ht, G₂.causal T x y h t ht] }

noncomputable instance : SMul ℝ CausalL2System where
  smul c G :=
    { op := c • G.op
      causal := fun T x y h t ht ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul]
        rw [G.causal T x y h t ht] }

@[simp] lemma op_zero : (0 : CausalL2System).op = 0 := rfl
@[simp] lemma op_one : (1 : CausalL2System).op = ContinuousLinearMap.id ℝ L2 := rfl
@[simp] lemma op_add (G₁ G₂ : CausalL2System) : (G₁ + G₂).op = G₁.op + G₂.op := rfl
@[simp] lemma op_neg (G : CausalL2System) : (-G).op = -G.op := rfl
@[simp] lemma op_sub (G₁ G₂ : CausalL2System) : (G₁ - G₂).op = G₁.op - G₂.op := rfl
@[simp] lemma op_smul (c : ℝ) (G : CausalL2System) : (c • G).op = c • G.op := rfl

/-- The unique causal extension of a `CausalL2System` to the extended signal space `Seq`. -/
def ext (G : CausalL2System) (u : Seq) : Seq :=
  fun t ↦ G.op (truncL2 (t + 1) u) t

lemma ext_def (G : CausalL2System) (u : Seq) :
    G.ext u = fun t ↦ G.op (truncL2 (t + 1) u) t := rfl

@[simp, grind =]
lemma ext_apply (G : CausalL2System) (u : Seq) (t : ℕ) :
    G.ext u t = G.op (truncL2 (t + 1) u) t := rfl

/-- At any time `t < T`, `G.ext u t` coincides with `G.op (truncL2 T u) t`. -/
lemma ext_eq_op_truncL2_of_lt (G : CausalL2System) {T t : ℕ} (ht : t < T) (u : Seq) :
    G.ext u t = G.op (truncL2 T u) t := by
  refine G.causal (t + 1) (truncL2 (t + 1) u) (truncL2 T u) ?_ t (Nat.lt_succ_self t)
  intro s hs
  have hsT : s < T := lt_of_lt_of_le hs ht
  simp [hs, hsT]

@[simp]
lemma ext_add (G : CausalL2System) (u v : Seq) : G.ext (u + v) = G.ext u + G.ext v := by
  funext t; simp [ext, truncL2_add, map_add]

@[simp]
lemma ext_neg (G : CausalL2System) (u : Seq) : G.ext (-u) = -G.ext u := by
  funext t; simp [ext, truncL2_neg, map_neg]

@[simp]
lemma ext_sub (G : CausalL2System) (u v : Seq) : G.ext (u - v) = G.ext u - G.ext v := by
  funext t; simp [ext, truncL2_sub, map_sub]

@[simp]
lemma ext_smul (G : CausalL2System) (c : ℝ) (u : Seq) : G.ext (c • u) = c • G.ext u := by
  funext t; simp [ext, truncL2_smul, map_smul]

@[simp] lemma ext_zero (G : CausalL2System) : G.ext 0 = 0 := by funext t; simp [ext]

@[simp] lemma zero_ext (u : Seq) : (0 : CausalL2System).ext u = 0 := by funext t; simp [ext]

@[simp] lemma one_ext (u : Seq) : (1 : CausalL2System).ext u = u := by funext t; simp [ext]

@[simp]
lemma add_ext (G₁ G₂ : CausalL2System) (u : Seq) : (G₁ + G₂).ext u = G₁.ext u + G₂.ext u := by
  funext t; simp [ext]

@[simp]
lemma sub_ext (G₁ G₂ : CausalL2System) (u : Seq) : (G₁ - G₂).ext u = G₁.ext u - G₂.ext u := by
  funext t; simp [ext]

@[simp]
lemma smul_ext (c : ℝ) (G : CausalL2System) (u : Seq) : (c • G).ext u = c • G.ext u := by
  funext t; simp [ext]

/-- Causality of `G.ext` on `Seq`: agreement strictly before `T` implies output agreement
strictly before `T`. -/
lemma ext_causal (G : CausalL2System) {T : ℕ} {u v : Seq}
    (h : ∀ t < T, u t = v t) : ∀ t < T, G.ext u t = G.ext v t := by
  intro t ht
  rw [G.ext_eq_op_truncL2_of_lt ht u, G.ext_eq_op_truncL2_of_lt ht v,
    truncL2_eq_of_forall_lt h]

/-- Truncated output of `G.ext u` equals the truncated output of `G.op (truncL2 T u)`. -/
lemma truncL2_ext_eq (G : CausalL2System) (T : ℕ) (u : Seq) :
    truncL2 T (G.ext u) = truncL2 T ⇑(G.op (truncL2 T u)) := by
  ext t
  by_cases ht : t < T
  · simp only [truncL2_apply, ht, ↓reduceIte, G.ext_eq_op_truncL2_of_lt ht u]
  · simp [ht]

/-- On signals in $\ell^2(\mathbb{N})$, `G.ext` agrees everywhere with `G.op`. -/
lemma ext_eq_op_of_l2 (G : CausalL2System) (u : L2) (t : ℕ) : G.ext ⇑u t = G.op u t := by
  refine G.causal (t + 1) (truncL2 (t + 1) ⇑u) u ?_ t (Nat.lt_succ_self t)
  intro s hs; simp [hs]

/-- Finite-horizon $\ell^2$-gain bound for the causal extension `G.ext`. -/
theorem norm_truncL2_ext_le (G : CausalL2System) (T : ℕ) (u : Seq) :
    ‖truncL2 T (G.ext u)‖ ≤ ‖G.op‖ * ‖truncL2 T u‖ := by
  rw [G.truncL2_ext_eq T u]
  exact (norm_truncL2_le_norm T (G.op (truncL2 T u))).trans (G.op.le_opNorm (truncL2 T u))

end CausalL2System

/-- Unit right-shift `(S x)_0 = 0`, `(S x)_{t+1} = x_t` on `Seq`. -/
def shiftSeq (x : Seq) : Seq
  | 0 => 0
  | t + 1 => x t

/-- The unit right-shift preserves `Memℓp · 2`. -/
lemma memℓp_shiftSeq (x : L2) : Memℓp (shiftSeq ⇑x) 2 := by
  have hx := (lp.memℓp x).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine memℓp_gen ?_
  have h1 : Summable (fun t : ℕ ↦ ‖shiftSeq ⇑x (t + 1)‖ ^ (2 : ℝ≥0∞).toReal) := by
    simpa [shiftSeq] using hx
  exact (summable_nat_add_iff 1).mp h1

/-- The unit delay (right-shift) system on $\ell^2(\mathbb{N})$, serving as a concrete strictly
causal `CausalL2System`. -/
noncomputable def rightShiftSystem : CausalL2System where
  op := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftSeq ⇑x, memℓp_shiftSeq x⟩
      map_add' := fun x y ↦ by
        ext t
        change shiftSeq ⇑(x + y) t = shiftSeq ⇑x t + shiftSeq ⇑y t
        cases t <;> simp [shiftSeq]
      map_smul' := fun c x ↦ by
        ext t
        change shiftSeq ⇑(c • x) t = c * shiftSeq ⇑x t
        cases t <;> simp [shiftSeq] }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg x) ?_
      rw [lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x]
      let f : ℕ → ℝ := fun t ↦ ‖shiftSeq (x : Seq) t‖ ^ (2 : ℝ≥0∞).toReal
      have h1 : Summable f := by
        simpa [f] using (memℓp_shiftSeq x).summable (by simp)
      have htsum : (∑' t : ℕ, f t) = ∑' t : ℕ, ‖x t‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [h1.tsum_eq_zero_add]
        simp [f, shiftSeq]
      exact htsum.le)
  causal := fun T x y h t ht ↦ by
    cases t with
    | zero => rfl
    | succ k => exact h k (Nat.lt_of_succ_lt ht)

@[simp]
lemma rightShiftSystem_op_apply (x : L2) (t : ℕ) :
    rightShiftSystem.op x t = match t with | 0 => 0 | k + 1 => x k := by
  dsimp [rightShiftSystem]
  cases t <;> rfl

/-- Feedback solution predicate for the Lur'e interconnection of `G` and `φ` with inputs
`(u₁, u₂)` and internal signals `(e₁, e₂)`: $e_2 = G e_1 + u_2$ and
$(e_2, e_1 - u_1) \in \Delta_\phi$. -/
def LureSolution (G : CausalL2System) (φ : ℝ → Set ℝ) (u₁ u₂ e₁ e₂ : Seq) : Prop :=
  e₂ = G.ext e₁ + u₂ ∧ staticRel φ e₂ (e₁ - u₁)

lemma lureSolution_def (G : CausalL2System) (φ : ℝ → Set ℝ) (u₁ u₂ e₁ e₂ : Seq) :
    LureSolution G φ u₁ u₂ e₁ e₂ =
      (e₂ = G.ext e₁ + u₂ ∧ staticRel φ e₂ (e₁ - u₁)) := rfl

lemma lureSolution_iff {G : CausalL2System} {φ : ℝ → Set ℝ} {u₁ u₂ e₁ e₂ : Seq} :
    LureSolution G φ u₁ u₂ e₁ e₂ ↔
      e₂ = G.ext e₁ + u₂ ∧ staticRel φ e₂ (e₁ - u₁) := Iff.rfl

/-- Well-posedness of the Lur'e interconnection `(G, φ)`: for every input `(u₁, u₂)` there is a
unique solution `(e₁, e₂)` on `Seq`, and the solution map `(u₁, u₂) ↦ (e₁, e₂)` is causal. -/
def IsWellPosedFor (G : CausalL2System) (φ : ℝ → Set ℝ) : Prop :=
  (∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, LureSolution G φ u₁ u₂ p.1 p.2) ∧
    (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
      (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
      LureSolution G φ u₁ u₂ e₁ e₂ → LureSolution G φ u₁' u₂' e₁' e₂' →
      (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t))

lemma isWellPosedFor_def (G : CausalL2System) (φ : ℝ → Set ℝ) :
    IsWellPosedFor G φ =
      ((∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, LureSolution G φ u₁ u₂ p.1 p.2) ∧
        (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
          (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
          LureSolution G φ u₁ u₂ e₁ e₂ → LureSolution G φ u₁' u₂' e₁' e₂' →
          (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t))) := rfl

lemma isWellPosedFor_iff {G : CausalL2System} {φ : ℝ → Set ℝ} :
    IsWellPosedFor G φ ↔
      (∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, LureSolution G φ u₁ u₂ p.1 p.2) ∧
        (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
          (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
          LureSolution G φ u₁ u₂ e₁ e₂ → LureSolution G φ u₁' u₂' e₁' e₂' →
          (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t)) := Iff.rfl

lemma IsWellPosedFor.exists_solution {G : CausalL2System} {φ : ℝ → Set ℝ}
    (hwp : IsWellPosedFor G φ) (u₁ u₂ : Seq) :
    ∃ e₁ e₂ : Seq, LureSolution G φ u₁ u₂ e₁ e₂ := by
  obtain ⟨p, hp, _⟩ := hwp.1 u₁ u₂; exact ⟨p.1, p.2, hp⟩

lemma IsWellPosedFor.unique_solution {G : CausalL2System} {φ : ℝ → Set ℝ}
    (hwp : IsWellPosedFor G φ) {u₁ u₂ e₁ e₂ e₁' e₂' : Seq}
    (h : LureSolution G φ u₁ u₂ e₁ e₂) (h' : LureSolution G φ u₁ u₂ e₁' e₂') :
    e₁ = e₁' ∧ e₂ = e₂' := by
  obtain ⟨p, _, hp_uniq⟩ := hwp.1 u₁ u₂
  have heq := (hp_uniq (e₁, e₂) h).trans (hp_uniq (e₁', e₂') h').symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

lemma IsWellPosedFor.causal_solution {G : CausalL2System} {φ : ℝ → Set ℝ}
    (hwp : IsWellPosedFor G φ) {T : ℕ} {u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq}
    (hu₁ : ∀ t < T, u₁ t = u₁' t) (hu₂ : ∀ t < T, u₂ t = u₂' t)
    (h : LureSolution G φ u₁ u₂ e₁ e₂) (h' : LureSolution G φ u₁' u₂' e₁' e₂') :
    (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t) :=
  hwp.2 T u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' hu₁ hu₂ h h'

/-- Robust $\ell^2$-gain stability of `G` against a class `ΔClass` of static nonlinearities:
well-posedness for every $\phi \in \Delta_{\mathrm{Class}}$ together with uniform finite-gain
bounds across all horizons $T \in \mathbb{N}_0$. -/
def IsRobustlyStable (G : CausalL2System) (ΔClass : Set (ℝ → Set ℝ)) : Prop :=
  (∀ φ ∈ ΔClass, IsWellPosedFor G φ) ∧
    ∃ γ ≥ 0, ∃ β ≥ 0, ∀ φ ∈ ΔClass, ∀ u₁ u₂ e₁ e₂,
      LureSolution G φ u₁ u₂ e₁ e₂ →
        ∀ T : ℕ,
          √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
            γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) + β

lemma isRobustlyStable_def (G : CausalL2System) (ΔClass : Set (ℝ → Set ℝ)) :
    IsRobustlyStable G ΔClass =
      ((∀ φ ∈ ΔClass, IsWellPosedFor G φ) ∧
        ∃ γ ≥ 0, ∃ β ≥ 0, ∀ φ ∈ ΔClass, ∀ u₁ u₂ e₁ e₂,
          LureSolution G φ u₁ u₂ e₁ e₂ →
            ∀ T : ℕ,
              √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
                γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) + β) := rfl

lemma isRobustlyStable_iff {G : CausalL2System} {ΔClass : Set (ℝ → Set ℝ)} :
    IsRobustlyStable G ΔClass ↔
      (∀ φ ∈ ΔClass, IsWellPosedFor G φ) ∧
        ∃ γ ≥ 0, ∃ β ≥ 0, ∀ φ ∈ ΔClass, ∀ u₁ u₂ e₁ e₂,
          LureSolution G φ u₁ u₂ e₁ e₂ →
            ∀ T : ℕ,
              √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
                γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) + β := Iff.rfl

/-- Non-vacuity check: the zero plant `0 : CausalL2System` is robustly stable against every
finite-slope class `{φ | InSlopeClass (k : WithTop ℝ) φ}` (`0 < k`). -/
theorem isRobustlyStable_zero_of_lt_top {k : ℝ} (hk : 0 < k) :
    IsRobustlyStable (0 : CausalL2System) {φ | InSlopeClass (k : WithTop ℝ) φ} := by
  classical
  refine ⟨?_, k + 2, by linarith, 0, le_rfl, ?_⟩
  · intro φ hφ
    have hφ' := inSlopeClass_coe_iff.mp hφ
    refine ⟨fun u₁ u₂ ↦ ?_, ?_⟩
    · let y : Seq := fun t ↦ Classical.choose (hφ'.1 (u₂ t))
      have hy : ∀ t, y t ∈ φ (u₂ t) := fun t ↦ Classical.choose_spec (hφ'.1 (u₂ t))
      refine ⟨(u₁ + y, u₂), ⟨by simp, fun t ↦ by simpa using hy t⟩, ?_⟩
      rintro ⟨e₁, e₂⟩ ⟨he₂, hrel⟩
      have he₂_eq : e₂ = u₂ := by simpa using he₂
      subst he₂_eq
      have he₁_eq : e₁ = u₁ + y := by
        ext t
        have huniq := hφ'.2.2.2.unique (hrel t) (hy t)
        rw [Pi.add_apply]; linarith [show e₁ t - u₁ t = y t from huniq]
      simp [he₁_eq]
    · intro T u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' hu₁ hu₂ hs hs'
      have he₂ : e₂ = u₂ := by simpa using hs.1
      have he₂' : e₂' = u₂' := by simpa using hs'.1
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hrel : e₁ t - u₁ t ∈ φ (u₂ t) := he₂ ▸ hs.2 t
        have hrel' : e₁' t - u₁' t ∈ φ (u₂' t) := he₂' ▸ hs'.2 t
        rw [hu₂ t ht] at hrel
        have huniq := hφ'.2.2.2.unique hrel hrel'
        linarith [hu₁ t ht]
      · rw [he₂, he₂']; exact hu₂ t ht
  · intro φ hφ u₁ u₂ e₁ e₂ hs T
    have hφ' := inSlopeClass_coe_iff.mp hφ
    have he₂ : e₂ = u₂ := by simpa using hs.1
    rw [he₂] at hs ⊢
    have hdiff_le : ‖truncL2 T (e₁ - u₁)‖ ≤ k * ‖truncL2 T u₂‖ := by
      have hsq : ‖truncL2 T (e₁ - u₁)‖ ^ 2 ≤ (k * ‖truncL2 T u₂‖) ^ 2 := by
        rw [norm_sq_truncL2, mul_pow, norm_sq_truncL2, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hlip := hφ'.2.2.2.abs_sub_le hk.le (hs.2 t) hφ'.2.1
        simp only [sub_zero] at hlip
        have hsq_t : (e₁ t - u₁ t) ^ 2 ≤ (k * |u₂ t|) ^ 2 := by
          rw [← sq_abs (e₁ t - u₁ t)]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        simpa [mul_pow, sq_abs] using hsq_t
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hk.le (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    have he₁_le : ‖truncL2 T e₁‖ ≤ ‖truncL2 T u₁‖ + k * ‖truncL2 T u₂‖ := by
      have hdecomp : truncL2 T e₁ = truncL2 T u₁ + truncL2 T (e₁ - u₁) := by
        ext t; by_cases ht : t < T <;> simp [ht]
      calc
        ‖truncL2 T e₁‖ = ‖truncL2 T u₁ + truncL2 T (e₁ - u₁)‖ := by rw [hdecomp]
        _ ≤ ‖truncL2 T u₁‖ + ‖truncL2 T (e₁ - u₁)‖ := norm_add_le _ _
        _ ≤ ‖truncL2 T u₁‖ + k * ‖truncL2 T u₂‖ := by gcongr
    have hnorm_sum :
        √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) ≤ ‖truncL2 T e₁‖ + ‖truncL2 T u₂‖ := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
      nlinarith [norm_nonneg (truncL2 T e₁), norm_nonneg (truncL2 T u₂)]
    have hu1 : ‖truncL2 T u₁‖ ≤ √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hu2 : ‖truncL2 T u₂‖ ≤ √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have hsqrt_nn : 0 ≤ √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (truncL2 T u₁), norm_nonneg (truncL2 T u₂)]

/-- The O'Shea–Zames–Falb quadratic form
$2\langle M x, y \rangle - \frac{2}{\kappa}\langle M y, y \rangle$ (with the second term $0$ when
$\kappa = \infty$). -/
noncomputable def ozfQuadForm (κ : WithTop ℝ) (M : L2 →L[ℝ] L2) (x y : L2) : ℝ :=
  2 * ⟪M x, y⟫_ℝ - match κ with
    | ⊤ => 0
    | (k : ℝ) => (2 / k) * ⟪M y, y⟫_ℝ

lemma ozfQuadForm_def (κ : WithTop ℝ) (M : L2 →L[ℝ] L2) (x y : L2) :
    ozfQuadForm κ M x y =
      2 * ⟪M x, y⟫_ℝ - match κ with
        | ⊤ => 0
        | (k : ℝ) => (2 / k) * ⟪M y, y⟫_ℝ := rfl

@[simp, grind =] lemma ozfQuadForm_top (M : L2 →L[ℝ] L2) (x y : L2) :
    ozfQuadForm ⊤ M x y = 2 * ⟪M x, y⟫_ℝ := by simp [ozfQuadForm]

@[simp, grind =] lemma ozfQuadForm_coe (k : ℝ) (M : L2 →L[ℝ] L2) (x y : L2) :
    ozfQuadForm (k : WithTop ℝ) M x y = 2 * ⟪M x, y⟫_ℝ - (2 / k) * ⟪M y, y⟫_ℝ := rfl

/-- Equivalence of `2 * ⟪M x, y⟫_ℝ` with the symmetric block inner product
`⟪x, M^* y⟫_ℝ + ⟪y, M x⟫_ℝ`. -/
lemma inner_adjoint_add_inner (M : L2 →L[ℝ] L2) (x y : L2) :
    ⟪x, ContinuousLinearMap.adjoint M y⟫_ℝ + ⟪y, M x⟫_ℝ = 2 * ⟪M x, y⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm y (M x)]; ring

/-- Expansion of `ozfQuadForm (k : WithTop ℝ) M x y` in block-multiplier form using `M` and its
Hilbert-space adjoint `M^*`. -/
lemma ozfQuadForm_eq_adjoint (k : ℝ) (M : L2 →L[ℝ] L2) (x y : L2) :
    ozfQuadForm (k : WithTop ℝ) M x y =
      (⟪x, ContinuousLinearMap.adjoint M y⟫_ℝ + ⟪y, M x⟫_ℝ) -
        (1 / k) * (⟪y, M y⟫_ℝ + ⟪y, ContinuousLinearMap.adjoint M y⟫_ℝ) := by
  rw [ozfQuadForm_coe, inner_adjoint_add_inner, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm y (M y)]
  ring

/-- Loop-transformation identity for `ozfQuadForm`: subtracting `(1 / k) • y` from `x` reduces
the finite-slope form at `k` to the monotone form at `⊤`. -/
lemma ozfQuadForm_coe_eq_top {k : ℝ} (hk : 0 < k) (M : L2 →L[ℝ] L2) (x y : L2) :
    ozfQuadForm (k : WithTop ℝ) M x y = ozfQuadForm ⊤ M (x - (1 / k) • y) y := by
  have hk_ne : k ≠ 0 := hk.ne'
  rw [ozfQuadForm_coe, ozfQuadForm_top, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
  field_simp [hk_ne]

end CausalSystems

end Papers.arxiv_2607_23599
