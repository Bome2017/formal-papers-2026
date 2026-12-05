/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.IntervalJensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Measure-Space and Matrix Jensen-Type Inequalities

This module formalizes Section 1 of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and
David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their applications*
(`arXiv:2609.14359`):

1. **Unweighted and weighted matrix Jensen-type inequalities**: `matrix_row_sum_jensen`,
   `strictConvexOn_matrix_row_sum_jensen_eq_iff`, `weighted_matrix_row_sum_jensen`, and
   `strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff`.
2. **Generalized degree and measure-space Jensen-type inequality**: `generalizedDegree`,
   `avgGeneralizedDegree`, `measureSpace_jensen`, and `strictConvexOn_measureSpace_jensen_eq_iff`.

## Main declarations

* `Papers.arxiv_2609_14359.rowSum`, `Papers.arxiv_2609_14359.weightedRowSum`,
  `Papers.arxiv_2609_14359.avgRowSum`
* `Papers.arxiv_2609_14359.matrix_row_sum_jensen`,
  `Papers.arxiv_2609_14359.strictConvexOn_matrix_row_sum_jensen_eq_iff`
* `Papers.arxiv_2609_14359.weighted_matrix_row_sum_jensen`,
  `Papers.arxiv_2609_14359.strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff`
* `Papers.arxiv_2609_14359.generalizedDegree`,
  `Papers.arxiv_2609_14359.avgGeneralizedDegree`
* `Papers.arxiv_2609_14359.measureSpace_jensen`,
  `Papers.arxiv_2609_14359.strictConvexOn_measureSpace_jensen_eq_iff`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* `\label{t1}`: `matrix_row_sum_jensen`, `strictConvexOn_matrix_row_sum_jensen_eq_iff`.
* `\label{t2}`: `weighted_matrix_row_sum_jensen`,
  `strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff`.
* `\label{t3}`: `generalizedDegree`, `avgGeneralizedDegree`, `measureSpace_jensen`,
  `strictConvexOn_measureSpace_jensen_eq_iff`.

## Formalization Notes

In `\label{t3}` (`jensen.tex:132-136`), the almost-everywhere quantifiers `v \in V` and `e \in E`
around `\int_V M(v, e)\,d\mu(v) = c` and `\delta(v) = \int_E M(v, e)\,wt(e)\,d\tau(e) \in I` are
transposed in the source display; `measureSpace_jensen` uses the mathematically well-typed
quantifiers `\tau`-a.e. `e \in E` and `\mu`-a.e. `v \in V` (matching equations `(1)` and `(2)` in
Section 2). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped BigOperators

/-! ### Section 1A: Finite matrix row-sum Jensen-type inequalities -/

section MatrixJensen

/-- The `i`-th row sum `∑ j, M i j` of a `p × q` real matrix `M`. -/
@[expose] def rowSum {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) : ℝ :=
  ∑ j : Fin q, M i j

/-- The `i`-th weighted row sum `∑ j, M i j * x j` of a `p × q` real matrix `M` against weights
`x : Fin q → ℝ`. -/
@[expose] def weightedRowSum {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ)
    (i : Fin p) : ℝ :=
  ∑ j : Fin q, M i j * x j

/-- The arithmetic mean `(p : ℝ)⁻¹ * ∑ i : Fin p, d i` of a `p`-tuple `d : Fin p → ℝ`. -/
@[expose] def avgRowSum {p : ℕ} (d : Fin p → ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ i : Fin p, d i

lemma rowSum_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) :
    rowSum M i = ∑ j : Fin q, M i j :=
  rfl

lemma weightedRowSum_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) (i : Fin p) :
    weightedRowSum M x i = ∑ j : Fin q, M i j * x j :=
  rfl

lemma avgRowSum_def {p : ℕ} (d : Fin p → ℝ) :
    avgRowSum d = (p : ℝ)⁻¹ * ∑ i : Fin p, d i :=
  rfl

/-- Average of the weighted row sums of a matrix with constant column sum `c`. -/
theorem avgRowSum_weightedRowSum {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {c : ℝ}
    (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c) (x : Fin q → ℝ) :
    avgRowSum (weightedRowSum M x) = c * (∑ j : Fin q, x j) / (p : ℝ) := by
  rw [avgRowSum_def]
  have hsum : ∑ i : Fin p, weightedRowSum M x i = c * ∑ j : Fin q, x j := by
    simp only [weightedRowSum_def]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, Finset.mul_sum]
  rw [hsum]
  ring

/-- Average of the unweighted row sums of a matrix with constant column sum `c`. -/
theorem avgRowSum_rowSum {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {c : ℝ}
    (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c) :
    avgRowSum (rowSum M) = (q : ℝ) * c / (p : ℝ) := by
  have h := avgRowSum_weightedRowSum hcol (fun _ : Fin q ↦ (1 : ℝ))
  have hrow : rowSum M = weightedRowSum M (fun _ : Fin q ↦ (1 : ℝ)) := by
    ext i
    simp [rowSum_def, weightedRowSum_def]
  rw [hrow, h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- **Weighted matrix row-sum Jensen-type inequality**: for a `p × q` real matrix `M` with
constant column sum `c`, weights `x` with `s = ∑ j, x j > 0`, and `f(t) = t * φ(t)` convex on an
interval `I` containing the weighted row sums `d i = ∑ j, M i j * x j`,
`s⁻¹ * ∑ j, ∑ i, φ (d i) * M i j * x j ≥ c * φ d̄`. -/
theorem weighted_matrix_row_sum_jensen {p q : ℕ} (hp : 0 < p) {M : Matrix (Fin p) (Fin q) ℝ}
    {c : ℝ} (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c) {x : Fin q → ℝ}
    (hs : 0 < ∑ j : Fin q, x j) {I : Set ℝ} {φ : ℝ → ℝ}
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ i : Fin p, weightedRowSum M x i ∈ I) :
    c * φ (avgRowSum (weightedRowSum M x)) ≤
      (∑ j : Fin q, x j)⁻¹ *
        ∑ j : Fin q, ∑ i : Fin p, φ (weightedRowSum M x i) * M i j * x j := by
  set d := weightedRowSum M x
  set dbar := avgRowSum d
  set s := ∑ j : Fin q, x j
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin p)), (0 : ℝ) ≤ (p : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ i : Fin p, (p : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, hp0]
  have hjensen := hf.map_sum_le hw_nonneg hw_sum (fun i _ ↦ hdI i)
  have hcenter : ∑ i : Fin p, (p : ℝ)⁻¹ • d i = dbar := by
    rw [← Finset.smul_sum, smul_eq_mul]
    rfl
  rw [hcenter] at hjensen
  have hdbar_eq : dbar = c * s / (p : ℝ) := avgRowSum_weightedRowSum hcol x
  have hdouble :
      ∑ j : Fin q, ∑ i : Fin p, φ (d i) * M i j * x j = ∑ i : Fin p, d i * φ (d i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, weightedRowSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdouble]
  have hmul : (p : ℝ) * (dbar * φ dbar) ≤ ∑ i : Fin p, d i * φ (d i) := by
    calc (p : ℝ) * (dbar * φ dbar)
        ≤ (p : ℝ) * ∑ i : Fin p, (p : ℝ)⁻¹ • (d i * φ (d i)) :=
          mul_le_mul_of_nonneg_left hjensen hp_pos.le
      _ = ∑ i : Fin p, (p : ℝ) * ((p : ℝ)⁻¹ * (d i * φ (d i))) := by
          simp only [smul_eq_mul, Finset.mul_sum]
      _ = ∑ i : Fin p, d i * φ (d i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_inv_cancel_left₀ hp0]
  have hpd : (p : ℝ) * dbar = c * s := by
    rw [hdbar_eq]
    field_simp [hp0]
  have hscale : s * (c * φ dbar) ≤ ∑ i : Fin p, d i * φ (d i) := by
    calc s * (c * φ dbar) = (c * s) * φ dbar := by ring
      _ = ((p : ℝ) * dbar) * φ dbar := by rw [hpd]
      _ = (p : ℝ) * (dbar * φ dbar) := by ring
      _ ≤ ∑ i : Fin p, d i * φ (d i) := hmul
  rw [le_inv_mul_iff₀ hs]
  exact hscale

/-- Equality characterization in `weighted_matrix_row_sum_jensen` when `f(t) = t * φ(t)` is
strictly convex on `I`. -/
theorem strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff {p q : ℕ} (hp : 0 < p)
    {M : Matrix (Fin p) (Fin q) ℝ} {c : ℝ} (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c)
    {x : Fin q → ℝ} (hs : 0 < ∑ j : Fin q, x j) {I : Set ℝ} {φ : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ i : Fin p, weightedRowSum M x i ∈ I) :
    ((∑ j : Fin q, x j)⁻¹ *
        ∑ j : Fin q, ∑ i : Fin p, φ (weightedRowSum M x i) * M i j * x j =
      c * φ (avgRowSum (weightedRowSum M x))) ↔
      ∀ i : Fin p, weightedRowSum M x i = avgRowSum (weightedRowSum M x) := by
  set d := weightedRowSum M x
  set dbar := avgRowSum d
  set s := ∑ j : Fin q, x j
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin p)), (0 : ℝ) < (p : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hp_pos
  have hw_sum : ∑ i : Fin p, (p : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, hp0]
  have hdbar_eq : dbar = c * s / (p : ℝ) := avgRowSum_weightedRowSum hcol x
  have hpd : (p : ℝ) * dbar = c * s := by
    rw [hdbar_eq]
    field_simp [hp0]
  have hdouble :
      ∑ j : Fin q, ∑ i : Fin p, φ (d i) * M i j * x j = ∑ i : Fin p, d i * φ (d i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, weightedRowSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcenter : ∑ i : Fin p, (p : ℝ)⁻¹ • d i = dbar := by
    rw [← Finset.smul_sum, smul_eq_mul]
    rfl
  rw [hdouble, inv_mul_eq_iff_eq_mul₀ hs0]
  have hiff := hf.map_sum_eq_iff hw_pos hw_sum (fun i _ ↦ hdI i)
  rw [hcenter] at hiff
  constructor
  · intro heq
    have hsum_eq : ∑ i : Fin p, (p : ℝ)⁻¹ • (d i * φ (d i)) = dbar * φ dbar := by
      calc ∑ i : Fin p, (p : ℝ)⁻¹ • (d i * φ (d i))
          = (p : ℝ)⁻¹ * ∑ i : Fin p, d i * φ (d i) := by
              simp only [smul_eq_mul, ← Finset.mul_sum]
        _ = (p : ℝ)⁻¹ * (s * (c * φ dbar)) := by rw [heq]
        _ = (p : ℝ)⁻¹ * (((p : ℝ) * dbar) * φ dbar) := by
              have hsc : s * (c * φ dbar) = ((p : ℝ) * dbar) * φ dbar := by
                calc s * (c * φ dbar) = (c * s) * φ dbar := by ring
                  _ = ((p : ℝ) * dbar) * φ dbar := by rw [hpd]
              rw [hsc]
        _ = dbar * φ dbar := by field_simp [hp0]
    exact fun i ↦ hiff.mp hsum_eq.symm i (Finset.mem_univ i)
  · intro hconst
    calc ∑ i : Fin p, d i * φ (d i)
        = ∑ _i : Fin p, dbar * φ dbar :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
      _ = (p : ℝ) * (dbar * φ dbar) := by
          simp [Finset.sum_const, Finset.card_univ]
      _ = ((p : ℝ) * dbar) * φ dbar := by ring
      _ = (c * s) * φ dbar := by rw [hpd]
      _ = s * (c * φ dbar) := by ring

/-- **Unweighted matrix row-sum Jensen-type inequality**: for a `p × q` real matrix `M` (`p, q > 0`)
with constant column sum `c` and `f(t) = t * φ(t)` convex on an interval `I` containing the row
sums `d i = ∑ j, M i j`, `(q : ℝ)⁻¹ * ∑ j, ∑ i, M i j * φ (d i) ≥ c * φ d̄`. -/
theorem matrix_row_sum_jensen {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {M : Matrix (Fin p) (Fin q) ℝ} {c : ℝ} (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c)
    {I : Set ℝ} {φ : ℝ → ℝ} (hf : ConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ i : Fin p, rowSum M i ∈ I) :
    c * φ (avgRowSum (rowSum M)) ≤
      (q : ℝ)⁻¹ * ∑ j : Fin q, ∑ i : Fin p, M i j * φ (rowSum M i) := by
  have hs : 0 < ∑ _j : Fin q, (1 : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Nat.cast_pos.mpr hq]
  have hrow : rowSum M = weightedRowSum M (fun _ : Fin q ↦ (1 : ℝ)) := by
    ext i
    simp [rowSum_def, weightedRowSum_def]
  have hdI' : ∀ i : Fin p, weightedRowSum M (fun _ : Fin q ↦ (1 : ℝ)) i ∈ I := by
    rwa [← hrow]
  have h := weighted_matrix_row_sum_jensen hp hcol hs hf hdI'
  rw [← hrow] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp_rw [mul_comm (M _ _) (φ _)]
  exact h

/-- Equality characterization in `matrix_row_sum_jensen` when `f(t) = t * φ(t)` is strictly convex
on `I`. -/
theorem strictConvexOn_matrix_row_sum_jensen_eq_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {M : Matrix (Fin p) (Fin q) ℝ} {c : ℝ} (hcol : ∀ j : Fin q, ∑ i : Fin p, M i j = c)
    {I : Set ℝ} {φ : ℝ → ℝ} (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ i : Fin p, rowSum M i ∈ I) :
    ((q : ℝ)⁻¹ * ∑ j : Fin q, ∑ i : Fin p, M i j * φ (rowSum M i) =
      c * φ (avgRowSum (rowSum M))) ↔
      ∀ i : Fin p, rowSum M i = avgRowSum (rowSum M) := by
  have hs : 0 < ∑ _j : Fin q, (1 : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Nat.cast_pos.mpr hq]
  have hrow : rowSum M = weightedRowSum M (fun _ : Fin q ↦ (1 : ℝ)) := by
    ext i
    simp [rowSum_def, weightedRowSum_def]
  have hdI' : ∀ i : Fin p, weightedRowSum M (fun _ : Fin q ↦ (1 : ℝ)) i ∈ I := by
    rwa [← hrow]
  have h := strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff hp hcol hs hf hdI'
  rw [← hrow] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp_rw [mul_comm (M _ _) (φ _)]
  exact h

end MatrixJensen

/-! ### Section 1B: Measure-space Jensen-type inequality -/

section MeasureSpaceJensen

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

/-- The generalized degree function `δ(v) = ∫ e, M v e * wt e ∂τ` for a kernel `M : V → E → ℝ`
and weight function `wt : E → ℝ`. -/
@[expose] def generalizedDegree (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) : ℝ :=
  ∫ e, M v e * wt e ∂τ

/-- The `μ`-average `⨍ v, generalizedDegree M wt τ v ∂μ` of the generalized degree function. -/
@[expose] def avgGeneralizedDegree (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V)
    (τ : Measure E) : ℝ :=
  ⨍ v, generalizedDegree M wt τ v ∂μ

omit [MeasurableSpace V] in
lemma generalizedDegree_def (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    generalizedDegree M wt τ v = ∫ e, M v e * wt e ∂τ :=
  rfl

lemma avgGeneralizedDegree_def (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V) (τ : Measure E) :
    avgGeneralizedDegree M wt μ τ = ⨍ v, generalizedDegree M wt τ v ∂μ :=
  rfl

/-- `μ`-integrability of `generalizedDegree M wt τ` from product integrability of `M * wt`. -/
theorem integrable_generalizedDegree {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ}
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (generalizedDegree M wt τ) μ :=
  hMwt.integral_prod_left

/-- Total `μ`-integral of `generalizedDegree M wt τ` equals `c * ∫ e, wt e ∂τ` when
`∫ v, M v e ∂μ = c` for `τ`-a.e. `e`. -/
theorem integral_generalizedDegree_eq {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    ∫ v, generalizedDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ := by
  calc ∫ v, generalizedDegree M wt τ v ∂μ
      = ∫ p : V × E, M p.1 p.2 * wt p.2 ∂(μ.prod τ) := (integral_prod _ hMwt).symm
    _ = ∫ p : E × V, M p.2 p.1 * wt p.1 ∂(τ.prod μ) :=
        (integral_prod_swap (fun p : V × E ↦ M p.1 p.2 * wt p.2)).symm
    _ = ∫ e, ∫ v, M v e * wt e ∂μ ∂τ := integral_prod _ hMwt.swap
    _ = ∫ e, (∫ v, M v e ∂μ) * wt e ∂τ := by
        refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
        dsimp only
        rw [integral_mul_const]
    _ = ∫ e, c * wt e ∂τ := by
        refine integral_congr_ae (hcol.mono fun e he ↦ ?_)
        dsimp only
        rw [he]
    _ = c * ∫ e, wt e ∂τ := integral_const_mul c wt

/-- `μ`-average of `generalizedDegree M wt τ` equals `c * (∫ e, wt e ∂τ) / μ.real univ`. -/
theorem avgGeneralizedDegree_eq {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    avgGeneralizedDegree M wt μ τ = c * (∫ e, wt e ∂τ) / μ.real univ := by
  rw [avgGeneralizedDegree_def, average_eq, integral_generalizedDegree_eq hMwt hcol, smul_eq_mul]
  ring

/-- `μ`-integrability of `v ↦ generalizedDegree M wt τ v * φ (generalizedDegree M wt τ v)`
from product integrability of `φ(δ(v)) * M(v, e) * wt(e)`. -/
theorem integrable_mul_generalizedDegree {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable (fun p : V × E ↦
      φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (fun v ↦ generalizedDegree M wt τ v * φ (generalizedDegree M wt τ v)) μ := by
  have hint := hφMwt.integral_prod_left
  refine hint.congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  simp_rw [mul_assoc (φ (generalizedDegree M wt τ v))]
  rw [integral_const_mul, ← generalizedDegree_def, mul_comm]

/-- Fubini identity reducing the product integral `∫ φ(δ(v)) * M(v, e) * wt(e) d(μ × τ)` to
`∫ δ(v) * φ(δ(v)) dμ`. -/
theorem integral_mul_generalizedDegree_eq {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable (fun p : V × E ↦
      φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    ∫ p : V × E, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      ∫ v, generalizedDegree M wt τ v * φ (generalizedDegree M wt τ v) ∂μ := by
  rw [integral_prod _ hφMwt]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  simp_rw [mul_assoc (φ (generalizedDegree M wt τ v))]
  rw [integral_const_mul, ← generalizedDegree_def, mul_comm]

/-- **Measure-space Jensen-type inequality** (Mondal–Johnson–Mohapatra): for positive measure
spaces `(V, μ)` (`0 < μ(V) < ∞`) and `(E, τ)`, kernel `M : V → E → ℝ`, weight `wt : E → ℝ` with
`0 < s = ∫ e, wt e ∂τ < ∞`, constant column integral `∫ v, M v e ∂μ = c` for `τ`-a.e. `e`, and
`f(t) = t * φ(t)` convex on an interval `I` containing `δ(v)` for `μ`-a.e. `v`,
`s⁻¹ * ∫_{V × E} φ(δ(v)) * M(v, e) * wt(e) d(μ × τ) ≥ c * φ(δ̄)`. -/
theorem measureSpace_jensen {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t))
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, generalizedDegree M wt τ v ∈ I)
    (hφMwt : Integrable (fun p : V × E ↦
      φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    c * φ (avgGeneralizedDegree M wt μ τ) ≤
      (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  set δ := generalizedDegree M wt τ
  set dbar := avgGeneralizedDegree M wt μ τ
  set s := ∫ e, wt e ∂τ
  have hδ_int : Integrable δ μ := integrable_generalizedDegree hMwt
  have hfδ_int : Integrable ((fun t ↦ t * φ t) ∘ δ) μ := integrable_mul_generalizedDegree hφMwt
  have hjensen := hf.mul_map_average_le_integral_of_real hδI hδ_int hfδ_int
  change μ.real univ * (dbar * φ dbar) ≤ ∫ v, δ v * φ (δ v) ∂μ at hjensen
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hdbar_eq : dbar = c * s / μ.real univ := avgGeneralizedDegree_eq hMwt hcol
  have hμd : μ.real univ * dbar = c * s := by
    rw [hdbar_eq]
    field_simp [hμ_pos.ne']
  rw [integral_mul_generalizedDegree_eq hφMwt, le_inv_mul_iff₀ hs]
  calc s * (c * φ dbar) = (c * s) * φ dbar := by ring
    _ = (μ.real univ * dbar) * φ dbar := by rw [hμd]
    _ = μ.real univ * (dbar * φ dbar) := by ring
    _ ≤ ∫ v, δ v * φ (δ v) ∂μ := hjensen

/-- **Equality criterion in the measure-space Jensen-type inequality**: when `f(t) = t * φ(t)` is
strictly convex on `I`, equality holds in `measureSpace_jensen` if and only if
`generalizedDegree M wt τ =ᵐ[μ] Function.const V (avgGeneralizedDegree M wt μ τ)`. -/
theorem strictConvexOn_measureSpace_jensen_eq_iff {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, generalizedDegree M wt τ v ∈ I)
    (hφMwt : Integrable (fun p : V × E ↦
      φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    ((∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      c * φ (avgGeneralizedDegree M wt μ τ)) ↔
      generalizedDegree M wt τ =ᵐ[μ] Function.const V (avgGeneralizedDegree M wt μ τ) := by
  set δ := generalizedDegree M wt τ
  set dbar := avgGeneralizedDegree M wt μ τ
  set s := ∫ e, wt e ∂τ
  have hδ_int : Integrable δ μ := integrable_generalizedDegree hMwt
  have hfδ_int : Integrable ((fun t ↦ t * φ t) ∘ δ) μ := integrable_mul_generalizedDegree hφMwt
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hdbar_eq : dbar = c * s / μ.real univ := avgGeneralizedDegree_eq hMwt hcol
  have hμd : μ.real univ * dbar = c * s := by
    rw [hdbar_eq]
    field_simp [hμ_pos.ne']
  rw [integral_mul_generalizedDegree_eq hφMwt, inv_mul_eq_iff_eq_mul₀ hs.ne']
  have hiff := hf.mul_map_average_eq_integral_iff_ae_eq_const_of_real hδI hδ_int hfδ_int
  change (∫ v, δ v * φ (δ v) ∂μ = μ.real univ * (dbar * φ dbar)) ↔ δ =ᵐ[μ] const V dbar at hiff
  have hrhs : s * (c * φ dbar) = μ.real univ * (dbar * φ dbar) := by
    calc s * (c * φ dbar) = (c * s) * φ dbar := by ring
      _ = (μ.real univ * dbar) * φ dbar := by rw [hμd]
      _ = μ.real univ * (dbar * φ dbar) := by ring
  rw [hrhs]
  exact hiff

/-- **Erratum counterexample for `\label{t3}` (`jensen.tex:132-136`)**: on `V = E = Bool` with
counting measure (`Measure.count`), `wt(e) = 1`, `c = 4`, `I = (0, ∞)`, `φ(t) = log t`
(`t log t` strictly convex on `I`), and kernel `M(v, false) = 2`, `M(v, true) = 0`, we have
`0 < μ(V) = 2 < ∞`, `0 < s = 2 < ∞`, `δ(v) = 2 ∈ I` for all `v`, and `∫ v, M v false ∂μ = 4 = c`
on `{false}`, yet without `τ`-a.e. column constancy `∫ v, M v e ∂μ = c` the inequality `(*)`
reverses (`2 log 2 < 4 log 2`). -/
theorem transposed_ae_quantifiers_counterexample :
    let μ : Measure Bool := Measure.count
    let τ : Measure Bool := Measure.count
    let M : Bool → Bool → ℝ := fun _ e ↦ if e then 0 else 2
    let wt : Bool → ℝ := fun _ ↦ 1
    let c : ℝ := 4
    let φ : ℝ → ℝ := Real.log
    0 < μ.real univ ∧
      0 < ∫ e, wt e ∂τ ∧
      StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ t * φ t) ∧
      (∀ v : Bool, generalizedDegree M wt τ v ∈ Ioi (0 : ℝ)) ∧
      (∫ v, M v false ∂μ = c) ∧
      (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : Bool × Bool, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) <
        c * φ (avgGeneralizedDegree M wt μ τ) := by
  intro μ τ M wt c φ
  have hcount : (Measure.count : Measure Bool) = Measure.dirac false + Measure.dirac true := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b <;> simp
  have hμ_eq : μ = Measure.dirac false + Measure.dirac true := hcount
  have hτ_eq : τ = Measure.dirac false + Measure.dirac true := hcount
  have hμ_univ : μ univ = 2 := by
    rw [hμ_eq]
    simp [one_add_one_eq_two]
  have hμ_real : μ.real univ = 2 := by
    rw [measureReal_def, hμ_univ]
    norm_num
  have hint_bool (f : Bool → ℝ) : ∫ b, f b ∂(Measure.dirac false + Measure.dirac true) =
      f false + f true := by
    simp [integral_add_measure]
  have hs : ∫ e, wt e ∂τ = 2 := by
    rw [hτ_eq, hint_bool]
    norm_num [wt]
  have hδ : ∀ v : Bool, generalizedDegree M wt τ v = 2 := by
    intro v
    rw [generalizedDegree_def, hτ_eq, hint_bool]
    norm_num [M, wt]
  have havg : avgGeneralizedDegree M wt μ τ = 2 := by
    rw [avgGeneralizedDegree_def, average_eq, hμ_real, hμ_eq, hint_bool, hδ false, hδ true]
    norm_num
  have hcol_false : ∫ v, M v false ∂μ = c := by
    rw [hμ_eq, hint_bool]
    norm_num [M, c]
  have hprod :
      ∫ p : Bool × Bool, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        4 * Real.log 2 := by
    rw [integral_prod _ (Integrable.of_finite), hμ_eq, hτ_eq, hint_bool, hint_bool, hint_bool,
      ← hτ_eq, hδ false, hδ true]
    simp only [M, wt, φ, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨by linarith, by linarith,
    (Real.strictConvexOn_mul_log).subset Ioi_subset_Ici_self (convex_Ioi 0),
    fun v ↦ by rw [hδ v]; norm_num, hcol_false, ?_⟩
  rw [hs, hprod, havg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp only [c, φ]
  linarith

end MeasureSpaceJensen

end

end

end Papers.arxiv_2609_14359
