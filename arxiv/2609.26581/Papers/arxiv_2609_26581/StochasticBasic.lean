module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalExpectation

/-!
# Stochastic Foundations for Polyak-Type Extragradient Methods

This module establishes the finite-sum and mini-batch operator calculus, the canonical i.i.d.
mini-batch product probability space and natural filtration, conditional expectation pull-out and
Hilbert-space martingale-difference orthogonality, and the stochastic critical condition,
`PolyakSEG` / `DecPolyakSEG` iterations, and key step-size properties for arXiv:2609.26581.

## Main declarations

- **Finite-sum and mini-batch operators**: `finiteSumOp`, `miniBatchOp`,
  `miniBatchModulus`, `isMonotoneOperator_finiteSumOp`,
  `isMonotoneOperator_miniBatchOp`, `isStronglyMonotoneOperator_finiteSumOp`,
  `isStronglyMonotoneOperator_finiteSumOp_avg`,
  `isStronglyMonotoneOperator_miniBatchOp`,
  `isStronglyMonotoneOperator_miniBatchOp_of_uniform`,
  `norm_miniBatchOp_sub_le`, `lipschitzWith_finiteSumOp`,
  `lipschitzWith_miniBatchOp`, `norm_miniBatchOp_le_sup'`,
  `norm_miniBatchOp_sq_le_sup'`, `finiteSumOp_eq_zero_of_forall`,
  `miniBatchOp_eq_zero_of_forall`, `continuous_miniBatchOp`,
  `continuous_finiteSumOp`.
- **Canonical i.i.d. mini-batch space and natural filtration**: `miniBatchLaw`,
  `MiniBatchPath`, `miniBatchMeasure`, `miniBatchFiltration`,
  `measurable_eval_miniBatchFiltration_succ`, `map_eval_miniBatchMeasure`,
  `indep_eval_miniBatchFiltration`, `integral_miniBatchOp_miniBatchLaw`.
- **Conditional expectation and martingale-difference orthogonality**:
  `condExp_comp_indep_finite`, `integral_inner_eq_zero_of_condExp_zero`,
  `integral_norm_sum_sq_eq_sum`, `integral_norm_le_sqrt_integral_norm_sq`.
- **Stochastic critical condition, `PolyakSEG`, `DecPolyakSEG`, and key properties**:
  `SatisfiesCriticalCond`, `polyakSEGStepSize`, `polyakSEGStep`,
  `polyakSEGIter`, `decPolyakSEGIter`, `decPolyakSEGAlpha`,
  `antitone_decPolyakSEGAlpha`, `decPolyakSEGAlpha_le_polyakSEGStepSize`,
  `decPolyakSEGAlpha_mul_norm_sq_le_inner`, `stronglyMeasurable_polyakSEGIter`,
  `stronglyMeasurable_decPolyakSEGIter`, `stronglyMeasurable_decPolyakSEGAlpha`,
  `norm_extrap_bounds_of_criticalCond`, `inner_extrap_ge_half_of_criticalCond`,
  `inner_extrap_ge_max_of_criticalCond`, `polyakSEGStepSize_ge_of_criticalCond`,
  `polyakSEGStepSize_bounds_of_criticalCond`,
  `decPolyakSEGAlpha_bounds_of_criticalCond`, `polyakSEG_key_properties_ae`,
  `decPolyakSEG_key_properties_ae`.

## Source correspondence

Anchored to `arxiv_final.tex`:

- Section 1 & Section 4 (finite-sum and mini-batch with-replacement sampling):
  `finiteSumOp`, `miniBatchOp`, `miniBatchLaw`,
  `miniBatchMeasure`, `miniBatchFiltration`,
  `indep_eval_miniBatchFiltration`, `integral_miniBatchOp_miniBatchLaw`.
- `\label{alg:PolyakSEG}`, and avoiding-division-by-zero convention:
  `polyakSEGStepSize`, `polyakSEGStep`, `polyakSEGIter`,
  `decPolyakSEGIter`, `decPolyakSEGAlpha`.
- `\label{def:critical-condition-stochastic}` / `\label{eqn:gamma-critical-condition-stochastic}`:
  `SatisfiesCriticalCond`.
- `\label{lemma:PolyakSEG-LS-key-properties}`: `norm_extrap_bounds_of_criticalCond`,
  `inner_extrap_ge_half_of_criticalCond`,
  `inner_extrap_ge_max_of_criticalCond`, `polyakSEGStepSize_ge_of_criticalCond`,
  `polyakSEGStepSize_bounds_of_criticalCond`,
  `decPolyakSEGAlpha_bounds_of_criticalCond`, `polyakSEG_key_properties_ae`,
  `decPolyakSEG_key_properties_ae`.
- `\label{eq:DecPolyakSEG-martingale-sum}`, `\label{eq:DecPolyakSEG-centered-cross-term}`
  (martingale-difference orthogonality and $L^1$–$L^2$ inequality):
  `condExp_comp_indep_finite`, `integral_inner_eq_zero_of_condExp_zero`,
  `integral_norm_sum_sq_eq_sum`, `integral_norm_le_sqrt_integral_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2609_26581

/-! ### 1. Finite-Sum and Mini-Batch Operators -/

section FiniteSumOperators

section ModuleOperators

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The finite-sum operator $F(x) = \frac{1}{n} \sum_{i=1}^n F_i(x)$ associated with `n`
component operators `F : Fin n → E → E`. -/
noncomputable def finiteSumOp {n : ℕ} (F : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, F i x

theorem finiteSumOp_def {n : ℕ} (F : Fin n → E → E) (x : E) :
    finiteSumOp F x = (n : ℝ)⁻¹ • ∑ i : Fin n, F i x := rfl

@[simp, grind =]
theorem finiteSumOp_apply {n : ℕ} (F : Fin n → E → E) (x : E) :
    finiteSumOp F x = (n : ℝ)⁻¹ • ∑ i : Fin n, F i x := rfl

/-- The with-replacement mini-batch operator
$F_{\mathcal{S}}(x) = \frac{1}{B} \sum_{b=1}^B F_{\mathcal{S}_b}(x)$ for `S : Fin B → Fin n`. -/
noncomputable def miniBatchOp {n B : ℕ} (F : Fin n → E → E) (S : Fin B → Fin n) (x : E) : E :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, F (S b) x

theorem miniBatchOp_def {n B : ℕ} (F : Fin n → E → E) (S : Fin B → Fin n) (x : E) :
    miniBatchOp F S x = (B : ℝ)⁻¹ • ∑ b : Fin B, F (S b) x := rfl

@[simp, grind =]
theorem miniBatchOp_apply {n B : ℕ} (F : Fin n → E → E) (S : Fin B → Fin n) (x : E) :
    miniBatchOp F S x = (B : ℝ)⁻¹ • ∑ b : Fin B, F (S b) x := rfl

/-- The full-batch specialization `miniBatchOp F id = finiteSumOp F`. -/
theorem miniBatchOp_id {n : ℕ} (F : Fin n → E → E) :
    miniBatchOp F (id : Fin n → Fin n) = finiteSumOp F := rfl

/-- If every component operator vanishes at `x`, then `finiteSumOp F x = 0`. -/
theorem finiteSumOp_eq_zero_of_forall {n : ℕ} {F : Fin n → E → E} {x : E} (h : ∀ i, F i x = 0) :
    finiteSumOp F x = 0 := by simp [finiteSumOp, h]

/-- If every component operator vanishes at `x`, then `miniBatchOp F S x = 0`. -/
theorem miniBatchOp_eq_zero_of_forall {n B : ℕ} {F : Fin n → E → E} (S : Fin B → Fin n) {x : E}
    (h : ∀ i, F i x = 0) : miniBatchOp F S x = 0 := by simp [miniBatchOp, h]

end ModuleOperators

/-- The averaged strong-monotonicity modulus
$\mu_{\mathcal{S}} = \frac{1}{B} \sum_{b=1}^B \mu_{\mathcal{S}_b}$ of a mini-batch
`S : Fin B → Fin n` given component moduli `μ : Fin n → ℝ`. -/
noncomputable def miniBatchModulus {n B : ℕ} (μ : Fin n → ℝ) (S : Fin B → Fin n) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, μ (S b)

theorem miniBatchModulus_def {n B : ℕ} (μ : Fin n → ℝ) (S : Fin B → Fin n) :
    miniBatchModulus μ S = (B : ℝ)⁻¹ * ∑ b : Fin B, μ (S b) := rfl

@[simp, grind =]
theorem miniBatchModulus_apply {n B : ℕ} (μ : Fin n → ℝ) (S : Fin B → Fin n) :
    miniBatchModulus μ S = (B : ℝ)⁻¹ * ∑ b : Fin B, μ (S b) := rfl

section InnerProductOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A mini-batch average of monotone operators is monotone. -/
theorem isMonotoneOperator_miniBatchOp {n B : ℕ} {F : Fin n → E → E}
    (S : Fin B → Fin n) (hF : ∀ i, IsMonotoneOperator (F i)) :
    IsMonotoneOperator (miniBatchOp F S) := by
  intro x y
  have hsub : miniBatchOp F S x - miniBatchOp F S y =
      (B : ℝ)⁻¹ • ∑ b : Fin B, (F (S b) x - F (S b) y) := by
    simp only [miniBatchOp, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, real_inner_smul_left, sum_inner]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (Finset.sum_nonneg fun b _ ↦ hF (S b) x y)

/-- A finite-sum average of monotone operators is monotone. -/
theorem isMonotoneOperator_finiteSumOp {n : ℕ} {F : Fin n → E → E}
    (hF : ∀ i, IsMonotoneOperator (F i)) : IsMonotoneOperator (finiteSumOp F) :=
  isMonotoneOperator_miniBatchOp (id : Fin n → Fin n) hF

/-- If each component `F i` is `μ i`-strongly monotone, then `miniBatchOp F S` is
`miniBatchModulus μ S`-strongly monotone. -/
theorem isStronglyMonotoneOperator_miniBatchOp {n B : ℕ} {F : Fin n → E → E}
    {μ : Fin n → ℝ} (S : Fin B → Fin n) (hF : ∀ i, IsStronglyMonotoneOperator (μ i) (F i)) :
    IsStronglyMonotoneOperator (miniBatchModulus μ S) (miniBatchOp F S) := by
  intro x y
  have hsub : miniBatchOp F S x - miniBatchOp F S y =
      (B : ℝ)⁻¹ • ∑ b : Fin B, (F (S b) x - F (S b) y) := by
    simp only [miniBatchOp, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, real_inner_smul_left, sum_inner, miniBatchModulus, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hF (S b) x y)
    (inv_nonneg.mpr (Nat.cast_nonneg B))

/-- If each component `F i` is uniformly `μ`-strongly monotone and `B ≠ 0`, then
`miniBatchOp F S` is `μ`-strongly monotone. -/
theorem isStronglyMonotoneOperator_miniBatchOp_of_uniform {n B : ℕ} [NeZero B]
    {F : Fin n → E → E} {μ : ℝ} (S : Fin B → Fin n)
    (hF : ∀ i, IsStronglyMonotoneOperator μ (F i)) :
    IsStronglyMonotoneOperator μ (miniBatchOp F S) := by
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hmod : miniBatchModulus (fun _ : Fin n ↦ μ) S = μ := by
    simp [miniBatchModulus, inv_mul_cancel_left₀ hB]
  exact hmod ▸ isStronglyMonotoneOperator_miniBatchOp (μ := fun _ ↦ μ) S hF

/-- If each component `F i` is `μ i`-strongly monotone, then `finiteSumOp F` is
`((n : ℝ)⁻¹ * ∑ i, μ i)`-strongly monotone. -/
theorem isStronglyMonotoneOperator_finiteSumOp_avg {n : ℕ} {F : Fin n → E → E}
    {μ : Fin n → ℝ} (hF : ∀ i, IsStronglyMonotoneOperator (μ i) (F i)) :
    IsStronglyMonotoneOperator ((n : ℝ)⁻¹ * ∑ i : Fin n, μ i) (finiteSumOp F) :=
  isStronglyMonotoneOperator_miniBatchOp (id : Fin n → Fin n) hF

/-- If each component `F i` is uniformly `μ`-strongly monotone and `n ≠ 0`, then `finiteSumOp F`
is `μ`-strongly monotone. -/
theorem isStronglyMonotoneOperator_finiteSumOp {n : ℕ} [NeZero n]
    {F : Fin n → E → E} {μ : ℝ} (hF : ∀ i, IsStronglyMonotoneOperator μ (F i)) :
    IsStronglyMonotoneOperator μ (finiteSumOp F) :=
  isStronglyMonotoneOperator_miniBatchOp_of_uniform (id : Fin n → Fin n) hF

end InnerProductOperators

section NormedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lipschitz difference bound for `miniBatchOp F S` when every component `F i` is
`L`-Lipschitz. -/
theorem norm_miniBatchOp_sub_le {n B : ℕ} [NeZero B] {F : Fin n → E → E} {L : ℝ}
    (S : Fin B → Fin n) (hL : ∀ i x y, ‖F i x - F i y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖miniBatchOp F S x - miniBatchOp F S y‖ ≤ L * ‖x - y‖ := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  have hsub : miniBatchOp F S x - miniBatchOp F S y =
      (B : ℝ)⁻¹ • ∑ b : Fin B, (F (S b) x - F (S b) y) := by
    simp only [miniBatchOp, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
  calc
    (B : ℝ)⁻¹ * ‖∑ b : Fin B, (F (S b) x - F (S b) y)‖
      ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖F (S b) x - F (S b) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hBpos.le)
    _ ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hL (S b) x y)
          (inv_nonneg.mpr hBpos.le)
    _ = L * ‖x - y‖ := by simp [inv_mul_cancel_left₀ hBpos.ne']

/-- A mini-batch average of `L`-Lipschitz operators is `L`-Lipschitz. -/
theorem lipschitzWith_miniBatchOp {n B : ℕ} [NeZero B] {F : Fin n → E → E} {L : ℝ≥0}
    (S : Fin B → Fin n) (hF : ∀ i, LipschitzWith L (F i)) :
    LipschitzWith L (miniBatchOp F S) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm] using norm_miniBatchOp_sub_le S
      (fun i u v ↦ by simpa only [dist_eq_norm] using (hF i).dist_le_mul u v) x y

/-- A finite-sum average of `L`-Lipschitz operators is `L`-Lipschitz. -/
theorem lipschitzWith_finiteSumOp {n : ℕ} [NeZero n] {F : Fin n → E → E} {L : ℝ≥0}
    (hF : ∀ i, LipschitzWith L (F i)) : LipschitzWith L (finiteSumOp F) :=
  lipschitzWith_miniBatchOp (id : Fin n → Fin n) hF

/-- Pointwise norm bound on a mini-batch operator by the maximum component norm. -/
theorem norm_miniBatchOp_le_sup' {n B : ℕ} [NeZero n] [NeZero B]
    (F : Fin n → E → E) (S : Fin B → Fin n) (x : E) :
    ‖miniBatchOp F S x‖ ≤
      (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i x‖) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  rw [miniBatchOp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
  calc
    (B : ℝ)⁻¹ * ‖∑ b : Fin B, F (S b) x‖
      ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖F (S b) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hBpos.le)
    _ ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B,
          (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i x‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
          Finset.le_sup' (f := fun i : Fin n ↦ ‖F i x‖) (Finset.mem_univ (S b)))
          (inv_nonneg.mpr hBpos.le)
    _ = (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i x‖) := by
        simp [inv_mul_cancel_left₀ hBpos.ne']

/-- Pointwise squared-norm bound on a mini-batch operator by the maximum squared component norm. -/
theorem norm_miniBatchOp_sq_le_sup' {n B : ℕ} [NeZero n] [NeZero B]
    (F : Fin n → E → E) (S : Fin B → Fin n) (x : E) :
    ‖miniBatchOp F S x‖ ^ 2 ≤
      (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i x‖ ^ 2) := by
  have hsq : ‖miniBatchOp F S x‖ ^ 2 ≤
      ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_miniBatchOp_le_sup' F S x) 2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖F i x‖)
  exact hsq.trans (hi₀ ▸ Finset.le_sup' (f := fun i : Fin n ↦ ‖F i x‖ ^ 2) (Finset.mem_univ i₀))

/-- Continuity of `miniBatchOp F S` when every component operator `F i` is continuous. -/
theorem continuous_miniBatchOp {n B : ℕ} {F : Fin n → E → E} (S : Fin B → Fin n)
    (hF : ∀ i, Continuous (F i)) : Continuous (miniBatchOp F S) := by
  unfold miniBatchOp
  exact continuous_const.smul (continuous_finsetSum _ fun b _ ↦ hF (S b))

/-- Continuity of `finiteSumOp F` when every component operator `F i` is continuous. -/
theorem continuous_finiteSumOp {n : ℕ} {F : Fin n → E → E} (hF : ∀ i, Continuous (F i)) :
    Continuous (finiteSumOp F) :=
  continuous_miniBatchOp (id : Fin n → Fin n) hF

end NormedOperators

end FiniteSumOperators

/-! ### 2. Canonical I.I.D. Mini-Batch Product Space and Natural Filtration -/

section MiniBatchSpace

/-- The uniform probability measure on with-replacement mini-batches `Fin B → Fin n`. -/
noncomputable def miniBatchLaw (n B : ℕ) : Measure (Fin B → Fin n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin B → Fin n))

theorem miniBatchLaw_def (n B : ℕ) :
    miniBatchLaw n B = Measure.uniformOfFinset (Finset.univ : Finset (Fin B → Fin n)) := rfl

/-- `miniBatchLaw n B` is a probability measure. -/
instance instIsProbabilityMeasureMiniBatchLaw (n B : ℕ) [NeZero n] :
    IsProbabilityMeasure (miniBatchLaw n B) := by
  refine ⟨?_⟩
  rw [miniBatchLaw, Measure.uniformOfFinset_apply]
  have hcard : (Finset.univ : Finset (Fin B → Fin n)).card ≠ 0 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_ne_zero B (NeZero.ne n)
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)

@[simp]
theorem miniBatchLaw_singleton (n B : ℕ) (s : Fin B → Fin n) :
    miniBatchLaw n B {s} = ((Fintype.card (Fin B → Fin n) : ℝ≥0∞))⁻¹ := by
  rw [miniBatchLaw, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ s),
    Finset.card_univ]

@[simp]
theorem miniBatchLaw_real_singleton (n B : ℕ) (s : Fin B → Fin n) :
    (miniBatchLaw n B).real {s} = ((n ^ B : ℕ) : ℝ)⁻¹ := by
  rw [measureReal_def, miniBatchLaw_singleton, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The sample-path space `ℕ → (Fin B → Fin n)` of infinite i.i.d. mini-batch sequences. -/
abbrev MiniBatchPath (n B : ℕ) := ℕ → (Fin B → Fin n)

/-- The canonical infinite product probability measure of i.i.d. uniform mini-batches. -/
noncomputable def miniBatchMeasure (n B : ℕ) :
    Measure (MiniBatchPath n B) :=
  Measure.infinitePi (fun _ : ℕ ↦ miniBatchLaw n B)

theorem miniBatchMeasure_def (n B : ℕ) :
    miniBatchMeasure n B = Measure.infinitePi (fun _ : ℕ ↦ miniBatchLaw n B) := rfl

/-- `miniBatchMeasure n B` is a probability measure. -/
instance instIsProbabilityMeasureMiniBatchMeasure (n B : ℕ) [NeZero n] :
    IsProbabilityMeasure (miniBatchMeasure n B) := by
  unfold miniBatchMeasure; infer_instance

/-- The natural pre-step filtration on `MiniBatchPath n B`: `miniBatchFiltration n B k` is the
$\sigma$-algebra generated by the first `k` mini-batch draws `ω 0, ..., ω (k - 1)`. -/
def miniBatchFiltration (n B : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace
    (MiniBatchPath n B)) where
  seq k := ⨆ j : {j : ℕ // j < k},
    MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω j.1) inferInstance
  mono' _ _ hle := iSup_le fun j ↦ le_iSup_of_le ⟨j.1, lt_of_lt_of_le j.2 hle⟩ le_rfl
  le' _ := iSup_le fun j ↦ (measurable_pi_apply j.1).comap_le

theorem miniBatchFiltration_def (n B k : ℕ) :
    miniBatchFiltration n B k = ⨆ j : {j : ℕ // j < k},
      MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω j.1) inferInstance := rfl

@[simp]
theorem miniBatchFiltration_zero (n B : ℕ) : miniBatchFiltration n B 0 = ⊥ := by
  rw [miniBatchFiltration_def]
  have : IsEmpty {j : ℕ // j < 0} := ⟨fun j ↦ Nat.not_lt_zero j.1 j.2⟩
  exact iSup_of_empty _

/-- The `k`-th mini-batch draw `ω ↦ ω k` is measurable with respect to
`miniBatchFiltration n B (k + 1)`. -/
theorem measurable_eval_miniBatchFiltration_succ (n B k : ℕ) :
    Measurable[miniBatchFiltration n B (k + 1)] (fun ω : MiniBatchPath n B ↦ ω k) := by
  rw [measurable_iff_comap_le, miniBatchFiltration_def]
  exact le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl

/-- Under `miniBatchMeasure n B`, the `k`-th coordinate `ω ↦ ω k` has law `miniBatchLaw n B`. -/
theorem map_eval_miniBatchMeasure (n B : ℕ) [NeZero n] (k : ℕ) :
    (miniBatchMeasure n B).map (fun ω : MiniBatchPath n B ↦ ω k) = miniBatchLaw n B :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ miniBatchLaw n B) k

/-- Under `miniBatchMeasure n B`, the `k`-th mini-batch draw `ω ↦ ω k` is independent of the
pre-step $\sigma$-algebra `miniBatchFiltration n B k`. -/
theorem indep_eval_miniBatchFiltration (n B : ℕ) [NeZero n] (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω k) inferInstance)
      (miniBatchFiltration n B k) (miniBatchMeasure n B) := by
  have hind : iIndepFun (fun j (ω : MiniBatchPath n B) ↦ ω j) (miniBatchMeasure n B) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (s : Fin B → Fin n) ↦ s) (fun _ ↦ measurable_id)
  have hsup : Indep
      (⨆ j ∈ ({k} : Set ℕ),
        MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω j) inferInstance)
      (⨆ j ∈ ({j : ℕ | j < k} : Set ℕ),
        MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω j) inferInstance)
      (miniBatchMeasure n B) :=
    indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le) hind
      (Set.disjoint_singleton_left.mpr (lt_irrefl k))
  rw [_root_.iSup_singleton] at hsup
  have hfilt : (⨆ j ∈ ({j : ℕ | j < k} : Set ℕ),
      MeasurableSpace.comap (fun ω : MiniBatchPath n B ↦ ω j) inferInstance) =
      miniBatchFiltration n B k := by rw [miniBatchFiltration_def, iSup_subtype]; rfl
  rwa [hfilt] at hsup

/-- Unbiasedness of the uniform with-replacement mini-batch operator:
`∫ s, miniBatchOp F s x ∂(miniBatchLaw n B) = finiteSumOp F x`. -/
theorem integral_miniBatchOp_miniBatchLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n B : ℕ} [NeZero n] [NeZero B] (F : Fin n → E → E) (x : E) :
    ∫ s, miniBatchOp F s x ∂(miniBatchLaw n B) = finiteSumOp F x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  rw [integral_fintype (Integrable.of_finite)]
  simp_rw [miniBatchLaw_real_singleton, miniBatchOp_apply, smul_smul, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ b : Fin B, ∑ s : Fin B → Fin n, F (s b) x =
      (n ^ (B - 1) : ℕ) • ∑ i : Fin n, F i x := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin B → Fin n ↦ s b)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfiber : ∀ i : Fin n,
        ∑ s ∈ Finset.univ.filter (fun s : Fin B → Fin n ↦ s b = i), F (s b) x =
          (n ^ (B - 1) : ℕ) • F i x := by
      intro i
      rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const]
      congr 1
      have hsub : (Finset.univ.filter (fun s : Fin B → Fin n ↦ s b = i)).card =
          Fintype.card {s : Fin B → Fin n // s b = i} :=
        (Fintype.card_of_subtype (p := fun s : Fin B → Fin n ↦ s b = i)
          (Finset.univ.filter (fun s : Fin B → Fin n ↦ s b = i)) (fun _ ↦ by simp)).symm
      have hcard_eq : (Finset.univ.filter (fun s : Fin B → Fin n ↦ s b = i)).card =
          Fintype.card ({c : Fin B // c ≠ b} → Fin n) :=
        hsub.trans (Fintype.card_congr
          { toFun := fun s c ↦ s.1 c.1
            invFun := fun g ↦ ⟨fun c ↦ if h : c = b then i else g ⟨c, h⟩, by simp⟩
            left_inv := fun s ↦ by
              ext c; by_cases hc : c = b
              · subst hc; simp [s.2]
              · simp [hc]
            right_inv := fun g ↦ by ext c; simp [c.2] })
      have hcompl : Fintype.card {c : Fin B // c ≠ b} = B - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        exact congrArg (B - ·) (Fintype.card_unique (α := {c : Fin B // c = b}))
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, hcompl]
    simp_rw [hfiber, ← Finset.smul_sum]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, finiteSumOp_apply]
  congr 1
  have hpow_split : (n ^ B : ℝ) = (n : ℝ) * (n : ℝ) ^ (B - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne B))]
  push_cast; rw [hpow_split]; field_simp [hn, hB]

end MiniBatchSpace

/-! ### 3. Conditional Expectation Pull-Out and Martingale-Difference Orthogonality -/

section MartingaleOrthogonality

/-- **Conditional expectation pull-out for an independent discrete sample**: on a probability
space `(Ω, m₀, P)` with `m ≤ m₀`, if `S : Ω → ι` takes values in a finite discrete measurable
space and is independent of `m`, and each `g s ∘ X` is integrable and strongly `m`-measurable,
then `P[fun ω ↦ g (S ω) (X ω) | m] =ᵐ[P] fun ω ↦ ∫ s, g s (X ω) ∂(P.map S)`. -/
theorem condExp_comp_indep_finite {Ω ι E V : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {S : Ω → ι} (hS : Measurable S)
    (hIndep : Indep (MeasurableSpace.comap S inferInstance) m P)
    {g : ι → E → V} {X : Ω → E}
    (hgX_meas : ∀ s, StronglyMeasurable[m] (fun ω ↦ g s (X ω)))
    (hgX_int : ∀ s, Integrable (fun ω ↦ g s (X ω)) P) :
    P[fun ω ↦ g (S ω) (X ω) | m] =ᵐ[P] fun ω ↦ ∫ s, g s (X ω) ∂(P.map S) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let ind (s : ι) : Ω → ℝ := (S ⁻¹' ({s} : Set ι)).indicator (fun _ ↦ (1 : ℝ))
  have hdecomp : (fun ω ↦ g (S ω) (X ω)) = ∑ s : ι, fun ω ↦ ind s ω • g s (X ω) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (S ω)]
    · simp [ind]
    · intro s _ hs
      simp [ind, Set.indicator_of_notMem (show ω ∉ S ⁻¹' ({s} : Set ι) by simp [Ne.symm hs])]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_int : ∀ s : ι, Integrable (fun ω ↦ ind s ω • g s (X ω)) P := fun s ↦ by
    have hEq : (fun ω ↦ ind s ω • g s (X ω)) =
        (S ⁻¹' ({s} : Set ι)).indicator (fun ω ↦ g s (X ω)) :=
      funext fun ω ↦ by by_cases hω : ω ∈ S ⁻¹' ({s} : Set ι) <;> simp [ind, hω]
    exact hEq ▸ (hgX_int s).indicator (hS (MeasurableSet.singleton s))
  have hterm_ce : ∀ s : ι,
      P[fun ω ↦ ind s ω • g s (X ω) | m] =ᵐ[P] fun ω ↦ (P.map S).real {s} • g s (X ω) := by
    intro s
    have h1_meas : StronglyMeasurable[MeasurableSpace.comap S inferInstance] (ind s) :=
      stronglyMeasurable_const.indicator ⟨{s}, MeasurableSet.singleton s, rfl⟩
    have hpull := condExp_smul_of_aestronglyMeasurable_right
      ((integrable_const (1 : ℝ)).indicator (hS (MeasurableSet.singleton s)))
      (hterm_int s) (hgX_meas s).aestronglyMeasurable
    have hce1 : P[ind s | m] =ᵐ[P] fun _ ↦ ∫ ω, ind s ω ∂P :=
      condExp_indep_eq hS.comap_le hm h1_meas hIndep
    have hint1 : ∫ ω, ind s ω ∂P = (P.map S).real {s} := by
      rw [integral_indicator_const _ (hS (MeasurableSet.singleton s)), smul_eq_mul, mul_one,
        measureReal_def, measureReal_def, Measure.map_apply hS (MeasurableSet.singleton s)]
    filter_upwards [hpull, hce1] with ω hω1 hω2
    have hω1' : P[fun ω ↦ ind s ω • g s (X ω) | m] ω = P[ind s | m] ω • g s (X ω) := hω1
    rw [hω1', hω2, hint1]
  have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset ι)) (fun s _ ↦ hterm_int s) m
  have hsum_rhs : (∑ s : ι, P[fun ω ↦ ind s ω • g s (X ω) | m]) =ᵐ[P]
      fun ω ↦ ∑ s : ι, (P.map S).real {s} • g s (X ω) := by
    filter_upwards [ae_all_iff.mpr hterm_ce] with ω hω; simp [Finset.sum_apply, hω]
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  rw [hdecomp]
  exact (hsum_ce.trans hsum_rhs).trans
    (EventuallyEq.of_eq (funext fun ω ↦ (integral_fintype (Integrable.of_finite)).symm))

/-- **Hilbert-space conditional orthogonality**: if `Y, Z ∈ L²(P; E)`, `Y` is strongly
`m`-measurable, and `P[Z | m] =ᵐ[P] 0`, then `∫ ω, ⟪Y ω, Z ω⟫_ℝ ∂P = 0`. -/
theorem integral_inner_eq_zero_of_condExp_zero {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y Z : Ω → E} (hY_meas : StronglyMeasurable[m] Y)
    (hY_L2 : MemLp Y 2 P) (hZ_L2 : MemLp Z 2 P) (hZ_ce : P[Z | m] =ᵐ[P] 0) :
    ∫ ω, ⟪Y ω, Z ω⟫_ℝ ∂P = 0 := by
  have h1 := ProbabilityTheory.integral_condExp_inner_eq hm hZ_L2 hY_L2 hY_meas.aestronglyMeasurable
  have h2 : ∫ ω, ⟪P[Z | m] ω, Y ω⟫_ℝ ∂P = 0 := by
    have hzero : (fun ω ↦ ⟪P[Z | m] ω, Y ω⟫_ℝ) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hZ_ce.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hzero, integral_zero]
  rw [show (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) = fun ω ↦ ⟪Z ω, Y ω⟫_ℝ from
    funext fun ω ↦ real_inner_comm (Z ω) (Y ω), ← h1, h2]

/-- **Hilbert-space martingale-difference Pythagorean identity**: for a square-integrable adapted
martingale-difference sequence `Z 0, ..., Z K`, the expected squared norm of the sum equals the
sum of the expected squared norms. -/
theorem integral_norm_sum_sq_eq_sum {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ℱ : Filtration ℕ m₀) (Z : ℕ → Ω → E) (K : ℕ)
    (hZ_meas : ∀ k ≤ K, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hZ_L2 : ∀ k ≤ K, MemLp (Z k) 2 P)
    (hZ_ce : ∀ k ≤ K, P[Z k | ℱ k] =ᵐ[P] 0) :
    ∫ ω, ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 ∂P =
      ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖Z k ω‖ ^ 2 ∂P := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hEq : (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Z k ω) = ∑ k ∈ Finset.range (K + 1), Z k :=
        funext fun ω ↦ by simp [Finset.sum_apply]
      have hS_meas : StronglyMeasurable[ℱ (K + 1)]
          (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Z k ω) := by
        rw [hEq]
        refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (hZ_meas k (Nat.le_succ_of_le hkK)).mono (ℱ.mono (Nat.succ_le_succ hkK))
      have hS_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Z k ω) 2 P :=
        hEq ▸ memLp_finsetSum' _ fun k hk ↦
          hZ_L2 k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      have hZK_L2 := hZ_L2 (K + 1) le_rfl
      have hS_sq_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hS_L2.aestronglyMeasurable).mp hS_L2
      have hZK_sq_int : Integrable (fun ω ↦ ‖Z (K + 1) ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hZK_L2.aestronglyMeasurable).mp hZK_L2
      have hcross_int :
          Integrable (fun ω ↦ 2 * ⟪∑ k ∈ Finset.range (K + 1), Z k ω, Z (K + 1) ω⟫_ℝ) P :=
        (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_L2 hZK_L2)).const_mul 2
      have hcross_zero : ∫ ω, ⟪∑ k ∈ Finset.range (K + 1), Z k ω, Z (K + 1) ω⟫_ℝ ∂P = 0 :=
        integral_inner_eq_zero_of_condExp_zero (ℱ.le (K + 1)) hS_meas hS_L2 hZK_L2
          (hZ_ce (K + 1) le_rfl)
      have hexpand : (fun ω ↦ ‖∑ k ∈ Finset.range (K + 2), Z k ω‖ ^ 2) =
          fun ω ↦ (‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 +
            2 * ⟪∑ k ∈ Finset.range (K + 1), Z k ω, Z (K + 1) ω⟫_ℝ) + ‖Z (K + 1) ω‖ ^ 2 :=
        funext fun ω ↦ by rw [Finset.sum_range_succ, norm_add_sq_real]
      have hsum_add : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range (K + 1), Z k ω‖ ^ 2 +
          2 * ⟪∑ k ∈ Finset.range (K + 1), Z k ω, Z (K + 1) ω⟫_ℝ) P := hS_sq_int.add hcross_int
      rw [hexpand, integral_add hsum_add hZK_sq_int, integral_add hS_sq_int hcross_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero, Finset.sum_range_succ]
      exact congrArg (· + ∫ ω, ‖Z (K + 1) ω‖ ^ 2 ∂P)
        (ih (fun k hk ↦ hZ_meas k (Nat.le_succ_of_le hk))
          (fun k hk ↦ hZ_L2 k (Nat.le_succ_of_le hk))
          (fun k hk ↦ hZ_ce k (Nat.le_succ_of_le hk)))

/-- **$L^1$–$L^2$ Jensen / Cauchy–Schwarz norm inequality** on a probability space:
`∫ ω, ‖X ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)` for every `X ∈ L²(P; E)`. -/
theorem integral_norm_le_sqrt_integral_norm_sq {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {X : Ω → E} (hX : MemLp X 2 P) :
    ∫ ω, ‖X ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ ‖X ω‖) P := (hX.integrable one_le_two).norm
  have h2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  refine (Real.le_sqrt (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mpr ?_
  set μ := ∫ ω, ‖X ω‖ ∂P
  have hvar : 0 ≤ ∫ ω, (‖X ω‖ - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - (2 * μ) * ‖X ω‖) P :=
    h2.sub (h1.const_mul (2 * μ))
  have hexp : (fun ω ↦ (‖X ω‖ - μ) ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 - (2 * μ) * ‖X ω‖) + μ ^ 2 :=
    funext fun ω ↦ by ring
  have hcalc : ∫ ω, (‖X ω‖ - μ) ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - (2 * μ) * μ + μ ^ 2 := by
    rw [hexp, integral_add hsub_int (integrable_const (μ ^ 2)),
      integral_sub h2 (h1.const_mul (2 * μ)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; rfl
  linarith

end MartingaleOrthogonality

/-! ### 4. Stochastic Critical Condition, `PolyakSEG`, `DecPolyakSEG`, and Key Properties -/

section PolyakSEGDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The stochastic critical condition at point `x` with extrapolation step-size `γ`,
tolerance `A`, and sample operator `G`: `‖G (x - γ • G x) - G x‖ ≤ A * ‖G x‖`. -/
def SatisfiesCriticalCond (G : E → E) (A γ : ℝ) (x : E) : Prop :=
  ‖G (x - γ • G x) - G x‖ ≤ A * ‖G x‖

theorem satisfiesCriticalCond_def (G : E → E) (A γ : ℝ) (x : E) :
    SatisfiesCriticalCond G A γ x = (‖G (x - γ • G x) - G x‖ ≤ A * ‖G x‖) := rfl

@[simp, grind =]
theorem satisfiesCriticalCond_iff {G : E → E} {A γ : ℝ} {x : E} :
    SatisfiesCriticalCond G A γ x ↔ ‖G (x - γ • G x) - G x‖ ≤ A * ‖G x‖ := Iff.rfl

/-- The Polyak-type stochastic extragradient update step-size with division-by-zero safeguard:
if `G (x - γ • G x) = 0`, return `γ`; otherwise return
`⟪G (x - γ • G x), x - (x - γ • G x)⟫_ℝ / ‖G (x - γ • G x)‖ ^ 2`. -/
noncomputable def polyakSEGStepSize (G : E → E) (γ : ℝ) (x : E) : ℝ :=
  have := Classical.propDecidable (G (x - γ • G x) = 0)
  if G (x - γ • G x) = 0 then γ
  else ⟪G (x - γ • G x), x - (x - γ • G x)⟫_ℝ / ‖G (x - γ • G x)‖ ^ 2

theorem polyakSEGStepSize_def (G : E → E) (γ : ℝ) (x : E) :
    polyakSEGStepSize G γ x =
      have := Classical.propDecidable (G (x - γ • G x) = 0)
      if G (x - γ • G x) = 0 then γ
      else ⟪G (x - γ • G x), x - (x - γ • G x)⟫_ℝ / ‖G (x - γ • G x)‖ ^ 2 := rfl

@[simp]
theorem polyakSEGStepSize_of_eq_zero {G : E → E} {γ : ℝ} {x : E} (h : G (x - γ • G x) = 0) :
    polyakSEGStepSize G γ x = γ := by simp [polyakSEGStepSize, h]

/-- Nonzero branch of `polyakSEGStepSize`, simplified via
`x - (x - γ • G x) = γ • G x`. -/
theorem polyakSEGStepSize_of_ne_zero {G : E → E} {γ : ℝ} {x : E} (h : G (x - γ • G x) ≠ 0) :
    polyakSEGStepSize G γ x = γ * ⟪G (x - γ • G x), G x⟫_ℝ / ‖G (x - γ • G x)‖ ^ 2 := by
  simp [polyakSEGStepSize, h, sub_sub_cancel, real_inner_smul_right]

/-- Fundamental identity `polyakSEGStepSize G γ x * ‖G (x - γ • G x)‖ ^ 2 =
⟪G (x - γ • G x), x - (x - γ • G x)⟫_ℝ`, holding unconditionally even when `G (x - γ • G x) = 0`. -/
theorem polyakSEGStepSize_mul_norm_sq (G : E → E) (γ : ℝ) (x : E) :
    polyakSEGStepSize G γ x * ‖G (x - γ • G x)‖ ^ 2 =
      ⟪G (x - γ • G x), x - (x - γ • G x)⟫_ℝ := by
  by_cases h : G (x - γ • G x) = 0
  · simp [polyakSEGStepSize, h]
  · simp [polyakSEGStepSize, h, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]

/-- Single `PolyakSEG` update step `x - polyakSEGStepSize G γ x • G (x - γ • G x)`. -/
noncomputable def polyakSEGStep (G : E → E) (γ : ℝ) (x : E) : E :=
  x - polyakSEGStepSize G γ x • G (x - γ • G x)

theorem polyakSEGStep_def (G : E → E) (γ : ℝ) (x : E) :
    polyakSEGStep G γ x = x - polyakSEGStepSize G γ x • G (x - γ • G x) := rfl

@[simp, grind =]
theorem polyakSEGStep_apply (G : E → E) (γ : ℝ) (x : E) :
    polyakSEGStep G γ x = x - polyakSEGStepSize G γ x • G (x - γ • G x) := rfl

/-- `PolyakSEG` iterate sequence for step operators `G : ℕ → E → E` and extrapolation step-sizes
`γ : ℕ → ℝ`, starting from `x₀`. -/
noncomputable def polyakSEGIter (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => polyakSEGStep (G k) (γ k) (polyakSEGIter G γ x₀ k)

@[simp, grind =]
theorem polyakSEGIter_zero (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    polyakSEGIter G γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem polyakSEGIter_succ (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    polyakSEGIter G γ x₀ (k + 1) = polyakSEGStep (G k) (γ k) (polyakSEGIter G γ x₀ k) := rfl

/-- Joint state `(x_k, α_k)` of `DecPolyakSEG`, defined by recursion via pairing. -/
noncomputable def decPolyakSEGState (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E × ℝ
  | 0 => (x₀, polyakSEGStepSize (G 0) (γ 0) x₀)
  | k + 1 =>
      let st := decPolyakSEGState G γ x₀ k
      let xNext := st.1 - st.2 • G k (st.1 - γ k • G k st.1)
      (xNext, min (polyakSEGStepSize (G (k + 1)) (γ (k + 1)) xNext) st.2)

/-- `DecPolyakSEG` iterate sequence `x_k` starting from `x₀`. -/
noncomputable def decPolyakSEGIter (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (decPolyakSEGState G γ x₀ k).1

/-- `DecPolyakSEG` decreasing update step-size sequence `α_k`. -/
noncomputable def decPolyakSEGAlpha (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  (decPolyakSEGState G γ x₀ k).2

@[simp, grind =]
theorem decPolyakSEGIter_zero (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    decPolyakSEGIter G γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem decPolyakSEGAlpha_zero (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    decPolyakSEGAlpha G γ x₀ 0 = polyakSEGStepSize (G 0) (γ 0) x₀ := rfl

@[simp, grind =]
theorem decPolyakSEGIter_succ (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGIter G γ x₀ (k + 1) =
      decPolyakSEGIter G γ x₀ k -
        decPolyakSEGAlpha G γ x₀ k •
          G k (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k)) := rfl

@[simp, grind =]
theorem decPolyakSEGAlpha_succ (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGAlpha G γ x₀ (k + 1) =
      min (polyakSEGStepSize (G (k + 1)) (γ (k + 1)) (decPolyakSEGIter G γ x₀ (k + 1)))
        (decPolyakSEGAlpha G γ x₀ k) := rfl

/-- The `DecPolyakSEG` update step-size sequence `α_k` is antitone (nonincreasing). -/
theorem antitone_decPolyakSEGAlpha (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    Antitone (decPolyakSEGAlpha G γ x₀) :=
  antitone_nat_of_succ_le fun k ↦ by rw [decPolyakSEGAlpha_succ]; exact min_le_right _ _

/-- At every step `k`, `decPolyakSEGAlpha G γ x₀ k` is bounded above by the uncapped
Polyak step-size `polyakSEGStepSize (G k) (γ k) (decPolyakSEGIter G γ x₀ k)`. -/
theorem decPolyakSEGAlpha_le_polyakSEGStepSize (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGAlpha G γ x₀ k ≤
      polyakSEGStepSize (G k) (γ k) (decPolyakSEGIter G γ x₀ k) := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [decPolyakSEGAlpha_succ]; exact min_le_left _ _

/-- Fundamental quadratic bound for `DecPolyakSEG`:
`α_k * ‖G k x̂_k‖ ^ 2 ≤ ⟪G k x̂_k, x_k - x̂_k⟫_ℝ` where `x̂_k = x_k - γ k • G k x_k`. -/
theorem decPolyakSEGAlpha_mul_norm_sq_le_inner (G : ℕ → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    decPolyakSEGAlpha G γ x₀ k *
        ‖G k (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k))‖ ^ 2 ≤
      ⟪G k (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k)),
        decPolyakSEGIter G γ x₀ k -
          (decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k))⟫_ℝ := by
  rw [← polyakSEGStepSize_mul_norm_sq (G k) (γ k) (decPolyakSEGIter G γ x₀ k)]
  exact mul_le_mul_of_nonneg_right (decPolyakSEGAlpha_le_polyakSEGStepSize G γ x₀ k) (sq_nonneg _)

end PolyakSEGDefs

/-! ### 5. Measurability of `PolyakSEG` and `DecPolyakSEG` Iterates -/

section Measurability

private lemma stronglyMeasurable_eval_finite_continuous
    {Ω E ι : Type*} [NormedAddCommGroup E]
    {m : MeasurableSpace Ω} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : Ω → ι} (hS : Measurable[m] S) {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ g (S ω) (X ω)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hEq : (fun ω ↦ g (S ω) (X ω)) =
      ∑ s : ι, (S ⁻¹' ({s} : Set ι)).indicator (fun ω ↦ g s (X ω)) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (S ω)]
    · simp
    · intro s _ hs
      simp [Set.indicator_of_notMem (show ω ∉ S ⁻¹' ({s} : Set ι) by simp [Ne.symm hs])]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hEq]
  exact Finset.stronglyMeasurable_sum _ fun s _ ↦
    ((hg s).comp_stronglyMeasurable hX).indicator (hS (MeasurableSet.singleton s))

variable {Ω E ι : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

private lemma stronglyMeasurable_extrap_eval {m : MeasurableSpace Ω}
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : Ω → ι} (hS : Measurable[m] S) {γ : Ω → ℝ} (hγ : StronglyMeasurable[m] γ)
    {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ g (S ω) (X ω - γ ω • g (S ω) (X ω))) ∧
      StronglyMeasurable[m] (fun ω ↦ polyakSEGStepSize (g (S ω)) (γ ω) (X ω)) := by
  classical
  have hGX := stronglyMeasurable_eval_finite_continuous hg hS hX
  have hGhat := stronglyMeasurable_eval_finite_continuous hg hS (hX.sub (hγ.smul hGX))
  refine ⟨hGhat, ?_⟩
  have hset : MeasurableSet[m] {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} := by
    have hEq : {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} =
        (fun ω ↦ ‖g (S ω) (X ω - γ ω • g (S ω) (X ω))‖) ⁻¹' ({0} : Set ℝ) := by ext ω; simp
    exact hEq ▸ hGhat.norm.measurable (MeasurableSet.singleton 0)
  have hquot : StronglyMeasurable[m]
      (fun ω ↦ ⟪g (S ω) (X ω - γ ω • g (S ω) (X ω)), X ω - (X ω - γ ω • g (S ω) (X ω))⟫_ℝ /
        ‖g (S ω) (X ω - γ ω • g (S ω) (X ω))‖ ^ 2) :=
    (hGhat.inner (hX.sub (hX.sub (hγ.smul hGX)))).div (hGhat.norm.pow 2)
  have heq : (fun ω ↦ polyakSEGStepSize (g (S ω)) (γ ω) (X ω)) =
      fun ω ↦ if ω ∈ {ω | g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0} then γ ω
        else ⟪g (S ω) (X ω - γ ω • g (S ω) (X ω)), X ω - (X ω - γ ω • g (S ω) (X ω))⟫_ℝ /
          ‖g (S ω) (X ω - γ ω • g (S ω) (X ω))‖ ^ 2 :=
    funext fun ω ↦ by
      by_cases h0 : g (S ω) (X ω - γ ω • g (S ω) (X ω)) = 0 <;> simp [polyakSEGStepSize, h0]
  exact heq ▸ StronglyMeasurable.ite hset hγ hquot

/-- Strong `ℱ k`-measurability of the `k`-th `PolyakSEG` iterate when step operators come from a
finite family of continuous operators indexed by an `ℱ (k + 1)`-measurable sample sequence `S` and
extrapolation step-sizes `γ k` are `ℱ (k + 1)`-measurable. -/
theorem stronglyMeasurable_polyakSEGIter (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    {γ : ℕ → Ω → ℝ} (hγ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (γ k)) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ polyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
      have hX := ih.mono (ℱ.mono (Nat.le_succ k))
      obtain ⟨hGhat, hα⟩ := stronglyMeasurable_extrap_eval hg (hS k) (hγ k) hX
      exact hX.sub (hα.smul hGhat)

private lemma stronglyMeasurable_decPolyakSEG_pair (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    {γ : ℕ → Ω → ℝ} (hγ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (γ k)) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ k]
        (fun ω ↦ decPolyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k) ∧
      StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ decPolyakSEGAlpha (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k) := by
  induction k with
  | zero =>
      exact ⟨stronglyMeasurable_const,
        (stronglyMeasurable_extrap_eval hg (hS 0) (hγ 0)
          (stronglyMeasurable_const : StronglyMeasurable[ℱ 1] (fun _ : Ω ↦ x₀))).2⟩
  | succ k ih =>
      obtain ⟨hXk, hαk⟩ := ih
      have hXk1 := hXk.mono (ℱ.mono (Nat.le_succ k))
      have hXsucc : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ decPolyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ (k + 1)) :=
        hXk1.sub (hαk.smul (stronglyMeasurable_extrap_eval hg (hS k) (hγ k) hXk1).1)
      have hraw := (stronglyMeasurable_extrap_eval hg (hS (k + 1)) (hγ (k + 1))
        (hXsucc.mono (ℱ.mono (Nat.le_succ (k + 1))))).2
      exact ⟨hXsucc, continuous_min.comp_stronglyMeasurable
        (hraw.prodMk (hαk.mono (ℱ.mono (Nat.le_succ (k + 1)))))⟩

/-- Strong `ℱ k`-measurability of the `k`-th `DecPolyakSEG` iterate `x_k`. -/
theorem stronglyMeasurable_decPolyakSEGIter (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    {γ : ℕ → Ω → ℝ} (hγ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (γ k)) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ decPolyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k) :=
  (stronglyMeasurable_decPolyakSEG_pair ℱ hg hS hγ x₀ k).1

/-- Strong `ℱ (k + 1)`-measurability of the `k`-th `DecPolyakSEG` update step-size `α_k`. -/
theorem stronglyMeasurable_decPolyakSEGAlpha (ℱ : Filtration ℕ m₀)
    {g : ι → E → E} (hg : ∀ s, Continuous (g s))
    {S : ℕ → Ω → ι} (hS : ∀ k, Measurable[ℱ (k + 1)] (S k))
    {γ : ℕ → Ω → ℝ} (hγ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (γ k)) (x₀ : E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ decPolyakSEGAlpha (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k) :=
  (stronglyMeasurable_decPolyakSEG_pair ℱ hg hS hγ x₀ k).2

end Measurability

/-! ### 6. Key Consequences of the Stochastic Critical Condition -/

section CriticalCondProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extrapolated-norm bounds under `SatisfiesCriticalCond G A γ x`:
`(1 - A) * ‖G x‖ ≤ ‖G (x - γ • G x)‖ ≤ (1 + A) * ‖G x‖`. -/
theorem norm_extrap_bounds_of_criticalCond {G : E → E} {A γ : ℝ} {x : E}
    (hcrit : SatisfiesCriticalCond G A γ x) :
    (1 - A) * ‖G x‖ ≤ ‖G (x - γ • G x)‖ ∧ ‖G (x - γ • G x)‖ ≤ (1 + A) * ‖G x‖ := by
  rw [satisfiesCriticalCond_iff] at hcrit
  set g := G x
  set ghat := G (x - γ • G x)
  constructor
  · have h1 : ‖g‖ ≤ ‖ghat‖ + ‖ghat - g‖ := by
      simpa [sub_eq_add_neg, norm_sub_rev] using norm_sub_le ghat (ghat - g)
    linarith
  · have h1 : ‖ghat‖ ≤ ‖g‖ + ‖ghat - g‖ := by
      simpa [add_sub_cancel] using norm_add_le g (ghat - g)
    linarith

/-- Intermediate inner-product bound under `SatisfiesCriticalCond G A γ x` (for `0 ≤ A`):
`(1 / 2) * (‖G (x - γ • G x)‖ ^ 2 + (1 - A ^ 2) * ‖G x‖ ^ 2) ≤ ⟪G (x - γ • G x), G x⟫_ℝ`. -/
theorem inner_extrap_ge_half_of_criticalCond {G : E → E} {A γ : ℝ} {x : E}
    (hA : 0 ≤ A) (hcrit : SatisfiesCriticalCond G A γ x) :
    (1 / 2 : ℝ) * (‖G (x - γ • G x)‖ ^ 2 + (1 - A ^ 2) * ‖G x‖ ^ 2) ≤
      ⟪G (x - γ • G x), G x⟫_ℝ := by
  rw [satisfiesCriticalCond_iff] at hcrit
  have hsq : ‖G (x - γ • G x) - G x‖ ^ 2 ≤ (A * ‖G x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcrit 2
  have hid := norm_sub_sq_real (G (x - γ • G x)) (G x)
  have hA0 : 0 ≤ A * ‖G x‖ := mul_nonneg hA (norm_nonneg _)
  nlinarith

/-- Maximum inner-product lower bound under `SatisfiesCriticalCond G A γ x` for `0 ≤ A ≤ 1`:
`max ((1 - A) * ‖G x‖ ^ 2) (‖G (x - γ • G x)‖ ^ 2 / (1 + A)) ≤ ⟪G (x - γ • G x), G x⟫_ℝ`. -/
theorem inner_extrap_ge_max_of_criticalCond {G : E → E} {A γ : ℝ} {x : E}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hcrit : SatisfiesCriticalCond G A γ x) :
    max ((1 - A) * ‖G x‖ ^ 2) (‖G (x - γ • G x)‖ ^ 2 / (1 + A)) ≤
      ⟪G (x - γ • G x), G x⟫_ℝ := by
  have hhalf := inner_extrap_ge_half_of_criticalCond hA0 hcrit
  obtain ⟨hlo, hhi⟩ := norm_extrap_bounds_of_criticalCond hcrit
  have h1A_pos : 0 < 1 + A := by linarith
  refine max_le ?_ ?_
  · have hlo_sq : ((1 - A) * ‖G x‖) ^ 2 ≤ ‖G (x - γ • G x)‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hA1) (norm_nonneg _)) hlo 2
    nlinarith
  · have hhi_sq : ‖G (x - γ • G x)‖ ^ 2 ≤ ((1 + A) * ‖G x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hhi 2
    have hdiv_sq : ‖G (x - γ • G x)‖ ^ 2 / (1 + A) ^ 2 ≤ ‖G x‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos h1A_pos)).mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv_sq (show 0 ≤ 1 - A ^ 2 by nlinarith)
    have halg : (1 / 2 : ℝ) * (‖G (x - γ • G x)‖ ^ 2 +
        (1 - A ^ 2) * (‖G (x - γ • G x)‖ ^ 2 / (1 + A) ^ 2)) =
        ‖G (x - γ • G x)‖ ^ 2 / (1 + A) := by field_simp [h1A_pos.ne']; ring
    linarith

/-- Lower bound on `polyakSEGStepSize G γ x` under the critical condition for `0 ≤ A ≤ 1` and
`0 ≤ γ`: `γ / (1 + A) ≤ polyakSEGStepSize G γ x`. -/
theorem polyakSEGStepSize_ge_of_criticalCond {G : E → E} {A γ : ℝ} {x : E}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) :
    γ / (1 + A) ≤ polyakSEGStepSize G γ x := by
  have h1A_pos : 0 < 1 + A := by linarith
  by_cases hzero : G (x - γ • G x) = 0
  · rw [polyakSEGStepSize_of_eq_zero hzero, div_le_iff₀ h1A_pos]; nlinarith
  · rw [polyakSEGStepSize_of_ne_zero hzero]
    have hnorm_pos : 0 < ‖G (x - γ • G x)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzero)
    have hinner : ‖G (x - γ • G x)‖ ^ 2 / (1 + A) ≤ ⟪G (x - γ • G x), G x⟫_ℝ :=
      (le_max_right _ _).trans (inner_extrap_ge_max_of_criticalCond hA0 hA1 hcrit)
    rw [div_le_div_iff₀ h1A_pos hnorm_pos]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hγ) h1A_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ h1A_pos.ne'] at hmul
    linarith

/-- Two-sided step-size bounds for `PolyakSEG` under `SatisfiesCriticalCond G A γ x` with
`0 ≤ A < 1` and `0 ≤ γ`: `γ / (1 + A) ≤ polyakSEGStepSize G γ x ≤ γ / (1 - A)`. -/
theorem polyakSEGStepSize_bounds_of_criticalCond {G : E → E} {A γ : ℝ} {x : E}
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) :
    γ / (1 + A) ≤ polyakSEGStepSize G γ x ∧ polyakSEGStepSize G γ x ≤ γ / (1 - A) := by
  refine ⟨polyakSEGStepSize_ge_of_criticalCond hA0 hA1.le hγ hcrit, ?_⟩
  have h1mA_pos : 0 < 1 - A := sub_pos.mpr hA1
  by_cases hzero : G (x - γ • G x) = 0
  · rw [polyakSEGStepSize_of_eq_zero hzero, le_div_iff₀ h1mA_pos]; nlinarith
  · rw [polyakSEGStepSize_of_ne_zero hzero]
    have hnorm_pos : 0 < ‖G (x - γ • G x)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzero)
    have hlo := (norm_extrap_bounds_of_criticalCond hcrit).1
    have hcs := real_inner_le_norm (G (x - γ • G x)) (G x)
    have hbound : ⟪G (x - γ • G x), G x⟫_ℝ * (1 - A) ≤ ‖G (x - γ • G x)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlo (norm_nonneg (G (x - γ • G x)))
      have := mul_le_mul_of_nonneg_right hcs h1mA_pos.le
      nlinarith
    rw [div_le_div_iff₀ hnorm_pos h1mA_pos]
    have := mul_le_mul_of_nonneg_left hbound hγ
    linarith

/-- Two-sided step-size bounds for `DecPolyakSEG`: if `γ` is antitone and nonnegative and every
step `j ≤ k` satisfies `SatisfiesCriticalCond (G j) A (γ j) (decPolyakSEGIter G γ x₀ j)` with
`0 ≤ A < 1`, then `γ k / (1 + A) ≤ decPolyakSEGAlpha G γ x₀ k ≤ γ k / (1 - A)`. -/
theorem decPolyakSEGAlpha_bounds_of_criticalCond {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ : E} {A : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A < 1) (hγ_nonneg : ∀ k, 0 ≤ γ k) (hγ_anti : Antitone γ) {k : ℕ}
    (hcrit : ∀ j ≤ k, SatisfiesCriticalCond (G j) A (γ j) (decPolyakSEGIter G γ x₀ j)) :
    γ k / (1 + A) ≤ decPolyakSEGAlpha G γ x₀ k ∧
      decPolyakSEGAlpha G γ x₀ k ≤ γ k / (1 - A) := by
  have h1A_pos : 0 < 1 + A := by linarith
  have hupper : decPolyakSEGAlpha G γ x₀ k ≤ γ k / (1 - A) :=
    (decPolyakSEGAlpha_le_polyakSEGStepSize G γ x₀ k).trans
      (polyakSEGStepSize_bounds_of_criticalCond hA0 hA1 (hγ_nonneg k) (hcrit k le_rfl)).2
  have hlower : ∀ m, (∀ j ≤ m,
      SatisfiesCriticalCond (G j) A (γ j) (decPolyakSEGIter G γ x₀ j)) →
      γ m / (1 + A) ≤ decPolyakSEGAlpha G γ x₀ m := by
    intro m
    induction m with
    | zero =>
        intro hm
        exact polyakSEGStepSize_ge_of_criticalCond hA0 hA1.le (hγ_nonneg 0) (hm 0 le_rfl)
    | succ m ih =>
        intro hm; rw [decPolyakSEGAlpha_succ]
        exact le_min
          (polyakSEGStepSize_ge_of_criticalCond hA0 hA1.le (hγ_nonneg (m + 1)) (hm (m + 1) le_rfl))
          ((div_le_div_of_nonneg_right (hγ_anti (Nat.le_succ m)) h1A_pos.le).trans
            (ih fun j hj ↦ hm j (Nat.le_succ_of_le hj)))
  exact ⟨hlower k hcrit, hupper⟩

/-- Almost-sure key properties of `PolyakSEG` under the stochastic critical condition:
extrapolated-norm bounds, inner-product lower bound, and two-sided step-size bounds hold almost
surely when `0 ≤ A < 1` and `0 ≤ γ k` almost surely. -/
theorem polyakSEG_key_properties_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {G : ℕ → Ω → E → E} {γ : ℕ → Ω → ℝ} {x₀ : E} {A : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A < 1) {k : ℕ}
    (hγ_nonneg : ∀ᵐ ω ∂P, 0 ≤ γ k ω)
    (hcrit : ∀ᵐ ω ∂P,
      SatisfiesCriticalCond (G k ω) A (γ k ω)
        (polyakSEGIter (fun j ↦ G j ω) (fun j ↦ γ j ω) x₀ k)) :
    ∀ᵐ ω ∂P,
      let x := polyakSEGIter (fun j ↦ G j ω) (fun j ↦ γ j ω) x₀ k
      let xhat := x - γ k ω • G k ω x
      ((1 - A) * ‖G k ω x‖ ≤ ‖G k ω xhat‖ ∧ ‖G k ω xhat‖ ≤ (1 + A) * ‖G k ω x‖) ∧
      (max ((1 - A) * ‖G k ω x‖ ^ 2) (‖G k ω xhat‖ ^ 2 / (1 + A)) ≤
        ⟪G k ω xhat, G k ω x⟫_ℝ) ∧
      (γ k ω / (1 + A) ≤ polyakSEGStepSize (G k ω) (γ k ω) x ∧
        polyakSEGStepSize (G k ω) (γ k ω) x ≤ γ k ω / (1 - A)) := by
  filter_upwards [hγ_nonneg, hcrit] with ω hγ hcr
  exact ⟨norm_extrap_bounds_of_criticalCond hcr,
    inner_extrap_ge_max_of_criticalCond hA0 hA1.le hcr,
    polyakSEGStepSize_bounds_of_criticalCond hA0 hA1 hγ hcr⟩

/-- Almost-sure key properties of `DecPolyakSEG` under the stochastic critical condition:
extrapolated-norm bounds, inner-product lower bound, and two-sided decreasing step-size bounds
hold almost surely when `0 ≤ A < 1` and `γ` is almost surely nonnegative and antitone. -/
theorem decPolyakSEG_key_properties_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {G : ℕ → Ω → E → E} {γ : ℕ → Ω → ℝ} {x₀ : E} {A : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A < 1) {k : ℕ}
    (hγ_nonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ γ j ω)
    (hγ_anti : ∀ᵐ ω ∂P, Antitone (fun j ↦ γ j ω))
    (hcrit : ∀ᵐ ω ∂P, ∀ j ≤ k,
      SatisfiesCriticalCond (G j ω) A (γ j ω)
        (decPolyakSEGIter (fun i ↦ G i ω) (fun i ↦ γ i ω) x₀ j)) :
    ∀ᵐ ω ∂P,
      let x := decPolyakSEGIter (fun i ↦ G i ω) (fun i ↦ γ i ω) x₀ k
      let xhat := x - γ k ω • G k ω x
      let α := decPolyakSEGAlpha (fun i ↦ G i ω) (fun i ↦ γ i ω) x₀ k
      ((1 - A) * ‖G k ω x‖ ≤ ‖G k ω xhat‖ ∧ ‖G k ω xhat‖ ≤ (1 + A) * ‖G k ω x‖) ∧
      (max ((1 - A) * ‖G k ω x‖ ^ 2) (‖G k ω xhat‖ ^ 2 / (1 + A)) ≤
        ⟪G k ω xhat, G k ω x⟫_ℝ) ∧
      (γ k ω / (1 + A) ≤ α ∧ α ≤ γ k ω / (1 - A)) := by
  filter_upwards [hγ_nonneg, hγ_anti, hcrit] with ω hγn hγa hcr
  exact ⟨norm_extrap_bounds_of_criticalCond (hcr k le_rfl),
    inner_extrap_ge_max_of_criticalCond hA0 hA1.le (hcr k le_rfl),
    decPolyakSEGAlpha_bounds_of_criticalCond hA0 hA1 hγn hγa hcr⟩

end CriticalCondProperties

end Papers.arxiv_2609_26581
