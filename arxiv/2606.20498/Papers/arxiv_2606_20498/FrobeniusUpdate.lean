module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2606_20498.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Minimum-Frobenius-Norm Quadratic Model Updates for CLUSTER

Complete formalization under standard Lean axioms of the minimum-Frobenius-norm temporary
quadratic interpolation update, its Lagrangian dual and Karush–Kuhn–Tucker (KKT) saddle-point
system, Powell's center-shift invariance of the Hessian multiplier expansion, finite-dimensional
existence and uniqueness of the optimal update, and the center-shifted versus unshifted KKT block
system comparison for the CLUSTER derivative-free trust-region algorithm:

1. **Primal minimum-Frobenius-norm interpolation problem**: augmented interpolation tuple
   `augPoints`, quadratic increment evaluation `quadDeltaEval`, model update `applyQuadUpdate`,
   residual feasibility `IsFrobUpdateFeasible`, equivalence to full interpolation on
   `X ∪ {x_new}` when `q_old` already interpolates `X`, automatic vanishing `Δc = 0` when the
   trust-region center belongs to `X`, and orthogonal symmetric/skew-symmetric Frobenius
   decomposition proving that every Frobenius-norm minimizer is automatically symmetric.
2. **Lagrangian, Powell center-shift invariance, and KKT saddle-point optimality**: Lagrangian
   functional `frobUpdateLagrangian`, rank-one outer product `vecOuterProd`, multiplier Hessian
   reconstruction `hessFromMultipliers`, Powell's center-shift invariance identity
   `hessFromMultipliers_eq_unshifted`, quartic inner-product kernel `kktKernelMat`, center-shifted
   and unshifted KKT block systems `shiftedKKTMat` and `unshiftedKKTMat`, and global Frobenius
   Pythagorean optimality and uniqueness `frobeniusNormSq_eq_add_of_isShiftedKKTSolution`.
3. **Finite-dimensional existence and total update operator**: compactness and closedness of the
   feasible symmetric Hessian set on `EuclideanSpace ℝ (Fin n × Fin n)` yielding
   `exists_min_frobenius_update`, and the total model-update operator `frobUpdateQuadPoly` with
   center/constant preservation and global minimal-Frobenius-change specification
   `frobUpdateQuadPoly_spec`.
4. **Center-shifted versus unshifted KKT bridge and discrepancy witness**: invertible block-row
   transformation `centerShiftBlockMat`, equivalence
   `isUnshiftedKKTSolution_iff_isShiftedKKTSolution` showing that unshifted KKT solutions shift
   `Δc` by `-⟪x_c, Δg⟫` while preserving `λ`, `Δg`, and `ΔH`, and the smooth, bounded-below
   two-dimensional counterexample `unshifted_kkt_update_discrepancy_counterexample`.

## Main declarations

- **Primal interpolation & automatic symmetry**: `augPoints`, `quadDeltaEval`, `applyQuadUpdate`,
  `IsFrobUpdateFeasible`, `interp_augPoints_iff_isFrobUpdateFeasible`,
  `deltaC_eq_zero_of_center_mem`, `symmPart`, `skewPart`,
  `frobeniusNormSq_eq_symmPart_add_skewPart`, `isSymm_of_isMin_frobeniusNormSq`.
- **Lagrangian, Powell invariance & KKT optimality**: `frobUpdateLagrangian`, `vecOuterProd`,
  `hessFromMultipliers`, `hessFromMultipliers_eq_unshifted`, `kktKernelMat`, `shiftedGeomMat`,
  `unshiftedGeomMat`, `shiftedKKTMat`, `unshiftedKKTMat`, `kktUnknownVec`, `IsShiftedKKTSolution`,
  `IsUnshiftedKKTSolution`, `mulVec_shiftedKKTMat_eq_iff_isShiftedKKTSolution`,
  `mulVec_unshiftedKKTMat_eq_iff_isUnshiftedKKTSolution`,
  `frobeniusNormSq_eq_add_of_isShiftedKKTSolution`,
  `isMinOn_frobeniusNormSq_of_isShiftedKKTSolution`.
- **Existence & total model update**: `exists_min_frobenius_update`, `frobUpdateQuadPoly`,
  `frobUpdateQuadPoly_xc`, `frobUpdateQuadPoly_c`, `frobUpdateQuadPoly_spec`.
- **Shifted/unshifted bridge & counterexample**: `centerShiftBlockMat`,
  `isUnshiftedKKTSolution_iff_isShiftedKKTSolution`,
  `deltaC_eq_neg_inner_of_isUnshiftedKKTSolution`,
  `unshifted_kkt_update_discrepancy_counterexample`.

## Source correspondence

- `article.tex`, Appendix A  (lines 243–287)
  and Algorithm 1  line 18 (line 147):
  - Lines 250–269: `augPoints`, `quadDeltaEval`, `applyQuadUpdate`, `IsFrobUpdateFeasible`,
    `interp_augPoints_iff_isFrobUpdateFeasible`, `deltaC_eq_zero_of_center_mem`, `symmPart`,
    `skewPart`, `frobeniusNormSq_eq_symmPart_add_skewPart`, `exists_min_frobenius_update`,
    `frobUpdateQuadPoly`, `frobUpdateQuadPoly_spec`.
  - Lines 270–286: `frobUpdateLagrangian`, `vecOuterProd`, `hessFromMultipliers`,
    `hessFromMultipliers_eq_unshifted`, `kktKernelMat`, `shiftedGeomMat`, `unshiftedGeomMat`,
    `shiftedKKTMat`, `unshiftedKKTMat`, `IsShiftedKKTSolution`, `IsUnshiftedKKTSolution`,
    `frobeniusNormSq_eq_add_of_isShiftedKKTSolution`,
    `isUnshiftedKKTSolution_iff_isShiftedKKTSolution`,
    `unshifted_kkt_update_discrepancy_counterexample`.

## Formalization Notes

- In `arXiv:2606.20498v1`, Appendix A  (lines 281–286), the geometric block
  `Y` in the KKT matrix equation is written with unshifted columns `(1, x_k)` rather than
  center-shifted columns `(1, x_k - x_c)`. An invertible block-row transformation leaves the
  multiplier vector `λ`, gradient increment `Δg`, and Hessian increment `ΔH` unchanged, so the
  returned pair `(g, H)` is unaffected; however, when `x_c ≠ 0` and `x_c ∈ X`, solving with
  unshifted columns shifts the scalar unknown `Δc` from `0` to `-⟪x_c, Δg⟫`
  (`isUnshiftedKKTSolution_iff_isShiftedKKTSolution`,
  `deltaC_eq_neg_inner_of_isUnshiftedKKTSolution`), so applying `c ← c + Δc` verbatim offsets
  model evaluations by `-⟪x_c, Δg⟫` (`unshifted_kkt_update_discrepancy_counterexample`). Both the
  center-shifted KKT system (`shiftedGeomMat`, `shiftedKKTMat`, `IsShiftedKKTSolution`) and the
  literal unshifted system (`unshiftedGeomMat`, `unshiftedKKTMat`, `IsUnshiftedKKTSolution`) are
  formalized below together with their exact algebraic relation.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_20498

private lemma matrix_sum_apply {α β γ ι : Type*} [AddCommMonoid γ]
    (s : Finset ι) (F : ι → Matrix α β γ) (a : α) (b : β) :
    (∑ j ∈ s, F j) a b = ∑ j ∈ s, F j a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hnot ih => simp only [Finset.sum_insert hnot, Matrix.add_apply, ih]

private lemma ofLp_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (d : Fin n) :
    (∑ j ∈ s, f j).ofLp d = ∑ j ∈ s, (f j).ofLp d := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hnot ih => simp only [Finset.sum_insert hnot, PiLp.add_apply, ih]

private lemma hessCLM_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    hessCLM (∑ j ∈ s, F j) = ∑ j ∈ s, hessCLM (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hessCLM_zero
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finset.sum_insert hnot, hessCLM_add, ih]

/-! ### Primal Minimum-Frobenius-Norm Quadratic Interpolation Problem -/

/-- Augments an `m`-point interpolation tuple `X` with `xNew` at index `Fin.last m`. -/
def augPoints {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.snoc X xNew

lemma augPoints_def {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) : augPoints X xNew = Fin.snoc X xNew := rfl

@[simp, grind =]
lemma augPoints_castSucc {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    augPoints X xNew k.castSucc = X k := by simp [augPoints]

@[simp, grind =]
lemma augPoints_last {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) :
    augPoints X xNew (Fin.last m) = xNew := by simp [augPoints]

/-- Universal quantification over `augPoints X xNew` splits into all `X k` and `xNew`. -/
lemma forall_augPoints_iff {n m : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n)) :
    (∀ j : Fin (m + 1), P (augPoints X xNew j)) ↔ (∀ k : Fin m, P (X k)) ∧ P xNew := by
  refine ⟨fun h ↦ ⟨fun k ↦ by simpa using h k.castSucc, by simpa using h (Fin.last m)⟩,
    fun ⟨hX, hNew⟩ j ↦ Fin.lastCases (by simpa using hNew) (fun k ↦ by simpa using hX k) j⟩

lemma forall_eq_augPoints_iff {n m : ℕ} {α : Type*} (g₁ g₂ : EuclideanSpace ℝ (Fin n) → α)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n)) :
    (∀ j : Fin (m + 1), g₁ (augPoints X xNew j) = g₂ (augPoints X xNew j)) ↔
      (∀ k : Fin m, g₁ (X k) = g₂ (X k)) ∧ g₁ xNew = g₂ xNew :=
  forall_augPoints_iff (P := fun x ↦ g₁ x = g₂ x) X xNew

/-- Evaluates `Δc + ⟪Δg, x - xc⟫ + (1 / 2) ⟪x - xc, hessCLM ΔH (x - xc)⟫` centered at `xc`. -/
noncomputable def quadDeltaEval {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δc + ⟪Δg, x - xc⟫_ℝ + (1 / 2 : ℝ) * ⟪x - xc, hessCLM ΔH (x - xc)⟫_ℝ

lemma quadDeltaEval_def {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadDeltaEval xc Δc Δg ΔH x =
      Δc + ⟪Δg, x - xc⟫_ℝ + (1 / 2 : ℝ) * ⟪x - xc, hessCLM ΔH (x - xc)⟫_ℝ := rfl

@[simp, grind =]
lemma quadDeltaEval_self {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) :
    quadDeltaEval xc Δc Δg ΔH xc = Δc := by
  rw [quadDeltaEval_def, sub_self, inner_zero_right, map_zero, inner_zero_right]; ring

@[simp, grind =]
lemma quadDeltaEval_zero {n : ℕ} (xc x : EuclideanSpace ℝ (Fin n)) :
    quadDeltaEval xc 0 0 0 x = 0 := by
  simp [quadDeltaEval_def]

lemma quadDeltaEval_add {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc₁ Δc₂ : ℝ)
    (Δg₁ Δg₂ : EuclideanSpace ℝ (Fin n)) (ΔH₁ ΔH₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadDeltaEval xc (Δc₁ + Δc₂) (Δg₁ + Δg₂) (ΔH₁ + ΔH₂) x =
      quadDeltaEval xc Δc₁ Δg₁ ΔH₁ x + quadDeltaEval xc Δc₂ Δg₂ ΔH₂ x := by
  simp only [quadDeltaEval_def, inner_add_left, hessCLM_add, add_apply, inner_add_right]; ring

lemma quadDeltaEval_sub {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc₁ Δc₂ : ℝ)
    (Δg₁ Δg₂ : EuclideanSpace ℝ (Fin n)) (ΔH₁ ΔH₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadDeltaEval xc (Δc₁ - Δc₂) (Δg₁ - Δg₂) (ΔH₁ - ΔH₂) x =
      quadDeltaEval xc Δc₁ Δg₁ ΔH₁ x - quadDeltaEval xc Δc₂ Δg₂ ΔH₂ x := by
  simp only [quadDeltaEval_def, inner_sub_left, hessCLM_sub, sub_apply, inner_sub_right]; ring

/-- Applies an additive parameter update `(Δc, Δg, ΔH)` with symmetric `ΔH` to `qOld`. -/
def applyQuadUpdate {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ)
    (hΔH : ΔH.IsSymm) : CenteredQuadPoly n where
  xc := qOld.xc
  c := qOld.c + Δc
  g := qOld.g + Δg
  H := qOld.H + ΔH
  hSymm := by exact qOld.hSymm.add hΔH

@[simp, grind =]
lemma applyQuadUpdate_xc {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm) :
    (applyQuadUpdate qOld Δc Δg ΔH hΔH).xc = qOld.xc := rfl

@[simp, grind =]
lemma applyQuadUpdate_c {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm) :
    (applyQuadUpdate qOld Δc Δg ΔH hΔH).c = qOld.c + Δc := rfl

@[simp, grind =]
lemma applyQuadUpdate_g {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm) :
    (applyQuadUpdate qOld Δc Δg ΔH hΔH).g = qOld.g + Δg := rfl

@[simp, grind =]
lemma applyQuadUpdate_H {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm) :
    (applyQuadUpdate qOld Δc Δg ΔH hΔH).H = qOld.H + ΔH := rfl

@[simp]
lemma applyQuadUpdate_zero {n : ℕ} (qOld : CenteredQuadPoly n) :
    applyQuadUpdate qOld 0 0 0 Matrix.isSymm_zero = qOld := by ext <;> simp

/-- Pointwise evaluation of `applyQuadUpdate` decomposes as `qOld.eval x + quadDeltaEval`. -/
theorem eval_applyQuadUpdate {n : ℕ} (qOld : CenteredQuadPoly n) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    (applyQuadUpdate qOld Δc Δg ΔH hΔH).eval x =
      qOld.eval x + quadDeltaEval qOld.xc Δc Δg ΔH x := by
  have hNew := (applyQuadUpdate qOld Δc Δg ΔH hΔH).eval_sub_xc x
  have hOld := qOld.eval_sub_xc x
  simp only [applyQuadUpdate_xc, applyQuadUpdate_c, applyQuadUpdate_g, applyQuadUpdate_H,
    inner_add_left, hessCLM_add, add_apply, inner_add_right] at hNew
  rw [quadDeltaEval_def]; linarith

/-- Feasibility predicate requiring zero increment on `X` and residual `res` at `xNew`. -/
def IsFrobUpdateFeasible {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n))
    (res : ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n))
    (ΔH : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k : Fin m, quadDeltaEval xc Δc Δg ΔH (X k) = 0) ∧ quadDeltaEval xc Δc Δg ΔH xNew = res

lemma isFrobUpdateFeasible_def {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n))
    (res Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) :
    IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH =
      ((∀ k : Fin m, quadDeltaEval xc Δc Δg ΔH (X k) = 0) ∧
        quadDeltaEval xc Δc Δg ΔH xNew = res) := rfl

/-- `IsFrobUpdateFeasible` is equivalent to matching `(Pi.single (Fin.last m) res)` across
`augPoints X xNew`. -/
lemma isFrobUpdateFeasible_iff_augPoints {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n))
    (res Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ) :
    IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH ↔
      ∀ j : Fin (m + 1),
        quadDeltaEval xc Δc Δg ΔH (augPoints X xNew j) =
          (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j := by
  rw [isFrobUpdateFeasible_def]
  refine ⟨fun ⟨hX, hNew⟩ j ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [hNew]
    · simp [Fin.castSucc_ne_last k, hX k]
  · simpa [Fin.castSucc_ne_last k] using h k.castSucc
  · simpa using h (Fin.last m)

/-- **Equivalence to full interpolation**: when `qOld` already interpolates `f` at every `X k`,
`applyQuadUpdate qOld Δc Δg ΔH hΔH` interpolates `f` across `augPoints X xNew` if and only if
`IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) Δc Δg ΔH`. -/
theorem interp_augPoints_iff_isFrobUpdateFeasible {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {qOld : CenteredQuadPoly n}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin n)}
    (hOld : ∀ k : Fin m, qOld.eval (X k) = f (X k))
    (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n))
    (ΔH : Matrix (Fin n) (Fin n) ℝ) (hΔH : ΔH.IsSymm) :
    (∀ j : Fin (m + 1),
      (applyQuadUpdate qOld Δc Δg ΔH hΔH).eval (augPoints X xNew j) =
        f (augPoints X xNew j)) ↔
      IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) Δc Δg ΔH := by
  rw [forall_eq_augPoints_iff, isFrobUpdateFeasible_def]
  refine and_congr ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hk := h k; rw [eval_applyQuadUpdate, hOld k] at hk; linarith
  · rw [eval_applyQuadUpdate, hOld k, h k, add_zero]
  · rw [eval_applyQuadUpdate] at h; linarith
  · rw [eval_applyQuadUpdate, h]; linarith

/-- **Center preservation**: if `xc` belongs to `X`, every feasible update has `Δc = 0`. -/
theorem deltaC_eq_zero_of_center_mem {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res Δc : ℝ}
    {Δg : EuclideanSpace ℝ (Fin n)} {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (hmem : ∃ k : Fin m, X k = xc)
    (hfeas : IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH) : Δc = 0 := by
  obtain ⟨k, hk⟩ := hmem
  have hval := hfeas.1 k
  rwa [hk, quadDeltaEval_self] at hval

/-! ### Symmetric/Skew-Symmetric Decomposition and Automatic Symmetry -/

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of an `n × n` real matrix `M`. -/
noncomputable def symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Skew-symmetric part `(1 / 2) • (M - Mᵀ)` of an `n × n` real matrix `M`. -/
noncomputable def skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

lemma symmPart_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

lemma skewPart_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) := rfl

@[simp, grind =]
lemma symmPart_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by simp [symmPart]

@[simp, grind =]
lemma skewPart_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewPart M i j = (1 / 2 : ℝ) * (M i j - M j i) := by simp [skewPart]

@[simp]
lemma symmPart_add_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart M + skewPart M = M := by
  ext i j; simp only [Matrix.add_apply, symmPart_apply, skewPart_apply]; ring

/-- `symmPart M` is always symmetric. -/
theorem isSymm_symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (symmPart M).IsSymm := by
  rw [Matrix.IsSymm, symmPart_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

lemma transpose_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (skewPart M)ᵀ = -skewPart M := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart_apply]; ring

@[simp]
lemma symmPart_eq_self_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    symmPart M = M := by
  ext i j; simp only [symmPart_apply, hM.apply]; ring

@[simp]
lemma skewPart_eq_zero_iff_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    skewPart M = 0 ↔ M.IsSymm := by
  refine ⟨fun h ↦ Matrix.IsSymm.ext fun i j ↦ ?_, fun h ↦ ?_⟩
  · have hij := congr_fun (congr_fun h i) j
    simp only [skewPart_apply, Matrix.zero_apply] at hij; linarith
  · ext i j; simp only [skewPart_apply, Matrix.zero_apply, h.apply]; ring

/-- Transposing `M` preserves the quadratic form `⟪v, hessCLM M v⟫`. -/
lemma inner_hessCLM_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, hessCLM Mᵀ v⟫_ℝ = ⟪v, hessCLM M v⟫_ℝ := by
  rw [inner_hessCLM_eq, inner_hessCLM_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.transpose_apply]; ring

@[simp]
lemma inner_hessCLM_symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, hessCLM (symmPart M) v⟫_ℝ = ⟪v, hessCLM M v⟫_ℝ := by
  rw [symmPart_def, hessCLM_smul, hessCLM_add, smul_apply, add_apply, inner_smul_right,
    inner_add_right, inner_hessCLM_transpose]; ring

@[simp]
lemma inner_hessCLM_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, hessCLM (skewPart M) v⟫_ℝ = 0 := by
  rw [skewPart_def, hessCLM_smul, hessCLM_sub, smul_apply, sub_apply, inner_smul_right,
    inner_sub_right, inner_hessCLM_transpose]; ring

/-- Replacing `M` by `symmPart M` leaves `quadDeltaEval` invariant at every point. -/
@[simp]
theorem quadDeltaEval_symmPart {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadDeltaEval xc Δc Δg (symmPart M) x = quadDeltaEval xc Δc Δg M x := by
  rw [quadDeltaEval_def, quadDeltaEval_def, inner_hessCLM_symmPart]

/-- Replacing `M` by `symmPart M` preserves `IsFrobUpdateFeasible`. -/
@[simp]
theorem isFrobUpdateFeasible_symmPart_iff {n m : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin n))
    (res Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsFrobUpdateFeasible xc X xNew res Δc Δg (symmPart M) ↔
      IsFrobUpdateFeasible xc X xNew res Δc Δg M := by
  simp only [isFrobUpdateFeasible_def, quadDeltaEval_symmPart]

/-- **Pythagorean Frobenius decomposition**: for every `n × n` real matrix `M`,
`frobeniusNormSq M = frobeniusNormSq (symmPart M) + frobeniusNormSq (skewPart M)`. -/
theorem frobeniusNormSq_eq_symmPart_add_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq M = frobeniusNormSq (symmPart M) + frobeniusNormSq (skewPart M) := by
  have hMt : ∑ i, ∑ j, (Mᵀ i j) ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
    simpa only [frobeniusNormSq_def] using frobeniusNormSq_transpose M
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, ← Finset.sum_add_distrib]
  have hsum :
      ∑ i, (∑ j, symmPart M i j ^ 2 + ∑ j, skewPart M i j ^ 2) =
        (1 / 2 : ℝ) * ∑ i, ∑ j, M i j ^ 2 + (1 / 2 : ℝ) * ∑ i, ∑ j, (Mᵀ i j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [symmPart_apply, skewPart_apply, Matrix.transpose_apply]; ring
  linarith

theorem frobeniusNormSq_symmPart_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq (symmPart M) ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_symmPart_add_skewPart M]
  linarith [frobeniusNormSq_nonneg (skewPart M)]

/-- **Automatic symmetry of Frobenius-norm minimizers**: any matrix `ΔH` minimizing
`frobeniusNormSq` among matrices feasible for `(Δc, Δg)` (without imposing symmetry a priori) is
automatically symmetric. -/
theorem isSymm_of_isMin_frobeniusNormSq {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res Δc : ℝ} {Δg : EuclideanSpace ℝ (Fin n)}
    {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH)
    (hmin : ∀ ΔH' : Matrix (Fin n) (Fin n) ℝ,
      IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH' →
        frobeniusNormSq ΔH ≤ frobeniusNormSq ΔH') : ΔH.IsSymm := by
  have hle := hmin (symmPart ΔH) ((isFrobUpdateFeasible_symmPart_iff xc X xNew res Δc Δg ΔH).mpr
    hfeas)
  have hpyth := frobeniusNormSq_eq_symmPart_add_skewPart ΔH
  have hskew_zero : frobeniusNormSq (skewPart ΔH) = 0 :=
    le_antisymm (by linarith) (frobeniusNormSq_nonneg (skewPart ΔH))
  exact skewPart_eq_zero_iff_isSymm.mp (frobeniusNormSq_eq_zero_iff.mp hskew_zero)

/-! ### Lagrangian, Powell Center-Shift Invariance, and KKT Saddle-Point System -/

/-- Lagrangian functional `(1 / 2) ‖ΔH‖_F² - ∑_k λ_k (quadDeltaEval(x_k) - res · δ_{k, m+1})`. -/
noncomputable def frobUpdateLagrangian {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (res Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusNormSq ΔH -
    ∑ k : Fin (m + 1), lam k *
      (quadDeltaEval xc Δc Δg ΔH (augPoints X xNew k) -
        (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) k)

lemma frobUpdateLagrangian_def {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (res Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin (m + 1) → ℝ) :
    frobUpdateLagrangian xc X xNew res Δc Δg ΔH lam =
      (1 / 2 : ℝ) * frobeniusNormSq ΔH -
        ∑ k : Fin (m + 1), lam k *
          (quadDeltaEval xc Δc Δg ΔH (augPoints X xNew k) -
            (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) k) := rfl

lemma frobUpdateLagrangian_of_feasible {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res Δc : ℝ}
    {Δg : EuclideanSpace ℝ (Fin n)} {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFrobUpdateFeasible xc X xNew res Δc Δg ΔH) (lam : Fin (m + 1) → ℝ) :
    frobUpdateLagrangian xc X xNew res Δc Δg ΔH lam = (1 / 2 : ℝ) * frobeniusNormSq ΔH := by
  have haug := (isFrobUpdateFeasible_iff_augPoints xc X xNew res Δc Δg ΔH).mp hfeas
  rw [frobUpdateLagrangian_def,
    Finset.sum_eq_zero fun k _ ↦ by rw [haug k, sub_self, mul_zero], sub_zero]

/-- Rank-one symmetric outer-product matrix `v vᵀ` of `v : EuclideanSpace ℝ (Fin n)`. -/
def vecOuterProd {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ v.ofLp i * v.ofLp j

lemma vecOuterProd_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vecOuterProd v = fun i j ↦ v.ofLp i * v.ofLp j := rfl

@[simp, grind =]
lemma vecOuterProd_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    vecOuterProd v i j = v.ofLp i * v.ofLp j := rfl

@[simp]
lemma vecOuterProd_zero {n : ℕ} : vecOuterProd (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j; simp

theorem isSymm_vecOuterProd {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (vecOuterProd v).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [vecOuterProd_apply, mul_comm]

/-- Quadratic form of `vecOuterProd v` along `u` equals the squared inner product `⟪u, v⟫²`. -/
theorem inner_hessCLM_vecOuterProd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, hessCLM (vecOuterProd v) u⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [inner_hessCLM_eq, PiLp.inner_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [vecOuterProd_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Reconstructs the Hessian increment `(1 / 2) • ∑ j, lam j • (pts j - xc)(pts j - xc)ᵀ`. -/
noncomputable def hessFromMultipliers {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • ∑ j, lam j • vecOuterProd (pts j - xc)

lemma hessFromMultipliers_def {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) :
    hessFromMultipliers xc pts lam =
      (1 / 2 : ℝ) • ∑ j, lam j • vecOuterProd (pts j - xc) := rfl

@[simp, grind =]
lemma hessFromMultipliers_zero_lam {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    hessFromMultipliers xc pts 0 = 0 := by simp [hessFromMultipliers]

lemma hessFromMultipliers_apply {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) (p q : Fin n) :
    hessFromMultipliers xc pts lam p q =
      (1 / 2 : ℝ) * ∑ j, lam j * ((pts j - xc).ofLp p * (pts j - xc).ofLp q) := by
  rw [hessFromMultipliers_def, Matrix.smul_apply, smul_eq_mul, matrix_sum_apply]
  exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by simp [vecOuterProd_apply])

theorem isSymm_hessFromMultipliers {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) : (hessFromMultipliers xc pts lam).IsSymm :=
  Matrix.IsSymm.ext fun p q ↦ by
    rw [hessFromMultipliers_apply, hessFromMultipliers_apply]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

lemma sum_smul_sub_xc_eq_of_sum_eq_zero {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) (hsum : ∑ j, lam j = 0) :
    ∑ j, lam j • (pts j - xc) = ∑ j, lam j • pts j := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]

/-- **Powell's center-shift invariance theorem**: if `∑ j, lam j = 0` and
`∑ j, lam j • (pts j - xc) = 0`, then `∑ j, lam j • pts j = 0` and
`hessFromMultipliers xc pts lam = (1 / 2) • ∑ j, lam j • vecOuterProd (pts j)`. -/
theorem hessFromMultipliers_eq_unshifted {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) (hsum : ∑ j, lam j = 0) (hlin : ∑ j, lam j • (pts j - xc) = 0) :
    (∑ j, lam j • pts j = 0) ∧
      hessFromMultipliers xc pts lam = (1 / 2 : ℝ) • ∑ j, lam j • vecOuterProd (pts j) := by
  have hpts : ∑ j, lam j • pts j = 0 := by
    rwa [← sum_smul_sub_xc_eq_of_sum_eq_zero xc pts lam hsum]
  have hcoord : ∀ d : Fin n, ∑ j, lam j * (pts j).ofLp d = 0 := fun d ↦ by
    have hd := congr_arg (fun v ↦ v.ofLp d) hpts
    rw [ofLp_sum] at hd
    simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using hd
  refine ⟨hpts, ?_⟩
  ext p q
  rw [hessFromMultipliers_apply, Matrix.smul_apply, smul_eq_mul, matrix_sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hexpand :
      ∑ j, lam j * ((pts j - xc).ofLp p * (pts j - xc).ofLp q) =
        (∑ j, lam j * vecOuterProd (pts j) p q -
            xc.ofLp q * ∑ j, lam j * (pts j).ofLp p -
            xc.ofLp p * ∑ j, lam j * (pts j).ofLp q) +
          (xc.ofLp p * xc.ofLp q) * ∑ j, lam j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply, vecOuterProd_apply]; ring
  rw [hexpand, hcoord p, hcoord q, hsum]; ring

/-- Quartic inner-product kernel matrix `A_{i, j} = (1 / 4) ⟪pts i - xc, pts j - xc⟫²`. -/
noncomputable def kktKernelMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦ (1 / 4 : ℝ) * ⟪pts i - xc, pts j - xc⟫_ℝ ^ 2

lemma kktKernelMat_def {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    kktKernelMat xc pts = fun i j ↦ (1 / 4 : ℝ) * ⟪pts i - xc, pts j - xc⟫_ℝ ^ 2 := rfl

@[simp, grind =]
lemma kktKernelMat_apply {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) (i j : Fin k) :
    kktKernelMat xc pts i j = (1 / 4 : ℝ) * ⟪pts i - xc, pts j - xc⟫_ℝ ^ 2 := rfl

theorem isSymm_kktKernelMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    (kktKernelMat xc pts).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [kktKernelMat_apply, real_inner_comm]

/-- Evaluating `(1 / 2) ⟪pts i - xc, ΔH (pts i - xc)⟫` for `ΔH = hessFromMultipliers xc pts lam`
reproduces `(kktKernelMat xc pts).mulVec lam i`. -/
theorem half_inner_hessCLM_hessFromMultipliers {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) (i : Fin k) :
    (1 / 2 : ℝ) * ⟪pts i - xc, hessCLM (hessFromMultipliers xc pts lam) (pts i - xc)⟫_ℝ =
      (kktKernelMat xc pts).mulVec lam i := by
  rw [hessFromMultipliers_def, hessCLM_smul, hessCLM_sum, smul_apply, sum_apply,
    inner_smul_right, inner_sum]
  simp only [hessCLM_smul, smul_apply, inner_smul_right, inner_hessCLM_vecOuterProd]
  have hsum :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ j, lam j * ⟪pts i - xc, pts j - xc⟫_ℝ ^ 2) =
        ∑ j, kktKernelMat xc pts i j * lam j := by
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [kktKernelMat_apply]; ring
  exact hsum

/-- Center-shifted `(1 + n) × k` geometric matrix with columns `(1, pts j - xc)`. -/
def shiftedGeomMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Unit ⊕ Fin n) (Fin k) ℝ :=
  fun r j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun d ↦ (pts j - xc).ofLp d) r

lemma shiftedGeomMat_def {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    shiftedGeomMat xc pts =
      fun r j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun d ↦ (pts j - xc).ofLp d) r := rfl

@[simp, grind =]
lemma shiftedGeomMat_inl {n k : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (u : Unit) (j : Fin k) :
    shiftedGeomMat xc pts (Sum.inl u) j = 1 := rfl

@[simp, grind =]
lemma shiftedGeomMat_inr {n k : ℕ} (xc : EuclideanSpace ℝ (Fin n))
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (d : Fin n) (j : Fin k) :
    shiftedGeomMat xc pts (Sum.inr d) j = (pts j - xc).ofLp d := rfl

/-- Unshifted `(1 + n) × k` geometric matrix with columns `(1, pts j)`. -/
def unshiftedGeomMat {n k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Unit ⊕ Fin n) (Fin k) ℝ :=
  fun r j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun d ↦ (pts j).ofLp d) r

lemma unshiftedGeomMat_def {n k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    unshiftedGeomMat pts =
      fun r j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun d ↦ (pts j).ofLp d) r := rfl

@[simp, grind =]
lemma unshiftedGeomMat_inl {n k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (u : Unit) (j : Fin k) : unshiftedGeomMat pts (Sum.inl u) j = 1 := rfl

@[simp, grind =]
lemma unshiftedGeomMat_inr {n k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (d : Fin n) (j : Fin k) : unshiftedGeomMat pts (Sum.inr d) j = (pts j).ofLp d := rfl

@[simp]
lemma shiftedGeomMat_zero {n k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    shiftedGeomMat 0 pts = unshiftedGeomMat pts := by ext r j; cases r <;> simp

/-- Center-shifted KKT saddle-point block matrix. -/
noncomputable def shiftedKKTMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k ⊕ (Unit ⊕ Fin n)) (Fin k ⊕ (Unit ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (kktKernelMat xc pts) (shiftedGeomMat xc pts)ᵀ (shiftedGeomMat xc pts) 0

lemma shiftedKKTMat_def {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    shiftedKKTMat xc pts =
      Matrix.fromBlocks (kktKernelMat xc pts) (shiftedGeomMat xc pts)ᵀ
        (shiftedGeomMat xc pts) 0 := rfl

/-- Unshifted KKT saddle-point block matrix. -/
noncomputable def unshiftedKKTMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k ⊕ (Unit ⊕ Fin n)) (Fin k ⊕ (Unit ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (kktKernelMat xc pts) (unshiftedGeomMat pts)ᵀ (unshiftedGeomMat pts) 0

lemma unshiftedKKTMat_def {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    unshiftedKKTMat xc pts =
      Matrix.fromBlocks (kktKernelMat xc pts) (unshiftedGeomMat pts)ᵀ
        (unshiftedGeomMat pts) 0 := rfl

/-- Packs `(lam, Δc, Δg)` into a KKT column vector indexed by `Fin k ⊕ (Unit ⊕ Fin n)`. -/
def kktUnknownVec {n k : ℕ} (lam : Fin k → ℝ) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) : Fin k ⊕ (Unit ⊕ Fin n) → ℝ :=
  Sum.elim lam (Sum.elim (fun _ ↦ Δc) Δg.ofLp)

lemma kktUnknownVec_def {n k : ℕ} (lam : Fin k → ℝ) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) :
    kktUnknownVec lam Δc Δg = Sum.elim lam (Sum.elim (fun _ ↦ Δc) Δg.ofLp) := rfl

@[simp, grind =]
lemma kktUnknownVec_inl {n k : ℕ} (lam : Fin k → ℝ) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (j : Fin k) : kktUnknownVec lam Δc Δg (Sum.inl j) = lam j := rfl

@[simp, grind =]
lemma kktUnknownVec_inr_inl {n k : ℕ} (lam : Fin k → ℝ) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (u : Unit) :
    kktUnknownVec lam Δc Δg (Sum.inr (Sum.inl u)) = Δc := rfl

@[simp, grind =]
lemma kktUnknownVec_inr_inr {n k : ℕ} (lam : Fin k → ℝ) (Δc : ℝ)
    (Δg : EuclideanSpace ℝ (Fin n)) (d : Fin n) :
    kktUnknownVec lam Δc Δg (Sum.inr (Sum.inr d)) = Δg.ofLp d := rfl

/-- Predicate stating that `(lam, Δc, Δg)` solves the center-shifted KKT saddle-point system. -/
def IsShiftedKKTSolution {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin (m + 1),
    (kktKernelMat xc pts).mulVec lam j + Δc + ⟪Δg, pts j - xc⟫_ℝ =
      (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j) ∧
    (∑ j : Fin (m + 1), lam j = 0) ∧
    (∑ j : Fin (m + 1), lam j • (pts j - xc) = 0)

lemma isShiftedKKTSolution_def {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) :
    IsShiftedKKTSolution xc pts res lam Δc Δg =
      ((∀ j : Fin (m + 1),
        (kktKernelMat xc pts).mulVec lam j + Δc + ⟪Δg, pts j - xc⟫_ℝ =
          (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j) ∧
        (∑ j : Fin (m + 1), lam j = 0) ∧
        (∑ j : Fin (m + 1), lam j • (pts j - xc) = 0)) := rfl

/-- Predicate stating that `(lam, Δc, Δg)` solves the unshifted KKT saddle-point system. -/
def IsUnshiftedKKTSolution {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin (m + 1),
    (kktKernelMat xc pts).mulVec lam j + Δc + ⟪Δg, pts j⟫_ℝ =
      (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j) ∧
    (∑ j : Fin (m + 1), lam j = 0) ∧
    (∑ j : Fin (m + 1), lam j • pts j = 0)

lemma isUnshiftedKKTSolution_def {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) :
    IsUnshiftedKKTSolution xc pts res lam Δc Δg =
      ((∀ j : Fin (m + 1),
        (kktKernelMat xc pts).mulVec lam j + Δc + ⟪Δg, pts j⟫_ℝ =
          (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j) ∧
        (∑ j : Fin (m + 1), lam j = 0) ∧
        (∑ j : Fin (m + 1), lam j • pts j = 0)) := rfl

private lemma mulVec_transpose_shiftedGeomMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    (shiftedGeomMat xc pts)ᵀ.mulVec (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) j =
      Δc + ⟪Δg, pts j - xc⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PiLp.inner_apply]
  simp only [Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, shiftedGeomMat_inl,
    shiftedGeomMat_inr, one_mul, RCLike.inner_apply, conj_trivial]

private lemma mulVec_transpose_unshiftedGeomMat {n k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n))
    (j : Fin k) :
    (unshiftedGeomMat pts)ᵀ.mulVec (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) j =
      Δc + ⟪Δg, pts j⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PiLp.inner_apply]
  simp only [Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, unshiftedGeomMat_inl,
    unshiftedGeomMat_inr, one_mul, RCLike.inner_apply, conj_trivial]

private lemma mulVec_shiftedGeomMat_eq_zero_iff {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) (lam : Fin k → ℝ) :
    (shiftedGeomMat xc pts).mulVec lam = 0 ↔
      (∑ j : Fin k, lam j = 0) ∧ (∑ j : Fin k, lam j • (pts j - xc) = 0) := by
  rw [funext_iff, Sum.forall, Unique.forall_iff]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, shiftedGeomMat_inl, shiftedGeomMat_inr,
    one_mul]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h d ↦ ?_⟩
  · ext d; rw [ofLp_sum, PiLp.zero_apply]
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using h d
  · have hd := congr_arg (fun v ↦ v.ofLp d) h
    rw [ofLp_sum, PiLp.zero_apply] at hd
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using hd

private lemma mulVec_unshiftedGeomMat_eq_zero_iff {n k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (lam : Fin k → ℝ) :
    (unshiftedGeomMat pts).mulVec lam = 0 ↔
      (∑ j : Fin k, lam j = 0) ∧ (∑ j : Fin k, lam j • pts j = 0) := by
  rw [← shiftedGeomMat_zero pts, mulVec_shiftedGeomMat_eq_zero_iff]; simp only [sub_zero]

/-- Block matrix-vector equivalence for `shiftedKKTMat` and `IsShiftedKKTSolution`. -/
theorem mulVec_shiftedKKTMat_eq_iff_isShiftedKKTSolution {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) :
    (shiftedKKTMat xc pts).mulVec (kktUnknownVec lam Δc Δg) =
        Sum.elim (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) 0 ↔
      IsShiftedKKTSolution xc pts res lam Δc Δg := by
  rw [shiftedKKTMat_def, kktUnknownVec_def, Matrix.fromBlocks_mulVec, isShiftedKKTSolution_def]
  have hinl : Sum.elim lam (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) ∘ Sum.inl = lam := rfl
  have hinr : Sum.elim lam (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) ∘ Sum.inr =
      Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp := rfl
  rw [hinl, hinr, Matrix.zero_mulVec, add_zero]
  refine ⟨fun h ↦ ?_, fun ⟨htop, hsum, hlin⟩ ↦ ?_⟩
  · refine ⟨fun j ↦ ?_, (mulVec_shiftedGeomMat_eq_zero_iff xc pts lam).mp ?_⟩
    · have hj := congr_fun h (Sum.inl j)
      simp only [Sum.elim_inl, Pi.add_apply, mulVec_transpose_shiftedGeomMat] at hj; linarith
    · exact funext fun r ↦ by simpa only [Sum.elim_inr] using congr_fun h (Sum.inr r)
  · have hbot := (mulVec_shiftedGeomMat_eq_zero_iff xc pts lam).mpr ⟨hsum, hlin⟩
    ext s; cases s with
    | inl j =>
      simp only [Sum.elim_inl, Pi.add_apply, mulVec_transpose_shiftedGeomMat]; linarith [htop j]
    | inr r => simp only [Sum.elim_inr, hbot]

/-- Block matrix-vector equivalence for `unshiftedKKTMat` and `IsUnshiftedKKTSolution`. -/
theorem mulVec_unshiftedKKTMat_eq_iff_isUnshiftedKKTSolution {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) :
    (unshiftedKKTMat xc pts).mulVec (kktUnknownVec lam Δc Δg) =
        Sum.elim (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) 0 ↔
      IsUnshiftedKKTSolution xc pts res lam Δc Δg := by
  rw [unshiftedKKTMat_def, kktUnknownVec_def, Matrix.fromBlocks_mulVec, isUnshiftedKKTSolution_def]
  have hinl : Sum.elim lam (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) ∘ Sum.inl = lam := rfl
  have hinr : Sum.elim lam (Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp) ∘ Sum.inr =
      Sum.elim (fun _ : Unit ↦ Δc) Δg.ofLp := rfl
  rw [hinl, hinr, Matrix.zero_mulVec, add_zero]
  refine ⟨fun h ↦ ?_, fun ⟨htop, hsum, hlin⟩ ↦ ?_⟩
  · refine ⟨fun j ↦ ?_, (mulVec_unshiftedGeomMat_eq_zero_iff pts lam).mp ?_⟩
    · have hj := congr_fun h (Sum.inl j)
      simp only [Sum.elim_inl, Pi.add_apply, mulVec_transpose_unshiftedGeomMat] at hj; linarith
    · exact funext fun r ↦ by simpa only [Sum.elim_inr] using congr_fun h (Sum.inr r)
  · have hbot := (mulVec_unshiftedGeomMat_eq_zero_iff pts lam).mpr ⟨hsum, hlin⟩
    ext s; cases s with
    | inl j =>
      simp only [Sum.elim_inl, Pi.add_apply, mulVec_transpose_unshiftedGeomMat]; linarith [htop j]
    | inr r => simp only [Sum.elim_inr, hbot]

/-! ### Global Optimality and Uniqueness of Center-Shifted KKT Solutions -/

/-- Primal feasibility of any center-shifted KKT solution via `hessFromMultipliers`. -/
theorem isFrobUpdateFeasible_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc : ℝ} {Δg : EuclideanSpace ℝ (Fin n)}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg) :
    IsFrobUpdateFeasible xc X xNew res Δc Δg
      (hessFromMultipliers xc (augPoints X xNew) lam) := by
  rw [isFrobUpdateFeasible_iff_augPoints]
  intro j
  rw [quadDeltaEval_def, half_inner_hessCLM_hessFromMultipliers]
  linarith [hKKT.1 j]

lemma sum_hessFromMultipliers_mul {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n))
    (lam : Fin k → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, hessFromMultipliers xc pts lam i j * M i j =
      ∑ r : Fin k, lam r * ((1 / 2 : ℝ) * ⟪pts r - xc, hessCLM M (pts r - xc)⟫_ℝ) := by
  calc
    ∑ i, ∑ j, hessFromMultipliers xc pts lam i j * M i j
      = ∑ i, ∑ j, ∑ r : Fin k,
          lam r * ((1 / 2 : ℝ) * ((pts r - xc).ofLp i * M i j * (pts r - xc).ofLp j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hessFromMultipliers_apply, mul_comm _ (M i j), Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ i, ∑ r : Fin k, ∑ j,
          lam r * ((1 / 2 : ℝ) * ((pts r - xc).ofLp i * M i j * (pts r - xc).ofLp j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i, ∑ j,
          lam r * ((1 / 2 : ℝ) * ((pts r - xc).ofLp i * M i j * (pts r - xc).ofLp j)) :=
        Finset.sum_comm
    _ = ∑ r : Fin k, lam r * ((1 / 2 : ℝ) * ⟪pts r - xc, hessCLM M (pts r - xc)⟫_ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [inner_hessCLM_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]

/-- **Frobenius orthogonality of KKT solutions**: for any center-shifted KKT solution
`(lam, Δc, Δg)` and any feasible `(Δc', Δg', ΔH')`, the matrix
`ΔH := hessFromMultipliers xc (augPoints X xNew) lam` is Frobenius-orthogonal to `ΔH' - ΔH`. -/
theorem sum_hessFromMultipliers_mul_sub_eq_zero {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc Δc' : ℝ}
    {Δg Δg' : EuclideanSpace ℝ (Fin n)} {ΔH' : Matrix (Fin n) (Fin n) ℝ}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg)
    (hfeas' : IsFrobUpdateFeasible xc X xNew res Δc' Δg' ΔH') :
    ∑ i, ∑ j,
      hessFromMultipliers xc (augPoints X xNew) lam i j *
        (ΔH' i j - hessFromMultipliers xc (augPoints X xNew) lam i j) = 0 := by
  set pts := augPoints X xNew
  set ΔH := hessFromMultipliers xc pts lam
  have haug := (isFrobUpdateFeasible_iff_augPoints xc X xNew res Δc Δg ΔH).mp
    (isFrobUpdateFeasible_of_isShiftedKKTSolution hKKT)
  have haug' := (isFrobUpdateFeasible_iff_augPoints xc X xNew res Δc' Δg' ΔH').mp hfeas'
  have hdiff : ∀ r : Fin (m + 1),
      (1 / 2 : ℝ) * ⟪pts r - xc, hessCLM (ΔH' - ΔH) (pts r - xc)⟫_ℝ =
        -(Δc' - Δc) - ⟪Δg' - Δg, pts r - xc⟫_ℝ := fun r ↦ by
    have hsub := quadDeltaEval_sub xc Δc' Δc Δg' Δg ΔH' ΔH (pts r)
    rw [haug' r, haug r, sub_self, quadDeltaEval_def] at hsub; linarith
  have horth :
      ∑ i, ∑ j, ΔH i j * (ΔH' - ΔH) i j =
        -(Δc' - Δc) * (∑ r : Fin (m + 1), lam r) -
          ⟪Δg' - Δg, ∑ r : Fin (m + 1), lam r • (pts r - xc)⟫_ℝ := by
    rw [sum_hessFromMultipliers_mul xc pts lam (ΔH' - ΔH), inner_sum]
    simp_rw [hdiff, inner_smul_right]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hKKT.2.1, hKKT.2.2, mul_zero, inner_zero_right, sub_self] at horth
  simpa only [Matrix.sub_apply] using horth

/-- **Global Frobenius Pythagorean optimality identity**: for any center-shifted KKT solution and
any feasible `(Δc', Δg', ΔH')` (without assuming `ΔH'.IsSymm`),
`frobeniusNormSq ΔH' = frobeniusNormSq ΔH + frobeniusNormSq (ΔH' - ΔH)`. -/
theorem frobeniusNormSq_eq_add_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc Δc' : ℝ}
    {Δg Δg' : EuclideanSpace ℝ (Fin n)} {ΔH' : Matrix (Fin n) (Fin n) ℝ}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg)
    (hfeas' : IsFrobUpdateFeasible xc X xNew res Δc' Δg' ΔH') :
    frobeniusNormSq ΔH' =
      frobeniusNormSq (hessFromMultipliers xc (augPoints X xNew) lam) +
        frobeniusNormSq (ΔH' - hessFromMultipliers xc (augPoints X xNew) lam) := by
  set ΔH := hessFromMultipliers xc (augPoints X xNew) lam
  have horth := sum_hessFromMultipliers_mul_sub_eq_zero hKKT hfeas'
  have hexpand :
      frobeniusNormSq ΔH' =
        (frobeniusNormSq ΔH + frobeniusNormSq (ΔH' - ΔH)) +
          2 * ∑ i, ∑ j, ΔH i j * (ΔH' i j - ΔH i j) := by
    rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.sub_apply]; ring
  rw [horth, mul_zero, add_zero] at hexpand
  exact hexpand

/-- Global Frobenius-norm lower bound for `hessFromMultipliers` against every feasible update. -/
theorem frobeniusNormSq_le_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc Δc' : ℝ}
    {Δg Δg' : EuclideanSpace ℝ (Fin n)} {ΔH' : Matrix (Fin n) (Fin n) ℝ}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg)
    (hfeas' : IsFrobUpdateFeasible xc X xNew res Δc' Δg' ΔH') :
    frobeniusNormSq (hessFromMultipliers xc (augPoints X xNew) lam) ≤ frobeniusNormSq ΔH' := by
  rw [frobeniusNormSq_eq_add_of_isShiftedKKTSolution hKKT hfeas']
  linarith [frobeniusNormSq_nonneg (ΔH' - hessFromMultipliers xc (augPoints X xNew) lam)]

/-- `IsMinOn` formulation of global optimality of `hessFromMultipliers` over all matrices admitting
a feasible `(Δc', Δg')`. -/
theorem isMinOn_frobeniusNormSq_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc : ℝ} {Δg : EuclideanSpace ℝ (Fin n)}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg) :
    IsMinOn frobeniusNormSq
      {ΔH' : Matrix (Fin n) (Fin n) ℝ |
        ∃ (Δc' : ℝ) (Δg' : EuclideanSpace ℝ (Fin n)),
          IsFrobUpdateFeasible xc X xNew res Δc' Δg' ΔH'}
      (hessFromMultipliers xc (augPoints X xNew) lam) := by
  rintro ΔH' ⟨Δc', Δg', hfeas'⟩
  exact frobeniusNormSq_le_of_isShiftedKKTSolution hKKT hfeas'

/-- **Strict uniqueness of the optimal Hessian increment**: among feasible updates,
`frobeniusNormSq ΔH' = frobeniusNormSq ΔH` holds if and only if `ΔH' = ΔH`. -/
theorem frobeniusNormSq_eq_iff_eq_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc Δc' : ℝ}
    {Δg Δg' : EuclideanSpace ℝ (Fin n)} {ΔH' : Matrix (Fin n) (Fin n) ℝ}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg)
    (hfeas' : IsFrobUpdateFeasible xc X xNew res Δc' Δg' ΔH') :
    frobeniusNormSq ΔH' =
        frobeniusNormSq (hessFromMultipliers xc (augPoints X xNew) lam) ↔
      ΔH' = hessFromMultipliers xc (augPoints X xNew) lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := frobeniusNormSq_eq_add_of_isShiftedKKTSolution hKKT hfeas'
  exact sub_eq_zero.mp (frobeniusNormSq_eq_zero_iff.mp (by linarith))

/-- **Lagrangian saddle-point optimality**: the KKT primal triple globally minimizes
`frobUpdateLagrangian` over all unconstrained triples `(Δc', Δg', ΔH')`. -/
theorem frobUpdateLagrangian_le_of_isShiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc : ℝ} {Δg : EuclideanSpace ℝ (Fin n)}
    (hKKT : IsShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg)
    (Δc' : ℝ) (Δg' : EuclideanSpace ℝ (Fin n)) (ΔH' : Matrix (Fin n) (Fin n) ℝ) :
    frobUpdateLagrangian xc X xNew res Δc Δg
        (hessFromMultipliers xc (augPoints X xNew) lam) lam ≤
      frobUpdateLagrangian xc X xNew res Δc' Δg' ΔH' lam := by
  set pts := augPoints X xNew
  set ΔH := hessFromMultipliers xc pts lam
  have hfeas := isFrobUpdateFeasible_of_isShiftedKKTSolution hKKT
  have haug := (isFrobUpdateFeasible_iff_augPoints xc X xNew res Δc Δg ΔH).mp hfeas
  rw [frobUpdateLagrangian_of_feasible hfeas lam, frobUpdateLagrangian_def]
  have hlin_diff :
      ∑ r : Fin (m + 1), lam r *
          (quadDeltaEval xc Δc' Δg' ΔH' (pts r) -
            (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) r) =
        ∑ i, ∑ j, ΔH i j * (ΔH' i j - ΔH i j) := by
    have hterm : ∀ r : Fin (m + 1),
        quadDeltaEval xc Δc' Δg' ΔH' (pts r) -
            (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) r =
          (Δc' - Δc) + ⟪Δg' - Δg, pts r - xc⟫_ℝ +
            (1 / 2 : ℝ) * ⟪pts r - xc, hessCLM (ΔH' - ΔH) (pts r - xc)⟫_ℝ := fun r ↦ by
      rw [← haug r, ← quadDeltaEval_sub, quadDeltaEval_def]
    simp_rw [hterm]
    have hsplit :
        ∑ r : Fin (m + 1), lam r *
            ((Δc' - Δc) + ⟪Δg' - Δg, pts r - xc⟫_ℝ +
              (1 / 2 : ℝ) * ⟪pts r - xc, hessCLM (ΔH' - ΔH) (pts r - xc)⟫_ℝ) =
          (Δc' - Δc) * (∑ r : Fin (m + 1), lam r) +
            ⟪Δg' - Δg, ∑ r : Fin (m + 1), lam r • (pts r - xc)⟫_ℝ +
            ∑ r : Fin (m + 1),
              lam r * ((1 / 2 : ℝ) * ⟪pts r - xc, hessCLM (ΔH' - ΔH) (pts r - xc)⟫_ℝ) := by
      rw [inner_sum]; simp_rw [inner_smul_right]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, hKKT.2.1, hKKT.2.2, mul_zero, inner_zero_right, add_zero, zero_add,
      ← sum_hessFromMultipliers_mul]; rfl
  rw [hlin_diff]
  have hsq :
      (1 / 2 : ℝ) * frobeniusNormSq ΔH' - ∑ i, ∑ j, ΔH i j * (ΔH' i j - ΔH i j) =
        (1 / 2 : ℝ) * frobeniusNormSq ΔH + (1 / 2 : ℝ) * frobeniusNormSq (ΔH' - ΔH) := by
    rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.sub_apply]; ring
  linarith [frobeniusNormSq_nonneg (ΔH' - ΔH)]

/-! ### Existence of Minimum-Frobenius-Norm Update and Total `frobUpdateQuadPoly` Operator -/

private def matToEuclid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)

private def euclidToMat {n : ℕ} (w : EuclideanSpace ℝ (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ w.ofLp (i, j)

private lemma norm_sq_euclidToMat {n : ℕ} (w : EuclideanSpace ℝ (Fin n × Fin n)) :
    frobeniusNormSq (euclidToMat w) = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type, frobeniusNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, sq, euclidToMat]

private lemma norm_sq_matToEuclid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matToEuclid M‖ ^ 2 = frobeniusNormSq M :=
  (norm_sq_euclidToMat (matToEuclid M)).symm

/-- **Finite-dimensional existence of the minimum-Frobenius-norm update**: whenever a
center-preserving feasible update `(0, Δg₀, ΔH₀)` exists, there exists `(Δg*, ΔH*)` with
`ΔH*.IsSymm` and `IsFrobUpdateFeasible xc X xNew res 0 Δg* ΔH*` minimizing `frobeniusNormSq` over
all center-preserving feasible updates `(0, Δg', ΔH')`. -/
theorem exists_min_frobenius_update {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (res : ℝ)
    (hfeas : ∃ (Δg₀ : EuclideanSpace ℝ (Fin n)) (ΔH₀ : Matrix (Fin n) (Fin n) ℝ),
      ΔH₀.IsSymm ∧ IsFrobUpdateFeasible xc X xNew res 0 Δg₀ ΔH₀) :
    ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
      ΔH.IsSymm ∧ IsFrobUpdateFeasible xc X xNew res 0 Δg ΔH ∧
        ∀ (Δg' : EuclideanSpace ℝ (Fin n)) (ΔH' : Matrix (Fin n) (Fin n) ℝ),
          IsFrobUpdateFeasible xc X xNew res 0 Δg' ΔH' →
            frobeniusNormSq ΔH ≤ frobeniusNormSq ΔH' := by
  obtain ⟨Δg₀, ΔH₀, hSymm₀, hFeas₀⟩ := hfeas
  set pts := augPoints X xNew
  let Lg : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun Δg j ↦ ⟪Δg, pts j - xc⟫_ℝ
      map_add' := fun u v ↦ by ext j; simp [inner_add_left]
      map_smul' := fun c u ↦ by ext j; simp [inner_smul_left] }
  let φ : EuclideanSpace ℝ (Fin n × Fin n) → (Fin (m + 1) → ℝ) :=
    fun w j ↦ (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j -
      (1 / 2 : ℝ) * ⟪pts j - xc, hessCLM (euclidToMat w) (pts j - xc)⟫_ℝ
  have hφ_mem_iff : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      φ (matToEuclid M) ∈ LinearMap.range Lg ↔
        ∃ Δg : EuclideanSpace ℝ (Fin n), IsFrobUpdateFeasible xc X xNew res 0 Δg M := fun M ↦ by
    refine ⟨fun ⟨Δg, hΔg⟩ ↦ ⟨Δg, ?_⟩, fun ⟨Δg, hM⟩ ↦ ⟨Δg, ?_⟩⟩
    · rw [isFrobUpdateFeasible_iff_augPoints]; intro j
      have hj := congr_fun hΔg j
      dsimp only [Lg, φ, LinearMap.coe_mk, AddHom.coe_mk] at hj
      change ⟪Δg, pts j - xc⟫_ℝ = (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j -
        (1 / 2 : ℝ) * ⟪pts j - xc, hessCLM M (pts j - xc)⟫_ℝ at hj
      rw [quadDeltaEval_def]; linarith
    · have haug := (isFrobUpdateFeasible_iff_augPoints xc X xNew res 0 Δg M).mp hM
      ext j; have hj := haug j; rw [quadDeltaEval_def] at hj
      dsimp only [Lg, φ, LinearMap.coe_mk, AddHom.coe_mk]
      change ⟪Δg, pts j - xc⟫_ℝ = (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j -
        (1 / 2 : ℝ) * ⟪pts j - xc, hessCLM M (pts j - xc)⟫_ℝ
      linarith
  have hφ_cont : Continuous φ := by
    have hsum_cont : ∀ (s : Finset (Fin n))
        {F : Fin n → EuclideanSpace ℝ (Fin n × Fin n) → ℝ},
        (∀ i ∈ s, Continuous (F i)) → Continuous (fun w ↦ ∑ i ∈ s, F i w) := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact (hF a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    refine continuous_pi fun j ↦ continuous_const.sub (continuous_const.mul ?_)
    have hexp : (fun w : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ⟪pts j - xc, hessCLM (euclidToMat w) (pts j - xc)⟫_ℝ) =
        fun w ↦ ∑ p : Fin n, ∑ q : Fin n,
          (pts j - xc).ofLp p * w.ofLp (p, q) * (pts j - xc).ofLp q := by
      ext w; exact inner_hessCLM_eq (euclidToMat w) (pts j - xc) (pts j - xc)
    rw [hexp]
    apply hsum_cont
    intro p _
    apply hsum_cont
    intro q _
    exact (continuous_const.mul
      ((continuous_apply (p, q)).comp (PiLp.continuous_ofLp 2 _))).mul continuous_const
  have hSymm_closed :
      IsClosed {w : EuclideanSpace ℝ (Fin n × Fin n) | (euclidToMat w).IsSymm} := by
    have heq : {w : EuclideanSpace ℝ (Fin n × Fin n) | (euclidToMat w).IsSymm} =
        ⋂ i : Fin n, ⋂ j : Fin n,
          {w : EuclideanSpace ℝ (Fin n × Fin n) | w.ofLp (j, i) = w.ofLp (i, j)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm.ext_iff]
      rfl
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 _))
        ((continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _))
  let S : Set (EuclideanSpace ℝ (Fin n × Fin n)) :=
    {w | (euclidToMat w).IsSymm ∧ φ w ∈ LinearMap.range Lg}
  have hS_closed : IsClosed S :=
    hSymm_closed.inter ((LinearMap.range Lg).isClosed_of_finiteDimensional.preimage hφ_cont)
  set w₀ := matToEuclid ΔH₀
  have hw₀_K : w₀ ∈ Metric.closedBall 0 ‖w₀‖ ∩ S :=
    ⟨by simp, hSymm₀, (hφ_mem_iff ΔH₀).mpr ⟨Δg₀, hFeas₀⟩⟩
  obtain ⟨wStar, hwStar_K, hwStar_min⟩ :=
    ((isCompact_closedBall 0 ‖w₀‖).inter_right hS_closed).exists_isMinOn
      ⟨w₀, hw₀_K⟩ (continuous_norm.pow 2).continuousOn
  have hwStar_mat : matToEuclid (euclidToMat wStar) = wStar := by ext ⟨i, j⟩; rfl
  obtain ⟨ΔgStar, hFeasStar⟩ :
      ∃ Δg : EuclideanSpace ℝ (Fin n),
        IsFrobUpdateFeasible xc X xNew res 0 Δg (euclidToMat wStar) := by
    rw [← hφ_mem_iff (euclidToMat wStar), hwStar_mat]; exact hwStar_K.2.2
  refine ⟨ΔgStar, euclidToMat wStar, hwStar_K.2.1, hFeasStar, fun Δg' ΔH' hFeas' ↦ ?_⟩
  set ΔHs := symmPart ΔH'
  have hws_S : matToEuclid ΔHs ∈ S :=
    ⟨isSymm_symmPart ΔH', (hφ_mem_iff ΔHs).mpr ⟨Δg',
      (isFrobUpdateFeasible_symmPart_iff xc X xNew res 0 Δg' ΔH').mpr hFeas'⟩⟩
  have hle_symm : frobeniusNormSq (euclidToMat wStar) ≤ frobeniusNormSq ΔHs := by
    rw [norm_sq_euclidToMat, ← norm_sq_matToEuclid ΔHs]
    by_cases hball : ‖matToEuclid ΔHs‖ ≤ ‖w₀‖
    · exact hwStar_min ⟨by simpa using hball, hws_S⟩
    · push Not at hball
      exact (hwStar_min hw₀_K).trans (pow_le_pow_left₀ (norm_nonneg w₀) hball.le 2)
  exact hle_symm.trans (frobeniusNormSq_symmPart_le ΔH')

lemma nonempty_centerPreservingFeasibleSet_iff {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (res : ℝ) :
    {p : ℝ × EuclideanSpace ℝ (Fin n) × {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm} |
        IsFrobUpdateFeasible xc X xNew res p.1 p.2.1 p.2.2.val ∧ p.1 = 0}.Nonempty ↔
      ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
        ΔH.IsSymm ∧ IsFrobUpdateFeasible xc X xNew res 0 Δg ΔH :=
  ⟨fun ⟨⟨_, Δg, ⟨ΔH, hSymm⟩⟩, hfeas, rfl⟩ ↦ ⟨Δg, ΔH, hSymm, hfeas⟩,
    fun ⟨Δg, ΔH, hSymm, hfeas⟩ ↦ ⟨⟨0, Δg, ⟨ΔH, hSymm⟩⟩, hfeas, rfl⟩⟩

lemma exists_feasible_of_forall_eq_xc {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} (hX : ∀ k : Fin m, X k = xc) (hne : xNew ≠ xc) (res : ℝ) :
    ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
      ΔH.IsSymm ∧ IsFrobUpdateFeasible xc X xNew res 0 Δg ΔH := by
  have hnorm_ne : ‖xNew - xc‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  refine ⟨(res / ‖xNew - xc‖ ^ 2) • (xNew - xc), 0, Matrix.isSymm_zero, ?_⟩
  rw [isFrobUpdateFeasible_def]
  refine ⟨fun k ↦ by rw [hX k, quadDeltaEval_self], ?_⟩
  rw [quadDeltaEval_def, zero_add, hessCLM_zero, zero_apply, inner_zero_right, mul_zero, add_zero,
    inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, div_mul_cancel₀ res hnorm_ne]

/-- Total minimum-Frobenius-norm quadratic model update operator: updates `(qOld.g, qOld.H)` via a
center-preserving (`Δc = 0`) feasible update minimizing `frobeniusNormSq ΔH` when one exists, and
returns `qOld` otherwise. -/
noncomputable def frobUpdateQuadPoly {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (qOld : CenteredQuadPoly n) : CenteredQuadPoly n :=
  @dite _
    (∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
      ΔH.IsSymm ∧ IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 Δg ΔH)
    (Classical.propDecidable _)
    (fun hfeas ↦
      let hmin := exists_min_frobenius_update qOld.xc X xNew (f xNew - qOld.eval xNew) hfeas
      applyQuadUpdate qOld 0 hmin.choose hmin.choose_spec.choose hmin.choose_spec.choose_spec.1)
    (fun _ ↦ qOld)

lemma frobUpdateQuadPoly_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (qOld : CenteredQuadPoly n) :
    frobUpdateQuadPoly f X xNew qOld =
      @dite _
        (∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
          ΔH.IsSymm ∧ IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 Δg ΔH)
        (Classical.propDecidable _)
        (fun hfeas ↦
          let hmin := exists_min_frobenius_update qOld.xc X xNew (f xNew - qOld.eval xNew) hfeas
          applyQuadUpdate qOld 0 hmin.choose hmin.choose_spec.choose
            hmin.choose_spec.choose_spec.1)
        (fun _ ↦ qOld) := rfl

@[simp, grind =]
theorem frobUpdateQuadPoly_xc {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (qOld : CenteredQuadPoly n) :
    (frobUpdateQuadPoly f X xNew qOld).xc = qOld.xc := by
  rw [frobUpdateQuadPoly_def]
  by_cases hfeas :
      ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
        ΔH.IsSymm ∧ IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 Δg ΔH
  · rw [dite_eq_left_of_eq_true (eq_true hfeas)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hfeas)]

@[simp, grind =]
theorem frobUpdateQuadPoly_c {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin n)) (qOld : CenteredQuadPoly n) :
    (frobUpdateQuadPoly f X xNew qOld).c = qOld.c := by
  rw [frobUpdateQuadPoly_def]
  by_cases hfeas :
      ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
        ΔH.IsSymm ∧ IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 Δg ΔH
  · rw [dite_eq_left_of_eq_true (eq_true hfeas)]; simp
  · rw [dite_eq_right_of_eq_false (eq_false hfeas)]

/-- **Specification of `frobUpdateQuadPoly`**: when `qOld` interpolates `f` on `X` and a
center-preserving feasible update exists, `frobUpdateQuadPoly f X xNew qOld` interpolates `f` at
every `X k` and at `xNew`, and minimizes `frobeniusNormSq (q.H - qOld.H)` over all centered
quadratic polynomials `q` sharing `(qOld.xc, qOld.c)` that interpolate `f` on `X` and `xNew`. -/
theorem frobUpdateQuadPoly_spec {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {qOld : CenteredQuadPoly n}
    (hOld : ∀ k : Fin m, qOld.eval (X k) = f (X k))
    (hfeas : ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
      ΔH.IsSymm ∧ IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 Δg ΔH) :
    (∀ k : Fin m, (frobUpdateQuadPoly f X xNew qOld).eval (X k) = f (X k)) ∧
      (frobUpdateQuadPoly f X xNew qOld).eval xNew = f xNew ∧
      ∀ q : CenteredQuadPoly n,
        q.xc = qOld.xc → q.c = qOld.c →
        (∀ k : Fin m, q.eval (X k) = f (X k)) → q.eval xNew = f xNew →
        frobeniusNormSq ((frobUpdateQuadPoly f X xNew qOld).H - qOld.H) ≤
          frobeniusNormSq (q.H - qOld.H) := by
  let hmin := exists_min_frobenius_update qOld.xc X xNew (f xNew - qOld.eval xNew) hfeas
  set ΔgStar := hmin.choose
  set ΔHStar := hmin.choose_spec.choose
  have hSymmStar : ΔHStar.IsSymm := hmin.choose_spec.choose_spec.1
  have hFeasStar : IsFrobUpdateFeasible qOld.xc X xNew (f xNew - qOld.eval xNew) 0 ΔgStar ΔHStar :=
    hmin.choose_spec.choose_spec.2.1
  have hOptStar := hmin.choose_spec.choose_spec.2.2
  have heq : frobUpdateQuadPoly f X xNew qOld =
      applyQuadUpdate qOld 0 ΔgStar ΔHStar hSymmStar := by
    rw [frobUpdateQuadPoly_def, dite_eq_left_of_eq_true (eq_true hfeas)]
  have hinterp :=
    (interp_augPoints_iff_isFrobUpdateFeasible hOld 0 ΔgStar ΔHStar hSymmStar).mpr hFeasStar
  rw [forall_eq_augPoints_iff] at hinterp
  rw [heq]
  refine ⟨hinterp.1, hinterp.2, fun q hxc hc hqX hqNew ↦ ?_⟩
  have hq_eq : q = applyQuadUpdate qOld 0 (q.g - qOld.g) (q.H - qOld.H)
      (q.hSymm.sub qOld.hSymm) :=
    CenteredQuadPoly.ext hxc (by simp [hc]) (by simp) (by simp)
  have hq_aug : ∀ j : Fin (m + 1),
      (applyQuadUpdate qOld 0 (q.g - qOld.g) (q.H - qOld.H) (q.hSymm.sub qOld.hSymm)).eval
        (augPoints X xNew j) = f (augPoints X xNew j) := by
    rw [← hq_eq, forall_eq_augPoints_iff]; exact ⟨hqX, hqNew⟩
  have hq_feas :=
    (interp_augPoints_iff_isFrobUpdateFeasible hOld 0 (q.g - qOld.g) (q.H - qOld.H)
      (q.hSymm.sub qOld.hSymm)).mp hq_aug
  simpa only [applyQuadUpdate_H, add_sub_cancel_left] using
    hOptStar (q.g - qOld.g) (q.H - qOld.H) hq_feas

/-! ### Unshifted-vs-Shifted KKT Bridge and Discrepancy Counterexample -/

/-- Invertible `(1 + n) × (1 + n)` block-row matrix `[[1, 0], [-xc, I]]` transforming
`unshiftedGeomMat pts` into `shiftedGeomMat xc pts`. -/
def centerShiftBlockMat {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin n) ℝ)
    (Matrix.of fun d _ ↦ -xc.ofLp d) (1 : Matrix (Fin n) (Fin n) ℝ)

lemma centerShiftBlockMat_def {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) :
    centerShiftBlockMat xc =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin n) ℝ)
        (Matrix.of fun d _ ↦ -xc.ofLp d) (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- `centerShiftBlockMat xc` and `centerShiftBlockMat (-xc)` are two-sided matrix inverses. -/
theorem centerShiftBlockMat_mul_neg {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) :
    centerShiftBlockMat xc * centerShiftBlockMat (-xc) = 1 := by
  rw [centerShiftBlockMat_def, centerShiftBlockMat_def, Matrix.fromBlocks_multiply]
  have hbot : (Matrix.of fun (d : Fin n) (_ : Unit) ↦ -xc.ofLp d) +
      (Matrix.of fun d _ ↦ -(-xc).ofLp d) = 0 := by
    ext d u; simp
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    hbot, Matrix.fromBlocks_one]

/-- Left-multiplying `unshiftedGeomMat pts` by `centerShiftBlockMat xc` gives `shiftedGeomMat`. -/
theorem centerShiftBlockMat_mul_unshiftedGeomMat {n k : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    centerShiftBlockMat xc * unshiftedGeomMat pts = shiftedGeomMat xc pts := by
  ext r j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  cases r with
  | inl u => cases u; simp [centerShiftBlockMat]
  | inr d =>
    simp only [centerShiftBlockMat, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, unshiftedGeomMat_inl, unshiftedGeomMat_inr, shiftedGeomMat_inr,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_one, PiLp.sub_apply]
    ring

/-- **Exact equivalence between unshifted and center-shifted KKT solutions**: `(lam, Δc, Δg)`
solves `IsUnshiftedKKTSolution` if and only if `(lam, Δc + ⟪xc, Δg⟫, Δg)` solves
`IsShiftedKKTSolution`. -/
theorem isUnshiftedKKTSolution_iff_isShiftedKKTSolution {n m : ℕ}
    (xc : EuclideanSpace ℝ (Fin n)) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (res : ℝ) (lam : Fin (m + 1) → ℝ) (Δc : ℝ) (Δg : EuclideanSpace ℝ (Fin n)) :
    IsUnshiftedKKTSolution xc pts res lam Δc Δg ↔
      IsShiftedKKTSolution xc pts res lam (Δc + ⟪xc, Δg⟫_ℝ) Δg := by
  rw [isUnshiftedKKTSolution_def, isShiftedKKTSolution_def]
  have htop_iff :
      (∀ j : Fin (m + 1),
        (kktKernelMat xc pts).mulVec lam j + Δc + ⟪Δg, pts j⟫_ℝ =
          (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j) ↔
        ∀ j : Fin (m + 1),
          (kktKernelMat xc pts).mulVec lam j + (Δc + ⟪xc, Δg⟫_ℝ) + ⟪Δg, pts j - xc⟫_ℝ =
            (Pi.single (Fin.last m) res : Fin (m + 1) → ℝ) j := by
    refine forall_congr' fun j ↦ ?_
    rw [inner_sub_right, real_inner_comm xc Δg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun ⟨htop, hsum, hpts⟩ ↦ ⟨htop_iff.mp htop, hsum, ?_⟩,
    fun ⟨htop, hsum, hshift⟩ ↦ ⟨htop_iff.mpr htop, hsum, ?_⟩⟩
  · rwa [sum_smul_sub_xc_eq_of_sum_eq_zero xc pts lam hsum]
  · rwa [← sum_smul_sub_xc_eq_of_sum_eq_zero xc pts lam hsum]

/-- Whenever `xc` belongs to `X`, any unshifted KKT solution on `augPoints X xNew` has
`Δc = -⟪xc, Δg⟫` rather than `Δc = 0`. -/
theorem deltaC_eq_neg_inner_of_isUnshiftedKKTSolution {n m : ℕ}
    {xc : EuclideanSpace ℝ (Fin n)} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin n)} {res : ℝ}
    {lam : Fin (m + 1) → ℝ} {Δc : ℝ} {Δg : EuclideanSpace ℝ (Fin n)}
    (hmem : ∃ k : Fin m, X k = xc)
    (hKKT : IsUnshiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg) :
    Δc = -⟪xc, Δg⟫_ℝ := by
  have hShift :=
    (isUnshiftedKKTSolution_iff_isShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg).mp hKKT
  have hzero :=
    deltaC_eq_zero_of_center_mem hmem (isFrobUpdateFeasible_of_isShiftedKKTSolution hShift)
  linarith

/-- **Unshifted versus center-shifted KKT update discrepancy counterexample**: on
`EuclideanSpace ℝ (Fin 2)` with smooth (`ContDiff ℝ 2`), bounded-below objective
`f(x) = (x₀ - 2)² + (x₁ - 2)²`, non-zero center `xc = (1, 0)`, initial interpolation set
`X 0 = xc`, initial model `qOld` centered at `xc` with `qOld.eval (X 0) = f (X 0) = 5` and zero
gradient/Hessian, and new point `xNew = (2, 0)` (`f xNew = 4`), `(lam = 0, Δc = 1, Δg = (-1, 0))`
solves `IsUnshiftedKKTSolution`, has `Δc = 1 ≠ 0`, and applying `c ← c + Δc, g ← g + Δg,
H ← H + ΔH` yields `qUnshifted.eval xc = 6 ≠ 5 = f xc` and `qUnshifted.eval xNew = 5 ≠ 4 = f xNew`,
whereas the center-shifted KKT solution has `Δc = 0` and interpolates `f` at both `xc` and
`xNew`. -/
theorem unshifted_kkt_update_discrepancy_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0 - 2) ^ 2 + (x.ofLp 1 - 2) ^ 2
    let xc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xc
    let qOld : CenteredQuadPoly 2 :=
      { xc := xc, c := f xc, g := 0, H := 0, hSymm := Matrix.isSymm_zero }
    let xNew : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let res : ℝ := f xNew - qOld.eval xNew
    let lam : Fin 2 → ℝ := 0
    let Δg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let Δc : ℝ := 1
    let ΔH : Matrix (Fin 2) (Fin 2) ℝ := hessFromMultipliers xc (augPoints X xNew) lam
    let hSymm : ΔH.IsSymm := isSymm_hessFromMultipliers xc (augPoints X xNew) lam
    let qUnshifted : CenteredQuadPoly 2 := applyQuadUpdate qOld Δc Δg ΔH hSymm
    let qShifted : CenteredQuadPoly 2 := applyQuadUpdate qOld 0 Δg ΔH hSymm
    ContDiff ℝ 2 f ∧ BddBelow (Set.range f) ∧ qOld.eval (X 0) = f (X 0) ∧
      IsUnshiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg ∧ Δc ≠ 0 ∧
      qUnshifted.eval xc = 6 ∧ f xc = 5 ∧ qUnshifted.eval xc ≠ f xc ∧
      qUnshifted.eval xNew = 5 ∧ f xNew = 4 ∧ qUnshifted.eval xNew ≠ f xNew ∧
      IsShiftedKKTSolution xc (augPoints X xNew) res lam 0 Δg ∧
      qShifted.eval xc = f xc ∧ qShifted.eval xNew = f xNew := by
  intro f xc X qOld xNew res lam Δg Δc ΔH hSymm qUnshifted qShifted
  have hf_contDiff : ContDiff ℝ 2 f := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp e.toContinuousLinearMap
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp e.toContinuousLinearMap
    change ContDiff ℝ 2 (fun x ↦ (L₀ x - 2) ^ 2 + (L₁ x - 2) ^ 2)
    exact ((L₀.contDiff.sub contDiff_const).pow 2).add ((L₁.contDiff.sub contDiff_const).pow 2)
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; dsimp only [f]; positivity⟩
  have hf_xc : f xc = 5 := by dsimp only [f, xc]; norm_num
  have hf_xNew : f xNew = 4 := by dsimp only [f, xNew]; norm_num
  have hqOld_xc : qOld.eval xc = 5 := by rw [show xc = qOld.xc from rfl, qOld.eval_xc]; exact hf_xc
  have hqOld_X0 : qOld.eval (X 0) = f (X 0) := by
    change qOld.eval xc = f xc; rw [hqOld_xc, hf_xc]
  have hqOld_xNew : qOld.eval xNew = 5 := by
    have hsub := qOld.eval_sub_xc xNew
    have hg0 : qOld.g = 0 := rfl
    have hH0 : qOld.H = 0 := rfl
    have hc5 : qOld.c = 5 := hf_xc
    rw [hg0, hH0, hc5, inner_zero_left, hessCLM_zero, zero_apply, inner_zero_right] at hsub
    linarith
  have hres : res = -1 := by
    change f xNew - qOld.eval xNew = -1; rw [hf_xNew, hqOld_xNew]; norm_num
  have hinner_xc : ⟪Δg, xc⟫_ℝ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Δg, xc, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hinner_xNew : ⟪Δg, xNew⟫_ℝ = -2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Δg, xNew, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hUnshifted : IsUnshiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg := by
    rw [isUnshiftedKKTSolution_def]
    refine ⟨?_, by simp [lam], by simp [lam]⟩
    rw [Fin.forall_fin_two]
    have h0 : augPoints X xNew 0 = xc := augPoints_castSucc X xNew 0
    have h1 : augPoints X xNew 1 = xNew := augPoints_last X xNew
    have hmul0 : (kktKernelMat xc (augPoints X xNew)).mulVec lam 0 = 0 := by simp [lam]
    have hmul1 : (kktKernelMat xc (augPoints X xNew)).mulVec lam 1 = 0 := by simp [lam]
    have hs0 : (Pi.single (Fin.last 1) res : Fin 2 → ℝ) 0 = 0 :=
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ Fin.last 1) res
    have hs1 : (Pi.single (Fin.last 1) res : Fin 2 → ℝ) 1 = res :=
      Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) (Fin.last 1) res
    rw [hmul0, hmul1, h0, h1, hs0, hs1, hinner_xc, hinner_xNew, hres]
    dsimp only [Δc]; constructor <;> norm_num
  have hShifted : IsShiftedKKTSolution xc (augPoints X xNew) res lam 0 Δg := by
    have hiff :=
      (isUnshiftedKKTSolution_iff_isShiftedKKTSolution xc (augPoints X xNew) res lam Δc Δg).mp
        hUnshifted
    have hsum0 : Δc + ⟪xc, Δg⟫_ℝ = 0 := by
      rw [real_inner_comm, hinner_xc]; dsimp only [Δc]; norm_num
    rwa [hsum0] at hiff
  have hΔH_zero : ΔH = 0 := hessFromMultipliers_zero_lam xc (augPoints X xNew)
  have hqUnshifted_xc : qUnshifted.eval xc = 6 := by
    dsimp only [qUnshifted]
    rw [eval_applyQuadUpdate, show qOld.xc = xc from rfl, quadDeltaEval_self, hqOld_xc]
    dsimp only [Δc]; norm_num
  have hqUnshifted_xNew : qUnshifted.eval xNew = 5 := by
    dsimp only [qUnshifted]
    rw [eval_applyQuadUpdate, show qOld.xc = xc from rfl, quadDeltaEval_def, hΔH_zero,
      hessCLM_zero, zero_apply, inner_zero_right, inner_sub_right, hinner_xNew, hinner_xc,
      hqOld_xNew]
    dsimp only [Δc]; norm_num
  have hinterpShifted :=
    (interp_augPoints_iff_isFrobUpdateFeasible (qOld := qOld)
      (fun k ↦ by fin_cases k; exact hqOld_X0) 0 Δg ΔH hSymm).mpr
      (isFrobUpdateFeasible_of_isShiftedKKTSolution hShifted)
  rw [forall_eq_augPoints_iff] at hinterpShifted
  refine ⟨hf_contDiff, hf_bdd, hqOld_X0, hUnshifted, by norm_num [Δc],
    hqUnshifted_xc, hf_xc, by linarith,
    hqUnshifted_xNew, hf_xNew, by linarith,
    hShifted, hinterpShifted.1 0, hinterpShifted.2⟩

end Papers.arxiv_2606_20498
