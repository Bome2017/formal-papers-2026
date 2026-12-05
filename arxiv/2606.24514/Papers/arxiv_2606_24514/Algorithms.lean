module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2606_24514.CADIntegration
public import Papers.arxiv_2606_24514.Preliminaries
public import Papers.arxiv_2606_24514.StochasticPrograms

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Algorithms: Semi-Algebraic Input Set Generation and Semantic Correctness

This module formalizes Section 4 (`\label{sec:algorithms}` in `sections/algorithm.tex`) of
*Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition*
(`arXiv:2606.24514v1`) in Lean with standard axioms, up through Proposition 3:

1. **Semialgebraicity of expressions with square roots and guard tests**:
   `isSemialgebraicMap_sqrt`, `Expr.isSemialgebraicMap_dsem`, `isSemialgebraic_setOf_expr_lt_zero`,
   `Expr.liftJoint`, `isSemialgebraic_setOf_expr_sub_jointThreshold_lt_zero`, and
   `Test.isSemialgebraic_dsem`.
2. **Single-step square-root elimination, counterexamples, and repaired root-free decomposition**:
   `sqrtAffineLtZeroSet`, `sqrtAffineLtZeroNonnegSet`, `paperSqrtElimSet`, `algoRemoveRootsSet`,
   the sound inclusion `paperSqrtElimSet_subset`, explicit counterexamples on `Fin 1 → ℝ`
   (`paperSqrtElimSet_ne_sqrtAffineLtZeroNonnegSet`, `paperSqrtElimSet_ne_of_zero_radicand`,
   `algoRemoveRootsSet_not_subset_sqrtAffineLtZeroSet`,
   `sqrtAffineLtZeroNonnegSet_not_subset_algoRemoveRootsSet`), and the exact repaired root-free
   characterizations `repairedSqrtElimNonnegSet` and `repairedSqrtElimSet`.
3. **Initial support constraints and Algorithm 1**:
   `supportBox`, `finiteSupportBox`, `isSemialgebraic_supportBox`, `sasSet`, `sasJointSet` (in
   the `TauCeti.IsCAD (k + 1)` coordinate order `(jointInput, jointThreshold)`),
   `isSemialgebraic_sasSet`, and `isSemialgebraic_sasJointSet`.
4. **Semantic correctness**:
   `psem_zeroGuard_Iio_eq_sasSet`, `tautologyTest`, `psem_Iio_eq_sasSet`,
   `measure_pi_compl_supportBox_eq_zero`, and `psem_pi_Iio_eq_sasSet`.

## Main declarations

- `Papers.arxiv_2606_24514.isSemialgebraicMap_sqrt`,
  `Papers.arxiv_2606_24514.Expr.isSemialgebraicMap_dsem`,
  `Papers.arxiv_2606_24514.isSemialgebraic_setOf_expr_lt_zero`,
  `Papers.arxiv_2606_24514.Expr.liftJoint`,
  `Papers.arxiv_2606_24514.isSemialgebraic_setOf_expr_sub_jointThreshold_lt_zero`,
  `Papers.arxiv_2606_24514.Test.isSemialgebraic_dsem`: semialgebraicity of expressions with
  radicals, sublevel sets, joint hypographs, and guard tests.
- `Papers.arxiv_2606_24514.sqrtAffineLtZeroSet`,
  `Papers.arxiv_2606_24514.sqrtAffineLtZeroNonnegSet`,
  `Papers.arxiv_2606_24514.paperSqrtElimSet`,
  `Papers.arxiv_2606_24514.algoRemoveRootsSet`,
  `Papers.arxiv_2606_24514.repairedSqrtElimNonnegSet`,
  `Papers.arxiv_2606_24514.repairedSqrtElimSet`: radical inequality sets, displayed two-branch
  sets, and repaired root-free characterizations.
- `Papers.arxiv_2606_24514.supportBox`, `Papers.arxiv_2606_24514.finiteSupportBox`,
  `Papers.arxiv_2606_24514.sasSet`, `Papers.arxiv_2606_24514.sasJointSet`: support box and
  recursive semi-algebraic set construction.
- `Papers.arxiv_2606_24514.psem_zeroGuard_Iio_eq_sasSet`,
  `Papers.arxiv_2606_24514.tautologyTest`,
  `Papers.arxiv_2606_24514.psem_Iio_eq_sasSet`,
  `Papers.arxiv_2606_24514.psem_pi_Iio_eq_sasSet`: semantic correctness of Algorithm 1.

## Source correspondence

- Section 4 (`\label{sec:algorithms}` in `sections/algorithm.tex`):
  - Initial variable support constraint (`\label{eq:initial_cond}`, line 17): `supportBox`,
    `finiteSupportBox`, `isSemialgebraic_supportBox`, `isSemialgebraic_finiteSupportBox`.
  - Algorithm 1 (`\label{algo:SAS}`, lines 20–56): `sasSet`, `sasJointSet`, `algoRemoveRootsSet`.
  - Proposition 2 (`\label{prop:sqrt_free}`, lines 59–73): `isSemialgebraicMap_sqrt`,
    `Expr.isSemialgebraicMap_dsem`, `isSemialgebraic_setOf_expr_lt_zero`,
    `Test.isSemialgebraic_dsem`, `paperSqrtElimSet`, `repairedSqrtElimNonnegSet`,
    `repairedSqrtElimSet`.
  - Proposition 3 (`\label{prop:semantic_correctness}`, lines 78–110):
    `psem_zeroGuard_Iio_eq_sasSet`, `tautologyTest`, `psem_Iio_eq_sasSet`, `psem_pi_Iio_eq_sasSet`.

## Formalization Notes

- In the proof of Proposition 2 (`sections/algorithm.tex`, lines 66–70), the displayed single-step
  square-root elimination equality decomposes `{x ∈ ℝ^k | √(e₁(x)) · e₂(x) + e₃(x) < 0}` into two
  strict-sign branches (`e₁ > 0 ∧ e₂ > 0 ∧ e₃ < 0 ∧ e₁ e₂² < e₃²` and
  `e₁ > 0 ∧ e₂ < 0 ∧ e₃ > 0 ∧ e₁ e₂² > e₃²`). This two-branch union is a sound subset of the
  target set (`paperSqrtElimSet_subset`), so Proposition 2 itself
  (`isSemialgebraic_setOf_expr_lt_zero`) holds as stated, but the displayed set equality omits the
  quadrant `e₁ > 0 ∧ e₂ < 0 ∧ e₃ < 0` (where both `√(e₁(x)) · e₂(x) < 0` and `e₃(x) < 0`, so the
  sum is unconditionally negative; see `paperSqrtElimSet_ne_sqrtAffineLtZeroNonnegSet` for
  `e₁(x) = x₀, e₂(x) = -1, e₃(x) = -1` at `x₀ = 1`) as well as the boundary cases `e₁ = 0`,
  `e₂ = 0`, `e₃ = 0` (`paperSqrtElimSet_ne_of_zero_radicand`).
- In Algorithm 1 `RemoveRoots` (`sections/algorithm.tex`, lines 46–47), the sign guards `e₃ < 0`
  and `e₃ > 0` are omitted from `I1` and `I2`, which admits false positives when `e₂ > 0 ∧ e₃ > 0`
  and omits solutions when `e₂ < 0 ∧ e₃ < 0` (`algoRemoveRootsSet_not_subset_sqrtAffineLtZeroSet`,
  `sqrtAffineLtZeroNonnegSet_not_subset_algoRemoveRootsSet`).
- The exact root-free equivalence is given by `repairedSqrtElimNonnegSet` and `repairedSqrtElimSet`
  (`sqrtAffineLtZeroNonnegSet_eq_repairedSqrtElimNonnegSet`,
  `sqrtAffineLtZeroSet_eq_repairedSqrtElimSet`).
-/

public section

open Function MeasureTheory MvPolynomial Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

variable {k : ℕ}

/-! ### Semialgebraicity of expressions with square roots and guard tests -/

/-- The real square root map `x₀ ↦ √x₀` on `Fin 1 → ℝ` (with `√x₀ = 0` for `x₀ ≤ 0`) is a
semialgebraic map. -/
theorem isSemialgebraicMap_sqrt :
    TauCeti.IsSemialgebraicMap (fun x : Fin 1 → ℝ ↦ fun _ : Unit ↦ Real.sqrt (x 0)) := by
  rw [TauCeti.isSemialgebraicMap_def]
  have hgraph :
      Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          Set.univ.graphOn (fun x : Fin 1 → ℝ ↦ fun _ : Unit ↦ Real.sqrt (x 0)) =
        ({z : Fin 1 ⊕ Unit → ℝ | MvPolynomial.eval z (MvPolynomial.X (.inl 0)) ≤ 0} ∩
          {z : Fin 1 ⊕ Unit → ℝ | MvPolynomial.eval z (MvPolynomial.X (.inr ())) = 0}) ∪
        ({z : Fin 1 ⊕ Unit → ℝ | 0 < MvPolynomial.eval z (MvPolynomial.X (.inl 0))} ∩
          ({z : Fin 1 ⊕ Unit → ℝ | 0 ≤ MvPolynomial.eval z (MvPolynomial.X (.inr ()))} ∩
            {z : Fin 1 ⊕ Unit → ℝ |
              MvPolynomial.eval z
                (MvPolynomial.X (.inr ()) ^ 2 - MvPolynomial.X (.inl 0)) = 0})) := by
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, Function.comp_apply, true_and, mem_union, mem_inter_iff, mem_ofPred_eq,
      eval_X, map_sub, map_pow, sub_eq_zero]
    rcases le_or_gt (z (.inl 0)) 0 with hle | hgt
    · have hnot : ¬ (0 < z (.inl 0)) := not_lt.mpr hle
      simp [hle, hnot, Real.sqrt_eq_zero_of_nonpos hle, eq_comm]
    · have hnot : ¬ (z (.inl 0) ≤ 0) := not_le.mpr hgt
      simp only [hnot, false_and, hgt, true_and, false_or]
      refine ⟨fun h ↦ ⟨h ▸ Real.sqrt_nonneg _, by rw [← h, Real.sq_sqrt hgt.le]⟩,
        fun ⟨hy, hsq⟩ ↦ by rw [← hsq, Real.sqrt_sq hy]⟩
  rw [hgraph]
  exact ((TauCeti.isSemialgebraic_eval_nonpos _).inter
    (TauCeti.isSemialgebraic_eval_eq_zero _)).union
    ((TauCeti.isSemialgebraic_eval_pos _).inter
      ((TauCeti.isSemialgebraic_eval_nonneg _).inter
        (TauCeti.isSemialgebraic_eval_eq_zero _)))

/-- Deterministic evaluation `e.dsem` of any expression `e : Expr k` (including division and
square roots) defines a semialgebraic map `(Fin k → ℝ) → (Unit → ℝ)`. -/
theorem Expr.isSemialgebraicMap_dsem (e : Expr k) :
    TauCeti.IsSemialgebraicMap (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e.dsem x) := by
  induction e with
  | var i =>
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (Expr.var i).dsem x) =
        (fun x : Fin k → ℝ ↦ fun _ : Unit ↦
          MvPolynomial.eval x (MvPolynomial.X i : MvPolynomial (Fin k) ℝ)) := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraicMap_eval
      (fun _ : Unit ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℝ))
  | const c =>
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (Expr.const c).dsem x) =
        (fun _ : Fin k → ℝ ↦ fun _ : Unit ↦ c) := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraicMap_const (fun _ : Unit ↦ c)
  | add e₁ e₂ ih₁ ih₂ =>
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (e₁.add e₂).dsem x) =
        (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₁.dsem x) +
          (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₂.dsem x) := by
      ext x
      simp
    rw [h]
    exact ih₁.add ih₂
  | sub e₁ e₂ ih₁ ih₂ =>
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (e₁.sub e₂).dsem x) =
        (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₁.dsem x) -
          (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₂.dsem x) := by
      ext x
      simp
    rw [h]
    exact ih₁.sub ih₂
  | mul e₁ e₂ ih₁ ih₂ =>
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (e₁.mul e₂).dsem x) =
        (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₁.dsem x) *
          (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e₂.dsem x) := by
      ext x
      simp
    rw [h]
    exact ih₁.mul ih₂
  | div e₁ e₂ ih₁ ih₂ =>
    let pair : (Fin k → ℝ) → (Fin 2 → ℝ) := fun x ↦ Fin.cons (e₁.dsem x) (fun _ ↦ e₂.dsem x)
    have hpair : TauCeti.IsSemialgebraicMap pair := by
      rw [← TauCeti.isSemialgebraicOn_univ]
      refine TauCeti.IsSemialgebraicOn.pi TauCeti.isSemialgebraic_univ fun i ↦ ?_
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · simpa [pair] using TauCeti.isSemialgebraicOn_univ.mpr ih₁
      · simpa [pair] using TauCeti.isSemialgebraicOn_univ.mpr ih₂
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ (e₁.div e₂).dsem x) =
        (fun z : Fin 2 → ℝ ↦ fun _ : Unit ↦ z 0 / z 1) ∘ pair := by
      ext x
      simp [pair]
    rw [h]
    exact isSemialgebraicMap_div.comp hpair
  | sqrt e ih =>
    let single : (Fin k → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ e.dsem x
    have hsingle : TauCeti.IsSemialgebraicMap single := by
      rw [← TauCeti.isSemialgebraicOn_univ]
      refine TauCeti.IsSemialgebraicOn.pi TauCeti.isSemialgebraic_univ fun _ ↦ ?_
      simpa [single] using TauCeti.isSemialgebraicOn_univ.mpr ih
    have h : (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e.sqrt.dsem x) =
        (fun z : Fin 1 → ℝ ↦ fun _ : Unit ↦ Real.sqrt (z 0)) ∘ single := by
      ext x
      simp [single]
    rw [h]
    exact isSemialgebraicMap_sqrt.comp hsingle

/-- For every expression `e(X₁, …, Xₖ)` constructed from the program syntax, the strict negativity
region `{x ∈ ℝ^k | e.dsem x < 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_lt_zero (e : Expr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.dsem x < 0} := by
  simpa using e.isSemialgebraicMap_dsem.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_neg (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For every expression `e(X₁, …, Xₖ)` constructed from the program syntax, the zero locus
`{x ∈ ℝ^k | e.dsem x = 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_eq_zero (e : Expr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.dsem x = 0} := by
  simpa using e.isSemialgebraicMap_dsem.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_eq_zero (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For every expression `e(X₁, …, Xₖ)` constructed from the program syntax, the strict positivity
region `{x ∈ ℝ^k | 0 < e.dsem x}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_pos (e : Expr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | 0 < e.dsem x} := by
  simpa using e.isSemialgebraicMap_dsem.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For every expression `e(X₁, …, Xₖ)` constructed from the program syntax, the nonpositivity
region `{x ∈ ℝ^k | e.dsem x ≤ 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_le_zero (e : Expr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.dsem x ≤ 0} := by
  simpa using e.isSemialgebraicMap_dsem.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_nonpos (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For every expression `e(X₁, …, Xₖ)` and threshold `t ∈ ℝ`, the strict sublevel set
`{x ∈ ℝ^k | e.dsem x - t < 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_sub_lt_zero (e : Expr k) (t : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.dsem x - t < 0} := by
  have h : {x : Fin k → ℝ | e.dsem x - t < 0} =
      {x : Fin k → ℝ | (e.sub (.const t)).dsem x < 0} := by
    ext x
    simp
  rw [h]
  exact isSemialgebraic_setOf_expr_lt_zero (e.sub (.const t))

/-- For every expression `e(X₁, …, Xₖ)` and threshold `t ∈ ℝ`, the strict sublevel set
`{x ∈ ℝ^k | e.dsem x < t}` is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_lt (e : Expr k) (t : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.dsem x < t} := by
  simpa [sub_lt_zero] using isSemialgebraic_setOf_expr_sub_lt_zero e t

/-- Lift of an expression `e : Expr k` in `(x₀, …, xₖ₋₁)` to an expression in
`y : Fin (k + 1) → ℝ` matching the `TauCeti.IsCAD (k + 1)` coordinate order of `jointInput`,
mapping variable `i` to `(Fin.rev i).castSucc`. -/
def Expr.liftJoint : Expr k → Expr (k + 1)
  | .var i => .var (Fin.rev i).castSucc
  | .const c => .const c
  | .add e₁ e₂ => .add e₁.liftJoint e₂.liftJoint
  | .sub e₁ e₂ => .sub e₁.liftJoint e₂.liftJoint
  | .mul e₁ e₂ => .mul e₁.liftJoint e₂.liftJoint
  | .div e₁ e₂ => .div e₁.liftJoint e₂.liftJoint
  | .sqrt e => .sqrt e.liftJoint

/-- Explicit definitional formula for `Expr.liftJoint`. -/
theorem Expr.liftJoint_def (e : Expr k) :
    e.liftJoint =
      match e with
      | .var i => .var (Fin.rev i).castSucc
      | .const c => .const c
      | .add e₁ e₂ => .add e₁.liftJoint e₂.liftJoint
      | .sub e₁ e₂ => .sub e₁.liftJoint e₂.liftJoint
      | .mul e₁ e₂ => .mul e₁.liftJoint e₂.liftJoint
      | .div e₁ e₂ => .div e₁.liftJoint e₂.liftJoint
      | .sqrt e => .sqrt e.liftJoint := by
  cases e <;> rfl

/-- Evaluating `e.liftJoint` at `y : Fin (k + 1) → ℝ` evaluates `e` at `jointInput y`. -/
@[simp, grind =]
theorem Expr.dsem_liftJoint (e : Expr k) (y : Fin (k + 1) → ℝ) :
    e.liftJoint.dsem y = e.dsem (jointInput y) := by
  induction e with
  | var i => simp [liftJoint, jointInput_def]
  | const c => simp [liftJoint]
  | add _ _ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | sub _ _ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | div _ _ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | sqrt _ ih => simp [liftJoint, ih]

/-- For every expression `e : Expr k`, the joint strict sublevel hypograph
`{y ∈ ℝ^(k + 1) | e.dsem (jointInput y) - jointThreshold y < 0}` in the `TauCeti.IsCAD (k + 1)`
coordinate order is semialgebraic. -/
theorem isSemialgebraic_setOf_expr_sub_jointThreshold_lt_zero (e : Expr k) :
    TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ | e.dsem (jointInput y) - jointThreshold y < 0} := by
  have h : {y : Fin (k + 1) → ℝ | e.dsem (jointInput y) - jointThreshold y < 0} =
      {y : Fin (k + 1) → ℝ | (e.liftJoint.sub (.var (Fin.last k))).dsem y < 0} := by
    ext y
    simp [jointThreshold_def]
  rw [h]
  exact isSemialgebraic_setOf_expr_lt_zero (e.liftJoint.sub (.var (Fin.last k)))

/-- Every boolean guard test `B : Test k` defines a semialgebraic subset `B.dsem ⊆ ℝ^k`. -/
theorem Test.isSemialgebraic_dsem (B : Test k) :
    TauCeti.IsSemialgebraic B.dsem := by
  induction B with
  | gtZero e =>
    rw [Test.dsem_gtZero]
    exact isSemialgebraic_setOf_expr_pos e
  | not _ ih =>
    rw [Test.dsem_not]
    exact ih.compl
  | and _ _ ih₁ ih₂ =>
    rw [Test.dsem_and]
    exact ih₁.inter ih₂
  | or _ _ ih₁ ih₂ =>
    rw [Test.dsem_or]
    exact ih₁.union ih₂

/-! ### Single-step square-root elimination, counterexamples, and repaired decomposition -/

/-- The radical inequality locus `{x ∈ ℝ^k | √(e₁(x)) · e₂(x) + e₃(x) < 0}` in canonical form. -/
def sqrtAffineLtZeroSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {x | Real.sqrt (e₁ x) * e₂ x + e₃ x < 0}

/-- Explicit definitional formula for `sqrtAffineLtZeroSet`. -/
theorem sqrtAffineLtZeroSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    sqrtAffineLtZeroSet e₁ e₂ e₃ = {x | Real.sqrt (e₁ x) * e₂ x + e₃ x < 0} := by
  unfold sqrtAffineLtZeroSet; rfl

/-- Membership in `sqrtAffineLtZeroSet`. -/
@[simp, grind =]
theorem mem_sqrtAffineLtZeroSet {e₁ e₂ e₃ : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ} :
    x ∈ sqrtAffineLtZeroSet e₁ e₂ e₃ ↔ Real.sqrt (e₁ x) * e₂ x + e₃ x < 0 := by
  unfold sqrtAffineLtZeroSet; rfl

/-- The radical inequality locus restricted to the domain of non-negative radicands
`{x ∈ ℝ^k | 0 ≤ e₁(x) ∧ √(e₁(x)) · e₂(x) + e₃(x) < 0}`. -/
def sqrtAffineLtZeroNonnegSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {x | 0 ≤ e₁ x ∧ Real.sqrt (e₁ x) * e₂ x + e₃ x < 0}

/-- Explicit definitional formula for `sqrtAffineLtZeroNonnegSet`. -/
theorem sqrtAffineLtZeroNonnegSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    sqrtAffineLtZeroNonnegSet e₁ e₂ e₃ =
      {x | 0 ≤ e₁ x ∧ Real.sqrt (e₁ x) * e₂ x + e₃ x < 0} := by
  unfold sqrtAffineLtZeroNonnegSet; rfl

/-- Membership in `sqrtAffineLtZeroNonnegSet`. -/
@[simp, grind =]
theorem mem_sqrtAffineLtZeroNonnegSet {e₁ e₂ e₃ : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ} :
    x ∈ sqrtAffineLtZeroNonnegSet e₁ e₂ e₃ ↔
      0 ≤ e₁ x ∧ Real.sqrt (e₁ x) * e₂ x + e₃ x < 0 := by
  unfold sqrtAffineLtZeroNonnegSet; rfl

/-- The two-branch root-free set displayed in the proof of square-root elimination:
`{x | e₁ > 0 ∧ e₂ > 0 ∧ e₃ < 0 ∧ e₁ e₂² < e₃²} ∪
 {x | e₁ > 0 ∧ e₂ < 0 ∧ e₃ > 0 ∧ e₁ e₂² > e₃²}`. -/
def paperSqrtElimSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {x | 0 < e₁ x ∧ 0 < e₂ x ∧ e₃ x < 0 ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2} ∪
    {x | 0 < e₁ x ∧ e₂ x < 0 ∧ 0 < e₃ x ∧ e₁ x * (e₂ x) ^ 2 > (e₃ x) ^ 2}

/-- Explicit definitional formula for `paperSqrtElimSet`. -/
theorem paperSqrtElimSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    paperSqrtElimSet e₁ e₂ e₃ =
      {x | 0 < e₁ x ∧ 0 < e₂ x ∧ e₃ x < 0 ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2} ∪
        {x | 0 < e₁ x ∧ e₂ x < 0 ∧ 0 < e₃ x ∧ e₁ x * (e₂ x) ^ 2 > (e₃ x) ^ 2} := by
  unfold paperSqrtElimSet; rfl

/-- The two-branch root-free set defined in the pseudocode of `RemoveRoots` (omitting the sign
constraints on `e₃`):
`{x | e₁ > 0 ∧ e₂ > 0 ∧ e₁ e₂² < e₃²} ∪ {x | e₁ > 0 ∧ e₂ < 0 ∧ e₁ e₂² > e₃²}`. -/
def algoRemoveRootsSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {x | 0 < e₁ x ∧ 0 < e₂ x ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2} ∪
    {x | 0 < e₁ x ∧ e₂ x < 0 ∧ e₁ x * (e₂ x) ^ 2 > (e₃ x) ^ 2}

/-- Explicit definitional formula for `algoRemoveRootsSet`. -/
theorem algoRemoveRootsSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    algoRemoveRootsSet e₁ e₂ e₃ =
      {x | 0 < e₁ x ∧ 0 < e₂ x ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2} ∪
        {x | 0 < e₁ x ∧ e₂ x < 0 ∧ e₁ x * (e₂ x) ^ 2 > (e₃ x) ^ 2} := by
  unfold algoRemoveRootsSet; rfl

/-- Soundness of the displayed two-branch union `paperSqrtElimSet`: every point in
`paperSqrtElimSet e₁ e₂ e₃` satisfies `0 ≤ e₁ x` and `√(e₁(x)) · e₂(x) + e₃(x) < 0`. -/
theorem paperSqrtElimSet_subset (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    paperSqrtElimSet e₁ e₂ e₃ ⊆ sqrtAffineLtZeroNonnegSet e₁ e₂ e₃ := by
  rintro x (⟨he₁, he₂, he₃, hsq⟩ | ⟨he₁, he₂, he₃, hsq⟩)
  · refine ⟨he₁.le, ?_⟩
    have h1 : (Real.sqrt (e₁ x) * e₂ x) ^ 2 < (-e₃ x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt he₁.le, neg_sq]
      exact hsq
    have h2 : Real.sqrt (e₁ x) * e₂ x < -e₃ x :=
      lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
    linarith
  · refine ⟨he₁.le, ?_⟩
    have h1 : (e₃ x) ^ 2 < (Real.sqrt (e₁ x) * (-e₂ x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt he₁.le, neg_sq]
      exact hsq
    have h2 : e₃ x < Real.sqrt (e₁ x) * (-e₂ x) :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) h1
    linarith

/-- Every point in `paperSqrtElimSet e₁ e₂ e₃` lies in `sqrtAffineLtZeroSet e₁ e₂ e₃`. -/
theorem paperSqrtElimSet_subset_sqrtAffineLtZeroSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    paperSqrtElimSet e₁ e₂ e₃ ⊆ sqrtAffineLtZeroSet e₁ e₂ e₃ :=
  fun _ hx ↦ (paperSqrtElimSet_subset e₁ e₂ e₃ hx).2

/-- Counterexample showing that `paperSqrtElimSet` is a strict subset of
`sqrtAffineLtZeroNonnegSet` even when `e₁(x) > 0`: for `e₁(x) = x₀`, `e₂(x) = -1`, `e₃(x) = -1`
(representing `-√X₁ - 1 < 0`), the point `x₀ = 1` satisfies `e₁(x) = 1 > 0` and
`√1 · (-1) + (-1) = -2 < 0`, but does not belong to `paperSqrtElimSet` because both `e₂(x) < 0`
and `e₃(x) < 0`. -/
theorem paperSqrtElimSet_ne_sqrtAffineLtZeroNonnegSet :
    paperSqrtElimSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -1) ≠
      sqrtAffineLtZeroNonnegSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -1) := by
  intro hEq
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₀_in :
      x₀ ∈ sqrtAffineLtZeroNonnegSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -1) := by
    simp [sqrtAffineLtZeroNonnegSet, x₀]
  have hx₀_out :
      x₀ ∉ paperSqrtElimSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -1) := by
    simp [paperSqrtElimSet, x₀]
  exact hx₀_out (hEq.symm ▸ hx₀_in)

/-- Counterexample for the root-free boundary case `e₁ = 0`: when `e₁(x) = 0`, `e₂(x) = 1`, and
`e₃(x) = -1`, `sqrtAffineLtZeroNonnegSet e₁ e₂ e₃ = Set.univ` whereas
`paperSqrtElimSet e₁ e₂ e₃ = ∅`. -/
theorem paperSqrtElimSet_ne_of_zero_radicand :
    paperSqrtElimSet (fun _ : Fin 1 → ℝ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) = ∅ ∧
      sqrtAffineLtZeroNonnegSet (fun _ : Fin 1 → ℝ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) =
        Set.univ := by
  refine ⟨?_, ?_⟩
  · ext x
    simp [paperSqrtElimSet]
  · ext x
    simp [sqrtAffineLtZeroNonnegSet]

/-- Counterexample showing that `algoRemoveRootsSet` (which omits `e₃ < 0` in branch `I1`) is not
contained in `sqrtAffineLtZeroSet`: for `e₁(x) = x₀`, `e₂(x) = 1`, `e₃(x) = 2` (representing
`√X₁ + 2 < 0`), the point `x₀ = 1` lies in `algoRemoveRootsSet` (since `1 > 0 ∧ 1 > 0 ∧ 1 < 4`)
even though `√1 · 1 + 2 = 3 ≮ 0`. -/
theorem algoRemoveRootsSet_not_subset_sqrtAffineLtZeroSet :
    ¬ (algoRemoveRootsSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 2) ⊆
        sqrtAffineLtZeroSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 2)) := by
  intro hsub
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₀_in :
      x₀ ∈ algoRemoveRootsSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 2) := by
    left
    simp [x₀]
  have hx₀_out :
      x₀ ∉ sqrtAffineLtZeroSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 2) := by
    simp [sqrtAffineLtZeroSet, x₀]
    norm_num
  exact hx₀_out (hsub hx₀_in)

/-- Counterexample showing that `sqrtAffineLtZeroNonnegSet` is not contained in
`algoRemoveRootsSet`: for `e₁(x) = x₀`, `e₂(x) = -1`, `e₃(x) = -2` (representing
`-√X₁ - 2 < 0`), the point `x₀ = 1` satisfies `e₁(x) = 1 > 0` and `√1 · (-1) + (-2) = -3 < 0`,
yet `x₀ ∉ algoRemoveRootsSet` because `1 · (-1)² = 1 ≯ 4 = (-2)²`. -/
theorem sqrtAffineLtZeroNonnegSet_not_subset_algoRemoveRootsSet :
    ¬ (sqrtAffineLtZeroNonnegSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -2) ⊆
        algoRemoveRootsSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -2)) := by
  intro hsub
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₀_in :
      x₀ ∈ sqrtAffineLtZeroNonnegSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -2) := by
    simp [sqrtAffineLtZeroNonnegSet, x₀]
    norm_num
  have hx₀_out :
      x₀ ∉ algoRemoveRootsSet (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ -1) (fun _ ↦ -2) := by
    simp [algoRemoveRootsSet, x₀]
  exact hx₀_out (hsub hx₀_in)

/-- Repaired root-free decomposition of `{x ∈ ℝ^k | 0 ≤ e₁(x) ∧ √(e₁(x)) · e₂(x) + e₃(x) < 0}`
into three polynomial-inequality branches according to the signs of `e₂(x)` and `e₃(x)`. -/
def repairedSqrtElimNonnegSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {x | 0 ≤ e₁ x ∧
    ((0 ≤ e₂ x ∧ e₃ x < 0 ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2) ∨
      (e₂ x < 0 ∧ e₃ x < 0) ∨
      (e₂ x < 0 ∧ 0 ≤ e₃ x ∧ (e₃ x) ^ 2 < e₁ x * (e₂ x) ^ 2))}

/-- Explicit definitional formula for `repairedSqrtElimNonnegSet`. -/
theorem repairedSqrtElimNonnegSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    repairedSqrtElimNonnegSet e₁ e₂ e₃ =
      {x | 0 ≤ e₁ x ∧
        ((0 ≤ e₂ x ∧ e₃ x < 0 ∧ e₁ x * (e₂ x) ^ 2 < (e₃ x) ^ 2) ∨
          (e₂ x < 0 ∧ e₃ x < 0) ∨
          (e₂ x < 0 ∧ 0 ≤ e₃ x ∧ (e₃ x) ^ 2 < e₁ x * (e₂ x) ^ 2))} := by
  unfold repairedSqrtElimNonnegSet; rfl

/-- Repaired root-free decomposition of `{x ∈ ℝ^k | √(e₁(x)) · e₂(x) + e₃(x) < 0}` across all
real values of `e₁(x)` (under `Real.sqrt` totalized to `0` on `(-∞, 0)`). -/
def repairedSqrtElimSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  repairedSqrtElimNonnegSet e₁ e₂ e₃ ∪ {x | e₁ x < 0 ∧ e₃ x < 0}

/-- Explicit definitional formula for `repairedSqrtElimSet`. -/
theorem repairedSqrtElimSet_def (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    repairedSqrtElimSet e₁ e₂ e₃ =
      repairedSqrtElimNonnegSet e₁ e₂ e₃ ∪ {x | e₁ x < 0 ∧ e₃ x < 0} := by
  unfold repairedSqrtElimSet; rfl

private lemma sqrt_mul_add_lt_zero_iff_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a * b + c < 0 ↔
      (0 ≤ b ∧ c < 0 ∧ a * b ^ 2 < c ^ 2) ∨
        (b < 0 ∧ c < 0) ∨
        (b < 0 ∧ 0 ≤ c ∧ c ^ 2 < a * b ^ 2) := by
  have hsqrt : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  constructor
  · intro hlt
    rcases le_or_gt 0 b with hb | hb
    · left
      have hprod : 0 ≤ Real.sqrt a * b := mul_nonneg hsqrt hb
      have hc : c < 0 := by linarith
      refine ⟨hb, hc, ?_⟩
      have hlt' : |Real.sqrt a * b| < |-c| := by
        rw [abs_of_nonneg hprod, abs_of_nonneg (by linarith)]
        linarith
      have hsq : (Real.sqrt a * b) ^ 2 < (-c) ^ 2 := sq_lt_sq.mpr hlt'
      rwa [mul_pow, Real.sq_sqrt ha, neg_sq] at hsq
    · right
      rcases lt_or_ge c 0 with hc | hc
      · exact Or.inl ⟨hb, hc⟩
      · right
        refine ⟨hb, hc, ?_⟩
        have hprod : 0 ≤ Real.sqrt a * (-b) := mul_nonneg hsqrt (by linarith)
        have hlt' : |c| < |Real.sqrt a * (-b)| := by
          rw [abs_of_nonneg hc, abs_of_nonneg hprod]
          linarith
        have hsq : c ^ 2 < (Real.sqrt a * (-b)) ^ 2 := sq_lt_sq.mpr hlt'
        rwa [mul_pow, Real.sq_sqrt ha, neg_sq] at hsq
  · rintro (⟨_, hc, hsq⟩ | ⟨hb, hc⟩ | ⟨hb, _, hsq⟩)
    · have h1 : (Real.sqrt a * b) ^ 2 < (-c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, neg_sq]
        exact hsq
      have h2 : Real.sqrt a * b < -c := lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
      linarith
    · have hprod : Real.sqrt a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsqrt hb.le
      linarith
    · have h1 : c ^ 2 < (Real.sqrt a * (-b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, neg_sq]
        exact hsq
      have h2 : c < Real.sqrt a * (-b) :=
        lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hsqrt (by linarith)) h1
      linarith

/-- On the domain of non-negative radicands `0 ≤ e₁(x)`, the radical inequality locus
`sqrtAffineLtZeroNonnegSet e₁ e₂ e₃` equals the three-branch root-free decomposition
`repairedSqrtElimNonnegSet e₁ e₂ e₃`. -/
theorem sqrtAffineLtZeroNonnegSet_eq_repairedSqrtElimNonnegSet
    (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    sqrtAffineLtZeroNonnegSet e₁ e₂ e₃ = repairedSqrtElimNonnegSet e₁ e₂ e₃ := by
  ext x
  simp only [sqrtAffineLtZeroNonnegSet, repairedSqrtElimNonnegSet, mem_ofPred_eq]
  exact and_congr_right fun hx ↦ sqrt_mul_add_lt_zero_iff_of_nonneg hx

/-- Across all real values of `e₁(x)` (with `Real.sqrt` totalized to `0` on `(-∞, 0)`), the radical
inequality locus `sqrtAffineLtZeroSet e₁ e₂ e₃` equals `repairedSqrtElimSet e₁ e₂ e₃`. -/
theorem sqrtAffineLtZeroSet_eq_repairedSqrtElimSet (e₁ e₂ e₃ : (Fin k → ℝ) → ℝ) :
    sqrtAffineLtZeroSet e₁ e₂ e₃ = repairedSqrtElimSet e₁ e₂ e₃ := by
  ext x
  rw [repairedSqrtElimSet, ← sqrtAffineLtZeroNonnegSet_eq_repairedSqrtElimNonnegSet]
  simp only [sqrtAffineLtZeroSet, sqrtAffineLtZeroNonnegSet, mem_union, mem_ofPred_eq]
  rcases le_or_gt 0 (e₁ x) with hge | hlt
  · have hnot : ¬ (e₁ x < 0) := not_lt.mpr hge
    simp [hge, hnot]
  · have hnot : ¬ (0 ≤ e₁ x) := not_le.mpr hlt
    simp [hlt, hnot, Real.sqrt_eq_zero_of_nonpos hlt.le]

/-! ### Initial variable support constraints and recursive semi-algebraic set construction -/

/-- The initial variable support box
`S = {x ∈ ℝ^k | ∀ i, aᵢ < xᵢ ∧ xᵢ < bᵢ}` with extended-real endpoints
`aᵢ, bᵢ ∈ ℝ ∪ {-∞, ∞}` (`EReal`). -/
def supportBox (a b : Fin k → EReal) : Set (Fin k → ℝ) :=
  {x | ∀ i, a i < (x i : EReal) ∧ (x i : EReal) < b i}

/-- Explicit definitional formula for `supportBox`. -/
theorem supportBox_def (a b : Fin k → EReal) :
    supportBox a b = {x | ∀ i, a i < (x i : EReal) ∧ (x i : EReal) < b i} := by
  unfold supportBox; rfl

/-- Membership in `supportBox`. -/
@[simp, grind =]
theorem mem_supportBox {a b : Fin k → EReal} {x : Fin k → ℝ} :
    x ∈ supportBox a b ↔ ∀ i, a i < (x i : EReal) ∧ (x i : EReal) < b i := by
  unfold supportBox; rfl

/-- The initial variable support box `{x ∈ ℝ^k | ∀ i, aᵢ < xᵢ ∧ xᵢ < bᵢ}` with finite real
endpoints `aᵢ, bᵢ ∈ ℝ`. -/
def finiteSupportBox (a b : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- Explicit definitional formula for `finiteSupportBox`. -/
theorem finiteSupportBox_def (a b : Fin k → ℝ) :
    finiteSupportBox a b = {x | ∀ i, a i < x i ∧ x i < b i} := by
  unfold finiteSupportBox; rfl

/-- Membership in `finiteSupportBox`. -/
@[simp, grind =]
theorem mem_finiteSupportBox {a b : Fin k → ℝ} {x : Fin k → ℝ} :
    x ∈ finiteSupportBox a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  unfold finiteSupportBox; rfl

/-- Coercing finite real endpoints `a, b : Fin k → ℝ` into `EReal` identifies `supportBox` with
`finiteSupportBox`. -/
@[simp]
theorem supportBox_coe_eq_finiteSupportBox (a b : Fin k → ℝ) :
    supportBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) = finiteSupportBox a b := by
  ext x
  simp [supportBox, finiteSupportBox]

private lemma isSemialgebraic_ereal_lt_coord (c : EReal) (i : Fin k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | c < (x i : EReal)} := by
  induction c using EReal.rec with
  | bot =>
    have h : {x : Fin k → ℝ | (⊥ : EReal) < (x i : EReal)} = Set.univ := by
      ext x
      simp [EReal.bot_lt_coe]
    rw [h]
    exact TauCeti.isSemialgebraic_univ
  | coe r =>
    have h : {x : Fin k → ℝ | (r : EReal) < (x i : EReal)} =
        {x : Fin k → ℝ | MvPolynomial.eval x (MvPolynomial.C r) <
          MvPolynomial.eval x (MvPolynomial.X i)} := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraic_eval_lt (MvPolynomial.C r) (MvPolynomial.X i)
  | top =>
    have h : {x : Fin k → ℝ | (⊤ : EReal) < (x i : EReal)} = ∅ := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraic_empty

private lemma isSemialgebraic_coord_lt_ereal (c : EReal) (i : Fin k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | (x i : EReal) < c} := by
  induction c using EReal.rec with
  | bot =>
    have h : {x : Fin k → ℝ | (x i : EReal) < (⊥ : EReal)} = ∅ := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraic_empty
  | coe r =>
    have h : {x : Fin k → ℝ | (x i : EReal) < (r : EReal)} =
        {x : Fin k → ℝ | MvPolynomial.eval x (MvPolynomial.X i) <
          MvPolynomial.eval x (MvPolynomial.C r)} := by
      ext x
      simp
    rw [h]
    exact TauCeti.isSemialgebraic_eval_lt (MvPolynomial.X i) (MvPolynomial.C r)
  | top =>
    have h : {x : Fin k → ℝ | (x i : EReal) < (⊤ : EReal)} = Set.univ := by
      ext x
      simp [EReal.coe_lt_top]
    rw [h]
    exact TauCeti.isSemialgebraic_univ

/-- For any extended-real lower and upper bounds `a, b : Fin k → EReal`, the initial support box
`supportBox a b` is semialgebraic. -/
theorem isSemialgebraic_supportBox (a b : Fin k → EReal) :
    TauCeti.IsSemialgebraic (supportBox a b) := by
  have h : supportBox a b =
      ⋂ i : Fin k, ({x : Fin k → ℝ | a i < (x i : EReal)} ∩
        {x : Fin k → ℝ | (x i : EReal) < b i}) := by
    ext x
    simp [supportBox]
  rw [h]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦
    (isSemialgebraic_ereal_lt_coord (a i) i).inter (isSemialgebraic_coord_lt_ereal (b i) i)

/-- For any finite real lower and upper bounds `a, b : Fin k → ℝ`, the support box
`finiteSupportBox a b` is semialgebraic. -/
theorem isSemialgebraic_finiteSupportBox (a b : Fin k → ℝ) :
    TauCeti.IsSemialgebraic (finiteSupportBox a b) := by
  rw [← supportBox_coe_eq_finiteSupportBox]
  exact isSemialgebraic_supportBox _ _

/-- The initial support box `supportBox a b` is Borel measurable. -/
@[measurability]
theorem measurableSet_supportBox (a b : Fin k → EReal) :
    MeasurableSet (supportBox a b) :=
  isSemialgebraic_measurableSet (isSemialgebraic_supportBox a b)

/-- The finite support box `finiteSupportBox a b` is Borel measurable. -/
@[measurability]
theorem measurableSet_finiteSupportBox (a b : Fin k → ℝ) :
    MeasurableSet (finiteSupportBox a b) :=
  isSemialgebraic_measurableSet (isSemialgebraic_finiteSupportBox a b)

/-- Recursive construction `SAS(p, S)` of the semi-algebraic input set associated with computing
the output CDF of program `p` at threshold `t ∈ ℝ` given precondition set `S ⊆ ℝ^k`. -/
def sasSet : Prog k → Set (Fin k → ℝ) → ℝ → Set (Fin k → ℝ)
  | .expr e, S, t => S ∩ {x | e.dsem x - t < 0}
  | .ite B p₁ p₂, S, t => sasSet p₁ (B.dsem ∩ S) t ∪ sasSet p₂ ((B.dsem)ᶜ ∩ S) t

/-- Explicit definitional formula for `sasSet`. -/
theorem sasSet_def (p : Prog k) (S : Set (Fin k → ℝ)) (t : ℝ) :
    sasSet p S t =
      match p with
      | .expr e => S ∩ {x | e.dsem x - t < 0}
      | .ite B p₁ p₂ => sasSet p₁ (B.dsem ∩ S) t ∪ sasSet p₂ ((B.dsem)ᶜ ∩ S) t := by
  cases p <;> rfl

/-- Base case of `sasSet` on an expression program `Prog.expr e`. -/
@[simp, grind =]
theorem sasSet_expr (e : Expr k) (S : Set (Fin k → ℝ)) (t : ℝ) :
    sasSet (.expr e) S t = S ∩ {x | e.dsem x - t < 0} := by
  unfold sasSet; rfl

/-- Recursive step of `sasSet` on a conditional program `Prog.ite B p₁ p₂`. -/
@[simp, grind =]
theorem sasSet_ite (B : Test k) (p₁ p₂ : Prog k) (S : Set (Fin k → ℝ)) (t : ℝ) :
    sasSet (.ite B p₁ p₂) S t = sasSet p₁ (B.dsem ∩ S) t ∪ sasSet p₂ ((B.dsem)ᶜ ∩ S) t :=
  sasSet_def (.ite B p₁ p₂) S t

/-- For any program `p : Prog k`, semialgebraic precondition set `S ⊆ ℝ^k`, and threshold `t ∈ ℝ`,
the constructed set `sasSet p S t` is semialgebraic. -/
theorem isSemialgebraic_sasSet (p : Prog k) {S : Set (Fin k → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (t : ℝ) :
    TauCeti.IsSemialgebraic (sasSet p S t) := by
  induction p generalizing S with
  | expr e =>
    rw [sasSet_expr]
    exact hS.inter (isSemialgebraic_setOf_expr_sub_lt_zero e t)
  | ite B p₁ p₂ ih₁ ih₂ =>
    rw [sasSet_ite]
    exact (ih₁ (B.isSemialgebraic_dsem.inter hS)).union
      (ih₂ (B.isSemialgebraic_dsem.compl.inter hS))

/-- The recursively constructed set `sasSet p S t` coincides with the intersection of the
precondition `S` and the strict sublevel set `{x ∈ ℝ^k | p.dsem x < t}` of the deterministic
program semantics. -/
theorem sasSet_eq_inter_dsem_lt (p : Prog k) (S : Set (Fin k → ℝ)) (t : ℝ) :
    sasSet p S t = S ∩ {x | p.dsem x < t} := by
  induction p generalizing S with
  | expr e =>
    ext x
    simp
  | ite B p₁ p₂ ih₁ ih₂ =>
    classical
    rw [sasSet_ite, ih₁, ih₂]
    ext x
    by_cases hx : x ∈ B.dsem <;> simp [hx]

/-- If the precondition set `S` is Borel measurable, then `sasSet p S t` is Borel measurable. -/
@[measurability]
theorem measurableSet_sasSet (p : Prog k) {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) (t : ℝ) :
    MeasurableSet (sasSet p S t) := by
  rw [sasSet_eq_inter_dsem_lt]
  exact hS.inter (p.measurable_dsem measurableSet_Iio)

/-- Recursive construction of the joint semi-algebraic subset of `ℝ^(k + 1)` in the
`TauCeti.IsCAD (k + 1)` variable ordering `(jointInput, jointThreshold)` fed to
`CylindricalAlgebraicDecomposition(InputSAS, {t, X₁, …, Xₖ})`. -/
def sasJointSet : Prog k → Set (Fin k → ℝ) → Set (Fin (k + 1) → ℝ)
  | .expr e, S => (jointInput ⁻¹' S) ∩ {y | e.dsem (jointInput y) - jointThreshold y < 0}
  | .ite B p₁ p₂, S => sasJointSet p₁ (B.dsem ∩ S) ∪ sasJointSet p₂ ((B.dsem)ᶜ ∩ S)

/-- Explicit definitional formula for `sasJointSet`. -/
theorem sasJointSet_def (p : Prog k) (S : Set (Fin k → ℝ)) :
    sasJointSet p S =
      match p with
      | .expr e => (jointInput ⁻¹' S) ∩ {y | e.dsem (jointInput y) - jointThreshold y < 0}
      | .ite B p₁ p₂ => sasJointSet p₁ (B.dsem ∩ S) ∪ sasJointSet p₂ ((B.dsem)ᶜ ∩ S) := by
  cases p <;> rfl

/-- Base case of `sasJointSet` on an expression program `Prog.expr e`. -/
@[simp, grind =]
theorem sasJointSet_expr (e : Expr k) (S : Set (Fin k → ℝ)) :
    sasJointSet (.expr e) S =
      (jointInput ⁻¹' S) ∩ {y | e.dsem (jointInput y) - jointThreshold y < 0} := by
  unfold sasJointSet; rfl

/-- Recursive step of `sasJointSet` on a conditional program `Prog.ite B p₁ p₂`. -/
@[simp, grind =]
theorem sasJointSet_ite (B : Test k) (p₁ p₂ : Prog k) (S : Set (Fin k → ℝ)) :
    sasJointSet (.ite B p₁ p₂) S =
      sasJointSet p₁ (B.dsem ∩ S) ∪ sasJointSet p₂ ((B.dsem)ᶜ ∩ S) :=
  sasJointSet_def (.ite B p₁ p₂) S

/-- Slicing `sasJointSet p S ⊆ ℝ^(k + 1)` at a fixed threshold `t ∈ ℝ` via `jointEmbed t`
recovers `sasSet p S t ⊆ ℝ^k`. -/
theorem sasSet_eq_preimage_jointEmbed_sasJointSet (p : Prog k) (S : Set (Fin k → ℝ)) (t : ℝ) :
    sasSet p S t = jointEmbed t ⁻¹' sasJointSet p S := by
  induction p generalizing S with
  | expr e =>
    ext x
    simp
  | ite B p₁ p₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, preimage_union]

/-- For any program `p : Prog k` and semialgebraic precondition set `S ⊆ ℝ^k`, the joint set
`sasJointSet p S ⊆ ℝ^(k + 1)` in `(jointInput, jointThreshold)` order is semialgebraic. -/
theorem isSemialgebraic_sasJointSet (p : Prog k) {S : Set (Fin k → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (sasJointSet p S) := by
  induction p generalizing S with
  | expr e =>
    rw [sasJointSet_expr]
    have hpre : TauCeti.IsSemialgebraic (jointInput (k := k) ⁻¹' S) := by
      have hjin : jointInput (k := k) = fun y i ↦ y (Fin.rev i).castSucc :=
        funext fun y ↦ funext (jointInput_def y)
      rw [hjin]
      exact hS.preimage_comp (fun i : Fin k ↦ (Fin.rev i).castSucc)
    exact hpre.inter (isSemialgebraic_setOf_expr_sub_jointThreshold_lt_zero e)
  | ite B p₁ p₂ ih₁ ih₂ =>
    rw [sasJointSet_ite]
    exact (ih₁ (B.isSemialgebraic_dsem.inter hS)).union
      (ih₂ (B.isSemialgebraic_dsem.compl.inter hS))

/-! ### Semantic correctness of the semi-algebraic set construction -/

private lemma measure_sasSet_inter_eq (p : Prog k) (A : Set (Fin k → ℝ))
    {ℙ : Measure (Fin k → ℝ)} {S : Set (Fin k → ℝ)} (hS : ℙ Sᶜ = 0) (t : ℝ) :
    ℙ (sasSet p (A ∩ S) t) = ℙ (sasSet p A t) := by
  rw [sasSet_eq_inter_dsem_lt, sasSet_eq_inter_dsem_lt]
  have hEq : (A ∩ S) ∩ {x : Fin k → ℝ | p.dsem x < t} =
      (A ∩ {x : Fin k → ℝ | p.dsem x < t}) \ Sᶜ := by
    ext x
    simp [and_right_comm]
  rw [hEq, measure_sdiff_null hS]

/-- Guarded inductive semantic correctness: for any program `p : Prog k`, guard test `B : Test k`,
measure `ℙ` on `ℝ^k`, support set `S` with `ℙ Sᶜ = 0`, and threshold `t ∈ ℝ`,
`⟦p⟧(z_B(ℙ))((-∞, t)) = ℙ(SAS(p, B ∧ S))`. -/
theorem psem_zeroGuard_Iio_eq_sasSet (p : Prog k) (B : Test k) (ℙ : Measure (Fin k → ℝ))
    {S : Set (Fin k → ℝ)} (hS : ℙ Sᶜ = 0) (t : ℝ) :
    p.psem (zeroGuard B ℙ) (Set.Iio t) = ℙ (sasSet p (B.dsem ∩ S) t) := by
  induction p generalizing B with
  | expr e =>
    rw [Prog.psem_expr, Expr.psem_apply _ _ measurableSet_Iio, zeroGuard_apply,
      measure_sasSet_inter_eq (.expr e) B.dsem hS t, sasSet_expr]
    congr 1
    ext x
    simp [and_comm]
  | ite B' p₁ p₂ ih₁ ih₂ =>
    rw [Prog.psem_ite, add_apply, zeroGuard_zeroGuard, zeroGuard_zeroGuard,
      ih₁ (B'.and B), ih₂ (B'.not.and B), Test.dsem_and, Test.dsem_and, Test.dsem_not,
      measure_sasSet_inter_eq p₁ (B'.dsem ∩ B.dsem) hS t,
      measure_sasSet_inter_eq p₂ ((B'.dsem)ᶜ ∩ B.dsem) hS t,
      measure_sasSet_inter_eq (.ite B' p₁ p₂) B.dsem hS t, sasSet_ite]
    have hdisj : Disjoint (sasSet p₁ (B'.dsem ∩ B.dsem) t)
        (sasSet p₂ ((B'.dsem)ᶜ ∩ B.dsem) t) := by
      rw [sasSet_eq_inter_dsem_lt, sasSet_eq_inter_dsem_lt]
      exact Disjoint.mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left) disjoint_compl_right
    exact (measure_union hdisj
      (measurableSet_sasSet p₂ (B'.measurableSet_dsem.compl.inter B.measurableSet_dsem) t)).symm

/-- The tautology guard test `1 > 0` in `Test k`. -/
def tautologyTest (k : ℕ) : Test k :=
  .gtZero (.const 1)

/-- Explicit definitional formula for `tautologyTest`. -/
theorem tautologyTest_def (k : ℕ) :
    tautologyTest k = .gtZero (.const 1) := by
  unfold tautologyTest; rfl

/-- The deterministic semantics of `tautologyTest k` (`1 > 0`) is the entire space `Set.univ`. -/
@[simp, grind =]
theorem tautologyTest_dsem :
    (tautologyTest k).dsem = Set.univ := by
  ext x
  simp [tautologyTest]

/-- Guard restriction along `tautologyTest k` acts as the identity on any measure `ℙ`. -/
@[simp, grind =]
theorem zeroGuard_tautologyTest (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard (tautologyTest k) ℙ = ℙ := by
  rw [zeroGuard_def, tautologyTest_dsem, Measure.restrict_univ]

/-- Semantic correctness of `sasSet` for an arbitrary measure `ℙ` on `ℝ^k`: if `S` contains the
support of `ℙ` (`ℙ Sᶜ = 0`), then `⟦p⟧(ℙ)((-∞, t)) = ℙ(SAS(p, S))`. -/
theorem psem_Iio_eq_sasSet (p : Prog k) (ℙ : Measure (Fin k → ℝ))
    {S : Set (Fin k → ℝ)} (hS : ℙ Sᶜ = 0) (t : ℝ) :
    p.psem ℙ (Set.Iio t) = ℙ (sasSet p S t) := by
  simpa using psem_zeroGuard_Iio_eq_sasSet p (tautologyTest k) ℙ hS t

/-- If each marginal measure `ℙ i` has zero mass outside `(a i, b i)`, then the product measure
`Measure.pi ℙ` has zero mass outside `supportBox a b`. -/
theorem measure_pi_compl_supportBox_eq_zero (ℙ : Fin k → Measure ℝ) [∀ i, SigmaFinite (ℙ i)]
    {a b : Fin k → EReal}
    (hsupp : ∀ i, ℙ i {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0) :
    Measure.pi ℙ (supportBox a b)ᶜ = 0 := by
  have hcompl : (supportBox a b)ᶜ =
      ⋃ i : Fin k, Function.eval i ⁻¹' {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ := by
    ext x
    simp [supportBox, not_forall]
  rw [hcompl]
  exact measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null ℙ (hsupp i)

/-- Semantic correctness of Algorithm 1 for product measures `ℙ₁ ⊗ … ⊗ ℙₖ`: if each `ℙᵢ` is
supported on `(aᵢ, bᵢ)`, then
`⟦p⟧(ℙ₁ ⊗ … ⊗ ℙₖ)((-∞, t)) = (ℙ₁ ⊗ … ⊗ ℙₖ)(SAS(p, supportBox a b))`. -/
theorem psem_pi_Iio_eq_sasSet (p : Prog k) (ℙ : Fin k → Measure ℝ) [∀ i, SigmaFinite (ℙ i)]
    {a b : Fin k → EReal}
    (hsupp : ∀ i, ℙ i {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0) (t : ℝ) :
    p.psem (Measure.pi ℙ) (Set.Iio t) = Measure.pi ℙ (sasSet p (supportBox a b) t) :=
  psem_Iio_eq_sasSet p (Measure.pi ℙ) (measure_pi_compl_supportBox_eq_zero ℙ hsupp) t

end Papers.arxiv_2606_24514
