module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Nikolay Korgin,
   "Interpolations: a linear algebra approach", arXiv:2606.22671,
   https://arxiv.org/abs/2606.22671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Pointwise Interpolation Schemes and Dual-Basis Foundations

Foundations of Arutyunov and Korgin (`arXiv:2606.22671`) under standard Lean axioms, covering
Sections 1.1–1.2, 2.1–2.4, and 5.1 of `splines-eng.tex` and the trigonometric polynomial spaces
used in Sections 2.4 and 5.2–5.3.

## Main declarations

* `IsGrid`, `IsPiecewiseLinearOnFiniteGrid`, `IsPiecewiseLinearOnIntGrid`,
  `finitePiecewiseLinear`, `intPiecewiseLinear`, `existsUnique_piecewiseLinear_on_panels`,
  `existsUnique_intGrid_piecewiseLinear`: grids and continuous piecewise linear interpolation.
* `polySpace`, `polyEvalLinearMap`, `polyFuncSpace`, `polySpaceEquivFuncSpace`, `polyDerivEval`,
  `polySpaceDerivEval`, `iteratedDeriv_eval_eq_polyDerivEval`, `polyIntervalIntegral`:
  polynomial spaces $\mathbb{R}_n[t]$ and derivative/integral functionals.
* `finrank_dual_eq`, `dual_decomp_sum`, `basisToDualEquiv`, `extendDualLeft`, `extendDualRight`,
  `isCompl_range_extendDual`, `directSumBasis`, `dualBasis_directSumBasis`,
  `toDualEquiv_directSumBasis_left`, `toDualEquiv_directSumBasis_right`:
  dual-space isomorphisms and direct-sum dual-basis extensions across $V = V_1 \oplus V_2$.
* `monomialBasis`, `dualBasis_monomialBasis`, `shiftedMonomialBasis`,
  `dualBasis_shiftedMonomialBasis`, `taylor_polySpace_eq_sum`,
  `taylor_eval_eq_sum_of_mem_polySpace`, `lagrangePrimalBasis`, `lagrangeDualBasis`,
  `existsUnique_lagrange_polySpace`: monomial, shifted-monomial, Taylor, and Lagrange dual bases.
* `trigTwoBasisFun`, `trigTwoSpace`, `trigTwoBasis`, `trigGen`, `trigSpace`, `trigSpace_mono`,
  `PointwiseInterpScheme`, `PointwiseInterpScheme.derivOrder`,
  `PointwiseInterpScheme.IsInterpolant`, `PointwiseInterpScheme.evalFunctional`, `lagrangeScheme`,
  `existsUnique_interpolant_of_dualBasis`, `interpolant_eq_sum_primalBasis`,
  `degree_interpolant_le_of_polyFuncSpace`, `trigOrder_le_of_trigSpace`, `dualEvalMatrix`,
  `isUnit_dualEvalMatrix_iff`, `primalBasisOfDual`, `repr_primalBasisOfDual_eq_inv_col`,
  `primalBasisOfDual_eq_sum_inv_col`, `basis_of_det_dualEvalMatrix_ne_zero`: trigonometric spaces,
  general interpolation schemes, optimality, and inverse-column dual-basis formulas.

## Source correspondence

* Sections 1.1–1.2: Definition 1 (`IsGrid`), `\label{ex-Lagr}` (`existsUnique_lagrange_of_isGrid`),
  `\label{ex-lin-int}` (`existsUnique_piecewiseLinear_on_panels`,
  `existsUnique_intGrid_piecewiseLinear`), `\label{def-interpscheme}` (`PointwiseInterpScheme`,
  `PointwiseInterpScheme.IsInterpolant`).
* Sections 2–2.2: `\label{ex-delta}` (`polyDerivEval`, `polySpaceDerivEval`,
  `iteratedDeriv_eval_eq_polyDerivEval`), `\label{ex-int}` (`polyIntervalIntegral`),
  `\label{lemmaV=V*}` (`finrank_dual_eq`), `\label{eq-functionaldecomp}` (`dual_decomp_sum`),
  `\label{eq-vareps}` (`basisToDualEquiv`), `\label{lemma-V+V**}` (`isCompl_range_extendDual`,
  `dualBasis_directSumBasis`, `toDualEquiv_directSumBasis_left`,
  `toDualEquiv_directSumBasis_right`).
* Sections 2.3–2.4 & 5.1: `\label{prop-monombas}` (`dualBasis_monomialBasis`),
  `dualBasis_shiftedMonomialBasis`, `\label{prop-polnR}` (`taylor_polySpace_eq_sum`,
  `taylor_eval_eq_sum_of_mem_polySpace`), `\label{prop-lagrdualbasis}` (`lagrangeDualBasis`,
  `polySpaceDerivEval_zero_monomialBasis`), `\label{prop-Lagrpoly}`
  (`existsUnique_lagrange_polySpace`, `lagrange_interpolant_eq`), `\label{th-schemegeneral}`
  (`existsUnique_interpolant_of_dualBasis`, `existsUnique_isInterpolant_of_dualBasis`,
  `interpolant_eq_sum_primalBasis`, `degree_interpolant_le_of_polyFuncSpace`,
  `trigOrder_le_of_trigSpace`), `\label{eq-matA}` (`dualEvalMatrix`), `\label{th-basiscalc}`
  (`repr_primalBasisOfDual_eq_inv_col`, `primalBasisOfDual_eq_sum_inv_col`).

## Formalization Notes

* Section 2.4 (`splines-eng.tex`, line 604) prints $[i] := \max_{j=1..s+1}\{k_j \mid k_j < i\}$,
  yielding the cutoff value $k_j$ instead of the block/derivative index from Definition 2
  (`\label{def-interpscheme}`, lines 189–194). For $k_1 = 2, k_2 = 3, i = 3$,
  $\max\{k_j \mid k_j < 3\} = 2 \neq 1$. `PointwiseInterpScheme.derivOrder` formalizes the block
  count from Definition 2, and `paperBracketFormula_discrepancy` proves this mismatch.
-/

@[expose] public section

namespace Papers.arxiv_2606_22671

open scoped Polynomial Matrix
open Polynomial

section Grids

/-- A node sequence indexed by a preordered type is a grid when it is strictly increasing. -/
def IsGrid {ι : Type*} [Preorder ι] (t : ι → ℝ) : Prop := StrictMono t

theorem isGrid_def {ι : Type*} [Preorder ι] (t : ι → ℝ) : IsGrid t = StrictMono t := rfl

@[simp, grind =]
theorem isGrid_iff {ι : Type*} [Preorder ι] (t : ι → ℝ) : IsGrid t ↔ StrictMono t := Iff.rfl

/-- Any grid indexed by a linearly ordered type is injective. -/
theorem IsGrid.injective {ι : Type*} [LinearOrder ι] {t : ι → ℝ} (ht : IsGrid t) :
    Function.Injective t := StrictMono.injective ht

/-- Global continuity and panelwise affine-linearity on a finite grid $t_0, \dots, t_{n+1}$. -/
def IsPiecewiseLinearOnFiniteGrid {n : ℕ} (t : Fin (n + 2) → ℝ) (p : ℝ → ℝ) : Prop :=
  Continuous p ∧
    ∀ i : Fin (n + 1), ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), p x = a * x + b

theorem isPiecewiseLinearOnFiniteGrid_def {n : ℕ} (t : Fin (n + 2) → ℝ) (p : ℝ → ℝ) :
    IsPiecewiseLinearOnFiniteGrid t p = (Continuous p ∧
      ∀ i : Fin (n + 1), ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), p x = a * x + b) := rfl

@[simp, grind =]
theorem isPiecewiseLinearOnFiniteGrid_iff {n : ℕ} (t : Fin (n + 2) → ℝ) (p : ℝ → ℝ) :
    IsPiecewiseLinearOnFiniteGrid t p ↔ Continuous p ∧
      ∀ i : Fin (n + 1), ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), p x = a * x + b :=
  Iff.rfl

/-- Continuity on $\bigcup_{i \in \mathbb{Z}} [t_i, t_{i+1}]$ and panelwise affine-linearity on an
integer-indexed grid. -/
def IsPiecewiseLinearOnIntGrid (t : ℤ → ℝ) (p : ℝ → ℝ) : Prop :=
  ContinuousOn p (⋃ i : ℤ, Set.Icc (t i) (t (i + 1))) ∧
    ∀ i : ℤ, ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i) (t (i + 1)), p x = a * x + b

theorem isPiecewiseLinearOnIntGrid_def (t : ℤ → ℝ) (p : ℝ → ℝ) :
    IsPiecewiseLinearOnIntGrid t p = (ContinuousOn p (⋃ i : ℤ, Set.Icc (t i) (t (i + 1))) ∧
      ∀ i : ℤ, ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i) (t (i + 1)), p x = a * x + b) := rfl

@[simp, grind =]
theorem isPiecewiseLinearOnIntGrid_iff (t : ℤ → ℝ) (p : ℝ → ℝ) :
    IsPiecewiseLinearOnIntGrid t p ↔ ContinuousOn p (⋃ i : ℤ, Set.Icc (t i) (t (i + 1))) ∧
      ∀ i : ℤ, ∃ a b : ℝ, ∀ x ∈ Set.Icc (t i) (t (i + 1)), p x = a * x + b := Iff.rfl

/-- Affine interpolant through $(u, y_0)$ and $(v, y_1)$ when $u \neq v$. -/
noncomputable def affineSegment (u v y₀ y₁ x : ℝ) : ℝ := ((y₁ - y₀) / (v - u)) * (x - u) + y₀

private lemma affineSeg_left (u v y₀ y₁ : ℝ) : affineSegment u v y₀ y₁ u = y₀ := by
  simp [affineSegment]

private lemma affineSeg_right {u v : ℝ} (huv : u ≠ v) (y₀ y₁ : ℝ) :
    affineSegment u v y₀ y₁ v = y₁ := by
  simp [affineSegment, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.symm)]

private lemma affineSeg_affine (u v y₀ y₁ : ℝ) :
    ∃ a b : ℝ, ∀ x : ℝ, affineSegment u v y₀ y₁ x = a * x + b :=
  ⟨(y₁ - y₀) / (v - u), y₀ - ((y₁ - y₀) / (v - u)) * u, fun x ↦ by simp [affineSegment]; ring⟩

private lemma affineSeg_continuous (u v y₀ y₁ : ℝ) : Continuous (affineSegment u v y₀ y₁) := by
  unfold affineSegment; fun_prop

private lemma affine_eqOn_Icc {u v : ℝ} (huv : u < v) {p q : ℝ → ℝ}
    (hp : ∃ a b : ℝ, ∀ x ∈ Set.Icc u v, p x = a * x + b)
    (hq : ∃ c d : ℝ, ∀ x ∈ Set.Icc u v, q x = c * x + d)
    (hu : p u = q u) (hv : p v = q v) : Set.EqOn p q (Set.Icc u v) := by
  rcases hp with ⟨a, b, hp⟩; rcases hq with ⟨c, d, hq⟩
  have h1 : a * u + b = c * u + d := by rw [← hp u ⟨le_rfl, huv.le⟩, ← hq u ⟨le_rfl, huv.le⟩, hu]
  have h2 : a * v + b = c * v + d := by rw [← hp v ⟨huv.le, le_rfl⟩, ← hq v ⟨huv.le, le_rfl⟩, hv]
  have hac : a = c := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (a - c) * (v - u) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr huv.ne'))
  subst hac; have hbd : b = d := by linarith
  subst hbd; intro x hx; rw [hp x hx, hq x hx]

/-- Globally continuous piecewise affine-linear interpolant on $t_0, \dots, t_{n+1}$, extended
affinely along the first panel on $(-\infty, t_0]$ and the last panel on $[t_{n+1}, \infty)$. -/
noncomputable def finitePiecewiseLinear :
    {n : ℕ} → (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) → ℝ → ℝ
  | 0, t, α, x => affineSegment (t 0) (t 1) (α 0) (α 1) x
  | n + 1, t, α, x =>
    let m : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    if x ≤ t m then finitePiecewiseLinear (t ∘ Fin.castSucc) (α ∘ Fin.castSucc) x
    else affineSegment (t m) (t (Fin.last (n + 2))) (α m) (α (Fin.last (n + 2))) x

theorem finitePiecewiseLinear_zero_def (t α : Fin 2 → ℝ) (x : ℝ) :
    finitePiecewiseLinear t α x = ((α 1 - α 0) / (t 1 - t 0)) * (x - t 0) + α 0 := rfl

/-- On any finite grid, `finitePiecewiseLinear t α` takes value $\alpha_i$ at every node $t_i$. -/
theorem finitePiecewiseLinear_eval_node {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsGrid t)
    (α : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : finitePiecewiseLinear t α (t i) = α i := by
  induction n with
  | zero =>
    fin_cases i
    · exact affineSeg_left _ _ _ _
    · exact affineSeg_right (ht (by decide : (0 : Fin 2) < 1)).ne _ _
  | succ n ih =>
    have ht' : IsGrid (t ∘ Fin.castSucc) := fun a b hab ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hab)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hlt : t ((Fin.last (n + 1)).castSucc) < t (Fin.last (n + 2)) :=
        ht (Fin.castSucc_lt_last (Fin.last (n + 1)))
      simp only [finitePiecewiseLinear]; split_ifs with hle
      · linarith
      · exact affineSeg_right hlt.ne _ _
    · have hle : t j.castSucc ≤ t ((Fin.last (n + 1)).castSucc) :=
        ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
      simp only [finitePiecewiseLinear, hle, ↓reduceIte]
      exact ih ht' (α ∘ Fin.castSucc) j

/-- On any finite grid, `finitePiecewiseLinear t α` is continuous and panelwise affine-linear. -/
theorem isPiecewiseLinearOnFiniteGrid_finitePiecewiseLinear {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht : IsGrid t) (α : Fin (n + 2) → ℝ) :
    IsPiecewiseLinearOnFiniteGrid t (finitePiecewiseLinear t α) := by
  induction n with
  | zero =>
    refine ⟨affineSeg_continuous _ _ _ _, fun i ↦ ?_⟩
    fin_cases i; rcases affineSeg_affine (t 0) (t 1) (α 0) (α 1) with ⟨a, b, hab⟩
    exact ⟨a, b, fun x _ ↦ hab x⟩
  | succ n ih =>
    have ht' : IsGrid (t ∘ Fin.castSucc) := fun a b hab ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hab)
    obtain ⟨hcont', haff'⟩ := ih ht' (α ∘ Fin.castSucc)
    let m : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    have hpaste : Continuous (finitePiecewiseLinear t α) := by
      change Continuous (fun x ↦ if x ≤ t m then
        finitePiecewiseLinear (t ∘ Fin.castSucc) (α ∘ Fin.castSucc) x
        else affineSegment (t m) (t (Fin.last (n + 2))) (α m) (α (Fin.last (n + 2))) x)
      refine Continuous.if_le hcont' (affineSeg_continuous _ _ _ _)
        continuous_id continuous_const fun x hx ↦ ?_
      subst hx; change finitePiecewiseLinear (t ∘ Fin.castSucc) (α ∘ Fin.castSucc)
        ((t ∘ Fin.castSucc) (Fin.last (n + 1))) = _
      rw [finitePiecewiseLinear_eval_node ht' (α ∘ Fin.castSucc) (Fin.last (n + 1)),
        affineSeg_left]; rfl
    refine ⟨hpaste, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · rcases affineSeg_affine (t m) (t (Fin.last (n + 2))) (α m) (α (Fin.last (n + 2))) with
        ⟨a, b, hab⟩
      refine ⟨a, b, fun x hx ↦ ?_⟩; simp only [finitePiecewiseLinear]; split_ifs with hle
      · have hxm : x = t m := le_antisymm hle hx.1; subst hxm
        change finitePiecewiseLinear (t ∘ Fin.castSucc) (α ∘ Fin.castSucc)
          ((t ∘ Fin.castSucc) (Fin.last (n + 1))) = _
        rw [finitePiecewiseLinear_eval_node ht' (α ∘ Fin.castSucc) (Fin.last (n + 1)),
          ← hab (t m), affineSeg_left]; rfl
      · exact hab x
    · rcases haff' j with ⟨a, b, hab⟩
      refine ⟨a, b, fun x hx ↦ ?_⟩
      have hxm : x ≤ t m :=
        hx.2.trans (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ)))
      simp only [finitePiecewiseLinear]; split_ifs with hcond
      · exact hab x hx
      · exact absurd hxm hcond

private lemma Icc_grid_eq_biUnion {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsGrid t) :
    Set.Icc (t 0) (t (Fin.last (n + 1))) =
      ⋃ i : Fin (n + 1), Set.Icc (t i.castSucc) (t i.succ) := by
  induction n with
  | zero =>
    ext x; refine ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩, fun hx ↦ ?_⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; fin_cases i; exact hi
  | succ n ih =>
    have ht' : IsGrid (t ∘ Fin.castSucc) := fun a b hab ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hab)
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · let m : Fin (n + 3) := (Fin.last (n + 1)).castSucc
      by_cases hxm : x ≤ t m
      · have hx' : x ∈ Set.Icc ((t ∘ Fin.castSucc) 0) ((t ∘ Fin.castSucc) (Fin.last (n + 1))) :=
          ⟨hx.1, hxm⟩
        rw [ih ht', Set.mem_iUnion] at hx'; rcases hx' with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j.castSucc, hj⟩
      · push Not at hxm; exact Set.mem_iUnion.mpr ⟨Fin.last (n + 1), ⟨hxm.le, hx.2⟩⟩
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact ⟨(ht.monotone (Fin.zero_le i.castSucc)).trans hi.1,
        hi.2.trans (ht.monotone (Fin.le_last i.succ))⟩

/-- Existence and panelwise uniqueness of continuous piecewise affine-linear interpolation on a
finite grid $t_0 < \dots < t_{n+1}$, uniquely determining values on $[t_0, t_{n+1}]$. -/
theorem existsUnique_piecewiseLinear_on_panels {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht : IsGrid t) (α : Fin (n + 2) → ℝ) :
    ∃ p : ℝ → ℝ, IsPiecewiseLinearOnFiniteGrid t p ∧ (∀ i : Fin (n + 2), p (t i) = α i) ∧
      ∀ q : ℝ → ℝ, IsPiecewiseLinearOnFiniteGrid t q → (∀ i : Fin (n + 2), q (t i) = α i) →
        (∀ i : Fin (n + 1), Set.EqOn q p (Set.Icc (t i.castSucc) (t i.succ))) ∧
          Set.EqOn q p (Set.Icc (t 0) (t (Fin.last (n + 1)))) := by
  refine ⟨finitePiecewiseLinear t α, isPiecewiseLinearOnFiniteGrid_finitePiecewiseLinear ht α,
    finitePiecewiseLinear_eval_node ht α, fun q hq hqα ↦ ?_⟩
  have hpanels : ∀ i : Fin (n + 1),
      Set.EqOn q (finitePiecewiseLinear t α) (Set.Icc (t i.castSucc) (t i.succ)) := fun i ↦
    affine_eqOn_Icc (ht (Fin.castSucc_lt_succ (i := i))) (hq.2 i)
      ((isPiecewiseLinearOnFiniteGrid_finitePiecewiseLinear ht α).2 i)
      (by rw [hqα i.castSucc, finitePiecewiseLinear_eval_node ht α i.castSucc])
      (by rw [hqα i.succ, finitePiecewiseLinear_eval_node ht α i.succ])
  refine ⟨hpanels, fun x hx ↦ ?_⟩
  rw [Icc_grid_eq_biUnion ht, Set.mem_iUnion] at hx; rcases hx with ⟨i, hi⟩; exact hpanels i hi

/-- Piecewise affine-linear interpolant on an integer-indexed grid $\{t_i\}_{i \in \mathbb{Z}}$,
equal to straight segments on $\bigcup_{i \in \mathbb{Z}} [t_i, t_{i+1}]$ and $0$ outside. -/
noncomputable def intPiecewiseLinear (t : ℤ → ℝ) (α : ℤ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : ℤ, x ∈ Set.Icc (t i) (t (i + 1)) then
    affineSegment (t h.choose) (t (h.choose + 1)) (α h.choose) (α (h.choose + 1)) x else 0

private lemma intPiecewiseLinear_eq_seg {t : ℤ → ℝ} (ht : IsGrid t) (α : ℤ → ℝ)
    (i : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (t i) (t (i + 1))) :
    intPiecewiseLinear t α x = affineSegment (t i) (t (i + 1)) (α i) (α (i + 1)) x := by
  classical
  have hex : ∃ j : ℤ, x ∈ Set.Icc (t j) (t (j + 1)) := ⟨i, hx⟩
  simp only [intPiecewiseLinear, hex, ↓reduceDIte]
  set k := hex.choose
  have hj : x ∈ Set.Icc (t k) (t (k + 1)) := hex.choose_spec
  clear_value k
  rcases lt_trichotomy k i with hij | rfl | hji
  · have ht_le : t (k + 1) ≤ t i := ht.monotone (Int.add_one_le_iff.mpr hij)
    have hxeq : x = t (k + 1) := le_antisymm hj.2 (ht_le.trans hx.1)
    have heq : k + 1 = i := ht.injective (le_antisymm ht_le (hxeq ▸ hx.1))
    subst heq hxeq; rw [affineSeg_right (ht (lt_add_one k)).ne, affineSeg_left]
  · rfl
  · have ht_le : t (i + 1) ≤ t k := ht.monotone (Int.add_one_le_iff.mpr hji)
    have hxeq : x = t (i + 1) := le_antisymm hx.2 (ht_le.trans hj.1)
    have heq : i + 1 = k := ht.injective (le_antisymm ht_le (hxeq ▸ hj.1))
    subst heq hxeq; rw [affineSeg_left, affineSeg_right (ht (lt_add_one i)).ne]

/-- At every node $t_i$ of an integer grid, `intPiecewiseLinear t α` takes value $\alpha_i$. -/
theorem intPiecewiseLinear_eval_node {t : ℤ → ℝ} (ht : IsGrid t) (α : ℤ → ℝ) (i : ℤ) :
    intPiecewiseLinear t α (t i) = α i := by
  rw [intPiecewiseLinear_eq_seg ht α i ⟨le_rfl, (ht (lt_add_one i)).le⟩, affineSeg_left]

/-- On any integer-indexed grid, `intPiecewiseLinear t α` satisfies `IsPiecewiseLinearOnIntGrid`. -/
theorem isPiecewiseLinearOnIntGrid_intPiecewiseLinear {t : ℤ → ℝ} (ht : IsGrid t) (α : ℤ → ℝ) :
    IsPiecewiseLinearOnIntGrid t (intPiecewiseLinear t α) := by
  have hAt : ∀ j : ℤ, ∀ x : ℝ, t j ≤ x → x < t (j + 1) →
      ContinuousAt (intPiecewiseLinear t α) x := by
    intro j x hxj1 hxj2
    let g : ℝ → ℝ := fun y ↦
      if y ≤ t j then affineSegment (t (j - 1)) (t j) (α (j - 1)) (α j) y
      else affineSegment (t j) (t (j + 1)) (α j) (α (j + 1)) y
    have hg : Continuous g := Continuous.if_le (affineSeg_continuous _ _ _ _)
      (affineSeg_continuous _ _ _ _) continuous_id continuous_const fun y hy ↦ by
        subst hy; rw [affineSeg_right (ht (sub_one_lt j)).ne, affineSeg_left]
    have hx_mem : x ∈ Set.Ioo (t (j - 1)) (t (j + 1)) := ⟨(ht (sub_one_lt j)).trans_le hxj1, hxj2⟩
    refine hg.continuousAt.congr
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_mem) fun y hy ↦ ?_).symm
    simp only [g]; split_ifs with hle
    · have hmem : y ∈ Set.Icc (t (j - 1)) (t (j - 1 + 1)) := by
        rw [sub_add_cancel]; exact ⟨hy.1.le, hle⟩
      have hseg := intPiecewiseLinear_eq_seg ht α (j - 1) hmem
      rwa [sub_add_cancel] at hseg
    · push Not at hle; exact intPiecewiseLinear_eq_seg ht α j ⟨hle.le, hy.2.le⟩
  refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
  · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; rcases hi.2.lt_or_eq with hlt | rfl
    · exact (hAt i x hi.1 hlt).continuousWithinAt
    · exact (hAt (i + 1) (t (i + 1)) le_rfl (ht (lt_add_one (i + 1)))).continuousWithinAt
  · rcases affineSeg_affine (t i) (t (i + 1)) (α i) (α (i + 1)) with ⟨a, b, hab⟩
    exact ⟨a, b, fun x hx ↦ (intPiecewiseLinear_eq_seg ht α i hx).trans (hab x)⟩

/-- Existence and panelwise uniqueness of piecewise affine-linear interpolation on an
integer-indexed grid $\{t_i\}_{i \in \mathbb{Z}}$. -/
theorem existsUnique_intGrid_piecewiseLinear {t : ℤ → ℝ} (ht : IsGrid t) (α : ℤ → ℝ) :
    ∃ p : ℝ → ℝ, IsPiecewiseLinearOnIntGrid t p ∧ (∀ i : ℤ, p (t i) = α i) ∧
      ∀ q : ℝ → ℝ, IsPiecewiseLinearOnIntGrid t q → (∀ i : ℤ, q (t i) = α i) →
        (∀ i : ℤ, Set.EqOn q p (Set.Icc (t i) (t (i + 1)))) ∧
          Set.EqOn q p (⋃ i : ℤ, Set.Icc (t i) (t (i + 1))) := by
  refine ⟨intPiecewiseLinear t α, isPiecewiseLinearOnIntGrid_intPiecewiseLinear ht α,
    intPiecewiseLinear_eval_node ht α, fun q hq hqα ↦ ?_⟩
  have hpanels : ∀ i : ℤ, Set.EqOn q (intPiecewiseLinear t α) (Set.Icc (t i) (t (i + 1))) :=
    fun i ↦ affine_eqOn_Icc (ht (lt_add_one i)) (hq.2 i)
      ((isPiecewiseLinearOnIntGrid_intPiecewiseLinear ht α).2 i)
      (by rw [hqα i, intPiecewiseLinear_eval_node ht α i])
      (by rw [hqα (i + 1), intPiecewiseLinear_eval_node ht α (i + 1)])
  refine ⟨hpanels, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; exact hpanels i hi

end Grids

section DualAndPolynomials

/-- The real vector space $\mathbb{R}_n[t]$ of polynomials of degree at most $n$. -/
noncomputable abbrev polySpace (n : ℕ) : Submodule ℝ ℝ[X] := Polynomial.degreeLE ℝ n

/-- Membership in `polySpace n` is equivalent to having `natDegree ≤ n`. -/
theorem mem_polySpace_iff_natDegree {n : ℕ} {p : ℝ[X]} :
    p ∈ polySpace n ↔ p.natDegree ≤ n := by
  rw [Polynomial.mem_degreeLE]; rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.degree_eq_natDegree hp, Nat.cast_le]

/-- Evaluation linear map sending $p \in \mathbb{R}[X]$ to the function $t \mapsto p(t)$. -/
noncomputable def polyEvalLinearMap : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun p t := p.eval t
  map_add' _ _ := by ext t; exact Polynomial.eval_add
  map_smul' _ _ := by ext t; simp

theorem polyEvalLinearMap_def (p : ℝ[X]) : polyEvalLinearMap p = fun t ↦ p.eval t := rfl

@[simp, grind =]
theorem polyEvalLinearMap_apply (p : ℝ[X]) (t : ℝ) : polyEvalLinearMap p t = p.eval t := rfl

/-- Polynomial evaluation over $\mathbb{R}$ is injective. -/
theorem polyEvalLinearMap_injective : Function.Injective polyEvalLinearMap :=
  fun _ _ hpq ↦ Polynomial.funext fun t ↦ congr_fun hpq t

/-- Subspace of real functions induced by polynomials of degree at most $n$. -/
noncomputable def polyFuncSpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  (polySpace n).map polyEvalLinearMap

theorem polyFuncSpace_def (n : ℕ) : polyFuncSpace n = (polySpace n).map polyEvalLinearMap := rfl

@[simp, grind =]
theorem mem_polyFuncSpace_iff {n : ℕ} {f : ℝ → ℝ} :
    f ∈ polyFuncSpace n ↔ ∃ p ∈ polySpace n, (fun t ↦ p.eval t) = f := Submodule.mem_map

/-- Every function in `polyFuncSpace n` is smooth of arbitrary order. -/
theorem contDiff_of_mem_polyFuncSpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ polyFuncSpace n)
    {m : WithTop ℕ∞} : ContDiff ℝ m f := by
  rcases mem_polyFuncSpace_iff.mp hf with ⟨p, _, rfl⟩
  simpa using p.contDiff_aeval (𝕜 := ℝ) m

/-- Linear equivalence between $\mathbb{R}_n[t]$ and `polyFuncSpace n`. -/
noncomputable def polySpaceEquivFuncSpace (n : ℕ) : polySpace n ≃ₗ[ℝ] polyFuncSpace n :=
  Submodule.equivMapOfInjective polyEvalLinearMap polyEvalLinearMap_injective (polySpace n)

@[simp, grind =]
theorem polySpaceEquivFuncSpace_apply (n : ℕ) (p : polySpace n) (t : ℝ) :
    (polySpaceEquivFuncSpace n p : ℝ → ℝ) t = p.1.eval t := rfl

@[simp, grind =]
theorem coe_polySpaceEquivFuncSpace_apply (n : ℕ) (p : polySpace n) :
    (polySpaceEquivFuncSpace n p : ℝ → ℝ) = fun t ↦ p.1.eval t := rfl

@[simp, grind =]
theorem polySpaceEquivFuncSpace_symm_eval (n : ℕ) (f : polyFuncSpace n) (t : ℝ) :
    (((polySpaceEquivFuncSpace n).symm f : polySpace n) : ℝ[X]).eval t = (f : ℝ → ℝ) t :=
  congr_fun (Submodule.map_equivMapOfInjective_symm_apply polyEvalLinearMap
    polyEvalLinearMap_injective (polySpace n) f) t

/-- Linear equivalence between `polySpace n` and `Polynomial.degreeLT ℝ (n + 1)`. -/
noncomputable def polySpaceEquivDegreeLT (n : ℕ) :
    polySpace n ≃ₗ[ℝ] Polynomial.degreeLT ℝ (n + 1) :=
  LinearEquiv.ofEq (polySpace n) (Polynomial.degreeLT ℝ (n + 1))
    Polynomial.degreeLT_succ_eq_degreeLE.symm

/-- The standard monomial basis $1, X, \dots, X^n$ of $\mathbb{R}_n[t]$. -/
noncomputable def monomialBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (polySpace n) :=
  (Pi.basisFun ℝ (Fin (n + 1))).map
    ((Polynomial.degreeLTEquiv ℝ (n + 1)).symm.trans (polySpaceEquivDegreeLT n).symm)

@[simp, grind =]
theorem monomialBasis_repr_apply (n : ℕ) (p : polySpace n) (j : Fin (n + 1)) :
    (monomialBasis n).repr p j = p.1.coeff j := by
  simp [monomialBasis, polySpaceEquivDegreeLT, Polynomial.degreeLTEquiv]

@[simp, grind =]
theorem coe_monomialBasis (n : ℕ) (j : Fin (n + 1)) :
    (monomialBasis n j : ℝ[X]) = X ^ (j : ℕ) := by
  have hmem : (X : ℝ[X]) ^ (j : ℕ) ∈ polySpace n := by
    rw [Polynomial.mem_degreeLE]
    exact (Polynomial.degree_X_pow_le (j : ℕ)).trans
      (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt))
  suffices monomialBasis n j = ⟨X ^ (j : ℕ), hmem⟩ from congr_arg Subtype.val this
  apply (monomialBasis n).repr.injective; ext k
  rw [Module.Basis.repr_self, monomialBasis_repr_apply, Finsupp.single_apply,
    Polynomial.coeff_X_pow]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (Ne.symm hjk)
    simp [hjk, hkj]

/-- Finite-dimensionality of $\mathbb{R}_n[t]$. -/
instance instFiniteDimensionalPolySpace (n : ℕ) : FiniteDimensional ℝ (polySpace n) :=
  Module.Finite.of_basis (monomialBasis n)

/-- Finite-dimensionality of `polyFuncSpace n`. -/
instance instFiniteDimensionalPolyFuncSpace (n : ℕ) : FiniteDimensional ℝ (polyFuncSpace n) :=
  Module.Finite.equiv (polySpaceEquivFuncSpace n)

/-- The dimension of $\mathbb{R}_n[t]$ over $\mathbb{R}$ is $n + 1$. -/
theorem finrank_polySpace (n : ℕ) : Module.finrank ℝ (polySpace n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (monomialBasis n), Fintype.card_fin]

/-- The dimension of `polyFuncSpace n` over $\mathbb{R}$ is $n + 1$. -/
theorem finrank_polyFuncSpace (n : ℕ) : Module.finrank ℝ (polyFuncSpace n) = n + 1 := by
  rw [(polySpaceEquivFuncSpace n).symm.finrank_eq, finrank_polySpace]

/-- The $k$-th derivative evaluation functional $\delta_x^k : p \mapsto p^{(k)}(x)$ on
$\mathbb{R}[X]$. -/
noncomputable def polyDerivEval (k : ℕ) (x : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (Polynomial.leval x).comp ((Polynomial.derivative : Module.End ℝ ℝ[X]) ^ k)

theorem polyDerivEval_def (k : ℕ) (x : ℝ) (p : ℝ[X]) :
    polyDerivEval k x p = (Polynomial.derivative^[k] p).eval x := by
  rw [polyDerivEval, LinearMap.comp_apply, pow_apply_eq_iterate, Polynomial.leval_apply]

@[simp, grind =]
theorem polyDerivEval_apply (k : ℕ) (x : ℝ) (p : ℝ[X]) :
    polyDerivEval k x p = (Polynomial.derivative^[k] p).eval x :=
  polyDerivEval_def k x p

/-- Restriction of $\delta_x^k$ to the bounded-degree polynomial space $\mathbb{R}_n[t]$. -/
noncomputable def polySpaceDerivEval (n k : ℕ) (x : ℝ) : Module.Dual ℝ (polySpace n) :=
  (polyDerivEval k x).domRestrict (polySpace n)

theorem polySpaceDerivEval_def (n k : ℕ) (x : ℝ) (p : polySpace n) :
    polySpaceDerivEval n k x p = (Polynomial.derivative^[k] p.1).eval x :=
  polyDerivEval_def k x p.1

@[simp, grind =]
theorem polySpaceDerivEval_apply (n k : ℕ) (x : ℝ) (p : polySpace n) :
    polySpaceDerivEval n k x p = polyDerivEval k x p.1 := rfl

/-- Analytic $k$-th derivatives of $t \mapsto p(t)$ coincide with `polyDerivEval k x p`. -/
theorem iteratedDeriv_eval_eq_polyDerivEval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = polyDerivEval k x p := by
  induction k generalizing p x with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t := funext fun _ ↦ p.deriv
    rw [iteratedDeriv_succ', hderiv, ih p.derivative x, polyDerivEval_apply, polyDerivEval_apply,
      Function.iterate_succ_apply]

/-- The definite-integral linear functional $p \mapsto \int_a^b p(t)\,\mathrm{d}t$ on
$\mathbb{R}_n[t]$. -/
noncomputable def polyIntervalIntegral (n : ℕ) (a b : ℝ) : Module.Dual ℝ (polySpace n) where
  toFun p := ∫ t in a..b, p.1.eval t
  map_add' p q := by
    change (∫ t in a..b, (p.1 + q.1).eval t) = (∫ t in a..b, p.1.eval t) + ∫ t in a..b, q.1.eval t
    simp_rw [Polynomial.eval_add]
    have hp : Continuous fun t : ℝ ↦ p.1.eval t := by
      simpa using (p.1.contDiff_aeval (𝕜 := ℝ) 0).continuous
    have hq : Continuous fun t : ℝ ↦ q.1.eval t := by
      simpa using (q.1.contDiff_aeval (𝕜 := ℝ) 0).continuous
    exact intervalIntegral.integral_add (hp.intervalIntegrable a b) (hq.intervalIntegrable a b)
  map_smul' c p := by
    change (∫ t in a..b, (c • p.1).eval t) = c • ∫ t in a..b, p.1.eval t
    simp_rw [Polynomial.eval_smul, smul_eq_mul]; exact intervalIntegral.integral_const_mul c _

theorem polyIntervalIntegral_def (n : ℕ) (a b : ℝ) (p : polySpace n) :
    polyIntervalIntegral n a b p = ∫ t in a..b, p.1.eval t := rfl

@[simp, grind =]
theorem polyIntervalIntegral_apply (n : ℕ) (a b : ℝ) (p : polySpace n) :
    polyIntervalIntegral n a b p = ∫ t in a..b, p.1.eval t := rfl

/-- A finite-dimensional real vector space and its dual space have equal dimension. -/
theorem finrank_dual_eq (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (Module.Dual ℝ V) = Module.finrank ℝ V :=
  (Module.Free.chooseBasis ℝ V).toDualEquiv.symm.finrank_eq

/-- Expansion of any linear functional $\varphi \in V^*$ in the dual basis:
$\varphi = \sum_i \varphi(b_i)\,\varepsilon^i$. -/
theorem dual_decomp_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) (φ : Module.Dual ℝ V) :
    φ = ∑ i : ι, φ (b i) • b.dualBasis i := by simp [Module.Basis.coe_dualBasis]

/-- Linear isomorphism $\varepsilon_V : V \simeq_{\mathbb{R}} V^*$ sending $b_i \mapsto b_i^*$. -/
noncomputable def basisToDualEquiv {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) : V ≃ₗ[ℝ] Module.Dual ℝ V :=
  b.toDualEquiv

theorem basisToDualEquiv_def {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) :
    basisToDualEquiv b = b.toDualEquiv := rfl

@[simp, grind =]
theorem basisToDualEquiv_basis {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) (i : ι) :
    basisToDualEquiv b (b i) = b.dualBasis i := by
  ext x
  rw [basisToDualEquiv, Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply_right,
    Module.Basis.dualBasis_apply]

end DualAndPolynomials

section DirectSumDual

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {V₁ V₂ : Submodule ℝ V}

/-- Extension of linear functionals on $V_1$ to $V = V_1 \oplus V_2$ by zero on $V_2$. -/
noncomputable def extendDualLeft (hV : IsCompl V₁ V₂) :
    Module.Dual ℝ V₁ →ₗ[ℝ] Module.Dual ℝ V where
  toFun φ₁ :=
    φ₁ ∘ₗ LinearMap.fst ℝ V₁ V₂ ∘ₗ (Submodule.prodEquivOfIsCompl V₁ V₂ hV).symm.toLinearMap
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Extension of linear functionals on $V_2$ to $V = V_1 \oplus V_2$ by zero on $V_1$. -/
noncomputable def extendDualRight (hV : IsCompl V₁ V₂) :
    Module.Dual ℝ V₂ →ₗ[ℝ] Module.Dual ℝ V where
  toFun φ₂ :=
    φ₂ ∘ₗ LinearMap.snd ℝ V₁ V₂ ∘ₗ (Submodule.prodEquivOfIsCompl V₁ V₂ hV).symm.toLinearMap
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp, grind =]
theorem extendDualLeft_apply_coe_left (hV : IsCompl V₁ V₂) (φ₁ : Module.Dual ℝ V₁) (v₁ : V₁) :
    extendDualLeft hV φ₁ (v₁ : V) = φ₁ v₁ := by simp [extendDualLeft]

@[simp, grind =]
theorem extendDualLeft_apply_coe_right (hV : IsCompl V₁ V₂) (φ₁ : Module.Dual ℝ V₁) (v₂ : V₂) :
    extendDualLeft hV φ₁ (v₂ : V) = 0 := by simp [extendDualLeft]

@[simp, grind =]
theorem extendDualRight_apply_coe_left (hV : IsCompl V₁ V₂) (φ₂ : Module.Dual ℝ V₂) (v₁ : V₁) :
    extendDualRight hV φ₂ (v₁ : V) = 0 := by simp [extendDualRight]

@[simp, grind =]
theorem extendDualRight_apply_coe_right (hV : IsCompl V₁ V₂) (φ₂ : Module.Dual ℝ V₂) (v₂ : V₂) :
    extendDualRight hV φ₂ (v₂ : V) = φ₂ v₂ := by simp [extendDualRight]

/-- When $V = V_1 \oplus V_2$, the extended dual subspaces decompose $V^* = V_1^* \oplus V_2^*$. -/
theorem isCompl_range_extendDual (hV : IsCompl V₁ V₂) :
    IsCompl (LinearMap.range (extendDualLeft hV)) (LinearMap.range (extendDualRight hV)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext ψ; simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩⟩
    rintro ⟨⟨φ₁, rfl⟩, ⟨φ₂, hφ⟩⟩; ext v
    obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ V₂ hV).surjective v
    rw [Submodule.coe_prodEquivOfIsCompl', map_add, extendDualLeft_apply_coe_right, add_zero,
      ← hφ, extendDualRight_apply_coe_left, LinearMap.zero_apply]
  · ext ψ; simp only [Submodule.mem_top, iff_true]
    have hm1 : extendDualLeft hV (ψ.domRestrict V₁) ∈ LinearMap.range (extendDualLeft hV) :=
      ⟨ψ.domRestrict V₁, rfl⟩
    have hm2 : extendDualRight hV (ψ.domRestrict V₂) ∈ LinearMap.range (extendDualRight hV) :=
      ⟨ψ.domRestrict V₂, rfl⟩
    have hsum : extendDualLeft hV (ψ.domRestrict V₁) +
        extendDualRight hV (ψ.domRestrict V₂) = ψ := by
      ext v; obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ V₂ hV).surjective v
      simp [Submodule.coe_prodEquivOfIsCompl']
    exact hsum ▸ Submodule.add_mem_sup hm1 hm2

/-- Union basis of $V = V_1 \oplus V_2$ formed from bases $b_1$ of $V_1$ and $b_2$ of $V_2$. -/
noncomputable def directSumBasis {ι₁ ι₂ : Type*} (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) : Module.Basis (ι₁ ⊕ ι₂) ℝ V :=
  (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ hV)

@[simp, grind =]
theorem directSumBasis_inl {ι₁ ι₂ : Type*} (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (i : ι₁) :
    directSumBasis hV b₁ b₂ (Sum.inl i) = (b₁ i : V) := by
  simp [directSumBasis, Submodule.coe_prodEquivOfIsCompl']

@[simp, grind =]
theorem directSumBasis_inr {ι₁ ι₂ : Type*} (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (j : ι₂) :
    directSumBasis hV b₁ b₂ (Sum.inr j) = (b₂ j : V) := by
  simp [directSumBasis, Submodule.coe_prodEquivOfIsCompl']

/-- The dual basis of the union basis of $V = V_1 \oplus V_2$ is the union of the zero-extended
dual bases of $V_1^*$ and $V_2^*$. -/
theorem dualBasis_directSumBasis {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) :
    ⇑(directSumBasis hV b₁ b₂).dualBasis =
      Sum.elim (extendDualLeft hV ∘ ⇑b₁.dualBasis) (extendDualRight hV ∘ ⇑b₂.dualBasis) := by
  funext k; refine (directSumBasis hV b₁ b₂).ext fun l ↦ ?_
  rw [Module.Basis.dualBasis_apply_self]
  rcases k with i | j <;> rcases l with i' | j' <;>
    simp [Finsupp.single_apply]

@[simp, grind =]
theorem dualBasis_directSumBasis_inl {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (i : ι₁) :
    (directSumBasis hV b₁ b₂).dualBasis (Sum.inl i) = extendDualLeft hV (b₁.dualBasis i) :=
  congr_fun (dualBasis_directSumBasis hV b₁ b₂) (Sum.inl i)

@[simp, grind =]
theorem dualBasis_directSumBasis_inr {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (j : ι₂) :
    (directSumBasis hV b₁ b₂).dualBasis (Sum.inr j) = extendDualRight hV (b₂.dualBasis j) :=
  congr_fun (dualBasis_directSumBasis hV b₁ b₂) (Sum.inr j)

/-- Restricting $\varepsilon_V$ of $V = V_1 \oplus V_2$ to $V_1$ agrees with $\varepsilon_{V_1}$. -/
theorem toDualEquiv_directSumBasis_left {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (v₁ : V₁) :
    (directSumBasis hV b₁ b₂).toDualEquiv (v₁ : V) = extendDualLeft hV (b₁.toDualEquiv v₁) := by
  let f : V₁ →ₗ[ℝ] Module.Dual ℝ V :=
    (directSumBasis hV b₁ b₂).toDualEquiv.toLinearMap ∘ₗ V₁.subtype
  let g : V₁ →ₗ[ℝ] Module.Dual ℝ V := extendDualLeft hV ∘ₗ b₁.toDualEquiv.toLinearMap
  suffices f = g from DFunLike.congr_fun this v₁
  refine b₁.ext fun i ↦ ?_
  change (directSumBasis hV b₁ b₂).toDualEquiv (b₁ i : V) =
    extendDualLeft hV (b₁.toDualEquiv (b₁ i))
  rw [← directSumBasis_inl hV b₁ b₂ i, ← basisToDualEquiv_def, basisToDualEquiv_basis,
    dualBasis_directSumBasis_inl, ← basisToDualEquiv_def, basisToDualEquiv_basis]

/-- Restricting $\varepsilon_V$ of $V = V_1 \oplus V_2$ to $V_2$ agrees with $\varepsilon_{V_2}$. -/
theorem toDualEquiv_directSumBasis_right {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (v₂ : V₂) :
    (directSumBasis hV b₁ b₂).toDualEquiv (v₂ : V) = extendDualRight hV (b₂.toDualEquiv v₂) := by
  let f : V₂ →ₗ[ℝ] Module.Dual ℝ V :=
    (directSumBasis hV b₁ b₂).toDualEquiv.toLinearMap ∘ₗ V₂.subtype
  let g : V₂ →ₗ[ℝ] Module.Dual ℝ V := extendDualRight hV ∘ₗ b₂.toDualEquiv.toLinearMap
  suffices f = g from DFunLike.congr_fun this v₂
  refine b₂.ext fun j ↦ ?_
  change (directSumBasis hV b₁ b₂).toDualEquiv (b₂ j : V) =
    extendDualRight hV (b₂.toDualEquiv (b₂ j))
  rw [← directSumBasis_inr hV b₁ b₂ j, ← basisToDualEquiv_def, basisToDualEquiv_basis,
    dualBasis_directSumBasis_inr, ← basisToDualEquiv_def, basisToDualEquiv_basis]

end DirectSumDual

section MonomialAndLagrange

/-- The dual basis to the monomial basis $\{1, X, \dots, X^n\}$ of $\mathbb{R}_n[t]$ consists of
$(j!)^{-1} \delta_0^j$. -/
theorem dualBasis_monomialBasis (n : ℕ) (j : Fin (n + 1)) :
    (monomialBasis n).dualBasis j = ((j : ℕ).factorial : ℝ)⁻¹ • polySpaceDerivEval n j 0 := by
  ext p
  rw [Module.Basis.dualBasis_apply, monomialBasis_repr_apply, LinearMap.smul_apply,
    polySpaceDerivEval_apply, polyDerivEval_apply, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, smul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    one_mul]

/-- Linear automorphism of $\mathbb{R}_n[t]$ mapping $p(X)$ to $p(X - t_0)$. -/
noncomputable def polySpaceShiftEquiv (n : ℕ) (t₀ : ℝ) : polySpace n ≃ₗ[ℝ] polySpace n where
  toFun p := ⟨Polynomial.taylor (-t₀) p.1, by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_taylor]; exact Polynomial.mem_degreeLE.mp p.2⟩
  invFun p := ⟨Polynomial.taylor t₀ p.1, by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_taylor]; exact Polynomial.mem_degreeLE.mp p.2⟩
  left_inv := by rintro ⟨p, _⟩; ext1; simp [Polynomial.taylor_taylor]
  right_inv := by rintro ⟨p, _⟩; ext1; simp [Polynomial.taylor_taylor]
  map_add' := by intro p q; ext1; exact map_add _ _ _
  map_smul' := by intro c p; ext1; exact map_smul _ _ _

@[simp, grind =]
theorem coe_polySpaceShiftEquiv (n : ℕ) (t₀ : ℝ) (p : polySpace n) :
    (polySpaceShiftEquiv n t₀ p : ℝ[X]) = Polynomial.taylor (-t₀) p.1 := rfl

@[simp, grind =]
theorem coe_polySpaceShiftEquiv_symm (n : ℕ) (t₀ : ℝ) (p : polySpace n) :
    ((polySpaceShiftEquiv n t₀).symm p : ℝ[X]) = Polynomial.taylor t₀ p.1 := rfl

/-- The shifted-monomial basis $\{1, X - t_0, \dots, (X - t_0)^n\}$ of $\mathbb{R}_n[t]$. -/
noncomputable def shiftedMonomialBasis (n : ℕ) (t₀ : ℝ) :
    Module.Basis (Fin (n + 1)) ℝ (polySpace n) :=
  (monomialBasis n).map (polySpaceShiftEquiv n t₀)

@[simp, grind =]
theorem coe_shiftedMonomialBasis (n : ℕ) (t₀ : ℝ) (j : Fin (n + 1)) :
    (shiftedMonomialBasis n t₀ j : ℝ[X]) = (X - C t₀) ^ (j : ℕ) := by
  rw [shiftedMonomialBasis, Module.Basis.map_apply, coe_polySpaceShiftEquiv, coe_monomialBasis,
    Polynomial.taylor_X_pow, map_neg, sub_eq_add_neg]

@[simp, grind =]
theorem shiftedMonomialBasis_repr_apply (n : ℕ) (t₀ : ℝ) (p : polySpace n) (j : Fin (n + 1)) :
    (shiftedMonomialBasis n t₀).repr p j = polyDerivEval j t₀ p.1 / (j : ℕ).factorial := by
  rw [shiftedMonomialBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    monomialBasis_repr_apply, coe_polySpaceShiftEquiv_symm, Polynomial.taylor_coeff,
    polyDerivEval_apply]
  have hfac_deriv : Polynomial.derivative^[(j : ℕ)] p.1 =
      (j : ℕ).factorial • Polynomial.hasseDeriv (j : ℕ) p.1 := by
    rw [← Polynomial.factorial_smul_hasseDeriv]; rfl
  rw [hfac_deriv, Polynomial.eval_smul, nsmul_eq_mul]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr (mul_comm _ _)

/-- The dual basis to $\{(X - t_0)^j\}_{j=0}^n$ in $\mathbb{R}_n[t]^*$ consists of
$(j!)^{-1} \delta_{t_0}^j$. -/
theorem dualBasis_shiftedMonomialBasis (n : ℕ) (t₀ : ℝ) (j : Fin (n + 1)) :
    (shiftedMonomialBasis n t₀).dualBasis j =
      ((j : ℕ).factorial : ℝ)⁻¹ • polySpaceDerivEval n j t₀ := by
  ext p
  rw [Module.Basis.dualBasis_apply, shiftedMonomialBasis_repr_apply, LinearMap.smul_apply,
    polySpaceDerivEval_apply, smul_eq_mul, div_eq_inv_mul]

/-- Taylor expansion of any polynomial $p \in \mathbb{R}_n[t]$ around $t_0 \in \mathbb{R}$. -/
theorem taylor_polySpace_eq_sum {n : ℕ} (t₀ : ℝ) {p : ℝ[X]} (hp : p ∈ polySpace n) :
    p = ∑ j : Fin (n + 1), C (polyDerivEval j t₀ p / (j : ℕ).factorial) * (X - C t₀) ^ (j : ℕ) := by
  have hrepr := congr_arg Subtype.val ((shiftedMonomialBasis n t₀).sum_repr ⟨p, hp⟩)
  rw [Submodule.coe_sum] at hrepr
  simpa [shiftedMonomialBasis_repr_apply, Algebra.smul_def, Polynomial.algebraMap_eq] using
    hrepr.symm

/-- Taylor expansion of any $p \in \mathbb{R}[X]$ with $\mathrm{natDegree}(p) \le n$. -/
theorem taylor_eq_sum_of_natDegree_le {n : ℕ} (t₀ : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ j : Fin (n + 1), C (polyDerivEval j t₀ p / (j : ℕ).factorial) * (X - C t₀) ^ (j : ℕ) :=
  taylor_polySpace_eq_sum t₀ (mem_polySpace_iff_natDegree.mpr hp)

/-- Pointwise Taylor formula for evaluating any $p \in \mathbb{R}_n[t]$ at $t$ around $t_0$. -/
theorem taylor_eval_eq_sum_of_mem_polySpace {n : ℕ} (t₀ t : ℝ) {p : ℝ[X]} (hp : p ∈ polySpace n) :
    p.eval t =
      ∑ j : Fin (n + 1), (polyDerivEval j t₀ p / (j : ℕ).factorial) * (t - t₀) ^ (j : ℕ) := by
  conv_lhs => rw [taylor_polySpace_eq_sum t₀ hp]
  simp [Polynomial.eval_finsetSum]

/-- Evaluating $\delta_{t_i}^0$ on the $j$-th monomial basis element gives the $(i, j)$ entry of
`Matrix.vandermonde t`. -/
theorem polySpaceDerivEval_zero_monomialBasis (n : ℕ) (t : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    polySpaceDerivEval n 0 (t i) (monomialBasis n j) = Matrix.vandermonde t i j := by
  simp [polySpaceDerivEval]

/-- Each Lagrange basis polynomial `Lagrange.basis Finset.univ t i` lies in `polySpace n`. -/
theorem lagrange_basis_mem_polySpace {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : Function.Injective t) (i : Fin (n + 1)) :
    Lagrange.basis Finset.univ t i ∈ polySpace n := by
  rw [Polynomial.mem_degreeLE, Lagrange.degree_basis ht.injOn (Finset.mem_univ i)]; simp

/-- Dual-bases witness pairing Lagrange basis polynomials with evaluations $\delta_{t_i}^0$. -/
theorem lagrangeDualBases {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t) :
    Module.DualBases
      (fun i : Fin (n + 1) ↦ (⟨Lagrange.basis Finset.univ t i,
        lagrange_basis_mem_polySpace ht i⟩ : polySpace n))
      (fun i : Fin (n + 1) ↦ polySpaceDerivEval n 0 (t i)) where
  eval_same i := by simp [Lagrange.eval_basis_self ht.injOn (Finset.mem_univ i)]
  eval_of_ne i j hij := by simp [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]
  total {p q} hpq := by
    ext1
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ ht.injOn ?_ ?_ fun i _ ↦ ?_
    · rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp p.2)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp q.2)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · simpa using hpq i

/-- The Lagrange basis $\{L_0, \dots, L_n\}$ of $\mathbb{R}_n[t]$ for pairwise distinct nodes. -/
noncomputable def lagrangePrimalBasis {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t) :
    Module.Basis (Fin (n + 1)) ℝ (polySpace n) := (lagrangeDualBases ht).basis

@[simp, grind =]
theorem coe_lagrangePrimalBasis {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t)
    (i : Fin (n + 1)) :
    (lagrangePrimalBasis ht i : ℝ[X]) = Lagrange.basis Finset.univ t i :=
  congr_arg Subtype.val (congr_fun (lagrangeDualBases ht).coe_basis i)

/-- For pairwise distinct nodes, $\delta_{t_0}^0, \dots, \delta_{t_n}^0$ form a basis of
$\mathbb{R}_n[t]^*$ dual to the Lagrange basis polynomials. -/
noncomputable def lagrangeDualBasis {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t) :
    Module.Basis (Fin (n + 1)) ℝ (Module.Dual ℝ (polySpace n)) :=
  (lagrangePrimalBasis ht).dualBasis

@[simp, grind =]
theorem lagrangeDualBasis_apply {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t)
    (i : Fin (n + 1)) : lagrangeDualBasis ht i = polySpaceDerivEval n 0 (t i) :=
  congr_fun (lagrangeDualBases ht).coe_dualBasis i

/-- Biorthogonality of the Lagrange basis polynomials and point-evaluation functionals. -/
theorem lagrangeDualBasis_eval_primal {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t)
    (i j : Fin (n + 1)) :
    lagrangeDualBasis ht i (lagrangePrimalBasis ht j) = if j = i then 1 else 0 :=
  (lagrangePrimalBasis ht).dualBasis_apply_self i j

/-- Existence and uniqueness of the Lagrange interpolating polynomial in $\mathbb{R}_n[t]$ for
pairwise distinct nodes $t_0, \dots, t_n$. -/
theorem existsUnique_lagrange_polySpace {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t)
    (α : Fin (n + 1) → ℝ) : ∃! L : polySpace n, ∀ i : Fin (n + 1), L.1.eval (t i) = α i := by
  have hmem : Lagrange.interpolate Finset.univ t α ∈ polySpace n := by
    rw [Polynomial.mem_degreeLE]; exact (Lagrange.degree_interpolate_le α ht.injOn).trans (by simp)
  refine ⟨⟨Lagrange.interpolate Finset.univ t α, hmem⟩,
    fun i ↦ Lagrange.eval_interpolate_at_node α ht.injOn (Finset.mem_univ i), fun L hL ↦ ?_⟩
  ext1; refine Lagrange.eq_interpolate_of_eval_eq α ht.injOn ?_ fun i _ ↦ hL i
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp L.2)
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

/-- Explicit expansion of the unique Lagrange interpolant in $\mathbb{R}_n[t]$ as
$\sum_{i=0}^n \alpha_i L_i(t)$. -/
theorem lagrange_interpolant_eq {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Function.Injective t)
    (α : Fin (n + 1) → ℝ) {L : polySpace n} (hL : ∀ i : Fin (n + 1), L.1.eval (t i) = α i) :
    L.1 = Lagrange.interpolate Finset.univ t α ∧
      Lagrange.interpolate Finset.univ t α =
        ∑ i : Fin (n + 1), C (α i) * Lagrange.basis Finset.univ t i := by
  have hmem : Lagrange.interpolate Finset.univ t α ∈ polySpace n := by
    rw [Polynomial.mem_degreeLE]; exact (Lagrange.degree_interpolate_le α ht.injOn).trans (by simp)
  let L₀ : polySpace n := ⟨Lagrange.interpolate Finset.univ t α, hmem⟩
  have hL₀ : ∀ i : Fin (n + 1), L₀.1.eval (t i) = α i :=
    fun i ↦ Lagrange.eval_interpolate_at_node α ht.injOn (Finset.mem_univ i)
  exact ⟨congr_arg Subtype.val ((existsUnique_lagrange_polySpace ht α).unique hL hL₀),
    Lagrange.interpolate_apply Finset.univ t α⟩

/-- Grid specialization of Lagrange interpolation on $t_0 < \dots < t_n$. -/
theorem existsUnique_lagrange_of_isGrid {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsGrid t)
    (α : Fin (n + 1) → ℝ) : ∃! L : polySpace n, ∀ i : Fin (n + 1), L.1.eval (t i) = α i :=
  existsUnique_lagrange_polySpace ht.injective α

end MonomialAndLagrange

section TrigonometricSpaces

/-- Generating family $(\sin t, \sin 2t, \cos t, \cos 2t)$ of $\mathbb{T}_2[t]$. -/
noncomputable def trigTwoBasisFun : Fin 4 → (ℝ → ℝ) :=
  ![fun t ↦ Real.sin t, fun t ↦ Real.sin (2 * t), fun t ↦ Real.cos t, fun t ↦ Real.cos (2 * t)]

@[simp, grind =]
theorem trigTwoBasisFun_zero (t : ℝ) : trigTwoBasisFun 0 t = Real.sin t := rfl

@[simp, grind =]
theorem trigTwoBasisFun_one (t : ℝ) : trigTwoBasisFun 1 t = Real.sin (2 * t) := rfl

@[simp, grind =]
theorem trigTwoBasisFun_two (t : ℝ) : trigTwoBasisFun 2 t = Real.cos t := rfl

@[simp, grind =]
theorem trigTwoBasisFun_three (t : ℝ) : trigTwoBasisFun 3 t = Real.cos (2 * t) := rfl

/-- Four-dimensional space $\mathbb{T}_2[t] = \langle \sin t, \sin 2t, \cos t, \cos 2t \rangle$. -/
noncomputable def trigTwoSpace : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range trigTwoBasisFun)

theorem trigTwoSpace_def : trigTwoSpace = Submodule.span ℝ (Set.range trigTwoBasisFun) := rfl

/-- Linear independence over $\mathbb{R}$ of $\sin t, \sin 2t, \cos t, \cos 2t$. -/
theorem linearIndependent_trigTwoBasisFun : LinearIndependent ℝ trigTwoBasisFun := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have eval_at : ∀ t : ℝ, c 0 * Real.sin t + c 1 * Real.sin (2 * t) +
      c 2 * Real.cos t + c 3 * Real.cos (2 * t) = 0 := fun t ↦ by
    simpa [Fin.sum_univ_four, add_assoc] using congr_fun hc t
  have h0 : c 2 + c 3 = 0 := by simpa using eval_at 0
  have hpi : -c 2 + c 3 = 0 := by simpa [Real.sin_two_pi, Real.cos_two_pi] using eval_at Real.pi
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hpi2 : c 0 = 0 := by
    simpa [hc2, hc3, show 2 * (Real.pi / 2) = Real.pi by ring] using eval_at (Real.pi / 2)
  have hpi4 : c 1 = 0 := by
    simpa [hpi2, hc2, hc3, show 2 * (Real.pi / 4) = Real.pi / 2 by ring] using eval_at (Real.pi / 4)
  intro i; fin_cases i <;> assumption

/-- Canonical basis $(\sin t, \sin 2t, \cos t, \cos 2t)$ of `trigTwoSpace`. -/
noncomputable def trigTwoBasis : Module.Basis (Fin 4) ℝ trigTwoSpace :=
  Module.Basis.span linearIndependent_trigTwoBasisFun

@[simp, grind =]
theorem coe_trigTwoBasis (i : Fin 4) : (trigTwoBasis i : ℝ → ℝ) = trigTwoBasisFun i :=
  congr_arg Subtype.val (Module.Basis.span_apply linearIndependent_trigTwoBasisFun i)

/-- Finite-dimensionality of `trigTwoSpace`. -/
instance instFiniteDimensionalTrigTwoSpace : FiniteDimensional ℝ trigTwoSpace :=
  Module.Finite.of_basis trigTwoBasis

/-- The dimension of $\mathbb{T}_2[t]$ over $\mathbb{R}$ is $4$. -/
@[simp, grind =]
theorem finrank_trigTwoSpace : Module.finrank ℝ trigTwoSpace = 4 := by
  rw [Module.finrank_eq_card_basis trigTwoBasis, Fintype.card_fin]

/-- Standard trigonometric generators of order $\le n$: index $0$ is $1$, index $2k + 1$ is
$\sin((k+1)t)$, and index $2k + 2$ is $\cos((k+1)t)$. -/
noncomputable def trigGen (n : ℕ) (j : Fin (2 * n + 1)) : ℝ → ℝ :=
  if j.val = 0 then fun _ ↦ 1
  else
    let k := (j.val - 1) / 2
    if (j.val - 1) % 2 = 0 then fun t ↦ Real.sin (((k + 1 : ℕ) : ℝ) * t)
    else fun t ↦ Real.cos (((k + 1 : ℕ) : ℝ) * t)

@[simp, grind =]
theorem trigGen_zero (n : ℕ) : trigGen n 0 = fun _ ↦ 1 := by simp [trigGen]

@[simp, grind =]
theorem trigGen_sin {n : ℕ} (k : Fin n) :
    trigGen n ⟨2 * k.val + 1, by omega⟩ = fun t ↦ Real.sin ((k.val + 1 : ℝ) * t) := by
  simp [trigGen, show (2 * k.val) / 2 = k.val by omega, show (2 * k.val) % 2 = 0 by omega]

@[simp, grind =]
theorem trigGen_cos {n : ℕ} (k : Fin n) :
    trigGen n ⟨2 * k.val + 2, by omega⟩ = fun t ↦ Real.cos ((k.val + 1 : ℝ) * t) := by
  simp [trigGen, show (2 * k.val + 1) / 2 = k.val by omega, show (2 * k.val + 1) % 2 = 1 by omega]

/-- Trigonometric space $\mathbb{T}_n = \langle 1, \sin(kt), \cos(kt) \rangle_{k \le n}$. -/
noncomputable def trigSpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (trigGen n))

theorem trigSpace_def (n : ℕ) : trigSpace n = Submodule.span ℝ (Set.range (trigGen n)) := rfl

/-- Finite-dimensionality of `trigSpace n`. -/
instance instFiniteDimensionalTrigSpace (n : ℕ) : FiniteDimensional ℝ (trigSpace n) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (trigGen n))

/-- The trigonometric polynomial hierarchy `trigSpace` is monotone in $n$. -/
theorem trigSpace_mono : Monotone trigSpace := by
  intro m n hmn; refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, by simp [trigGen]⟩

/-- Every trigonometric polynomial in `trigSpace n` is smooth of arbitrary order. -/
theorem contDiff_of_mem_trigSpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigSpace n)
    {m : WithTop ℕ∞} : ContDiff ℝ m f := by
  refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ hg hh ↦ hg.add hh)
    (fun c _ _ hg ↦ hg.const_smul c) hf
  rintro _ ⟨j, rfl⟩; unfold trigGen; split_ifs
  · exact contDiff_const
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The zero-mean space $\mathbb{T}_2[t]$ is a subspace of $\mathbb{T}_2$. -/
theorem trigTwoSpace_le_trigSpace_two : trigTwoSpace ≤ trigSpace 2 := by
  refine Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ ?_
  fin_cases i
  · have hs := trigGen_sin (n := 2) ⟨0, by decide⟩
    simp only [CharP.cast_eq_zero, zero_add, one_mul, mul_zero] at hs
    exact Submodule.subset_span ⟨⟨1, by decide⟩, hs⟩
  · have hs := trigGen_sin (n := 2) ⟨1, by decide⟩; norm_num at hs
    exact Submodule.subset_span ⟨⟨3, by decide⟩, hs⟩
  · have hc := trigGen_cos (n := 2) ⟨0, by decide⟩
    simp only [CharP.cast_eq_zero, zero_add, one_mul, mul_zero] at hc
    exact Submodule.subset_span ⟨⟨2, by decide⟩, hc⟩
  · have hc := trigGen_cos (n := 2) ⟨1, by decide⟩; norm_num at hc
    exact Submodule.subset_span ⟨⟨4, by decide⟩, hc⟩

/-- Every function in `trigTwoSpace` is smooth of arbitrary order. -/
theorem contDiff_of_mem_trigTwoSpace {f : ℝ → ℝ} (hf : f ∈ trigTwoSpace)
    {m : WithTop ℕ∞} : ContDiff ℝ m f :=
  contDiff_of_mem_trigSpace (trigTwoSpace_le_trigSpace_two hf)

end TrigonometricSpaces

section PointwiseSchemes

/-- A pointwise interpolation scheme of maximum derivative order $s$ with $N$ constraints at nodes
$t_1, \dots, t_N$, monotone cutoffs $k_1 \le \dots \le k_s \le N$, and $C^s$ space $F$. -/
structure PointwiseInterpScheme where
  /-- Maximum derivative order $s$ appearing in the scheme. -/
  order : ℕ
  /-- Total number $N$ of interpolation conditions. -/
  numConstraints : ℕ
  /-- Evaluation nodes $t_1, \dots, t_N$. -/
  nodes : Fin numConstraints → ℝ
  /-- Block cutoffs $k_1 \le \dots \le k_s \le N$ separating derivative orders. -/
  cutoffs : Fin order → ℕ
  /-- Monotonicity of the block cutoffs. -/
  cutoffs_mono : Monotone cutoffs
  /-- Upper bound on the block cutoffs by $N$. -/
  cutoffs_le : ∀ r : Fin order, cutoffs r ≤ numConstraints
  /-- Candidate function space $F \subseteq (\mathbb{R} \to \mathbb{R})$. -/
  space : Submodule ℝ (ℝ → ℝ)
  /-- Every candidate function in $F$ is $C^s$ on $\mathbb{R}$. -/
  smooth : ∀ f ∈ space, ContDiff ℝ order f

/-- Derivative order for the $i$-th condition (`0`-indexed): the count of cutoffs $k_r \le i$. -/
def PointwiseInterpScheme.derivOrder (S : PointwiseInterpScheme)
    (i : Fin S.numConstraints) : ℕ :=
  (Finset.univ.filter fun r : Fin S.order ↦ S.cutoffs r ≤ i.val).card

theorem PointwiseInterpScheme.derivOrder_def (S : PointwiseInterpScheme)
    (i : Fin S.numConstraints) :
    S.derivOrder i = (Finset.univ.filter fun r : Fin S.order ↦ S.cutoffs r ≤ i.val).card := rfl

/-- Every constraint derivative order in a scheme of order $s$ is at most $s$. -/
theorem PointwiseInterpScheme.derivOrder_le_order (S : PointwiseInterpScheme)
    (i : Fin S.numConstraints) : S.derivOrder i ≤ S.order :=
  (Finset.card_filter_le _ _).trans (by simp)

@[simp, grind =]
theorem PointwiseInterpScheme.derivOrder_of_order_zero (S : PointwiseInterpScheme)
    (h : S.order = 0) (i : Fin S.numConstraints) : S.derivOrder i = 0 :=
  Nat.le_zero.mp ((S.derivOrder_le_order i).trans_eq h)

/-- Concrete witness for the notation discrepancy noted in the module header: for $s = 2$, $N = 4$,
$k_1 = 2, k_2 = 3$, and `0`-indexed node `⟨2, _⟩` ($1$-indexed $i = 3$), `derivOrder = 1` whereas
$\max\{k_r \mid k_r < 3\} = 2 \neq 1$. -/
theorem paperBracketFormula_discrepancy :
    let S : PointwiseInterpScheme :=
      { order := 2, numConstraints := 4, nodes := fun i ↦ i.val, cutoffs := ![2, 3],
        cutoffs_mono := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        cutoffs_le := by intro r; fin_cases r <;> decide
        space := polyFuncSpace 3, smooth := fun _ hf ↦ contDiff_of_mem_polyFuncSpace hf }
    S.derivOrder ⟨2, by decide⟩ = 1 ∧
      (Finset.univ.filter fun r : Fin 2 ↦ S.cutoffs r < 3).sup S.cutoffs = 2 ∧
      (Finset.univ.filter fun r : Fin 2 ↦ S.cutoffs r < 3).sup S.cutoffs ≠
        S.derivOrder ⟨2, by decide⟩ := by decide

/-- Predicate that $f \in S.\mathrm{space}$ satisfies all derivative conditions for $\alpha$. -/
def PointwiseInterpScheme.IsInterpolant (S : PointwiseInterpScheme)
    (α : Fin S.numConstraints → ℝ) (f : ℝ → ℝ) : Prop :=
  f ∈ S.space ∧ ∀ i : Fin S.numConstraints, iteratedDeriv (S.derivOrder i) f (S.nodes i) = α i

theorem PointwiseInterpScheme.isInterpolant_def (S : PointwiseInterpScheme)
    (α : Fin S.numConstraints → ℝ) (f : ℝ → ℝ) :
    S.IsInterpolant α f = (f ∈ S.space ∧
      ∀ i : Fin S.numConstraints, iteratedDeriv (S.derivOrder i) f (S.nodes i) = α i) := rfl

@[simp, grind =]
theorem PointwiseInterpScheme.isInterpolant_iff (S : PointwiseInterpScheme)
    (α : Fin S.numConstraints → ℝ) (f : ℝ → ℝ) :
    S.IsInterpolant α f ↔ f ∈ S.space ∧
      ∀ i : Fin S.numConstraints, iteratedDeriv (S.derivOrder i) f (S.nodes i) = α i := Iff.rfl

/-- Evaluation functional $\delta_{t_i}^{[i]} \in F^*$ sending $f \mapsto f^{(d_i)}(t_i)$. -/
noncomputable def PointwiseInterpScheme.evalFunctional (S : PointwiseInterpScheme)
    (i : Fin S.numConstraints) : Module.Dual ℝ S.space where
  toFun f := iteratedDeriv (S.derivOrder i) f.1 (S.nodes i)
  map_add' f g := by
    have hle : (S.derivOrder i : WithTop ℕ∞) ≤ (S.order : WithTop ℕ∞) := by
      exact_mod_cast S.derivOrder_le_order i
    exact iteratedDeriv_add (((S.smooth f.1 f.2).of_le hle).contDiffAt)
      (((S.smooth g.1 g.2).of_le hle).contDiffAt)
  map_smul' _ _ := by simp

@[simp, grind =]
theorem PointwiseInterpScheme.evalFunctional_apply (S : PointwiseInterpScheme)
    (i : Fin S.numConstraints) (f : S.space) :
    S.evalFunctional i f = iteratedDeriv (S.derivOrder i) f.1 (S.nodes i) := rfl

/-- Characterization of `IsInterpolant` for elements $f \in S.\mathrm{space}$ via
`evalFunctional`. -/
theorem PointwiseInterpScheme.isInterpolant_coe_iff (S : PointwiseInterpScheme)
    (α : Fin S.numConstraints → ℝ) (f : S.space) :
    S.IsInterpolant α f.1 ↔ ∀ i : Fin S.numConstraints, S.evalFunctional i f = α i := by
  simp [PointwiseInterpScheme.IsInterpolant, f.2]

/-- Order-zero scheme $\{t_0, \dots, t_n \mid \mathbb{R}_n[t]\}$ for Lagrange interpolation. -/
noncomputable def lagrangeScheme (n : ℕ) (t : Fin (n + 1) → ℝ) : PointwiseInterpScheme where
  order := 0
  numConstraints := n + 1
  nodes := t
  cutoffs := Fin.elim0
  cutoffs_mono r := Fin.elim0 r
  cutoffs_le r := Fin.elim0 r
  space := polyFuncSpace n
  smooth _ hf := contDiff_of_mem_polyFuncSpace hf

@[simp, grind =]
theorem lagrangeScheme_order (n : ℕ) (t : Fin (n + 1) → ℝ) : (lagrangeScheme n t).order = 0 := rfl

@[simp, grind =]
theorem lagrangeScheme_numConstraints (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (lagrangeScheme n t).numConstraints = n + 1 := rfl

@[simp, grind =]
theorem lagrangeScheme_nodes (n : ℕ) (t : Fin (n + 1) → ℝ) : (lagrangeScheme n t).nodes = t := rfl

@[simp, grind =]
theorem lagrangeScheme_space (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (lagrangeScheme n t).space = polyFuncSpace n := rfl

@[simp, grind =]
theorem lagrangeScheme_derivOrder (n : ℕ) (t : Fin (n + 1) → ℝ)
    (i : Fin (lagrangeScheme n t).numConstraints) : (lagrangeScheme n t).derivOrder i = 0 :=
  PointwiseInterpScheme.derivOrder_of_order_zero _ rfl i

/-- Each evaluation functional of `lagrangeScheme n t` evaluates $f$ at $t_i$. -/
theorem lagrangeScheme_evalFunctional_apply (n : ℕ) (t : Fin (n + 1) → ℝ)
    (i : Fin (lagrangeScheme n t).numConstraints) (f : (lagrangeScheme n t).space) :
    (lagrangeScheme n t).evalFunctional i f = f.1 (t i) := by
  rw [PointwiseInterpScheme.evalFunctional_apply, lagrangeScheme_derivOrder,
    lagrangeScheme_nodes, iteratedDeriv_zero]

/-- General existence and uniqueness criterion: if $\dim(F) = N$ and the evaluation functionals
$\delta_{t_i}^{[i]}$ form a basis of $F^*$, then every $\alpha \in \mathbb{R}^N$ has a unique
solution in $F$. -/
theorem existsUnique_interpolant_of_dualBasis (S : PointwiseInterpScheme)
    (hdim : Module.finrank ℝ S.space = S.numConstraints)
    (bDual : Module.Basis (Fin S.numConstraints) ℝ (Module.Dual ℝ S.space))
    (hb : ∀ i : Fin S.numConstraints, bDual i = S.evalFunctional i)
    (α : Fin S.numConstraints → ℝ) :
    ∃! p : S.space, ∀ i : Fin S.numConstraints, S.evalFunctional i p = α i := by
  have _ : Module.Finite ℝ S.space :=
    (Module.finite_dual_iff ℝ).mp (Module.Finite.of_basis bDual)
  let v : Module.Basis (Fin S.numConstraints) ℝ S.space :=
    Module.finBasisOfFinrankEq ℝ S.space hdim
  let evalEquiv := LinearEquiv.ofBijective (Module.Dual.eval ℝ S.space)
    ⟨v.eval_injective, LinearMap.range_eq_top.mp v.eval_range⟩
  let Φ : S.space ≃ₗ[ℝ] (Fin S.numConstraints → ℝ) := evalEquiv.trans bDual.dualBasis.equivFun
  have hΦ : ∀ p : S.space, ∀ i : Fin S.numConstraints, Φ p i = S.evalFunctional i p := by
    intro p i
    change bDual.dualBasis.equivFun (Module.Dual.eval ℝ S.space p) i = S.evalFunctional i p
    rw [Module.Basis.dualBasis_equivFun, Module.Dual.eval_apply, hb i]
  refine ⟨Φ.symm α, fun i ↦ by rw [← hΦ, Φ.apply_symm_apply], fun p hp ↦ ?_⟩
  exact Φ.injective (funext fun i ↦ by rw [hΦ, hp i, Φ.apply_symm_apply])

/-- Ambient-function formulation of general scheme existence and uniqueness from a dual basis. -/
theorem existsUnique_isInterpolant_of_dualBasis (S : PointwiseInterpScheme)
    (hdim : Module.finrank ℝ S.space = S.numConstraints)
    (bDual : Module.Basis (Fin S.numConstraints) ℝ (Module.Dual ℝ S.space))
    (hb : ∀ i : Fin S.numConstraints, bDual i = S.evalFunctional i)
    (α : Fin S.numConstraints → ℝ) : ∃! f : ℝ → ℝ, S.IsInterpolant α f := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_interpolant_of_dualBasis S hdim bDual hb α
  refine ⟨p.1, (S.isInterpolant_coe_iff α p).mpr hp, fun f hf ↦ ?_⟩
  exact congr_arg Subtype.val (huniq ⟨f, hf.1⟩ ((S.isInterpolant_coe_iff α ⟨f, hf.1⟩).mp hf))

/-- Linear-independence formulation of general scheme existence and uniqueness in `S.space`. -/
theorem existsUnique_interpolant_of_linearIndependent (S : PointwiseInterpScheme)
    [FiniteDimensional ℝ S.space] (hdim : Module.finrank ℝ S.space = S.numConstraints)
    (hli : LinearIndependent ℝ S.evalFunctional) (α : Fin S.numConstraints → ℝ) :
    ∃! p : S.space, ∀ i : Fin S.numConstraints, S.evalFunctional i p = α i := by
  have hcard : Fintype.card (Fin S.numConstraints) = Module.finrank ℝ (Module.Dual ℝ S.space) := by
    rw [Fintype.card_fin, finrank_dual_eq, hdim]
  let bDual := basisOfLinearIndependentOfCardEqFinrank' S.evalFunctional hli hcard
  exact existsUnique_interpolant_of_dualBasis S hdim bDual
    (fun i ↦ congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' S.evalFunctional hli hcard) i)
    α

/-- Ambient-function formulation of general scheme existence and uniqueness from linear
independence of `S.evalFunctional`. -/
theorem existsUnique_isInterpolant_of_linearIndependent (S : PointwiseInterpScheme)
    [FiniteDimensional ℝ S.space] (hdim : Module.finrank ℝ S.space = S.numConstraints)
    (hli : LinearIndependent ℝ S.evalFunctional) (α : Fin S.numConstraints → ℝ) :
    ∃! f : ℝ → ℝ, S.IsInterpolant α f := by
  have hcard : Fintype.card (Fin S.numConstraints) = Module.finrank ℝ (Module.Dual ℝ S.space) := by
    rw [Fintype.card_fin, finrank_dual_eq, hdim]
  let bDual := basisOfLinearIndependentOfCardEqFinrank' S.evalFunctional hli hcard
  exact existsUnique_isInterpolant_of_dualBasis S hdim bDual
    (fun i ↦ congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' S.evalFunctional hli hcard) i)
    α

/-- For pairwise distinct nodes $t_0, \dots, t_n$, `lagrangeScheme n t` has a unique interpolant
given by evaluating `Lagrange.interpolate Finset.univ t α`. -/
theorem existsUnique_lagrangeScheme_interpolant {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : Function.Injective t) (α : Fin (n + 1) → ℝ) :
    (∃! f : ℝ → ℝ, (lagrangeScheme n t).IsInterpolant α f) ∧
      (lagrangeScheme n t).IsInterpolant α
        (fun x ↦ (Lagrange.interpolate Finset.univ t α).eval x) := by
  let bDual : Module.Basis (Fin (n + 1)) ℝ (Module.Dual ℝ (polyFuncSpace n)) :=
    (lagrangeDualBasis ht).map (polySpaceEquivFuncSpace n).symm.dualMap
  have hb : ∀ i : Fin (n + 1), bDual i = (lagrangeScheme n t).evalFunctional i := by
    intro i; ext f
    have h1 : bDual i f = f.1 (t i) := by
      change lagrangeDualBasis ht i ((polySpaceEquivFuncSpace n).symm f) = f.1 (t i)
      rw [lagrangeDualBasis_apply, polySpaceDerivEval_apply, polyDerivEval_apply,
        Function.iterate_zero, id_eq, polySpaceEquivFuncSpace_symm_eval]
    exact h1.trans (lagrangeScheme_evalFunctional_apply n t i f).symm
  refine ⟨existsUnique_isInterpolant_of_dualBasis (lagrangeScheme n t) (finrank_polyFuncSpace n)
    bDual hb α, ?_, fun i ↦ ?_⟩
  · change (fun x ↦ (Lagrange.interpolate Finset.univ t α).eval x) ∈ polyFuncSpace n
    refine mem_polyFuncSpace_iff.mpr ⟨Lagrange.interpolate Finset.univ t α, ?_, rfl⟩
    rw [Polynomial.mem_degreeLE]; exact (Lagrange.degree_interpolate_le α ht.injOn).trans (by simp)
  · rw [lagrangeScheme_derivOrder, lagrangeScheme_nodes, iteratedDeriv_zero]
    exact Lagrange.eval_interpolate_at_node α ht.injOn (Finset.mem_univ i)

/-- Dual-basis expansion of the interpolant: if `pBasis` is biorthogonal to `S.evalFunctional`,
then the unique solution in $F$ for data $\alpha$ is $\sum_{i=1}^N \alpha_i p_i$. -/
theorem interpolant_eq_sum_primalBasis (S : PointwiseInterpScheme)
    (pBasis : Module.Basis (Fin S.numConstraints) ℝ S.space)
    (hbio : ∀ i j : Fin S.numConstraints,
      S.evalFunctional i (pBasis j) = if i = j then 1 else 0)
    (α : Fin S.numConstraints → ℝ) :
    (∀ i : Fin S.numConstraints,
      S.evalFunctional i (∑ j : Fin S.numConstraints, α j • pBasis j) = α i) ∧
    ∀ p : S.space, (∀ i : Fin S.numConstraints, S.evalFunctional i p = α i) →
      p = ∑ j : Fin S.numConstraints, α j • pBasis j := by
  have heval_sum : ∀ c : Fin S.numConstraints → ℝ, ∀ i : Fin S.numConstraints,
      S.evalFunctional i (∑ j : Fin S.numConstraints, c j • pBasis j) = c i :=
    fun c i ↦ by simp [map_sum, map_smul, hbio, smul_eq_mul]
  refine ⟨heval_sum α, fun p hp ↦ ?_⟩
  conv_lhs => rw [← pBasis.sum_repr p]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : pBasis.repr p j = α j := by
    rw [← hp j]; conv_rhs => rw [← pBasis.sum_repr p]
    exact (heval_sum (pBasis.repr p) j).symm
  rw [hrep]

/-- Minimal-degree optimality on `polyFuncSpace n`: if $p_* \in \mathbb{R}_n[t]$ is the unique
interpolant in $S.\mathrm{space}$, any polynomial solution $q$ has $\deg(p_*) \le \deg(q)$ and
$\mathrm{natDegree}(p_*) \le \mathrm{natDegree}(q)$ (with $n < \mathrm{natDegree}(q)$ if
$q \neq p_*$). -/
theorem degree_interpolant_le_of_polyFuncSpace (S : PointwiseInterpScheme) {n : ℕ}
    (hS : S.space = polyFuncSpace n) (α : Fin S.numConstraints → ℝ) (pStar : polySpace n)
    (hpStar : S.IsInterpolant α (polyEvalLinearMap pStar.1))
    (huniq : ∀ f : ℝ → ℝ, S.IsInterpolant α f →
      S.IsInterpolant α (polyEvalLinearMap pStar.1) → f = polyEvalLinearMap pStar.1)
    {q : ℝ[X]}
    (hq : ∀ i : Fin S.numConstraints,
      iteratedDeriv (S.derivOrder i) (fun t ↦ q.eval t) (S.nodes i) = α i) :
    pStar.1.degree ≤ q.degree ∧ pStar.1.natDegree ≤ q.natDegree ∧
      (q ≠ pStar.1 → n < q.natDegree) := by
  by_cases hqdeg : q.degree ≤ n
  · have hqmem : polyEvalLinearMap q ∈ S.space := by
      rw [hS, mem_polyFuncSpace_iff]; exact ⟨q, Polynomial.mem_degreeLE.mpr hqdeg, rfl⟩
    have hq_eq : q = pStar.1 :=
      polyEvalLinearMap_injective (huniq (polyEvalLinearMap q) ⟨hqmem, hq⟩ hpStar)
    subst hq_eq; exact ⟨le_rfl, le_rfl, fun hne ↦ absurd rfl hne⟩
  · push Not at hqdeg
    have hq_ne : q ≠ 0 := by rintro rfl; exact not_lt_bot hqdeg
    have hqn : n < q.natDegree := by
      rw [Polynomial.degree_eq_natDegree hq_ne, Nat.cast_lt] at hqdeg; exact hqdeg
    exact ⟨(Polynomial.mem_degreeLE.mp pStar.2).trans hqdeg.le,
      (mem_polySpace_iff_natDegree.mp pStar.2).trans hqn.le, fun _ ↦ hqn⟩

/-- Minimal-order optimality on `trigSpace n`: if $p_* \in \mathbb{T}_n$ is the unique interpolant
in $S.\mathrm{space}$, then for any $m$ and solution $q \in \mathbb{T}_m$, $p_* \in \mathbb{T}_m$
and either $q = p_*$ or $n < m$. -/
theorem trigOrder_le_of_trigSpace (S : PointwiseInterpScheme) {n : ℕ}
    (hS : S.space = trigSpace n) (α : Fin S.numConstraints → ℝ) (pStar : trigSpace n)
    (hpStar : S.IsInterpolant α pStar.1)
    (huniq : ∀ f : ℝ → ℝ, S.IsInterpolant α f → S.IsInterpolant α pStar.1 → f = pStar.1)
    {m : ℕ} {q : ℝ → ℝ} (hq_mem : q ∈ trigSpace m)
    (hq : ∀ i : Fin S.numConstraints, iteratedDeriv (S.derivOrder i) q (S.nodes i) = α i) :
    (q = pStar.1 ∨ n < m) ∧ pStar.1 ∈ trigSpace m := by
  rcases le_or_gt m n with hmn | hnm
  · have heq : q = pStar.1 := huniq q ⟨hS ▸ trigSpace_mono hmn hq_mem, hq⟩ hpStar
    exact ⟨Or.inl heq, heq ▸ hq_mem⟩
  · exact ⟨Or.inr hnm, trigSpace_mono hnm.le pStar.2⟩

end PointwiseSchemes

section DualBasisMatrix

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluation matrix $\mathbf{A}_{\varepsilon,\mathbf{v}}$ with $(i, j)$ entry $\varepsilon_i(v_j)$
for linear functionals $\varepsilon$ and a basis $\mathbf{v}$ of $V$. -/
noncomputable def dualEvalMatrix (ε : Fin n → Module.Dual ℝ V) (v : Module.Basis (Fin n) ℝ V) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ε i (v j)

theorem dualEvalMatrix_def (ε : Fin n → Module.Dual ℝ V) (v : Module.Basis (Fin n) ℝ V) :
    dualEvalMatrix ε v = Matrix.of fun i j ↦ ε i (v j) := rfl

@[simp, grind =]
theorem dualEvalMatrix_apply (ε : Fin n → Module.Dual ℝ V) (v : Module.Basis (Fin n) ℝ V)
    (i j : Fin n) : dualEvalMatrix ε v i j = ε i (v j) := rfl

/-- For a basis $\mathbf{v}$ of $V$, $\mathbf{A}_{\varepsilon,\mathbf{v}}$ is invertible if and
only if $\varepsilon_1, \dots, \varepsilon_n$ are linearly independent. -/
theorem isUnit_dualEvalMatrix_iff (ε : Fin n → Module.Dual ℝ V)
    (v : Module.Basis (Fin n) ℝ V) : IsUnit (dualEvalMatrix ε v) ↔ LinearIndependent ℝ ε := by
  rw [← Matrix.linearIndependent_row_iff_isUnit]
  have hrow : (dualEvalMatrix ε v).row = v.dualBasis.equivFun.toLinearMap ∘ ε := by
    ext i j; simp [Matrix.row, Module.Basis.dualBasis_equivFun]
  rw [hrow, LinearMap.linearIndependent_iff_of_injOn _ (v.dualBasis.equivFun.injective.injOn)]

/-- Determinant criterion: $\det(\mathbf{A}_{\varepsilon,\mathbf{v}}) \neq 0$ if and only if
$\varepsilon$ is linearly independent. -/
theorem det_dualEvalMatrix_ne_zero_iff (ε : Fin n → Module.Dual ℝ V)
    (v : Module.Basis (Fin n) ℝ V) :
    (dualEvalMatrix ε v).det ≠ 0 ↔ LinearIndependent ℝ ε := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_dualEvalMatrix_iff]

/-- When $\varepsilon$ is a basis of $V^*$, $\mathbf{A}_{\varepsilon,\mathbf{v}}$ is invertible. -/
theorem isUnit_dualEvalMatrix (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V))
    (v : Module.Basis (Fin n) ℝ V) : IsUnit (dualEvalMatrix (⇑ε) v) :=
  (isUnit_dualEvalMatrix_iff (⇑ε) v).mpr ε.linearIndependent

/-- When $\varepsilon$ is a basis of $V^*$, $\det(\mathbf{A}_{\varepsilon,\mathbf{v}}) \neq 0$. -/
theorem det_dualEvalMatrix_ne_zero (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V))
    (v : Module.Basis (Fin n) ℝ V) : (dualEvalMatrix (⇑ε) v).det ≠ 0 :=
  (det_dualEvalMatrix_ne_zero_iff (⇑ε) v).mpr ε.linearIndependent

/-- The primal basis $\{e_1, \dots, e_n\}$ of $V$ dual (biorthogonal) to a basis $\varepsilon$ of
$V^*$. -/
noncomputable def primalBasisOfDual (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V)) :
    Module.Basis (Fin n) ℝ V :=
  let _ : Module.Finite ℝ V := (Module.finite_dual_iff ℝ).mp (Module.Finite.of_basis ε)
  ε.dualBasis.map (Module.evalEquiv ℝ V).symm

/-- Biorthogonality of $\varepsilon$ and `primalBasisOfDual ε`. -/
@[simp, grind =]
theorem apply_primalBasisOfDual (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V)) (i j : Fin n) :
    ε i (primalBasisOfDual ε j) = if i = j then 1 else 0 := by
  let _ : Module.Finite ℝ V := (Module.finite_dual_iff ℝ).mp (Module.Finite.of_basis ε)
  change (Module.evalEquiv ℝ V ((Module.evalEquiv ℝ V).symm (ε.dualBasis j))) (ε i) = _
  rw [LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]

/-- Taking the dual basis of `primalBasisOfDual ε` recovers $\varepsilon$. -/
@[simp, grind =]
theorem dualBasis_primalBasisOfDual (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V)) :
    (primalBasisOfDual ε).dualBasis = ε := by
  apply DFunLike.coe_injective; funext i; refine (primalBasisOfDual ε).ext fun j ↦ ?_
  rw [Module.Basis.dualBasis_apply_self, apply_primalBasisOfDual]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp, grind =]
theorem repr_primalBasisOfDual (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V))
    (x : V) (i : Fin n) : (primalBasisOfDual ε).repr x i = ε i x := by
  rw [← Module.Basis.dualBasis_apply, dualBasis_primalBasisOfDual]

/-- Coordinate column formula: in any reference basis $\mathbf{v}$ of $V$, the $j$-th coordinate of
$e_i$ equals the $(j, i)$ entry of $\mathbf{A}_{\varepsilon,\mathbf{v}}^{-1}$. -/
theorem repr_primalBasisOfDual_eq_inv_col (v : Module.Basis (Fin n) ℝ V)
    (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V)) (i j : Fin n) :
    v.repr (primalBasisOfDual ε i) j = (dualEvalMatrix (⇑ε) v)⁻¹ j i := by
  let A : Matrix (Fin n) (Fin n) ℝ := dualEvalMatrix (⇑ε) v
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ v.repr (primalBasisOfDual ε c) r
  have hAB : A * B = 1 := Matrix.ext fun k c ↦ by
    simp only [Matrix.mul_apply, Matrix.one_apply, A, B, dualEvalMatrix_apply, Matrix.of_apply]
    calc ∑ r : Fin n, ε k (v r) * v.repr (primalBasisOfDual ε c) r
        = ∑ r : Fin n, ε k (v.repr (primalBasisOfDual ε c) r • v r) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ε k (∑ r : Fin n, v.repr (primalBasisOfDual ε c) r • v r) := (map_sum (ε k) _ _).symm
      _ = ε k (primalBasisOfDual ε c) := by rw [v.sum_repr]
      _ = if k = c then 1 else 0 := apply_primalBasisOfDual ε k c
  exact congr_fun (congr_fun (Matrix.inv_eq_right_inv hAB).symm j) i

/-- Explicit expansion of each primal basis vector $e_i$ dual to $\varepsilon$ in terms of any
reference basis $\mathbf{v}$ and the columns of $\mathbf{A}_{\varepsilon,\mathbf{v}}^{-1}$. -/
theorem primalBasisOfDual_eq_sum_inv_col (v : Module.Basis (Fin n) ℝ V)
    (ε : Module.Basis (Fin n) ℝ (Module.Dual ℝ V)) (i : Fin n) :
    primalBasisOfDual ε i = ∑ j : Fin n, (dualEvalMatrix (⇑ε) v)⁻¹ j i • v j := by
  conv_lhs => rw [← v.sum_repr (primalBasisOfDual ε i)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [repr_primalBasisOfDual_eq_inv_col v ε i j]

/-- Dual basis of $V^*$ constructed from $n$ functionals $\varepsilon$ with
$\det(\mathbf{A}_{\varepsilon,\mathbf{v}}) \neq 0$. -/
noncomputable def dualBasisOfDetNeZero (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) :
    Module.Basis (Fin n) ℝ (Module.Dual ℝ V) :=
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis v
  basisOfLinearIndependentOfCardEqFinrank' ε ((det_dualEvalMatrix_ne_zero_iff ε v).mp hdet)
    (by rw [finrank_dual_eq, Module.finrank_eq_card_basis v])

@[simp, grind =]
theorem dualBasisOfDetNeZero_apply (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) (i : Fin n) :
    dualBasisOfDetNeZero v hdet i = ε i := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (Module.Dual ℝ V) := by
    rw [finrank_dual_eq, Module.finrank_eq_card_basis v]
  exact congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' ε
    ((det_dualEvalMatrix_ne_zero_iff ε v).mp hdet) hcard) i

/-- Primal basis of $V$ dual to $\varepsilon$ when
$\det(\mathbf{A}_{\varepsilon,\mathbf{v}}) \neq 0$. -/
noncomputable def primalBasisOfDetNeZero (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) :
    Module.Basis (Fin n) ℝ V :=
  primalBasisOfDual (dualBasisOfDetNeZero v hdet)

/-- Biorthogonality of $\varepsilon$ and `primalBasisOfDetNeZero v hdet`. -/
theorem eval_primalBasisOfDetNeZero (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) (i j : Fin n) :
    ε i (primalBasisOfDetNeZero v hdet j) = if i = j then 1 else 0 := by
  rw [← dualBasisOfDetNeZero_apply v hdet i]
  exact apply_primalBasisOfDual (dualBasisOfDetNeZero v hdet) i j

@[simp, grind =]
theorem repr_primalBasisOfDetNeZero (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) (i j : Fin n) :
    v.repr (primalBasisOfDetNeZero v hdet i) j = (dualEvalMatrix ε v)⁻¹ j i := by
  have heq : dualEvalMatrix (⇑(dualBasisOfDetNeZero v hdet)) v = dualEvalMatrix ε v :=
    Matrix.ext fun _ _ ↦ by simp
  rw [primalBasisOfDetNeZero, repr_primalBasisOfDual_eq_inv_col, heq]

/-- Explicit column-sum formula for `primalBasisOfDetNeZero v hdet`. -/
theorem primalBasisOfDetNeZero_eq_sum (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) (i : Fin n) :
    primalBasisOfDetNeZero v hdet i = ∑ j : Fin n, (dualEvalMatrix ε v)⁻¹ j i • v j := by
  have heq : dualEvalMatrix (⇑(dualBasisOfDetNeZero v hdet)) v = dualEvalMatrix ε v :=
    Matrix.ext fun _ _ ↦ by simp
  rw [primalBasisOfDetNeZero, primalBasisOfDual_eq_sum_inv_col, heq]

/-- Master dual-matrix package: if $\mathbf{v}$ is an $n$-element basis of $V$ and
$\det(\mathbf{A}_{\varepsilon,\mathbf{v}}) \neq 0$, then $\varepsilon$ forms a basis of $V^*$, its
dual primal basis in $V$ is given by the columns of $\mathbf{A}_{\varepsilon,\mathbf{v}}^{-1}$, and
every $\alpha \in \mathbb{R}^n$ has a unique $x \in V$ with $\varepsilon_i(x) = \alpha_i$. -/
theorem basis_of_det_dualEvalMatrix_ne_zero (v : Module.Basis (Fin n) ℝ V)
    {ε : Fin n → Module.Dual ℝ V} (hdet : (dualEvalMatrix ε v).det ≠ 0) :
    (∀ i : Fin n, dualBasisOfDetNeZero v hdet i = ε i) ∧
      (∀ i : Fin n,
        primalBasisOfDetNeZero v hdet i = ∑ j : Fin n, (dualEvalMatrix ε v)⁻¹ j i • v j) ∧
      ∀ α : Fin n → ℝ, ∃! x : V, ∀ i : Fin n, ε i x = α i := by
  refine ⟨dualBasisOfDetNeZero_apply v hdet, primalBasisOfDetNeZero_eq_sum v hdet, fun α ↦ ?_⟩
  let e := primalBasisOfDetNeZero v hdet
  refine ⟨∑ j : Fin n, α j • e j,
    fun i ↦ by simp [e, map_sum, map_smul, eval_primalBasisOfDetNeZero, smul_eq_mul], fun x hx ↦ ?_⟩
  conv_lhs => rw [← e.sum_repr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : e.repr x j = α j := by
    change (primalBasisOfDual (dualBasisOfDetNeZero v hdet)).repr x j = α j
    rw [repr_primalBasisOfDual, dualBasisOfDetNeZero_apply, hx j]
  rw [hrep]

/-- Direct determinant criterion for a `PointwiseInterpScheme`: if `v` is a basis of `S.space` and
`(dualEvalMatrix S.evalFunctional v).det ≠ 0`, then every $\alpha$ admits a unique interpolant
given by expanding along `primalBasisOfDetNeZero v hdet`. -/
theorem PointwiseInterpScheme.existsUnique_of_det_dualEvalMatrix_ne_zero
    (S : PointwiseInterpScheme) (v : Module.Basis (Fin S.numConstraints) ℝ S.space)
    (hdet : (dualEvalMatrix S.evalFunctional v).det ≠ 0) (α : Fin S.numConstraints → ℝ) :
    (∃! f : ℝ → ℝ, S.IsInterpolant α f) ∧
      S.IsInterpolant α ((∑ i : Fin S.numConstraints,
        α i • primalBasisOfDetNeZero v hdet i : S.space) : ℝ → ℝ) := by
  have hdim : Module.finrank ℝ S.space = S.numConstraints := by
    let _ : FiniteDimensional ℝ S.space := Module.Finite.of_basis v
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  exact ⟨existsUnique_isInterpolant_of_dualBasis S hdim (dualBasisOfDetNeZero v hdet)
    (dualBasisOfDetNeZero_apply v hdet) α, (S.isInterpolant_coe_iff α _).mpr
    (interpolant_eq_sum_primalBasis S (primalBasisOfDetNeZero v hdet)
      (eval_primalBasisOfDetNeZero v hdet) α).1⟩

end DualBasisMatrix
end Papers.arxiv_2606_22671
