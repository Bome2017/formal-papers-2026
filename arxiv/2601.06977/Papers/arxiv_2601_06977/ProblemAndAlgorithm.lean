/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengjie Xiong, Yangyang Xu, "Alternating
   Direction Method of Multipliers for nonlinear constrained convex problems and applications to
   distributed resource allocation and constrained machine learning", arXiv:2601.06977 (v2),
   https://arxiv.org/abs/2601.06977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, KKT Conditions, and NL-ADMM Algorithm

Formalizes the structured nonlinearly constrained convex optimization problem `(P)`, the KKT
multiplier assumption, the Nonlinear Alternating Direction Method of Multipliers (NL-ADMM), and
the slack-augmented variable-splitting reformulation from Section 1.2 and Section 3.1 of
Xiong and Xu (`arXiv:2601.06977v2`).

## Main declarations

* `Papers.arxiv_2601_06977.NonnegVec`, `Papers.arxiv_2601_06977.VecLe`,
  `Papers.arxiv_2601_06977.posPart`, `Papers.arxiv_2601_06977.hadamard`,
  `Papers.arxiv_2601_06977.mulVecE`: canonical coordinatewise and Euclidean matrix operations.
* `Papers.arxiv_2601_06977.indEReal`, `Papers.arxiv_2601_06977.indNonneg`,
  `Papers.arxiv_2601_06977.IsProperConvexEReal`, `Papers.arxiv_2601_06977.ComponentConvex`:
  extended-real indicator and convexity predicates.
* `Papers.arxiv_2601_06977.NLConstrainedConvexProblem`, `Papers.arxiv_2601_06977.IsFeasible`:
  structured two-block problem `(P)`.
* `Papers.arxiv_2601_06977.IsKKTPoint`, `Papers.arxiv_2601_06977.HasKKTPoint`: KKT system
  (`Assumption 1`, , ).
* `Papers.arxiv_2601_06977.xSubproblemObj`, `Papers.arxiv_2601_06977.ySubproblemObj`,
  `Papers.arxiv_2601_06977.IsNLADMMTrajectory`: NL-ADMM iteration (`Algorithm 1`,
  , ).
* `Papers.arxiv_2601_06977.reformF`, `Papers.arxiv_2601_06977.reformH`,
  `Papers.arxiv_2601_06977.reformL`, `Papers.arxiv_2601_06977.zSubproblemObj`,
  `Papers.arxiv_2601_06977.isMinOn_xSubproblem_and_sUpdate_iff_isMinOn_zSubproblem`: joint
  slack-augmented reformulation.

## Source correspondence

Read against `main.tex` (`arXiv:2601.06977v2`):

* Problem `(P)` (`main.tex:120-125`, ): `NLConstrainedConvexProblem`, `IsFeasible`.
* Algorithm 1 (`main.tex:144-165`, , ):
  `xSubproblemObj`, `ySubproblemObj`, `IsNLADMMTrajectory`.
* Notations (`main.tex:224-239`): `posPart`, `hadamard`, `indEReal`, `TauCeti.subdifferential`.
* Assumption 1 (`main.tex:337-353`, , ):
  `IsKKTPoint`, `HasKKTPoint`.
* Reformulations (`main.tex:355-396`, ): `reformF`, `reformH`,
  `reformL`, `zSubproblemObj`, `isMinOn_xSubproblem_and_sUpdate_iff_isMinOn_zSubproblem`.
-/

public section
noncomputable section

open Set Topology BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Canonical Euclidean Coordinate Operations and Matrix-Vector Multiplication -/

section EuclideanOps

/-- Componentwise nonnegativity `v ≥ 0` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def NonnegVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, 0 ≤ v i

theorem nonnegVec_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    NonnegVec v ↔ ∀ i : Fin n, 0 ≤ v i := Iff.rfl

theorem nonnegVec_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    NonnegVec v ↔ ∀ i : Fin n, 0 ≤ v i := Iff.rfl

theorem nonnegVec_zero (n : ℕ) : NonnegVec (0 : EuclideanSpace ℝ (Fin n)) :=
  fun _ ↦ le_rfl

/-- Componentwise inequality `u ≤ v` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def VecLe {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, u i ≤ v i

theorem vecLe_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    VecLe u v ↔ ∀ i : Fin n, u i ≤ v i := Iff.rfl

theorem vecLe_iff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    VecLe u v ↔ ∀ i : Fin n, u i ≤ v i := Iff.rfl

theorem vecLe_iff_nonnegVec_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    VecLe u v ↔ NonnegVec (v - u) :=
  ⟨fun h i ↦ sub_nonneg.mpr (h i), fun h i ↦ sub_nonneg.mp (h i)⟩

/-- Componentwise positive part `[v]_+ = max{v, 0}` on `EuclideanSpace ℝ (Fin n)`. -/
def posPart {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ max (v i) 0)

theorem posPart_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    posPart v = WithLp.toLp 2 (fun i : Fin n ↦ max (v i) 0) := by rfl

@[simp]
theorem posPart_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    posPart v i = max (v i) 0 := by rfl

theorem nonnegVec_posPart {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : NonnegVec (posPart v) :=
  fun i ↦ le_max_right (v i) 0

theorem posPart_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    posPart v = 0 ↔ VecLe v 0 := by
  constructor
  · intro h i
    have hi : posPart v i = 0 := by rw [h]; rfl
    rw [posPart_apply, max_eq_right_iff] at hi
    exact hi
  · intro h
    ext i
    rw [posPart_apply, PiLp.zero_apply, max_eq_right_iff]
    exact h i

theorem posPart_of_nonneg {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : NonnegVec v) :
    posPart v = v := by
  ext i
  rw [posPart_apply, max_eq_left (hv i)]

theorem vecLe_posPart {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : VecLe v (posPart v) :=
  fun i ↦ le_max_left (v i) 0

theorem posPart_mono {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (huv : VecLe u v) :
    VecLe (posPart u) (posPart v) :=
  fun i ↦ max_le_max_right 0 (huv i)

theorem norm_sq_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem norm_posPart_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖posPart v‖ ≤ ‖v‖ := by
  have hsq : ‖posPart v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [posPart_apply]
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]
  nlinarith [norm_nonneg (posPart v), norm_nonneg v]

theorem norm_posPart_mono {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (huv : VecLe u v) :
    ‖posPart u‖ ≤ ‖posPart v‖ := by
  have hsq : ‖posPart u‖ ^ 2 ≤ ‖posPart v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ posPart u i := nonnegVec_posPart u i
    have hle : posPart u i ≤ posPart v i := posPart_mono huv i
    nlinarith
  nlinarith [norm_nonneg (posPart u), norm_nonneg (posPart v)]

theorem self_add_posPart_neg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v + posPart (-v) = posPart v := by
  ext i
  simp only [PiLp.add_apply, posPart_apply, PiLp.neg_apply]
  rcases le_total (v i) 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h]; ring

theorem inner_posPart_self {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, posPart v⟫ = ‖posPart v‖ ^ 2 := by
  rw [inner_eq_sum, norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posPart_apply]
  rcases le_total (v i) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

theorem inner_posPart_nonneg_of_vecLe {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (huv : VecLe u v) (hw : NonnegVec w) :
    ⟪u, w⟫ ≤ ⟪v, w⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huv i) (hw i)

theorem inner_sub_posPart_neg_nonneg {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n)} (hs : NonnegVec s) :
    0 ≤ ⟪s - posPart (-a), posPart a⟫ := by
  rw [inner_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [PiLp.sub_apply, posPart_apply, PiLp.neg_apply]
  rcases le_total (a i) 0 with h | h
  · rw [max_eq_right h, mul_zero]
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_zero]
    exact mul_nonneg (hs i) h

theorem norm_sq_add_posPart_neg {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ‖a + posPart (-a)‖ ^ 2 = ‖posPart a‖ ^ 2 := by
  rw [self_add_posPart_neg]

theorem norm_sq_posPart_le_norm_sq_add {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n)} (hs : NonnegVec s) :
    ‖posPart a‖ ^ 2 ≤ ‖a + s‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [posPart_apply, PiLp.add_apply]
  have hsi : 0 ≤ s i := hs i
  rcases le_total (a i) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- Componentwise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ (Fin n)`. -/
def hadamard {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ u i * v i)

theorem hadamard_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    hadamard u v = WithLp.toLp 2 (fun i : Fin n ↦ u i * v i) := by rfl

@[simp]
theorem hadamard_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamard u v i = u i * v i := by rfl

theorem inner_eq_zero_of_hadamard_eq_zero {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (h : hadamard u v = 0) : ⟪u, v⟫ = 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : hadamard u v i = 0 := by rw [h]; rfl
  simpa only [hadamard_apply] using hi

/-- Euclidean matrix-vector multiplication `A x` for `A : Matrix (Fin m) (Fin n) ℝ`. -/
def mulVecE {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

theorem mulVecE_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mulVecE A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

@[simp]
theorem mulVecE_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : mulVecE A x i = ∑ j : Fin n, A i j * x j := by rfl

@[simp]
theorem mulVecE_zero_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecE A 0 = 0 := by
  ext i
  simp [mulVecE_apply]

@[simp]
theorem mulVecE_zero_mat {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mulVecE (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i
  simp [mulVecE_apply]

@[simp]
theorem mulVecE_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    mulVecE A (x + y) = mulVecE A x + mulVecE A y := by
  ext i
  simp only [mulVecE_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem mulVecE_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    mulVecE A (x - y) = mulVecE A x - mulVecE A y := by
  ext i
  simp only [mulVecE_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem mulVecE_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecE A (c • x) = c • mulVecE A x := by
  ext i
  simp only [mulVecE_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem inner_mulVecE_eq_inner_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪mulVecE A x, y⟫ = ⟪x, mulVecE Aᵀ y⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [mulVecE_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end EuclideanOps

/-! ### Extended-Real Indicators and Convexity Predicates -/

section ConvexPredicates

/-- The `0-∞` indicator function `ι_S : EuclideanSpace ℝ (Fin n) → EReal`. -/
def indEReal {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  by classical exact if x ∈ S then (0 : EReal) else ⊤

theorem indEReal_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    indEReal S x = by classical exact if x ∈ S then (0 : EReal) else ⊤ := by rfl

theorem indEReal_of_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    indEReal S x = 0 := by
  classical
  simp only [indEReal_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

theorem indEReal_of_notMem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ S) :
    indEReal S x = ⊤ := by
  classical
  simp only [indEReal_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hx

theorem indEReal_ne_bot {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    indEReal S x ≠ ⊥ := by
  classical
  simp only [indEReal_def]
  split_ifs <;> simp

theorem indEReal_ne_top_iff {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    indEReal S x ≠ ⊤ ↔ x ∈ S := by
  classical
  simp only [indEReal_def]
  split_ifs with hx <;> simp [hx]

/-- The `0-∞` indicator function `ι_+` of the nonnegative orthant `{s | NonnegVec s}`. -/
def indNonneg {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : EReal :=
  indEReal {v | NonnegVec v} s

theorem indNonneg_def {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    indNonneg s = indEReal {v | NonnegVec v} s := by rfl

theorem indNonneg_of_nonneg {n : ℕ} {s : EuclideanSpace ℝ (Fin n)} (hs : NonnegVec s) :
    indNonneg s = 0 :=
  indEReal_of_mem hs

theorem indNonneg_ne_bot {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    indNonneg s ≠ ⊥ :=
  indEReal_ne_bot _ s

theorem indNonneg_ne_top_iff {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    indNonneg s ≠ ⊤ ↔ NonnegVec s :=
  indEReal_ne_top_iff _ s

/-- Properness and epigraph convexity of an extended-real function `f : E → EReal`. -/
@[expose] def IsProperConvexEReal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem isProperConvexEReal_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsProperConvexEReal f ↔
      (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

theorem IsProperConvexEReal.ne_bot {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsProperConvexEReal f) (x : EuclideanSpace ℝ (Fin n)) : f x ≠ ⊥ :=
  hf.1 x

theorem IsProperConvexEReal.exists_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsProperConvexEReal f) : ∃ x, f x ≠ ⊤ :=
  hf.2.1

theorem IsProperConvexEReal.convex_epigraph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsProperConvexEReal f) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  hf.2.2

theorem IsProperConvexEReal.convex_comb_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsProperConvexEReal f) {x y : EuclideanSpace ℝ (Fin n)} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≠ ⊤ ∧
      (f (a • x + b • y)).toReal ≤ a * (f x).toReal + b * (f y).toReal := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx (hf.ne_bot x)).symm
  have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hy (hf.ne_bot y)).symm
  have hmem := hf.convex_epigraph
    (show (x, (f x).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} by
      dsimp only [Set.mem_ofPred_eq]; rw [hfx, EReal.toReal_coe])
    (show (y, (f y).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} by
      dsimp only [Set.mem_ofPred_eq]; rw [hfy, EReal.toReal_coe])
    ha hb hab
  dsimp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
  have htop : f (a • x + b • y) ≠ ⊤ := by
    intro htop
    rw [htop] at hmem
    exact absurd hmem (not_le.mpr (EReal.coe_lt_top _))
  refine ⟨htop, ?_⟩
  have hfc : f (a • x + b • y) = ((f (a • x + b • y)).toReal : EReal) :=
    (EReal.coe_toReal htop (hf.ne_bot _)).symm
  rw [hfc, EReal.coe_le_coe_iff] at hmem
  exact hmem

theorem IsProperConvexEReal.finset_average_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsProperConvexEReal f) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → EuclideanSpace ℝ (Fin n)) (hw : ∀ i ∈ s, f (w i) ≠ ⊤) :
    let avg : EuclideanSpace ℝ (Fin n) := (s.card : ℝ)⁻¹ • ∑ i ∈ s, w i
    f avg ≠ ⊤ ∧ (f avg).toReal ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, (f (w i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have hcard1 : ((insert a (∅ : Finset ι)).card : ℝ) = 1 := by
        rw [Finset.card_insert_of_notMem ha, Finset.card_empty, zero_add, Nat.cast_one]
      have hsum_w : ∑ i ∈ insert a (∅ : Finset ι), w i = w a := Finset.sum_singleton w a
      have hsum_f : ∑ i ∈ insert a (∅ : Finset ι), (f (w i)).toReal = (f (w a)).toReal :=
        Finset.sum_singleton (fun i ↦ (f (w i)).toReal) a
      dsimp only
      rw [hcard1, inv_one, one_smul, one_mul, hsum_w, hsum_f]
      exact ⟨hw a (Finset.mem_singleton_self a), le_rfl⟩
    · obtain ⟨ht_top, ht_le⟩ := ih ht (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      have hcard_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
      have hcard1_pos : (0 : ℝ) < ((insert a t).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
      have hcard_eq : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      let c₁ : ℝ := ((insert a t).card : ℝ)⁻¹
      let c₂ : ℝ := (t.card : ℝ) * ((insert a t).card : ℝ)⁻¹
      have hc₁ : 0 ≤ c₁ := inv_nonneg.mpr hcard1_pos.le
      have hc₂ : 0 ≤ c₂ := mul_nonneg hcard_pos.le hc₁
      have hc12 : c₁ + c₂ = 1 := by
        dsimp only [c₁, c₂]
        have hsum : ((insert a t).card : ℝ)⁻¹ + (t.card : ℝ) * ((insert a t).card : ℝ)⁻¹ =
            (1 + (t.card : ℝ)) * ((insert a t).card : ℝ)⁻¹ := by ring
        rw [hsum, add_comm 1, ← hcard_eq, mul_inv_cancel₀ hcard1_pos.ne']
      have havg_eq : ((insert a t).card : ℝ)⁻¹ • ∑ i ∈ insert a t, w i =
          c₁ • w a + c₂ • ((t.card : ℝ)⁻¹ • ∑ i ∈ t, w i) := by
        rw [Finset.sum_insert ha, smul_add, smul_smul]
        congr 1
        dsimp only [c₂]
        have hscalar : ((insert a t).card : ℝ)⁻¹ =
            (t.card : ℝ) * ((insert a t).card : ℝ)⁻¹ * (t.card : ℝ)⁻¹ := by
          field_simp [hcard_pos.ne', hcard1_pos.ne']
        rw [← hscalar]
      have ha_top : f (w a) ≠ ⊤ := hw a (Finset.mem_insert_self a t)
      obtain ⟨htop', hle'⟩ := hf.convex_comb_le ha_top ht_top hc₁ hc₂ hc12
      dsimp only
      rw [havg_eq]
      refine ⟨htop', ?_⟩
      calc (f (c₁ • w a + c₂ • ((t.card : ℝ)⁻¹ • ∑ i ∈ t, w i))).toReal
        _ ≤ c₁ * (f (w a)).toReal + c₂ * (f ((t.card : ℝ)⁻¹ • ∑ i ∈ t, w i)).toReal := hle'
        _ ≤ c₁ * (f (w a)).toReal + c₂ * ((t.card : ℝ)⁻¹ * ∑ i ∈ t, (f (w i)).toReal) := by
            gcongr
        _ = ((insert a t).card : ℝ)⁻¹ * ∑ i ∈ insert a t, (f (w i)).toReal := by
            rw [Finset.sum_insert ha]
            dsimp only [c₁, c₂]
            have hcancel : (t.card : ℝ) * ((insert a t).card : ℝ)⁻¹ *
                ((t.card : ℝ)⁻¹ * ∑ i ∈ t, (f (w i)).toReal) =
                ((insert a t).card : ℝ)⁻¹ * ∑ i ∈ t, (f (w i)).toReal := by
              field_simp [hcard_pos.ne', hcard1_pos.ne']
            linarith

theorem isProperConvexEReal_coe_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    IsProperConvexEReal (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  calc f (a • p.1 + b • q.1)
    _ ≤ a * f p.1 + b * f q.1 := by
        simpa only [smul_eq_mul] using hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)

theorem isProperConvexEReal_indEReal {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hne : S.Nonempty) (hS : Convex ℝ S) :
    IsProperConvexEReal (indEReal S) := by
  refine ⟨indEReal_ne_bot S, let ⟨x₀, hx₀⟩ := hne; ⟨x₀, (indEReal_ne_top_iff S x₀).mpr hx₀⟩, ?_⟩
  intro p hp q hq a b ha hb hab
  dsimp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
  have hpS : p.1 ∈ S := by
    by_contra hnot
    rw [indEReal_of_notMem hnot] at hp
    exact absurd hp (not_le.mpr (EReal.coe_lt_top _))
  have hqS : q.1 ∈ S := by
    by_contra hnot
    rw [indEReal_of_notMem hnot] at hq
    exact absurd hq (not_le.mpr (EReal.coe_lt_top _))
  rw [indEReal_of_mem hpS, EReal.coe_nonneg] at hp
  rw [indEReal_of_mem hqS, EReal.coe_nonneg] at hq
  change indEReal S (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [indEReal_of_mem (hS hpS hqS ha hb hab), EReal.coe_nonneg]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

theorem isProperConvexEReal_indNonneg (n : ℕ) :
    IsProperConvexEReal (indNonneg (n := n)) := by
  refine isProperConvexEReal_indEReal ⟨0, nonnegVec_zero n⟩ ?_
  intro u hu v hv a b ha hb _ i
  simp only [Set.mem_ofPred_eq, nonnegVec_iff] at hu hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

/-- Componentwise convexity of `h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
@[expose] def ComponentConvex {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j : Fin m, ConvexOn ℝ Set.univ (fun x ↦ h x j)

theorem componentConvex_def {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ComponentConvex h ↔ ∀ j : Fin m, ConvexOn ℝ Set.univ (fun x ↦ h x j) := Iff.rfl

theorem ComponentConvex.convex_comb_le {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ComponentConvex h)
    (x y : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    VecLe (h (a • x + b • y)) (a • h x + b • h y) := by
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [smul_eq_mul] using (hh j).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

theorem ComponentConvex.finset_average_le {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ComponentConvex h)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → EuclideanSpace ℝ (Fin n)) :
    VecLe (h ((s.card : ℝ)⁻¹ • ∑ i ∈ s, w i)) ((s.card : ℝ)⁻¹ • ∑ i ∈ s, h (w i)) := by
  classical
  intro j
  have hconv_j := isProperConvexEReal_coe_of_convexOn (hh j)
  obtain ⟨_, hle⟩ := hconv_j.finset_average_le s hs w (fun _ _ ↦ EReal.coe_ne_top _)
  simp only [EReal.toReal_coe, PiLp.smul_apply, smul_eq_mul] at hle ⊢
  have hsum : ∀ t : Finset ι, (∑ i ∈ t, h (w i)) j = ∑ i ∈ t, h (w i) j := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
  rw [hsum s]
  exact hle

end ConvexPredicates

/-! ### Problem (P), KKT Conditions, NL-ADMM Algorithm, and Reformulation -/

section ProblemAndNLADMM

/-- Structured nonlinearly constrained convex optimization problem `(P)`:
`min_{x ∈ ℝ^{n₁}, y ∈ ℝ^{n₂}} f(x) + g(y)` subject to `h(x) ≤ B y` and `A x + C y = d`. -/
@[ext]
structure NLConstrainedConvexProblem (n₁ n₂ m₁ m₂ : ℕ) where
  /-- Extended-real objective function `f : ℝ^{n₁} → (-∞, +∞]` for the first primal block `x`. -/
  f : EuclideanSpace ℝ (Fin n₁) → EReal
  /-- Extended-real objective function `g : ℝ^{n₂} → (-∞, +∞]` for the second primal block `y`. -/
  g : EuclideanSpace ℝ (Fin n₂) → EReal
  /-- Vector-valued nonlinear inequality constraint map `h : ℝ^{n₁} → ℝ^{m₁}`. -/
  h : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁)
  /-- Linear coupling matrix `A ∈ ℝ^{m₂ × n₁}` acting on `x`. -/
  A : Matrix (Fin m₂) (Fin n₁) ℝ
  /-- Linear coupling matrix `B ∈ ℝ^{m₁ × n₂}` acting on `y` in `h(x) ≤ B y`. -/
  B : Matrix (Fin m₁) (Fin n₂) ℝ
  /-- Linear coupling matrix `C ∈ ℝ^{m₂ × n₂}` acting on `y` in `A x + C y = d`. -/
  C : Matrix (Fin m₂) (Fin n₂) ℝ
  /-- Right-hand side vector `d ∈ ℝ^{m₂}` for the linear equality constraint `A x + C y = d`. -/
  d : EuclideanSpace ℝ (Fin m₂)

/-- Feasibility predicate for problem `(P)`: `h(x) ≤ B y`, `A x + C y = d`, and finite
objective values `f(x) ≠ ⊤`, `g(y) ≠ ⊤`. -/
@[expose] def IsFeasible {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  VecLe (P.h x) (mulVecE P.B y) ∧ mulVecE P.A x + mulVecE P.C y = P.d ∧
    P.f x ≠ ⊤ ∧ P.g y ≠ ⊤

theorem isFeasible_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂)) :
    IsFeasible P x y ↔ VecLe (P.h x) (mulVecE P.B y) ∧ mulVecE P.A x + mulVecE P.C y = P.d ∧
      P.f x ≠ ⊤ ∧ P.g y ≠ ⊤ := Iff.rfl

/-- KKT conditions for problem `(P)` with scaled multipliers `β₁ u₁*` and `β₂ u₂*`
(`Assumption 1`, , ). -/
@[expose] def IsKKTPoint {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n₁)) (yStar : EuclideanSpace ℝ (Fin n₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂)) : Prop :=
  (∃ vf ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n₁))) P.f xStar,
    ∃ zh : Fin m₁ → EuclideanSpace ℝ (Fin n₁),
      (∀ j : Fin m₁, zh j ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n₁))) (fun x ↦ (P.h x j : EReal))
          xStar) ∧
      vf + β₁ • (∑ j : Fin m₁, u₁Star j • zh j) + β₂ • mulVecE P.Aᵀ u₂Star = 0) ∧
  (∃ vg ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n₂))) P.g yStar,
    vg - β₁ • mulVecE P.Bᵀ u₁Star + β₂ • mulVecE P.Cᵀ u₂Star = 0) ∧
  VecLe (P.h xStar) (mulVecE P.B yStar) ∧
  mulVecE P.A xStar + mulVecE P.C yStar = P.d ∧
  NonnegVec u₁Star ∧
  hadamard u₁Star (P.h xStar - mulVecE P.B yStar) = 0

/-- Existence of a KKT point (`Assumption 1`, ). -/
@[expose] def HasKKTPoint {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) : Prop :=
  ∃ xStar yStar u₁Star u₂Star, IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star

theorem IsKKTPoint.isFeasible {n₁ n₂ m₁ m₂ : ℕ} {P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂}
    {β₁ β₂ : ℝ} {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star) :
    IsFeasible P xStar yStar := by
  rcases hkkt with ⟨⟨vf, hvf, _⟩, ⟨vg, hvg, _⟩, hle, heq, _, _⟩
  exact ⟨hle, heq,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hvf,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hvg⟩

/-- Objective of the `x`-subproblem in Algorithm 1. -/
def xSubproblemObj {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (y : EuclideanSpace ℝ (Fin n₂)) (u₁ : EuclideanSpace ℝ (Fin m₁))
    (u₂ : EuclideanSpace ℝ (Fin m₂)) (x : EuclideanSpace ℝ (Fin n₁)) : EReal :=
  P.f x + (((β₁ / 2) * ‖posPart (P.h x - mulVecE P.B y + u₁)‖ ^ 2 +
    (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2 : ℝ) : EReal)

theorem xSubproblemObj_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (y : EuclideanSpace ℝ (Fin n₂)) (u₁ : EuclideanSpace ℝ (Fin m₁))
    (u₂ : EuclideanSpace ℝ (Fin m₂)) (x : EuclideanSpace ℝ (Fin n₁)) :
    xSubproblemObj P β₁ β₂ y u₁ u₂ x =
      P.f x + (((β₁ / 2) * ‖posPart (P.h x - mulVecE P.B y + u₁)‖ ^ 2 +
        (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Objective of the `y`-subproblem in Algorithm 1. -/
def ySubproblemObj {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁))
    (u₁ : EuclideanSpace ℝ (Fin m₁)) (u₂ : EuclideanSpace ℝ (Fin m₂))
    (y : EuclideanSpace ℝ (Fin n₂)) : EReal :=
  P.g y + (((β₁ / 2) * ‖P.h x + s - mulVecE P.B y + u₁‖ ^ 2 +
    (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2 : ℝ) : EReal)

theorem ySubproblemObj_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁))
    (u₁ : EuclideanSpace ℝ (Fin m₁)) (u₂ : EuclideanSpace ℝ (Fin m₂))
    (y : EuclideanSpace ℝ (Fin n₂)) :
    ySubproblemObj P β₁ β₂ x s u₁ u₂ y =
      P.g y + (((β₁ / 2) * ‖P.h x + s - mulVecE P.B y + u₁‖ ^ 2 +
        (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Sequence generated by NL-ADMM (`Algorithm 1`, , ),
initialized with `u₁ 0 ≥ 0` and updating `(x (k+1), s (k+1), y (k+1), u₁ (k+1), u₂ (k+1))`
for each `k = 0, 1, 2, ...`. -/
@[expose] def IsNLADMMTrajectory {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂)) : Prop :=
  NonnegVec (u₁ 0) ∧
  ∀ k : ℕ,
    IsMinOn (xSubproblemObj P β₁ β₂ (y k) (u₁ k) (u₂ k)) Set.univ (x (k + 1)) ∧
    s (k + 1) = posPart (-P.h (x (k + 1)) + mulVecE P.B (y k) - u₁ k) ∧
    IsMinOn (ySubproblemObj P β₁ β₂ (x (k + 1)) (s (k + 1)) (u₁ k) (u₂ k)) Set.univ (y (k + 1)) ∧
    u₁ (k + 1) = u₁ k + γ₁ • (P.h (x (k + 1)) + s (k + 1) - mulVecE P.B (y (k + 1))) ∧
    u₂ (k + 1) = u₂ k + γ₂ • (mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d)

theorem IsNLADMMTrajectory.nonneg_s {n₁ n₂ m₁ m₂ : ℕ}
    {P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂} {β₁ β₂ γ₁ γ₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n₁)} {s : ℕ → EuclideanSpace ℝ (Fin m₁)}
    {y : ℕ → EuclideanSpace ℝ (Fin n₂)} {u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)}
    {u₂ : ℕ → EuclideanSpace ℝ (Fin m₂)}
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂) (k : ℕ) :
    NonnegVec (s (k + 1)) := by
  rw [(htraj.2 k).2.1]
  exact nonnegVec_posPart _

/-- Reformulated objective `F(x, s) := f(x) + ι_+(s)` (`main.tex:364`). -/
def reformF {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁)) : EReal :=
  P.f x + indNonneg s

theorem reformF_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁)) :
    reformF P x s = P.f x + indNonneg s := by rfl

theorem reformF_of_nonneg {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) {s : EuclideanSpace ℝ (Fin m₁)} (hs : NonnegVec s) :
    reformF P x s = P.f x := by
  rw [reformF_def, indNonneg_of_nonneg hs, add_zero]

/-- Reformulated nonlinear constraint operator `H(x, s) := h(x) + s` (`main.tex:365`). -/
def reformH {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁)) : EuclideanSpace ℝ (Fin m₁) :=
  P.h x + s

theorem reformH_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (s : EuclideanSpace ℝ (Fin m₁)) :
    reformH P x s = P.h x + s := by rfl

/-- Reformulated affine constraint operator `L(x) := A x - d` (`main.tex:366`). -/
def reformL {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin m₂) :=
  mulVecE P.A x - P.d

theorem reformL_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : EuclideanSpace ℝ (Fin n₁)) :
    reformL P x = mulVecE P.A x - P.d := by rfl

/-- Joint `(x, s)` subproblem objective in reformulation. -/
def zSubproblemObj {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (y : EuclideanSpace ℝ (Fin n₂)) (u₁ : EuclideanSpace ℝ (Fin m₁))
    (u₂ : EuclideanSpace ℝ (Fin m₂)) (z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin m₁)) :
    EReal :=
  reformF P z.1 z.2 + (((β₁ / 2) * ‖reformH P z.1 z.2 - mulVecE P.B y + u₁‖ ^ 2 +
    (β₂ / 2) * ‖reformL P z.1 + mulVecE P.C y + u₂‖ ^ 2 : ℝ) : EReal)

theorem zSubproblemObj_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (β₁ β₂ : ℝ) (y : EuclideanSpace ℝ (Fin n₂)) (u₁ : EuclideanSpace ℝ (Fin m₁))
    (u₂ : EuclideanSpace ℝ (Fin m₂)) (z : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin m₁)) :
    zSubproblemObj P β₁ β₂ y u₁ u₂ z =
      reformF P z.1 z.2 + (((β₁ / 2) * ‖reformH P z.1 z.2 - mulVecE P.B y + u₁‖ ^ 2 +
        (β₂ / 2) * ‖reformL P z.1 + mulVecE P.C y + u₂‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Equivalence between sequential `(x, s)` updates
and the joint `(x, s)` minimization (, `main.tex:379-396`). -/
theorem isMinOn_xSubproblem_and_sUpdate_iff_isMinOn_zSubproblem
    {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hf_bot : ∀ x, P.f x ≠ ⊥) (hf_top : ∃ x₀, P.f x₀ ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n₂)) (u₁ : EuclideanSpace ℝ (Fin m₁))
    (u₂ : EuclideanSpace ℝ (Fin m₂))
    (x' : EuclideanSpace ℝ (Fin n₁)) (s' : EuclideanSpace ℝ (Fin m₁)) :
    (IsMinOn (xSubproblemObj P β₁ β₂ y u₁ u₂) Set.univ x' ∧
      s' = posPart (-P.h x' + mulVecE P.B y - u₁)) ↔
      IsMinOn (zSubproblemObj P β₁ β₂ y u₁ u₂) Set.univ (x', s') := by
  have halg_id : ∀ x : EuclideanSpace ℝ (Fin n₁),
      reformH P x (posPart (-P.h x + mulVecE P.B y - u₁)) - mulVecE P.B y + u₁ =
        posPart (P.h x - mulVecE P.B y + u₁) := by
    intro x
    have hneg : -P.h x + mulVecE P.B y - u₁ = -(P.h x - mulVecE P.B y + u₁) := by abel
    calc reformH P x (posPart (-P.h x + mulVecE P.B y - u₁)) - mulVecE P.B y + u₁
      _ = (P.h x - mulVecE P.B y + u₁) + posPart (-(P.h x - mulVecE P.B y + u₁)) := by
          rw [reformH_def, hneg]; abel
      _ = posPart (P.h x - mulVecE P.B y + u₁) := self_add_posPart_neg _
  have hL_id : ∀ x : EuclideanSpace ℝ (Fin n₁),
      reformL P x + mulVecE P.C y + u₂ = mulVecE P.A x + mulVecE P.C y - P.d + u₂ := by
    intro x
    rw [reformL_def]; abel
  have hz_at_opt : ∀ x : EuclideanSpace ℝ (Fin n₁),
      zSubproblemObj P β₁ β₂ y u₁ u₂ (x, posPart (-P.h x + mulVecE P.B y - u₁)) =
        xSubproblemObj P β₁ β₂ y u₁ u₂ x := by
    intro x
    rw [zSubproblemObj_def, reformF_of_nonneg P x (nonnegVec_posPart _), halg_id x, hL_id x,
      xSubproblemObj_def]
  constructor
  · rintro ⟨hx', hs'⟩ ⟨x, s⟩ _
    change zSubproblemObj P β₁ β₂ y u₁ u₂ (x', s') ≤ zSubproblemObj P β₁ β₂ y u₁ u₂ (x, s)
    rw [hs', hz_at_opt x']
    by_cases hs : NonnegVec s
    · rw [zSubproblemObj_def, reformF_of_nonneg P x hs, hL_id x]
      have hquad : ‖posPart (P.h x - mulVecE P.B y + u₁)‖ ^ 2 ≤
          ‖reformH P x s - mulVecE P.B y + u₁‖ ^ 2 := by
        have hrw : reformH P x s - mulVecE P.B y + u₁ = (P.h x - mulVecE P.B y + u₁) + s := by
          rw [reformH_def]; abel
        rw [hrw]
        exact norm_sq_posPart_le_norm_sq_add _ hs
      have hreal : ((β₁ / 2) * ‖posPart (P.h x - mulVecE P.B y + u₁)‖ ^ 2 +
            (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2) ≤
          ((β₁ / 2) * ‖reformH P x s - mulVecE P.B y + u₁‖ ^ 2 +
            (β₂ / 2) * ‖mulVecE P.A x + mulVecE P.C y - P.d + u₂‖ ^ 2) := by
        nlinarith
      exact (hx' (Set.mem_univ x)).trans
        (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hreal))
    · have htop : indNonneg s = ⊤ := by
        by_contra hnt
        exact hs ((indNonneg_ne_top_iff s).mp hnt)
      rw [zSubproblemObj_def, reformF_def, htop, EReal.add_top_of_ne_bot (hf_bot x),
        EReal.top_add_coe]
      exact le_top
  · intro hz
    obtain ⟨x₀, hx₀⟩ := hf_top
    have hz_x₀_ne_top : zSubproblemObj P β₁ β₂ y u₁ u₂ (x₀, 0) ≠ ⊤ := by
      rw [zSubproblemObj_def, reformF_of_nonneg P x₀ (nonnegVec_zero m₁),
        (EReal.coe_toReal hx₀ (hf_bot x₀)).symm, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    have hz_opt_ne_top : zSubproblemObj P β₁ β₂ y u₁ u₂ (x', s') ≠ ⊤ := by
      intro htop
      have hle0 : zSubproblemObj P β₁ β₂ y u₁ u₂ (x', s') ≤
          zSubproblemObj P β₁ β₂ y u₁ u₂ (x₀, 0) := hz (Set.mem_univ (x₀, 0))
      rw [htop, top_le_iff] at hle0
      exact hz_x₀_ne_top hle0
    have hs'_nonneg : NonnegVec s' := by
      by_contra hnot
      have htop : indNonneg s' = ⊤ := by
        by_contra hnt
        exact hnot ((indNonneg_ne_top_iff s').mp hnt)
      apply hz_opt_ne_top
      rw [zSubproblemObj_def, reformF_def, htop, EReal.add_top_of_ne_bot (hf_bot x'),
        EReal.top_add_coe]
    have hfx'_ne_top : P.f x' ≠ ⊤ := by
      intro htop
      apply hz_opt_ne_top
      rw [zSubproblemObj_def, reformF_of_nonneg P x' hs'_nonneg, htop, EReal.top_add_coe]
    have hs'_eq : s' = posPart (-P.h x' + mulVecE P.B y - u₁) := by
      have hle : zSubproblemObj P β₁ β₂ y u₁ u₂ (x', s') ≤
          zSubproblemObj P β₁ β₂ y u₁ u₂ (x', posPart (-P.h x' + mulVecE P.B y - u₁)) :=
        hz (Set.mem_univ _)
      rw [hz_at_opt x', zSubproblemObj_def, reformF_of_nonneg P x' hs'_nonneg,
        xSubproblemObj_def, hL_id x', (EReal.coe_toReal hfx'_ne_top (hf_bot x')).symm,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      let a := P.h x' - mulVecE P.B y + u₁
      have hneg : -P.h x' + mulVecE P.B y - u₁ = -a := by dsimp only [a]; abel
      rw [hneg]
      have hrw : reformH P x' s' - mulVecE P.B y + u₁ = a + s' := by
        rw [reformH_def]; dsimp only [a]; abel
      rw [hrw] at hle
      have hsq_eq : ‖a + s'‖ ^ 2 = ‖posPart a‖ ^ 2 :=
        le_antisymm (by nlinarith) (norm_sq_posPart_le_norm_sq_add a hs'_nonneg)
      rw [norm_sq_eq_sum, norm_sq_eq_sum] at hsq_eq
      ext j
      have hj_le : ∀ i : Fin m₁, (posPart a i) ^ 2 ≤ ((a + s') i) ^ 2 := by
        intro i
        simp only [posPart_apply, PiLp.add_apply]
        have hsi := hs'_nonneg i
        rcases le_total (a i) 0 with hi | hi
        · rw [max_eq_right hi, zero_pow two_ne_zero]; exact sq_nonneg (a i + s' i)
        · rw [max_eq_left hi]; nlinarith
      have hj_eq : ((a + s') j) ^ 2 = (posPart a j) ^ 2 :=
        ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hj_le i)).mp
          hsq_eq.symm j (Finset.mem_univ j)).symm
      simp only [PiLp.add_apply, posPart_apply, PiLp.neg_apply] at hj_eq ⊢
      have hsj := hs'_nonneg j
      rcases le_total (a j) 0 with hj | hj
      · rw [max_eq_right hj, zero_pow two_ne_zero] at hj_eq
        rw [max_eq_left (neg_nonneg.mpr hj)]
        have hzero : a j + s' j = 0 := sq_eq_zero_iff.mp hj_eq
        linarith
      · rw [max_eq_left hj] at hj_eq
        rw [max_eq_right (neg_nonpos.mpr hj)]
        have hcases : a j + s' j = a j ∨ a j + s' j = -(a j) := sq_eq_sq_iff_eq_or_eq_neg.mp hj_eq
        rcases hcases with h1 | h2
        · linarith
        · linarith
    refine ⟨fun x _ ↦ ?_, hs'_eq⟩
    calc xSubproblemObj P β₁ β₂ y u₁ u₂ x'
      _ = zSubproblemObj P β₁ β₂ y u₁ u₂ (x', s') := by rw [hs'_eq, hz_at_opt x']
      _ ≤ zSubproblemObj P β₁ β₂ y u₁ u₂ (x, posPart (-P.h x + mulVecE P.B y - u₁)) :=
          hz (Set.mem_univ _)
      _ = xSubproblemObj P β₁ β₂ y u₁ u₂ x := hz_at_opt x

end ProblemAndNLADMM

end Papers.arxiv_2601_06977
