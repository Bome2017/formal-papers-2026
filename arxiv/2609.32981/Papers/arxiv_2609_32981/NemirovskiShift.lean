module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.Prelims
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Nemirovski Shift Operators, Literal Erratum, and Prefix-Support Bounds

This module formalizes the block-decomposed Nemirovski shift operators, the formal erratum for
the unshifted literal lower-bound construction in Section 5 (`\label{sec:lower}`), the repaired
operator properties, the general gap lower bound `nemirovskiGap_of_ortho`, and coordinate-prefix
support preservation under exact QP steps for *Primal Methods for Constrained Variational
Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds* (`arXiv:2609.32981`,
compiled source `main_5.tex`).

## Main declarations

* `splitFirst`, `splitSecond`, `joinVec`, `nemirovskiEi`, `nemirovskiM`, `nemirovskiMT`:
  block decomposition on `EuclideanSpace ℝ (Fin (n + n))` and triangular shift operators.
* `literalShiftOp`, `erratum_thm_lb_literal`:
  formal refutation of the unshifted literal construction and `‖z‖^2 - 1` constraint.
* `nemirovskiOp`, `nemirovskiOp_monotone`, `nemirovskiOp_lipschitz`, `nemirovskiOp_assumpF`,
  `nemirovskiGap_of_ortho`:
  repaired shifted Nemirovski operator, Lipschitz/Assumption 2.1 properties, and duality-gap bound.
* `IsSupportedPrefix`, `isSupportedPrefix_nemirovskiOp`, `isSupportedPrefix_exactQP_step`:
  coordinate-prefix support predicates and one-step preservation under exact QP updates.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:lower}`:
* `\label{thm:lb_nonlip}`, `\label{thm:lb_lip}` (operator construction and gap lemma):
  `erratum_thm_lb_literal`, `nemirovskiOp`, `nemirovskiGap_of_ortho`,
  `isSupportedPrefix_exactQP_step`.

## Formalization Notes

* `\label{thm:lb_nonlip}` and `\label{thm:lb_lip}` (`arXiv:2609.32981`, `main_5.tex` lines
  559–603): the literal operator $F_U(x, y) = (L U^\top S U y, -L U^\top S^\top U x)$ vanishes at
  $(0, 0)$ and is skew-symmetric, making $(0, 0)$ a $0$-weak-solution; and $g(z) = \lVert z\rVert^2
  - 1$ violates global $L_g$-Lipschitz continuity in `AssumpG` (while theorem statements use
  $d = \lceil L/(2\epsilon)\rceil$ vs $d = 2n$ in proofs). Using `smoothedBallG` and the shift
  $+(1/(2\sqrt{n})) U^\top e_0$ repairs both discrepancies.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_32981

/-! ### Block Decomposition and Nemirovski Shift Operators -/

section NemirovskiOperators

private lemma inner_symm_eq_inner_map {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : EuclideanSpace ℝ (Fin n)) : ⟪U.symm a, b⟫_ℝ = ⟪a, U b⟫_ℝ := by
  rw [← U.inner_map_map (U.symm a) b, U.apply_symm_apply]

/-- First `n`-dimensional block of `z : EuclideanSpace ℝ (Fin (n + n))`. -/
def splitFirst {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castAdd n i))

/-- Second `n`-dimensional block of `z : EuclideanSpace ℝ (Fin (n + n))`. -/
def splitSecond {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.natAdd n i))

/-- Combine two `n`-dimensional vectors `(x, y)` into `EuclideanSpace ℝ (Fin (n + n))`. -/
def joinVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (fun k : Fin (n + n) ↦ if h : k.1 < n then x ⟨k.1, h⟩ else y ⟨k.1 - n, by omega⟩)

/-- Definitional unfolding of `splitFirst`. -/
theorem splitFirst_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    splitFirst z = WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castAdd n i)) := rfl

/-- Definitional unfolding of `splitSecond`. -/
theorem splitSecond_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    splitSecond z = WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.natAdd n i)) := rfl

/-- Definitional unfolding of `joinVec`. -/
theorem joinVec_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : joinVec x y = WithLp.toLp 2
    (fun k : Fin (n + n) ↦ if h : k.1 < n then x ⟨k.1, h⟩ else y ⟨k.1 - n, by omega⟩) := rfl

@[simp, grind =] theorem splitFirst_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n)))
    (i : Fin n) : splitFirst z i = z (Fin.castAdd n i) := rfl

@[simp, grind =] theorem splitSecond_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n)))
    (i : Fin n) : splitSecond z i = z (Fin.natAdd n i) := rfl

@[simp, grind =] theorem joinVec_castAdd {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    joinVec x y (Fin.castAdd n i) = x i := by
  change (if h : (Fin.castAdd n i).1 < n then x ⟨(Fin.castAdd n i).1, h⟩
    else y ⟨(Fin.castAdd n i).1 - n, by omega⟩) = x i
  split_ifs with h <;> [rfl; exact absurd i.isLt (by simp at h)]

@[simp, grind =] theorem joinVec_natAdd {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    joinVec x y (Fin.natAdd n i) = y i := by
  change (if h : (Fin.natAdd n i).1 < n then x ⟨(Fin.natAdd n i).1, h⟩
    else y ⟨(Fin.natAdd n i).1 - n, by omega⟩) = y i
  split_ifs with h
  · have hval : (Fin.natAdd n i).1 = n + i.1 := rfl; omega
  · exact congrArg y (Fin.ext (by change (n + i.1) - n = i.1; omega))

@[simp] theorem splitFirst_joinVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    splitFirst (joinVec x y) = x := by ext i; simp

@[simp] theorem splitSecond_joinVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    splitSecond (joinVec x y) = y := by ext i; simp

@[simp] theorem joinVec_split {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    joinVec (splitFirst z) (splitSecond z) = z := by
  ext k; by_cases hk : k.1 < n
  · rw [show k = Fin.castAdd n ⟨k.1, hk⟩ from Fin.ext rfl, joinVec_castAdd, splitFirst_apply]
  · rw [show k = Fin.natAdd n ⟨k.1 - n, by omega⟩ from Fin.ext (by simp; omega),
      joinVec_natAdd, splitSecond_apply]

/-- Block extensionality for `EuclideanSpace ℝ (Fin (n + n))`. -/
theorem split_ext {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))}
    (h1 : splitFirst z₁ = splitFirst z₂) (h2 : splitSecond z₁ = splitSecond z₂) : z₁ = z₂ := by
  rw [← joinVec_split z₁, ← joinVec_split z₂, h1, h2]

@[simp] theorem splitFirst_zero {n : ℕ} :
    splitFirst (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by ext i; simp

@[simp] theorem splitSecond_zero {n : ℕ} :
    splitSecond (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by ext i; simp

@[simp] theorem joinVec_zero {n : ℕ} : joinVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  apply split_ext <;> simp

/-- Linearity of `splitFirst` under addition. -/
theorem splitFirst_add {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    splitFirst (z₁ + z₂) = splitFirst z₁ + splitFirst z₂ := by ext i; simp

/-- Linearity of `splitSecond` under addition. -/
theorem splitSecond_add {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    splitSecond (z₁ + z₂) = splitSecond z₁ + splitSecond z₂ := by ext i; simp

/-- Linearity of `splitFirst` under subtraction. -/
theorem splitFirst_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    splitFirst (z₁ - z₂) = splitFirst z₁ - splitFirst z₂ := by ext i; simp

/-- Linearity of `splitSecond` under subtraction. -/
theorem splitSecond_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    splitSecond (z₁ - z₂) = splitSecond z₁ - splitSecond z₂ := by ext i; simp

/-- Linearity of `splitFirst` under scalar multiplication. -/
theorem splitFirst_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    splitFirst (c • z) = c • splitFirst z := by ext i; simp

/-- Linearity of `splitSecond` under scalar multiplication. -/
theorem splitSecond_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    splitSecond (c • z) = c • splitSecond z := by ext i; simp

/-- Linearity of `joinVec` under addition. -/
theorem joinVec_add {n : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    joinVec x₁ y₁ + joinVec x₂ y₂ = joinVec (x₁ + x₂) (y₁ + y₂) := by
  apply split_ext <;> simp [splitFirst_add, splitSecond_add]

/-- Linearity of `joinVec` under subtraction. -/
theorem joinVec_sub {n : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    joinVec x₁ y₁ - joinVec x₂ y₂ = joinVec (x₁ - x₂) (y₁ - y₂) := by
  apply split_ext <;> simp [splitFirst_sub, splitSecond_sub]

/-- Linearity of `joinVec` under scalar multiplication. -/
theorem joinVec_smul {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    c • joinVec x y = joinVec (c • x) (c • y) := by
  apply split_ext <;> simp [splitFirst_smul, splitSecond_smul]

/-- Inner product decomposition for `joinVec`. -/
theorem inner_joinVec {n : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪joinVec x₁ y₁, joinVec x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]; simp only [joinVec_castAdd, joinVec_natAdd]

/-- Block inner product decomposition via `splitFirst` and `splitSecond`. -/
theorem inner_split {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    ⟪z₁, z₂⟫_ℝ = ⟪splitFirst z₁, splitFirst z₂⟫_ℝ + ⟪splitSecond z₁, splitSecond z₂⟫_ℝ := by
  simpa only [joinVec_split] using
    inner_joinVec (splitFirst z₁) (splitFirst z₂) (splitSecond z₁) (splitSecond z₂)

/-- Squared norm decomposition for `joinVec`. -/
theorem norm_sq_joinVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖joinVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_joinVec]

/-- Block squared norm decomposition via `splitFirst` and `splitSecond`. -/
theorem norm_sq_split {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖z‖ ^ 2 = ‖splitFirst z‖ ^ 2 + ‖splitSecond z‖ ^ 2 := by
  simpa only [joinVec_split] using norm_sq_joinVec (splitFirst z) (splitSecond z)

/-- Coordinate unit vector `e_k` in `EuclideanSpace ℝ (Fin n)` defined without `[NeZero n]`. -/
def nemirovskiEi {n : ℕ} (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = k then 1 else 0)

/-- Definitional unfolding of `nemirovskiEi`. -/
theorem nemirovskiEi_def {n : ℕ} (k : ℕ) : (nemirovskiEi k : EuclideanSpace ℝ (Fin n)) =
    WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = k then 1 else 0) := rfl

@[simp, grind =] theorem nemirovskiEi_apply {n : ℕ} (k : ℕ) (i : Fin n) :
    (nemirovskiEi k : EuclideanSpace ℝ (Fin n)) i = if i.1 = k then 1 else 0 := rfl

/-- Identification of `nemirovskiEi k` with `EuclideanSpace.single` when `k < n`. -/
theorem nemirovskiEi_eq_single {n : ℕ} {k : ℕ} (hk : k < n) :
    (nemirovskiEi k : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single ⟨k, hk⟩ 1 := by
  ext i; simp [PiLp.single_apply, Fin.ext_iff, eq_comm]

/-- Inner product with `nemirovskiEi k` extracts coordinate `k`. -/
theorem inner_nemirovskiEi {n : ℕ} {k : ℕ} (hk : k < n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪(nemirovskiEi k : EuclideanSpace ℝ (Fin n)), x⟫_ℝ = x ⟨k, hk⟩ := by
  rw [nemirovskiEi_eq_single hk, EuclideanSpace.inner_single_left]; simp

/-- Unit norm of `nemirovskiEi k` when `k < n`. -/
theorem norm_nemirovskiEi {n : ℕ} {k : ℕ} (hk : k < n) :
    ‖(nemirovskiEi k : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [nemirovskiEi_eq_single hk]; simp

/-- Lower-triangular difference operator `(M x)_0 = x_0`, `(M x)_i = x_i - x_{i-1}`. -/
def nemirovskiM {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then x i else x i - x ⟨i.1 - 1, by omega⟩)

/-- Upper-triangular difference operator `(Mᵀ y)_i = y_i - y_{i+1}` (`i + 1 < n`). -/
def nemirovskiMT {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then y i - y ⟨i.1 + 1, h⟩ else y i)

/-- Definitional unfolding of `nemirovskiM`. -/
theorem nemirovskiM_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : nemirovskiM x =
    WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then x i else x i - x ⟨i.1 - 1, by omega⟩) := rfl

/-- Definitional unfolding of `nemirovskiMT`. -/
theorem nemirovskiMT_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : nemirovskiMT y =
    WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then y i - y ⟨i.1 + 1, h⟩ else y i) := rfl

@[simp, grind =] theorem nemirovskiM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nemirovskiM x i = if i.1 = 0 then x i else x i - x ⟨i.1 - 1, by omega⟩ := rfl

@[simp, grind =] theorem nemirovskiMT_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nemirovskiMT y i = if h : i.1 + 1 < n then y i - y ⟨i.1 + 1, h⟩ else y i := rfl

/-- `nemirovskiM` vanishes at `0`. -/
theorem nemirovskiM_zero {n : ℕ} : nemirovskiM (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp only [nemirovskiM_apply, PiLp.zero_apply]; split_ifs <;> simp

/-- `nemirovskiMT` vanishes at `0`. -/
theorem nemirovskiMT_zero {n : ℕ} : nemirovskiMT (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp only [nemirovskiMT_apply, PiLp.zero_apply]; split_ifs <;> simp

/-- Linearity of `nemirovskiM` under subtraction. -/
theorem nemirovskiM_sub {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    nemirovskiM (x₁ - x₂) = nemirovskiM x₁ - nemirovskiM x₂ := by
  ext i; simp only [nemirovskiM_apply, PiLp.sub_apply]; split_ifs <;> ring

/-- Linearity of `nemirovskiMT` under subtraction. -/
theorem nemirovskiMT_sub {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    nemirovskiMT (y₁ - y₂) = nemirovskiMT y₁ - nemirovskiMT y₂ := by
  ext i; simp only [nemirovskiMT_apply, PiLp.sub_apply]; split_ifs <;> ring

private lemma inner_shift_adj {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (fun i : Fin n ↦ if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0), y⟫_ℝ =
      ⟪x, WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then y ⟨i.1 + 1, h⟩ else 0)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      show (if 0 < (0 : Fin (m + 1)).1 then x ⟨(0 : Fin (m + 1)).1 - 1, by omega⟩ else 0) = 0 by
        simp,
      show (if h : (Fin.last m).1 + 1 < m + 1 then y ⟨(Fin.last m).1 + 1, h⟩ else 0) = 0 by
        split_ifs with h <;> [exfalso; rfl]; simp at h, mul_zero, zero_mul, zero_add, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (if 0 < j.succ.1 then x ⟨j.succ.1 - 1, by omega⟩ else 0) = x j.castSucc by
        simp only [show 0 < j.succ.1 by simp, ↓reduceIte]
        exact congrArg x.ofLp (Fin.ext (by simp)),
      show (if h : j.castSucc.1 + 1 < m + 1 then y ⟨j.castSucc.1 + 1, h⟩ else 0) = y j.succ by
        simp only [show j.castSucc.1 + 1 < m + 1 by simp [j.isLt], ↓reduceDIte]
        exact congrArg y.ofLp (Fin.ext (by simp)), mul_comm]

/-- Adjoint identity `⟪nemirovskiM x, y⟫_ℝ = ⟪x, nemirovskiMT y⟫_ℝ`. -/
theorem inner_nemirovskiM_eq_nemirovskiMT {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪nemirovskiM x, y⟫_ℝ = ⟪x, nemirovskiMT y⟫_ℝ := by
  let sx : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0)
  let sy : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then y ⟨i.1 + 1, h⟩ else 0)
  have hM : nemirovskiM x = x - sx := by
    ext i; simp only [nemirovskiM_apply, PiLp.sub_apply, sx]; by_cases hi : i.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.pos_of_ne_zero hi) h)]
  have hMT : nemirovskiMT y = y - sy := by
    ext i; simp only [nemirovskiMT_apply, PiLp.sub_apply, sy]; split_ifs <;> ring
  rw [hM, hMT, inner_sub_left, inner_sub_right, inner_shift_adj x y]

/-- Operator norm bound `‖nemirovskiM x‖ ≤ 2 * ‖x‖`. -/
theorem norm_nemirovskiM_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖nemirovskiM x‖ ≤ 2 * ‖x‖ := by
  let s : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0)
  have hdecomp : nemirovskiM x = x - s := by
    ext i; simp only [nemirovskiM_apply, PiLp.sub_apply, s]; by_cases hi : i.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.pos_of_ne_zero hi) h)]
  have hs_sq : ‖s‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, show s 0 = 0 by simp [s], mul_zero, zero_add,
        Finset.sum_congr rfl fun (i : Fin m) _ ↦ by
          rw [show s i.succ = x i.castSucc by simp [s]; rfl]]
      linarith [mul_self_nonneg (x (Fin.last m))]
  have hs_le : ‖s‖ ≤ ‖x‖ := by nlinarith [norm_nonneg s, norm_nonneg x]
  calc ‖nemirovskiM x‖ = ‖x - s‖ := by rw [hdecomp]
    _ ≤ ‖x‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ := by linarith

/-- Operator norm bound `‖nemirovskiMT y‖ ≤ 2 * ‖y‖`. -/
theorem norm_nemirovskiMT_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖nemirovskiMT y‖ ≤ 2 * ‖y‖ := by
  let s : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 + 1 < n then y ⟨i.1 + 1, h⟩ else 0)
  have hdecomp : nemirovskiMT y = y - s := by
    ext i; simp only [nemirovskiMT_apply, PiLp.sub_apply, s]; split_ifs <;> ring
  have hs_sq : ‖s‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, show s (Fin.last m) = 0 by simp [s],
        mul_zero, add_zero, Finset.sum_congr rfl fun (i : Fin m) _ ↦ by
          rw [show s i.castSucc = y i.succ by simp [s]; rfl]]
      linarith [mul_self_nonneg (y 0)]
  have hs_le : ‖s‖ ≤ ‖y‖ := by nlinarith [norm_nonneg s, norm_nonneg y]
  calc ‖nemirovskiMT y‖ = ‖y - s‖ := by rw [hdecomp]
    _ ≤ ‖y‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ 2 * ‖y‖ := by linarith

/-! ### Erratum for Literal Lower-Bound Construction -/

/-- Literal shift-operator construction used in the lower-bound proofs:
$F_U(x, y) = (L U^\top S U y, -L U^\top S^\top U x)$. -/
def literalShiftOp {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin (n + n)) :=
  L • joinVec
    (U.symm (WithLp.toLp 2 (fun i : Fin n ↦
      if h : i.1 + 1 < n then U (splitSecond z) ⟨i.1 + 1, h⟩ else 0)))
    (-U.symm (WithLp.toLp 2 (fun i : Fin n ↦
      if 0 < i.1 then U (splitFirst z) ⟨i.1 - 1, by omega⟩ else 0)))

/-- Definitional unfolding of `literalShiftOp`. -/
theorem literalShiftOp_def {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : literalShiftOp L U z = L • joinVec
      (U.symm (WithLp.toLp 2 (fun i : Fin n ↦
        if h : i.1 + 1 < n then U (splitSecond z) ⟨i.1 + 1, h⟩ else 0)))
      (-U.symm (WithLp.toLp 2 (fun i : Fin n ↦
        if 0 < i.1 then U (splitFirst z) ⟨i.1 - 1, by omega⟩ else 0))) := rfl

@[simp, grind =] theorem literalShiftOp_zero {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    literalShiftOp L U 0 = 0 := by
  rw [literalShiftOp_def]; simp only [splitSecond_zero, splitFirst_zero, map_zero]
  rw [show (WithLp.toLp 2 (fun i : Fin n ↦
      if h : i.1 + 1 < n then (0 : EuclideanSpace ℝ (Fin n)) ⟨i.1 + 1, h⟩ else 0)) = 0 by ext; simp,
    show (WithLp.toLp 2 (fun i : Fin n ↦
      if 0 < i.1 then (0 : EuclideanSpace ℝ (Fin n)) ⟨i.1 - 1, by omega⟩ else 0)) = 0 by ext; simp,
    map_zero, neg_zero, joinVec_zero, smul_zero]

/-- Skew-symmetry identity `⟪literalShiftOp L U z, z⟫_ℝ = 0`. -/
theorem inner_literalShiftOp_self {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : ⟪literalShiftOp L U z, z⟫_ℝ = 0 := by
  rw [literalShiftOp_def]; conv_rhs => rw [← mul_zero L]
  rw [real_inner_smul_left]; congr 1; conv_lhs => rhs; rw [← joinVec_split z]
  rw [inner_joinVec, inner_neg_left, inner_symm_eq_inner_map, inner_symm_eq_inner_map,
    real_inner_comm (U (splitFirst z)), ← inner_shift_adj (U (splitFirst z)) (U (splitSecond z)),
    real_inner_comm, add_neg_cancel]

/-- Formal erratum for the literal lower-bound construction: `0` is already an exact
`0`-weak-solution for `literalShiftOp L U` on both `‖z‖^2 - 1` and `smoothedBallG`, and
`z ↦ ‖z‖^2 - 1` fails global Lipschitz continuity in `AssumpG`. -/
theorem erratum_thm_lb_literal {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsWeakEpsSol (literalShiftOp L U) (fun (_ : Fin 1) z ↦ ‖z‖ ^ 2 - 1) 0 0 ∧
    IsWeakEpsSol (literalShiftOp L U) smoothedBallG 0 0 ∧
    ∀ gradG D Lg lg,
      ¬ AssumpG (fun (_ : Fin 1) (z : EuclideanSpace ℝ (Fin (n + n))) ↦ ‖z‖ ^ 2 - 1)
          gradG D Lg lg := by
  refine ⟨⟨fun z _ ↦ ?_, fun _ ↦ by norm_num⟩, ⟨fun z _ ↦ ?_, fun _ ↦ by
    simp [smoothedBallG_apply]⟩, fun gradG D Lg lg hG ↦ ?_⟩
  · simp [zero_sub, inner_neg_right, inner_literalShiftOp_self]
  · simp [zero_sub, inner_neg_right, inner_literalShiftOp_self]
  · have hLg : 0 ≤ Lg := hG.Lg_nonneg
    let e0 : EuclideanSpace ℝ (Fin (n + n)) := nemirovskiEi 0
    have he0_norm : ‖e0‖ = 1 := norm_nemirovskiEi (by omega : 0 < n + n)
    have hlip := hG.lipschitz 0 ((Lg + 1) • e0) 0
    simp only [sub_zero, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Lg + 1),
      he0_norm, mul_one, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hlip
    have hval : |(Lg + 1) ^ 2 - 1 - (-1)| = (Lg + 1) ^ 2 := by
      rw [show (Lg + 1) ^ 2 - 1 - (-1) = (Lg + 1) ^ 2 by ring]; exact abs_of_nonneg (sq_nonneg _)
    rw [hval] at hlip; nlinarith

/-! ### Repaired Nemirovski Operator, Gap Lemma, and Prefix Support -/

/-- Repaired Nemirovski variational inequality operator on `EuclideanSpace ℝ (Fin (n + n))`:
`F(x, y) = (L / 3) • (U⁻¹ Mᵀ U y, -U⁻¹ M U x + (1 / (2 √n)) U⁻¹ e₀)`. -/
def nemirovskiOp {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin (n + n)) :=
  (L / 3) • joinVec (U.symm (nemirovskiMT (U (splitSecond z))))
    (-U.symm (nemirovskiM (U (splitFirst z))) +
      (1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0))

/-- Definitional unfolding of `nemirovskiOp`. -/
theorem nemirovskiOp_def {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    nemirovskiOp L U z = (L / 3) • joinVec (U.symm (nemirovskiMT (U (splitSecond z))))
      (-U.symm (nemirovskiM (U (splitFirst z))) +
        (1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0)) := rfl

@[simp, grind =] theorem splitFirst_nemirovskiOp {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    splitFirst (nemirovskiOp L U z) = (L / 3) • U.symm (nemirovskiMT (U (splitSecond z))) := by
  rw [nemirovskiOp_def, splitFirst_smul, splitFirst_joinVec]

@[simp, grind =] theorem splitSecond_nemirovskiOp {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : splitSecond (nemirovskiOp L U z) =
    (L / 3) • (-U.symm (nemirovskiM (U (splitFirst z))) +
      (1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0)) := by
  rw [nemirovskiOp_def, splitSecond_smul, splitSecond_joinVec]

/-- Difference of `nemirovskiOp` cancels the constant linear shift. -/
theorem nemirovskiOp_sub_eq {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    nemirovskiOp L U z₁ - nemirovskiOp L U z₂ =
      (L / 3) • joinVec (U.symm (nemirovskiMT (U (splitSecond z₁ - splitSecond z₂))))
        (-U.symm (nemirovskiM (U (splitFirst z₁ - splitFirst z₂)))) := by
  rw [nemirovskiOp_def, nemirovskiOp_def, ← smul_sub, joinVec_sub]; congr 2
  · rw [← map_sub, ← nemirovskiMT_sub, ← map_sub]
  · rw [show -U.symm (nemirovskiM (U (splitFirst z₁))) +
        (1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0) -
        (-U.symm (nemirovskiM (U (splitFirst z₂))) +
          (1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0)) =
        -(U.symm (nemirovskiM (U (splitFirst z₁))) -
          U.symm (nemirovskiM (U (splitFirst z₂)))) by abel,
      ← map_sub, ← nemirovskiM_sub, ← map_sub]

/-- Skew-symmetry of `nemirovskiOp` differences: `⟪F z₁ - F z₂, z₁ - z₂⟫_ℝ = 0`. -/
theorem nemirovskiOp_inner_sub {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    ⟪nemirovskiOp L U z₁ - nemirovskiOp L U z₂, z₁ - z₂⟫_ℝ = 0 := by
  rw [nemirovskiOp_sub_eq, real_inner_smul_left,
    show z₁ - z₂ = joinVec (splitFirst z₁ - splitFirst z₂) (splitSecond z₁ - splitSecond z₂) by
      rw [← joinVec_sub, joinVec_split, joinVec_split],
    inner_joinVec, inner_neg_left,
    show ⟪U.symm (nemirovskiMT (U (splitSecond z₁ - splitSecond z₂))),
        splitFirst z₁ - splitFirst z₂⟫_ℝ =
      ⟪U.symm (nemirovskiM (U (splitFirst z₁ - splitFirst z₂))),
        splitSecond z₁ - splitSecond z₂⟫_ℝ by
      rw [inner_symm_eq_inner_map, inner_symm_eq_inner_map, real_inner_comm,
        ← inner_nemirovskiM_eq_nemirovskiMT, real_inner_comm], add_neg_cancel, mul_zero]

/-- Global monotonicity of `nemirovskiOp L U`. -/
theorem nemirovskiOp_monotone {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (nemirovskiOp L U) :=
  fun z₁ _ z₂ _ ↦ by rw [nemirovskiOp_inner_sub]

/-- Lipschitz continuity of `nemirovskiOp L U` with constant `(2 / 3) * L`. -/
theorem nemirovskiOp_lipschitz {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n))) :
    ‖nemirovskiOp L U z₁ - nemirovskiOp L U z₂‖ ≤ (2 / 3 * L) * ‖z₁ - z₂‖ := by
  have hsq : ‖nemirovskiOp L U z₁ - nemirovskiOp L U z₂‖ ^ 2 ≤ (2 / 3 * L * ‖z₁ - z₂‖) ^ 2 := by
    rw [nemirovskiOp_sub_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_joinVec, norm_neg, U.symm.norm_map, U.symm.norm_map]
    have hm1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_nemirovskiMT_le (U (splitSecond z₁ - splitSecond z₂))) 2
    have hm2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_nemirovskiM_le (U (splitFirst z₁ - splitFirst z₂))) 2
    rw [U.norm_map, mul_pow] at hm1 hm2
    have hnorm : ‖z₁ - z₂‖ ^ 2 =
        ‖splitFirst z₁ - splitFirst z₂‖ ^ 2 + ‖splitSecond z₁ - splitSecond z₂‖ ^ 2 := by
      rw [← splitFirst_sub, ← splitSecond_sub, norm_sq_split]
    calc (L / 3) ^ 2 * (‖nemirovskiMT (U (splitSecond z₁ - splitSecond z₂))‖ ^ 2 +
          ‖nemirovskiM (U (splitFirst z₁ - splitFirst z₂))‖ ^ 2)
        ≤ (L / 3) ^ 2 * (4 * ‖z₁ - z₂‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (2 / 3 * L * ‖z₁ - z₂‖) ^ 2 := by ring
  nlinarith [norm_nonneg (nemirovskiOp L U z₁ - nemirovskiOp L U z₂),
    mul_nonneg (by positivity : 0 ≤ 2 / 3 * L) (norm_nonneg (z₁ - z₂))]

/-- `nemirovskiOp L U` satisfies `AssumpF` with radius `1` and bound `L`. -/
theorem nemirovskiOp_assumpF {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    AssumpF (nemirovskiOp L U) 1 L := by
  refine ⟨hL, nemirovskiOp_monotone L U,
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 / 3 * L)) fun z₁ z₂ ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / 3 * L)] using
        nemirovskiOp_lipschitz hL U z₁ z₂).continuous, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hdiff_le : ‖nemirovskiOp L U z - nemirovskiOp L U 0‖ ≤ 2 / 3 * L :=
    (nemirovskiOp_lipschitz hL U z 0).trans (by
      rw [sub_zero]; exact mul_le_of_le_one_right (by positivity) hz_norm)
  have h0_eq : nemirovskiOp L U 0 =
      (L / 3) • joinVec 0 ((1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0)) := by
    simp only [nemirovskiOp_def, splitFirst_zero, splitSecond_zero, map_zero, nemirovskiMT_zero,
      nemirovskiM_zero, neg_zero, zero_add]
  have h0_norm : ‖nemirovskiOp L U 0‖ ≤ 1 / 6 * L := by
    rw [h0_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖joinVec (0 : EuclideanSpace ℝ (Fin n))
        ((1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0))‖ ^ 2 = (1 / (2 * Real.sqrt n)) ^ 2 := by
      rw [norm_sq_joinVec, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_smul,
        Real.norm_of_nonneg (by positivity), U.symm.norm_map,
        norm_nemirovskiEi (by omega : 0 < n), mul_one]
    have hnorm_j : ‖joinVec (0 : EuclideanSpace ℝ (Fin n))
        ((1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0))‖ = 1 / (2 * Real.sqrt n) := by
      nlinarith [norm_nonneg (joinVec (0 : EuclideanSpace ℝ (Fin n))
        ((1 / (2 * Real.sqrt n)) • U.symm (nemirovskiEi 0))),
        (by positivity : 0 ≤ 1 / (2 * Real.sqrt n))]
    have hsqrt1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hdiv : 1 / (2 * Real.sqrt n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [hnorm_j]; nlinarith
  have htri := norm_add_le (nemirovskiOp L U z - nemirovskiOp L U 0) (nemirovskiOp L U 0)
  rw [sub_add_cancel] at htri; linarith

private lemma nemirovskiOp_inner_split {n : ℕ} (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (xStar yStar xHat yHat : EuclideanSpace ℝ (Fin n)) :
    ⟪nemirovskiOp L U (joinVec xStar yStar), joinVec xHat yHat - joinVec xStar yStar⟫_ℝ =
      (L / 3) * (⟪nemirovskiMT (U yStar), U xHat⟫_ℝ - ⟪nemirovskiM (U xStar), U yHat⟫_ℝ +
        (1 / (2 * Real.sqrt n)) * ⟪U.symm (nemirovskiEi 0), yHat - yStar⟫_ℝ) := by
  rw [nemirovskiOp_def, splitFirst_joinVec, splitSecond_joinVec, joinVec_sub,
    real_inner_smul_left, inner_joinVec]; congr 1
  rw [inner_sub_right, inner_sub_right, inner_add_left, inner_add_left, inner_neg_left,
    inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    inner_symm_eq_inner_map U (nemirovskiMT (U yStar)) xHat,
    inner_symm_eq_inner_map U (nemirovskiMT (U yStar)) xStar,
    inner_symm_eq_inner_map U (nemirovskiM (U xStar)) yHat,
    inner_symm_eq_inner_map U (nemirovskiM (U xStar)) yStar,
    inner_sub_right (U.symm (nemirovskiEi 0)) yHat yStar]
  have hcancel : ⟪nemirovskiMT (U yStar), U xStar⟫_ℝ = ⟪nemirovskiM (U xStar), U yStar⟫_ℝ := by
    rw [real_inner_comm, ← inner_nemirovskiM_eq_nemirovskiMT]
  linarith

private lemma norm_sq_prefix_const {n m : ℕ} (hm : m ≤ n) (c : ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < m then c else 0)‖ ^ 2 = (m : ℝ) * c ^ 2 := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < m then c else 0)
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show ∑ i : Fin n, v i * v i = ∑ i : Fin n, (if i.1 < m then c ^ 2 else 0) from
    Finset.sum_congr rfl fun i _ ↦ by simp only [v]; split_ifs <;> ring, ← Finset.sum_filter]
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ i.1 < m)).card = m :=
    Finset.card_eq_of_equiv_fin ⟨fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩,
      fun j ↦ ⟨⟨j.1, j.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul]

private lemma nemirovskiM_prefix_const {n k : ℕ} (hk0 : 1 ≤ k) (a : ℝ) :
    nemirovskiM (WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k then a else 0)) =
      a • (nemirovskiEi 0 - nemirovskiEi k) := by
  ext i; simp only [nemirovskiM_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    nemirovskiEi_apply]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show 0 < k from hk0) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (by omega))]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
    by_cases hik : i.1 < k
    · simp [hik, show i.1 - 1 < k by omega, hik.ne]
    · by_cases hieq : i.1 = k
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
          ite_eq_left_iff.mpr (fun h ↦ absurd (show i.1 - 1 < k by omega) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hieq h)]; ring
      · simp [hik, hieq, show ¬ i.1 - 1 < k by omega]

private lemma nemirovskiMT_prefix_const {n k : ℕ} (hk : k < n) (s : ℝ) :
    nemirovskiMT (WithLp.toLp 2 (fun i : Fin n ↦ if i.1 ≤ k then s else 0)) =
      s • nemirovskiEi k := by
  ext i; rw [PiLp.smul_apply, smul_eq_mul, nemirovskiMT_apply, nemirovskiEi_apply]
  by_cases hin : i.1 + 1 < n
  · simp only [hin, ↓reduceDIte]
    by_cases hk1 : i.1 < k
    · simp [hk1.le, (show i.1 + 1 ≤ k from hk1), hk1.ne]
    · by_cases hk2 : i.1 = k
      · have hns : ¬ (⟨i.1 + 1, hin⟩ : Fin n).1 ≤ k := by change ¬ i.1 + 1 ≤ k; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk2.le h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hns),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]; ring
      · have hni : ¬ i.1 ≤ k := by omega
        have hns : ¬ (⟨i.1 + 1, hin⟩ : Fin n).1 ≤ k := by change ¬ i.1 + 1 ≤ k; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hns),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]; ring
  · simp only [hin, ↓reduceDIte]; by_cases hk2 : i.1 = k
    · simp [hk2]
    · simp [hk2, not_le.mpr (show k < i.1 by omega)]

/-- Explicit Nemirovski gap lemma: if `k < n` and both blocks of `zHat` are orthogonal to
`U.symm (nemirovskiEi k)`, then there exists `zStar ∈ feasibleSet smoothedBallG` whose
duality gap against `zHat` is at least `L / (8 * n)` (strictly greater when `0 < L`). -/
theorem nemirovskiGap_of_ortho {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {L : ℝ} (hL : 0 ≤ L)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {zHat : EuclideanSpace ℝ (Fin (n + n))}
    (hxk : ⟪U.symm (nemirovskiEi k), splitFirst zHat⟫_ℝ = 0)
    (hyk : ⟪U.symm (nemirovskiEi k), splitSecond zHat⟫_ℝ = 0) :
    ∃ zStar ∈ feasibleSet (smoothedBallG (d := n + n)),
      L / (8 * (n : ℝ)) ≤ ⟪nemirovskiOp L U zStar, zHat - zStar⟫_ℝ ∧
        (0 < L → L / (8 * (n : ℝ)) < ⟪nemirovskiOp L U zStar, zHat - zStar⟫_ℝ) := by
  let xHat := splitFirst zHat; let yHat := splitSecond zHat
  have hzHat_eq : zHat = joinVec xHat yHat := (joinVec_split zHat).symm
  cases k with
  | zero =>
    let yStar : EuclideanSpace ℝ (Fin n) := -(U.symm (nemirovskiEi 0))
    let zStar : EuclideanSpace ℝ (Fin (n + n)) := joinVec 0 yStar
    have hzStar_feas : zStar ∈ feasibleSet (smoothedBallG (d := n + n)) := by
      rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖zStar‖ ^ 2 = 1 := by
        rw [norm_sq_joinVec, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_neg,
          U.symm.norm_map, norm_nemirovskiEi (by omega : 0 < n), one_pow]
      nlinarith [norm_nonneg zStar]
    have hgap : ⟪nemirovskiOp L U zStar, zHat - zStar⟫_ℝ = L / (6 * Real.sqrt n) := by
      rw [hzHat_eq, nemirovskiOp_inner_split, map_zero, nemirovskiM_zero, inner_zero_left, sub_zero]
      have hMT : nemirovskiMT (U yStar) = -(nemirovskiEi 0 : EuclideanSpace ℝ (Fin n)) := by
        have hUy : U yStar = WithLp.toLp 2 (fun i : Fin n ↦ if i.1 ≤ 0 then (-1 : ℝ) else 0) := by
          rw [show yStar = -(U.symm (nemirovskiEi 0)) from rfl, map_neg, U.apply_symm_apply]
          ext i; by_cases hi0 : i.1 = 0 <;> simp [hi0]
        rw [hUy, nemirovskiMT_prefix_const (by omega : 0 < n) (-1), neg_smul, one_smul]
      have hinner0 : ⟪U.symm (nemirovskiEi 0), yHat - yStar⟫_ℝ = 1 := by
        rw [inner_sub_right, hyk, zero_sub, inner_neg_right, U.symm.inner_map_map,
          real_inner_self_eq_norm_sq, norm_nemirovskiEi (by omega : 0 < n), one_pow, neg_neg]
      rw [hMT, inner_neg_left, ← inner_symm_eq_inner_map, hxk, neg_zero, zero_add, hinner0,
        mul_one]
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      field_simp [hsq_pos.ne']; ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq_le : Real.sqrt n ≤ n := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.sqrt_nonneg n, Real.sq_sqrt hn_pos.le]
    refine ⟨zStar, hzStar_feas, ?_, fun hLpos ↦ ?_⟩
    · rw [hgap]; exact div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
    · rw [hgap]; exact div_lt_div_of_pos_left hLpos (by positivity) (by nlinarith)
  | succ k' =>
    let k := k' + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let c : ℝ := 1 / (2 * Real.sqrt n); let t : ℝ := 1 / (2 * Real.sqrt k)
    let s : ℝ := Real.sqrt 3 / (2 * Real.sqrt (k + 1))
    let yHat0 : ℝ := ⟪U.symm (nemirovskiEi 0), yHat⟫_ℝ
    let a : ℝ := if 0 ≤ yHat0 then -t else t
    let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k then a else 0)
    let vy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 ≤ k then -s else 0)
    let zStar : EuclideanSpace ℝ (Fin (n + n)) := joinVec (U.symm vx) (U.symm vy)
    have hvx_sq : ‖vx‖ ^ 2 = 1 / 4 := by
      rw [norm_sq_prefix_const hk.le a, show a ^ 2 = t ^ 2 by dsimp [a]; split_ifs <;> ring]
      dsimp only [t]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]
      field_simp [hk_pos.ne']; ring
    have hvy_sq : ‖vy‖ ^ 2 = 3 / 4 := by
      rw [show vy = WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k + 1 then -s else 0) by
        ext i; simp [vy], norm_sq_prefix_const hk (-s), neg_sq]
      dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hk1_pos.le]
      field_simp [hk1_pos.ne']; dsimp only [k]; push_cast; ring
    have hzStar_feas : zStar ∈ feasibleSet (smoothedBallG (d := n + n)) := by
      rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖zStar‖ ^ 2 = 1 := by
        rw [norm_sq_joinVec, U.symm.norm_map, U.symm.norm_map, hvx_sq, hvy_sq]; norm_num
      nlinarith [norm_nonneg zStar]
    have hMvx : nemirovskiM (U (U.symm vx)) = a • (nemirovskiEi 0 - nemirovskiEi k) := by
      rw [U.apply_symm_apply]; exact nemirovskiM_prefix_const (by dsimp [k]; omega) a
    have hMTvy : nemirovskiMT (U (U.symm vy)) = (-s) • nemirovskiEi k := by
      rw [U.apply_symm_apply]; exact nemirovskiMT_prefix_const hk (-s)
    have hterm1 : ⟪nemirovskiMT (U (U.symm vy)), U xHat⟫_ℝ = 0 := by
      rw [hMTvy, real_inner_smul_left, ← inner_symm_eq_inner_map, hxk, mul_zero]
    have hterm2 : -⟪nemirovskiM (U (U.symm vx)), U yHat⟫_ℝ = -a * yHat0 := by
      rw [hMvx, real_inner_smul_left, inner_sub_left, ← inner_symm_eq_inner_map,
        ← inner_symm_eq_inner_map, hyk, sub_zero]; dsimp only [yHat0]; ring
    have hterm3 : ⟪U.symm (nemirovskiEi 0), yHat - U.symm vy⟫_ℝ = yHat0 + s := by
      rw [inner_sub_right, show ⟪U.symm (nemirovskiEi 0), U.symm vy⟫_ℝ = -s by
        rw [inner_symm_eq_inner_map, U.apply_symm_apply, inner_nemirovskiEi (by omega : 0 < n)]
        simp [vy]]; dsimp only [yHat0]; ring
    have hcancel_nn : 0 ≤ -a * yHat0 + c * yHat0 := by
      have hc_le_t : c ≤ t := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk.le)) zero_le_two)
      have hc_nn : 0 ≤ c := by dsimp [c]; positivity
      have hcy : -c * |yHat0| ≤ c * yHat0 := by nlinarith [neg_abs_le yHat0]
      have hay : -a * yHat0 = t * |yHat0| := by
        dsimp only [a]; split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_neg (not_le.mp h0)]; ring
      nlinarith [mul_le_mul_of_nonneg_right hc_le_t (abs_nonneg yHat0)]
    have hcs_ge : Real.sqrt 3 / (4 * (n : ℝ)) ≤ c * s := by
      dsimp only [c, s]
      have hprod : Real.sqrt n * Real.sqrt (k + 1) ≤ (n : ℝ) := by
        calc Real.sqrt n * Real.sqrt (k + 1) ≤ Real.sqrt n * Real.sqrt n :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk))
                (Real.sqrt_nonneg _)
          _ = n := Real.mul_self_sqrt hn_pos.le
      rw [div_mul_div_comm, show (1 : ℝ) * Real.sqrt 3 = Real.sqrt 3 by ring,
        show 2 * Real.sqrt n * (2 * Real.sqrt (k + 1)) = 4 * (Real.sqrt n * Real.sqrt (k + 1)) by
          ring]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by positivity) (by linarith)
    have hgap_ge : L * (Real.sqrt 3 / (12 * (n : ℝ))) ≤
        ⟪nemirovskiOp L U zStar, zHat - zStar⟫_ℝ := by
      rw [hzHat_eq, show zStar = joinVec (U.symm vx) (U.symm vy) from rfl,
        nemirovskiOp_inner_split, hterm1, zero_sub,
        show -⟪nemirovskiM (U (U.symm vx)), U yHat⟫_ℝ = -a * yHat0 from hterm2, hterm3]
      have hinner_ge : Real.sqrt 3 / (4 * (n : ℝ)) ≤
          -a * yHat0 + (1 / (2 * Real.sqrt n)) * (yHat0 + s) := by
        change Real.sqrt 3 / (4 * (n : ℝ)) ≤ -a * yHat0 + c * (yHat0 + s); linarith
      calc L * (Real.sqrt 3 / (12 * (n : ℝ))) = (L / 3) * (Real.sqrt 3 / (4 * (n : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hinner_ge (by positivity)
    have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcoef_gt : 1 / (8 * (n : ℝ)) < Real.sqrt 3 / (12 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨zStar, hzStar_feas, ?_, fun hLpos ↦ ?_⟩
    · rw [show L / (8 * (n : ℝ)) = L * (1 / (8 * (n : ℝ))) by ring]
      exact (mul_le_mul_of_nonneg_left hcoef_gt.le hL).trans hgap_ge
    · rw [show L / (8 * (n : ℝ)) = L * (1 / (8 * (n : ℝ))) by ring]
      exact (mul_lt_mul_of_pos_left hcoef_gt hLpos).trans_le hgap_ge

/-- Coordinate-prefix support predicate: `x i = 0` for all `i.1 ≥ k`. -/
def IsSupportedPrefix {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, k ≤ i.1 → x i = 0

/-- Definitional unfolding of `IsSupportedPrefix`. -/
theorem isSupportedPrefix_def {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsSupportedPrefix k x = (∀ i : Fin n, k ≤ i.1 → x i = 0) := rfl

@[simp, grind =] theorem isSupportedPrefix_iff {n : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsSupportedPrefix k x ↔ ∀ i : Fin n, k ≤ i.1 → x i = 0 := Iff.rfl

/-- Zero vector has prefix support at every index `k`. -/
theorem isSupportedPrefix_zero_vec {n : ℕ} (k : ℕ) :
    IsSupportedPrefix k (0 : EuclideanSpace ℝ (Fin n)) := fun _ _ ↦ rfl

/-- Monotonicity of `IsSupportedPrefix` under enlarging the cutoff `k₁ ≤ k₂`. -/
theorem isSupportedPrefix_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsSupportedPrefix k₁ x) : IsSupportedPrefix k₂ x := fun i hi ↦ hx i (hk.trans hi)

/-- Closure of `IsSupportedPrefix` under addition. -/
theorem isSupportedPrefix_add {n k : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : IsSupportedPrefix k x) (hy : IsSupportedPrefix k y) :
    IsSupportedPrefix k (x + y) := fun i hi ↦ by simp [hx i hi, hy i hi]

/-- Closure of `IsSupportedPrefix` under scalar multiplication. -/
theorem isSupportedPrefix_smul {n k : ℕ} (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsSupportedPrefix k x) : IsSupportedPrefix k (c • x) := fun i hi ↦ by simp [hx i hi]

/-- `nemirovskiOp` advances block prefix support by at most one coordinate per application. -/
theorem isSupportedPrefix_nemirovskiOp {n k : ℕ} (L : ℝ) {z : EuclideanSpace ℝ (Fin (n + n))}
    (hx : IsSupportedPrefix k (splitFirst z)) (hy : IsSupportedPrefix k (splitSecond z)) :
    IsSupportedPrefix (k + 1)
        (splitFirst (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z)) ∧
      IsSupportedPrefix (k + 1)
        (splitSecond
          (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z)) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [splitFirst_nemirovskiOp, PiLp.smul_apply, smul_eq_mul]
    change (L / 3) * (nemirovskiMT (splitSecond z)) i = 0; rw [nemirovskiMT_apply]
    split_ifs with hin
    · rw [hy i (by omega), hy ⟨i.1 + 1, hin⟩ (by change k ≤ i.1 + 1; omega), sub_self, mul_zero]
    · rw [hy i (by omega), mul_zero]
  · rw [splitSecond_nemirovskiOp, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.neg_apply]
    change (L / 3) * (-(nemirovskiM (splitFirst z)) i +
      (1 / (2 * Real.sqrt n)) * (nemirovskiEi 0 : EuclideanSpace ℝ (Fin n)) i) = 0
    rw [nemirovskiM_apply, nemirovskiEi_apply]; have hi0 : i.1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
      hx i (by omega), hx ⟨i.1 - 1, by omega⟩ (by change k ≤ i.1 - 1; omega)]; ring

/-- An exact QP step over `smoothedBallG` preserves coordinate-prefix support up to `k + 1`. -/
theorem isSupportedPrefix_exactQP_step {n k : ℕ} (L alpha V : ℝ)
    {z v : EuclideanSpace ℝ (Fin (n + n))}
    (hx : IsSupportedPrefix k (splitFirst z)) (hy : IsSupportedPrefix k (splitSecond z))
    (hv : IsExactQP (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
      smoothedBallG smoothedBallGradG alpha V z v) :
    IsSupportedPrefix (k + 1) (splitFirst v) ∧ IsSupportedPrefix (k + 1) (splitSecond v) := by
  let F := nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
  let trunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < k + 1 then u i else 0)
  let v' : EuclideanSpace ℝ (Fin (n + n)) := joinVec (trunc (splitFirst v)) (trunc (splitSecond v))
  have hdot_trunc : ∀ {a b : EuclideanSpace ℝ (Fin n)}, IsSupportedPrefix (k + 1) a →
      ⟪a, trunc b⟫_ℝ = ⟪a, b⟫_ℝ := fun {a b} ha ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < k + 1 <;> [simp [trunc, hj]; rw [ha j (by omega), mul_zero, mul_zero]]
  have hdot_sub : ∀ {a b : EuclideanSpace ℝ (Fin n)}, IsSupportedPrefix (k + 1) a →
      ⟪a, b - trunc b⟫_ℝ = 0 := fun ha ↦ by rw [inner_sub_right, hdot_trunc ha, sub_self]
  have hv'_vel : v' ∈ velocityPolytope smoothedBallG smoothedBallGradG alpha z := by
    rw [mem_velocityPolytope_iff]; intro i hi
    have hprev := (mem_velocityPolytope_iff.mp hv.1.1) i hi
    have hinner : ⟪smoothedBallGradG i z, v'⟫_ℝ = ⟪smoothedBallGradG i z, v⟫_ℝ := by
      rw [smoothedBallGradG_apply, real_inner_smul_left, real_inner_smul_left]; congr 1
      rw [inner_split z v', inner_split z v, splitFirst_joinVec, splitSecond_joinVec,
        hdot_trunc (isSupportedPrefix_mono (Nat.le_succ k) hx),
        hdot_trunc (isSupportedPrefix_mono (Nat.le_succ k) hy)]
    rwa [hinner]
  have htrunc_sq : ∀ u : EuclideanSpace ℝ (Fin n), ‖trunc u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_le_sum fun j _ ↦ by
      simp only [trunc]; split_ifs <;> first | exact le_rfl | simpa using mul_self_nonneg (u j)
  have hv'_norm : ‖v'‖ ≤ V := by
    have hsq : ‖v'‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_split v', norm_sq_split v, splitFirst_joinVec, splitSecond_joinVec]
      exact add_le_add (htrunc_sq (splitFirst v)) (htrunc_sq (splitSecond v))
    exact (by nlinarith [norm_nonneg v', norm_nonneg v] : ‖v'‖ ≤ ‖v‖).trans hv.1.2
  have hmin := hv.2 v' ⟨hv'_vel, hv'_norm⟩; have hF_supp := isSupportedPrefix_nemirovskiOp L hx hy
  have htrunc_supp : ∀ u : EuclideanSpace ℝ (Fin n), IsSupportedPrefix (k + 1) (trunc u) :=
    fun u i hi ↦ by change (if i.1 < k + 1 then u i else 0) = 0; simp [show ¬ i.1 < k + 1 by omega]
  have hortho : ⟪v' + F z, v - v'⟫_ℝ = 0 := by
    rw [inner_add_left, inner_split v' (v - v'), inner_split (F z) (v - v'), splitFirst_sub,
      splitSecond_sub, splitFirst_joinVec, splitSecond_joinVec, hdot_sub (htrunc_supp _),
      hdot_sub (htrunc_supp _), hdot_sub hF_supp.1, hdot_sub hF_supp.2]; ring
  have hsq_eq : ‖v + F z‖ ^ 2 = ‖v' + F z‖ ^ 2 + ‖v - v'‖ ^ 2 := by
    rw [show v + F z = (v' + F z) + (v - v') by abel, norm_add_sq_real, hortho, mul_zero, add_zero]
  have hveq : v = v' := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  rw [hveq, splitFirst_joinVec, splitSecond_joinVec]; exact ⟨htrunc_supp _, htrunc_supp _⟩

end NemirovskiOperators

end Papers.arxiv_2609_32981
end
