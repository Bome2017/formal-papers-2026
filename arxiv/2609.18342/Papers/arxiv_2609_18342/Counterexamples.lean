module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_18342.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Explicit Cycles, Divergence Constructions, and Sharpness Counterexamples

This module formalizes the explicit two-dimensional dynamical regimes, skew-symmetric divergence
constructions, oblique-relaxation and coordinate-correction sharpness examples, and necessity
arguments for the robust perceptron cycling theorem.

## Main declarations

- `Papers.«arxiv-2609.18342».planarSkewLin`, `Papers.«arxiv-2609.18342».planarCoerciveSkewLin`:
  planar linear maps demonstrating skew-symmetric noncoercivity and nonsymmetric coercivity.
- `Papers.«arxiv-2609.18342».cubeUpdates`, `Papers.«arxiv-2609.18342».crossUpdates`: finite planar
  update sets whose convex hulls contain the origin.
- `Papers.«arxiv-2609.18342».cubeIdState`, `Papers.«arxiv-2609.18342».cubeCoerciveState`: exact
  unique-minimizer 2-cycle and 6-cycle on `cubeUpdates` for the identity and coercive nonsymmetric
  maps.
- `Papers.«arxiv-2609.18342».crossSpiralState`,
  `Papers.«arxiv-2609.18342».crossSpiralState_theta_sqrt`: exact trajectory on `crossUpdates` for
  `planarSkewLin` with `\Theta(\sqrt{k})` norm growth.
- `Papers.«arxiv-2609.18342».cubeSkewState`, `Papers.«arxiv-2609.18342».cubeSkewState_subseq`:
  unique-minimizer unbounded exact trajectory on `cubeUpdates` for `planarSkewLin`.
- `Papers.«arxiv-2609.18342».obliqueNoSepState`, `Papers.«arxiv-2609.18342».summableStepState`,
  `Papers.«arxiv-2609.18342».coerciveNonHMatrix`, `Papers.«arxiv-2609.18342».coordSkewState`:
  sharpness examples for oblique relaxation and coordinate corrections.
- `Papers.«arxiv-2609.18342».exists_strict_separator_of_zero_not_mem_convexHull`,
  `Papers.«arxiv-2609.18342».additive_trajectory_unbounded_of_zero_not_mem_convexHull`,
  `Papers.«arxiv-2609.18342».linearBState`: necessity of `0 ∈ convexHull ℝ U` and linear dependence
  on `B`.

## Source correspondence

Formalizes the examples and counterexamples of `arXiv:2609.18342v2`:
- `\label{fig:cube-regimes}`, `\label{fig:cube-identity}`, `\label{fig:cube-coercive}`,
  `\label{fig:cube-skew}` (planar cycles and unbounded cube-vertex trajectory).
- `\label{subsec:skew-counterexample}` (cross-polytope `\Theta(\sqrt{k})` trajectory and
  cube-vertex closed-form subsequence).
- `\label{subsec:oblique-relaxation}` (feasible 1D system without separator, summable positive
  step lengths, nonsymmetric coercive non-H-matrix, unbounded noncoercive coordinate correction).
- `\label{sec:limitations}` (necessity of `0 ∈ \conv U` and linear dependence on `B`).
-/

@[expose] public section

namespace Papers.arxiv_2609_18342

open scoped InnerProductSpace Matrix

/-- Helper constructor for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
private abbrev vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma ext_euclid2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i <;> assumption

/-! ### Planar linear maps and finite update sets -/

/-- The planar skew-symmetric linear map sending `(x, y)` to `(-y, x)`. -/
def planarSkewLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by
    apply ext_euclid2
    · simp [add_comm]
    · simp
  map_smul' c x := by
    apply ext_euclid2 <;> simp

/-- Defining formula for `planarSkewLin`. -/
theorem planarSkewLin_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewLin x = WithLp.toLp 2 ![-x 1, x 0] := rfl

@[simp, grind =]
theorem planarSkewLin_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewLin x 0 = -x 1 := rfl

@[simp, grind =]
theorem planarSkewLin_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewLin x 1 = x 0 := rfl

/-- The quadratic form of `planarSkewLin` vanishes identically. -/
theorem inner_planarSkewLin_self (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarSkewLin z, z⟫_ℝ = 0 := by
  rw [inner_euclid2]
  simp only [planarSkewLin_apply_zero, planarSkewLin_apply_one]
  ring

/-- `planarSkewLin` is skew-symmetric with respect to the Euclidean inner product. -/
theorem inner_planarSkewLin_skew (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarSkewLin x, y⟫_ℝ = -⟪x, planarSkewLin y⟫_ℝ := by
  rw [inner_euclid2, inner_euclid2]
  simp only [planarSkewLin_apply_zero, planarSkewLin_apply_one]
  ring

/-- `planarSkewLin` is monotone: `0 ≤ ⟪planarSkewLin z, z⟫_ℝ` for all `z`. -/
theorem inner_planarSkewLin_nonneg (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪planarSkewLin z, z⟫_ℝ := by
  rw [inner_planarSkewLin_self]

/-- `planarSkewLin` fails coercivity: no `μ > 0` satisfies `μ * ‖z‖ ^ 2 ≤ ⟪planarSkewLin z, z⟫_ℝ`
for every `z`. -/
theorem not_coercive_planarSkewLin :
    ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ z : EuclideanSpace ℝ (Fin 2),
      μ * ‖z‖ ^ 2 ≤ ⟪planarSkewLin z, z⟫_ℝ := by
  rintro ⟨μ, hμ, h⟩
  have h1 := h (vec2 1 0)
  rw [inner_planarSkewLin_self, norm_sq_euclid2] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  linarith

/-- The nonsymmetric coercive planar linear map sending `(x, y)` to `(x - 2y, 2x + y)`. -/
def planarCoerciveSkewLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 - 2 * x 1, 2 * x 0 + x 1]
  map_add' x y := by
    apply ext_euclid2 <;> simp <;> ring
  map_smul' c x := by
    apply ext_euclid2 <;> simp <;> ring

/-- Defining formula for `planarCoerciveSkewLin`. -/
theorem planarCoerciveSkewLin_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoerciveSkewLin x = WithLp.toLp 2 ![x 0 - 2 * x 1, 2 * x 0 + x 1] := rfl

@[simp, grind =]
theorem planarCoerciveSkewLin_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoerciveSkewLin x 0 = x 0 - 2 * x 1 := rfl

@[simp, grind =]
theorem planarCoerciveSkewLin_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoerciveSkewLin x 1 = 2 * x 0 + x 1 := rfl

/-- `planarCoerciveSkewLin` is coercive with modulus `1`: its quadratic form equals `‖z‖ ^ 2`. -/
theorem inner_planarCoerciveSkewLin_self (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarCoerciveSkewLin z, z⟫_ℝ = ‖z‖ ^ 2 := by
  rw [inner_euclid2, norm_sq_euclid2]
  simp only [planarCoerciveSkewLin_apply_zero, planarCoerciveSkewLin_apply_one]
  ring

/-- `planarCoerciveSkewLin` is not symmetric with respect to the Euclidean inner product. -/
theorem planarCoerciveSkewLin_not_symmetric :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪planarCoerciveSkewLin x, y⟫_ℝ = ⟪x, planarCoerciveSkewLin y⟫_ℝ := by
  intro h
  have h01 := h (vec2 1 0) (vec2 0 1)
  rw [inner_euclid2, inner_euclid2] at h01
  simp only [planarCoerciveSkewLin_apply_zero, planarCoerciveSkewLin_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  linarith

/-- The four planar cube vertices `{(-1, -1), (-1, 1), (1, -1), (1, 1)}`. -/
noncomputable def cubeUpdates : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
   WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]}

/-- Defining formula for `cubeUpdates`. -/
theorem cubeUpdates_def :
    cubeUpdates =
      {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
       WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]} := rfl

/-- `cubeUpdates` is nonempty. -/
theorem cubeUpdates_nonempty : cubeUpdates.Nonempty := by
  exact ⟨vec2 1 1, by simp [cubeUpdates]⟩

/-- The origin lies in the convex hull of `cubeUpdates`. -/
theorem zero_mem_convexHull_cubeUpdates :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (cubeUpdates : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : vec2 1 1 ∈ convexHull ℝ (cubeUpdates : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [cubeUpdates])
  have h2 : vec2 (-1) (-1) ∈ convexHull ℝ (cubeUpdates : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [cubeUpdates])
  have hcomb := convex_convexHull ℝ (cubeUpdates : Set (EuclideanSpace ℝ (Fin 2))) h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • vec2 1 1 + (1 / 2 : ℝ) • vec2 (-1) (-1) = 0 := by
    apply ext_euclid2 <;> simp
  rwa [hzero] at hcomb

/-- The four planar signed standard basis vectors `{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
noncomputable def crossUpdates : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
   WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]}

/-- Defining formula for `crossUpdates`. -/
theorem crossUpdates_def :
    crossUpdates =
      {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
       WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]} := rfl

/-- `crossUpdates` is nonempty. -/
theorem crossUpdates_nonempty : crossUpdates.Nonempty := by
  exact ⟨vec2 1 0, by simp [crossUpdates]⟩

/-- The origin lies in the convex hull of `crossUpdates`. -/
theorem zero_mem_convexHull_crossUpdates :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (crossUpdates : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : vec2 1 0 ∈ convexHull ℝ (crossUpdates : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [crossUpdates])
  have h2 : vec2 (-1) 0 ∈ convexHull ℝ (crossUpdates : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp [crossUpdates])
  have hcomb := convex_convexHull ℝ (crossUpdates : Set (EuclideanSpace ℝ (Fin 2))) h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 (-1) 0 = 0 := by
    apply ext_euclid2 <;> simp
  rwa [hzero] at hcomb

/-! ### Bounded exact cycles on `cubeUpdates` -/

private lemma cubeUpdates_strict_min_of_signs {g : EuclideanSpace ℝ (Fin 2)}
    {s₀ s₁ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (h0 : g 0 * s₀ < 0) (h1 : g 1 * s₁ < 0) :
    ∀ v ∈ cubeUpdates, v ≠ vec2 s₀ s₁ → ⟪g, vec2 s₀ s₁⟫_ℝ < ⟪g, v⟫_ℝ := by
  intro v hv hne
  rw [cubeUpdates_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rw [inner_euclid2, inner_euclid2]
  rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
       linarith)

/-- Exact trajectory states for the identity map on `cubeUpdates` starting at `(3/4, 2/5)`. -/
noncomputable def cubeIdState (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 2 = 0 then WithLp.toLp 2 ![3 / 4, 2 / 5] else WithLp.toLp 2 ![-1 / 4, -3 / 5]

/-- Exact trajectory increments for the identity map on `cubeUpdates` starting at `(3/4, 2/5)`. -/
def cubeIdInc (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 2 = 0 then WithLp.toLp 2 ![-1, -1] else WithLp.toLp 2 ![1, 1]

/-- Initial state of the identity trajectory on `cubeUpdates`. -/
theorem cubeIdState_zero : cubeIdState 0 = WithLp.toLp 2 ![3 / 4, 2 / 5] := rfl

/-- Every increment of the identity trajectory belongs to `cubeUpdates`. -/
theorem cubeIdInc_mem_cubeUpdates (k : ℕ) : cubeIdInc k ∈ cubeUpdates := by
  unfold cubeIdInc
  split_ifs <;> simp [cubeUpdates]

/-- Additive transition law for the identity trajectory on `cubeUpdates`. -/
theorem cubeIdState_succ (k : ℕ) : cubeIdState (k + 1) = cubeIdState k + cubeIdInc k := by
  unfold cubeIdState cubeIdInc
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp only [hk, hk1, ↓reduceIte, one_ne_zero]
    apply ext_euclid2 <;> simp <;> norm_num
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp only [hk, hk1, ↓reduceIte, one_ne_zero]
    apply ext_euclid2 <;> simp <;> norm_num

/-- Every increment of the identity trajectory is the strict unique minimizer over `cubeUpdates`. -/
theorem cubeIdInc_strict_min (k : ℕ) :
    ∀ v ∈ cubeUpdates, v ≠ cubeIdInc k →
      ⟪LinearMap.id (R := ℝ) (cubeIdState k), cubeIdInc k⟫_ℝ <
        ⟪LinearMap.id (R := ℝ) (cubeIdState k), v⟫_ℝ := by
  unfold cubeIdState cubeIdInc
  split_ifs
  · exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inr rfl) (by simp) (by simp)
  · exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inl rfl)
      (by simp; norm_num) (by simp; norm_num)

/-- The identity trajectory on `cubeUpdates` is periodic with period `2`. -/
theorem cubeIdState_add_two (k : ℕ) : cubeIdState (k + 2) = cubeIdState k := by
  unfold cubeIdState
  simp [Nat.add_mod_right]

/-- The two states of the identity cycle are distinct. -/
theorem cubeIdState_zero_ne_one : cubeIdState 0 ≠ cubeIdState 1 := by
  intro h
  have h0 : cubeIdState 0 0 = cubeIdState 1 0 := congrArg (fun x ↦ x 0) h
  simp only [cubeIdState] at h0
  norm_num at h0

/-- Exact trajectory states for `planarCoerciveSkewLin` on `cubeUpdates` from `(3/4, 2/5)`. -/
noncomputable def cubeCoerciveState (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  match k % 6 with
  | 0 => WithLp.toLp 2 ![3 / 4, 2 / 5]
  | 1 => WithLp.toLp 2 ![7 / 4, -3 / 5]
  | 2 => WithLp.toLp 2 ![3 / 4, -8 / 5]
  | 3 => WithLp.toLp 2 ![-1 / 4, -3 / 5]
  | 4 => WithLp.toLp 2 ![-5 / 4, 2 / 5]
  | _ => WithLp.toLp 2 ![-1 / 4, 7 / 5]

/-- Exact trajectory increments for `planarCoerciveSkewLin` on `cubeUpdates` from `(3/4, 2/5)`. -/
def cubeCoerciveInc (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  match k % 6 with
  | 0 => WithLp.toLp 2 ![1, -1]
  | 1 => WithLp.toLp 2 ![-1, -1]
  | 2 => WithLp.toLp 2 ![-1, 1]
  | 3 => WithLp.toLp 2 ![-1, 1]
  | 4 => WithLp.toLp 2 ![1, 1]
  | _ => WithLp.toLp 2 ![1, -1]

/-- Initial state of the coercive nonsymmetric trajectory on `cubeUpdates`. -/
theorem cubeCoerciveState_zero : cubeCoerciveState 0 = WithLp.toLp 2 ![3 / 4, 2 / 5] := rfl

/-- Every increment of the coercive nonsymmetric trajectory belongs to `cubeUpdates`. -/
theorem cubeCoerciveInc_mem_cubeUpdates (k : ℕ) : cubeCoerciveInc k ∈ cubeUpdates := by
  unfold cubeCoerciveInc
  have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
  interval_cases h : k % 6 <;> simp [cubeUpdates]

/-- Additive transition law for the coercive nonsymmetric trajectory on `cubeUpdates`. -/
theorem cubeCoerciveState_succ (k : ℕ) :
    cubeCoerciveState (k + 1) = cubeCoerciveState k + cubeCoerciveInc k := by
  unfold cubeCoerciveState cubeCoerciveInc
  have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
  interval_cases h : k % 6
  · have h1 : (k + 1) % 6 = 1 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num
  · have h1 : (k + 1) % 6 = 2 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num
  · have h1 : (k + 1) % 6 = 3 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num
  · have h1 : (k + 1) % 6 = 4 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num
  · have h1 : (k + 1) % 6 = 5 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num
  · have h1 : (k + 1) % 6 = 0 := by omega
    rw [h1]; apply ext_euclid2 <;> simp <;> norm_num

/-- Every increment of the coercive nonsymmetric trajectory is the strict unique minimizer
over `cubeUpdates`. -/
theorem cubeCoerciveInc_strict_min (k : ℕ) :
    ∀ v ∈ cubeUpdates, v ≠ cubeCoerciveInc k →
      ⟪planarCoerciveSkewLin (cubeCoerciveState k), cubeCoerciveInc k⟫_ℝ <
        ⟪planarCoerciveSkewLin (cubeCoerciveState k), v⟫_ℝ := by
  unfold cubeCoerciveState cubeCoerciveInc
  have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
  interval_cases h : k % 6
  · exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inr rfl)
      (by simp; norm_num) (by simp; norm_num)
  · exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inr rfl)
      (by simp; norm_num) (by simp; norm_num)
  · exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inl rfl)
      (by simp; norm_num) (by simp; norm_num)
  · exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inl rfl)
      (by simp; norm_num) (by simp; norm_num)
  · exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inl rfl)
      (by simp; norm_num) (by simp; norm_num)
  · exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inr rfl)
      (by simp; norm_num) (by simp; norm_num)

/-- The coercive nonsymmetric trajectory on `cubeUpdates` is periodic with period `6`. -/
theorem cubeCoerciveState_add_six (k : ℕ) :
    cubeCoerciveState (k + 6) = cubeCoerciveState k := by
  unfold cubeCoerciveState
  simp [Nat.add_mod_right]

/-- The six states in one period of `cubeCoerciveState` are pairwise distinct. -/
theorem cubeCoerciveState_fin_six_injective :
    Function.Injective (fun i : Fin 6 ↦ cubeCoerciveState i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso
       have h0 := congrArg (fun x ↦ x 0) hij
       have h1 := congrArg (fun x ↦ x 1) hij
       simp only [cubeCoerciveState, Nat.mod_succ, PiLp.toLp_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
       linarith)

/-! ### Cross-polytope `\Theta(\sqrt{k})` diverging exact trajectory -/

/-- Clockwise quarter-turn `(x, y) ↦ (y, -x)` used to rotate spiral segments. -/
def planarQuarterTurnCW : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, -x 0]
  map_add' x y := by
    apply ext_euclid2
    · simp
    · simp; ring
  map_smul' c x := by
    apply ext_euclid2 <;> simp

@[simp, grind =]
theorem planarQuarterTurnCW_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnCW x 0 = x 1 := rfl

@[simp, grind =]
theorem planarQuarterTurnCW_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurnCW x 1 = -x 0 := rfl

private lemma inner_planarQuarterTurnCW (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarQuarterTurnCW x, planarQuarterTurnCW y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_euclid2, inner_euclid2]
  simp only [planarQuarterTurnCW_apply_zero, planarQuarterTurnCW_apply_one]
  ring

private lemma norm_planarQuarterTurnCW (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarQuarterTurnCW x‖ = ‖x‖ := by
  have hsq : ‖planarQuarterTurnCW x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_euclid2, norm_sq_euclid2]
    simp only [planarQuarterTurnCW_apply_zero, planarQuarterTurnCW_apply_one]
    ring
  nlinarith [norm_nonneg (planarQuarterTurnCW x), norm_nonneg x]

private lemma planarSkewLin_planarQuarterTurnCW (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewLin (planarQuarterTurnCW x) = planarQuarterTurnCW (planarSkewLin x) := by
  apply ext_euclid2 <;> simp

private lemma planarQuarterTurnCW_pow_inner (r : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪(planarQuarterTurnCW ^ r) x, (planarQuarterTurnCW ^ r) y⟫_ℝ = ⟪x, y⟫_ℝ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, inner_planarQuarterTurnCW, ih]

private lemma planarQuarterTurnCW_pow_norm (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(planarQuarterTurnCW ^ r) x‖ = ‖x‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, norm_planarQuarterTurnCW, ih]

private lemma planarSkewLin_planarQuarterTurnCW_pow (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewLin ((planarQuarterTurnCW ^ r) x) =
      (planarQuarterTurnCW ^ r) (planarSkewLin x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      planarSkewLin_planarQuarterTurnCW, ih]

private lemma planarQuarterTurnCW_mem_crossUpdates {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ crossUpdates) : planarQuarterTurnCW v ∈ crossUpdates := by
  rw [crossUpdates_def] at hv ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl
  · right; right; right; apply ext_euclid2 <;> simp
  · right; right; left; apply ext_euclid2 <;> simp
  · left; apply ext_euclid2 <;> simp
  · right; left; apply ext_euclid2 <;> simp

private lemma planarQuarterTurnCW_pow_mem_crossUpdates (r : ℕ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ crossUpdates) : (planarQuarterTurnCW ^ r) v ∈ crossUpdates := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact planarQuarterTurnCW_mem_crossUpdates ih

private lemma planarQuarterTurnCW_surj_crossUpdates {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ crossUpdates) : ∃ w ∈ crossUpdates, planarQuarterTurnCW w = v := by
  rw [crossUpdates_def] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨vec2 0 1, by simp [crossUpdates], by apply ext_euclid2 <;> simp⟩
  · exact ⟨vec2 0 (-1), by simp [crossUpdates], by apply ext_euclid2 <;> simp⟩
  · exact ⟨vec2 (-1) 0, by simp [crossUpdates], by apply ext_euclid2 <;> simp⟩
  · exact ⟨vec2 1 0, by simp [crossUpdates], by apply ext_euclid2 <;> simp⟩

private lemma planarQuarterTurnCW_pow_surj_crossUpdates (r : ℕ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ crossUpdates) : ∃ w ∈ crossUpdates, (planarQuarterTurnCW ^ r) w = v := by
  induction r generalizing v with
  | zero => exact ⟨v, hv, by simp⟩
  | succ r ih =>
    obtain ⟨w₁, hw₁, rfl⟩ := planarQuarterTurnCW_surj_crossUpdates hv
    obtain ⟨w₂, hw₂, rfl⟩ := ih hw₁
    exact ⟨w₂, hw₂, by rw [pow_succ', mul_apply_eq_comp]⟩

/-- Segment decomposition `(r, j)` of time step `k = r * (r + 1) + j` with `j < 2 * r + 2`. -/
def crossSpiralIndex : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := crossSpiralIndex k
    if p.2 + 1 < 2 * p.1 + 2 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma crossSpiralIndex_spec (k : ℕ) :
    (crossSpiralIndex k).2 < 2 * (crossSpiralIndex k).1 + 2 ∧
      (crossSpiralIndex k).1 * ((crossSpiralIndex k).1 + 1) + (crossSpiralIndex k).2 = k := by
  induction k with
  | zero => simp [crossSpiralIndex]
  | succ k ih =>
    rcases ih with ⟨hlt, heq⟩
    simp only [crossSpiralIndex]
    split_ifs with h
    · refine ⟨h, ?_⟩
      dsimp only
      linarith
    · refine ⟨by omega, ?_⟩
      dsimp only
      have hj : (crossSpiralIndex k).2 = 2 * (crossSpiralIndex k).1 + 1 := by omega
      nlinarith

/-- Unrotated state in segment `r` at offset `j` for `crossSpiralState`. -/
def crossSpiralBaseState (r j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then WithLp.toLp 2 ![(r : ℝ), -(r : ℝ)]
  else WithLp.toLp 2 ![(r : ℝ) + 1 - (j : ℝ), -(r : ℝ) - 1]

/-- Unrotated increment in segment `r` at offset `j` for `crossSpiralInc`. -/
def crossSpiralBaseInc (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then WithLp.toLp 2 ![0, -1] else WithLp.toLp 2 ![-1, 0]

/-- Outward-tie-breaking exact trajectory states on `crossUpdates` for `planarSkewLin`,
starting at the origin. -/
def crossSpiralState (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let p := crossSpiralIndex k
  (planarQuarterTurnCW ^ p.1) (crossSpiralBaseState p.1 p.2)

/-- Outward-tie-breaking exact trajectory increments on `crossUpdates` for `planarSkewLin`,
starting with `(0, -1)`. -/
def crossSpiralInc (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let p := crossSpiralIndex k
  (planarQuarterTurnCW ^ p.1) (crossSpiralBaseInc p.2)

/-- The cross-polytope spiral trajectory starts at the origin. -/
theorem crossSpiralState_zero : crossSpiralState 0 = 0 := by
  apply ext_euclid2 <;> simp [crossSpiralState, crossSpiralIndex, crossSpiralBaseState]

/-- The initial increment of the cross-polytope spiral trajectory is `(0, -1)`. -/
theorem crossSpiralInc_zero : crossSpiralInc 0 = WithLp.toLp 2 ![0, -1] := by
  apply ext_euclid2 <;> simp [crossSpiralInc, crossSpiralIndex, crossSpiralBaseInc]

/-- Every increment of `crossSpiralInc` belongs to `crossUpdates`. -/
theorem crossSpiralInc_mem_crossUpdates (k : ℕ) : crossSpiralInc k ∈ crossUpdates := by
  unfold crossSpiralInc
  apply planarQuarterTurnCW_pow_mem_crossUpdates
  unfold crossSpiralBaseInc
  split_ifs <;> simp [crossUpdates]

/-- Additive transition law for the cross-polytope spiral trajectory. -/
theorem crossSpiralState_succ (k : ℕ) :
    crossSpiralState (k + 1) = crossSpiralState k + crossSpiralInc k := by
  have hlt := (crossSpiralIndex_spec k).1
  unfold crossSpiralState crossSpiralInc
  dsimp only [crossSpiralIndex]
  split_ifs with h
  · rw [← map_add]
    congr 1
    unfold crossSpiralBaseState crossSpiralBaseInc
    by_cases hj : (crossSpiralIndex k).2 = 0
    · simp only [hj, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.cast_one]
      apply ext_euclid2 <;> simp; ring
    · have hj1 : (crossSpiralIndex k).2 + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hj, hj1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      apply ext_euclid2 <;> simp; ring
  · have hj : (crossSpiralIndex k).2 = 2 * (crossSpiralIndex k).1 + 1 := by omega
    rw [← map_add, pow_succ, mul_apply_eq_comp]
    congr 1
    unfold crossSpiralBaseState crossSpiralBaseInc
    simp only [↓reduceIte, hj, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    apply ext_euclid2 <;> simp <;> ring

/-- Every increment of the cross-polytope spiral trajectory is an exact minimizer of the
`planarSkewLin` score over `crossUpdates`. -/
theorem crossSpiralInc_exact_min (k : ℕ) :
    ∀ v ∈ crossUpdates,
      ⟪planarSkewLin (crossSpiralState k), crossSpiralInc k⟫_ℝ ≤
        ⟪planarSkewLin (crossSpiralState k), v⟫_ℝ := by
  intro v hv
  have hlt := (crossSpiralIndex_spec k).1
  obtain ⟨w, hw, rfl⟩ := planarQuarterTurnCW_pow_surj_crossUpdates (crossSpiralIndex k).1 hv
  unfold crossSpiralState crossSpiralInc
  rw [planarSkewLin_planarQuarterTurnCW_pow, planarQuarterTurnCW_pow_inner,
    planarQuarterTurnCW_pow_inner]
  rw [crossUpdates_def] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  unfold crossSpiralBaseState crossSpiralBaseInc
  by_cases hj : (crossSpiralIndex k).2 = 0
  · simp only [hj, ↓reduceIte]
    rw [inner_euclid2, inner_euclid2]
    rcases hw with rfl | rfl | rfl | rfl <;>
      (simp only [planarSkewLin_apply_zero, planarSkewLin_apply_one,
         Matrix.cons_val_zero, Matrix.cons_val_one]
       linarith [Nat.cast_nonneg (α := ℝ) (crossSpiralIndex k).1])
  · simp only [hj, ↓reduceIte]
    have hj_ge : (1 : ℝ) ≤ ((crossSpiralIndex k).2 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hj
    have hj_le : ((crossSpiralIndex k).2 : ℝ) ≤ 2 * ((crossSpiralIndex k).1 : ℝ) + 1 := by
      exact_mod_cast Nat.le_of_lt_succ hlt
    rw [inner_euclid2, inner_euclid2]
    rcases hw with rfl | rfl | rfl | rfl <;>
      (simp only [planarSkewLin_apply_zero, planarSkewLin_apply_one,
         Matrix.cons_val_zero, Matrix.cons_val_one]
       linarith [Nat.cast_nonneg (α := ℝ) (crossSpiralIndex k).1])

/-- Explicit `\Theta(\sqrt{k})` norm bounds for `crossSpiralState`: for every `k ≥ 1`,
`(1 / 2) * √k ≤ ‖crossSpiralState k‖ ≤ 2 * √k`. -/
theorem crossSpiralState_norm_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * Real.sqrt k ≤ ‖crossSpiralState k‖ ∧
      ‖crossSpiralState k‖ ≤ 2 * Real.sqrt k := by
  obtain ⟨hlt, heq⟩ := crossSpiralIndex_spec k
  let r := (crossSpiralIndex k).1
  let j := (crossSpiralIndex k).2
  have heq_rj : r * (r + 1) + j = k := heq
  have hnorm_sq : ‖crossSpiralState k‖ ^ 2 = ‖crossSpiralBaseState r j‖ ^ 2 := by
    unfold crossSpiralState
    exact congrArg (· ^ 2) (planarQuarterTurnCW_pow_norm r (crossSpiralBaseState r j))
  have hk_real : (k : ℝ) = (r : ℝ) * ((r : ℝ) + 1) + (j : ℝ) := by
    exact_mod_cast heq_rj.symm
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hbounds_sq : (1 / 4 : ℝ) * (k : ℝ) ≤ ‖crossSpiralState k‖ ^ 2 ∧
      ‖crossSpiralState k‖ ^ 2 ≤ 4 * (k : ℝ) := by
    rw [hnorm_sq]
    unfold crossSpiralBaseState
    by_cases hj : j = 0
    · have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · exfalso
          have hk0 : k = 0 := by rw [← heq_rj, hr0, hj]
          omega
        · exact hrpos
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      simp only [hj, ↓reduceIte, Nat.cast_zero, add_zero] at hk_real ⊢
      rw [norm_sq_euclid2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> nlinarith
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
      have hj_le : (j : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
      simp only [hj, ↓reduceIte]
      rw [norm_sq_euclid2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq_le : ((r : ℝ) + 1 - (j : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
        nlinarith
      constructor <;> nlinarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsqrt_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
  have hsqrt_nonneg : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hnorm_nonneg : 0 ≤ ‖crossSpiralState k‖ := norm_nonneg _
  constructor
  · nlinarith [hbounds_sq.1]
  · nlinarith [hbounds_sq.2]

/-- Existential `\Theta(\sqrt{k})` growth statement for `crossSpiralState`. -/
theorem crossSpiralState_theta_sqrt :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ k : ℕ, 1 ≤ k →
        c₁ * Real.sqrt k ≤ ‖crossSpiralState k‖ ∧ ‖crossSpiralState k‖ ≤ c₂ * Real.sqrt k :=
  ⟨1 / 2, by norm_num, 2, by norm_num, fun _ hk ↦ crossSpiralState_norm_bounds hk⟩

/-- The cross-polytope spiral trajectory for `planarSkewLin` is unbounded. -/
theorem crossSpiralState_unbounded : ∀ M : ℝ, ∃ k : ℕ, M < ‖crossSpiralState k‖ := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * M) 1)
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    exact_mod_cast this.le
  refine ⟨n * n, ?_⟩
  have hnn : 1 ≤ n * n := Nat.mul_le_mul hn_pos hn_pos
  have hlb := (crossSpiralState_norm_bounds hnn).1
  have hsqrt : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg n)]
  rw [hsqrt] at hlb
  have hM : 2 * M < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  linarith

/-! ### Cube-vertex unique-minimizer unbounded exact trajectory -/

/-- Exact greedy step on `cubeUpdates` for `planarSkewLin`. -/
noncomputable def cubeSkewStep (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if 0 ≤ -z 1 then (-1 : ℝ) else 1, if 0 ≤ z 0 then (-1 : ℝ) else 1]

/-- Exact trajectory states on `cubeUpdates` for `planarSkewLin` starting at `(3/4, 2/5)`. -/
noncomputable def cubeSkewState : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![3 / 4, 2 / 5]
  | k + 1 => cubeSkewState k + cubeSkewStep (cubeSkewState k)

/-- Exact trajectory increments on `cubeUpdates` for `planarSkewLin` starting at `(3/4, 2/5)`. -/
noncomputable def cubeSkewInc (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  cubeSkewStep (cubeSkewState k)

/-- Initial state of the skew-symmetric cube-vertex trajectory. -/
theorem cubeSkewState_zero : cubeSkewState 0 = WithLp.toLp 2 ![3 / 4, 2 / 5] := rfl

/-- Additive transition law for the skew-symmetric cube-vertex trajectory. -/
theorem cubeSkewState_succ (k : ℕ) : cubeSkewState (k + 1) = cubeSkewState k + cubeSkewInc k := rfl

/-- Every increment of the skew-symmetric cube-vertex trajectory belongs to `cubeUpdates`. -/
theorem cubeSkewInc_mem_cubeUpdates (k : ℕ) : cubeSkewInc k ∈ cubeUpdates := by
  unfold cubeSkewInc cubeSkewStep
  split_ifs <;> simp [cubeUpdates]

private lemma cubeSkewState_fractional_parts (k : ℕ) :
    ∃ a b : ℤ, cubeSkewState k 0 = (a : ℝ) + 3 / 4 ∧ cubeSkewState k 1 = (b : ℝ) + 2 / 5 := by
  induction k with
  | zero =>
    exact ⟨0, 0, by simp [cubeSkewState], by simp [cubeSkewState]⟩
  | succ k ih =>
    rcases ih with ⟨a, b, ha, hb⟩
    rw [cubeSkewState]
    unfold cubeSkewStep
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs
    · exact ⟨a - 1, b - 1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨a - 1, b + 1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨a + 1, b - 1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨a + 1, b + 1, by push_cast; linarith, by push_cast; linarith⟩

private lemma cubeSkewState_coords_ne_zero (k : ℕ) :
    cubeSkewState k 0 ≠ 0 ∧ cubeSkewState k 1 ≠ 0 := by
  rcases cubeSkewState_fractional_parts k with ⟨a, b, ha, hb⟩
  constructor
  · intro h0
    rw [ha] at h0
    have h4 : ((4 * a + 3 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have hint : 4 * a + 3 = 0 := by exact_mod_cast h4
    omega
  · intro h1
    rw [hb] at h1
    have h5 : ((5 * b + 2 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have hint : 5 * b + 2 = 0 := by exact_mod_cast h5
    omega

/-- At every step `k`, `cubeSkewInc k` is the strict unique minimizer of the `planarSkewLin`
score over `cubeUpdates`. -/
theorem cubeSkewInc_strict_min (k : ℕ) :
    ∀ v ∈ cubeUpdates, v ≠ cubeSkewInc k →
      ⟪planarSkewLin (cubeSkewState k), cubeSkewInc k⟫_ℝ <
        ⟪planarSkewLin (cubeSkewState k), v⟫_ℝ := by
  obtain ⟨h0, h1⟩ := cubeSkewState_coords_ne_zero k
  unfold cubeSkewInc cubeSkewStep
  by_cases ha : 0 ≤ -cubeSkewState k 1 <;> by_cases hb : 0 ≤ cubeSkewState k 0
  · simp only [ha, hb, ↓reduceIte]
    have ha' : 0 < -cubeSkewState k 1 :=
      lt_of_le_of_ne ha (fun h ↦ h1 (by linarith))
    have hb' : 0 < cubeSkewState k 0 := lt_of_le_of_ne hb h0.symm
    exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inr rfl)
      (by simp; linarith) (by simp; linarith)
  · simp only [ha, hb, ↓reduceIte]
    have ha' : 0 < -cubeSkewState k 1 :=
      lt_of_le_of_ne ha (fun h ↦ h1 (by linarith))
    have hb' : cubeSkewState k 0 < 0 := lt_of_not_ge hb
    exact cubeUpdates_strict_min_of_signs (Or.inr rfl) (Or.inl rfl)
      (by simp; linarith) (by simp; linarith)
  · simp only [ha, hb, ↓reduceIte]
    have ha' : -cubeSkewState k 1 < 0 := lt_of_not_ge ha
    have hb' : 0 < cubeSkewState k 0 := lt_of_le_of_ne hb h0.symm
    exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inr rfl)
      (by simp; linarith) (by simp; linarith)
  · simp only [ha, hb, ↓reduceIte]
    have ha' : -cubeSkewState k 1 < 0 := lt_of_not_ge ha
    have hb' : cubeSkewState k 0 < 0 := lt_of_not_ge hb
    exact cubeUpdates_strict_min_of_signs (Or.inl rfl) (Or.inl rfl)
      (by simp; linarith) (by simp; linarith)

private lemma cubeSkewState_step_of_coords {k : ℕ} {x y : ℝ}
    (hk : cubeSkewState k = vec2 x y) :
    cubeSkewState (k + 1) =
      vec2 (x + if 0 ≤ -y then -1 else 1) (y + if 0 ≤ x then -1 else 1) := by
  rw [cubeSkewState, hk]
  apply ext_euclid2
  · simp only [cubeSkewStep, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  · simp only [cubeSkewStep, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl

private lemma cubeSkew_phase0 {k₀ m : ℕ}
    (hstart : cubeSkewState k₀ = vec2 (4 * (m : ℝ) + 7 / 4) (-3 / 5)) :
    ∀ j ≤ 4 * m + 2,
      cubeSkewState (k₀ + j) = vec2 (4 * (m : ℝ) + 7 / 4 - j) (-3 / 5 - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hstart
  | succ j ih =>
    intro hj
    have hj_le : j ≤ 4 * m + 2 := Nat.le_of_succ_le hj
    have hj_lt : (j : ℝ) ≤ 4 * (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_succ_le_succ hj
    have hstep := cubeSkewState_step_of_coords (ih hj_le)
    have hneg_y : 0 ≤ -(-3 / 5 - (j : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx : 0 ≤ 4 * (m : ℝ) + 7 / 4 - (j : ℝ) := by linarith
    rw [← Nat.add_assoc, hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hneg_y h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    apply ext_euclid2 <;> simp <;> ring

private lemma cubeSkew_phase1 {k₁ m : ℕ}
    (hstart : cubeSkewState k₁ = vec2 (-1 / 4) (-4 * (m : ℝ) - 13 / 5)) :
    ∀ j ≤ 4 * m + 3,
      cubeSkewState (k₁ + j) = vec2 (-1 / 4 - j) (-4 * (m : ℝ) - 13 / 5 + j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hstart
  | succ j ih =>
    intro hj
    have hj_le : j ≤ 4 * m + 3 := Nat.le_of_succ_le hj
    have hj_lt : (j : ℝ) ≤ 4 * (m : ℝ) + 2 := by exact_mod_cast Nat.le_of_succ_le_succ hj
    have hstep := cubeSkewState_step_of_coords (ih hj_le)
    have hneg_y : 0 ≤ -(-4 * (m : ℝ) - 13 / 5 + (j : ℝ)) := by linarith
    have hx : ¬ 0 ≤ -1 / 4 - (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← Nat.add_assoc, hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hneg_y h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    apply ext_euclid2 <;> simp <;> ring

private lemma cubeSkew_phase2 {k₂ m : ℕ}
    (hstart : cubeSkewState k₂ = vec2 (-4 * (m : ℝ) - 13 / 4) (2 / 5)) :
    ∀ j ≤ 4 * m + 4,
      cubeSkewState (k₂ + j) = vec2 (-4 * (m : ℝ) - 13 / 4 + j) (2 / 5 + j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hstart
  | succ j ih =>
    intro hj
    have hj_le : j ≤ 4 * m + 4 := Nat.le_of_succ_le hj
    have hj_lt : (j : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast Nat.le_of_succ_le_succ hj
    have hstep := cubeSkewState_step_of_coords (ih hj_le)
    have hneg_y : ¬ 0 ≤ -(2 / 5 + (j : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx : ¬ 0 ≤ -4 * (m : ℝ) - 13 / 4 + (j : ℝ) := by linarith
    rw [← Nat.add_assoc, hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg_y),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    apply ext_euclid2 <;> simp <;> ring

private lemma cubeSkew_phase3 {k₃ m : ℕ}
    (hstart : cubeSkewState k₃ = vec2 (3 / 4) (4 * (m : ℝ) + 22 / 5)) :
    ∀ j ≤ 4 * m + 5,
      cubeSkewState (k₃ + j) = vec2 (3 / 4 + j) (4 * (m : ℝ) + 22 / 5 - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hstart
  | succ j ih =>
    intro hj
    have hj_le : j ≤ 4 * m + 5 := Nat.le_of_succ_le hj
    have hj_lt : (j : ℝ) ≤ 4 * (m : ℝ) + 4 := by exact_mod_cast Nat.le_of_succ_le_succ hj
    have hstep := cubeSkewState_step_of_coords (ih hj_le)
    have hneg_y : ¬ 0 ≤ -(4 * (m : ℝ) + 22 / 5 - (j : ℝ)) := by linarith
    have hx : 0 ≤ 3 / 4 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← Nat.add_assoc, hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg_y),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    apply ext_euclid2 <;> simp <;> ring

/-- Closed-form subsequence for the skew-symmetric cube-vertex trajectory:
at time `k_m = 8 m^2 + 6 m + 1`, the state equals `(4 m + 7/4, -3/5)`. -/
theorem cubeSkewState_subseq (m : ℕ) :
    cubeSkewState (8 * m ^ 2 + 6 * m + 1) = WithLp.toLp 2 ![4 * (m : ℝ) + 7 / 4, -3 / 5] := by
  induction m with
  | zero =>
    have hstep := cubeSkewState_step_of_coords (k := 0) (x := 3 / 4) (y := 2 / 5) rfl
    rw [show 8 * 0 ^ 2 + 6 * 0 + 1 = 1 by norm_num, hstep]
    apply ext_euclid2 <;> simp <;> norm_num
  | succ m ih =>
    set k₀ := 8 * m ^ 2 + 6 * m + 1
    have h1 := cubeSkew_phase0 ih (4 * m + 2) le_rfl
    have h1' : cubeSkewState (k₀ + (4 * m + 2)) = vec2 (-1 / 4) (-4 * (m : ℝ) - 13 / 5) := by
      rw [h1]
      apply ext_euclid2 <;> simp <;> ring
    have h2 := cubeSkew_phase1 h1' (4 * m + 3) le_rfl
    have h2' : cubeSkewState (k₀ + (4 * m + 2) + (4 * m + 3)) =
        vec2 (-4 * (m : ℝ) - 13 / 4) (2 / 5) := by
      rw [h2]
      apply ext_euclid2 <;> simp <;> ring
    have h3 := cubeSkew_phase2 h2' (4 * m + 4) le_rfl
    have h3' : cubeSkewState (k₀ + (4 * m + 2) + (4 * m + 3) + (4 * m + 4)) =
        vec2 (3 / 4) (4 * (m : ℝ) + 22 / 5) := by
      rw [h3]
      apply ext_euclid2 <;> simp <;> ring
    have h4 := cubeSkew_phase3 h3' (4 * m + 5) le_rfl
    have hidx : 8 * (m + 1) ^ 2 + 6 * (m + 1) + 1 =
        k₀ + (4 * m + 2) + (4 * m + 3) + (4 * m + 4) + (4 * m + 5) := by
      dsimp only [k₀]
      ring
    rw [hidx, h4]
    apply ext_euclid2 <;> simp <;> ring

/-- The unique-minimizer skew-symmetric trajectory on `cubeUpdates` is unbounded. -/
theorem cubeSkewState_unbounded : ∀ M : ℝ, ∃ k : ℕ, M < ‖cubeSkewState k‖ := by
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt M
  refine ⟨8 * m ^ 2 + 6 * m + 1, ?_⟩
  have hsq : ‖cubeSkewState (8 * m ^ 2 + 6 * m + 1)‖ ^ 2 =
      (4 * (m : ℝ) + 7 / 4) ^ 2 + (-3 / 5 : ℝ) ^ 2 := by
    rw [cubeSkewState_subseq, norm_sq_euclid2]
    rfl
  have hge : 4 * (m : ℝ) + 7 / 4 ≤ ‖cubeSkewState (8 * m ^ 2 + 6 * m + 1)‖ := by
    nlinarith [norm_nonneg (cubeSkewState (8 * m ^ 2 + 6 * m + 1)), Nat.cast_nonneg (α := ℝ) m]
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### Oblique relaxation and coordinate-correction sharpness counterexamples -/

/-- Constraint normals for the 1D system `x ≥ 0`, `-x ≥ -1/2`. -/
def obliqueNoSepNormal : Fin 2 → ℝ := ![1, -1]

/-- Right-hand sides for the 1D system `x ≥ 0`, `-x ≥ -1/2`. -/
noncomputable def obliqueNoSepRhs : Fin 2 → ℝ := ![0, -1 / 2]

/-- Exact most-violated oblique-relaxation iterates for `x ≥ 0`, `-x ≥ -1/2` with `P = 1`
and `x₀ = 3/4`. -/
noncomputable def obliqueNoSepState (k : ℕ) : ℝ :=
  if k % 2 = 0 then 3 / 4 else -1 / 4

/-- Most-violated constraint index at step `k` for the 1D system without a separator. -/
def obliqueNoSepIdx (k : ℕ) : Fin 2 :=
  if k % 2 = 0 then 1 else 0

/-- The 1D inequality system `x ≥ 0`, `-x ≥ -1/2` is feasible. -/
theorem obliqueNoSep_feasible :
    ∃ x : ℝ, ∀ i : Fin 2, obliqueNoSepRhs i ≤ obliqueNoSepNormal i * x := by
  refine ⟨1 / 4, fun i ↦ ?_⟩
  fin_cases i
  · simp [obliqueNoSepNormal, obliqueNoSepRhs]
  · simp [obliqueNoSepNormal, obliqueNoSepRhs]; norm_num

/-- The 1D inequality system `x ≥ 0`, `-x ≥ -1/2` with `P = 1` admits no positive separator. -/
theorem obliqueNoSep_no_separator :
    ¬ ∃ c γ : ℝ, 0 < γ ∧ ∀ i : Fin 2, γ ≤ c * obliqueNoSepNormal i := by
  rintro ⟨c, γ, hγ, h⟩
  have h0 := h 0
  have h1 := h 1
  simp only [obliqueNoSepNormal, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-- Initial iterate of the 1D oblique-relaxation cycle. -/
theorem obliqueNoSepState_zero : obliqueNoSepState 0 = 3 / 4 := rfl

/-- Additive update rule `x_{k+1} = x_k + a_{i_k}` for the 1D oblique-relaxation cycle. -/
theorem obliqueNoSepState_succ (k : ℕ) :
    obliqueNoSepState (k + 1) = obliqueNoSepState k + obliqueNoSepNormal (obliqueNoSepIdx k) := by
  unfold obliqueNoSepState obliqueNoSepIdx obliqueNoSepNormal
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk, hk1]; norm_num
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp [hk, hk1]; norm_num

/-- At every step `k`, `obliqueNoSepIdx k` strictly minimizes the residual
`a_i * x_k - b_i` and has negative residual `-1/4`. -/
theorem obliqueNoSepIdx_strict_min_residual (k : ℕ) :
    obliqueNoSepNormal (obliqueNoSepIdx k) * obliqueNoSepState k -
        obliqueNoSepRhs (obliqueNoSepIdx k) < 0 ∧
      ∀ i : Fin 2, i ≠ obliqueNoSepIdx k →
        obliqueNoSepNormal (obliqueNoSepIdx k) * obliqueNoSepState k -
            obliqueNoSepRhs (obliqueNoSepIdx k) <
          obliqueNoSepNormal i * obliqueNoSepState k - obliqueNoSepRhs i := by
  unfold obliqueNoSepState obliqueNoSepIdx obliqueNoSepNormal obliqueNoSepRhs
  split_ifs
  · refine ⟨by norm_num, fun i hi ↦ ?_⟩
    fin_cases i
    · norm_num
    · exact absurd rfl hi
  · refine ⟨by norm_num, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · norm_num

/-- Every iterate `obliqueNoSepState k` violates at least one inequality, so the rule never
terminates. -/
theorem obliqueNoSepState_infeasible (k : ℕ) :
    ∃ i : Fin 2, obliqueNoSepNormal i * obliqueNoSepState k < obliqueNoSepRhs i :=
  ⟨obliqueNoSepIdx k, sub_neg.mp (obliqueNoSepIdx_strict_min_residual k).1⟩

/-- The 1D oblique-relaxation iterates alternate between `3/4` and `-1/4` with period `2`. -/
theorem obliqueNoSepState_add_two (k : ℕ) :
    obliqueNoSepState (k + 2) = obliqueNoSepState k := by
  unfold obliqueNoSepState
  simp [Nat.add_mod_right]

/-- Summable positive step lengths `w_k = 2^{-(k + 2)}`. -/
noncomputable def summableStepWeight (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 2)

/-- Iterates for `G = 1`, `b = 1`, `x₀ = 0` with step lengths `w_k = 2^{-(k + 2)}`. -/
noncomputable def summableStepState : ℕ → ℝ
  | 0 => 0
  | k + 1 => summableStepState k + summableStepWeight k

/-- Defining formula for `summableStepWeight`. -/
theorem summableStepWeight_def (k : ℕ) :
    summableStepWeight k = (1 / 2 : ℝ) ^ (k + 2) := rfl

/-- Every step length `summableStepWeight k` is strictly positive. -/
theorem summableStepWeight_pos (k : ℕ) : 0 < summableStepWeight k := by
  unfold summableStepWeight
  positivity

/-- Closed-form expression `x_k = (1 - 2^{-k}) / 2` for the summable-step iterates. -/
theorem summableStepState_eq (k : ℕ) :
    summableStepState k = (1 - (1 / 2 : ℝ) ^ k) / 2 := by
  induction k with
  | zero => simp [summableStepState]
  | succ k ih =>
    simp only [summableStepState, summableStepWeight, ih, pow_succ]
    ring

/-- Every summable-step iterate remains strictly below `1 / 2`. -/
theorem summableStepState_lt_half (k : ℕ) : summableStepState k < 1 / 2 := by
  rw [summableStepState_eq]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  linarith

/-- Every summable-step iterate fails feasibility `1 * x_k ≥ 1`. -/
theorem summableStepState_infeasible (k : ℕ) : 1 * summableStepState k < 1 := by
  linarith [summableStepState_lt_half k]

/-- The `2 × 2` nonsymmetric matrix `[[1, κ], [-κ, 1]]`. -/
def coerciveNonHMatrix (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => κ
    | 1, 0 => -κ
    | 1, 1 => 1

/-- The linear map on `EuclideanSpace ℝ (Fin 2)` represented by `coerciveNonHMatrix κ`. -/
def coerciveNonHLin (κ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 + κ * x 1, -κ * x 0 + x 1]
  map_add' x y := by
    apply ext_euclid2 <;> simp <;> ring
  map_smul' c x := by
    apply ext_euclid2 <;> simp <;> ring

@[simp, grind =]
theorem coerciveNonHLin_apply_zero (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coerciveNonHLin κ x 0 = x 0 + κ * x 1 := rfl

@[simp, grind =]
theorem coerciveNonHLin_apply_one (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coerciveNonHLin κ x 1 = -κ * x 0 + x 1 := rfl

/-- The comparison matrix `[[1, -κ], [-κ, 1]]` of `coerciveNonHMatrix κ` (for `κ ≥ 0`). -/
def coerciveNonHComparison (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -κ

/-- The symmetric part of `coerciveNonHMatrix κ` is the identity matrix for every `κ`. -/
theorem coerciveNonHMatrix_symm_part (κ : ℝ) :
    (1 / 2 : ℝ) • (coerciveNonHMatrix κ + (coerciveNonHMatrix κ)ᵀ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coerciveNonHMatrix, Function.swap] <;> ring

/-- `coerciveNonHLin κ` is coercive with modulus `1` for every `κ`. -/
theorem inner_coerciveNonHLin_self (κ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪coerciveNonHLin κ z, z⟫_ℝ = ‖z‖ ^ 2 := by
  rw [inner_euclid2, norm_sq_euclid2]
  simp only [coerciveNonHLin_apply_zero, coerciveNonHLin_apply_one]
  ring

/-- The vector `(1, 1)` is an eigenvector of `coerciveNonHComparison κ` with eigenvalue `1 - κ`. -/
theorem coerciveNonHComparison_mulVec_ones (κ : ℝ) :
    coerciveNonHComparison κ *ᵥ ![1, 1] = (1 - κ) • ![1, 1] := by
  ext i
  fin_cases i <;>
    simp [coerciveNonHComparison, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- For `κ > 1`, `coerciveNonHComparison κ` has negative eigenvalue `1 - κ < 0` on `(1, 1)`
and admits no entrywise-positive vector mapped to an entrywise-positive vector (so
`coerciveNonHMatrix κ` is not an H-matrix). -/
theorem coerciveNonHComparison_neg_eigenvalue {κ : ℝ} (hκ : 1 < κ) :
    1 - κ < 0 ∧
      coerciveNonHComparison κ *ᵥ ![1, 1] = (1 - κ) • ![1, 1] ∧
      ¬ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (coerciveNonHComparison κ *ᵥ v) i := by
  refine ⟨by linarith, coerciveNonHComparison_mulVec_ones κ, ?_⟩
  rintro ⟨v, hvpos, hMvpos⟩
  have h0 := hMvpos 0
  have h1 := hMvpos 1
  simp only [coerciveNonHComparison, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1
  have hv0 := hvpos 0
  have hv1 := hvpos 1
  nlinarith

/-- Unbounded coordinate-correction iterates `x_k = (k, 1)` for `planarSkewLin`, `b = 0`,
starting at `(0, 1)`. -/
def coordSkewState (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k : ℝ), 1]

/-- The zero vector is feasible for `planarSkewLin x ≥ 0`. -/
theorem coordSkew_zero_feasible : ∀ i : Fin 2, 0 ≤ planarSkewLin 0 i := by
  intro i
  simp

/-- Initial state of the unbounded coordinate-correction run. -/
theorem coordSkewState_zero : coordSkewState 0 = WithLp.toLp 2 ![0, 1] := by
  apply ext_euclid2 <;> simp [coordSkewState]

/-- Each coordinate correction adds `e₀ = (1, 0)` to `coordSkewState k`. -/
theorem coordSkewState_succ (k : ℕ) :
    coordSkewState (k + 1) = coordSkewState k + WithLp.toLp 2 ![1, 0] := by
  apply ext_euclid2 <;> simp [coordSkewState]

/-- At every step `k`, coordinate `0` has negative residual `-1` and is strictly more violated
than coordinate `1` (which has residual `k ≥ 0`). -/
theorem coordSkewState_first_coord_strict_min (k : ℕ) :
    planarSkewLin (coordSkewState k) 0 = -1 ∧
      planarSkewLin (coordSkewState k) 1 = (k : ℝ) ∧
      planarSkewLin (coordSkewState k) 0 < 0 ∧
      ∀ i : Fin 2, i ≠ 0 →
        planarSkewLin (coordSkewState k) 0 < planarSkewLin (coordSkewState k) i := by
  have h0 : planarSkewLin (coordSkewState k) 0 = -1 := by
    simp [coordSkewState]
  have h1 : planarSkewLin (coordSkewState k) 1 = (k : ℝ) := by
    simp [coordSkewState]
  refine ⟨h0, h1, by linarith, fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · change planarSkewLin (coordSkewState k) 0 < planarSkewLin (coordSkewState k) 1
    rw [h0, h1]
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The noncoercive coordinate-correction run `coordSkewState` is unbounded. -/
theorem coordSkewState_unbounded : ∀ M : ℝ, ∃ k : ℕ, M < ‖coordSkewState k‖ := by
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt M
  refine ⟨k, ?_⟩
  have hsq : ‖coordSkewState k‖ ^ 2 = (k : ℝ) ^ 2 + 1 := by
    rw [norm_sq_euclid2]
    simp [coordSkewState]
  have hge : (k : ℝ) ≤ ‖coordSkewState k‖ := by
    nlinarith [norm_nonneg (coordSkewState k), Nat.cast_nonneg (α := ℝ) k]
  linarith

/-! ### Necessity of `0 ∈ convexHull ℝ U` and linear dependence on `B` -/

/-- If `U` is a finite set in a real Hilbert space (in particular, any finite-dimensional real
inner-product space) whose convex hull does not contain `0`, then there exist `c` and `γ > 0`
strictly separating `0` from `U`: `γ ≤ ⟪c, u⟫_ℝ` for all `u ∈ U`. -/
theorem exists_strict_separator_of_zero_not_mem_convexHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Finset E} (h0 : (0 : E) ∉ convexHull ℝ (U : Set E)) :
    ∃ c : E, ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ U, γ ≤ ⟪c, u⟫_ℝ := by
  have hclosed : IsClosed (convexHull ℝ (U : Set E)) :=
    U.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f, γ, hf0, hfU⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ (U : Set E)) hclosed h0
  rw [map_zero] at hf0
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, γ, hf0, fun u hu ↦ ?_⟩
  have hmem : u ∈ convexHull ℝ (U : Set E) := subset_convexHull ℝ (U : Set E) hu
  have heq : ⟪(InnerProductSpace.toDual ℝ E).symm f, u⟫_ℝ = f u := by
    change InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm f) u = f u
    simp
  rw [heq]
  exact le_of_lt (hfU u hmem)

/-- Any additive `U`-valued trajectory drifts linearly along a separating functional. -/
theorem inner_drift_of_separator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Finset E} {c : E} {γ : ℝ} (hsep : ∀ v ∈ U, γ ≤ ⟪c, v⟫_ℝ)
    {z u : ℕ → E} (hu : ∀ k, u k ∈ U) (hstep : ∀ k, z (k + 1) = z k + u k) (k : ℕ) :
    ⟪c, z 0⟫_ℝ + (k : ℝ) * γ ≤ ⟪c, z k⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, inner_add_right, Nat.cast_add, Nat.cast_one]
    have hinc := hsep (u k) (hu k)
    linarith

/-- If `U` is nonempty and `0 ∉ convexHull ℝ U`, then every `U`-valued additive trajectory
drifts linearly in some direction and is unbounded, independently of the selection rule. -/
theorem additive_trajectory_unbounded_of_zero_not_mem_convexHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Finset E} (hU : U.Nonempty) (h0 : (0 : E) ∉ convexHull ℝ (U : Set E))
    {z u : ℕ → E} (hu : ∀ k, u k ∈ U) (hstep : ∀ k, z (k + 1) = z k + u k) :
    (∃ c : E, ∃ γ : ℝ, 0 < γ ∧ (∀ v ∈ U, γ ≤ ⟪c, v⟫_ℝ) ∧
        ∀ k : ℕ, ⟪c, z 0⟫_ℝ + (k : ℝ) * γ ≤ ⟪c, z k⟫_ℝ) ∧
      ∀ M : ℝ, ∃ k : ℕ, M < ‖z k‖ := by
  obtain ⟨c, γ, hγ, hsep⟩ := exists_strict_separator_of_zero_not_mem_convexHull h0
  have hdrift : ∀ k : ℕ, ⟪c, z 0⟫_ℝ + (k : ℝ) * γ ≤ ⟪c, z k⟫_ℝ :=
    inner_drift_of_separator hsep hu hstep
  refine ⟨⟨c, γ, hγ, hsep, hdrift⟩, fun M ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := hU
  have hc_ne : c ≠ 0 := by
    intro hc0
    have := hsep v₀ hv₀
    rw [hc0, inner_zero_left] at this
    linarith
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖c‖ * M - ⟪c, z 0⟫_ℝ) / γ)
  refine ⟨k, ?_⟩
  have hkg : ‖c‖ * M - ⟪c, z 0⟫_ℝ < (k : ℝ) * γ := (div_lt_iff₀ hγ).mp hk
  have hcs : ⟪c, z k⟫_ℝ ≤ ‖c‖ * ‖z k‖ := real_inner_le_norm c (z k)
  have hmul : ‖c‖ * M < ‖c‖ * ‖z k‖ := by linarith [hdrift k]
  exact lt_of_mul_lt_mul_left hmul hc_pos.le

/-- The one-dimensional update set `{-1, 0, 1}`. -/
noncomputable def unitIntervalUpdates : Finset ℝ := {-1, 0, 1}

/-- The origin belongs to the convex hull of `unitIntervalUpdates`. -/
theorem zero_mem_convexHull_unitIntervalUpdates :
    (0 : ℝ) ∈ convexHull ℝ (unitIntervalUpdates : Set ℝ) :=
  subset_convexHull ℝ _ (by simp [unitIntervalUpdates])

/-- The `B`-approximate trajectory states `z_k = min(k, ⌊B / 2⌋₊)` on `ℝ` for `A = id`
and `U = {-1, 0, 1}`. -/
noncomputable def linearBState (B : ℝ) (k : ℕ) : ℝ :=
  min (k : ℝ) (⌊B / 2⌋₊ : ℝ)

/-- The `B`-approximate trajectory increments `u_k = 1` for `k < ⌊B / 2⌋₊` and `0` thereafter. -/
noncomputable def linearBInc (B : ℝ) (k : ℕ) : ℝ :=
  if k < ⌊B / 2⌋₊ then 1 else 0

/-- The trajectory `linearBState B` starts at `0`. -/
theorem linearBState_zero (B : ℝ) : linearBState B 0 = 0 := by
  unfold linearBState
  simp

/-- Every increment `linearBInc B k` belongs to `{-1, 0, 1}`. -/
theorem linearBInc_mem_unitIntervalUpdates (B : ℝ) (k : ℕ) :
    linearBInc B k ∈ unitIntervalUpdates := by
  unfold linearBInc
  split_ifs <;> simp [unitIntervalUpdates]

/-- Additive transition law for `linearBState B`. -/
theorem linearBState_succ (B : ℝ) (k : ℕ) :
    linearBState B (k + 1) = linearBState B k + linearBInc B k := by
  unfold linearBState linearBInc
  split_ifs with h
  · have hle1 : (k : ℝ) ≤ (⌊B / 2⌋₊ : ℝ) := by exact_mod_cast le_of_lt h
    have hle2 : ((k + 1 : ℕ) : ℝ) ≤ (⌊B / 2⌋₊ : ℝ) := by exact_mod_cast h
    rw [min_eq_left hle1, min_eq_left hle2, Nat.cast_add, Nat.cast_one]
  · have hge1 : (⌊B / 2⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt h
    have hge2 : (⌊B / 2⌋₊ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    rw [min_eq_right hge1, min_eq_right hge2, add_zero]

/-- For every `B ≥ 2`, `linearBInc B k` satisfies the `B`-approximate oracle condition for
`A = id` on `{-1, 0, 1}`. -/
theorem linearBInc_approx_min {B : ℝ} (hB : 2 ≤ B) (k : ℕ) :
    ∀ v ∈ unitIntervalUpdates,
      ⟪linearBState B k, linearBInc B k⟫_ℝ ≤ ⟪linearBState B k, v⟫_ℝ + B := by
  intro v hv
  simp only [RCLike.inner_apply, conj_trivial]
  have hfloor : (⌊B / 2⌋₊ : ℝ) ≤ B / 2 := Nat.floor_le (by linarith)
  have hz_nonneg : 0 ≤ linearBState B k := by
    unfold linearBState
    exact le_min (Nat.cast_nonneg k) (Nat.cast_nonneg _)
  have hz_le : linearBState B k ≤ B / 2 :=
    le_trans (min_le_right _ _) hfloor
  simp only [unitIntervalUpdates, Finset.mem_insert, Finset.mem_singleton] at hv
  unfold linearBInc
  split_ifs
  · rcases hv with rfl | rfl | rfl <;> linarith
  · rcases hv with rfl | rfl | rfl <;> linarith

/-- At step `k = ⌊B / 2⌋₊`, `|linearBState B k| = ⌊B / 2⌋₊`. -/
theorem linearBState_peak_abs (B : ℝ) :
    |linearBState B ⌊B / 2⌋₊| = (⌊B / 2⌋₊ : ℝ) := by
  unfold linearBState
  rw [min_self, abs_of_nonneg (Nat.cast_nonneg _)]

/-- For every `B ≥ 2`, the peak state `|linearBState B ⌊B / 2⌋₊|` is strictly positive and
exceeds `B / 2 - 1`. -/
theorem linearBState_peak_gt {B : ℝ} (hB : 2 ≤ B) :
    0 < |linearBState B ⌊B / 2⌋₊| ∧ B / 2 - 1 < |linearBState B ⌊B / 2⌋₊| := by
  rw [linearBState_peak_abs]
  have h1 : 1 ≤ ⌊B / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpos : (0 : ℝ) < (⌊B / 2⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hlt : B / 2 < (⌊B / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (B / 2)
  exact ⟨hpos, by linarith⟩

/-- No bound growing sublinearly in `B` can uniformly dominate `|linearBState B k|` over all
`B ≥ 2`. -/
theorem not_sublinear_bound_in_tolerance {f : ℝ → ℝ}
    (hf : Filter.Tendsto (fun B ↦ f B / B) Filter.atTop (nhds 0)) :
    ¬ ∀ B : ℝ, 2 ≤ B → ∀ k : ℕ, |linearBState B k| ≤ f B := by
  intro hbound
  have hlt : ∀ᶠ B : ℝ in Filter.atTop, f B / B < 1 / 4 :=
    hf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨B₀, hB₀⟩ := hlt
  set B : ℝ := max (max B₀ 2) 5
  have hB2 : 2 ≤ B := le_trans (le_max_right B₀ 2) (le_max_left _ 5)
  have hB5 : 5 ≤ B := le_max_right _ 5
  have hBB₀ : B₀ ≤ B := le_trans (le_max_left B₀ 2) (le_max_left _ 5)
  have hfB : f B < B / 4 := by
    have hdiv := hB₀ B hBB₀
    have hBpos : 0 < B := by linarith
    have := (div_lt_iff₀ hBpos).mp hdiv
    linarith
  have hpeak := (linearBState_peak_gt hB2).2
  have hle := hbound B hB2 ⌊B / 2⌋₊
  linarith

/-! ### Direct connections to the trajectory and coercivity predicates -/

/-- `planarSkewLin` is not coercive in the sense of `IsCoerciveLinearMap`. -/
theorem not_isCoerciveLinearMap_planarSkewLin : ¬ IsCoerciveLinearMap planarSkewLin := by
  simpa [isCoerciveLinearMap_iff] using not_coercive_planarSkewLin

/-- `planarCoerciveSkewLin` is coercive in the sense of `IsCoerciveLinearMap`. -/
theorem isCoerciveLinearMap_planarCoerciveSkewLin :
    IsCoerciveLinearMap planarCoerciveSkewLin :=
  (isCoerciveLinearMap_iff _).mpr
    ⟨1, zero_lt_one, fun z ↦ by rw [one_mul, inner_planarCoerciveSkewLin_self]⟩

/-- The identity two-cycle on `cubeUpdates` is an exact trajectory. -/
theorem isExactTrajectory_cubeId :
    IsExactTrajectory cubeUpdates (LinearMap.id (R := ℝ)) cubeIdState cubeIdInc := by
  rw [isExactTrajectory_iff, isApproxTrajectory_iff_forall_mem cubeUpdates_nonempty,
    isPerceptronTrajectory_iff]
  refine ⟨fun k ↦ ⟨cubeIdInc_mem_cubeUpdates k, cubeIdState_succ k⟩, fun k v hv ↦ ?_⟩
  rw [add_zero]
  by_cases h : v = cubeIdInc k
  · simp [h]
  · exact (cubeIdInc_strict_min k v hv h).le

/-- The coercive nonsymmetric six-cycle on `cubeUpdates` is an exact trajectory. -/
theorem isExactTrajectory_cubeCoercive :
    IsExactTrajectory cubeUpdates planarCoerciveSkewLin cubeCoerciveState cubeCoerciveInc := by
  rw [isExactTrajectory_iff, isApproxTrajectory_iff_forall_mem cubeUpdates_nonempty,
    isPerceptronTrajectory_iff]
  refine ⟨fun k ↦ ⟨cubeCoerciveInc_mem_cubeUpdates k, cubeCoerciveState_succ k⟩, fun k v hv ↦ ?_⟩
  rw [add_zero]
  by_cases h : v = cubeCoerciveInc k
  · simp [h]
  · exact (cubeCoerciveInc_strict_min k v hv h).le

/-- The cross-polytope `\Theta(\sqrt{k})` spiral is an exact trajectory for `planarSkewLin`. -/
theorem isExactTrajectory_crossSpiral :
    IsExactTrajectory crossUpdates planarSkewLin crossSpiralState crossSpiralInc := by
  rw [isExactTrajectory_iff, isApproxTrajectory_iff_forall_mem crossUpdates_nonempty,
    isPerceptronTrajectory_iff]
  refine ⟨fun k ↦ ⟨crossSpiralInc_mem_crossUpdates k, crossSpiralState_succ k⟩, fun k v hv ↦ ?_⟩
  simpa using crossSpiralInc_exact_min k v hv

/-- The unique-minimizer skew-symmetric cube-vertex trajectory is an exact trajectory. -/
theorem isExactTrajectory_cubeSkew :
    IsExactTrajectory cubeUpdates planarSkewLin cubeSkewState cubeSkewInc := by
  rw [isExactTrajectory_iff, isApproxTrajectory_iff_forall_mem cubeUpdates_nonempty,
    isPerceptronTrajectory_iff]
  refine ⟨fun k ↦ ⟨cubeSkewInc_mem_cubeUpdates k, cubeSkewState_succ k⟩, fun k v hv ↦ ?_⟩
  rw [add_zero]
  by_cases h : v = cubeSkewInc k
  · simp [h]
  · exact (cubeSkewInc_strict_min k v hv h).le

/-- For every `B ≥ 2`, `(linearBState B, linearBInc B)` is a `B`-approximate trajectory for
`(unitIntervalUpdates, id)`. -/
theorem isApproxTrajectory_linearB {B : ℝ} (hB : 2 ≤ B) :
    IsApproxTrajectory unitIntervalUpdates (LinearMap.id (R := ℝ)) B
      (linearBState B) (linearBInc B) := by
  have hne : unitIntervalUpdates.Nonempty := ⟨0, by simp [unitIntervalUpdates]⟩
  rw [isApproxTrajectory_iff_forall_mem hne, isPerceptronTrajectory_iff]
  exact ⟨fun k ↦ ⟨linearBInc_mem_unitIntervalUpdates B k, linearBState_succ B k⟩,
    fun k v hv ↦ by simpa using linearBInc_approx_min hB k v hv⟩

end Papers.arxiv_2609_18342
