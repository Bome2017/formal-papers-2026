module

/- Source paper attribution (adapted work):
   Segregated historical v1-only module.
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v1; Section 3 removed
   prior to v4), https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Simplex Preliminaries, Sharp ABC Method, and Basic Polynomials

This module formalizes Section 3.1 of the earlier `arXiv:2601.00916v1` preprint (which was
removed before the checked-in `arXiv:2601.00916v4` revision
`main.tex`): elementary symmetric polynomial identities (both in
general `(u, v, w)` coordinates and on the affine plane
`S = { (x, y, z) ∈ ℝ^3 : x + y + z = 1 }`), sharp fiber-wise ABC theorems (together with a
counterexample to the unconditioned `v1` quadratic statement), existence of global maxima on `S`
for continuous functions tending to `-∞` with the Euclidean norm, and non-positivity with unique
equality at `(1/3, 1/3, 1/3)` for the twelve polynomials `P_1, ..., P_{12}`.

## Main declarations

- `Papers.«arxiv-2601.00916».simplexPlane`, `Papers.«arxiv-2601.00916».elemSymmU`,
  `Papers.«arxiv-2601.00916».elemSymmV`, `Papers.«arxiv-2601.00916».elemSymmW`
- `Papers.«arxiv-2601.00916».elemSymmW_mem_fiber_interval_general`,
  `Papers.«arxiv-2601.00916».abc_linear_general_fiber_bounds`,
  `Papers.«arxiv-2601.00916».abc_linear_fiber_le`,
  `Papers.«arxiv-2601.00916».abc_linear_fiber_ge`,
  `Papers.«arxiv-2601.00916».abc_convex_quad_fiber_le`,
  `Papers.«arxiv-2601.00916».abc_concave_quad_fiber_le`,
  `Papers.«arxiv-2601.00916».not_abc_concave_endpoint_only`
- `Papers.«arxiv-2601.00916».exists_isMaxOn_simplexPlane_of_tendsto_cobounded`,
  `Papers.«arxiv-2601.00916».exists_coercive_continuous_on_simplexPlane`
- `Papers.«arxiv-2601.00916».polyP1` .. `Papers.«arxiv-2601.00916».polyP12` and
  `Papers.«arxiv-2601.00916».polyP1_nonpos_and_eq_iff` ..
  `Papers.«arxiv-2601.00916».polyP12_nonpos_and_eq_iff`

## Source correspondence

- `arXiv:2601.00916v1`, Section 3.1 (removed in `arXiv:2601.00916v4`,
  `main.tex`):
  - `simplexPlane`, `elemSymmU`, `elemSymmV`, `elemSymmW`,
    `elemSymmW_mem_fiber_interval_general`, `abc_linear_general_fiber_bounds`,
    `abc_linear_fiber_le`, `abc_linear_fiber_ge`, `abc_convex_quad_fiber_le`,
    `abc_concave_quad_fiber_le`.
  - `v1` Lemma `\label{typicalfactinanalysis}`:
    `exists_isMaxOn_simplexPlane_of_tendsto_cobounded`.
  - `v1` Lemma `\label{basicingredients}`: `polyP1`–`polyP12` and their non-positivity theorems.

## Historical v1 Context

- `v1` Lemmas `\label{ABC1}` and `\label{ABC2}` (removed in `v4`) omitted the fixed-`(u, v)`
  fiber constraint and, for concave quadratics in `w`, the interior vertex maximum; see
  `not_abc_concave_endpoint_only` and `Papers/arxiv-2601.00916/README.md`.
-/

public section

namespace Papers.arxiv_2601_00916

/-! ### Simplex plane, elementary symmetric polynomials, and sharp ABC fiber lemmas -/

/-- The affine constraint plane `S = { (x, y, z) ∈ ℝ^3 : x + y + z = 1 }`. -/
@[expose] def simplexPlane : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 + p.2.1 + p.2.2 = 1}

theorem simplexPlane_def : simplexPlane = {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1} :=
  rfl

@[simp]
theorem mem_simplexPlane_iff {x y z : ℝ} : (x, y, z) ∈ simplexPlane ↔ x + y + z = 1 :=
  Iff.rfl

/-- First elementary symmetric polynomial `u = x + y + z`. -/
@[expose] def elemSymmU (x y z : ℝ) : ℝ := x + y + z

theorem elemSymmU_def (x y z : ℝ) : elemSymmU x y z = x + y + z := rfl

/-- Second elementary symmetric polynomial `v = x y + x z + y z`. -/
@[expose] def elemSymmV (x y z : ℝ) : ℝ := x * y + x * z + y * z

theorem elemSymmV_def (x y z : ℝ) : elemSymmV x y z = x * y + x * z + y * z := rfl

/-- Third elementary symmetric polynomial `w = x y z`. -/
@[expose] def elemSymmW (x y z : ℝ) : ℝ := x * y * z

theorem elemSymmW_def (x y z : ℝ) : elemSymmW x y z = x * y * z := rfl

/-- Cubic discriminant `(x - y)^2 (y - z)^2 (z - x)^2` on `x + y + z = 1`. -/
theorem cubic_discriminant_eq_on_simplex {x y z : ℝ} (h : x + y + z = 1) :
    (x - y) ^ 2 * (y - z) ^ 2 * (z - x) ^ 2 =
      let v := elemSymmV x y z
      let w := elemSymmW x y z
      v ^ 2 - 4 * v ^ 3 - 4 * w + 18 * v * w - 27 * w ^ 2 := by
  dsimp only [elemSymmV, elemSymmW]
  have hz : z = 1 - x - y := by linarith
  subst hz
  ring

/-- On `x + y + z = 1`, `v = x y + x z + y z ≤ 1 / 3`. -/
theorem elemSymmV_le_third_on_simplex {x y z : ℝ} (h : x + y + z = 1) :
    elemSymmV x y z ≤ 1 / 3 := by
  dsimp only [elemSymmV]
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- On `x + y + z = 1`, `v = x y + x z + y z = 1 / 3` if and only if `x = y = z = 1 / 3`. -/
theorem elemSymmV_eq_third_iff_on_simplex {x y z : ℝ} (h : x + y + z = 1) :
    elemSymmV x y z = 1 / 3 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3 := by
  dsimp only [elemSymmV]
  constructor
  · intro hv
    have hid : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
        2 * (x + y + z) ^ 2 - 6 * (x * y + x * z + y * z) := by ring
    have hsq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by rw [hid, h, hv]; norm_num
    have h1 : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]))
    have h2 : y = z := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]))
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Fiber interval for `w = x y z` at fixed `u = 1` and `v = x y + x z + y z`:
for `t₁ = (1 + √(1 - 3 v)) / 3` and `t₂ = (1 - √(1 - 3 v)) / 3`, both `(t_i, t_i, 1 - 2 t_i)`
lie in `simplexPlane` with second symmetric sum `v`, and
`elemSymmW t₁ t₁ (1 - 2 * t₁) ≤ x y z ≤ elemSymmW t₂ t₂ (1 - 2 * t₂)`. -/
theorem elemSymmW_mem_fiber_interval {x y z : ℝ} (h : x + y + z = 1) :
    let d := Real.sqrt (1 - 3 * elemSymmV x y z)
    let t₁ := (1 + d) / 3
    let t₂ := (1 - d) / 3
    elemSymmV t₁ t₁ (1 - 2 * t₁) = elemSymmV x y z ∧
    elemSymmV t₂ t₂ (1 - 2 * t₂) = elemSymmV x y z ∧
    elemSymmW t₁ t₁ (1 - 2 * t₁) ≤ elemSymmW x y z ∧
    elemSymmW x y z ≤ elemSymmW t₂ t₂ (1 - 2 * t₂) := by
  intro d t₁ t₂
  set v := elemSymmV x y z
  set w := elemSymmW x y z
  have hv_le : v ≤ 1 / 3 := elemSymmV_le_third_on_simplex h
  have hd_arg : 0 ≤ 1 - 3 * v := by linarith
  have hd_sq : d ^ 2 = 1 - 3 * v := Real.sq_sqrt hd_arg
  have hv1 : elemSymmV t₁ t₁ (1 - 2 * t₁) = v := by
    have hid : elemSymmV t₁ t₁ (1 - 2 * t₁) = (1 - d ^ 2) / 3 := by
      dsimp only [elemSymmV, t₁]; ring
    rw [hid, hd_sq]; ring
  have hv2 : elemSymmV t₂ t₂ (1 - 2 * t₂) = v := by
    have hid : elemSymmV t₂ t₂ (1 - 2 * t₂) = (1 - d ^ 2) / 3 := by
      dsimp only [elemSymmV, t₂]; ring
    rw [hid, hd_sq]; ring
  have hdisc_nonneg : 0 ≤ (x - y) ^ 2 * (y - z) ^ 2 * (z - x) ^ 2 := by positivity
  rw [cubic_discriminant_eq_on_simplex h] at hdisc_nonneg
  change 0 ≤ v ^ 2 - 4 * v ^ 3 - 4 * w + 18 * v * w - 27 * w ^ 2 at hdisc_nonneg
  have hsq_id : (27 * w + 2 - 9 * v) ^ 2 - 4 * (1 - 3 * v) ^ 3 =
      -27 * (v ^ 2 - 4 * v ^ 3 - 4 * w + 18 * v * w - 27 * w ^ 2) := by ring
  have hsq_bound : (27 * w + 2 - 9 * v) ^ 2 ≤ (2 * d ^ 3) ^ 2 := by
    have h1 : (2 * d ^ 3) ^ 2 = 4 * (d ^ 2) ^ 3 := by ring
    rw [h1, hd_sq]
    linarith
  have hd_nonneg : 0 ≤ 2 * d ^ 3 := by positivity
  obtain ⟨hlow, hhigh⟩ := abs_le_of_sq_le_sq' hsq_bound hd_nonneg
  have hw1_eq : elemSymmW t₁ t₁ (1 - 2 * t₁) = (9 * v - 2 - 2 * d ^ 3) / 27 := by
    have hid : elemSymmW t₁ t₁ (1 - 2 * t₁) = (1 - 3 * d ^ 2 - 2 * d ^ 3) / 27 := by
      dsimp only [elemSymmW, t₁]; ring
    rw [hid, hd_sq]; ring
  have hw2_eq : elemSymmW t₂ t₂ (1 - 2 * t₂) = (9 * v - 2 + 2 * d ^ 3) / 27 := by
    have hid : elemSymmW t₂ t₂ (1 - 2 * t₂) = (1 - 3 * d ^ 2 + 2 * d ^ 3) / 27 := by
      dsimp only [elemSymmW, t₂]; ring
    rw [hid, hd_sq]; ring
  refine ⟨hv1, hv2, ?_, ?_⟩
  · rw [hw1_eq]; linarith
  · rw [hw2_eq]; linarith

/-- General fiber interval for `w = x y z` at fixed `u = x + y + z` and `v = x y + x z + y z`:
for `d = √(u^2 - 3 v)`, `t₁ = (u + d) / 3`, and `t₂ = (u - d) / 3`, both `(t_i, t_i, u - 2 t_i)`
share the same `(u, v)` coordinates and satisfy
`elemSymmW t₁ t₁ (u - 2 * t₁) ≤ x y z ≤ elemSymmW t₂ t₂ (u - 2 * t₂)`. -/
theorem elemSymmW_mem_fiber_interval_general (x y z : ℝ) :
    let u := elemSymmU x y z
    let v := elemSymmV x y z
    let d := Real.sqrt (u ^ 2 - 3 * v)
    let t₁ := (u + d) / 3
    let t₂ := (u - d) / 3
    elemSymmU t₁ t₁ (u - 2 * t₁) = u ∧
    elemSymmU t₂ t₂ (u - 2 * t₂) = u ∧
    elemSymmV t₁ t₁ (u - 2 * t₁) = v ∧
    elemSymmV t₂ t₂ (u - 2 * t₂) = v ∧
    elemSymmW t₁ t₁ (u - 2 * t₁) ≤ elemSymmW x y z ∧
    elemSymmW x y z ≤ elemSymmW t₂ t₂ (u - 2 * t₂) := by
  intro u v d t₁ t₂
  set w := elemSymmW x y z
  have hd_arg : 0 ≤ u ^ 2 - 3 * v := by
    have hid : 2 * (u ^ 2 - 3 * v) = (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
      dsimp only [u, v, elemSymmU, elemSymmV]; ring
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hd_sq : d ^ 2 = u ^ 2 - 3 * v := Real.sq_sqrt hd_arg
  have hu1 : elemSymmU t₁ t₁ (u - 2 * t₁) = u := by dsimp only [elemSymmU]; ring
  have hu2 : elemSymmU t₂ t₂ (u - 2 * t₂) = u := by dsimp only [elemSymmU]; ring
  have hv1 : elemSymmV t₁ t₁ (u - 2 * t₁) = v := by
    have hid : elemSymmV t₁ t₁ (u - 2 * t₁) = (u ^ 2 - d ^ 2) / 3 := by
      dsimp only [elemSymmV, t₁]; ring
    rw [hid, hd_sq]; ring
  have hv2 : elemSymmV t₂ t₂ (u - 2 * t₂) = v := by
    have hid : elemSymmV t₂ t₂ (u - 2 * t₂) = (u ^ 2 - d ^ 2) / 3 := by
      dsimp only [elemSymmV, t₂]; ring
    rw [hid, hd_sq]; ring
  have hdisc_eq : (x - y) ^ 2 * (y - z) ^ 2 * (z - x) ^ 2 =
      u ^ 2 * v ^ 2 - 4 * v ^ 3 - 4 * u ^ 3 * w + 18 * u * v * w - 27 * w ^ 2 := by
    dsimp only [u, v, w, elemSymmU, elemSymmV, elemSymmW]; ring
  have hdisc_nonneg : 0 ≤ u ^ 2 * v ^ 2 - 4 * v ^ 3 - 4 * u ^ 3 * w +
      18 * u * v * w - 27 * w ^ 2 := by
    rw [← hdisc_eq]; positivity
  have hsq_id : (27 * w + 2 * u ^ 3 - 9 * u * v) ^ 2 - 4 * (u ^ 2 - 3 * v) ^ 3 =
      -27 * (u ^ 2 * v ^ 2 - 4 * v ^ 3 - 4 * u ^ 3 * w + 18 * u * v * w - 27 * w ^ 2) := by
    ring
  have hsq_bound : (27 * w + 2 * u ^ 3 - 9 * u * v) ^ 2 ≤ (2 * d ^ 3) ^ 2 := by
    have h1 : (2 * d ^ 3) ^ 2 = 4 * (d ^ 2) ^ 3 := by ring
    rw [h1, hd_sq]
    linarith
  have hd_nonneg : 0 ≤ 2 * d ^ 3 := by positivity
  obtain ⟨hlow, hhigh⟩ := abs_le_of_sq_le_sq' hsq_bound hd_nonneg
  have hw1_eq : elemSymmW t₁ t₁ (u - 2 * t₁) = (9 * u * v - 2 * u ^ 3 - 2 * d ^ 3) / 27 := by
    have hid : elemSymmW t₁ t₁ (u - 2 * t₁) = (u ^ 3 - 3 * u * d ^ 2 - 2 * d ^ 3) / 27 := by
      dsimp only [elemSymmW, t₁]; ring
    rw [hid, hd_sq]; ring
  have hw2_eq : elemSymmW t₂ t₂ (u - 2 * t₂) = (9 * u * v - 2 * u ^ 3 + 2 * d ^ 3) / 27 := by
    have hid : elemSymmW t₂ t₂ (u - 2 * t₂) = (u ^ 3 - 3 * u * d ^ 2 + 2 * d ^ 3) / 27 := by
      dsimp only [elemSymmW, t₂]; ring
    rw [hid, hd_sq]; ring
  refine ⟨hu1, hu2, hv1, hv2, ?_, ?_⟩
  · rw [hw1_eq]; linarith
  · rw [hw2_eq]; linarith

/-- General linear ABC fiber theorem: any function of the form `a(u, v) * w + b(u, v)` is
bounded below and above on each fixed-`(u, v)` fiber by its values at the two equal-variable
endpoints `(t₁, t₁, u - 2 t₁)` and `(t₂, t₂, u - 2 t₂)`. -/
theorem abc_linear_general_fiber_bounds (a b : ℝ → ℝ → ℝ) (x y z : ℝ) :
    let u := elemSymmU x y z
    let v := elemSymmV x y z
    let d := Real.sqrt (u ^ 2 - 3 * v)
    let t₁ := (u + d) / 3
    let t₂ := (u - d) / 3
    min (a u v * elemSymmW t₁ t₁ (u - 2 * t₁) + b u v)
        (a u v * elemSymmW t₂ t₂ (u - 2 * t₂) + b u v) ≤
      a u v * elemSymmW x y z + b u v ∧
    a u v * elemSymmW x y z + b u v ≤
      max (a u v * elemSymmW t₁ t₁ (u - 2 * t₁) + b u v)
          (a u v * elemSymmW t₂ t₂ (u - 2 * t₂) + b u v) := by
  intro u v d t₁ t₂
  obtain ⟨_, _, _, _, hw1, hw2⟩ := elemSymmW_mem_fiber_interval_general x y z
  rcases le_total 0 (a u v) with ha | ha
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- Sharp linear ABC fiber upper bound on `simplexPlane`: any symmetric polynomial of the form
`a(v) * w + b(v)` is bounded above on each `(u = 1, v)` fiber by the maximum of its values at
the two equal-variable endpoints `(t₁, t₁, 1 - 2 t₁)` and `(t₂, t₂, 1 - 2 t₂)`. -/
theorem abc_linear_fiber_le (a b : ℝ → ℝ) {x y z : ℝ} (h : x + y + z = 1) :
    let v := elemSymmV x y z
    let d := Real.sqrt (1 - 3 * v)
    let t₁ := (1 + d) / 3
    let t₂ := (1 - d) / 3
    a v * elemSymmW x y z + b v ≤
      max (a v * elemSymmW t₁ t₁ (1 - 2 * t₁) + b v)
          (a v * elemSymmW t₂ t₂ (1 - 2 * t₂) + b v) := by
  intro v d t₁ t₂
  obtain ⟨_, _, hw1, hw2⟩ := elemSymmW_mem_fiber_interval h
  rcases le_total 0 (a v) with ha | ha
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- Sharp linear ABC fiber lower bound on `simplexPlane`: any symmetric polynomial of the form
`a(v) * w + b(v)` is bounded below on each `(u = 1, v)` fiber by the minimum of its values at
the two equal-variable endpoints `(t₁, t₁, 1 - 2 t₁)` and `(t₂, t₂, 1 - 2 t₂)`. -/
theorem abc_linear_fiber_ge (a b : ℝ → ℝ) {x y z : ℝ} (h : x + y + z = 1) :
    let v := elemSymmV x y z
    let d := Real.sqrt (1 - 3 * v)
    let t₁ := (1 + d) / 3
    let t₂ := (1 - d) / 3
    min (a v * elemSymmW t₁ t₁ (1 - 2 * t₁) + b v)
        (a v * elemSymmW t₂ t₂ (1 - 2 * t₂) + b v) ≤
      a v * elemSymmW x y z + b v := by
  intro v d t₁ t₂
  obtain ⟨_, _, hw1, hw2⟩ := elemSymmW_mem_fiber_interval h
  rcases le_total 0 (a v) with ha | ha
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)

/-- Sharp convex-quadratic ABC fiber theorem on `simplexPlane`: for `a(v) ≥ 0`, the quadratic
`a(v) * w^2 + b(v) * w + c(v)` is bounded above on each `(u = 1, v)` fiber by its values at the
two equal-variable endpoints. -/
theorem abc_convex_quad_fiber_le (a b c : ℝ → ℝ) {x y z : ℝ} (h : x + y + z = 1)
    (ha : 0 ≤ a (elemSymmV x y z)) :
    let v := elemSymmV x y z
    let d := Real.sqrt (1 - 3 * v)
    let t₁ := (1 + d) / 3
    let t₂ := (1 - d) / 3
    a v * elemSymmW x y z ^ 2 + b v * elemSymmW x y z + c v ≤
      max (a v * elemSymmW t₁ t₁ (1 - 2 * t₁) ^ 2 + b v * elemSymmW t₁ t₁ (1 - 2 * t₁) + c v)
          (a v * elemSymmW t₂ t₂ (1 - 2 * t₂) ^ 2 + b v * elemSymmW t₂ t₂ (1 - 2 * t₂) + c v) := by
  intro v d t₁ t₂
  obtain ⟨_, _, hw1, hw2⟩ := elemSymmW_mem_fiber_interval h
  set w := elemSymmW x y z
  set w₁ := elemSymmW t₁ t₁ (1 - 2 * t₁)
  set w₂ := elemSymmW t₂ t₂ (1 - 2 * t₂)
  rcases eq_or_lt_of_le (hw1.trans hw2) with heq | hlt
  · have hww1 : w = w₁ := le_antisymm (heq ▸ hw2) hw1
    rw [hww1]
    exact le_max_left _ _
  · have hne : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hfactor : (a v * w ^ 2 + b v * w + c v) -
        ((w₂ - w) * (a v * w₁ ^ 2 + b v * w₁ + c v) +
          (w - w₁) * (a v * w₂ ^ 2 + b v * w₂ + c v)) / (w₂ - w₁) =
        -a v * (w - w₁) * (w₂ - w) := by
      field_simp [hne]
      ring
    have hquad_nonpos : -a v * (w - w₁) * (w₂ - w) ≤ 0 := by
      have h1 : 0 ≤ a v * (w - w₁) := mul_nonneg ha (sub_nonneg.2 hw1)
      have h2 : 0 ≤ w₂ - w := sub_nonneg.2 hw2
      nlinarith
    have hconv : ((w₂ - w) * (a v * w₁ ^ 2 + b v * w₁ + c v) +
        (w - w₁) * (a v * w₂ ^ 2 + b v * w₂ + c v)) / (w₂ - w₁) ≤
        max (a v * w₁ ^ 2 + b v * w₁ + c v) (a v * w₂ ^ 2 + b v * w₂ + c v) := by
      rw [div_le_iff₀ (sub_pos.mpr hlt)]
      set M := max (a v * w₁ ^ 2 + b v * w₁ + c v) (a v * w₂ ^ 2 + b v * w₂ + c v)
      have hm1 : a v * w₁ ^ 2 + b v * w₁ + c v ≤ M := le_max_left _ _
      have hm2 : a v * w₂ ^ 2 + b v * w₂ + c v ≤ M := le_max_right _ _
      nlinarith [sub_nonneg.2 hw1, sub_nonneg.2 hw2]
    linarith

/-- Sharp concave-quadratic ABC fiber theorem on `simplexPlane`: for `a(v) < 0`, the quadratic
`a(v) * w^2 + b(v) * w + c(v)` is bounded above on each `(u = 1, v)` fiber by the vertex value
`c(v) - b(v)^2 / (4 a(v))` when the vertex `-b(v) / (2 a(v))` lies in `[w₁, w₂]`, and by the
maximum of its two equal-variable endpoint values otherwise. -/
theorem abc_concave_quad_fiber_le (a b c : ℝ → ℝ) {x y z : ℝ} (h : x + y + z = 1)
    (ha : a (elemSymmV x y z) < 0) :
    let v := elemSymmV x y z
    let d := Real.sqrt (1 - 3 * v)
    let t₁ := (1 + d) / 3
    let t₂ := (1 - d) / 3
    let w₁ := elemSymmW t₁ t₁ (1 - 2 * t₁)
    let w₂ := elemSymmW t₂ t₂ (1 - 2 * t₂)
    let wStar := -b v / (2 * a v)
    a v * elemSymmW x y z ^ 2 + b v * elemSymmW x y z + c v ≤
      if w₁ ≤ wStar ∧ wStar ≤ w₂ then
        c v - b v ^ 2 / (4 * a v)
      else
        max (a v * w₁ ^ 2 + b v * w₁ + c v) (a v * w₂ ^ 2 + b v * w₂ + c v) := by
  intro v d t₁ t₂ w₁ w₂ wStar
  obtain ⟨_, _, hw1, hw2⟩ := elemSymmW_mem_fiber_interval h
  set w := elemSymmW x y z
  have ha_ne : a v ≠ 0 := ha.ne
  split_ifs with hstar
  · have hsq : a v * w ^ 2 + b v * w + c v - (c v - b v ^ 2 / (4 * a v)) =
        a v * (w - wStar) ^ 2 := by
      dsimp only [wStar]
      field_simp [ha_ne]
      ring
    have hnonpos : a v * (w - wStar) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    linarith
  · have hcases : wStar < w₁ ∨ w₂ < wStar := by
      by_contra hnot
      push Not at hnot
      exact hstar hnot
    rcases hcases with hlt | hgt
    · refine le_max_of_le_left ?_
      have hdiff : (a v * w ^ 2 + b v * w + c v) - (a v * w₁ ^ 2 + b v * w₁ + c v) =
          a v * (w - w₁) * ((w - wStar) + (w₁ - wStar)) := by
        dsimp only [wStar]
        field_simp [ha_ne]
        ring
      have h1 : 0 ≤ (w - w₁) * ((w - wStar) + (w₁ - wStar)) :=
        mul_nonneg (sub_nonneg.2 hw1) (by linarith)
      have hnonpos : a v * (w - w₁) * ((w - wStar) + (w₁ - wStar)) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg ha.le h1
      linarith
    · refine le_max_of_le_right ?_
      have hdiff : (a v * w ^ 2 + b v * w + c v) - (a v * w₂ ^ 2 + b v * w₂ + c v) =
          a v * (w₂ - w) * ((wStar - w) + (wStar - w₂)) := by
        dsimp only [wStar]
        field_simp [ha_ne]
        ring
      have h1 : 0 ≤ (w₂ - w) * ((wStar - w) + (wStar - w₂)) :=
        mul_nonneg (sub_nonneg.2 hw2) (by linarith)
      have hnonpos : a v * (w₂ - w) * ((wStar - w) + (wStar - w₂)) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg ha.le h1
      linarith

/-- Counterexample to the unconditioned quadratic ABC statement (Section 3 / Lemma
`\label{ABC2}`, which existed only in `arXiv:2601.00916v1` and was removed before the checked-in
`v4` source `main.tex`): on the fiber `S ∩ { x y + x z + y z = 0 }`,
the symmetric polynomial `f(x, y, z) = -(x y z + 2 / 27)^2` attains its maximum value `0`
exclusively at points where `(x - y)(y - z)(z - x) ≠ 0`, whereas every equal-variable point on
this fiber satisfies `f(x, y, z) = -4 / 729 < 0`. -/
theorem not_abc_concave_endpoint_only :
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ -(elemSymmW p.1 p.2.1 p.2.2 + 2 / 27) ^ 2
    (∀ x y z : ℝ, (x, y, z) ∈ simplexPlane → elemSymmV x y z = 0 →
      (x - y) * (y - z) * (z - x) = 0 → f (x, y, z) = -4 / 729) ∧
    (∃ x y z : ℝ, (x, y, z) ∈ simplexPlane ∧ elemSymmV x y z = 0 ∧
      (x - y) * (y - z) * (z - x) ≠ 0 ∧ f (x, y, z) = 0) := by
  intro f
  constructor
  · intro x y z hplane hv hdeg
    have hdisc := cubic_discriminant_eq_on_simplex hplane
    dsimp only at hdisc
    rw [hv] at hdisc
    have hzero : ((x - y) * (y - z) * (z - x)) ^ 2 = 0 := by
      have : (x - y) * (y - z) * (z - x) = 0 := hdeg
      rw [this, sq, mul_zero]
    have hprod_sq : ((x - y) * (y - z) * (z - x)) ^ 2 =
        (x - y) ^ 2 * (y - z) ^ 2 * (z - x) ^ 2 := by ring
    rw [hprod_sq, hdisc] at hzero
    have hw_cases : elemSymmW x y z = 0 ∨ elemSymmW x y z = -4 / 27 := by
      have hfac : elemSymmW x y z * (27 * elemSymmW x y z + 4) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hw0 | hw4
      · exact Or.inl hw0
      · exact Or.inr (by linarith)
    rcases hw_cases with hw0 | hw4
    · dsimp only [f]; rw [hw0]; norm_num
    · dsimp only [f]; rw [hw4]; norm_num
  · refine ⟨(1 - Real.sqrt 3) / 3, (1 + Real.sqrt 3) / 3, 1 / 3, ?_, ?_, ?_, ?_⟩
    · simp only [mem_simplexPlane_iff]; ring
    · dsimp only [elemSymmV]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne1 : (1 - Real.sqrt 3) / 3 - (1 + Real.sqrt 3) / 3 ≠ 0 := by
        intro heq
        have : Real.sqrt 3 = 0 := by linarith
        nlinarith
      have hne2 : (1 + Real.sqrt 3) / 3 - 1 / 3 ≠ 0 := by
        intro heq
        have : Real.sqrt 3 = 0 := by linarith
        nlinarith
      have hne3 : 1 / 3 - (1 - Real.sqrt 3) / 3 ≠ 0 := by
        intro heq
        have : Real.sqrt 3 = 0 := by linarith
        nlinarith
      exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3
    · dsimp only [f, elemSymmW]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hw : (1 - Real.sqrt 3) / 3 * ((1 + Real.sqrt 3) / 3) * (1 / 3) = -2 / 27 := by
        nlinarith
      rw [hw]; norm_num

/-! ### Global maximum on `S` for coercive continuous functions -/

/-- `arXiv:2601.00916v1` Section 3.1 Lemma `\label{typicalfactinanalysis}` (removed before `v4`):
every continuous function `f : ℝ^3 → ℝ` tending to `-∞` as the Euclidean norm tends to `+∞`
attains a global maximum on `simplexPlane`. -/
theorem exists_isMaxOn_simplexPlane_of_tendsto_cobounded {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Continuous f)
    (hcoercive : Filter.Tendsto f
      (Filter.comap (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))
        Filter.atTop) Filter.atBot) :
    ∃ p₀ ∈ simplexPlane, IsMaxOn f simplexPlane p₀ := by
  let pBase : ℝ × ℝ × ℝ := (1, 0, 0)
  have hpBase : pBase ∈ simplexPlane := by simp [simplexPlane, pBase]
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_comap.mp (Filter.tendsto_atBot.mp hcoercive (f pBase - 1)))
  let R' : ℝ := max R 1
  have hR'_ge_R : R ≤ R' := le_max_left R 1
  have hR'_ge_one : 1 ≤ R' := le_max_right R 1
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-R') R' ×ˢ (Set.Icc (-R') R' ×ˢ Set.Icc (-R') R')
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hplane_closed : IsClosed simplexPlane :=
    isClosed_eq (by fun_prop) continuous_const
  let K : Set (ℝ × ℝ × ℝ) := simplexPlane ∩ box
  have hK_compact : IsCompact K := hbox_compact.inter_left hplane_closed
  have hpBase_K : pBase ∈ K := by
    refine ⟨hpBase, ?_⟩
    simp only [box, pBase, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨by linarith, hR'_ge_one⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, hp₀_K, hp₀_max⟩ :=
    hK_compact.exists_isMaxOn ⟨pBase, hpBase_K⟩ hf.continuousOn
  refine ⟨p₀, hp₀_K.1, fun p hp ↦ ?_⟩
  by_cases hp_box : p ∈ box
  · exact hp₀_max ⟨hp, hp_box⟩
  · have hmax_gt : R' < max |p.1| (max |p.2.1| |p.2.2|) := by
      by_contra hle
      push Not at hle
      have h1 : |p.1| ≤ R' := (le_max_left _ _).trans hle
      have h2 : |p.2.1| ≤ R' := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
      have h3 : |p.2.2| ≤ R' := ((le_max_right _ _).trans (le_max_right _ _)).trans hle
      apply hp_box
      simp only [box, Set.mem_prod, Set.mem_Icc]
      exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    have hmax_le_norm : max |p.1| (max |p.2.1| |p.2.2|) ≤
        Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
      refine max_le ?_ (max_le ?_ ?_)
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2])
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
    have hnorm_ge : R ≤ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
      hR'_ge_R.trans (hmax_gt.le.trans hmax_le_norm)
    have hle_base : f p ≤ f pBase - 1 := hR _ hnorm_ge p rfl
    have hbase_le : f pBase ≤ f p₀ := hp₀_max hpBase_K
    change f p ≤ f p₀
    linarith

/-- Non-vacuity witness for `exists_isMaxOn_simplexPlane_of_tendsto_cobounded`:
the negative squared Euclidean norm is continuous and tends to `-∞` as the Euclidean norm
tends to `+∞`. -/
theorem exists_coercive_continuous_on_simplexPlane :
    ∃ f : ℝ × ℝ × ℝ → ℝ, Continuous f ∧
      Filter.Tendsto f
        (Filter.comap (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))
          Filter.atTop) Filter.atBot := by
  refine ⟨fun p ↦ -(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2), by fun_prop, ?_⟩
  rw [Filter.tendsto_atBot]
  intro b
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨max 0 (Real.sqrt (-b)), fun r hr p hp ↦ ?_⟩
  have hnonneg : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
  have hsq : r ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by rw [← hp, Real.sq_sqrt hnonneg]
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
  have hrb : Real.sqrt (-b) ≤ r := (le_max_right _ _).trans hr
  have hsq_ge : -b ≤ r ^ 2 := by
    by_cases hb : 0 ≤ -b
    · calc -b = Real.sqrt (-b) ^ 2 := (Real.sq_sqrt hb).symm
        _ ≤ r ^ 2 := by nlinarith [Real.sqrt_nonneg (-b)]
    · nlinarith [sq_nonneg r]
  linarith

/-! ### The twelve symmetric polynomials `P_1, ..., P_{12}` on `S` -/

/-- Polynomial `P_1` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP1 (x y z : ℝ) : ℝ :=
  -27 * elemSymmW x y z ^ 2 - 71 * elemSymmW x y z -
    27 * elemSymmV x y z ^ 2 + 179 * elemSymmV x y z - 54

theorem polyP1_def (x y z : ℝ) :
    polyP1 x y z = -27 * elemSymmW x y z ^ 2 - 71 * elemSymmW x y z -
      27 * elemSymmV x y z ^ 2 + 179 * elemSymmV x y z - 54 := rfl

/-- Polynomial `P_2` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP2 (x y z : ℝ) : ℝ :=
  -243 * elemSymmW x y z ^ 2 + 486 * elemSymmW x y z -
    243 * elemSymmV x y z ^ 2 + 736 * elemSymmV x y z - 236

theorem polyP2_def (x y z : ℝ) :
    polyP2 x y z = -243 * elemSymmW x y z ^ 2 + 486 * elemSymmW x y z -
      243 * elemSymmV x y z ^ 2 + 736 * elemSymmV x y z - 236 := rfl

/-- Polynomial `P_3` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP3 (x y z : ℝ) : ℝ :=
  -21 * elemSymmW x y z - 2 * elemSymmV x y z ^ 2 + 33 * elemSymmV x y z - 10

theorem polyP3_def (x y z : ℝ) :
    polyP3 x y z = -21 * elemSymmW x y z - 2 * elemSymmV x y z ^ 2 +
      33 * elemSymmV x y z - 10 := rfl

/-- Polynomial `P_4` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP4 (x y z : ℝ) : ℝ :=
  18 * elemSymmW x y z - 9 * elemSymmV x y z ^ 2 + 61 * elemSymmV x y z - 20

theorem polyP4_def (x y z : ℝ) :
    polyP4 x y z = 18 * elemSymmW x y z - 9 * elemSymmV x y z ^ 2 +
      61 * elemSymmV x y z - 20 := rfl

/-- Polynomial `P_5` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP5 (x y z : ℝ) : ℝ :=
  -27 * elemSymmW x y z ^ 2 + 154 * elemSymmW x y z -
    27 * elemSymmV x y z ^ 2 + 4 * elemSymmV x y z - 4

theorem polyP5_def (x y z : ℝ) :
    polyP5 x y z = -27 * elemSymmW x y z ^ 2 + 154 * elemSymmW x y z -
      27 * elemSymmV x y z ^ 2 + 4 * elemSymmV x y z - 4 := rfl

/-- Polynomial `P_6` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP6 (x y z : ℝ) : ℝ :=
  -81 * elemSymmW x y z ^ 2 + 12 * elemSymmW x y z -
    81 * elemSymmV x y z ^ 2 + 212 * elemSymmV x y z - 62

theorem polyP6_def (x y z : ℝ) :
    polyP6 x y z = -81 * elemSymmW x y z ^ 2 + 12 * elemSymmW x y z -
      81 * elemSymmV x y z ^ 2 + 212 * elemSymmV x y z - 62 := rfl

/-- Polynomial `P_7` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP7 (x y z : ℝ) : ℝ :=
  -216 * elemSymmW x y z ^ 2 + 216 * elemSymmW x y z * elemSymmV x y z -
    559 * elemSymmW x y z - 216 * elemSymmV x y z ^ 2 + 775 * elemSymmV x y z - 216

theorem polyP7_def (x y z : ℝ) :
    polyP7 x y z = -216 * elemSymmW x y z ^ 2 + 216 * elemSymmW x y z * elemSymmV x y z -
      559 * elemSymmW x y z - 216 * elemSymmV x y z ^ 2 + 775 * elemSymmV x y z - 216 := rfl

/-- Polynomial `P_8` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP8 (x y z : ℝ) : ℝ :=
  -972 * elemSymmW x y z ^ 2 + 972 * elemSymmW x y z * elemSymmV x y z -
    972 * elemSymmW x y z - 972 * elemSymmV x y z ^ 2 + 2287 * elemSymmV x y z - 629

theorem polyP8_def (x y z : ℝ) :
    polyP8 x y z = -972 * elemSymmW x y z ^ 2 + 972 * elemSymmW x y z * elemSymmV x y z -
      972 * elemSymmW x y z - 972 * elemSymmV x y z ^ 2 + 2287 * elemSymmV x y z - 629 := rfl

/-- Polynomial `P_9` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP9 (x y z : ℝ) : ℝ :=
  -57 * elemSymmW x y z - 8 * elemSymmV x y z ^ 2 + 81 * elemSymmV x y z - 24

theorem polyP9_def (x y z : ℝ) :
    polyP9 x y z = -57 * elemSymmW x y z - 8 * elemSymmV x y z ^ 2 +
      81 * elemSymmV x y z - 24 := rfl

/-- Polynomial `P_{10}` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP10 (x y z : ℝ) : ℝ :=
  -36 * elemSymmW x y z - 36 * elemSymmV x y z ^ 2 + 193 * elemSymmV x y z - 59

theorem polyP10_def (x y z : ℝ) :
    polyP10 x y z = -36 * elemSymmW x y z - 36 * elemSymmV x y z ^ 2 +
      193 * elemSymmV x y z - 59 := rfl

/-- Polynomial `P_{11}` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP11 (x y z : ℝ) : ℝ :=
  -108 * elemSymmW x y z ^ 2 + 108 * elemSymmW x y z * elemSymmV x y z -
    59 * elemSymmW x y z - 108 * elemSymmV x y z ^ 2 + 216 * elemSymmV x y z - 59

theorem polyP11_def (x y z : ℝ) :
    polyP11 x y z = -108 * elemSymmW x y z ^ 2 + 108 * elemSymmW x y z * elemSymmV x y z -
      59 * elemSymmW x y z - 108 * elemSymmV x y z ^ 2 + 216 * elemSymmV x y z - 59 := rfl

/-- Polynomial `P_{12}` from `v1` Lemma `\label{basicingredients}` (removed in `v4`). -/
@[expose] def polyP12 (x y z : ℝ) : ℝ :=
  -162 * elemSymmW x y z ^ 2 + 162 * elemSymmW x y z * elemSymmV x y z -
    309 * elemSymmW x y z - 162 * elemSymmV x y z ^ 2 + 275 * elemSymmV x y z - 64

theorem polyP12_def (x y z : ℝ) :
    polyP12 x y z = -162 * elemSymmW x y z ^ 2 + 162 * elemSymmW x y z * elemSymmV x y z -
      309 * elemSymmW x y z - 162 * elemSymmV x y z ^ 2 + 275 * elemSymmV x y z - 64 := rfl

/-- Helper: when `P t t (1 - 2 * t) = -(3 * t - 1)^2 * Q t` with `0 < Q t` for all `t`,
any point `(x, y, z)` on `x + y + z = 1` with `P x y z ≤ max (P t₁) (P t₂)` satisfies
`P x y z ≤ 0` and `(P x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3)`. -/
private lemma nonpos_and_eq_iff_of_endpoint_bound {P : ℝ → ℝ → ℝ → ℝ} (Q : ℝ → ℝ)
    (hdiag : ∀ t : ℝ, P t t (1 - 2 * t) = -(3 * t - 1) ^ 2 * Q t)
    (hQ_pos : ∀ t : ℝ, 0 < Q t)
    (hP_third : P (1 / 3) (1 / 3) (1 / 3) = 0)
    {x y z : ℝ} (h : x + y + z = 1)
    (hub : let d := Real.sqrt (1 - 3 * elemSymmV x y z)
      P x y z ≤ max (P ((1 + d) / 3) ((1 + d) / 3) (1 - 2 * ((1 + d) / 3)))
                    (P ((1 - d) / 3) ((1 - d) / 3) (1 - 2 * ((1 - d) / 3)))) :
    P x y z ≤ 0 ∧ (P x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  have hdiag_nonpos : ∀ t : ℝ, P t t (1 - 2 * t) ≤ 0 := by
    intro t; rw [hdiag t]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (hQ_pos t).le
  have hdiag_eq_zero : ∀ t : ℝ, P t t (1 - 2 * t) = 0 ↔ t = 1 / 3 := by
    intro t
    rw [hdiag t, mul_eq_zero, neg_eq_zero, sq_eq_zero_iff]
    constructor
    · rintro (ht | hQ)
      · linarith
      · exact absurd hQ (hQ_pos t).ne'
    · rintro rfl; left; norm_num
  dsimp only at hub
  set d := Real.sqrt (1 - 3 * elemSymmV x y z)
  set t₁ := (1 + d) / 3
  set t₂ := (1 - d) / 3
  have hle0 : P x y z ≤ 0 := hub.trans (max_le (hdiag_nonpos t₁) (hdiag_nonpos t₂))
  refine ⟨hle0, ?_⟩
  constructor
  · intro heq0
    have hmax_nonneg : 0 ≤ max (P t₁ t₁ (1 - 2 * t₁)) (P t₂ t₂ (1 - 2 * t₂)) := by linarith
    rcases le_max_iff.mp hmax_nonneg with h1 | h2
    · have ht1 : t₁ = 1 / 3 := (hdiag_eq_zero t₁).mp (le_antisymm (hdiag_nonpos t₁) h1)
      have hd0 : d = 0 := by dsimp only [t₁] at ht1; linarith
      have hv_le : elemSymmV x y z ≤ 1 / 3 := elemSymmV_le_third_on_simplex h
      have hd_sq : d ^ 2 = 1 - 3 * elemSymmV x y z := Real.sq_sqrt (by linarith)
      have hv_eq : elemSymmV x y z = 1 / 3 := by nlinarith
      exact (elemSymmV_eq_third_iff_on_simplex h).mp hv_eq
    · have ht2 : t₂ = 1 / 3 := (hdiag_eq_zero t₂).mp (le_antisymm (hdiag_nonpos t₂) h2)
      have hd0 : d = 0 := by dsimp only [t₂] at ht2; linarith
      have hv_le : elemSymmV x y z ≤ 1 / 3 := elemSymmV_le_third_on_simplex h
      have hd_sq : d ^ 2 = 1 - 3 * elemSymmV x y z := Real.sq_sqrt (by linarith)
      have hv_eq : elemSymmV x y z = 1 / 3 := by nlinarith
      exact (elemSymmV_eq_third_iff_on_simplex h).mp hv_eq
  · rintro ⟨rfl, rfl, rfl⟩; exact hP_third

/-- Master helper for linear-in-`w` symmetric polynomials `P(x, y, z) = a(v) * w + b(v)`. -/
private lemma nonpos_and_eq_iff_of_linear_abc {P : ℝ → ℝ → ℝ → ℝ} (Q : ℝ → ℝ) (a b : ℝ → ℝ)
    (hP : ∀ p q r, P p q r = a (elemSymmV p q r) * elemSymmW p q r + b (elemSymmV p q r))
    (hdiag : ∀ t : ℝ, P t t (1 - 2 * t) = -(3 * t - 1) ^ 2 * Q t)
    (hQ_pos : ∀ t : ℝ, 0 < Q t)
    (hP_third : P (1 / 3) (1 / 3) (1 / 3) = 0)
    {x y z : ℝ} (h : x + y + z = 1) :
    P x y z ≤ 0 ∧ (P x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_endpoint_bound Q hdiag hQ_pos hP_third h ?_
  obtain ⟨hv1, hv2, _, _⟩ := elemSymmW_mem_fiber_interval h
  simp only [hP]
  rw [hv1, hv2]
  exact abc_linear_fiber_le a b h

/-- Master helper for concave-quadratic-in-`w` symmetric polynomials
`P(x, y, z) = -27 * c * w^2 + a(v) * w + b(v)` (`0 < c`): when `v ≤ v₀`, the unconstrained
vertex value `b(v) + a(v)^2 / (108 * c)` is strictly negative; when `v₀ ≤ v ≤ 1/3`, the vertex
`a(v) / (54 * c)` lies outside the open fiber interval `(w₁, w₂)`, so `P` is bounded above by its
equal-variable endpoints. -/
private lemma nonpos_and_eq_iff_of_concave_quad {P : ℝ → ℝ → ℝ → ℝ} (Q : ℝ → ℝ)
    (c v₀ : ℝ) (a b : ℝ → ℝ)
    (hP : ∀ p q r, P p q r = -27 * c * elemSymmW p q r ^ 2 +
      a (elemSymmV p q r) * elemSymmW p q r + b (elemSymmV p q r))
    (hc : 0 < c)
    (hdiag : ∀ t : ℝ, P t t (1 - 2 * t) = -(3 * t - 1) ^ 2 * Q t)
    (hQ_pos : ∀ t : ℝ, 0 < Q t)
    (hP_third : P (1 / 3) (1 / 3) (1 / 3) = 0)
    (hleft_v : ∀ v : ℝ, v ≤ v₀ → b v + a v ^ 2 / (108 * c) < 0)
    (hright_v : ∀ v d : ℝ, v₀ ≤ v → v ≤ 1 / 3 → 0 ≤ d → d ^ 2 = 1 - 3 * v →
      a v ≤ 2 * c * (9 * v - 2 - 2 * d ^ 3) ∨ 2 * c * (9 * v - 2 + 2 * d ^ 3) ≤ a v)
    {x y z : ℝ} (h : x + y + z = 1) :
    P x y z ≤ 0 ∧ (P x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  set v := elemSymmV x y z
  set d := Real.sqrt (1 - 3 * v)
  set t₁ := (1 + d) / 3
  set t₂ := (1 - d) / 3
  set w₁ := elemSymmW t₁ t₁ (1 - 2 * t₁)
  set w₂ := elemSymmW t₂ t₂ (1 - 2 * t₂)
  obtain ⟨hv1, hv2, _, _⟩ := elemSymmW_mem_fiber_interval h
  have hv_le : v ≤ 1 / 3 := elemSymmV_le_third_on_simplex h
  have hquad := abc_concave_quad_fiber_le (fun _ ↦ -27 * c) a b h (by linarith)
  dsimp only at hquad
  have hp1_eq : P t₁ t₁ (1 - 2 * t₁) = -27 * c * w₁ ^ 2 + a v * w₁ + b v := by rw [hP, hv1]
  have hp2_eq : P t₂ t₂ (1 - 2 * t₂) = -27 * c * w₂ ^ 2 + a v * w₂ + b v := by rw [hP, hv2]
  split_ifs at hquad with hstar
  · rcases le_or_gt v v₀ with hv_lo | hv_hi
    · have hvert_eq : b v - a v ^ 2 / (4 * (-27 * c)) = b v + a v ^ 2 / (108 * c) := by ring
      have hP_neg : P x y z < 0 := by
        rw [hP]
        have := hleft_v v hv_lo
        linarith
      refine ⟨hP_neg.le, ⟨fun heq ↦ absurd heq hP_neg.ne, ?_⟩⟩
      rintro ⟨rfl, rfl, rfl⟩
      exact hP_third
    · refine nonpos_and_eq_iff_of_endpoint_bound Q hdiag hQ_pos hP_third h ?_
      dsimp only
      have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = 1 - 3 * v := Real.sq_sqrt (by linarith)
      have hw1_val : w₁ = (9 * v - 2 - 2 * d ^ 3) / 27 := by
        have hid : elemSymmW t₁ t₁ (1 - 2 * t₁) = (1 - 3 * d ^ 2 - 2 * d ^ 3) / 27 := by
          dsimp only [elemSymmW, t₁]; ring
        change elemSymmW t₁ t₁ (1 - 2 * t₁) = _
        rw [hid, hd_sq]; ring
      have hw2_val : w₂ = (9 * v - 2 + 2 * d ^ 3) / 27 := by
        have hid : elemSymmW t₂ t₂ (1 - 2 * t₂) = (1 - 3 * d ^ 2 + 2 * d ^ 3) / 27 := by
          dsimp only [elemSymmW, t₂]; ring
        change elemSymmW t₂ t₂ (1 - 2 * t₂) = _
        rw [hid, hd_sq]; ring
      have hc_ne : c ≠ 0 := hc.ne'
      have hwstar_eq : -a v / (2 * (-27 * c)) = a v / (54 * c) := by field_simp [hc_ne]; ring
      rcases hright_v v d hv_hi.le hv_le hd_nonneg hd_sq with ha_le | ha_ge
      · have hle_w1 : a v / (54 * c) ≤ w₁ := by
          rw [div_le_iff₀ (by linarith), hw1_val]; linarith
        have heq_w1 : a v / (54 * c) = w₁ := le_antisymm hle_w1 (hwstar_eq ▸ hstar.1)
        have ha_eq : a v = 54 * c * w₁ := by
          have hmul := congrArg (· * (54 * c)) heq_w1
          field_simp [hc_ne] at hmul ⊢
          linarith
        refine le_max_of_le_left ?_
        rw [hP, hp1_eq]
        have hval : b v - a v ^ 2 / (4 * (-27 * c)) = -27 * c * w₁ ^ 2 + a v * w₁ + b v := by
          rw [ha_eq]; field_simp [hc_ne]; ring
        linarith
      · have hge_w2 : w₂ ≤ a v / (54 * c) := by
          rw [le_div_iff₀ (by linarith), hw2_val]; linarith
        have heq_w2 : a v / (54 * c) = w₂ := le_antisymm (hwstar_eq ▸ hstar.2) hge_w2
        have ha_eq : a v = 54 * c * w₂ := by
          have hmul := congrArg (· * (54 * c)) heq_w2
          field_simp [hc_ne] at hmul ⊢
          linarith
        refine le_max_of_le_right ?_
        rw [hP, hp2_eq]
        have hval : b v - a v ^ 2 / (4 * (-27 * c)) = -27 * c * w₂ ^ 2 + a v * w₂ + b v := by
          rw [ha_eq]; field_simp [hc_ne]; ring
        linarith
  · refine nonpos_and_eq_iff_of_endpoint_bound Q hdiag hQ_pos hP_third h ?_
    dsimp only
    rw [hP, hp1_eq, hp2_eq]
    exact hquad

/-- Cubic discriminant upper bound `d^3 ≤ 2 * (1 - 3 * v)` when `d^2 = 1 - 3 * v` and `-1 ≤ v`. -/
private lemma cubic_disc_bound_neg_one {v d : ℝ} (hv : -1 ≤ v) (hd0 : 0 ≤ d)
    (hdsq : d ^ 2 = 1 - 3 * v) : d ^ 3 ≤ 2 * (1 - 3 * v) := by
  have hd2 : d ≤ 2 := by nlinarith
  nlinarith [sq_nonneg d]

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_1`. -/
theorem polyP1_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP1 x y z ≤ 0 ∧ (polyP1 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 12 * t ^ 4 - 4 * t ^ 3 + 26 * t ^ 2 - 34 * t + 54)
    1 0 (fun _ ↦ -71) (fun v ↦ -27 * v ^ 2 + 179 * v - 54)
    (fun _ _ _ ↦ by simp only [polyP1]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP1, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - t / 6), sq_nonneg (t - 51 / 77)])
    (by simp only [polyP1, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg v])
    (fun v d hv0 hv1 hd0 hdsq ↦ by
      left
      have hd1 : d ≤ 1 := by nlinarith
      have hd3 : d ^ 3 ≤ 1 - 3 * v := by nlinarith [sq_nonneg d]
      nlinarith) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_2`. -/
theorem polyP2_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP2 x y z ≤ 0 ∧ (polyP2 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 108 * t ^ 4 - 36 * t ^ 3 + 234 * t ^ 2 - 56 * t + 236)
    9 (-1) (fun _ ↦ 486) (fun v ↦ -243 * v ^ 2 + 736 * v - 236)
    (fun _ _ _ ↦ by simp only [polyP2]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP2, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - t / 6), sq_nonneg (t - 4 / 33)])
    (by simp only [polyP2, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 1)])
    (fun v d hv0 hv1 hd0 hdsq ↦ Or.inr (by
      have hd3 := cubic_disc_bound_neg_one (by nlinarith [sq_nonneg (v + 1)]) hd0 hdsq
      nlinarith)) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_3`. -/
theorem polyP3_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP3 x y z ≤ 0 ∧ (polyP3 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) :=
  nonpos_and_eq_iff_of_linear_abc (fun t ↦ 2 * t ^ 2 - 6 * t + 10)
    (fun _ ↦ -21) (fun v ↦ -2 * v ^ 2 + 33 * v - 10)
    (fun _ _ _ ↦ by simp only [polyP3]; ring)
    (fun t ↦ by simp only [polyP3, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t - 3 / 2)])
    (by simp only [polyP3, elemSymmV, elemSymmW]; norm_num) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_4`. -/
theorem polyP4_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP4 x y z ≤ 0 ∧ (polyP4 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) :=
  nonpos_and_eq_iff_of_linear_abc (fun t ↦ 9 * t ^ 2 - 2 * t + 20)
    (fun _ ↦ 18) (fun v ↦ -9 * v ^ 2 + 61 * v - 20)
    (fun _ _ _ ↦ by simp only [polyP4]; ring)
    (fun t ↦ by simp only [polyP4, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t - 1 / 9)])
    (by simp only [polyP4, elemSymmV, elemSymmW]; norm_num) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_5`. -/
theorem polyP5_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP5 x y z ≤ 0 ∧ (polyP5 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 12 * t ^ 4 - 4 * t ^ 3 + 26 * t ^ 2 + 16 * t + 4)
    1 (-3) (fun _ ↦ 154) (fun v ↦ -27 * v ^ 2 + 4 * v - 4)
    (fun _ _ _ ↦ by simp only [polyP5]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP5, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - t / 6), sq_nonneg (t + 24 / 77)])
    (by simp only [polyP5, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 3)])
    (fun v d hv0 hv1 hd0 hdsq ↦ by
      right
      have hd_le : d ≤ 16 / 5 := by nlinarith
      have hd3 : d ^ 3 ≤ 16 / 5 * (1 - 3 * v) := by nlinarith [sq_nonneg d]
      nlinarith) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_6`. -/
theorem polyP6_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP6 x y z ≤ 0 ∧ (polyP6 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 36 * t ^ 4 - 12 * t ^ 3 + 78 * t ^ 2 - 52 * t + 62)
    3 (33 / 100) (fun _ ↦ 12) (fun v ↦ -81 * v ^ 2 + 212 * v - 62)
    (fun _ _ _ ↦ by simp only [polyP6]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP6, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - t / 6), sq_nonneg (t - 26 / 77)])
    (by simp only [polyP6, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v - 33 / 100)])
    (fun v d hv0 hv1 hd0 hdsq ↦ by
      right
      have hd_le : d ≤ 1 / 10 := by nlinarith
      have hd3 : d ^ 3 ≤ 1 / 1000 := by nlinarith [sq_nonneg d]
      nlinarith) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_7`. -/
theorem polyP7_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP7 x y z ≤ 0 ∧ (polyP7 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 96 * t ^ 4 - 176 * t ^ 3 + 280 * t ^ 2 - 254 * t + 216)
    8 (-1) (fun v ↦ 216 * v - 559) (fun v ↦ -216 * v ^ 2 + 775 * v - 216)
    (fun _ _ _ ↦ by simp only [polyP7]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP7, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - 11 / 12 * t), sq_nonneg (t - 381 / 598)])
    (by simp only [polyP7, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 1)])
    (fun v d hv0 hv1 hd0 hdsq ↦ Or.inl (by
      have hd3 := cubic_disc_bound_neg_one (by nlinarith [sq_nonneg (v + 1)]) hd0 hdsq
      nlinarith)) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_8`. -/
theorem polyP8_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP8 x y z ≤ 0 ∧ (polyP8 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 432 * t ^ 4 - 792 * t ^ 3 + 1260 * t ^ 2 - 800 * t + 629)
    36 (-1) (fun v ↦ 972 * v - 972) (fun v ↦ -972 * v ^ 2 + 2287 * v - 629)
    (fun _ _ _ ↦ by simp only [polyP8]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP8, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - 11 / 12 * t), sq_nonneg (t - 400 / 897)])
    (by simp only [polyP8, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 1)])
    (fun v d hv0 hv1 hd0 hdsq ↦ Or.inl (by
      have hd3 := cubic_disc_bound_neg_one (by nlinarith [sq_nonneg (v + 1)]) hd0 hdsq
      nlinarith)) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_9`. -/
theorem polyP9_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP9 x y z ≤ 0 ∧ (polyP9 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) :=
  nonpos_and_eq_iff_of_linear_abc (fun t ↦ 8 * t ^ 2 - 18 * t + 24)
    (fun _ ↦ -57) (fun v ↦ -8 * v ^ 2 + 81 * v - 24)
    (fun _ _ _ ↦ by simp only [polyP9]; ring)
    (fun t ↦ by simp only [polyP9, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t - 9 / 8)])
    (by simp only [polyP9, elemSymmV, elemSymmW]; norm_num) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_{10}`. -/
theorem polyP10_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP10 x y z ≤ 0 ∧ (polyP10 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) :=
  nonpos_and_eq_iff_of_linear_abc (fun t ↦ 36 * t ^ 2 - 32 * t + 59)
    (fun _ ↦ -36) (fun v ↦ -36 * v ^ 2 + 193 * v - 59)
    (fun _ _ _ ↦ by simp only [polyP10]; ring)
    (fun t ↦ by simp only [polyP10, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t - 4 / 9)])
    (by simp only [polyP10, elemSymmV, elemSymmW]; norm_num) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_{11}`. -/
theorem polyP11_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP11 x y z ≤ 0 ∧ (polyP11 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 48 * t ^ 4 - 88 * t ^ 3 + 140 * t ^ 2 - 78 * t + 59)
    4 (-1 / 4) (fun v ↦ 108 * v - 59) (fun v ↦ -108 * v ^ 2 + 216 * v - 59)
    (fun _ _ _ ↦ by simp only [polyP11]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP11, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - 11 / 12 * t), sq_nonneg (t - 9 / 23)])
    (by simp only [polyP11, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 1 / 4)])
    (fun v d hv0 hv1 hd0 hdsq ↦ by
      left
      have hd_le : d ≤ 4 / 3 := by nlinarith
      have hd3 : d ^ 3 ≤ 4 / 3 * (1 - 3 * v) := by nlinarith [sq_nonneg d]
      nlinarith) h

/-- `v1` Lemma `\label{basicingredients}` (removed in `v4`) for `P_{12}`. -/
theorem polyP12_nonpos_and_eq_iff {x y z : ℝ} (h : x + y + z = 1) :
    polyP12 x y z ≤ 0 ∧ (polyP12 x y z = 0 ↔ x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) := by
  refine nonpos_and_eq_iff_of_concave_quad
    (fun t ↦ 72 * t ^ 4 - 132 * t ^ 3 + 210 * t ^ 2 - 166 * t + 64)
    6 (-1) (fun v ↦ 162 * v - 309) (fun v ↦ -162 * v ^ 2 + 275 * v - 64)
    (fun _ _ _ ↦ by simp only [polyP12]; ring) (by norm_num)
    (fun t ↦ by simp only [polyP12, elemSymmV, elemSymmW]; ring)
    (fun t ↦ by nlinarith [sq_nonneg (t ^ 2 - 11 / 12 * t), sq_nonneg (t - 166 / 299)])
    (by simp only [polyP12, elemSymmV, elemSymmW]; norm_num)
    (fun v hv ↦ by nlinarith [sq_nonneg (v + 1)])
    (fun v d hv0 hv1 hd0 hdsq ↦ Or.inl (by
      have hd3 := cubic_disc_bound_neg_one (by nlinarith [sq_nonneg (v + 1)]) hd0 hdsq
      nlinarith)) h

end Papers.arxiv_2601_00916
