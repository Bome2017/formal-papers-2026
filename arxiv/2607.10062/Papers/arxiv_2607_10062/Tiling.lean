module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Image

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Rectangular Tilings and Spacing Lemma

This module formalizes the planar rectangular tiling family and spacing lemma from
"Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.1):

* **Planar coordinates and rotations**: `mkR2`, `rotCCW`, `rotCW`, and their coordinate,
  inverse, linearity, and isometry laws (`rotCCW_rotCW`, `rotCW_rotCCW`, `rotCW_zero`,
  `dist_rotCW`, `dist_rotCCW`, `rotCW_sub`).
* **Rectangular tiles and transformed tilings**: aspect ratio `delta`, axis-aligned base tiles
  `baseTile`, `(0, δ / 2)`-shifted tiles `shiftedBaseTile`, and rotated/scaled tiles `tile` and
  `shiftedTile` with membership characterizations `mem_tile_iff` and `mem_shiftedTile_iff`.
* **Discrete directions and exponential scales**: `phiStep`, `numAngles`, `angleSet`, `scaleBase`,
  and `scaleFactor` with basic algebraic laws (`scaleFactor_pos`, `scaleFactor_add`,
  `scaleFactor_sub`, `scaleFactor_zpow`).
* **Spacing lemma and literal-statement counterexample**: `spacing_lemma` proves that for any
  `ε ∈ (0, 1)`, integer separation constant `1 ≤ μ ≤ 14`, and distinct points `a ≠ b` in the
  plane, there exist a discrete angle `θ ∈ angleSet ε μ`, scale `scaleFactor μ p`, indices
  `i, j : ℤ`, and column offset `s ∈ {μ, μ + 1}` placing `a` and `b` in horizontally
  `s`-separated tiles of either the unshifted tiling or the `(0, δ / 2)`-shifted tiling.
  `literal_spacing_counterexample` proves that the literal fixed-offset form (`i + μ + 1 = i + 10`)
  fails for `ε = 7 / 100`, `μ = 9`, `a = mkR2 (1 / 10000) 0`, and `b = mkR2 (902 / 100) 0`.

## Main declarations

* `Papers.arxiv_2607_10062.mkR2`
* `Papers.arxiv_2607_10062.delta`
* `Papers.arxiv_2607_10062.rotCCW`, `Papers.arxiv_2607_10062.rotCW`
* `Papers.arxiv_2607_10062.baseTile`, `Papers.arxiv_2607_10062.shiftedBaseTile`
* `Papers.arxiv_2607_10062.tile`, `Papers.arxiv_2607_10062.shiftedTile`
* `Papers.arxiv_2607_10062.phiStep`, `Papers.arxiv_2607_10062.numAngles`,
  `Papers.arxiv_2607_10062.angleSet`
* `Papers.arxiv_2607_10062.scaleBase`, `Papers.arxiv_2607_10062.scaleFactor`
* `Papers.arxiv_2607_10062.spacing_lemma`
* `Papers.arxiv_2607_10062.literal_spacing_counterexample`

## Source correspondence

* Section 2.1 (`subsec:tiling`):
  - Definition `def:tiling`: `baseTile`, `shiftedBaseTile`, `tile`, `shiftedTile`, `phiStep`,
    `numAngles`, `angleSet`, `scaleBase`, `scaleFactor`.
  - Lemma `lemma:spacing`: `spacing_lemma` (repaired statement) and
    `literal_spacing_counterexample` (counterexample to the literal formulation).

## Formalization notes

One statement discrepancy in the source presentation of Section 2.1 (`lemma:spacing`) is
captured here: in `v2` (`arxiv-main.tex:244`), the shifted tiling translates `T(i, j)` vertically
by half the tile height `(0, δ / 2)` (`shiftedBaseTile`, `shiftedTile`), matching the spacing
proof, whereas `lemma:spacing` still states a fixed horizontal column offset `i + μ + 1`. When
`a` lies near the left boundary of tile `(i, j)` and `μ λ ≤ x(b) - x(a) < (μ + 1) λ`, the point
`b` can lie in column `i + μ` rather than `i + μ + 1`. `literal_spacing_counterexample` exhibits
concrete distinct points `a, b` for `ε = 7 / 100` and `μ = 9` for which no rotation angle `θ`,
integer scale `p`, or tile indices `i, j` satisfy the literal statement with fixed column offset
`i + 10` in either `tile` or `shiftedTile`.
-/

public section

namespace Papers.arxiv_2607_10062

/-! ### Planar coordinates and rotations -/

/-- Construct a point in the Euclidean plane from Cartesian coordinates `(x, y)`. -/
noncomputable def mkR2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then x else y)

@[simp]
theorem mkR2_apply_zero (x y : ℝ) : mkR2 x y 0 = x := by simp [mkR2]

@[simp]
theorem mkR2_apply_one (x y : ℝ) : mkR2 x y 1 = y := by simp [mkR2]

@[simp]
theorem mkR2_eta (p : EuclideanSpace ℝ (Fin 2)) : mkR2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

/-- Extensionality for points in `EuclideanSpace ℝ (Fin 2)` via their two coordinates. -/
theorem ext_R2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]; simp

private theorem abs_coord_zero_le_norm (p : EuclideanSpace ℝ (Fin 2)) : |p 0| ≤ ‖p‖ := by
  have h : p 0 ^ 2 ≤ ‖p‖ ^ 2 := by rw [norm_sq_eq]; linarith [sq_nonneg (p 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (norm_nonneg p))

private theorem abs_coord_one_le_norm (p : EuclideanSpace ℝ (Fin 2)) : |p 1| ≤ ‖p‖ := by
  have h : p 1 ^ 2 ≤ ‖p‖ ^ 2 := by rw [norm_sq_eq]; linarith [sq_nonneg (p 0)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (norm_nonneg p))

/-- Aspect ratio parameter `δ = √(ε / 7)` of the rectangular tiles. -/
noncomputable def delta (ε : ℝ) : ℝ := Real.sqrt (ε / 7)

/-- Definitional expansion of `delta ε`. -/
theorem delta_def (ε : ℝ) : delta ε = Real.sqrt (ε / 7) := by rfl

/-- Nonnegativity of `delta ε`. -/
theorem delta_nonneg (ε : ℝ) : 0 ≤ delta ε := Real.sqrt_nonneg _

/-- Positivity of `delta ε` for `0 < ε`. -/
theorem delta_pos {ε : ℝ} (hε : 0 < ε) : 0 < delta ε := Real.sqrt_pos.mpr (by positivity)

/-- Square of `delta ε` for `0 ≤ ε`. -/
theorem sq_delta {ε : ℝ} (hε : 0 ≤ ε) : delta ε ^ 2 = ε / 7 := Real.sq_sqrt (by positivity)

/-- Upper bound `delta ε < 1` when `ε < 1`. -/
theorem delta_lt_one {ε : ℝ} (hε : ε < 1) : delta ε < 1 := by
  rw [delta, Real.sqrt_lt' one_pos]; linarith

/-- Counterclockwise rotation of `p` about the origin through angle `θ`. -/
noncomputable def rotCCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkR2 (p 0 * Real.cos θ - p 1 * Real.sin θ) (p 0 * Real.sin θ + p 1 * Real.cos θ)

/-- Clockwise rotation of `p` about the origin through angle `θ`. -/
noncomputable def rotCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rotCCW (-θ) p

/-- First coordinate of a counterclockwise rotation. -/
theorem rotCCW_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCCW θ p 0 = p 0 * Real.cos θ - p 1 * Real.sin θ := mkR2_apply_zero _ _

/-- Second coordinate of a counterclockwise rotation. -/
theorem rotCCW_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCCW θ p 1 = p 0 * Real.sin θ + p 1 * Real.cos θ := mkR2_apply_one _ _

/-- First coordinate of a clockwise rotation. -/
theorem rotCW_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCW θ p 0 = p 0 * Real.cos θ + p 1 * Real.sin θ := by
  simp [rotCW, rotCCW, Real.cos_neg, Real.sin_neg, sub_neg_eq_add]

/-- Second coordinate of a clockwise rotation. -/
theorem rotCW_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCW θ p 1 = p 1 * Real.cos θ - p 0 * Real.sin θ := by
  simp [rotCW, rotCCW, Real.cos_neg, Real.sin_neg]; ring

@[simp]
theorem rotCCW_zero (p : EuclideanSpace ℝ (Fin 2)) : rotCCW 0 p = p := by
  apply ext_R2 <;> simp [rotCCW]

@[simp]
theorem rotCW_zero (p : EuclideanSpace ℝ (Fin 2)) : rotCW 0 p = p := by simp [rotCW]

@[simp]
theorem rotCCW_rotCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : rotCCW θ (rotCW θ p) = p := by
  apply ext_R2
  · rw [rotCCW_apply_zero, rotCW_apply_zero, rotCW_apply_one]
    have h := Real.sin_sq_add_cos_sq θ; linear_combination p 0 * h
  · rw [rotCCW_apply_one, rotCW_apply_zero, rotCW_apply_one]
    have h := Real.sin_sq_add_cos_sq θ; linear_combination p 1 * h

@[simp]
theorem rotCW_rotCCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : rotCW θ (rotCCW θ p) = p := by
  simpa [rotCW] using rotCCW_rotCW (-θ) p

@[simp]
theorem rotCCW_sub (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotCCW θ (p - q) = rotCCW θ p - rotCCW θ q := by
  apply ext_R2 <;> simp [rotCCW] <;> ring

@[simp]
theorem rotCW_sub (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotCW θ (p - q) = rotCW θ p - rotCW θ q := by simp [rotCW]

@[simp]
theorem rotCCW_smul (θ c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCCW θ (c • p) = c • rotCCW θ p := by
  apply ext_R2 <;> simp [rotCCW] <;> ring

@[simp]
theorem rotCW_smul (θ c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotCW θ (c • p) = c • rotCW θ p := by simp [rotCW]

@[simp]
theorem norm_rotCCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ‖rotCCW θ p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq,
    rotCCW_apply_zero, rotCCW_apply_one]
  have h := Real.sin_sq_add_cos_sq θ; linear_combination (p 0 ^ 2 + p 1 ^ 2) * h

@[simp]
theorem norm_rotCW (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ‖rotCW θ p‖ = ‖p‖ := by simp [rotCW]

@[simp]
theorem dist_rotCCW (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (rotCCW θ p) (rotCCW θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← rotCCW_sub, norm_rotCCW]

@[simp]
theorem dist_rotCW (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (rotCW θ p) (rotCW θ q) = dist p q := by simp [rotCW]

/-! ### Base tiles, shifted tiles, and transformed tilings -/

/-- Axis-aligned base rectangular tile `[i - 1, i] × [(j - 1)δ, jδ]`. -/
def baseTile (ε : ℝ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (i - 1 : ℝ) ≤ p 0 ∧ p 0 ≤ (i : ℝ) ∧
    (j - 1 : ℝ) * delta ε ≤ p 1 ∧ p 1 ≤ (j : ℝ) * delta ε}

/-- Vertically half-shifted base tile obtained by translating `baseTile` by `(0, δ / 2)`. -/
def shiftedBaseTile (ε : ℝ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (i - 1 : ℝ) ≤ p 0 ∧ p 0 ≤ (i : ℝ) ∧
    ((j : ℝ) - 1 / 2) * delta ε ≤ p 1 ∧ p 1 ≤ ((j : ℝ) + 1 / 2) * delta ε}

/-- Rotated and dilated tile `T_{θ, λ}(i, j)`. -/
def tile (ε θ lam : ℝ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (1 / lam) • rotCW θ p ∈ baseTile ε i j}

/-- Rotated and dilated half-height shifted tile `T'_{θ, λ}(i, j)`. -/
def shiftedTile (ε θ lam : ℝ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (1 / lam) • rotCW θ p ∈ shiftedBaseTile ε i j}

theorem mem_tile_iff {ε θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ tile ε θ lam i j ↔
      (i - 1 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i : ℝ) * lam ∧
        (j - 1 : ℝ) * delta ε * lam ≤ (rotCW θ p) 1 ∧
          (rotCW θ p) 1 ≤ (j : ℝ) * delta ε * lam := by
  simp only [tile, baseTile, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, one_div,
    inv_mul_eq_div, le_div_iff₀ hlam, div_le_iff₀ hlam]

theorem mem_shiftedTile_iff {ε θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ shiftedTile ε θ lam i j ↔
      (i - 1 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i : ℝ) * lam ∧
        ((j : ℝ) - 1 / 2) * delta ε * lam ≤ (rotCW θ p) 1 ∧
          (rotCW θ p) 1 ≤ ((j : ℝ) + 1 / 2) * delta ε * lam := by
  simp only [shiftedTile, shiftedBaseTile, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
    one_div, inv_mul_eq_div, le_div_iff₀ hlam, div_le_iff₀ hlam]

/-! ### Discrete angles and exponential scale factors -/

/-- Angular step bound `φ = arctan(δ / (2μ + 4))`. -/
noncomputable def phiStep (ε : ℝ) (μ : ℕ) : ℝ :=
  Real.arctan (delta ε / (2 * (μ : ℝ) + 4))

/-- Definitional expansion of `phiStep ε μ`. -/
theorem phiStep_def (ε : ℝ) (μ : ℕ) :
    phiStep ε μ = Real.arctan (delta ε / (2 * (μ : ℝ) + 4)) := by
  rfl

/-- Number of discrete rotation directions `k = ⌈π / φ⌉`. -/
noncomputable def numAngles (ε : ℝ) (μ : ℕ) : ℕ :=
  Nat.ceil (Real.pi / phiStep ε μ)

/-- Definitional expansion of `numAngles ε μ`. -/
theorem numAngles_def (ε : ℝ) (μ : ℕ) :
    numAngles ε μ = Nat.ceil (Real.pi / phiStep ε μ) := by
  rfl

/-- Discrete set of rotation angles `Φ = {2 r π / k : r = 0, ..., k - 1}`. -/
noncomputable def angleSet (ε : ℝ) (μ : ℕ) : Finset ℝ :=
  (Finset.range (numAngles ε μ)).image
    (fun r : ℕ ↦ 2 * (r : ℝ) * Real.pi / (numAngles ε μ : ℝ))

/-- Definitional expansion of `angleSet ε μ`. -/
theorem angleSet_def (ε : ℝ) (μ : ℕ) :
    angleSet ε μ =
      (Finset.range (numAngles ε μ)).image
        (fun r : ℕ ↦ 2 * (r : ℝ) * Real.pi / (numAngles ε μ : ℝ)) := by
  rfl

/-- Exponential scale base `γ = 3 ^ (1 / (μ + 2))`. -/
noncomputable def scaleBase (μ : ℕ) : ℝ :=
  (3 : ℝ) ^ ((1 : ℝ) / ((μ : ℝ) + 2))

/-- Discrete scale factor `γ ^ p` for integer exponent `p`. -/
@[expose] noncomputable def scaleFactor (μ : ℕ) (p : ℤ) : ℝ :=
  (scaleBase μ) ^ p

/-- Positivity of `scaleBase μ`. -/
theorem scaleBase_pos (μ : ℕ) : 0 < scaleBase μ :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict lower bound `1 < scaleBase μ`. -/
theorem scaleBase_gt_one (μ : ℕ) : 1 < scaleBase μ := by
  rw [scaleBase]
  exact Real.one_lt_rpow (by norm_num) (by positivity)

/-- Exact `(μ + 2)`-th power of `scaleBase μ`. -/
theorem scaleBase_pow_add_two (μ : ℕ) : scaleBase μ ^ (μ + 2) = 3 := by
  rw [scaleBase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hne : ((μ : ℝ) + 2) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_ofNat, one_div_mul_cancel hne, Real.rpow_one]

/-- Positivity of `scaleFactor μ p`. -/
theorem scaleFactor_pos (μ : ℕ) (p : ℤ) : 0 < scaleFactor μ p :=
  zpow_pos (scaleBase_pos μ) p

/-- Multiplicativity of `scaleFactor μ` under addition of exponents. -/
theorem scaleFactor_add (μ : ℕ) (p q : ℤ) :
    scaleFactor μ (p + q) = scaleFactor μ p * scaleFactor μ q :=
  zpow_add₀ (scaleBase_pos μ).ne' p q

/-- Division law for `scaleFactor μ` under subtraction of exponents. -/
theorem scaleFactor_sub (μ : ℕ) (p q : ℤ) :
    scaleFactor μ (p - q) = scaleFactor μ p / scaleFactor μ q :=
  zpow_sub₀ (scaleBase_pos μ).ne' p q

/-- Definitional expansion of `scaleFactor μ p` as an integer power of `scaleBase μ`. -/
theorem scaleFactor_zpow (μ : ℕ) (p : ℤ) :
    scaleFactor μ p = (scaleBase μ) ^ p := by
  rfl

/-- Monotonicity of `scaleFactor μ` with respect to the integer exponent. -/
theorem scaleFactor_mono {μ : ℕ} {p q : ℤ} (hpq : p ≤ q) :
    scaleFactor μ p ≤ scaleFactor μ q :=
  zpow_le_zpow_right₀ (scaleBase_gt_one μ).le hpq

/-! ### Spacing lemma and literal-statement counterexample -/

private theorem scaleBase_lt_one_add_inv {μ : ℕ} (hμ1 : 1 ≤ μ) (hμ14 : μ ≤ 14) :
    scaleBase μ < 1 + 1 / (μ : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ (μ + 2) (by positivity) ?_
  rw [scaleBase_pow_add_two μ]
  interval_cases μ <;> norm_num

private theorem angle_approx {k : ℕ} (hk : 0 < k) {φ : ℝ} (hφ : Real.pi / (k : ℝ) ≤ φ)
    {ψ : ℝ} (hψ0 : -Real.pi < ψ) (hψ1 : ψ ≤ Real.pi) :
    ∃ r ∈ Finset.range k, ∃ α : ℝ,
      |α| ≤ φ ∧
        Real.cos α = Real.cos (ψ - 2 * (r : ℝ) * Real.pi / (k : ℝ)) ∧
        Real.sin α = Real.sin (ψ - 2 * (r : ℝ) * Real.pi / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let h : ℝ := 2 * Real.pi / (k : ℝ)
  have hh_pos : 0 < h := by positivity
  have hkh : (k : ℝ) * h = 2 * Real.pi := by dsimp [h]; field_simp
  let ψ₀ : ℝ := if 0 ≤ ψ then ψ else ψ + 2 * Real.pi
  have hψ₀_nonneg : 0 ≤ ψ₀ := by
    dsimp [ψ₀]
    split_ifs with h0
    · exact h0
    · linarith [Real.pi_pos]
  have hψ₀_lt : ψ₀ < 2 * Real.pi := by
    dsimp [ψ₀]; split_ifs with h0 <;> linarith [Real.pi_pos]
  have hcos_shift : ∀ θ : ℝ, Real.cos (ψ₀ - θ) = Real.cos (ψ - θ) := by
    intro θ; dsimp [ψ₀]; split_ifs with h0
    · rfl
    · rw [show ψ + 2 * Real.pi - θ = (ψ - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin_shift : ∀ θ : ℝ, Real.sin (ψ₀ - θ) = Real.sin (ψ - θ) := by
    intro θ; dsimp [ψ₀]; split_ifs with h0
    · rfl
    · rw [show ψ + 2 * Real.pi - θ = (ψ - θ) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  let m : ℕ := Nat.floor (ψ₀ / h)
  have hm_lt : m < k := by
    rw [Nat.floor_lt (div_nonneg hψ₀_nonneg hh_pos.le), div_lt_iff₀ hh_pos]; linarith
  have hm_le : (m : ℝ) * h ≤ ψ₀ :=
    (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hψ₀_nonneg hh_pos.le))
  have hm_gt : ψ₀ < ((m : ℝ) + 1) * h :=
    (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (ψ₀ / h))
  have hh_half : h / 2 ≤ φ := by
    have heq : h / 2 = Real.pi / (k : ℝ) := by dsimp [h]; ring
    linarith
  by_cases hmid : ψ₀ ≤ ((m : ℝ) + 1 / 2) * h
  · refine ⟨m, Finset.mem_range.mpr hm_lt, ψ₀ - 2 * (m : ℝ) * Real.pi / (k : ℝ), ?_,
      hcos_shift _, hsin_shift _⟩
    have hθ : 2 * (m : ℝ) * Real.pi / (k : ℝ) = (m : ℝ) * h := by dsimp [h]; ring
    rw [hθ, abs_le]; constructor <;> linarith
  · push Not at hmid
    by_cases hm1 : m + 1 < k
    · refine ⟨m + 1, Finset.mem_range.mpr hm1,
        ψ₀ - 2 * ((m + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ), ?_, hcos_shift _, hsin_shift _⟩
      have hθ : 2 * ((m + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ) = ((m : ℝ) + 1) * h := by
        dsimp [h]; push_cast; ring
      rw [hθ, abs_le]; constructor <;> linarith
    · have hmk : m + 1 = k := by omega
      have hmk_real : ((m : ℝ) + 1) * h = 2 * Real.pi := by
        have hcast : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hmk
        rw [hcast, hkh]
      refine ⟨0, Finset.mem_range.mpr hk, ψ₀ - 2 * Real.pi, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · have h0 := hcos_shift 0
        simp only [sub_zero] at h0
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
        rw [Real.cos_sub_two_pi, h0]
      · have h0 := hsin_shift 0
        simp only [sub_zero] at h0
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
        rw [Real.sin_sub_two_pi, h0]

private theorem tan_le_tan_of_nonneg_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y < Real.pi / 2) : Real.tan x ≤ Real.tan y := by
  have hcosx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩
  have hsin : 0 ≤ Real.sin (y - x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← sub_nonneg, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hdiff : Real.sin y / Real.cos y - Real.sin x / Real.cos x =
      Real.sin (y - x) / (Real.cos x * Real.cos y) := by
    rw [Real.sin_sub]; field_simp
  rw [hdiff]
  exact div_nonneg hsin (mul_pos hcosx hcosy).le

private theorem abs_tan_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y < Real.pi / 2) :
    |Real.tan x| ≤ Real.tan y := by
  by_cases hx0 : 0 ≤ x
  · have hx_le : x ≤ y := (abs_le.mp hxy).2
    rw [abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 (by linarith))]
    exact tan_le_tan_of_nonneg_lt hx0 hx_le hy
  · push Not at hx0
    have hnx_le : -x ≤ y := by linarith [(abs_le.mp hxy).1]
    have htan_nx : 0 ≤ Real.tan (-x) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
    rw [Real.tan_neg] at htan_nx
    rw [abs_of_nonpos (by linarith), ← Real.tan_neg]
    exact tan_le_tan_of_nonneg_lt (by linarith) hnx_le hy

/-- Spacing lemma for the discrete family of rotated and dilated rectangular tilings:
for `0 < ε < 1`, integer separation parameter `1 ≤ μ ≤ 14`, and any two distinct planar points
`a ≠ b`, there exist a discrete angle `θ ∈ angleSet ε μ`, integer scale exponent `p`, tile
coordinates `i, j`, and column offset `s ∈ {μ, μ + 1}` such that `a` and `b` lie in horizontally
`s`-separated tiles of either the unshifted tiling or the half-height shifted tiling. -/
theorem spacing_lemma {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {μ : ℕ}
    (hμ1 : 1 ≤ μ) (hμ14 : μ ≤ 14) {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    ∃ θ ∈ angleSet ε μ, ∃ (p i j : ℤ) (s : ℕ), (s = μ ∨ s = μ + 1) ∧
      ((a ∈ tile ε θ (scaleFactor μ p) i j ∧
          b ∈ tile ε θ (scaleFactor μ p) (i + s) j) ∨
        (a ∈ shiftedTile ε θ (scaleFactor μ p) i j ∧
          b ∈ shiftedTile ε θ (scaleFactor μ p) (i + s) j)) := by
  have hδ0 : 0 < delta ε := delta_pos hε0
  let t : ℝ := delta ε / (2 * (μ : ℝ) + 4)
  have ht0 : 0 < t := by positivity
  have hφ0 : 0 < phiStep ε μ := Real.arctan_pos.mpr ht0
  have hφ_pi2 : phiStep ε μ < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  let k : ℕ := numAngles ε μ
  have hk0 : 0 < k := Nat.ceil_pos.mpr (div_pos Real.pi_pos hφ0)
  have hpi_k : Real.pi / (k : ℝ) ≤ phiStep ε μ := by
    have h1 : Real.pi ≤ (k : ℝ) * phiStep ε μ := (div_le_iff₀ hφ0).mp (Nat.le_ceil _)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk0)).mpr (by linarith)
  let v : EuclideanSpace ℝ (Fin 2) := b - a
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : z ≠ 0 := fun hzero ↦
    hv (ext_R2 (congrArg Complex.re hzero) (congrArg Complex.im hzero))
  obtain ⟨r, hr, α, hα_abs, hcos, hsin⟩ :=
    angle_approx hk0 hpi_k (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
  let θ : ℝ := 2 * (r : ℝ) * Real.pi / (k : ℝ)
  have hθ : θ ∈ angleSet ε μ := Finset.mem_image.mpr ⟨r, hr, rfl⟩
  let a' : EuclideanSpace ℝ (Fin 2) := rotCW θ a
  let b' : EuclideanSpace ℝ (Fin 2) := rotCW θ b
  have hdx_eq : b' 0 - a' 0 = ‖z‖ * Real.cos α := by
    have hsub : b' 0 - a' 0 = rotCW θ v 0 := by
      dsimp [a', b', v]; rw [rotCW_sub, PiLp.sub_apply]
    rw [hsub, rotCW_apply_zero]
    change z.re * Real.cos θ + z.im * Real.sin θ = ‖z‖ * Real.cos α
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, hcos, Real.cos_sub]; ring
  have hdy_eq : b' 1 - a' 1 = ‖z‖ * Real.sin α := by
    have hsub : b' 1 - a' 1 = rotCW θ v 1 := by
      dsimp [a', b', v]; rw [rotCW_sub, PiLp.sub_apply]
    rw [hsub, rotCW_apply_one]
    change z.im * Real.cos θ - z.re * Real.sin θ = ‖z‖ * Real.sin α
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, hsin, Real.sin_sub]; ring
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hα_abs).1], by linarith [(abs_le.mp hα_abs).2]⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdx_pos : 0 < b' 0 - a' 0 := by rw [hdx_eq]; exact mul_pos hz_pos hcos_pos
  have habs_tan : |Real.tan α| ≤ t := by
    simpa [phiStep, Real.tan_arctan] using abs_tan_le hα_abs hφ_pi2
  have hdy_le_dx : |b' 1 - a' 1| ≤ (b' 0 - a' 0) * t := by
    rw [hdy_eq, hdx_eq, abs_mul, abs_of_pos hz_pos]
    have hsin_eq : |Real.sin α| = |Real.tan α| * Real.cos α := by
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_mul_cancel₀ _ hcos_pos.ne']
    rw [hsin_eq]
    calc ‖z‖ * (|Real.tan α| * Real.cos α)
        = (‖z‖ * Real.cos α) * |Real.tan α| := by ring
      _ ≤ (‖z‖ * Real.cos α) * t :=
          mul_le_mul_of_nonneg_left habs_tan (mul_pos hz_pos hcos_pos).le
  let γ : ℝ := scaleBase μ
  have hγ_pos : 0 < γ := scaleBase_pos μ
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (scaleBase_gt_one μ)
  have hγ_lt : γ < 1 + 1 / (μ : ℝ) := scaleBase_lt_one_add_inv hμ1 hμ14
  have hμ_pos : (0 : ℝ) < μ := by
    have h1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
    linarith
  let p : ℤ := Int.floor (Real.log ((b' 0 - a' 0) / (μ : ℝ)) / Real.log γ)
  let lam : ℝ := scaleFactor μ p
  have hlam_pos : 0 < lam := scaleFactor_pos μ p
  have hlam_exp : lam = Real.exp ((p : ℝ) * Real.log γ) := by
    dsimp [lam, γ]
    rw [scaleFactor, ← Real.rpow_intCast, Real.rpow_def_of_pos hγ_pos, mul_comm]
  have hp_le : (p : ℝ) * Real.log γ ≤ Real.log ((b' 0 - a' 0) / (μ : ℝ)) :=
    (le_div_iff₀ hlogγ_pos).mp (Int.floor_le _)
  have hp_lt : Real.log ((b' 0 - a' 0) / (μ : ℝ)) < ((p : ℝ) + 1) * Real.log γ :=
    (div_lt_iff₀ hlogγ_pos).mp (Int.lt_floor_add_one _)
  have hdx_lo : (μ : ℝ) * lam ≤ b' 0 - a' 0 := by
    have hexp : lam ≤ (b' 0 - a' 0) / (μ : ℝ) := by
      rw [hlam_exp, ← Real.exp_log (div_pos hdx_pos hμ_pos)]
      exact Real.exp_le_exp.mpr hp_le
    rw [mul_comm]; exact (le_div_iff₀ hμ_pos).mp hexp
  have hdx_hi : b' 0 - a' 0 < ((μ : ℝ) + 1) * lam := by
    have hmul_exp : lam * γ = Real.exp (((p : ℝ) + 1) * Real.log γ) := by
      rw [hlam_exp]; nth_rw 2 [← Real.exp_log hγ_pos]; rw [← Real.exp_add]; ring_nf
    have hexp : (b' 0 - a' 0) / (μ : ℝ) < lam * γ := by
      rw [← Real.exp_log (div_pos hdx_pos hμ_pos), hmul_exp]
      exact Real.exp_lt_exp.mpr hp_lt
    have h1 : b' 0 - a' 0 < lam * ((μ : ℝ) * γ) := by
      have h2 := (div_lt_iff₀ hμ_pos).mp hexp; linarith
    have hμγ : (μ : ℝ) * γ < (μ : ℝ) + 1 := by
      have h2 := mul_lt_mul_of_pos_left hγ_lt hμ_pos
      have h3 : (μ : ℝ) * (1 + 1 / (μ : ℝ)) = (μ : ℝ) + 1 := by field_simp
      linarith
    have h2 := mul_lt_mul_of_pos_left hμγ hlam_pos; linarith
  have hdy_half : |b' 1 - a' 1| ≤ delta ε * lam / 2 := by
    calc |b' 1 - a' 1|
        ≤ (b' 0 - a' 0) * t := hdy_le_dx
      _ ≤ (((μ : ℝ) + 2) * lam) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
      _ = delta ε * lam / 2 := by
          dsimp [t]; have hne : 2 * (μ : ℝ) + 4 ≠ 0 := by positivity
          field_simp; ring
  let i : ℤ := Int.floor (a' 0 / lam) + 1
  have hi_lo : (i - 1 : ℝ) * lam ≤ a' 0 := by
    have h1 : (i - 1 : ℝ) ≤ a' 0 / lam := by
      dsimp [i]; push_cast; linarith [Int.floor_le (a' 0 / lam)]
    exact (le_div_iff₀ hlam_pos).mp h1
  have hi_hi : a' 0 < (i : ℝ) * lam := by
    have h1 : a' 0 / lam < (i : ℝ) := by
      dsimp [i]; push_cast; exact Int.lt_floor_add_one (a' 0 / lam)
    exact (div_lt_iff₀ hlam_pos).mp h1
  have hx_pair : ∃ s : ℕ, (s = μ ∨ s = μ + 1) ∧
      ((i + (s : ℕ) : ℤ) - 1 : ℝ) * lam ≤ b' 0 ∧
        b' 0 ≤ ((i + (s : ℕ) : ℤ) : ℝ) * lam := by
    by_cases hb_le : b' 0 ≤ ((i + (μ : ℤ) : ℤ) : ℝ) * lam
    · refine ⟨μ, Or.inl rfl, ?_, hb_le⟩; push_cast; linarith
    · push Not at hb_le; push_cast at hb_le
      refine ⟨μ + 1, Or.inr rfl, ?_, ?_⟩ <;> · push_cast; linarith
  obtain ⟨s, hs, hbx_lo, hbx_hi⟩ := hx_pair
  let hy : ℝ := delta ε * lam
  have hy_pos : 0 < hy := mul_pos hδ0 hlam_pos
  let my : ℝ := min (a' 1) (b' 1)
  let My : ℝ := max (a' 1) (b' 1)
  have hmy_a : my ≤ a' 1 := min_le_left _ _
  have hmy_b : my ≤ b' 1 := min_le_right _ _
  have ha_My : a' 1 ≤ My := le_max_left _ _
  have hb_My : b' 1 ≤ My := le_max_right _ _
  have hMy_my : My - my ≤ hy / 2 := by
    have habs : My - my = |b' 1 - a' 1| := by
      dsimp [My, my]; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [habs]; exact hdy_half
  let j : ℤ := Int.floor (my / hy) + 1
  have hj_lo : (j - 1 : ℝ) * hy ≤ my := by
    have h1 : (j - 1 : ℝ) ≤ my / hy := by
      dsimp [j]; push_cast; linarith [Int.floor_le (my / hy)]
    exact (le_div_iff₀ hy_pos).mp h1
  have hj_hi : my < (j : ℝ) * hy := by
    have h1 : my / hy < (j : ℝ) := by
      dsimp [j]; push_cast; exact Int.lt_floor_add_one (my / hy)
    exact (div_lt_iff₀ hy_pos).mp h1
  refine ⟨θ, hθ, p, i, j, s, hs, ?_⟩
  by_cases hmy_half : my ≤ ((j : ℝ) - 1 / 2) * hy
  · left
    rw [mem_tile_iff hlam_pos, mem_tile_iff hlam_pos]
    have hy1 : (j - 1 : ℝ) * delta ε * lam = (j - 1 : ℝ) * hy := by dsimp [hy]; ring
    have hy2 : (j : ℝ) * delta ε * lam = (j : ℝ) * hy := by dsimp [hy]; ring
    rw [hy1, hy2]
    exact ⟨⟨hi_lo, hi_hi.le, by linarith, by linarith⟩,
      ⟨hbx_lo, hbx_hi, by linarith, by linarith⟩⟩
  · right
    push Not at hmy_half
    rw [mem_shiftedTile_iff hlam_pos, mem_shiftedTile_iff hlam_pos]
    have hy1 : ((j : ℝ) - 1 / 2) * delta ε * lam = ((j : ℝ) - 1 / 2) * hy := by
      dsimp [hy]; ring
    have hy2 : ((j : ℝ) + 1 / 2) * delta ε * lam = ((j : ℝ) + 1 / 2) * hy := by
      dsimp [hy]; ring
    rw [hy1, hy2]
    exact ⟨⟨hi_lo, hi_hi.le, by linarith, by linarith⟩,
      ⟨hbx_lo, hbx_hi, by linarith, by linarith⟩⟩

private theorem int_mem_zero_one_of_abs_lt {k : ℤ} {x lam : ℝ} (hlam : 0 < lam)
    (hx0 : (k - 1 : ℝ) * lam ≤ x) (hx1 : x ≤ (k : ℝ) * lam)
    (hlo : -lam < x) (hhi : x < lam) : k = 0 ∨ k = 1 := by
  have hlt1 : (k - 1 : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) hlam.le
  have hgt1 : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right (by linarith) hlam.le
  have hk_le : k ≤ 1 := by
    have h1 : k - 1 < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast hlt1)
    omega
  have hk_ge : (0 : ℤ) ≤ k := by
    have h1 : (-1 : ℤ) < k := Int.cast_lt.mp (by exact_mod_cast hgt1)
    omega
  omega

private theorem abs_sub_le_of_mem_Icc {x y lo hi d : ℝ} (hx0 : lo ≤ x) (hx1 : x ≤ hi)
    (hy0 : lo ≤ y) (hy1 : y ≤ hi) (hd : hi - lo = d) : |y - x| ≤ d :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_rotCW_mkR2_zero_le (θ x : ℝ) : |(rotCW θ (mkR2 x 0)) 0| ≤ |x| := by
  have h1 := abs_coord_zero_le_norm (rotCW θ (mkR2 x 0))
  rw [norm_rotCW] at h1
  have h2 : ‖mkR2 x 0‖ = |x| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg x), norm_sq_eq, sq_abs]; simp
  linarith

private theorem counterexample_pair_absurd {θ : ℝ} {p i : ℤ}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu0 : (i - 1 : ℝ) * scaleFactor 9 p ≤ (rotCW θ u) 0)
    (hu1 : (rotCW θ u) 0 ≤ (i : ℝ) * scaleFactor 9 p)
    (hv0 : ((i + (10 : ℕ) : ℤ) - 1 : ℝ) * scaleFactor 9 p ≤ (rotCW θ v) 0)
    (hv1 : (rotCW θ v) 0 ≤ ((i + (10 : ℕ) : ℤ) : ℝ) * scaleFactor 9 p)
    (hdy : |(rotCW θ v) 1 - (rotCW θ u) 1| ≤ delta (7 / 100) * scaleFactor 9 p)
    (huv : (u = mkR2 (1 / 10000) 0 ∧ v = mkR2 (902 / 100) 0) ∨
      (u = mkR2 (902 / 100) 0 ∧ v = mkR2 (1 / 10000) 0)) : False := by
  let lam : ℝ := scaleFactor 9 p
  have hlam_pos : 0 < lam := scaleFactor_pos 9 p
  change (i - 1 : ℝ) * lam ≤ (rotCW θ u) 0 at hu0
  change (rotCW θ u) 0 ≤ (i : ℝ) * lam at hu1
  change ((i + (10 : ℕ) : ℤ) - 1 : ℝ) * lam ≤ (rotCW θ v) 0 at hv0
  change (rotCW θ v) 0 ≤ ((i + (10 : ℕ) : ℤ) : ℝ) * lam at hv1
  change |(rotCW θ v) 1 - (rotCW θ u) 1| ≤ delta (7 / 100) * lam at hdy
  have hdx_lo : 9 * lam ≤ (rotCW θ v) 0 - (rotCW θ u) 0 := by
    have h9 : ((i + (10 : ℕ) : ℤ) - 1 : ℝ) = (i : ℝ) + 9 := by push_cast; ring
    rw [h9] at hv0; linarith
  have hdx_hi : (rotCW θ v) 0 - (rotCW θ u) 0 ≤ 11 * lam := by
    have h11 : ((i + (10 : ℕ) : ℤ) : ℝ) = (i - 1 : ℝ) + 11 := by push_cast; ring
    rw [h11] at hv1; linarith
  have hdist_sq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 +
      ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 = (90199 / 10000 : ℝ) ^ 2 := by
    have heq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 +
        ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 = dist u v ^ 2 := by
      rw [← dist_rotCW θ u v, dist_sq_eq]; ring
    rw [heq]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [dist_sq_eq]; norm_num
  have hpow11 : scaleBase 9 ^ 11 = 3 := scaleBase_pow_add_two 9
  have hbase_pos : 0 < scaleBase 9 := scaleBase_pos 9
  rcases le_or_gt 1 p with hp1 | hp0
  · have hlam_ge : scaleBase 9 ≤ lam := by
      simpa [lam, scaleFactor] using scaleFactor_mono (μ := 9) hp1
    have hlt_base : (902 / 900 : ℝ) < scaleBase 9 := by
      refine lt_of_pow_lt_pow_left₀ 11 hbase_pos.le ?_; rw [hpow11]; norm_num
    have hdx_le_dist : (rotCW θ v) 0 - (rotCW θ u) 0 ≤ 90199 / 10000 := by
      have hsq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 ≤ (90199 / 10000 : ℝ) ^ 2 := by
        linarith [sq_nonneg ((rotCW θ v) 1 - (rotCW θ u) 1)]
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    linarith
  · rcases le_or_gt p (-2) with hp_neg2 | hp_gt2
    · have hlam_le : lam ≤ scaleBase 9 ^ (-2 : ℤ) := scaleFactor_mono (μ := 9) hp_neg2
      have hlam_sq : lam ^ 2 ≤ (scaleBase 9 ^ 4)⁻¹ := by
        have h1 : lam ^ 2 ≤ (scaleBase 9 ^ (-2 : ℤ)) ^ 2 :=
          sq_le_sq' (by linarith [scaleFactor_pos 9 (-2)]) hlam_le
        have h2 : (scaleBase 9 ^ (-2 : ℤ)) ^ 2 = (scaleBase 9 ^ 4)⁻¹ := by
          rw [← zpow_natCast, ← zpow_mul, show (-2 : ℤ) * (2 : ℕ) = -(4 : ℕ) by ring,
            zpow_neg, zpow_natCast]
        linarith
      have hδ_sq : delta (7 / 100) ^ 2 = 1 / 100 := by rw [sq_delta (by norm_num)]; norm_num
      have hdy_sq : ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 ≤ (1 / 100) * lam ^ 2 := by
        have h1 := sq_le_sq' (abs_le.mp hdy).1 (abs_le.mp hdy).2
        rw [mul_pow, hδ_sq] at h1; exact h1
      have hdx_sq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 ≤ 121 * lam ^ 2 := by
        have h1 := sq_le_sq' (by linarith) hdx_hi; linarith
      have hsum_le : (90199 / 10000 : ℝ) ^ 2 ≤ (12101 / 100 : ℝ) * (scaleBase 9 ^ 4)⁻¹ := by
        linarith
      have hpow_le := pow_le_pow_left₀ (by positivity) hsum_le 11
      have hrhs : ((12101 / 100 : ℝ) * (scaleBase 9 ^ 4)⁻¹) ^ 11 =
          (12101 / 100 : ℝ) ^ 11 / 81 := by
        rw [mul_pow, inv_pow, ← pow_mul, show 4 * 11 = 11 * 4 by ring, pow_mul, hpow11]; norm_num
      rw [hrhs] at hpow_le
      exact absurd hpow_le (by norm_num)
    · have hp_ge : (-1 : ℤ) ≤ p := by omega
      have hlam_ge : (scaleBase 9)⁻¹ ≤ lam := by
        simpa [lam, scaleFactor] using scaleFactor_mono (μ := 9) hp_ge
      have hinv1 : (1 / 10000 : ℝ) < lam := by
        have hlt : scaleBase 9 < 10000 := by
          refine lt_of_pow_lt_pow_left₀ 11 (by norm_num) ?_; rw [hpow11]; norm_num
        have h1 : (1 / 10000 : ℝ) < (scaleBase 9)⁻¹ := by
          rw [one_div, inv_lt_inv₀ (by norm_num) hbase_pos]; exact hlt
        linarith
      have hinv2 : (902 / 100 : ℝ) < 10 * lam := by
        have hlt : scaleBase 9 < 1000 / 902 := by
          refine lt_of_pow_lt_pow_left₀ 11 (by norm_num) ?_; rw [hpow11]; norm_num
        have h1 : (902 / 100 : ℝ) < 10 * (scaleBase 9)⁻¹ := by
          rw [lt_mul_inv_iff₀ hbase_pos]; linarith
        linarith
      have ha_norm : |(rotCW θ (mkR2 (1 / 10000) 0)) 0| ≤ 1 / 10000 := by
        simpa [abs_of_pos] using abs_rotCW_mkR2_zero_le θ (1 / 10000)
      have hb_norm : |(rotCW θ (mkR2 (902 / 100) 0)) 0| ≤ 902 / 100 := by
        simpa [abs_of_pos] using abs_rotCW_mkR2_zero_le θ (902 / 100)
      have hba_eq : (rotCW θ (mkR2 (902 / 100) 0)) 0 =
          90200 * (rotCW θ (mkR2 (1 / 10000) 0)) 0 := by
        have hb_smul : mkR2 (902 / 100) 0 = (90200 : ℝ) • mkR2 (1 / 10000) 0 := by
          apply ext_R2 <;> norm_num
        rw [hb_smul, rotCW_smul, PiLp.smul_apply, smul_eq_mul]
      have ha_lo : -lam < (rotCW θ (mkR2 (1 / 10000) 0)) 0 := by linarith [(abs_le.mp ha_norm).1]
      have ha_hi : (rotCW θ (mkR2 (1 / 10000) 0)) 0 < lam := by linarith [(abs_le.mp ha_norm).2]
      have hb_lo : -(10 * lam) < (rotCW θ (mkR2 (902 / 100) 0)) 0 := by
        linarith [(abs_le.mp hb_norm).1]
      have hb_hi : (rotCW θ (mkR2 (902 / 100) 0)) 0 < 10 * lam := by
        linarith [(abs_le.mp hb_norm).2]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases int_mem_zero_one_of_abs_lt hlam_pos hu0 hu1 ha_lo ha_hi with hi0 | hi1
        · rw [hi0] at hu1 hv0; norm_num at hu1 hv0; linarith
        · rw [hi1] at hv0; norm_num at hv0; linarith
      · have hcast1 : ((i + (10 : ℕ) : ℤ) - 1 : ℝ) = ((i + 10 : ℤ) - 1 : ℝ) := by
          push_cast; ring
        have hcast2 : ((i + (10 : ℕ) : ℤ) : ℝ) = ((i + 10 : ℤ) : ℝ) := by push_cast; ring
        rw [hcast1] at hv0; rw [hcast2] at hv1
        rcases int_mem_zero_one_of_abs_lt hlam_pos hv0 hv1 ha_lo ha_hi with hi0 | hi1
        · have hi_eq : i = -10 := by omega
          rw [hi_eq] at hu1; norm_num at hu1; linarith
        · have hi_eq : i = -9 := by omega
          rw [hi_eq] at hu1 hv0; norm_num at hu1 hv0; linarith

/-- Explicit counterexample to the literal v2 `lemma:spacing` statement (with fixed column
offset `i + 10` in either `tile` or the `(0, δ / 2)`-shifted tiling `shiftedTile`) for
`ε = 7 / 100`, `μ = 9`, `a = mkR2 (1 / 10000) 0`, and `b = mkR2 (902 / 100) 0`. -/
theorem literal_spacing_counterexample :
    let ε : ℝ := 7 / 100
    let a : EuclideanSpace ℝ (Fin 2) := mkR2 (1 / 10000) 0
    let b : EuclideanSpace ℝ (Fin 2) := mkR2 (902 / 100) 0
    a ≠ b ∧ ¬ ∃ (θ : ℝ) (p i j : ℤ),
      (a ∈ tile ε θ (scaleFactor 9 p) i j ∧
          b ∈ tile ε θ (scaleFactor 9 p) (i + 10) j) ∨
        (b ∈ tile ε θ (scaleFactor 9 p) i j ∧
          a ∈ tile ε θ (scaleFactor 9 p) (i + 10) j) ∨
        (a ∈ shiftedTile ε θ (scaleFactor 9 p) i j ∧
          b ∈ shiftedTile ε θ (scaleFactor 9 p) (i + 10) j) ∨
        (b ∈ shiftedTile ε θ (scaleFactor 9 p) i j ∧
          a ∈ shiftedTile ε θ (scaleFactor 9 p) (i + 10) j) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    norm_num at h0
  · rintro ⟨θ, p, i, j, h⟩
    have hlam : 0 < scaleFactor 9 p := scaleFactor_pos 9 p
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [mem_tile_iff hlam] at ha hb
      exact counterexample_pair_absurd ha.1 ha.2.1 hb.1 hb.2.1
        (abs_sub_le_of_mem_Icc ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 (by ring))
        (Or.inl ⟨rfl, rfl⟩)
    · rw [mem_tile_iff hlam] at ha hb
      exact counterexample_pair_absurd hb.1 hb.2.1 ha.1 ha.2.1
        (abs_sub_le_of_mem_Icc hb.2.2.1 hb.2.2.2 ha.2.2.1 ha.2.2.2 (by ring))
        (Or.inr ⟨rfl, rfl⟩)
    · rw [mem_shiftedTile_iff hlam] at ha hb
      exact counterexample_pair_absurd ha.1 ha.2.1 hb.1 hb.2.1
        (abs_sub_le_of_mem_Icc ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 (by ring))
        (Or.inl ⟨rfl, rfl⟩)
    · rw [mem_shiftedTile_iff hlam] at ha hb
      exact counterexample_pair_absurd hb.1 hb.2.1 ha.1 ha.2.1
        (abs_sub_le_of_mem_Icc hb.2.2.1 hb.2.2.2 ha.2.2.1 ha.2.2.2 (by ring))
        (Or.inr ⟨rfl, rfl⟩)

end Papers.arxiv_2607_10062

end
