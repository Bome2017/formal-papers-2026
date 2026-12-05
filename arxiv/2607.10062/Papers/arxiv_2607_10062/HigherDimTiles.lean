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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Rectangular Tilings, Direction Net, and Spacing Lemma

This module formalizes the higher-dimensional ($d \ge 2$) rectangular tiling family, spherical
direction net, and spacing lemma from "Bichromatic Geometric Spanners"
(`arXiv:2607.10062v2`, Section 2.6):

* **Aspect ratio, Householder orientation frames, and rectangular tiles**: `deltaD`,
  `alignFirstAxis`, `orientFrame`, `coordWidth`, `coordShift`, `dBaseTile`, `dTile`,
  `neighborIndices`, `dTileNeighborhood`, `dCanonIdx`, and `dCanonTile`, mapping unit direction
  vectors to the first coordinate axis via Householder reflections and partitioning $\mathbb{R}^d$
  into $1 \times \delta_d \times \cdots \times \delta_d$ rectangular cells and their $3^d$
  neighborhoods.
* **Cube-face direction net on $\mathbb{S}^{d-1}$**: `netSteps`, `cubeFaceRawVec`,
  `cubeFaceUnitVec`, and `directionNet`, an explicit finite set of unit vectors obtained by
  normalizing grid points on the $2d$ faces of $[-1, 1]^d$, together with cardinality bounds
  `card_directionNet_le`, `card_directionNet_bound` ($O_d(\varepsilon^{-(d-1)/2})$) and spherical
  approximation `directionNet_approx`.
* **Exponential scales and $d$-dimensional spacing lemma**: `scaleBaseD`, `scaleFactorD`, and
  `spacing_lemma_d`, placing any two distinct points in $\mathbb{R}^d$ into $s$-separated tiles
  ($s \in \{27, 28\}$) along an aligned direction from `directionNet`.

## Main declarations

* `Papers.arxiv_2607_10062.deltaD`
* `Papers.arxiv_2607_10062.alignFirstAxis`, `Papers.arxiv_2607_10062.orientFrame`
* `Papers.arxiv_2607_10062.dTile`, `Papers.arxiv_2607_10062.dTileNeighborhood`,
  `Papers.arxiv_2607_10062.dCanonIdx`, `Papers.arxiv_2607_10062.dCanonTile`
* `Papers.arxiv_2607_10062.directionNet`, `Papers.arxiv_2607_10062.card_directionNet_le`,
  `Papers.arxiv_2607_10062.card_directionNet_bound`,
  `Papers.arxiv_2607_10062.directionNet_approx`
* `Papers.arxiv_2607_10062.scaleBaseD`, `Papers.arxiv_2607_10062.scaleFactorD`,
  `Papers.arxiv_2607_10062.spacing_lemma_d`

## Source correspondence

* Section 2.6 (`ssec:dspace`):
  - Higher-dimensional rectangular tiles of proportions
    $1 \times \sqrt{\varepsilon / (d + 5)} \times \cdots \times \sqrt{\varepsilon / (d + 5)}$:
    `deltaD`, `alignFirstAxis`, `dTile`, `dTileNeighborhood`.
  - Spherical covering net $U_d \subset \mathbb{S}^{d-1}$ of size $O_d(\varepsilon^{-(d-1)/2})$:
    `directionNet`, `card_directionNet_le`, `card_directionNet_bound`, `directionNet_approx`.
  - Higher-dimensional spacing lemma: `spacing_lemma_d`.

## Formalization notes

Uses separation offset `s ∈ {27, 28}` and axis-aligned `0`/`1/2` coordinate shifts as in
Section 2.6.
-/

public section

namespace Papers.arxiv_2607_10062

/-! ### Aspect ratio, Householder orientation frames, and rectangular tiles -/

/-- Transverse aspect ratio parameter `δ_d = √(ε / (d + 5))` for `d`-dimensional tiles. -/
noncomputable def deltaD (d : ℕ) (ε : ℝ) : ℝ := Real.sqrt (ε / ((d : ℝ) + 5))

/-- Nonnegativity of `deltaD d ε`. -/
theorem deltaD_nonneg (d : ℕ) (ε : ℝ) : 0 ≤ deltaD d ε := Real.sqrt_nonneg _

/-- Positivity of `deltaD d ε` for `0 < ε`. -/
theorem deltaD_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < deltaD d ε :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square identity `deltaD d ε ^ 2 = ε / (d + 5)` for `0 ≤ ε`. -/
theorem sq_deltaD (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : deltaD d ε ^ 2 = ε / ((d : ℝ) + 5) :=
  Real.sq_sqrt (by positivity)

/-- Upper bound `deltaD d ε < 1` when `ε < 1`. -/
theorem deltaD_lt_one (d : ℕ) {ε : ℝ} (hε : ε < 1) : deltaD d ε < 1 := by
  rw [deltaD, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Dimension-scaled square bound `d * deltaD d ε ^ 2 < ε` for `0 < ε`. -/
theorem mul_sq_deltaD_lt (d : ℕ) {ε : ℝ} (hε : 0 < ε) : (d : ℝ) * deltaD d ε ^ 2 < ε := by
  rw [sq_deltaD d hε.le]
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : (0 : ℝ) < (d : ℝ) + 5 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hden]; linarith

private theorem norm_basisZero {d : ℕ} [NeZero d] :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · simp

private theorem abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    |v m| ≤ ‖v‖ := by
  have hsq : v m ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ m)).trans_eq ?_
    simp [Real.norm_eq_abs, sq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))

/-- Linear isometry equivalence aligning a unit vector `u` with the first standard basis vector
`EuclideanSpace.single 0 1`, using the identity when `u = EuclideanSpace.single 0 1` and the
Householder reflection across `(u - e₀)ᗮ` otherwise. -/
noncomputable def alignFirstAxis {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) (_hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  if u = e₀ then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
  else Submodule.reflection (ℝ ∙ (u - e₀))ᗮ

/-- `alignFirstAxis u hu` maps `u` to the first standard basis vector. -/
theorem alignFirstAxis_apply_self {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    alignFirstAxis u hu u = EuclideanSpace.single 0 1 := by
  dsimp [alignFirstAxis]; split_ifs with h
  · exact h
  · exact Submodule.reflection_sub (hu.trans norm_basisZero.symm)

/-- The inverse of `alignFirstAxis u hu` maps the first standard basis vector to `u`. -/
theorem alignFirstAxis_symm_apply_basisZero {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    (alignFirstAxis u hu).symm (EuclideanSpace.single 0 1) = u :=
  (alignFirstAxis u hu).symm_apply_eq.mpr (alignFirstAxis_apply_self u hu).symm

/-- The first coordinate of `alignFirstAxis u hu x` is the inner product `inner ℝ x u`. -/
theorem alignFirstAxis_apply_zero {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (alignFirstAxis u hu x) 0 = inner ℝ x u := by
  have h1 : (alignFirstAxis u hu x) 0 =
      inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (alignFirstAxis u hu x) := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, ← alignFirstAxis_apply_self u hu, LinearIsometryEquiv.inner_map_map, real_inner_comm]

/-- First-coordinate difference along `alignFirstAxis u hu` is bounded by `dist x y`. -/
theorem alignFirstAxis_zero_sub_le_dist {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (x y : EuclideanSpace ℝ (Fin d)) :
    (alignFirstAxis u hu y) 0 - (alignFirstAxis u hu x) 0 ≤ dist x y := by
  let T := alignFirstAxis u hu
  have h1 : |(T (y - x)) 0| ≤ ‖T (y - x)‖ := abs_coord_le_norm (T (y - x)) 0
  have h2 : (T (y - x)) 0 = (T y) 0 - (T x) 0 := by rw [map_sub, PiLp.sub_apply]
  have h3 : ‖T (y - x)‖ = dist x y := by rw [T.norm_map, ← dist_eq_norm, dist_comm]
  rw [h2, h3] at h1; exact (le_abs_self _).trans h1

/-- Every transverse coordinate (`m ≠ 0`) of `alignFirstAxis u hu x` is bounded in magnitude by
the orthogonal residual `‖x - (inner ℝ x u) • u‖`. -/
theorem abs_alignFirstAxis_transverse_le {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin d))
    {m : Fin d} (hm : m ≠ 0) :
    |(alignFirstAxis u hu x) m| ≤ ‖x - (inner ℝ x u) • u‖ := by
  let T := alignFirstAxis u hu
  have hmap : T (x - (inner ℝ x u) • u) = T x - (inner ℝ x u) • EuclideanSpace.single 0 1 := by
    rw [map_sub, map_smul, alignFirstAxis_apply_self]
  have hcoord : (T x) m = (T (x - (inner ℝ x u) • u)) m := by
    rw [hmap, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; simp [hm]
  rw [hcoord, ← T.norm_map (x - (inner ℝ x u) • u)]
  exact abs_coord_le_norm _ m

/-- Totalized orientation frame extending `alignFirstAxis` to arbitrary vectors `u`. -/
noncomputable def orientFrame {d : ℕ} [NeZero d] (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if hu : ‖u‖ = 1 then alignFirstAxis u hu
  else LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))

@[simp]
theorem orientFrame_of_norm_eq_one {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    orientFrame u = alignFirstAxis u hu :=
  dite_eq_left hu

/-- Unscaled tile side length in coordinate `m` (`1` for `m = 0`, `deltaD d ε` for `m ≠ 0`). -/
noncomputable def coordWidth (d : ℕ) [NeZero d] (ε : ℝ) (m : Fin d) : ℝ :=
  if m = 0 then 1 else deltaD d ε

@[simp]
theorem coordWidth_zero (d : ℕ) [NeZero d] (ε : ℝ) : coordWidth d ε 0 = 1 := by simp [coordWidth]

@[simp]
theorem coordWidth_of_ne {d : ℕ} [NeZero d] (ε : ℝ) {m : Fin d} (hm : m ≠ 0) :
    coordWidth d ε m = deltaD d ε := by simp [coordWidth, hm]

/-- Nonnegativity of `coordWidth d ε m`. -/
theorem coordWidth_nonneg (d : ℕ) [NeZero d] (ε : ℝ) (m : Fin d) : 0 ≤ coordWidth d ε m := by
  dsimp [coordWidth]; split_ifs <;> [exact zero_le_one; exact deltaD_nonneg d ε]

/-- Positivity of `coordWidth d ε m` for `0 < ε`. -/
theorem coordWidth_pos (d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) (m : Fin d) :
    0 < coordWidth d ε m := by
  dsimp [coordWidth]; split_ifs <;> [exact zero_lt_one; exact deltaD_pos d hε]

/-- Fractional coordinate offset (`0` if `shift m = false`, `1 / 2` if `shift m = true`). -/
noncomputable def coordShift {d : ℕ} (shift : Fin d → Bool) (m : Fin d) : ℝ :=
  if shift m then 1 / 2 else 0

@[simp]
theorem coordShift_false {d : ℕ} {shift : Fin d → Bool} {m : Fin d} (h : shift m = false) :
    coordShift shift m = 0 := by simp [coordShift, h]

@[simp]
theorem coordShift_true {d : ℕ} {shift : Fin d → Bool} {m : Fin d} (h : shift m = true) :
    coordShift shift m = 1 / 2 := by simp [coordShift, h]

/-- Unfolding identity for `coordShift`. -/
theorem coordShift_eq_ite {d : ℕ} (shift : Fin d → Bool) (m : Fin d) :
    coordShift shift m = if shift m then 1 / 2 else 0 := by rw [coordShift]

/-- Axis-aligned base `1 × δ_d × ⋯ × δ_d` rectangular cell with coordinate shifts `shift` and
integer grid index `idx`. -/
def dBaseTile (d : ℕ) [NeZero d] (ε : ℝ) (shift : Fin d → Bool) (idx : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q | ∀ m : Fin d,
    ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth d ε m ≤ q m ∧
    q m ≤ ((idx m : ℝ) + coordShift shift m) * coordWidth d ε m}

/-- Membership characterization for `dBaseTile`. -/
theorem mem_dBaseTile_iff {d : ℕ} [NeZero d] (ε : ℝ) (shift : Fin d → Bool) (idx : Fin d → ℤ)
    (q : EuclideanSpace ℝ (Fin d)) :
    q ∈ dBaseTile d ε shift idx ↔
      ∀ m : Fin d,
        ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth d ε m ≤ q m ∧
        q m ≤ ((idx m : ℝ) + coordShift shift m) * coordWidth d ε m := Iff.rfl

/-- Rotated and dilated `d`-dimensional rectangular cell obtained by applying
`(alignFirstAxis u hu).symm` and scaling by `lam` to `dBaseTile d ε shift idx`. -/
def dTile (d : ℕ) (ε : ℝ) (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool)
    (lam : ℝ) (idx : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if hd : 0 < d then
    have : NeZero d := ⟨hd.ne'⟩
    {p | (1 / lam) • orientFrame u p ∈ dBaseTile d ε shift idx}
  else ∅

/-- Coordinate characterization of membership in `dTile d ε u shift lam idx`. -/
theorem mem_dTile_iff {d : ℕ} [NeZero d] {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (shift : Fin d → Bool) {lam : ℝ} (hlam : 0 < lam)
    (idx : Fin d → ℤ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ dTile d ε u shift lam idx ↔
      ∀ m : Fin d,
        ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth d ε m * lam ≤
          (alignFirstAxis u hu p) m ∧
        (alignFirstAxis u hu p) m ≤
          ((idx m : ℝ) + coordShift shift m) * coordWidth d ε m * lam := by
  rw [dTile, dite_eq_left (NeZero.pos d)]
  simp only [dBaseTile, Set.mem_ofPred_eq, orientFrame_of_norm_eq_one hu, PiLp.smul_apply,
    smul_eq_mul, one_div, inv_mul_eq_div, le_div_iff₀ hlam, div_le_iff₀ hlam]

/-- Finite `3^d`-element set of neighbor tile indices around `idx`. -/
def neighborIndices (d : ℕ) (idx : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin 3)).image fun f m => idx m + (f m : ℤ) - 1

/-- Membership characterization for `neighborIndices`. -/
theorem mem_neighborIndices_iff {d : ℕ} (idx idx' : Fin d → ℤ) :
    idx' ∈ neighborIndices d idx ↔ ∀ m : Fin d, |idx' m - idx m| ≤ 1 := by
  simp only [neighborIndices, Finset.mem_image, Finset.mem_univ, true_and, funext_iff, abs_le]
  constructor
  · rintro ⟨f, hf⟩ m; have h0 := (f m).2; have h1 := hf m; omega
  · intro h
    refine ⟨fun m => ⟨(idx' m - idx m + 1).toNat, by have := h m; omega⟩, fun m => ?_⟩
    dsimp only; have := h m; omega

/-- `idx` always belongs to its own `neighborIndices d idx`. -/
theorem self_mem_neighborIndices {d : ℕ} (idx : Fin d → ℤ) : idx ∈ neighborIndices d idx := by
  rw [mem_neighborIndices_iff]; intro m; simp

/-- The neighborhood of a tile contains `3^d` tiles. -/
theorem card_neighborIndices (d : ℕ) (idx : Fin d → ℤ) :
    (neighborIndices d idx).card = 3 ^ d := by
  rw [neighborIndices, Finset.card_image_of_injective _ fun f g hfg => funext fun m =>
    Fin.ext (by have hm := congr_fun hfg m; omega)]
  simp

/-- The `3^d`-tile neighborhood `dTileNeighborhood` of `dTile d ε u shift lam idx`. -/
def dTileNeighborhood (d : ℕ) (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (idx : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ idx' ∈ neighborIndices d idx, dTile d ε u shift lam idx'

/-- Inclusion `dTile d ε u shift lam idx ⊆ dTileNeighborhood d ε u shift lam idx`. -/
theorem dTile_subset_dTileNeighborhood (d : ℕ) (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (idx : Fin d → ℤ) :
    dTile d ε u shift lam idx ⊆ dTileNeighborhood d ε u shift lam idx :=
  fun _ hp => Set.mem_iUnion₂.mpr ⟨idx, self_mem_neighborIndices idx, hp⟩

/-- Coordinate characterization of membership in `dTileNeighborhood` for `0 < lam`. -/
theorem mem_dTileNeighborhood_iff {d : ℕ} [NeZero d] (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) (idx : Fin d → ℤ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ dTileNeighborhood d ε u shift lam idx ↔
      ∀ m : Fin d,
        ((idx m : ℝ) - 2 + coordShift shift m) * coordWidth d ε m * lam ≤
          (alignFirstAxis u hu p) m ∧
        (alignFirstAxis u hu p) m ≤
          ((idx m : ℝ) + 1 + coordShift shift m) * coordWidth d ε m * lam := by
  simp only [dTileNeighborhood, Set.mem_iUnion, exists_prop, mem_neighborIndices_iff,
    mem_dTile_iff hu shift hlam]
  constructor
  · rintro ⟨idx', hidx', hp⟩ m
    have hw : 0 ≤ coordWidth d ε m * lam := mul_nonneg (coordWidth_nonneg d ε m) hlam.le
    obtain ⟨hloZ, hhiZ⟩ := abs_le.mp (hidx' m)
    have hlo : (idx m : ℝ) - 1 ≤ (idx' m : ℝ) := by
      exact_mod_cast (show idx m - 1 ≤ idx' m by omega)
    have hhi : (idx' m : ℝ) ≤ (idx m : ℝ) + 1 := by
      exact_mod_cast (show idx' m ≤ idx m + 1 by omega)
    have h1 := mul_le_mul_of_nonneg_right (show (idx m : ℝ) - 2 + coordShift shift m ≤
      (idx' m : ℝ) - 1 + coordShift shift m by linarith) hw
    have h2 := mul_le_mul_of_nonneg_right (show (idx' m : ℝ) + coordShift shift m ≤
      (idx m : ℝ) + 1 + coordShift shift m by linarith) hw
    exact ⟨by linarith [(hp m).1], by linarith [(hp m).2]⟩
  · intro hp
    let f : Fin d → ℤ := fun m =>
      let s := coordWidth d ε m * lam
      if (alignFirstAxis u hu p) m ≤ ((idx m : ℝ) - 1 + coordShift shift m) * s then idx m - 1
      else if (alignFirstAxis u hu p) m ≤ ((idx m : ℝ) + coordShift shift m) * s then idx m
      else idx m + 1
    refine ⟨f, fun m => ?_, fun m => ?_⟩
    · dsimp [f]; split_ifs <;> rw [abs_le] <;> omega
    · obtain ⟨hlo, hhi⟩ := hp m; dsimp [f]
      split_ifs with h1 h2
      · push_cast; constructor <;> linarith
      · push Not at h1; constructor <;> linarith
      · push Not at h2; push_cast; constructor <;> linarith

/-- Canonical half-open tile index of `p` with respect to `(ε, u, shift, lam)`. -/
noncomputable def dCanonIdx {d : ℕ} [NeZero d] (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun m =>
    let q := (orientFrame u p) m / (coordWidth d ε m * lam)
    if shift m then Int.floor (q + 1 / 2) else Int.floor q + 1

/-- Coordinate evaluation formula for `dCanonIdx`. -/
theorem dCanonIdx_apply {d : ℕ} [NeZero d] (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    dCanonIdx ε u shift lam p m =
      let q := (orientFrame u p) m / (coordWidth d ε m * lam)
      if shift m then Int.floor (q + 1 / 2) else Int.floor q + 1 := by rw [dCanonIdx]

/-- Half-open canonical rectangular tile `{p | dCanonIdx ε u shift lam p = idx}`. -/
def dCanonTile (d : ℕ) (ε : ℝ) (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool)
    (lam : ℝ) (idx : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if hd : 0 < d then
    have : NeZero d := ⟨hd.ne'⟩
    {p | dCanonIdx ε u shift lam p = idx}
  else ∅

/-- Membership in `dCanonTile` via `dCanonIdx`. -/
theorem mem_dCanonTile_iff_dCanonIdx {d : ℕ} [NeZero d] (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ)
    (idx : Fin d → ℤ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ dCanonTile d ε u shift lam idx ↔ dCanonIdx ε u shift lam p = idx := by
  rw [dCanonTile, dite_eq_left (NeZero.pos d)]; rfl

/-- Every point belongs to its own canonical tile `dCanonTile`. -/
theorem mem_dCanonTile_self {d : ℕ} [NeZero d] (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ dCanonTile d ε u shift lam (dCanonIdx ε u shift lam p) :=
  (mem_dCanonTile_iff_dCanonIdx ε u shift lam _ p).mpr rfl

/-- Half-open coordinate characterization of `dCanonTile` for `0 < ε`, `‖u‖ = 1`, `0 < lam`. -/
theorem mem_dCanonTile_iff {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) (idx : Fin d → ℤ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ dCanonTile d ε u shift lam idx ↔
      ∀ m : Fin d,
        ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth d ε m * lam ≤
          (alignFirstAxis u hu p) m ∧
        (alignFirstAxis u hu p) m <
          ((idx m : ℝ) + coordShift shift m) * coordWidth d ε m * lam := by
  rw [dCanonTile, dite_eq_left (NeZero.pos d)]
  simp only [Set.mem_ofPred_eq, funext_iff, dCanonIdx, orientFrame_of_norm_eq_one hu]
  refine forall_congr' fun m => ?_
  set s : ℝ := coordWidth d ε m * lam
  have hs : 0 < s := mul_pos (coordWidth_pos d hε m) hlam
  set q : ℝ := (alignFirstAxis u hu p) m / s
  have hq : (alignFirstAxis u hu p) m = q * s := (div_mul_cancel₀ _ hs.ne').symm
  cases hm : shift m
  · simp only [Bool.false_eq_true, ↓reduceIte, coordShift_false hm, add_zero, mul_assoc, hq]
    rw [mul_le_mul_iff_left₀ hs, mul_lt_mul_iff_left₀ hs]
    constructor
    · intro h
      have hfl : (idx m - 1 : ℝ) ≤ q := by
        have := Int.floor_le q; have hi : ⌊q⌋ = idx m - 1 := by omega
        rw [hi] at this; exact_mod_cast this
      have hlt : q < (idx m : ℝ) := by
        have := Int.lt_floor_add_one q
        have hc : ((⌊q⌋ + 1 : ℤ) : ℝ) = (idx m : ℝ) := congrArg Int.cast h
        push_cast at hc; linarith
      exact ⟨hfl, hlt⟩
    · rintro ⟨h1, h2⟩
      have hfl : ⌊q⌋ = idx m - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
  · simp only [↓reduceIte, coordShift_true hm, mul_assoc, hq]
    rw [mul_le_mul_iff_left₀ hs, mul_lt_mul_iff_left₀ hs, Int.floor_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Every canonical half-open tile is contained in the corresponding closed tile `dTile`. -/
theorem dCanonTile_subset_dTile {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) (idx : Fin d → ℤ) :
    dCanonTile d ε u shift lam idx ⊆ dTile d ε u shift lam idx := by
  intro p hp; rw [mem_dCanonTile_iff hε hu shift hlam] at hp; rw [mem_dTile_iff hu shift hlam]
  exact fun m => ⟨(hp m).1, (hp m).2.le⟩

private theorem canon_coord_le_add_one {c s x y : ℝ} {ix iy : ℤ} (hs : 0 < s)
    (hx0 : ((ix : ℝ) - 1 + c) * s ≤ x) (hy1 : y < ((iy : ℝ) + c) * s)
    (hdiff : x - y ≤ s) : ix ≤ iy + 1 := by
  have hmul : ((ix : ℝ) - 1 + c) * s < ((iy : ℝ) + 1 + c) * s := by linarith
  have hlt : ((ix - 1 : ℤ) : ℝ) < ((iy + 1 : ℤ) : ℝ) := by
    have hcancel := lt_of_mul_lt_mul_right hmul hs.le; push_cast; linarith
  have hi : ix - 1 < iy + 1 := Int.cast_lt.mp hlt; omega

/-- If `y` lies within one tile width of `x` in every coordinate, then `y`'s canonical index
lies in `neighborIndices d (dCanonIdx ε u shift lam x)`. -/
theorem dCanonIdx_mem_neighborIndices {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) {x y : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ m : Fin d,
      |(alignFirstAxis u hu y) m - (alignFirstAxis u hu x) m| ≤ coordWidth d ε m * lam) :
    dCanonIdx ε u shift lam y ∈ neighborIndices d (dCanonIdx ε u shift lam x) := by
  rw [mem_neighborIndices_iff]; intro m
  have hx : x ∈ dCanonTile d ε u shift lam (dCanonIdx ε u shift lam x) :=
    mem_dCanonTile_self ε u shift lam x
  have hy : y ∈ dCanonTile d ε u shift lam (dCanonIdx ε u shift lam y) :=
    mem_dCanonTile_self ε u shift lam y
  rw [mem_dCanonTile_iff hε hu shift hlam] at hx hy
  have hs : 0 < coordWidth d ε m * lam := mul_pos (coordWidth_pos d hε m) hlam
  obtain ⟨hd0, hd1⟩ := abs_le.mp (hdiff m)
  obtain ⟨hx0, hx1⟩ := hx m
  obtain ⟨hy0, hy1⟩ := hy m
  rw [mul_assoc] at hx0 hx1 hy0 hy1
  have h1 := canon_coord_le_add_one hs hx0 hy1 (by linarith)
  have h2 := canon_coord_le_add_one hs hy0 hx1 (by linarith)
  rw [abs_le]
  omega

/-! ### Cube-face direction net on the unit sphere -/

/-- Grid resolution along each cube face for the spherical covering net. -/
noncomputable def netSteps (d : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (60 * (d : ℝ) / deltaD d ε)

/-- Raw grid vector on face `(m, b)` of `[-1, 1]^(d' + 1)` at grid index `g`. -/
noncomputable def cubeFaceRawVec (d' : ℕ) (m : Fin (d' + 1)) (b : Bool)
    (N : ℕ) (g : Fin d' → Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (d' + 1)) :=
  (EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm
    (Fin.insertNth (α := fun _ => ℝ) m (if b then (1 : ℝ) else -1)
      (fun j => (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ)))

private theorem norm_cubeFaceRawVec_ge_one (d' : ℕ) (m : Fin (d' + 1)) (b : Bool)
    (N : ℕ) (g : Fin d' → Fin (2 * N + 1)) :
    1 ≤ ‖cubeFaceRawVec d' m b N g‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, EuclideanSpace.norm_sq_eq]
  have hm : ‖cubeFaceRawVec d' m b N g m‖ ^ 2 ≤
      ∑ i : Fin (d' + 1), ‖cubeFaceRawVec d' m b N g i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖cubeFaceRawVec d' m b N g i‖) (Finset.mem_univ m)
  have hvm : ‖cubeFaceRawVec d' m b N g m‖ ^ 2 = 1 := by
    dsimp [cubeFaceRawVec]
    change ‖Fin.insertNth (α := fun _ => ℝ) m (if b then (1 : ℝ) else -1)
      (fun j => (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ)) m‖ ^ 2 = 1
    rw [Fin.insertNth_apply_same]; cases b <;> norm_num
  linarith

/-- Normalized unit vector on the sphere corresponding to `cubeFaceRawVec d' m b N g`. -/
noncomputable def cubeFaceUnitVec (d' : ℕ) (m : Fin (d' + 1)) (b : Bool)
    (N : ℕ) (g : Fin d' → Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (d' + 1)) :=
  (1 / ‖cubeFaceRawVec d' m b N g‖) • cubeFaceRawVec d' m b N g

private theorem norm_cubeFaceUnitVec (d' : ℕ) (m : Fin (d' + 1)) (b : Bool)
    (N : ℕ) (g : Fin d' → Fin (2 * N + 1)) :
    ‖cubeFaceUnitVec d' m b N g‖ = 1 := by
  have hpos : 0 < ‖cubeFaceRawVec d' m b N g‖ :=
    lt_of_lt_of_le zero_lt_one (norm_cubeFaceRawVec_ge_one d' m b N g)
  rw [cubeFaceUnitVec, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ hpos.ne']

/-- Explicit finite set of unit vectors in `EuclideanSpace ℝ (Fin d)` formed by projecting
cube-face grid points onto the unit sphere. -/
noncomputable def directionNet (d : ℕ) (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  match d with
  | 0 => ∅
  | d' + 1 =>
    let N := netSteps (d' + 1) ε
    (Finset.univ : Finset (Fin (d' + 1) × Bool × (Fin d' → Fin (2 * N + 1)))).image
      fun t => cubeFaceUnitVec d' t.1 t.2.1 N t.2.2

/-- Every vector in `directionNet d ε` has unit Euclidean norm. -/
theorem directionNet_unit (d : ℕ) (ε : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ directionNet d ε) : ‖u‖ = 1 := by
  rcases d with _ | d'
  · simp [directionNet] at hu
  · simp only [directionNet, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hu
    obtain ⟨m, b, g, rfl⟩ := hu
    exact norm_cubeFaceUnitVec d' m b _ g

/-- Explicit combinatorial upper bound on `(directionNet d ε).card`. -/
theorem card_directionNet_le (d : ℕ) (ε : ℝ) :
    (directionNet d ε).card ≤ 2 * d * (2 * netSteps d ε + 1) ^ (d - 1) := by
  rcases d with _ | d'
  · simp [directionNet]
  · dsimp [directionNet]
    refine Finset.card_image_le.trans_eq ?_
    simp; ring

/-- Asymptotic `O_d((1 / ε) ^ ((d - 1) / 2))` cardinality bound for `directionNet d ε`. -/
theorem card_directionNet_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ((directionNet d ε).card : ℝ) ≤ C_d * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
  have hd1 : 1 ≤ d := by omega
  let C_d : ℝ :=
    2 * (d : ℝ) * (123 * (d : ℝ)) ^ (d - 1) * ((d : ℝ) + 5) ^ (((d - 1 : ℕ) : ℝ) / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine ⟨C_d, by positivity, fun {ε} hε0 hε1 => ?_⟩
  have hδ_pos : 0 < deltaD d ε := deltaD_pos d hε0
  have h1_lt_inv : (1 : ℝ) < 1 / deltaD d ε := one_lt_one_div hδ_pos (deltaD_lt_one d hε1)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have h1_le_d_div : (1 : ℝ) ≤ (d : ℝ) / deltaD d ε :=
    h1_lt_inv.le.trans (div_le_div_of_nonneg_right hd_ge_one hδ_pos.le)
  have hceil_lt : (netSteps d ε : ℝ) < 60 * (d : ℝ) / deltaD d ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hbase_le : (2 * (netSteps d ε : ℝ) + 1) ≤ (123 * (d : ℝ)) * (1 / deltaD d ε) := by
    have h1 : 2 * (netSteps d ε : ℝ) + 1 ≤ 120 * ((d : ℝ) / deltaD d ε) + 3 := by
      have : 2 * (60 * (d : ℝ) / deltaD d ε + 1) + 1 = 120 * ((d : ℝ) / deltaD d ε) + 3 := by
        ring
      linarith
    have h2 : 120 * ((d : ℝ) / deltaD d ε) + 3 ≤
        120 * ((d : ℝ) / deltaD d ε) + 3 * ((d : ℝ) / deltaD d ε) := by linarith
    have h3 : 120 * ((d : ℝ) / deltaD d ε) + 3 * ((d : ℝ) / deltaD d ε) =
        (123 * (d : ℝ)) * (1 / deltaD d ε) := by ring
    linarith
  have hpow_le : (2 * (netSteps d ε : ℝ) + 1) ^ (d - 1) ≤
      (123 * (d : ℝ)) ^ (d - 1) * (1 / deltaD d ε) ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase_le (d - 1)
  have hinv_delta_pow : (1 / deltaD d ε) ^ (d - 1) =
      ((d : ℝ) + 5) ^ (((d - 1 : ℕ) : ℝ) / 2) * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
    have h1 : 1 / deltaD d ε = (((d : ℝ) + 5) * (1 / ε)) ^ ((1 : ℝ) / 2) := by
      rw [deltaD, Real.sqrt_eq_rpow, one_div, ← Real.inv_rpow (by positivity), inv_div,
        div_eq_mul_inv, ← one_div ε]
    rw [← Real.rpow_natCast (1 / deltaD d ε) (d - 1), h1, ← Real.rpow_mul (by positivity)]
    have hexp : ((1 : ℝ) / 2) * ((d - 1 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) / 2 := by ring
    rw [hexp, Real.mul_rpow (by positivity) (by positivity)]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hcast]
  have hcard_cast : ((directionNet d ε).card : ℝ) ≤
      2 * (d : ℝ) * (2 * (netSteps d ε : ℝ) + 1) ^ (d - 1) := by
    exact_mod_cast card_directionNet_le d ε
  calc ((directionNet d ε).card : ℝ)
      ≤ 2 * (d : ℝ) * (2 * (netSteps d ε : ℝ) + 1) ^ (d - 1) := hcard_cast
    _ ≤ 2 * (d : ℝ) * ((123 * (d : ℝ)) ^ (d - 1) * (1 / deltaD d ε) ^ (d - 1)) := by gcongr
    _ = C_d * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by rw [hinv_delta_pow]; dsimp [C_d]; ring

private theorem norm_sub_inner_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w u : E) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖w - (inner ℝ w u) • u‖ ≤ ‖w - t • u‖ := by
  have horth : inner ℝ (w - (inner ℝ w u) • u) ((inner ℝ w u - t) • u) = 0 := by
    rw [inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu]; ring
  have hdecomp : w - t • u = (w - (inner ℝ w u) • u) + (inner ℝ w u - t) • u := by module
  have hsq : ‖w - (inner ℝ w u) • u‖ ^ 2 ≤ ‖w - t • u‖ ^ 2 := by
    rw [hdecomp, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    linarith [sq_nonneg ‖(inner ℝ w u - t) • u‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private theorem grid_round_fin {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    ∃ r : Fin (2 * N + 1),
      |(((r : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ) - x| ≤ 1 / (2 * (N : ℝ)) := by
  let k : ℤ := Int.floor (x * (N : ℝ) + 1 / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfl : (k : ℝ) ≤ x * (N : ℝ) + 1 / 2 := Int.floor_le _
  have hlt : x * (N : ℝ) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_lo : -(N : ℤ) ≤ k := by
    rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]; push_cast; nlinarith
  have hk_hi : k ≤ (N : ℤ) := by
    rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]; push_cast; nlinarith
  refine ⟨⟨(k + (N : ℤ)).toNat, by omega⟩, ?_⟩
  have hsub : (((⟨(k + (N : ℤ)).toNat, by omega⟩ : Fin (2 * N + 1)) : ℤ) - (N : ℤ) : ℤ) = k := by
    simp; omega
  rw [hsub]
  have habs : |(k : ℝ) - x * (N : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : (k : ℝ) / (N : ℝ) - x = ((k : ℝ) - x * (N : ℝ)) / (N : ℝ) := by field_simp
  rw [heq, abs_div, abs_of_pos hN_pos, div_le_div_iff₀ hN_pos (by positivity)]
  nlinarith

/-- Every nonzero vector `z : EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) has positive inner product
with some unit vector `u ∈ directionNet d ε` whose orthogonal residual is at most
`(deltaD d ε / (2 * 27 + 4)) * inner ℝ z u`. -/
theorem directionNet_approx {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) :
    ∃ u ∈ directionNet d ε,
      0 < inner ℝ z u ∧
      ‖z - (inner ℝ z u) • u‖ ≤ (deltaD d ε / (2 * 27 + 4)) * inner ℝ z u := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d' + 1)))
    (fun i => |z i|) Finset.univ_nonempty
  let c : ℝ := |z m|
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    exact hz (by ext i; exact abs_nonpos_iff.mp ((hm i (Finset.mem_univ i)).trans hle))
  let w : EuclideanSpace ℝ (Fin (d' + 1)) := (1 / c) • z
  have hwm_abs : |w m| = 1 := by
    have h1 : w m = (1 / c) * z m := rfl
    rw [h1, abs_mul, abs_one_div, abs_of_pos hc_pos, one_div_mul_cancel hc_pos.ne']
  have hwi_le : ∀ i : Fin (d' + 1), |w i| ≤ 1 := by
    intro i
    have h1 : w i = (1 / c) * z i := rfl
    rw [h1, abs_mul, abs_one_div, abs_of_pos hc_pos, one_div, inv_mul_le_iff₀ hc_pos, mul_one]
    exact hm i (Finset.mem_univ i)
  let b : Bool := decide (0 ≤ w m)
  have hwm_eq : w m = if b then (1 : ℝ) else -1 := by
    by_cases h0 : 0 ≤ w m
    · have hb : b = true := decide_eq_true h0
      rw [hb, ite_eq_left rfl, ← abs_of_nonneg h0, hwm_abs]
    · have hb : b = false := decide_eq_false h0
      push Not at h0
      have habs : -w m = 1 := by rw [← abs_of_neg h0, hwm_abs]
      rw [hb]; change w m = if false = true then (1 : ℝ) else -1
      rw [ite_eq_right (by decide)]; linarith
  let N : ℕ := netSteps (d' + 1) ε
  have hδ_pos : 0 < deltaD (d' + 1) ε := deltaD_pos (d' + 1) hε0
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgrid : ∀ j : Fin d', ∃ r : Fin (2 * N + 1),
      |(((r : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ) - w (m.succAbove j)| ≤ 1 / (2 * (N : ℝ)) :=
    fun j => grid_round_fin hN_pos (abs_le.mp (hwi_le (m.succAbove j))).1
      (abs_le.mp (hwi_le (m.succAbove j))).2
  let g : Fin d' → Fin (2 * N + 1) := fun j => Classical.choose (hgrid j)
  have hg_err : ∀ j : Fin d',
      |(((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ) - w (m.succAbove j)| ≤ 1 / (2 * (N : ℝ)) :=
    fun j => Classical.choose_spec (hgrid j)
  let v := cubeFaceRawVec d' m b N g
  let u := cubeFaceUnitVec d' m b N g
  have hu_mem : u ∈ directionNet (d' + 1) ε := by
    simp only [directionNet, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨m, b, g, rfl⟩
  have hu_norm : ‖u‖ = 1 := norm_cubeFaceUnitVec d' m b N g
  have hvw_coord : ∀ i : Fin (d' + 1), |v i - w i| ≤ 1 / (2 * (N : ℝ)) := by
    intro i
    by_cases him : i = m
    · subst him
      have hvm : v i = w i := by
        dsimp [v, cubeFaceRawVec]
        change Fin.insertNth (α := fun _ => ℝ) i (if b then (1 : ℝ) else -1)
          (fun j => (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ)) i = w i
        rw [Fin.insertNth_apply_same, hwm_eq]
      rw [hvm, sub_self, abs_zero]; positivity
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
      have hvj : v (m.succAbove j) = (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
        dsimp [v, cubeFaceRawVec]
        change Fin.insertNth (α := fun _ => ℝ) m (if b then (1 : ℝ) else -1)
          (fun j => (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ)) (m.succAbove j) =
          (((g j : ℤ) - (N : ℤ) : ℤ) : ℝ) / (N : ℝ)
        rw [Fin.insertNth_apply_succAbove]
      rw [hvj]; exact hg_err j
  have hvw_norm : ‖v - w‖ ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
    have hsq : ‖v - w‖ ^ 2 ≤ ((d' + 1 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (d' + 1), ‖(v - w) i‖ ^ 2
          = ∑ i : Fin (d' + 1), |v i - w i| ^ 2 :=
            Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
        _ ≤ ∑ _ : Fin (d' + 1), (1 / (2 * (N : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hvw_coord i) 2
        _ = ((d' + 1 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) ^ 2 := by simp
    have hrhs_sq : (Real.sqrt ((d' + 1 : ℕ) : ℝ) / (2 * (N : ℝ))) ^ 2 =
        ((d' + 1 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    exact (abs_le_of_sq_le_sq' (hsq.trans_eq hrhs_sq.symm) (by positivity)).2
  have hd_real_ge2 : (2 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hN_ge : 60 * ((d' + 1 : ℕ) : ℝ) / deltaD (d' + 1) ε ≤ (N : ℝ) := Nat.le_ceil _
  have hvw_delta : ‖v - w‖ ≤ deltaD (d' + 1) ε / 120 := by
    calc ‖v - w‖
        ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := hvw_norm
      _ ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) /
            (2 * (60 * ((d' + 1 : ℕ) : ℝ) / deltaD (d' + 1) ε)) := by gcongr
      _ = deltaD (d' + 1) ε /
            (120 * (((d' + 1 : ℕ) : ℝ) / Real.sqrt ((d' + 1 : ℕ) : ℝ))) := by
          field_simp; ring
      _ = deltaD (d' + 1) ε / (120 * Real.sqrt ((d' + 1 : ℕ) : ℝ)) := by rw [Real.div_sqrt]
      _ ≤ deltaD (d' + 1) ε / (120 * 1) := by gcongr
      _ = deltaD (d' + 1) ε / 120 := by ring
  have hδ_lt1 : deltaD (d' + 1) ε < 1 := deltaD_lt_one (d' + 1) hε1
  have hv_ge1 : 1 ≤ ‖v‖ := norm_cubeFaceRawVec_ge_one d' m b N g
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv_ge1
  have hv_eq : v = ‖v‖ • u := by
    dsimp [u, cubeFaceUnitVec]; rw [smul_smul, one_div, mul_inv_cancel₀ hv_pos.ne', one_smul]
  have hinner_wu : 1 - ‖v - w‖ ≤ inner ℝ w u := by
    have hw_eq : w = ‖v‖ • u - (v - w) := by rw [← hv_eq]; abel
    have h1 : inner ℝ w u = ‖v‖ - inner ℝ (v - w) u := by
      conv_lhs => rw [hw_eq]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; ring
    have h2 : inner ℝ (v - w) u ≤ ‖v - w‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu_norm, mul_one]))
    linarith
  have hwu_pos : 0 < inner ℝ w u := by linarith
  have hproj_w : ‖w - (inner ℝ w u) • u‖ ≤ (deltaD (d' + 1) ε / (2 * 27 + 4)) * inner ℝ w u := by
    have h1 : ‖w - (inner ℝ w u) • u‖ ≤ ‖v - w‖ := by
      rw [norm_sub_rev v w]; simpa [← hv_eq] using norm_sub_inner_smul_le w u hu_norm ‖v‖
    have hprod : deltaD (d' + 1) ε * deltaD (d' + 1) ε < deltaD (d' + 1) ε * 1 :=
      mul_lt_mul_of_pos_left hδ_lt1 hδ_pos
    have h2 : deltaD (d' + 1) ε / 120 ≤
        (deltaD (d' + 1) ε / (2 * 27 + 4)) * (1 - deltaD (d' + 1) ε / 120) := by linarith
    have h3 : (deltaD (d' + 1) ε / (2 * 27 + 4)) * (1 - deltaD (d' + 1) ε / 120) ≤
        (deltaD (d' + 1) ε / (2 * 27 + 4)) * inner ℝ w u :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hz_eq : z = c • w := by
    dsimp [w]; rw [smul_smul, one_div, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hinner_zu : inner ℝ z u = c * inner ℝ w u := by
    conv_lhs => rw [hz_eq]
    rw [real_inner_smul_left]
  refine ⟨u, hu_mem, by rw [hinner_zu]; exact mul_pos hc_pos hwu_pos, ?_⟩
  have hsub : z - (inner ℝ z u) • u = c • (w - (inner ℝ w u) • u) := by
    rw [hinner_zu, smul_sub, mul_smul]; conv_lhs => rw [hz_eq]
  rw [hsub, norm_smul, Real.norm_of_nonneg hc_pos.le, hinner_zu]
  calc c * ‖w - (inner ℝ w u) • u‖
      ≤ c * ((deltaD (d' + 1) ε / (2 * 27 + 4)) * inner ℝ w u) :=
        mul_le_mul_of_nonneg_left hproj_w hc_pos.le
    _ = (deltaD (d' + 1) ε / (2 * 27 + 4)) * (c * inner ℝ w u) := by ring

/-! ### Exponential scales and $d$-dimensional spacing lemma -/

/-- Exponential scale base `γ_d = 3 ^ (1 / 31)` satisfying `27 * γ_d < 28`. -/
noncomputable def scaleBaseD : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 31)

/-- Discrete exponential scale factor `γ_d ^ p` for `p : ℤ`. -/
noncomputable def scaleFactorD (p : ℤ) : ℝ := scaleBaseD ^ p

/-- Positivity of `scaleBaseD`. -/
theorem scaleBaseD_pos : 0 < scaleBaseD := Real.rpow_pos_of_pos (by norm_num) _

/-- `1 < scaleBaseD`. -/
theorem scaleBaseD_gt_one : 1 < scaleBaseD := Real.one_lt_rpow (by norm_num) (by positivity)

/-- `0 < Real.log scaleBaseD`. -/
theorem log_scaleBaseD_pos : 0 < Real.log scaleBaseD := Real.log_pos scaleBaseD_gt_one

/-- Fundamental scaling power identity `scaleBaseD ^ 31 = 3`. -/
theorem scaleBaseD_pow_31 : scaleBaseD ^ 31 = 3 := by
  rw [scaleBaseD, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- `27 * scaleBaseD < 28`. -/
theorem twentyseven_mul_scaleBaseD_lt : 27 * scaleBaseD < 28 := by
  have hlt : scaleBaseD < 28 / 27 := by
    refine lt_of_pow_lt_pow_left₀ 31 (by positivity) ?_; rw [scaleBaseD_pow_31]; norm_num
  linarith

/-- Positivity of `scaleFactorD p`. -/
theorem scaleFactorD_pos (p : ℤ) : 0 < scaleFactorD p := zpow_pos scaleBaseD_pos p

/-- Multiplicative law `scaleFactorD (p + q) = scaleFactorD p * scaleFactorD q`. -/
theorem scaleFactorD_add (p q : ℤ) : scaleFactorD (p + q) = scaleFactorD p * scaleFactorD q :=
  zpow_add₀ scaleBaseD_pos.ne' p q

/-- Quotient law `scaleFactorD (p - q) = scaleFactorD p / scaleFactorD q`. -/
theorem scaleFactorD_sub (p q : ℤ) : scaleFactorD (p - q) = scaleFactorD p / scaleFactorD q :=
  zpow_sub₀ scaleBaseD_pos.ne' p q

/-- Monotonicity of `scaleFactorD`. -/
theorem scaleFactorD_mono {p q : ℤ} (hpq : p ≤ q) : scaleFactorD p ≤ scaleFactorD q :=
  zpow_le_zpow_right₀ scaleBaseD_gt_one.le hpq

/-- Thirty-one steps multiply `scaleFactorD` by `3`. -/
theorem scaleFactorD_thirtyone : scaleFactorD 31 = 3 := by
  simpa [scaleFactorD] using scaleBaseD_pow_31

/-- Integer power multiplication law for `scaleFactorD`. -/
theorem scaleFactorD_mul (a b : ℤ) : scaleFactorD (a * b) = scaleFactorD a ^ b :=
  zpow_mul scaleBaseD a b

/-- Exponential representation of `scaleFactorD p`. -/
theorem scaleFactorD_eq_exp (p : ℤ) :
    scaleFactorD p = Real.exp ((p : ℝ) * Real.log scaleBaseD) := by
  rw [scaleFactorD, ← Real.rpow_intCast, Real.rpow_def_of_pos scaleBaseD_pos, mul_comm]

private theorem interval_cover_half {hy a b : ℝ} (hhy : 0 < hy) (hab : |b - a| ≤ hy / 2) :
    ∃ (sh : Bool) (jm : ℤ),
      ((jm : ℝ) - 1 + (if sh then (1 / 2 : ℝ) else 0)) * hy ≤ a ∧
      a < ((jm : ℝ) + (if sh then (1 / 2 : ℝ) else 0)) * hy ∧
      ((jm : ℝ) - 1 + (if sh then (1 / 2 : ℝ) else 0)) * hy ≤ b ∧
      b < ((jm : ℝ) + (if sh then (1 / 2 : ℝ) else 0)) * hy := by
  let my : ℝ := min a b
  let My : ℝ := max a b
  have hmy_a : my ≤ a := min_le_left _ _
  have hmy_b : my ≤ b := min_le_right _ _
  have ha_My : a ≤ My := le_max_left _ _
  have hb_My : b ≤ My := le_max_right _ _
  have hMy_my : My - my ≤ hy / 2 := by
    have heq : My - my = |b - a| := by dsimp [My, my]; rw [max_sub_min_eq_abs, abs_sub_comm]
    linarith
  let jm : ℤ := Int.floor (my / hy) + 1
  have hjm_lo : (jm - 1 : ℝ) * hy ≤ my :=
    (le_div_iff₀ hhy).mp (by dsimp [jm]; push_cast; linarith [Int.floor_le (my / hy)])
  have hjm_hi : my < (jm : ℝ) * hy :=
    (div_lt_iff₀ hhy).mp (by dsimp [jm]; push_cast; exact Int.lt_floor_add_one (my / hy))
  by_cases hmy_half : my < ((jm : ℝ) - 1 / 2) * hy
  · refine ⟨false, jm, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith
  · push Not at hmy_half
    refine ⟨true, jm, ?_, ?_, ?_, ?_⟩ <;> simp only [↓reduceIte] <;> linarith

/-- Higher-dimensional spacing lemma: for `2 ≤ d`, `0 < ε < 1`, and distinct points
`a ≠ b` in `EuclideanSpace ℝ (Fin d)`, there exist a unit direction `u ∈ directionNet d ε`,
coordinate shift vector `shift : Fin d → Bool` with `shift ⟨0, _⟩ = false`, scale exponent
`p : ℤ`, base cell index `idx : Fin d → ℤ`, and separation offset `s ∈ {27, 28}` such that `a`
lies in cell `idx` and `b` lies in `Function.update idx ⟨0, _⟩ (idx ⟨0, _⟩ + s)`. -/
theorem spacing_lemma_d {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    ∃ u ∈ directionNet d ε, ∃ (shift : Fin d → Bool) (p : ℤ) (idx : Fin d → ℤ) (s : ℕ),
      shift ⟨0, by omega⟩ = false ∧ (s = 27 ∨ s = 28) ∧
      a ∈ dCanonTile d ε u shift (scaleFactorD p) idx ∧
      b ∈ dCanonTile d ε u shift (scaleFactorD p)
        (Function.update idx ⟨0, by omega⟩ (idx ⟨0, by omega⟩ + (s : ℤ))) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨u, hu_mem, hinner_pos, htrans⟩ :=
    directionNet_approx hd hε0 hε1 (b - a) (sub_ne_zero.mpr hab.symm)
  have hu_norm : ‖u‖ = 1 := directionNet_unit (d' + 1) ε hu_mem
  let T := alignFirstAxis u hu_norm
  have hdx_pos : 0 < (T b) 0 - (T a) 0 := by
    have hsub : (T b) 0 - (T a) 0 = (T (b - a)) 0 := by rw [map_sub, PiLp.sub_apply]
    rw [hsub, alignFirstAxis_apply_zero]; exact hinner_pos
  have hdy_le : ∀ m : Fin (d' + 1), m ≠ 0 →
      |(T b) m - (T a) m| ≤ (deltaD (d' + 1) ε / (2 * 27 + 4)) * ((T b) 0 - (T a) 0) := by
    intro m hm
    have hsubm : (T b) m - (T a) m = (T (b - a)) m := by rw [map_sub, PiLp.sub_apply]
    have hsub0 : (T b) 0 - (T a) 0 = (T (b - a)) 0 := by rw [map_sub, PiLp.sub_apply]
    rw [hsubm, hsub0, alignFirstAxis_apply_zero]
    exact (abs_alignFirstAxis_transverse_le u hu_norm (b - a) hm).trans htrans
  let γ : ℝ := scaleBaseD
  have hγ_pos : 0 < γ := scaleBaseD_pos
  have hlogγ_pos : 0 < Real.log γ := log_scaleBaseD_pos
  let p : ℤ := Int.floor (Real.log (((T b) 0 - (T a) 0) / 27) / Real.log γ)
  let lam : ℝ := scaleFactorD p
  have hlam_pos : 0 < lam := scaleFactorD_pos p
  have hlam_exp : lam = Real.exp ((p : ℝ) * Real.log γ) := scaleFactorD_eq_exp p
  have hp_le : (p : ℝ) * Real.log γ ≤ Real.log (((T b) 0 - (T a) 0) / 27) :=
    (le_div_iff₀ hlogγ_pos).mp (Int.floor_le _)
  have hp_lt : Real.log (((T b) 0 - (T a) 0) / 27) < ((p : ℝ) + 1) * Real.log γ :=
    (div_lt_iff₀ hlogγ_pos).mp (Int.lt_floor_add_one _)
  have hdx_lo : 27 * lam ≤ (T b) 0 - (T a) 0 := by
    have hexp : lam ≤ ((T b) 0 - (T a) 0) / 27 := by
      rw [hlam_exp, ← Real.exp_log (div_pos hdx_pos (by norm_num))]
      exact Real.exp_le_exp.mpr hp_le
    linarith
  have hdx_hi : (T b) 0 - (T a) 0 < 28 * lam := by
    have hmul_exp : lam * γ = Real.exp (((p : ℝ) + 1) * Real.log γ) := by
      rw [hlam_exp]; nth_rw 2 [← Real.exp_log hγ_pos]; rw [← Real.exp_add]; ring_nf
    have hexp : ((T b) 0 - (T a) 0) / 27 < lam * γ := by
      rw [← Real.exp_log (div_pos hdx_pos (by norm_num)), hmul_exp]
      exact Real.exp_lt_exp.mpr hp_lt
    have h1 : (T b) 0 - (T a) 0 < lam * (27 * γ) := by linarith
    have h2 : lam * (27 * γ) < 28 * lam := by
      rw [mul_comm (28 : ℝ) lam]
      exact mul_lt_mul_of_pos_left twentyseven_mul_scaleBaseD_lt hlam_pos
    exact h1.trans h2
  have hδ_pos : 0 < deltaD (d' + 1) ε := deltaD_pos (d' + 1) hε0
  let hy : ℝ := deltaD (d' + 1) ε * lam
  have hy_pos : 0 < hy := mul_pos hδ_pos hlam_pos
  have hdy_half : ∀ m : Fin (d' + 1), m ≠ 0 → |(T b) m - (T a) m| ≤ hy / 2 := by
    intro m hm
    calc |(T b) m - (T a) m|
        ≤ (deltaD (d' + 1) ε / (2 * 27 + 4)) * ((T b) 0 - (T a) 0) := hdy_le m hm
      _ ≤ (deltaD (d' + 1) ε / (2 * 27 + 4)) * (29 * lam) := by gcongr; linarith
      _ = hy / 2 := by dsimp [hy]; ring
  let i₀ : ℤ := Int.floor ((T a) 0 / lam) + 1
  have hi₀_lo : (i₀ - 1 : ℝ) * lam ≤ (T a) 0 :=
    (le_div_iff₀ hlam_pos).mp
      (by dsimp [i₀]; push_cast; linarith [Int.floor_le ((T a) 0 / lam)])
  have hi₀_hi : (T a) 0 < (i₀ : ℝ) * lam :=
    (div_lt_iff₀ hlam_pos).mp
      (by dsimp [i₀]; push_cast; exact Int.lt_floor_add_one ((T a) 0 / lam))
  have hx_pair : ∃ s : ℕ, (s = 27 ∨ s = 28) ∧
      ((i₀ + (s : ℤ) : ℤ) - 1 : ℝ) * lam ≤ (T b) 0 ∧
      (T b) 0 < ((i₀ + (s : ℤ) : ℤ) : ℝ) * lam := by
    by_cases hb_lt : (T b) 0 < ((i₀ + (27 : ℤ) : ℤ) : ℝ) * lam
    · exact ⟨27, Or.inl rfl, by push_cast; linarith, hb_lt⟩
    · push Not at hb_lt
      exact ⟨28, Or.inr rfl, by push_cast at hb_lt ⊢; linarith, by push_cast; linarith⟩
  obtain ⟨s, hs, hbx_lo, hbx_hi⟩ := hx_pair
  have htrans_coord : ∀ m : Fin (d' + 1), m ≠ 0 →
      ∃ sh : Bool, ∃ jm : ℤ,
        ((jm : ℝ) - 1 + (if sh then (1 / 2 : ℝ) else 0)) * hy ≤ (T a) m ∧
        (T a) m < ((jm : ℝ) + (if sh then (1 / 2 : ℝ) else 0)) * hy ∧
        ((jm : ℝ) - 1 + (if sh then (1 / 2 : ℝ) else 0)) * hy ≤ (T b) m ∧
        (T b) m < ((jm : ℝ) + (if sh then (1 / 2 : ℝ) else 0)) * hy :=
    fun m hm => interval_cover_half hy_pos (hdy_half m hm)
  let shift : Fin (d' + 1) → Bool := Function.update
    (fun m => if hm : m = 0 then false else Classical.choose (htrans_coord m hm)) 0 false
  let idx : Fin (d' + 1) → ℤ := Function.update
    (fun m => if hm : m = 0 then i₀ else
      Classical.choose (Classical.choose_spec (htrans_coord m hm))) 0 i₀
  have hshift0 : shift 0 = false := rfl
  have hidx0 : idx 0 = i₀ := rfl
  have hfin0 : (⟨0, by omega⟩ : Fin (d' + 1)) = 0 := rfl
  have htrans_bds : ∀ m : Fin (d' + 1), m ≠ 0 →
      ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth (d' + 1) ε m * lam ≤ (T a) m ∧
      (T a) m < ((idx m : ℝ) + coordShift shift m) * coordWidth (d' + 1) ε m * lam ∧
      ((idx m : ℝ) - 1 + coordShift shift m) * coordWidth (d' + 1) ε m * lam ≤ (T b) m ∧
      (T b) m < ((idx m : ℝ) + coordShift shift m) * coordWidth (d' + 1) ε m * lam := by
    intro m hm
    have hspec := Classical.choose_spec (Classical.choose_spec (htrans_coord m hm))
    have hsh : shift m = Classical.choose (htrans_coord m hm) := by
      simp only [shift, Function.update_of_ne hm, dite_eq_right hm]
    have hidxm : idx m = Classical.choose (Classical.choose_spec (htrans_coord m hm)) := by
      simp only [idx, Function.update_of_ne hm, dite_eq_right hm]
    have hcw : coordWidth (d' + 1) ε m * lam = hy := by simp [coordWidth, hm, hy]
    simp only [mul_assoc, hcw]; rw [coordShift_eq_ite, hsh, hidxm]; exact hspec
  refine ⟨u, hu_mem, shift, p, idx, s, hshift0, hs, ?_, ?_⟩
  · rw [mem_dCanonTile_iff hε0 hu_norm shift hlam_pos]; intro m
    by_cases hm : m = 0
    · subst hm; rw [coordShift_false hshift0, hidx0]
      simpa [coordWidth, T] using ⟨hi₀_lo, hi₀_hi⟩
    · exact ⟨(htrans_bds m hm).1, (htrans_bds m hm).2.1⟩
  · rw [mem_dCanonTile_iff hε0 hu_norm shift hlam_pos, hfin0]; intro m
    by_cases hm : m = 0
    · subst hm; push_cast at hbx_lo hbx_hi; rw [coordShift_false hshift0]
      simpa [coordWidth, T, hidx0] using ⟨hbx_lo, hbx_hi⟩
    · rw [Function.update_of_ne hm]
      exact ⟨(htrans_bds m hm).2.2.1, (htrans_bds m hm).2.2.2⟩

end Papers.arxiv_2607_10062

end
