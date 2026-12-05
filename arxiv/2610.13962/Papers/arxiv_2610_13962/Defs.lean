module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Variable-Radius Disk Packings in the Unit Square and Clipped Power Cells

Core definitions, coordinate characterizations, elementary area bounds, benchmark constants for
$n = 26$, and Laguerre clipped power-cell tessellations for variable-radius disk packings in the
unit coordinate square $Q = [0, 1]^2 \subseteq \mathbb{R}^2$.

## Main declarations

- `isCompact_unitCoordSquare`: compactness of the unit coordinate square $Q = [0, 1]^2$.
- `IsUnitSquareDiskPacking`,
  `isUnitSquareDiskPacking_iff_disjoint_ball`,
  `isUnitSquareDiskPacking_iff_dist`,
  `isUnitSquareDiskPacking_iff_coord`: variable-radius positive-radius closed-disk
  packings in $[0, 1]^2$ and equivalences with open-ball disjointness, center-separation, and exact
  polynomial coordinate inequalities.
- `IsStrictUnitSquareDiskPacking`,
  `isOpen_setOf_isStrictUnitSquareDiskPacking`,
  `IsUnitSquareDiskPacking.isStrictUnitSquareDiskPacking_smul`,
  `exists_isStrictUnitSquareDiskPacking`,
  `exists_isUnitSquareDiskPacking`: strict packings, openness in configuration
  space, uniform radius-shrinking slack, and non-vacuity for every $n \in \mathbb{N}$.
- `radiiSum`, `radiiSumSet`, `maxRadiiSum`,
  `IsUnitSquareDiskPacking.pi_mul_sum_sq_le_one`,
  `IsUnitSquareDiskPacking.radiiSum_le_sqrt_div_pi`,
  `maxRadiiSum_le_sqrt_div_pi`: sum of radii $S(\mathcal{D})$, extremal value
  $S_n$, and the Cauchy--Schwarz area bound $S_n \le \sqrt{n / \pi}$.
- `lowerBound26Rat`, `lowerBound26`,
  `upperBound26Sq`, `upperBound26`: exact rational lower-bound
  constant $L$ and closed-form upper-bound constant $U = \sqrt{2577 / 2500 + 11 / \sqrt{3}}$ for
  $n = 26$.
- `clippedPowerCell`,
  `IsUnitSquareDiskPacking.closedBall_subset_clippedPowerCell`,
  `IsUnitSquareDiskPacking.ball_subset_interior_clippedPowerCell`,
  `iUnion_clippedPowerCell`,
  `IsUnitSquareDiskPacking.disjoint_interior_clippedPowerCell`,
  `IsUnitSquareDiskPacking.aeDisjoint_clippedPowerCell`,
  `IsUnitSquareDiskPacking.sum_volume_real_clippedPowerCell`,
  `clippedPowerCell_eq_iInter_halfPlane`: clipped Laguerre power cells
  $P_i = Q \cap \mathrm{Pow}(z, r^2, i)$, disk containment $D_i \subseteq P_i$, covering, radical
  hyperplane nullity, area partition $\sum_i \mathrm{area}(P_i) = 1$, and explicit representation as
  an intersection of $(n - 1) + 4$ closed half-planes with nonzero outward normals.

## Source correspondence

- `sections/introduction.tex` (`\label{sec:introduction}`):
  - Problem setup ($Q = [0, 1]^2$, $S_n$): `IsUnitSquareDiskPacking`,
    `radiiSum`, `radiiSumSet`,
    `maxRadiiSum`.
  - `\label{eq:intro-area-bound}` ($\pi \sum_i r_i^2 \le 1$, $S_n \le \sqrt{n / \pi}$):
    `IsUnitSquareDiskPacking.pi_mul_sum_sq_le_one`,
    `IsUnitSquareDiskPacking.radiiSum_le_sqrt_div_pi`,
    `maxRadiiSum_le_sqrt_div_pi`.
  - `\label{eq:intro-main-bracket}` ($L$ and $U = \sqrt{2577 / 2500 + 11 / \sqrt{3}}$):
    `lowerBound26Rat`, `lowerBound26`,
    `upperBound26Sq`, `upperBound26`.
- `sections/construction.tex` (`\label{sec:construction}`, `\label{prop:lower-certificate}`):
  - Rational polynomial feasibility characterization:
    `isUnitSquareDiskPacking_iff_coord`.
- `sections/proof.tex` (`\label{sec:upper-proof}`, lines 1--45):
  - Clipped power cells $P_i$ and $\pi_i(x) = |x - z_i|^2 - r_i^2$:
    `clippedPowerCell`.
  - `\label{eq:disk-in-power-cell}` ($D_i \subseteq P_i$):
    `IsUnitSquareDiskPacking.closedBall_subset_clippedPowerCell`,
    `IsUnitSquareDiskPacking.ball_subset_interior_clippedPowerCell`.
  - Covering, interior disjointness, area partition, and $(n - 1) + 4$ half-plane representation
    (`\label{eq:m-range}`): `iUnion_clippedPowerCell`,
    `IsUnitSquareDiskPacking.disjoint_interior_clippedPowerCell`,
    `IsUnitSquareDiskPacking.aeDisjoint_clippedPowerCell`,
    `IsUnitSquareDiskPacking.sum_volume_real_clippedPowerCell`,
    `clippedPowerCell_eq_iInter_halfPlane`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Function MeasureTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### Unit-square convexity, compactness, and wall half-planes -/

section UnitSquareGeometry

/-- Inner product of `planarPoint u v` with a planar vector `x` in coordinates. -/
@[simp, grind =]
lemma inner_planarPoint_left (u v : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarPoint u v, x⟫ = u * x 0 + v * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Inner product of a planar vector `x` with `planarPoint u v` in coordinates. -/
@[simp, grind =]
lemma inner_planarPoint_right (x : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ⟪x, planarPoint u v⟫ = x 0 * u + x 1 * v := by
  rw [real_inner_comm, inner_planarPoint_left]
  ring

/-- Squared norm of `planarPoint u v`. -/
@[simp, grind =]
lemma norm_planarPoint_sq (u v : ℝ) : ‖planarPoint u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The unit coordinate square $[0, 1]^2$ is convex. -/
theorem convex_unitCoordSquare : Convex ℝ unitCoordSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCoordSquare_iff] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [h0, h1]
  exact ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab, convex_Icc 0 1 hx.2 hy.2 ha hb hab⟩

/-- The unit coordinate square $[0, 1]^2$ is metrically bounded. -/
theorem isBounded_unitCoordSquare : Bornology.IsBounded unitCoordSquare := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun p hp ↦ ?_
  rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc] at hp
  rw [Metric.mem_closedBall]
  have hsq : dist p 0 ^ 2 ≤ 2 ^ 2 := by
    rw [dist_sq_eq]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h0, h1]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  nlinarith [dist_nonneg (x := p) (y := (0 : EuclideanSpace ℝ (Fin 2)))]

/-- The unit coordinate square $[0, 1]^2$ is compact. -/
theorem isCompact_unitCoordSquare : IsCompact unitCoordSquare :=
  Metric.isCompact_of_isClosed_isBounded isClosed_unitCoordSquare isBounded_unitCoordSquare

/-- Outward unit normal vectors for the four boundary walls of $[0, 1]^2$, indexed counterclockwise
from the bottom wall: `0` $= (0, -1)$, `1` $= (1, 0)$, `2` $= (0, 1)$, `3` $= (-1, 0)$. -/
def unitSquareWallNormal : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint 0 (-1)
  | 1 => planarPoint 1 0
  | 2 => planarPoint 0 1
  | 3 => planarPoint (-1) 0

/-- Definitional unfolding of `unitSquareWallNormal`. -/
lemma unitSquareWallNormal_def (w : Fin 4) :
    unitSquareWallNormal w =
      match w with
      | 0 => planarPoint 0 (-1)
      | 1 => planarPoint 1 0
      | 2 => planarPoint 0 1
      | 3 => planarPoint (-1) 0 := by
  rfl

@[simp, grind =]
lemma unitSquareWallNormal_zero : unitSquareWallNormal 0 = planarPoint 0 (-1) := by rfl

@[simp, grind =]
lemma unitSquareWallNormal_one : unitSquareWallNormal 1 = planarPoint 1 0 := by rfl

@[simp, grind =]
lemma unitSquareWallNormal_two : unitSquareWallNormal 2 = planarPoint 0 1 := by rfl

@[simp, grind =]
lemma unitSquareWallNormal_three : unitSquareWallNormal 3 = planarPoint (-1) 0 := by rfl

/-- Every boundary wall normal of $[0, 1]^2$ has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_unitSquareWallNormal (w : Fin 4) : ‖unitSquareWallNormal w‖ = 1 := by
  have hsq : ‖unitSquareWallNormal w‖ ^ 2 = 1 := by
    fin_cases w <;> simp [unitSquareWallNormal_def]
  nlinarith [norm_nonneg (unitSquareWallNormal w)]

/-- Every boundary wall normal of $[0, 1]^2$ is nonzero. -/
theorem unitSquareWallNormal_ne_zero (w : Fin 4) : unitSquareWallNormal w ≠ 0 := by
  intro h
  have hn := norm_unitSquareWallNormal w
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Right-hand constants for the four wall half-planes $\langle n_w, x \rangle \le b_w$ cutting out
$[0, 1]^2$: `0` $\mapsto 0$ ($y \ge 0$), `1` $\mapsto 1$ ($x \le 1$), `2` $\mapsto 1$ ($y \le 1$),
`3` $\mapsto 0$ ($x \ge 0$). -/
def unitSquareWallRhs : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0

/-- Definitional unfolding of `unitSquareWallRhs`. -/
lemma unitSquareWallRhs_def (w : Fin 4) :
    unitSquareWallRhs w =
      match w with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | 3 => 0 := by
  rfl

@[simp, grind =]
lemma unitSquareWallRhs_zero : unitSquareWallRhs 0 = 0 := by rfl

@[simp, grind =]
lemma unitSquareWallRhs_one : unitSquareWallRhs 1 = 1 := by rfl

@[simp, grind =]
lemma unitSquareWallRhs_two : unitSquareWallRhs 2 = 1 := by rfl

@[simp, grind =]
lemma unitSquareWallRhs_three : unitSquareWallRhs 3 = 0 := by rfl

/-- The unit square $[0, 1]^2$ is the intersection of its four supporting closed wall
half-planes. -/
theorem unitCoordSquare_eq_iInter_halfPlane :
    unitCoordSquare =
      ⋂ w : Fin 4, {x : EuclideanSpace ℝ (Fin 2) |
        ⟪unitSquareWallNormal w, x⟫ ≤ unitSquareWallRhs w} := by
  ext x
  rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc, Set.mem_iInter]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ w
    fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Set.mem_ofPred_eq,
      unitSquareWallNormal_zero, unitSquareWallNormal_one, unitSquareWallNormal_two,
      unitSquareWallNormal_three, unitSquareWallRhs_zero, unitSquareWallRhs_one,
      unitSquareWallRhs_two, unitSquareWallRhs_three, inner_planarPoint_left] <;> linarith
  · intro hw
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    simp only [Set.mem_ofPred_eq, unitSquareWallNormal_zero, unitSquareWallNormal_one,
      unitSquareWallNormal_two, unitSquareWallNormal_three, unitSquareWallRhs_zero,
      unitSquareWallRhs_one, unitSquareWallRhs_two, unitSquareWallRhs_three,
      inner_planarPoint_left] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For $r \ge 0$, a closed disk $\overline{B}(p, r)$ is contained in $[0, 1]^2$ if and only if its
center coordinates satisfy the four wall inequalities $r \le p_0$, $r \le 1 - p_0$, $r \le p_1$,
and $r \le 1 - p_1$. -/
theorem closedBall_subset_unitCoordSquare_iff {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) :
    Metric.closedBall p r ⊆ unitCoordSquare ↔
      r ≤ p 0 ∧ r ≤ 1 - p 0 ∧ r ≤ p 1 ∧ r ≤ 1 - p 1 := by
  constructor
  · intro hsub
    have hmem : ∀ u v : ℝ, (u - p 0) ^ 2 + (v - p 1) ^ 2 = r ^ 2 →
        planarPoint u v ∈ unitCoordSquare := by
      intro u v huv
      apply hsub
      rw [Metric.mem_closedBall]
      have hdsq : dist (planarPoint u v) p ^ 2 = r ^ 2 := by
        rw [dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one, huv]
      nlinarith [dist_nonneg (x := planarPoint u v) (y := p)]
    have hL := (mem_unitCoordSquare_iff.mp (hmem (p 0 - r) (p 1) (by ring))).1.1
    have hR := (mem_unitCoordSquare_iff.mp (hmem (p 0 + r) (p 1) (by ring))).1.2
    have hB := (mem_unitCoordSquare_iff.mp (hmem (p 0) (p 1 - r) (by ring))).2.1
    have hT := (mem_unitCoordSquare_iff.mp (hmem (p 0) (p 1 + r) (by ring))).2.2
    simp only [planarPoint_apply_zero, planarPoint_apply_one] at hL hR hB hT
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩ q hq
    rw [Metric.mem_closedBall] at hq
    have hdsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≤ r ^ 2 := by
      rw [← dist_sq_eq]
      exact pow_le_pow_left₀ dist_nonneg hq 2
    have hq0 : |q 0 - p 0| ≤ r := by
      have : |q 0 - p 0| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (q 1 - p 1)]
      nlinarith [abs_nonneg (q 0 - p 0)]
    have hq1 : |q 1 - p 1| ≤ r := by
      have : |q 1 - p 1| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (q 0 - p 0)]
      nlinarith [abs_nonneg (q 1 - p 1)]
    rw [abs_le] at hq0 hq1
    rw [mem_unitCoordSquare_iff, mem_Icc, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end UnitSquareGeometry

/-! ### Variable-radius disk packings in $[0, 1]^2$ -/

section DiskPacking

private lemma disjoint_ball_iff_add_le_dist {x y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Disjoint (Metric.ball x a) (Metric.ball y b) ↔ a + b ≤ dist x y := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    by_cases hxy : x = y
    · subst hxy
      exact Set.disjoint_left.mp hdisj (Metric.mem_ball_self ha) (Metric.mem_ball_self hb)
    · set d := dist x y
      have hd_pos : 0 < d := dist_pos.mpr hxy
      have hmax_lt_min : max 0 (d - b) < min d a := by
        rw [lt_min_iff]
        exact ⟨max_lt hd_pos (by linarith), max_lt ha (by linarith)⟩
      let s := (max 0 (d - b) + min d a) / 2
      have hs_gt : max 0 (d - b) < s := by dsimp [s]; linarith
      have hs_lt : s < min d a := by dsimp [s]; linarith
      have hs_pos : 0 < s := lt_of_le_of_lt (le_max_left 0 (d - b)) hs_gt
      have hs_lt_d : s < d := lt_of_lt_of_le hs_lt (min_le_left d a)
      have hs_lt_a : s < a := lt_of_lt_of_le hs_lt (min_le_right d a)
      have hsub_lt_b : d - s < b := by
        have hdb : d - b ≤ max 0 (d - b) := le_max_right 0 (d - b)
        linarith
      let w : EuclideanSpace ℝ (Fin 2) := x + (s / d) • (y - x)
      have hw_x : w ∈ Metric.ball x a := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - x = (s / d) • (y - x) := add_sub_cancel_left x _
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos.le hd_pos.le),
          ← dist_eq_norm, dist_comm y x, div_mul_cancel₀ _ hd_pos.ne']
        exact hs_lt_a
      have hw_y : w ∈ Metric.ball y b := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - y = -(((d - s) / d) • (y - x)) := by
          have hcoef : s / d - 1 = -((d - s) / d) := by
            field_simp [hd_pos.ne']
            ring
          calc w - y = (s / d) • (y - x) - (1 : ℝ) • (y - x) := by dsimp [w]; rw [one_smul]; abel
            _ = (s / d - 1) • (y - x) := (sub_smul (s / d) 1 (y - x)).symm
            _ = -(((d - s) / d) • (y - x)) := by rw [hcoef, neg_smul]
        have hds_nonneg : 0 ≤ (d - s) / d := div_nonneg (by linarith) hd_pos.le
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hds_nonneg,
          ← dist_eq_norm, dist_comm y x, div_mul_cancel₀ _ hd_pos.ne']
        exact hsub_lt_b
      exact Set.disjoint_left.mp hdisj hw_x hw_y
  · intro hle
    exact Metric.ball_disjoint_ball hle

/-- A family of $n$ positive-radius closed disks $\overline{B}(z_i, r_i) \subseteq [0, 1]^2$ whose
interiors are pairwise disjoint. -/
def IsUnitSquareDiskPacking {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    Prop :=
  (∀ i, 0 < r i) ∧
    (∀ i, Metric.closedBall (z i) (r i) ⊆ unitCoordSquare) ∧
    Pairwise (fun i j ↦
      Disjoint (interior (Metric.closedBall (z i) (r i)))
        (interior (Metric.closedBall (z j) (r j))))

/-- Definitional unfolding of `IsUnitSquareDiskPacking`. -/
lemma isUnitSquareDiskPacking_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) :
    IsUnitSquareDiskPacking z r =
      ((∀ i, 0 < r i) ∧
        (∀ i, Metric.closedBall (z i) (r i) ⊆ unitCoordSquare) ∧
        Pairwise (fun i j ↦
          Disjoint (interior (Metric.closedBall (z i) (r i)))
            (interior (Metric.closedBall (z j) (r j))))) := by
  rfl

/-- Equivalence characterization of `IsUnitSquareDiskPacking`. -/
@[simp, grind =]
lemma isUnitSquareDiskPacking_iff {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin n → ℝ} :
    IsUnitSquareDiskPacking z r ↔
      (∀ i, 0 < r i) ∧
        (∀ i, Metric.closedBall (z i) (r i) ⊆ unitCoordSquare) ∧
        Pairwise (fun i j ↦
          Disjoint (interior (Metric.closedBall (z i) (r i)))
            (interior (Metric.closedBall (z j) (r j)))) :=
  Iff.rfl

/-- Every disk in a unit-square disk packing has positive radius. -/
theorem IsUnitSquareDiskPacking.radius_pos {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin n → ℝ} (h : IsUnitSquareDiskPacking z r) (i : Fin n) : 0 < r i :=
  h.1 i

/-- Every disk in a unit-square disk packing has nonnegative radius. -/
theorem IsUnitSquareDiskPacking.radius_nonneg {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin n → ℝ} (h : IsUnitSquareDiskPacking z r) (i : Fin n) : 0 ≤ r i :=
  (h.radius_pos i).le

/-- Every closed disk in a unit-square disk packing is contained in `unitCoordSquare`. -/
theorem IsUnitSquareDiskPacking.closedBall_subset {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Metric.closedBall (z i) (r i) ⊆ unitCoordSquare :=
  h.2.1 i

/-- Every disk center in a unit-square disk packing lies in `unitCoordSquare`. -/
theorem IsUnitSquareDiskPacking.center_mem_unitCoordSquare {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    z i ∈ unitCoordSquare :=
  h.closedBall_subset i (Metric.mem_closedBall_self (h.radius_nonneg i))

/-- The interiors of distinct closed disks in a unit-square disk packing are disjoint. -/
theorem IsUnitSquareDiskPacking.pairwise_disjoint_interior {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Pairwise (fun i j ↦
      Disjoint (interior (Metric.closedBall (z i) (r i)))
        (interior (Metric.closedBall (z j) (r j)))) :=
  h.2.2

/-- Characterization of `IsUnitSquareDiskPacking` using pairwise disjointness of
open disks `Metric.ball (z i) (r i)`. -/
theorem isUnitSquareDiskPacking_iff_disjoint_ball {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} :
    IsUnitSquareDiskPacking z r ↔
      (∀ i, 0 < r i) ∧
        (∀ i, Metric.closedBall (z i) (r i) ⊆ unitCoordSquare) ∧
        Pairwise (fun i j ↦
          Disjoint (Metric.ball (z i) (r i)) (Metric.ball (z j) (r j))) := by
  rw [isUnitSquareDiskPacking_iff]
  refine and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ?_
  dsimp only
  rw [interior_closedBall (z i) (hr i).ne', interior_closedBall (z j) (hr j).ne']

/-- Open disks in a unit-square disk packing are pairwise disjoint. -/
theorem IsUnitSquareDiskPacking.pairwise_disjoint_ball {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Pairwise (fun i j ↦ Disjoint (Metric.ball (z i) (r i)) (Metric.ball (z j) (r j))) :=
  (isUnitSquareDiskPacking_iff_disjoint_ball.mp h).2.2

/-- Distinct open disks in a unit-square disk packing are disjoint. -/
theorem IsUnitSquareDiskPacking.disjoint_ball {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Metric.ball (z i) (r i)) (Metric.ball (z j) (r j)) :=
  h.pairwise_disjoint_ball hij

/-- Metric center-separation characterization of `IsUnitSquareDiskPacking`:
distinct centers satisfy $r_i + r_j \le d(z_i, z_j)$. -/
theorem isUnitSquareDiskPacking_iff_dist {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} :
    IsUnitSquareDiskPacking z r ↔
      (∀ i, 0 < r i) ∧
        (∀ i, Metric.closedBall (z i) (r i) ⊆ unitCoordSquare) ∧
        Pairwise (fun i j ↦ r i + r j ≤ dist (z i) (z j)) := by
  rw [isUnitSquareDiskPacking_iff_disjoint_ball]
  refine and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ?_
  exact disjoint_ball_iff_add_le_dist (hr i) (hr j)

/-- Pairwise center-separation inequality $r_i + r_j \le d(z_i, z_j)$ for a unit-square disk
packing. -/
theorem IsUnitSquareDiskPacking.pairwise_add_radius_le_dist {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Pairwise (fun i j ↦ r i + r j ≤ dist (z i) (z j)) :=
  (isUnitSquareDiskPacking_iff_dist.mp h).2.2

/-- For $i \ne j$ in a unit-square disk packing, $r_i + r_j \le d(z_i, z_j)$. -/
theorem IsUnitSquareDiskPacking.add_radius_le_dist {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    r i + r j ≤ dist (z i) (z j) :=
  h.pairwise_add_radius_le_dist hij

/-- Exact polynomial coordinate characterization of `IsUnitSquareDiskPacking`
via the four linear wall inequalities and pairwise squared-distance non-overlap inequalities. -/
theorem isUnitSquareDiskPacking_iff_coord {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} :
    IsUnitSquareDiskPacking z r ↔
      (∀ i, 0 < r i) ∧
        (∀ i, r i ≤ z i 0 ∧ r i ≤ 1 - z i 0 ∧ r i ≤ z i 1 ∧ r i ≤ 1 - z i 1) ∧
        Pairwise (fun i j ↦
          (r i + r j) ^ 2 ≤ (z i 0 - z j 0) ^ 2 + (z i 1 - z j 1) ^ 2) := by
  rw [isUnitSquareDiskPacking_iff_dist]
  refine and_congr_right fun hr ↦ and_congr ?_ ?_
  · exact forall_congr' fun i ↦ closedBall_subset_unitCoordSquare_iff (hr i).le
  · refine forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ?_
    dsimp only
    rw [← sq_le_sq₀ (by linarith [hr i, hr j]) dist_nonneg, dist_sq_eq]

/-- Coordinate wall bounds for the $i$-th disk of a unit-square disk packing. -/
theorem IsUnitSquareDiskPacking.wall_le {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    r i ≤ z i 0 ∧ r i ≤ 1 - z i 0 ∧ r i ≤ z i 1 ∧ r i ≤ 1 - z i 1 :=
  (isUnitSquareDiskPacking_iff_coord.mp h).2.1 i

/-- Coordinate non-overlap inequality for distinct disks in a unit-square disk packing. -/
theorem IsUnitSquareDiskPacking.sq_add_radius_le_coord {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    (r i + r j) ^ 2 ≤ (z i 0 - z j 0) ^ 2 + (z i 1 - z j 1) ^ 2 :=
  (isUnitSquareDiskPacking_iff_coord.mp h).2.2 hij

/-- Every disk in a unit-square disk packing has radius at most $1 / 2$. -/
theorem IsUnitSquareDiskPacking.radius_le_half {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    r i ≤ 1 / 2 := by
  obtain ⟨hx0, hx1, _, _⟩ := h.wall_le i
  linarith

/-- Distinct disks in a unit-square disk packing have distinct centers. -/
theorem IsUnitSquareDiskPacking.center_ne_of_ne {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    z i ≠ z j := by
  intro heq
  have hsep := h.add_radius_le_dist hij
  rw [heq, dist_self] at hsep
  linarith [h.radius_pos i, h.radius_pos j]

/-- The center map $z : \mathrm{Fin}\,n \to \mathbb{R}^2$ of a unit-square disk packing is
injective. -/
theorem IsUnitSquareDiskPacking.injective_center {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Function.Injective z :=
  fun _ _ heq ↦ by_contra fun hij ↦ h.center_ne_of_ne hij heq

/-- A strict unit-square disk packing: all radii are positive and all four wall inequalities and
pairwise center-separation inequalities hold strictly. -/
def IsStrictUnitSquareDiskPacking {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧
    (∀ i, r i < z i 0 ∧ r i < 1 - z i 0 ∧ r i < z i 1 ∧ r i < 1 - z i 1) ∧
    Pairwise (fun i j ↦
      (r i + r j) ^ 2 < (z i 0 - z j 0) ^ 2 + (z i 1 - z j 1) ^ 2)

/-- Definitional unfolding of `IsStrictUnitSquareDiskPacking`. -/
lemma isStrictUnitSquareDiskPacking_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) :
    IsStrictUnitSquareDiskPacking z r =
      ((∀ i, 0 < r i) ∧
        (∀ i, r i < z i 0 ∧ r i < 1 - z i 0 ∧ r i < z i 1 ∧ r i < 1 - z i 1) ∧
        Pairwise (fun i j ↦
          (r i + r j) ^ 2 < (z i 0 - z j 0) ^ 2 + (z i 1 - z j 1) ^ 2)) := by
  rfl

/-- Equivalence characterization of `IsStrictUnitSquareDiskPacking`. -/
@[simp, grind =]
lemma isStrictUnitSquareDiskPacking_iff {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin n → ℝ} :
    IsStrictUnitSquareDiskPacking z r ↔
      (∀ i, 0 < r i) ∧
        (∀ i, r i < z i 0 ∧ r i < 1 - z i 0 ∧ r i < z i 1 ∧ r i < 1 - z i 1) ∧
        Pairwise (fun i j ↦
          (r i + r j) ^ 2 < (z i 0 - z j 0) ^ 2 + (z i 1 - z j 1) ^ 2) :=
  Iff.rfl

/-- Every strict unit-square disk packing is a unit-square disk packing. -/
theorem IsStrictUnitSquareDiskPacking.isUnitSquareDiskPacking {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsStrictUnitSquareDiskPacking z r) :
    IsUnitSquareDiskPacking z r := by
  rw [isUnitSquareDiskPacking_iff_coord]
  exact ⟨h.1, fun i ↦ ⟨(h.2.1 i).1.le, (h.2.1 i).2.1.le, (h.2.1 i).2.2.1.le, (h.2.1 i).2.2.2.le⟩,
    fun i j hij ↦ (h.2.2 hij).le⟩

/-- In a strict unit-square disk packing, distinct centers satisfy $r_i + r_j < d(z_i, z_j)$. -/
theorem IsStrictUnitSquareDiskPacking.add_radius_lt_dist {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsStrictUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    r i + r j < dist (z i) (z j) := by
  rw [← sq_lt_sq₀ (by linarith [h.1 i, h.1 j]) dist_nonneg, dist_sq_eq]
  exact h.2.2 hij

/-- The set of strict unit-square disk packings is open in the configuration space
$(\mathrm{Fin}\,n \to \mathbb{R}^2) \times (\mathrm{Fin}\,n \to \mathbb{R})$. -/
theorem isOpen_setOf_isStrictUnitSquareDiskPacking (n : ℕ) :
    IsOpen {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) |
      IsStrictUnitSquareDiskPacking p.1 p.2} := by
  have hcz : ∀ (i : Fin n) (c : Fin 2),
      Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) ↦ p.1 i c) :=
    fun i c ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) c).comp
      ((continuous_apply i).comp continuous_fst)
  have hcr : ∀ i : Fin n,
      Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) ↦ p.2 i) :=
    fun i ↦ (continuous_apply i).comp continuous_snd
  have heq : {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) |
      IsStrictUnitSquareDiskPacking p.1 p.2} =
      (⋂ i : Fin n, {p | 0 < p.2 i}) ∩
        ((⋂ i : Fin n,
          {p | p.2 i < p.1 i 0} ∩ {p | p.2 i < 1 - p.1 i 0} ∩
            {p | p.2 i < p.1 i 1} ∩ {p | p.2 i < 1 - p.1 i 1}) ∩
          ⋂ i : Fin n, ⋂ j : {j : Fin n // i ≠ j},
            {p | (p.2 i + p.2 j.1) ^ 2 <
              (p.1 i 0 - p.1 j.1 0) ^ 2 + (p.1 i 1 - p.1 j.1 1) ^ 2}) := by
    ext p
    simp only [Set.mem_ofPred_eq, isStrictUnitSquareDiskPacking_iff, Pairwise, Set.mem_inter_iff,
      Set.mem_iInter, Subtype.forall, and_assoc]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcr i)).inter ?_
  refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ ?_)
  · exact (((isOpen_lt (hcr i) (hcz i 0)).inter
      (isOpen_lt (hcr i) (continuous_const.sub (hcz i 0)))).inter
      (isOpen_lt (hcr i) (hcz i 1))).inter
      (isOpen_lt (hcr i) (continuous_const.sub (hcz i 1)))
  · exact isOpen_lt (((hcr i).add (hcr j.1)).pow 2)
      ((((hcz i 0).sub (hcz j.1 0)).pow 2).add (((hcz i 1).sub (hcz j.1 1)).pow 2))

/-- Quantitative wall-clearance slack of $\varepsilon r_i$ obtained by rescaling radii to
$(1 - \varepsilon) \cdot r$. -/
theorem IsUnitSquareDiskPacking.wall_slack_smul {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (ε : ℝ) (i : Fin n) :
    ((1 - ε) • r) i + ε * r i ≤ z i 0 ∧
      ((1 - ε) • r) i + ε * r i ≤ 1 - z i 0 ∧
      ((1 - ε) • r) i + ε * r i ≤ z i 1 ∧
      ((1 - ε) • r) i + ε * r i ≤ 1 - z i 1 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := h.wall_le i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Quantitative pair-separation slack of $\varepsilon (r_i + r_j)$ obtained by rescaling radii to
$(1 - \varepsilon) \cdot r$. -/
theorem IsUnitSquareDiskPacking.dist_slack_smul {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    ((1 - ε) • r) i + ((1 - ε) • r) j + ε * (r i + r j) ≤ dist (z i) (z j) := by
  have hsep := h.add_radius_le_dist hij
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Uniformly shrinking all radii of a unit-square disk packing by $1 - \varepsilon$ with
$0 < \varepsilon < 1$ produces a strict unit-square disk packing. -/
theorem IsUnitSquareDiskPacking.isStrictUnitSquareDiskPacking_smul {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsStrictUnitSquareDiskPacking z ((1 - ε) • r) := by
  refine ⟨fun i ↦ mul_pos (by linarith) (h.radius_pos i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := h.wall_slack_smul ε i
    have hpos : 0 < ε * r i := mul_pos hε₀ (h.radius_pos i)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hslack := h.dist_slack_smul ε hij
    have hpos : 0 < ε * (r i + r j) := mul_pos hε₀ (add_pos (h.radius_pos i) (h.radius_pos j))
    have hsum_nonneg : 0 ≤ ((1 - ε) • r) i + ((1 - ε) • r) j := by
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [h.radius_pos i, h.radius_pos j]
    dsimp only
    rw [← dist_sq_eq, sq_lt_sq₀ hsum_nonneg dist_nonneg]
    linarith

/-- For every $n \in \mathbb{N}$, there exists a strict unit-square disk packing of $n$ disks
placed along the horizontal midline $y = 1 / 2$. -/
theorem exists_isStrictUnitSquareDiskPacking (n : ℕ) :
    ∃ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
      IsStrictUnitSquareDiskPacking z r := by
  let D : ℝ := (n : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD_pos : 0 < D := by linarith
  let z : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ planarPoint ((2 * (k : ℝ) + 1) / (2 * D)) (1 / 2)
  let r : Fin n → ℝ := fun _ ↦ 1 / (4 * D)
  refine ⟨z, r, fun _ ↦ by positivity, fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · have hk_nonneg : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg k
    have hk_lt : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    simp only [z, r, planarPoint_apply_zero, planarPoint_apply_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hk_nonneg hD_pos.le]
    · have hsum_eq :
          1 / (4 * D) + (2 * (k : ℝ) + 1) / (2 * D) = (4 * (k : ℝ) + 3) / (4 * D) := by
        field_simp [hD_pos.ne']
        ring
      rw [lt_sub_iff_add_lt, hsum_eq, div_lt_one (by positivity)]
      dsimp [D]
      linarith
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
  · dsimp only
    simp only [z, r, planarPoint_apply_zero, planarPoint_apply_one, sub_self]
    have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    have hdiff_sq : (1 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    have hlhs : (1 / (4 * D) + 1 / (4 * D)) ^ 2 = 1 / (4 * D ^ 2) := by
      field_simp [hD_pos.ne']
      ring
    have hrhs :
        ((2 * (i : ℝ) + 1) / (2 * D) - (2 * (j : ℝ) + 1) / (2 * D)) ^ 2 + 0 ^ 2 =
          (4 * ((i : ℝ) - (j : ℝ)) ^ 2) / (4 * D ^ 2) := by
      field_simp [hD_pos.ne']
      ring
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- For every $n \in \mathbb{N}$, there exists a unit-square disk packing of $n$ disks. -/
theorem exists_isUnitSquareDiskPacking (n : ℕ) :
    ∃ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
      IsUnitSquareDiskPacking z r := by
  obtain ⟨z, r, h⟩ := exists_isStrictUnitSquareDiskPacking n
  exact ⟨z, r, h.isUnitSquareDiskPacking⟩

end DiskPacking

/-! ### Sum of radii, supremum $S_n$, and elementary Cauchy--Schwarz area bound -/

section RadiiSumAndAreaBound

/-- Total sum of radii $S(\mathcal{D}) = \sum_{i = 1}^n r_i$ of an $n$-disk configuration. -/
def radiiSum {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  ∑ i, r i

/-- Definitional unfolding of `radiiSum`. -/
lemma radiiSum_def {n : ℕ} (r : Fin n → ℝ) : radiiSum r = ∑ i, r i := by rfl

/-- Evaluation of `radiiSum` as a finite sum over `Fin n`. -/
@[simp, grind =]
lemma radiiSum_apply {n : ℕ} (r : Fin n → ℝ) : radiiSum r = ∑ i, r i := by rfl

/-- Homogeneous scaling of `radiiSum`. -/
theorem radiiSum_smul {n : ℕ} (c : ℝ) (r : Fin n → ℝ) :
    radiiSum (c • r) = c * radiiSum r := by
  simp [Finset.mul_sum]

/-- Continuity of `radiiSum` on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem continuous_radiiSum (n : ℕ) : Continuous (radiiSum (n := n)) := by
  have heq : radiiSum (n := n) = fun r : Fin n → ℝ ↦ ∑ i ∈ Finset.univ, r i := rfl
  rw [heq]
  refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact continuous_add.comp' ((continuous_apply i).prodMk ih)

/-- The sum of radii of any unit-square disk packing is nonnegative. -/
theorem IsUnitSquareDiskPacking.radiiSum_nonneg {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    0 ≤ radiiSum r :=
  Finset.sum_nonneg fun i _ ↦ h.radius_nonneg i

/-- For $n \ge 1$, the sum of radii of any unit-square disk packing is strictly positive. -/
theorem IsUnitSquareDiskPacking.radiiSum_pos {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hn : 1 ≤ n) :
    0 < radiiSum r := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.univ_nonempty
  exact Finset.sum_pos (fun i _ ↦ h.radius_pos i) hne

/-- Set of achievable radii sums $\sum_{i = 1}^n r_i$ over all unit-square $n$-disk packings. -/
def radiiSumSet (n : ℕ) : Set ℝ :=
  {s : ℝ | ∃ z r, IsUnitSquareDiskPacking (n := n) z r ∧ radiiSum r = s}

/-- Definitional unfolding of `radiiSumSet`. -/
lemma radiiSumSet_def (n : ℕ) :
    radiiSumSet n = {s : ℝ | ∃ z r, IsUnitSquareDiskPacking (n := n) z r ∧ radiiSum r = s} := by
  rfl

/-- Membership characterization for `radiiSumSet`. -/
@[simp, grind =]
lemma mem_radiiSumSet_iff {n : ℕ} {s : ℝ} :
    s ∈ radiiSumSet n ↔ ∃ z r, IsUnitSquareDiskPacking (n := n) z r ∧ radiiSum r = s :=
  Iff.rfl

/-- The sum of radii of any feasible $n$-disk packing belongs to `radiiSumSet n`. -/
theorem IsUnitSquareDiskPacking.radiiSum_mem_radiiSumSet {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    radiiSum r ∈ radiiSumSet n :=
  ⟨z, r, h, rfl⟩

/-- `radiiSumSet n` is nonempty for every $n \in \mathbb{N}$. -/
theorem radiiSumSet_nonempty (n : ℕ) : (radiiSumSet n).Nonempty := by
  obtain ⟨z, r, h⟩ := exists_isUnitSquareDiskPacking n
  exact ⟨radiiSum r, h.radiiSum_mem_radiiSumSet⟩

/-- Supremum $S_n = \sup_{\mathcal{D}} \sum_{i = 1}^n r_i$ of the sum of radii over all unit-square
$n$-disk packings. -/
noncomputable def maxRadiiSum (n : ℕ) : ℝ :=
  sSup (radiiSumSet n)

/-- Definitional unfolding of `maxRadiiSum`. -/
lemma maxRadiiSum_def (n : ℕ) : maxRadiiSum n = sSup (radiiSumSet n) := by rfl

/-- **Area bound for unit-square disk packings**: pairwise disjointness of the open disks inside
$[0, 1]^2$ yields $\pi \sum_{i = 1}^n r_i^2 \le 1$. -/
theorem IsUnitSquareDiskPacking.pi_mul_sum_sq_le_one {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Real.pi * ∑ i, (r i) ^ 2 ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ Metric.ball (z i) (r i)) :=
    fun _ _ _ _ hij ↦ h.disjoint_ball hij
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Metric.ball (z i) (r i)) ⊆
      unitCoordSquare := by
    intro x hx
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    exact h.closedBall_subset i (Metric.ball_subset_closedBall hxi)
  have hvol_le : (∑ i ∈ (Finset.univ : Finset (Fin n)),
      volume (Metric.ball (z i) (r i))) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
      ← volume_unitCoordSquare]
    exact measure_mono hsub
  have hvol_eq : (∑ i ∈ (Finset.univ : Finset (Fin n)),
      volume (Metric.ball (z i) (r i))) =
        ENNReal.ofReal (Real.pi * ∑ i : Fin n, (r i) ^ 2) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (h.radius_nonneg i),
      ← ENNReal.ofReal_mul (sq_nonneg (r i)), mul_comm]
  rw [hvol_eq, ← ENNReal.ofReal_one] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hvol_le

/-- **Elementary Cauchy--Schwarz area upper bound**: every unit-square $n$-disk packing satisfies
$\sum_{i = 1}^n r_i \le \sqrt{n / \pi}$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_sqrt_div_pi {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    radiiSum r ≤ Real.sqrt ((n : ℝ) / Real.pi) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ Real.pi_pos]
  have hcs : (∑ i : Fin n, r i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (r i) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n ↦ (1 : ℝ)) r
    simpa using h1
  have harea := h.pi_mul_sum_sq_le_one
  calc
    (radiiSum r) ^ 2 * Real.pi
      = Real.pi * (∑ i : Fin n, r i) ^ 2 := by rw [radiiSum_def, mul_comm]
    _ ≤ Real.pi * ((n : ℝ) * ∑ i : Fin n, (r i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs Real.pi_pos.le
    _ = (n : ℝ) * (Real.pi * ∑ i : Fin n, (r i) ^ 2) := by ring
    _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left harea (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

/-- `radiiSumSet n` is bounded above for every $n \in \mathbb{N}$. -/
theorem bddAbove_radiiSumSet (n : ℕ) : BddAbove (radiiSumSet n) :=
  ⟨Real.sqrt ((n : ℝ) / Real.pi), by
    rintro s ⟨z, r, h, rfl⟩
    exact h.radiiSum_le_sqrt_div_pi⟩

/-- Every feasible unit-square $n$-disk packing has sum of radii at most `maxRadiiSum n`. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_maxRadiiSum {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    radiiSum r ≤ maxRadiiSum n :=
  le_csSup (bddAbove_radiiSumSet n) h.radiiSum_mem_radiiSumSet

/-- Universal upper-bound characterization of `maxRadiiSum`: $S_n \le B$ if and
only if every unit-square $n$-disk packing has sum of radii at most $B$. -/
theorem maxRadiiSum_le_iff {n : ℕ} {B : ℝ} :
    maxRadiiSum n ≤ B ↔
      ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
        IsUnitSquareDiskPacking z r → radiiSum r ≤ B := by
  rw [maxRadiiSum_def, csSup_le_iff (bddAbove_radiiSumSet n) (radiiSumSet_nonempty n)]
  constructor
  · intro h z r hpack
    exact h (radiiSum r) hpack.radiiSum_mem_radiiSumSet
  · rintro h s ⟨z, r, hpack, rfl⟩
    exact h z r hpack

/-- **Elementary area upper bound on $S_n$**: $S_n \le \sqrt{n / \pi}$ for every
$n \in \mathbb{N}$. -/
theorem maxRadiiSum_le_sqrt_div_pi (n : ℕ) :
    maxRadiiSum n ≤ Real.sqrt ((n : ℝ) / Real.pi) :=
  maxRadiiSum_le_iff.mpr fun _ _ h ↦ h.radiiSum_le_sqrt_div_pi

/-- `maxRadiiSum n` is nonnegative for every $n \in \mathbb{N}$. -/
theorem maxRadiiSum_nonneg (n : ℕ) : 0 ≤ maxRadiiSum n := by
  obtain ⟨z, r, h⟩ := exists_isUnitSquareDiskPacking n
  exact h.radiiSum_nonneg.trans h.radiiSum_le_maxRadiiSum

/-- For $n \ge 1$, `maxRadiiSum n` is strictly positive. -/
theorem maxRadiiSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < maxRadiiSum n := by
  obtain ⟨z, r, h⟩ := exists_isUnitSquareDiskPacking n
  exact (h.radiiSum_pos hn).trans_le h.radiiSum_le_maxRadiiSum

end RadiiSumAndAreaBound

/-! ### Certified benchmark constants $L$ and $U$ for $n = 26$ -/

section BenchmarkConstants26

/-- Exact rational lower-bound sum of radii
$L = 2.63598308491760778318656948544348173039667679824847$ for $26$ variable-radius disks in the
unit square. -/
def lowerBound26Rat : ℚ :=
  263598308491760778318656948544348173039667679824847 / 10 ^ 50

/-- Definitional unfolding of `lowerBound26Rat`. -/
lemma lowerBound26Rat_def :
    lowerBound26Rat = 263598308491760778318656948544348173039667679824847 / 10 ^ 50 := by
  rfl

/-- Strict positivity of `lowerBound26Rat`. -/
theorem lowerBound26Rat_pos : 0 < lowerBound26Rat := by
  rw [lowerBound26Rat_def]
  positivity

/-- Real-valued lower-bound constant $L \in \mathbb{R}$ cast from `lowerBound26Rat`. -/
noncomputable def lowerBound26 : ℝ :=
  (lowerBound26Rat : ℝ)

/-- Definitional unfolding of `lowerBound26`. -/
lemma lowerBound26_def : lowerBound26 = (lowerBound26Rat : ℝ) := by rfl

/-- Strict positivity of `lowerBound26`. -/
theorem lowerBound26_pos : 0 < lowerBound26 := by
  rw [lowerBound26_def]
  exact_mod_cast lowerBound26Rat_pos

/-- Squared power-diagram upper-bound constant
$U^2 = \frac{2577}{2500} + \frac{11}{\sqrt{3}}$ for $26$ variable-radius disks in $[0, 1]^2$. -/
noncomputable def upperBound26Sq : ℝ :=
  2577 / 2500 + 11 / Real.sqrt 3

/-- Definitional unfolding of `upperBound26Sq`. -/
lemma upperBound26Sq_def : upperBound26Sq = 2577 / 2500 + 11 / Real.sqrt 3 := by rfl

/-- Strict positivity of `upperBound26Sq`. -/
theorem upperBound26Sq_pos : 0 < upperBound26Sq := by
  rw [upperBound26Sq_def]
  positivity

/-- Power-diagram upper-bound constant
$U = \sqrt{\frac{2577}{2500} + \frac{11}{\sqrt{3}}}$ for $26$ variable-radius disks in
$[0, 1]^2$. -/
noncomputable def upperBound26 : ℝ :=
  Real.sqrt upperBound26Sq

/-- Definitional unfolding of `upperBound26`. -/
lemma upperBound26_def : upperBound26 = Real.sqrt upperBound26Sq := by rfl

/-- Strict positivity of `upperBound26`. -/
theorem upperBound26_pos : 0 < upperBound26 := by
  rw [upperBound26_def]
  exact Real.sqrt_pos.mpr upperBound26Sq_pos

/-- Squaring `upperBound26` recovers `upperBound26Sq`. -/
@[simp, grind =]
theorem sq_upperBound26 : upperBound26 ^ 2 = upperBound26Sq := by
  rw [upperBound26_def, Real.sq_sqrt upperBound26Sq_pos.le]

/-- Strict ordering $L < U$ between the lower-bound and upper-bound benchmark constants for
$n = 26$. -/
theorem lowerBound26_lt_upperBound26 : lowerBound26 < upperBound26 := by
  have hL : lowerBound26 < 264 / 100 := by
    rw [lowerBound26_def, lowerBound26Rat_def]
    push_cast
    norm_num
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : 11 / (7 / 4 : ℝ) < 11 / Real.sqrt 3 :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsqrt3
  have hUsq : (264 / 100 : ℝ) ^ 2 < upperBound26Sq := by
    rw [upperBound26Sq_def]
    linarith
  have hU : (264 / 100 : ℝ) < upperBound26 := by
    rw [← sq_lt_sq₀ (by norm_num) upperBound26_pos.le, sq_upperBound26]
    exact hUsq
  exact hL.trans hU

end BenchmarkConstants26

/-! ### Clipped Laguerre power cells $P_i$ in the unit square -/

section ClippedPowerCells

private lemma volume_innerHyperplane_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (c : ℝ) :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 2) | ⟪v, x⟫ = c} = 0 := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let x₀ : EuclideanSpace ℝ (Fin 2) := (c / ‖v‖ ^ 2) • v
  have hx₀ : ⟪v, x₀⟫ = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hv_sq]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' x₀ K
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : x₀ + v ∈ S := htop ▸ AffineSubspace.mem_top ℝ _ (x₀ + v)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left] at hmem
    change ⟪v, v⟫ = 0 at hmem
    rw [real_inner_self_eq_norm_sq] at hmem
    exact hv_sq hmem
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ⟪v, x⟫ = c} =
      (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    change ⟪v, x⟫ = c ↔ ⟪v, x - x₀⟫ = 0
    rw [inner_sub_right, hx₀, sub_eq_zero]
  rw [hset]
  exact MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume S hS_ne_top

private lemma interior_innerHyperplane_eq_empty {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (c : ℝ) :
    interior {x : EuclideanSpace ℝ (Fin 2) | ⟪v, x⟫ = c} = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx_mem : ⟪v, x⟫ = c := interior_subset hx
  let t : ℝ := ε / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hv_pos)
  let y : EuclideanSpace ℝ (Fin 2) := x + t • v
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have heq : t * ‖v‖ = ε / 2 := by
      dsimp [t]
      field_simp [hv_pos.ne']
    linarith
  have hy_eq : ⟪v, y⟫ = c := hball hy_ball
  rw [inner_add_right, inner_smul_right, hx_mem, real_inner_self_eq_norm_sq] at hy_eq
  nlinarith [mul_pos ht_pos (sq_pos_of_pos hv_pos)]

/-- The $i$-th clipped Laguerre power cell
$P_i = Q \cap \{x \in \mathbb{R}^2 \mid \forall j,\,
\|x - z_i\|^2 - r_i^2 \le \|x - z_j\|^2 - r_j^2\}$ inside the unit coordinate square
$Q = [0, 1]^2$. -/
noncomputable def clippedPowerCell {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitCoordSquare ∩ Metric.powerCell z (fun j ↦ (r j) ^ 2) i

/-- Definitional unfolding of `clippedPowerCell`. -/
lemma clippedPowerCell_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ)
    (i : Fin n) :
    clippedPowerCell z r i = unitCoordSquare ∩ Metric.powerCell z (fun j ↦ (r j) ^ 2) i := by
  rfl

/-- Membership characterization of `clippedPowerCell`. -/
@[simp, grind =]
lemma mem_clippedPowerCell_iff {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin n → ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ clippedPowerCell z r i ↔
      x ∈ unitCoordSquare ∧ x ∈ Metric.powerCell z (fun j ↦ (r j) ^ 2) i :=
  Iff.rfl

/-- Explicit Laguerre-power membership characterization of `clippedPowerCell`. -/
theorem mem_clippedPowerCell_iff_laguerrePower {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ clippedPowerCell z r i ↔
      x ∈ unitCoordSquare ∧
        ∀ j : Fin n,
          Metric.laguerrePower (z i) ((r i) ^ 2) x ≤
            Metric.laguerrePower (z j) ((r j) ^ 2) x := by
  rw [mem_clippedPowerCell_iff, Metric.mem_powerCell_iff]

/-- Every clipped power cell is contained in `unitCoordSquare`. -/
lemma clippedPowerCell_subset_unitCoordSquare {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i : Fin n) :
    clippedPowerCell z r i ⊆ unitCoordSquare :=
  Set.inter_subset_left

/-- Every clipped power cell is contained in the unclipped Laguerre power cell. -/
lemma clippedPowerCell_subset_powerCell {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i : Fin n) :
    clippedPowerCell z r i ⊆ Metric.powerCell z (fun j ↦ (r j) ^ 2) i :=
  Set.inter_subset_right

/-- Every clipped power cell is closed. -/
theorem isClosed_clippedPowerCell {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    IsClosed (clippedPowerCell z r i) :=
  isClosed_unitCoordSquare.inter (Metric.isClosed_powerCell z (fun j ↦ (r j) ^ 2) i)

/-- Every clipped power cell is compact. -/
theorem isCompact_clippedPowerCell {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    IsCompact (clippedPowerCell z r i) :=
  isCompact_unitCoordSquare.inter_right (Metric.isClosed_powerCell z (fun j ↦ (r j) ^ 2) i)

/-- Every clipped power cell is convex. -/
theorem convex_clippedPowerCell {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (clippedPowerCell z r i) :=
  convex_unitCoordSquare.inter (Metric.convex_powerCell z (fun j ↦ (r j) ^ 2) i)

/-- Every clipped power cell is Borel measurable. -/
theorem measurableSet_clippedPowerCell {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (clippedPowerCell z r i) :=
  (isClosed_clippedPowerCell z r i).measurableSet

/-- Every clipped power cell has finite planar Lebesgue measure (`< ⊤`). -/
theorem volume_clippedPowerCell_lt_top {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    MeasureTheory.volume (clippedPowerCell z r i) < ⊤ :=
  calc
    MeasureTheory.volume (clippedPowerCell z r i)
      ≤ MeasureTheory.volume unitCoordSquare :=
        measure_mono (clippedPowerCell_subset_unitCoordSquare z r i)
    _ = 1 := volume_unitCoordSquare
    _ < ⊤ := ENNReal.one_lt_top

/-- Every clipped power cell has non-infinite planar Lebesgue measure (`≠ ⊤`). -/
lemma volume_clippedPowerCell_ne_top {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) :
    MeasureTheory.volume (clippedPowerCell z r i) ≠ ⊤ :=
  (volume_clippedPowerCell_lt_top z r i).ne

/-- **Generating-disk containment**: in any unit-square disk packing, the $i$-th closed disk
$\overline{B}(z_i, r_i)$ is contained in its clipped power cell $P_i$. -/
theorem IsUnitSquareDiskPacking.closedBall_subset_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Metric.closedBall (z i) (r i) ⊆ clippedPowerCell z r i := by
  intro x hx
  rw [mem_clippedPowerCell_iff_laguerrePower]
  refine ⟨h.closedBall_subset i hx, fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact le_rfl
  · rw [Metric.mem_closedBall] at hx
    rw [Metric.laguerrePower_def, Metric.laguerrePower_def]
    have hpow_i : dist x (z i) ^ 2 - (r i) ^ 2 ≤ 0 := by
      have hsq : dist x (z i) ^ 2 ≤ (r i) ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
      linarith
    have hrj_le : r j ≤ dist x (z j) := by
      have hsep : r i + r j ≤ dist (z i) (z j) := h.add_radius_le_dist hji.symm
      have htri : dist (z i) (z j) ≤ dist (z i) x + dist x (z j) := dist_triangle (z i) x (z j)
      rw [dist_comm (z i) x] at htri
      linarith
    have hpow_j : 0 ≤ dist x (z j) ^ 2 - (r j) ^ 2 := by
      have hsq : (r j) ^ 2 ≤ dist x (z j) ^ 2 := pow_le_pow_left₀ (h.radius_nonneg j) hrj_le 2
      linarith
    exact hpow_i.trans hpow_j

/-- In any unit-square disk packing, the $i$-th open disk $B(z_i, r_i)$ is contained in the
interior of its clipped power cell $P_i$. -/
theorem IsUnitSquareDiskPacking.ball_subset_interior_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Metric.ball (z i) (r i) ⊆ interior (clippedPowerCell z r i) :=
  Metric.isOpen_ball.subset_interior_iff.mpr
    (Metric.ball_subset_closedBall.trans (h.closedBall_subset_clippedPowerCell i))

/-- Every clipped power cell of a unit-square disk packing has nonempty interior. -/
theorem IsUnitSquareDiskPacking.interior_clippedPowerCell_nonempty {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (interior (clippedPowerCell z r i)).Nonempty :=
  ⟨z i, h.ball_subset_interior_clippedPowerCell i (Metric.mem_ball_self (h.radius_pos i))⟩

/-- Every clipped power cell of a unit-square disk packing is nonempty. -/
theorem IsUnitSquareDiskPacking.clippedPowerCell_nonempty {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    (clippedPowerCell z r i).Nonempty :=
  (h.interior_clippedPowerCell_nonempty i).mono interior_subset

/-- The real-valued planar area of $P_i$ is at least the disk area $\pi r_i^2$. -/
theorem IsUnitSquareDiskPacking.pi_mul_sq_le_volume_real_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    Real.pi * (r i) ^ 2 ≤ MeasureTheory.volume.real (clippedPowerCell z r i) := by
  rw [← volume_real_closedBall_fin_two (z i) (h.radius_nonneg i)]
  exact measureReal_mono (h.closedBall_subset_clippedPowerCell i)
    (volume_clippedPowerCell_ne_top z r i)

/-- Every clipped power cell of a unit-square disk packing has strictly positive planar area. -/
theorem IsUnitSquareDiskPacking.volume_real_clippedPowerCell_pos {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) :
    0 < MeasureTheory.volume.real (clippedPowerCell z r i) := by
  have hr : 0 < r i := h.radius_pos i
  have hpi : 0 < Real.pi * (r i) ^ 2 := by positivity
  exact hpi.trans_le (h.pi_mul_sq_le_volume_real_clippedPowerCell i)

/-- For $n \ge 1$, the clipped power cells $P_i$ cover the entire unit square $[0, 1]^2$. -/
theorem iUnion_clippedPowerCell {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    ⋃ i : Fin n, clippedPowerCell z r i = unitCoordSquare := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp_rw [clippedPowerCell_def, ← Set.inter_iUnion, Metric.iUnion_powerCell, Set.inter_univ]

/-- The intersection $P_i \cap P_j$ of two clipped power cells is contained in the radical affine
set $\{x \mid \langle 2(z_j - z_i), x \rangle = \|z_j\|^2 - r_j^2 - (\|z_i\|^2 - r_i^2)\}$. -/
theorem clippedPowerCell_inter_subset_radicalHyperplane {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i j : Fin n) :
    clippedPowerCell z r i ∩ clippedPowerCell z r j ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        ⟪(2 : ℝ) • (z j - z i), x⟫ =
          ‖z j‖ ^ 2 - (r j) ^ 2 - (‖z i‖ ^ 2 - (r i) ^ 2)} := by
  rintro x ⟨hxi, hxj⟩
  have hij : x ∈ Metric.powerHalfSpace (z i) ((r i) ^ 2) (z j) ((r j) ^ 2) :=
    Metric.laguerrePower_le_iff_mem_powerHalfSpace.mp
      ((Metric.mem_powerCell_iff.mp hxi.2) j)
  have hji : x ∈ Metric.powerHalfSpace (z j) ((r j) ^ 2) (z i) ((r i) ^ 2) :=
    Metric.laguerrePower_le_iff_mem_powerHalfSpace.mp
      ((Metric.mem_powerCell_iff.mp hxj.2) i)
  rw [Metric.mem_powerHalfSpace_iff] at hij hji
  have hneg : ⟪z i - z j, x⟫ = -⟪z j - z i, x⟫ := by
    rw [show z i - z j = -(z j - z i) by abel, inner_neg_left]
  rw [hneg] at hji
  rw [Set.mem_ofPred_eq, inner_smul_left]
  simp only [conj_trivial]
  linarith

/-- For distinct disks $i \ne j$ in a unit-square disk packing, the radical hyperplane between
disks $i$ and $j$ has planar Lebesgue measure zero. -/
theorem IsUnitSquareDiskPacking.volume_radicalHyperplane_eq_zero {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    MeasureTheory.volume
      {x : EuclideanSpace ℝ (Fin 2) |
        ⟪(2 : ℝ) • (z j - z i), x⟫ =
          ‖z j‖ ^ 2 - (r j) ^ 2 - (‖z i‖ ^ 2 - (r i) ^ 2)} = 0 := by
  have hv : (2 : ℝ) • (z j - z i) ≠ 0 :=
    smul_ne_zero two_ne_zero (sub_ne_zero.mpr (h.center_ne_of_ne hij.symm))
  exact volume_innerHyperplane_eq_zero hv _

/-- Distinct clipped power cells of a unit-square disk packing have disjoint interiors. -/
theorem IsUnitSquareDiskPacking.disjoint_interior_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (interior (clippedPowerCell z r i)) (interior (clippedPowerCell z r j)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  have hv : (2 : ℝ) • (z j - z i) ≠ 0 :=
    smul_ne_zero two_ne_zero (sub_ne_zero.mpr (h.center_ne_of_ne hij.symm))
  refine Set.eq_empty_of_subset
    (interior_mono (clippedPowerCell_inter_subset_radicalHyperplane z r i j)) ?_
  exact interior_innerHyperplane_eq_empty hv _

/-- Pairwise disjointness of the interiors of clipped power cells in a unit-square disk packing. -/
theorem IsUnitSquareDiskPacking.pairwise_disjoint_interior_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Pairwise (fun i j ↦
      Disjoint (interior (clippedPowerCell z r i)) (interior (clippedPowerCell z r j))) :=
  fun _ _ hij ↦ h.disjoint_interior_clippedPowerCell hij

/-- Distinct clipped power cells of a unit-square disk packing are almost everywhere disjoint with
respect to planar Lebesgue measure. -/
theorem IsUnitSquareDiskPacking.aeDisjoint_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {i j : Fin n} (hij : i ≠ j) :
    AEDisjoint MeasureTheory.volume (clippedPowerCell z r i) (clippedPowerCell z r j) :=
  measure_mono_null (clippedPowerCell_inter_subset_radicalHyperplane z r i j)
    (h.volume_radicalHyperplane_eq_zero hij)

/-- Pairwise `AEDisjoint` property of clipped power cells in a unit-square disk packing. -/
theorem IsUnitSquareDiskPacking.pairwise_aeDisjoint_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    Pairwise (AEDisjoint MeasureTheory.volume on clippedPowerCell z r) :=
  fun _ _ hij ↦ h.aeDisjoint_clippedPowerCell hij

/-- For $n \ge 1$, the planar Lebesgue measures of the clipped power cells of a unit-square disk
packing sum to $1$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem IsUnitSquareDiskPacking.sum_volume_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hn : 1 ≤ n) :
    ∑ i : Fin n, MeasureTheory.volume (clippedPowerCell z r i) = 1 := by
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (AEDisjoint MeasureTheory.volume on clippedPowerCell z r) :=
    fun _ _ _ _ hij ↦ h.aeDisjoint_clippedPowerCell hij
  rw [← measure_biUnion_finset₀ hd
    (fun i _ ↦ (measurableSet_clippedPowerCell z r i).nullMeasurableSet)]
  simp only [Finset.mem_univ, Set.iUnion_true]
  rw [iUnion_clippedPowerCell hn z r, volume_unitCoordSquare]

/-- **Area partition identity**: for $n \ge 1$, the real-valued planar areas of the clipped power
cells $P_1, \dots, P_n$ of any unit-square disk packing sum to $1$. -/
theorem IsUnitSquareDiskPacking.sum_volume_real_clippedPowerCell {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hn : 1 ≤ n) :
    ∑ i : Fin n, MeasureTheory.volume.real (clippedPowerCell z r i) = 1 := by
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum (fun i _ ↦ volume_clippedPowerCell_ne_top z r i),
    h.sum_volume_clippedPowerCell hn, ENNReal.toReal_one]

/-! ### Explicit finite intersection of $(n - 1) + 4$ closed half-planes -/

/-- Order-preserving enumeration of the $n - 1$ disk indices $j \ne i$ in `Fin n`. -/
def otherDiskIndex {n : ℕ} (i : Fin n) (k : Fin (n - 1)) : Fin n :=
  if k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `otherDiskIndex`. -/
lemma otherDiskIndex_def {n : ℕ} (i : Fin n) (k : Fin (n - 1)) :
    otherDiskIndex i k = if k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- `otherDiskIndex i k` never equals `i`. -/
theorem otherDiskIndex_ne {n : ℕ} (i : Fin n) (k : Fin (n - 1)) :
    otherDiskIndex i k ≠ i := by
  rw [otherDiskIndex_def]
  split_ifs with hlt <;> intro heq <;>
    have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega

/-- `otherDiskIndex i` is injective on `Fin (n - 1)`. -/
theorem injective_otherDiskIndex {n : ℕ} (i : Fin n) :
    Function.Injective (otherDiskIndex i) := by
  intro k₁ k₂ heq
  have hval := congrArg Fin.val heq
  simp only [otherDiskIndex_def] at hval
  split_ifs at hval with h₁ h₂ h₂ <;> ext <;> dsimp at hval ⊢ <;> omega

/-- Every index $j \ne i$ in `Fin n` is in the range of `otherDiskIndex i`. -/
theorem exists_otherDiskIndex_eq {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    ∃ k : Fin (n - 1), otherDiskIndex i k = j := by
  have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hij
  by_cases hlt : j.1 < i.1
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    simp only [otherDiskIndex_def, hlt, ↓reduceIte]
  · have hnot : ¬ j.1 - 1 < i.1 := by omega
    refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
    simp only [otherDiskIndex_def, hnot, ↓reduceIte]
    ext
    dsimp
    omega

/-- Outward normal vectors of the $(n - 1) + 4$ closed half-planes defining $P_i$: the first
$n - 1$ entries are the radical normals $2(z_j - z_i)$ ($j \ne i$) and the last $4$ entries are
the unit-square wall normals `unitSquareWallNormal`. -/
def clippedPowerCellNormal {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    Fin ((n - 1) + 4) → EuclideanSpace ℝ (Fin 2) :=
  Fin.addCases (fun k : Fin (n - 1) ↦ (2 : ℝ) • (z (otherDiskIndex i k) - z i))
    unitSquareWallNormal

/-- Definitional unfolding of `clippedPowerCellNormal`. -/
lemma clippedPowerCellNormal_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    clippedPowerCellNormal z i =
      Fin.addCases (fun k : Fin (n - 1) ↦ (2 : ℝ) • (z (otherDiskIndex i k) - z i))
        unitSquareWallNormal := by
  rfl

@[simp, grind =]
lemma clippedPowerCellNormal_castAdd {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (k : Fin (n - 1)) :
    clippedPowerCellNormal z i (Fin.castAdd 4 k) =
      (2 : ℝ) • (z (otherDiskIndex i k) - z i) :=
  Fin.addCases_left k

@[simp, grind =]
lemma clippedPowerCellNormal_natAdd {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (i : Fin n) (w : Fin 4) :
    clippedPowerCellNormal z i (Fin.natAdd (n - 1) w) = unitSquareWallNormal w :=
  Fin.addCases_right w

/-- In any unit-square disk packing, all $(n - 1) + 4$ defining half-plane outward normals of $P_i$
are nonzero. -/
theorem IsUnitSquareDiskPacking.clippedPowerCellNormal_ne_zero {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (t : Fin ((n - 1) + 4)) :
    clippedPowerCellNormal z i t ≠ 0 := by
  refine Fin.addCases (fun k ↦ ?_) (fun w ↦ ?_) t
  · rw [clippedPowerCellNormal_castAdd]
    exact smul_ne_zero two_ne_zero
      (sub_ne_zero.mpr (h.center_ne_of_ne (otherDiskIndex_ne i k)))
  · rw [clippedPowerCellNormal_natAdd]
    exact unitSquareWallNormal_ne_zero w

/-- Right-hand side scalars of the $(n - 1) + 4$ closed half-planes defining $P_i$: the first
$n - 1$ entries are $\|z_j\|^2 - \|z_i\|^2 + r_i^2 - r_j^2$ ($j \ne i$) and the last $4$ entries
are `unitSquareWallRhs`. -/
noncomputable def clippedPowerCellRhs {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) : Fin ((n - 1) + 4) → ℝ :=
  Fin.addCases
    (fun k : Fin (n - 1) ↦
      ‖z (otherDiskIndex i k)‖ ^ 2 - ‖z i‖ ^ 2 + (r i) ^ 2 - (r (otherDiskIndex i k)) ^ 2)
    unitSquareWallRhs

/-- Definitional unfolding of `clippedPowerCellRhs`. -/
lemma clippedPowerCellRhs_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ)
    (i : Fin n) :
    clippedPowerCellRhs z r i =
      Fin.addCases
        (fun k : Fin (n - 1) ↦
          ‖z (otherDiskIndex i k)‖ ^ 2 - ‖z i‖ ^ 2 + (r i) ^ 2 - (r (otherDiskIndex i k)) ^ 2)
        unitSquareWallRhs := by
  rfl

@[simp, grind =]
lemma clippedPowerCellRhs_castAdd {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) (k : Fin (n - 1)) :
    clippedPowerCellRhs z r i (Fin.castAdd 4 k) =
      ‖z (otherDiskIndex i k)‖ ^ 2 - ‖z i‖ ^ 2 + (r i) ^ 2 - (r (otherDiskIndex i k)) ^ 2 :=
  Fin.addCases_left k

@[simp, grind =]
lemma clippedPowerCellRhs_natAdd {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (r : Fin n → ℝ) (i : Fin n) (w : Fin 4) :
    clippedPowerCellRhs z r i (Fin.natAdd (n - 1) w) = unitSquareWallRhs w :=
  Fin.addCases_right w

/-- Decomposition of $P_i$ into the intersection of the $4$ unit-square wall half-planes and the
$n - 1$ radical half-planes for $j \ne i$. -/
theorem clippedPowerCell_eq_inter_biInter_halfPlane {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i : Fin n) :
    clippedPowerCell z r i =
      (⋂ w : Fin 4, {x | ⟪unitSquareWallNormal w, x⟫ ≤ unitSquareWallRhs w}) ∩
        ⋂ (j : Fin n) (_ : j ≠ i),
          {x | ⟪(2 : ℝ) • (z j - z i), x⟫ ≤
            ‖z j‖ ^ 2 - ‖z i‖ ^ 2 + (r i) ^ 2 - (r j) ^ 2} := by
  rw [clippedPowerCell_def, unitCoordSquare_eq_iInter_halfPlane,
    Metric.powerCell_eq_iInter_powerHalfSpace]
  congr 1
  ext x
  simp only [Set.mem_iInter, Metric.mem_powerHalfSpace_iff, Set.mem_ofPred_eq, inner_smul_left,
    conj_trivial]
  constructor
  · intro hx j _
    exact hx j
  · intro hx j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · exact hx j hji

/-- **Polyhedral half-plane representation of $P_i$**: every clipped power cell is the intersection
of the $(n - 1) + 4$ closed half-planes
$\{x \in \mathbb{R}^2 \mid \langle a_t, x \rangle \le b_t\}$ indexed by `Fin ((n - 1) + 4)`. -/
theorem clippedPowerCell_eq_iInter_halfPlane {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i : Fin n) :
    clippedPowerCell z r i =
      ⋂ t : Fin ((n - 1) + 4),
        {x : EuclideanSpace ℝ (Fin 2) |
          ⟪clippedPowerCellNormal z i t, x⟫ ≤ clippedPowerCellRhs z r i t} := by
  rw [clippedPowerCell_eq_inter_biInter_halfPlane]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwall, hrad⟩ t
    refine Fin.addCases (fun k ↦ ?_) (fun w ↦ ?_) t
    · rw [clippedPowerCellNormal_castAdd, clippedPowerCellRhs_castAdd]
      exact hrad (otherDiskIndex i k) (otherDiskIndex_ne i k)
    · rw [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd]
      exact hwall w
  · intro ht
    refine ⟨fun w ↦ ?_, fun j hji ↦ ?_⟩
    · simpa only [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd] using
        ht (Fin.natAdd (n - 1) w)
    · obtain ⟨k, rfl⟩ := exists_otherDiskIndex_eq hji
      simpa only [clippedPowerCellNormal_castAdd, clippedPowerCellRhs_castAdd] using
        ht (Fin.castAdd 4 k)

end ClippedPowerCells

end Papers.arxiv_2610_13962
