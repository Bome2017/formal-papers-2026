module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20182.Enumeration
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sierpinski Octahedron Construction and Cross-Sections

This module formalizes Definition 5.1 in Section 5 (*Self-Similar Structure and Cellular
Automata*) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the
Chocolate Game"* (`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **Regular Octahedra (`octVertex`, `octahedron`)**:
   - `octVertex : Fin 6 → EuclideanSpace ℝ (Fin 3)` enumerates the six unit coordinate vectors
     `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`.
   - `octahedron c r` is the closed `ℓ¹`-ball
     `{p | |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r}`, which is compact
     (`octahedron_isCompact`), has edge length `Real.sqrt 2 * r` (`octahedron_edge_length`), and
     for `(c, r) = (0, 1)` coincides with the convex hull of `Set.range octVertex`
     (`octahedron_zero_one_eq_convexHull`).

2. **Face Tetrahedra and Geometric Operation `T` (`faceTetrahedron`, `octahedronOp`)**:
   - For each of the eight triangular faces `ε : Bool × Bool × Bool` of `octahedron 0 1`
     (`card_octahedronFaces : Fintype.card (Bool × Bool × Bool) = 8`), `faceTetrahedron 0 1 ε` is
     the closed convex hull of the center `0` and the three edge midpoints `faceEdgeMidpoint ε`
     (`faceTetrahedron_zero_one_eq_convexHull`), and the eight face tetrahedra are pairwise
     distinct (`faceTetrahedron_zero_one_injective`, `ncard_range_faceTetrahedron_zero_one`).
   - Removing the eight open face tetrahedra `openFaceTetrahedron c r ε` (while retaining their
     three inner shared faces so the remainder stays compact) defines `octahedronOp c r`, which
     equals the union of six half-sized regular octahedra (`octahedronOp_eq_iUnion`).
   - Removing closed `faceTetrahedron 0 1 ε` instead leaves a strictly smaller set missing boundary
     points such as `!₂[1 / 4, 1 / 4, 0]` (`octahedronOp_not_eq_diff_closed_faceTetrahedron`), and
     removing any six (open or closed) face tetrahedra leaves a strictly larger set missing an
     entire face's tetrahedron (`octahedronOp_ne_diff_six_openFaceTetrahedron`,
     `octahedronOp_ne_diff_six_faceTetrahedron`).

3. **Iterated Function System, `S_n`, and Horizontal Sections**:
   - `sierpinskiOctahedronIFS` is the six-map IFS `p ↦ (1 / 2) • (p + octVertex k)`, and
     `sierpinskiOctahedron n` (`S_n`) is its `n`-th Hutchinson iterate starting from
     `octahedron 0 1`.
   - `sierpinskiOctahedron n` decreases monotonically (`sierpinskiOctahedron_antitone`) and
     decomposes into `6 ^ n` regular octahedra of half-diagonal `1 / 2 ^ n` with distinct centers
     (`sierpinskiOctahedron_eq_biUnion_octahedra`, `octahedronWordCenter_injective`), with
     `sierpinskiOctahedron (n + 1)` obtained by applying `octahedronOp` to every constituent
     octahedron of `sierpinskiOctahedron n` (`iUnion_octahedronOp_eq_sierpinskiOctahedron_succ`).
   - `sectionReal n r` and `sectionH n m` cut `S_n` by the horizontal plane `z = 1 - r / 2 ^ n`.

## Main declarations

- `Papers.arxiv_2602_20182.octVertex`, `Papers.arxiv_2602_20182.octahedron`,
  `Papers.arxiv_2602_20182.octahedron_isCompact`,
  `Papers.arxiv_2602_20182.octahedron_edge_length`,
  `Papers.arxiv_2602_20182.octahedron_zero_one_eq_convexHull`
- `Papers.arxiv_2602_20182.octSign`, `Papers.arxiv_2602_20182.faceEdgeMidpoint`,
  `Papers.arxiv_2602_20182.faceTetrahedron`,
  `Papers.arxiv_2602_20182.faceTetrahedron_zero_one_eq_convexHull`,
  `Papers.arxiv_2602_20182.openFaceTetrahedron`,
  `Papers.arxiv_2602_20182.octahedronOp`,
  `Papers.arxiv_2602_20182.octahedronOp_eq_iUnion`,
  `Papers.arxiv_2602_20182.card_octahedronFaces`,
  `Papers.arxiv_2602_20182.octahedronOp_not_eq_diff_closed_faceTetrahedron`,
  `Papers.arxiv_2602_20182.faceTetrahedron_zero_one_injective`,
  `Papers.arxiv_2602_20182.ncard_range_faceTetrahedron_zero_one`,
  `Papers.arxiv_2602_20182.octahedronOp_ne_diff_six_openFaceTetrahedron`,
  `Papers.arxiv_2602_20182.octahedronOp_ne_diff_six_faceTetrahedron`
- `Papers.arxiv_2602_20182.sierpinskiOctahedronIFS`,
  `Papers.arxiv_2602_20182.sierpinskiOctahedron`,
  `Papers.arxiv_2602_20182.sierpinskiOctahedron_subset_octahedron_zero_one`,
  `Papers.arxiv_2602_20182.sierpinskiOctahedron_antitone`,
  `Papers.arxiv_2602_20182.octahedronWordCenter`,
  `Papers.arxiv_2602_20182.sierpinskiOctahedron_eq_biUnion_octahedra`,
  `Papers.arxiv_2602_20182.octahedronWordCenter_snoc`,
  `Papers.arxiv_2602_20182.iUnion_octahedronOp_eq_sierpinskiOctahedron_succ`,
  `Papers.arxiv_2602_20182.octahedronWordCenter_injective`
- `Papers.arxiv_2602_20182.sectionReal`, `Papers.arxiv_2602_20182.sectionH`

## Source correspondence

- `main.tex` (Section 5, lines 493–524):
  - Definition 5.1: `octVertex`, `octahedron`, `faceEdgeMidpoint`, `faceTetrahedron`,
    `faceTetrahedron_zero_one_eq_convexHull`, `openFaceTetrahedron`, `octahedronOp`,
    `octahedronOp_eq_iUnion`, `sierpinskiOctahedronIFS`, `sierpinskiOctahedron`,
    `octahedronWordCenter`, `sierpinskiOctahedron_eq_biUnion_octahedra`,
    `iUnion_octahedronOp_eq_sierpinskiOctahedron_succ`, `sectionReal`, `sectionH`.

## Formalization Notes

- Definition 5.1 (line 500) writes "Remove all six such tetrahedra" for an octahedron's eight faces
  (`card_octahedronFaces`, `faceTetrahedron_zero_one_injective`,
  `ncard_range_faceTetrahedron_zero_one`; removing any six open or closed face tetrahedra fails to
  produce the union of six half-sized octahedra, as proved in
  `octahedronOp_ne_diff_six_openFaceTetrahedron` and `octahedronOp_ne_diff_six_faceTetrahedron`)
  and omits specifying that open outer faces are removed together with the open tetrahedra while
  retaining inner shared faces (`octahedronOp_not_eq_diff_closed_faceTetrahedron`).
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### Private Euclidean Helpers -/

section Helpers

private lemma vec3_eq_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (!₂[a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 3)) = !₂[b₁, b₂, b₃] ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) h
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma dist_vec3 (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma norm_le_l1_vec3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ |p 0| + |p 1| + |p 2| := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ |p 0| + |p 1| + |p 2|), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ |p 0| := abs_nonneg _
  have h1 : 0 ≤ |p 1| := abs_nonneg _
  have h2 : 0 ≤ |p 2| := abs_nonneg _
  calc ∑ i : Fin 3, ‖p i‖ ^ 2
      = |p 0| ^ 2 + |p 1| ^ 2 + |p 2| ^ 2 := by
          simp [Fin.sum_univ_three, Real.norm_eq_abs]
    _ ≤ (|p 0| + |p 1| + |p 2|) ^ 2 := by nlinarith

end Helpers

/-! ### 1. Regular Octahedron, Operation T, and Sierpinski Octahedra -/

section OctahedronAndIFS

/-- The six unit coordinate vertices `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)` of the standard
regular octahedron `S_0` in `ℝ³`. -/
def octVertex : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[-1, 0, 0]
  | 2 => !₂[0, 1, 0]
  | 3 => !₂[0, -1, 0]
  | 4 => !₂[0, 0, 1]
  | 5 => !₂[0, 0, -1]

/-- Definitional unfolding of `octVertex`. -/
lemma octVertex_def (k : Fin 6) :
    octVertex k = match k with
      | 0 => !₂[1, 0, 0]
      | 1 => !₂[-1, 0, 0]
      | 2 => !₂[0, 1, 0]
      | 3 => !₂[0, -1, 0]
      | 4 => !₂[0, 0, 1]
      | 5 => !₂[0, 0, -1] := by
  fin_cases k <;> rfl

/-- Evaluation of `octVertex` at index `0`. -/
@[simp, grind =]
theorem octVertex_zero : octVertex 0 = !₂[1, 0, 0] := rfl
/-- Evaluation of `octVertex` at index `1`. -/
@[simp, grind =]
theorem octVertex_one : octVertex 1 = !₂[-1, 0, 0] := rfl
/-- Evaluation of `octVertex` at index `2`. -/
@[simp, grind =]
theorem octVertex_two : octVertex 2 = !₂[0, 1, 0] := rfl
/-- Evaluation of `octVertex` at index `3`. -/
@[simp, grind =]
theorem octVertex_three : octVertex 3 = !₂[0, -1, 0] := rfl
/-- Evaluation of `octVertex` at index `4`. -/
@[simp, grind =]
theorem octVertex_four : octVertex 4 = !₂[0, 0, 1] := rfl
/-- Evaluation of `octVertex` at index `5`. -/
@[simp, grind =]
theorem octVertex_five : octVertex 5 = !₂[0, 0, -1] := rfl

private lemma octVertex_coord_zero :
    octVertex 0 0 = 1 ∧ octVertex 0 1 = 0 ∧ octVertex 0 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma octVertex_coord_one :
    octVertex 1 0 = -1 ∧ octVertex 1 1 = 0 ∧ octVertex 1 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma octVertex_coord_two :
    octVertex 2 0 = 0 ∧ octVertex 2 1 = 1 ∧ octVertex 2 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma octVertex_coord_three :
    octVertex 3 0 = 0 ∧ octVertex 3 1 = -1 ∧ octVertex 3 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma octVertex_coord_four :
    octVertex 4 0 = 0 ∧ octVertex 4 1 = 0 ∧ octVertex 4 2 = 1 := ⟨rfl, rfl, rfl⟩
private lemma octVertex_coord_five :
    octVertex 5 0 = 0 ∧ octVertex 5 1 = 0 ∧ octVertex 5 2 = -1 := ⟨rfl, rfl, rfl⟩

/-- The regular octahedron `octahedron c r ⊂ ℝ³` centered at `c` with half-diagonal `r` (and edge
length `Real.sqrt 2 * r` for `0 ≤ r`), defined as the closed `ℓ¹`-ball around `c` of radius `r`. -/
def octahedron (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r}

/-- Definitional unfolding of `octahedron`. -/
lemma octahedron_def (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    octahedron c r = {p | |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r} := rfl

/-- Membership characterization for `octahedron c r`. -/
@[simp, grind =]
theorem mem_octahedron_iff {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    p ∈ octahedron c r ↔ |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r := .rfl

/-- Every regular octahedron `octahedron c r` is a compact subset of `EuclideanSpace ℝ (Fin 3)`.
-/
theorem octahedron_isCompact (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsCompact (octahedron c r) := by
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| := by
    refine ((continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const)).add
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ 1).sub continuous_const))).add
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ 2).sub continuous_const))
  have hclosed : IsClosed (octahedron c r) := isClosed_le hcont continuous_const
  have hsub : octahedron c r ⊆ Metric.closedBall c (max r 0) := by
    intro p hp
    rw [mem_octahedron_iff] at hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_l1_vec3 (p - c)).trans (by simpa using hp.trans (le_max_left r 0))
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    (Metric.isBounded_closedBall.subset hsub)

/-- Adjacent vertices of `octahedron c r` (for `0 ≤ r`) have Euclidean distance
`Real.sqrt 2 * r`. -/
theorem octahedron_edge_length {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • octVertex 0) (c + r • octVertex 2) = Real.sqrt 2 * r := by
  rw [dist_vec3]
  rcases octVertex_coord_zero with ⟨h00, h01, h02⟩
  rcases octVertex_coord_two with ⟨h20, h21, h22⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h01, h02, h20, h21, h22,
    mul_one, mul_zero, add_zero]
  have hsq : (c 0 + r - c 0) ^ 2 + (c 1 - (c 1 + r)) ^ 2 + (c 2 - c 2) ^ 2 = 2 * r ^ 2 := by ring
  rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]

private lemma octahedron_convex (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Convex ℝ (octahedron c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_octahedron_iff] at hx hy ⊢
  have hcoord : ∀ d : Fin 3, |(a • x + b • y) d - c d| ≤ a * |x d - c d| + b * |y d - c d| := by
    intro d
    have hsplit : (a • x + b • y) d - c d = a * (x d - c d) + b * (y d - c d) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * x d + b * y d - c d
          = a * x d + b * y d - (a + b) * c d := by rw [hab, one_mul]
        _ = a * (x d - c d) + b * (y d - c d) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  calc |(a • x + b • y) 0 - c 0| + |(a • x + b • y) 1 - c 1| + |(a • x + b • y) 2 - c 2|
      ≤ a * (|x 0 - c 0| + |x 1 - c 1| + |x 2 - c 2|) +
          b * (|y 0 - c 0| + |y 1 - c 1| + |y 2 - c 2|) := by
        linarith [hcoord 0, hcoord 1, hcoord 2]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The standard unit regular octahedron `octahedron 0 1` equals the convex hull of the six
vertices `octVertex 0, ..., octVertex 5`. -/
theorem octahedron_zero_one_eq_convexHull :
    octahedron 0 1 = convexHull ℝ (Set.range octVertex) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (octahedron_convex 0 1))
  · intro p hp
    rw [mem_octahedron_iff] at hp
    simp only [PiLp.zero_apply, sub_zero] at hp
    set a₀ := max (p 0) 0
    set b₀ := max (-p 0) 0
    set a₁ := max (p 1) 0
    set b₁ := max (-p 1) 0
    set a₂ := max (p 2) 0
    set b₂ := max (-p 2) 0
    have ha₀ : 0 ≤ a₀ := le_max_right _ _
    have hb₀ : 0 ≤ b₀ := le_max_right _ _
    have ha₁ : 0 ≤ a₁ := le_max_right _ _
    have hb₁ : 0 ≤ b₁ := le_max_right _ _
    have ha₂ : 0 ≤ a₂ := le_max_right _ _
    have hb₂ : 0 ≤ b₂ := le_max_right _ _
    have hsum0 : a₀ + b₀ = |p 0| := by
      rcases le_total 0 (p 0) with h | h <;> simp [a₀, b₀, h, abs_of_nonneg, abs_of_nonpos]
    have hsum1 : a₁ + b₁ = |p 1| := by
      rcases le_total 0 (p 1) with h | h <;> simp [a₁, b₁, h, abs_of_nonneg, abs_of_nonpos]
    have hsum2 : a₂ + b₂ = |p 2| := by
      rcases le_total 0 (p 2) with h | h <;> simp [a₂, b₂, h, abs_of_nonneg, abs_of_nonpos]
    have hdiff0 : a₀ - b₀ = p 0 := by rcases le_total 0 (p 0) with h | h <;> simp [a₀, b₀, h]
    have hdiff1 : a₁ - b₁ = p 1 := by rcases le_total 0 (p 1) with h | h <;> simp [a₁, b₁, h]
    have hdiff2 : a₂ - b₂ = p 2 := by rcases le_total 0 (p 2) with h | h <;> simp [a₂, b₂, h]
    set d := 1 - (|p 0| + |p 1| + |p 2|)
    have hd : 0 ≤ d := sub_nonneg.mpr hp
    let w : Fin 6 → ℝ := ![a₀ + d / 2, b₀ + d / 2, a₁, b₁, a₂, b₂]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> dsimp [w] <;> linarith
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 6)), w i = 1 := by
      simp [Fin.sum_univ_six, w]
      linarith
    have hcenter : (Finset.univ : Finset (Fin 6)).centerMass w octVertex = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext k
      simp only [Fin.sum_univ_six, w]
      fin_cases k <;> simp [octVertex_zero, octVertex_one, octVertex_two, octVertex_three,
        octVertex_four, octVertex_five] <;> linarith
    rw [← hcenter]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ ↦ mem_range_self i)
  · rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [mem_octahedron_iff]

/-- Coordinate sign `±1` associated with a Boolean octant flag. -/
def octSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `octSign`. -/
lemma octSign_def (b : Bool) : octSign b = if b then 1 else -1 := rfl

/-- `octSign true = 1`. -/
@[simp, grind =]
theorem octSign_true : octSign true = 1 := rfl

/-- `octSign false = -1`. -/
@[simp, grind =]
theorem octSign_false : octSign false = -1 := rfl

private lemma octSign_sq (b : Bool) : octSign b * octSign b = 1 := by
  cases b <;> norm_num

private lemma octSign_abs_mul {b : Bool} {x : ℝ} (hx : 0 ≤ octSign b * x) :
    |x| = octSign b * x := by
  cases b
  · simp only [octSign_false, neg_one_mul, Left.nonneg_neg_iff] at hx ⊢
    exact abs_of_nonpos hx
  · simp only [octSign_true, one_mul] at hx ⊢
    exact abs_of_nonneg hx

/-- The three edge midpoints of the triangular face of `octahedron 0 1` indexed by
`ε : Bool × Bool × Bool`. -/
noncomputable def faceEdgeMidpoint (ε : Bool × Bool × Bool) : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => (1 / 2 : ℝ) • !₂[0, octSign ε.2.1, octSign ε.2.2]
  | 1 => (1 / 2 : ℝ) • !₂[octSign ε.1, 0, octSign ε.2.2]
  | 2 => (1 / 2 : ℝ) • !₂[octSign ε.1, octSign ε.2.1, 0]

/-- Definitional unfolding of `faceEdgeMidpoint`. -/
lemma faceEdgeMidpoint_def (ε : Bool × Bool × Bool) (i : Fin 3) :
    faceEdgeMidpoint ε i = match i with
      | 0 => (1 / 2 : ℝ) • !₂[0, octSign ε.2.1, octSign ε.2.2]
      | 1 => (1 / 2 : ℝ) • !₂[octSign ε.1, 0, octSign ε.2.2]
      | 2 => (1 / 2 : ℝ) • !₂[octSign ε.1, octSign ε.2.1, 0] := by
  fin_cases i <;> rfl

/-- The closed central tetrahedron `faceTetrahedron c r ε` associated with one of the eight faces
`ε : Bool × Bool × Bool` of `octahedron c r`, spanned by the center `c` and the three edge
midpoints of that face. -/
def faceTetrahedron (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ε : Bool × Bool × Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ octSign ε.1 * (p 0 - c 0) ∧
    0 ≤ octSign ε.2.1 * (p 1 - c 1) ∧
    0 ≤ octSign ε.2.2 * (p 2 - c 2) ∧
    octSign ε.1 * (p 0 - c 0) + octSign ε.2.1 * (p 1 - c 1) + octSign ε.2.2 * (p 2 - c 2) ≤ r ∧
    |p 0 - c 0| ≤ |p 1 - c 1| + |p 2 - c 2| ∧
    |p 1 - c 1| ≤ |p 0 - c 0| + |p 2 - c 2| ∧
    |p 2 - c 2| ≤ |p 0 - c 0| + |p 1 - c 1|}

/-- Definitional unfolding of `faceTetrahedron`. -/
lemma faceTetrahedron_def (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ε : Bool × Bool × Bool) :
    faceTetrahedron c r ε =
      {p | 0 ≤ octSign ε.1 * (p 0 - c 0) ∧
        0 ≤ octSign ε.2.1 * (p 1 - c 1) ∧
        0 ≤ octSign ε.2.2 * (p 2 - c 2) ∧
        octSign ε.1 * (p 0 - c 0) + octSign ε.2.1 * (p 1 - c 1) +
          octSign ε.2.2 * (p 2 - c 2) ≤ r ∧
        |p 0 - c 0| ≤ |p 1 - c 1| + |p 2 - c 2| ∧
        |p 1 - c 1| ≤ |p 0 - c 0| + |p 2 - c 2| ∧
        |p 2 - c 2| ≤ |p 0 - c 0| + |p 1 - c 1|} := rfl

private lemma faceTetrahedron_convex (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (ε : Bool × Bool × Bool) : Convex ℝ (faceTetrahedron c r ε) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hxsum, hx0', hx1', hx2'⟩
  rcases hy with ⟨hy0, hy1, hy2, hysum, hy0', hy1', hy2'⟩
  have ecoord : ∀ (s : Bool) (d : Fin 3),
      octSign s * ((a • x + b • y) d - c d) =
        a * (octSign s * (x d - c d)) + b * (octSign s * (y d - c d)) := by
    intro s d
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc octSign s * (a * x d + b * y d - c d)
        = octSign s * (a * x d + b * y d - (a + b) * c d) := by rw [hab, one_mul]
      _ = a * (octSign s * (x d - c d)) + b * (octSign s * (y d - c d)) := by ring
  have hz0 : 0 ≤ octSign ε.1 * ((a • x + b • y) 0 - c 0) := by
    rw [ecoord]; exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have hz1 : 0 ≤ octSign ε.2.1 * ((a • x + b • y) 1 - c 1) := by
    rw [ecoord]; exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  have hz2 : 0 ≤ octSign ε.2.2 * ((a • x + b • y) 2 - c 2) := by
    rw [ecoord]; exact add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)
  have ax0 := octSign_abs_mul hx0
  have ax1 := octSign_abs_mul hx1
  have ax2 := octSign_abs_mul hx2
  have ay0 := octSign_abs_mul hy0
  have ay1 := octSign_abs_mul hy1
  have ay2 := octSign_abs_mul hy2
  have az0 := octSign_abs_mul hz0
  have az1 := octSign_abs_mul hz1
  have az2 := octSign_abs_mul hz2
  rw [ax0, ax1, ax2] at hx0' hx1' hx2'
  rw [ay0, ay1, ay2] at hy0' hy1' hy2'
  refine ⟨hz0, hz1, hz2, ?_, ?_, ?_, ?_⟩
  · rw [ecoord, ecoord, ecoord]
    calc a * (octSign ε.1 * (x 0 - c 0)) + b * (octSign ε.1 * (y 0 - c 0)) +
          (a * (octSign ε.2.1 * (x 1 - c 1)) + b * (octSign ε.2.1 * (y 1 - c 1))) +
          (a * (octSign ε.2.2 * (x 2 - c 2)) + b * (octSign ε.2.2 * (y 2 - c 2)))
        = a * (octSign ε.1 * (x 0 - c 0) + octSign ε.2.1 * (x 1 - c 1) +
            octSign ε.2.2 * (x 2 - c 2)) +
          b * (octSign ε.1 * (y 0 - c 0) + octSign ε.2.1 * (y 1 - c 1) +
            octSign ε.2.2 * (y 2 - c 2)) := by ring
      _ ≤ a * r + b * r :=
          add_le_add (mul_le_mul_of_nonneg_left hxsum ha) (mul_le_mul_of_nonneg_left hysum hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · rw [az0, az1, az2, ecoord, ecoord, ecoord]
    have ha0 := mul_le_mul_of_nonneg_left hx0' ha
    have hb0 := mul_le_mul_of_nonneg_left hy0' hb
    linarith
  · rw [az0, az1, az2, ecoord, ecoord, ecoord]
    have ha1 := mul_le_mul_of_nonneg_left hx1' ha
    have hb1 := mul_le_mul_of_nonneg_left hy1' hb
    linarith
  · rw [az0, az1, az2, ecoord, ecoord, ecoord]
    have ha2 := mul_le_mul_of_nonneg_left hx2' ha
    have hb2 := mul_le_mul_of_nonneg_left hy2' hb
    linarith

/-- For each face `ε`, `faceTetrahedron 0 1 ε` equals the convex hull of the center `0` and the
three edge midpoints `faceEdgeMidpoint ε 0`, `faceEdgeMidpoint ε 1`, `faceEdgeMidpoint ε 2`. -/
theorem faceTetrahedron_zero_one_eq_convexHull (ε : Bool × Bool × Bool) :
    faceTetrahedron 0 1 ε =
      convexHull ℝ (insert 0 (Set.range (faceEdgeMidpoint ε))) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (faceTetrahedron_convex 0 1 ε))
  · intro p hp
    rcases hp with ⟨hp0, hp1, hp2, hsum, h0, h1, h2⟩
    simp only [PiLp.zero_apply, sub_zero] at hp0 hp1 hp2 hsum h0 h1 h2
    rw [octSign_abs_mul hp0, octSign_abs_mul hp1, octSign_abs_mul hp2] at h0 h1 h2
    set u₀ := octSign ε.1 * p 0
    set u₁ := octSign ε.2.1 * p 1
    set u₂ := octSign ε.2.2 * p 2
    let w : Fin 4 → ℝ := ![1 - (u₀ + u₁ + u₂), u₁ + u₂ - u₀, u₀ + u₂ - u₁, u₀ + u₁ - u₂]
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, faceEdgeMidpoint ε 0, faceEdgeMidpoint ε 1, faceEdgeMidpoint ε 2]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> dsimp [w] <;> linarith
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
      simp [Fin.sum_univ_four, w]
      linarith
    have hpts_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        pts i ∈ insert 0 (Set.range (faceEdgeMidpoint ε)) := by
      intro i _
      fin_cases i
      · exact .inl rfl
      · exact .inr ⟨0, rfl⟩
      · exact .inr ⟨1, rfl⟩
      · exact .inr ⟨2, rfl⟩
    have hcenter : (Finset.univ : Finset (Fin 4)).centerMass w pts = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext d
      have hsq0 := octSign_sq ε.1
      have hsq1 := octSign_sq ε.2.1
      have hsq2 := octSign_sq ε.2.2
      fin_cases d
      · change ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 0 = p 0
        have hs : ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 0 =
            w 2 * (1 / 2 * octSign ε.1) + w 3 * (1 / 2 * octSign ε.1) := by
          simp [Fin.sum_univ_four, pts, faceEdgeMidpoint]
        rw [hs]
        dsimp only [w]
        calc (u₀ + u₂ - u₁) * (1 / 2 * octSign ε.1) +
              (u₀ + u₁ - u₂) * (1 / 2 * octSign ε.1)
            = u₀ * octSign ε.1 := by ring
          _ = (octSign ε.1 * octSign ε.1) * p 0 := by dsimp [u₀]; ring
          _ = p 0 := by rw [hsq0, one_mul]
      · change ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 1 = p 1
        have hs : ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 1 =
            w 1 * (1 / 2 * octSign ε.2.1) + w 3 * (1 / 2 * octSign ε.2.1) := by
          simp [Fin.sum_univ_four, pts, faceEdgeMidpoint]
        rw [hs]
        dsimp only [w]
        calc (u₁ + u₂ - u₀) * (1 / 2 * octSign ε.2.1) +
              (u₀ + u₁ - u₂) * (1 / 2 * octSign ε.2.1)
            = u₁ * octSign ε.2.1 := by ring
          _ = (octSign ε.2.1 * octSign ε.2.1) * p 1 := by dsimp [u₁]; ring
          _ = p 1 := by rw [hsq1, one_mul]
      · change ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 2 = p 2
        have hs : ((Finset.univ : Finset (Fin 4)).sum fun i ↦ w i • pts i) 2 =
            w 1 * (1 / 2 * octSign ε.2.2) + w 2 * (1 / 2 * octSign ε.2.2) := by
          simp [Fin.sum_univ_four, pts, faceEdgeMidpoint]
        rw [hs]
        dsimp only [w]
        calc (u₁ + u₂ - u₀) * (1 / 2 * octSign ε.2.2) +
              (u₀ + u₂ - u₁) * (1 / 2 * octSign ε.2.2)
            = u₂ * octSign ε.2.2 := by ring
          _ = (octSign ε.2.2 * octSign ε.2.2) * p 2 := by dsimp [u₂]; ring
          _ = p 2 := by rw [hsq2, one_mul]
    rw [← hcenter]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
      hpts_mem
  · rintro _ (rfl | ⟨i, rfl⟩)
    · simp [faceTetrahedron]
    · rcases ε with ⟨s0, s1, s2⟩
      fin_cases i <;> cases s0 <;> cases s1 <;> cases s2 <;>
        simp [faceTetrahedron, faceEdgeMidpoint, octSign] <;> norm_num

/-- The central face tetrahedron with its three inner shared faces removed (leaving the outer
triangular face open relative to the octahedron), used in operation `T`. -/
def openFaceTetrahedron (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ε : Bool × Bool × Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ octSign ε.1 * (p 0 - c 0) ∧
    0 ≤ octSign ε.2.1 * (p 1 - c 1) ∧
    0 ≤ octSign ε.2.2 * (p 2 - c 2) ∧
    octSign ε.1 * (p 0 - c 0) + octSign ε.2.1 * (p 1 - c 1) + octSign ε.2.2 * (p 2 - c 2) ≤ r ∧
    |p 0 - c 0| < |p 1 - c 1| + |p 2 - c 2| ∧
    |p 1 - c 1| < |p 0 - c 0| + |p 2 - c 2| ∧
    |p 2 - c 2| < |p 0 - c 0| + |p 1 - c 1|}

/-- Definitional unfolding of `openFaceTetrahedron`. -/
lemma openFaceTetrahedron_def (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ε : Bool × Bool × Bool) :
    openFaceTetrahedron c r ε =
      {p | 0 ≤ octSign ε.1 * (p 0 - c 0) ∧
        0 ≤ octSign ε.2.1 * (p 1 - c 1) ∧
        0 ≤ octSign ε.2.2 * (p 2 - c 2) ∧
        octSign ε.1 * (p 0 - c 0) + octSign ε.2.1 * (p 1 - c 1) +
          octSign ε.2.2 * (p 2 - c 2) ≤ r ∧
        |p 0 - c 0| < |p 1 - c 1| + |p 2 - c 2| ∧
        |p 1 - c 1| < |p 0 - c 0| + |p 2 - c 2| ∧
        |p 2 - c 2| < |p 0 - c 0| + |p 1 - c 1|} := rfl

/-- Geometric operation `T` on `octahedron c r`: removes the eight central face tetrahedra
`openFaceTetrahedron c r ε` while keeping their inner shared faces so the remainder stays
compact. -/
def octahedronOp (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  octahedron c r \ ⋃ ε : Bool × Bool × Bool, openFaceTetrahedron c r ε

/-- Definitional unfolding of `octahedronOp`. -/
lemma octahedronOp_def (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    octahedronOp c r = octahedron c r \ ⋃ ε : Bool × Bool × Bool, openFaceTetrahedron c r ε := rfl

private lemma mem_octahedron_sub_iff_zero {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 0) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 1 - c 1| + |p 2 - c 2| ≤ |p 0 - c 0| ∧
      0 ≤ p 0 - c 0 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_zero with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_one, mul_zero,
    add_zero]
  set x := p 0 - c 0
  set u := |p 1 - c 1| + |p 2 - c 2|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 0 - (c 0 + r / 2) = x - r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x - r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

private lemma mem_octahedron_sub_iff_one {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 1) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 1 - c 1| + |p 2 - c 2| ≤ |p 0 - c 0| ∧
      p 0 - c 0 ≤ 0 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_one with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_neg, mul_one, mul_zero,
    add_zero]
  set x := p 0 - c 0
  set u := |p 1 - c 1| + |p 2 - c 2|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 0 - (c 0 + -(r / 2)) = x + r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x + r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

private lemma mem_octahedron_sub_iff_two {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 2) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 0 - c 0| + |p 2 - c 2| ≤ |p 1 - c 1| ∧
      0 ≤ p 1 - c 1 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_two with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_one, mul_zero,
    add_zero]
  set x := p 1 - c 1
  set u := |p 0 - c 0| + |p 2 - c 2|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 1 - (c 1 + r / 2) = x - r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x - r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

private lemma mem_octahedron_sub_iff_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 3) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 0 - c 0| + |p 2 - c 2| ≤ |p 1 - c 1| ∧
      p 1 - c 1 ≤ 0 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_three with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_neg, mul_one, mul_zero,
    add_zero]
  set x := p 1 - c 1
  set u := |p 0 - c 0| + |p 2 - c 2|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 1 - (c 1 + -(r / 2)) = x + r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x + r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

private lemma mem_octahedron_sub_iff_four {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 4) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 0 - c 0| + |p 1 - c 1| ≤ |p 2 - c 2| ∧
      0 ≤ p 2 - c 2 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_four with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_one, mul_zero,
    add_zero]
  set x := p 2 - c 2
  set u := |p 0 - c 0| + |p 1 - c 1|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 2 - (c 2 + r / 2) = x - r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x - r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

private lemma mem_octahedron_sub_iff_five {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ octahedron (c + (r / 2) • octVertex 5) (r / 2) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 0 - c 0| + |p 1 - c 1| ≤ |p 2 - c 2| ∧
      p 2 - c 2 ≤ 0 := by
  rw [mem_octahedron_iff]
  rcases octVertex_coord_five with ⟨h0, h1, h2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2, mul_neg, mul_one, mul_zero,
    add_zero]
  set x := p 2 - c 2
  set u := |p 0 - c 0| + |p 1 - c 1|
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : p 2 - (c 2 + -(r / 2)) = x + r / 2 := by ring
  rw [hsub]
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (x + r / 2) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; linarith

/-- Applying operation `T` to `octahedron c r` (`0 ≤ r`) yields the union of six regular
octahedra of half the edge length centered at `c + (r / 2) • octVertex k` (`k : Fin 6`). -/
theorem octahedronOp_eq_iUnion {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    octahedronOp c r = ⋃ k : Fin 6, octahedron (c + (r / 2) • octVertex k) (r / 2) := by
  ext p
  have hunion_tet : (p ∈ ⋃ ε : Bool × Bool × Bool, openFaceTetrahedron c r ε) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      |p 0 - c 0| < |p 1 - c 1| + |p 2 - c 2| ∧
      |p 1 - c 1| < |p 0 - c 0| + |p 2 - c 2| ∧
      |p 2 - c 2| < |p 0 - c 0| + |p 1 - c 1| := by
    simp only [Set.mem_iUnion, openFaceTetrahedron_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ε, hs0, hs1, hs2, hsum, h0, h1, h2⟩
      have ha0 := octSign_abs_mul hs0
      have ha1 := octSign_abs_mul hs1
      have ha2 := octSign_abs_mul hs2
      exact ⟨by linarith, h0, h1, h2⟩
    · rintro ⟨hsum, h0, h1, h2⟩
      have hsign : ∀ x : ℝ, 0 ≤ octSign (decide (0 ≤ x)) * x ∧
          octSign (decide (0 ≤ x)) * x = |x| := by
        intro x
        by_cases h : 0 ≤ x
        · simp [h, abs_of_nonneg]
        · have hlt : x ≤ 0 := (not_le.mp h).le
          simp [h, hlt, abs_of_nonpos hlt]
      rcases hsign (p 0 - c 0) with ⟨ha0, he0⟩
      rcases hsign (p 1 - c 1) with ⟨ha1, he1⟩
      rcases hsign (p 2 - c 2) with ⟨ha2, he2⟩
      exact ⟨(decide (0 ≤ p 0 - c 0), decide (0 ≤ p 1 - c 1), decide (0 ≤ p 2 - c 2)),
        ha0, ha1, ha2, by linarith, h0, h1, h2⟩
  have hunion_oct : (p ∈ ⋃ k : Fin 6, octahedron (c + (r / 2) • octVertex k) (r / 2)) ↔
      |p 0 - c 0| + |p 1 - c 1| + |p 2 - c 2| ≤ r ∧
      (|p 1 - c 1| + |p 2 - c 2| ≤ |p 0 - c 0| ∨
       |p 0 - c 0| + |p 2 - c 2| ≤ |p 1 - c 1| ∨
       |p 0 - c 0| + |p 1 - c 1| ≤ |p 2 - c 2|) := by
    have hex6 : ∀ P : Fin 6 → Prop, (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
      intro P
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k <;> tauto
      · rintro (h | h | h | h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
    rw [Set.mem_iUnion, hex6,
      mem_octahedron_sub_iff_zero hr, mem_octahedron_sub_iff_one hr,
      mem_octahedron_sub_iff_two hr, mem_octahedron_sub_iff_three hr,
      mem_octahedron_sub_iff_four hr, mem_octahedron_sub_iff_five hr]
    constructor
    · rintro (⟨h, h0, _⟩ | ⟨h, h0, _⟩ | ⟨h, h1, _⟩ | ⟨h, h1, _⟩ | ⟨h, h2, _⟩ | ⟨h, h2, _⟩)
      · exact ⟨h, .inl h0⟩
      · exact ⟨h, .inl h0⟩
      · exact ⟨h, .inr (.inl h1)⟩
      · exact ⟨h, .inr (.inl h1)⟩
      · exact ⟨h, .inr (.inr h2)⟩
      · exact ⟨h, .inr (.inr h2)⟩
    · rintro ⟨h, h0 | h1 | h2⟩
      · rcases le_total 0 (p 0 - c 0) with hs | hs
        · exact .inl ⟨h, h0, hs⟩
        · exact .inr (.inl ⟨h, h0, hs⟩)
      · rcases le_total 0 (p 1 - c 1) with hs | hs
        · exact .inr (.inr (.inl ⟨h, h1, hs⟩))
        · exact .inr (.inr (.inr (.inl ⟨h, h1, hs⟩)))
      · rcases le_total 0 (p 2 - c 2) with hs | hs
        · exact .inr (.inr (.inr (.inr (.inl ⟨h, h2, hs⟩))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨h, h2, hs⟩))))
  rw [octahedronOp_def, Set.mem_sdiff, mem_octahedron_iff, hunion_tet, hunion_oct]
  constructor
  · rintro ⟨hsum, hnot⟩
    refine ⟨hsum, ?_⟩
    by_contra hor
    push Not at hor
    exact hnot ⟨hsum, hor.1, hor.2.1, hor.2.2⟩
  · rintro ⟨hsum, h0 | h1 | h2⟩
    · refine ⟨hsum, fun ⟨_, hlt, _, _⟩ ↦ ?_⟩
      linarith
    · refine ⟨hsum, fun ⟨_, _, hlt, _⟩ ↦ ?_⟩
      linarith
    · refine ⟨hsum, fun ⟨_, _, _, hlt⟩ ↦ ?_⟩
      linarith

/-- A regular octahedron has `8` triangular faces (indexed by `Bool × Bool × Bool`), rather than
the `6` face tetrahedra mentioned in the source description of operation `T`. -/
theorem card_octahedronFaces : Fintype.card (Bool × Bool × Bool) = 8 := by decide

/-- **Erratum Counterexample for Definition 5.1.** Removing the *closed* face tetrahedra
`faceTetrahedron 0 1 ε` instead of `openFaceTetrahedron 0 1 ε` deletes shared inner-face points
such as `!₂[1 / 4, 1 / 4, 0]` that belong to the union of the six half-sized octahedra. -/
theorem octahedronOp_not_eq_diff_closed_faceTetrahedron :
    octahedron 0 1 \ ⋃ ε : Bool × Bool × Bool, faceTetrahedron 0 1 ε ≠
      ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
  intro heq
  let p : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 1 / 4, 0]
  have hp_in_sub : p ∈ ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
    rw [Set.mem_iUnion]
    refine ⟨0, ?_⟩
    rw [mem_octahedron_iff]
    simp only [p, zero_add, PiLp.smul_apply, octVertex_zero, smul_eq_mul]
    norm_num
  have hp_in_tet : p ∈ ⋃ ε : Bool × Bool × Bool, faceTetrahedron 0 1 ε := by
    rw [Set.mem_iUnion]
    refine ⟨(true, true, true), ?_⟩
    simp only [p, faceTetrahedron_def, octSign_true, one_mul, PiLp.zero_apply, sub_zero,
      Set.mem_ofPred_eq]
    norm_num
  have hp_in_diff : p ∈ octahedron 0 1 \ ⋃ ε : Bool × Bool × Bool, faceTetrahedron 0 1 ε :=
    heq.symm ▸ hp_in_sub
  exact hp_in_diff.2 hp_in_tet

private lemma octSign_eq_of_mul_pos {b₁ b₂ : Bool} {x : ℝ}
    (h₁ : 0 < octSign b₁ * x) (h₂ : 0 ≤ octSign b₂ * x) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [octSign_true, octSign_false, one_mul, neg_mul] at h₁ h₂
  · rfl
  · linarith
  · linarith
  · rfl

private lemma mem_faceTetrahedron_witness (ε : Bool × Bool × Bool) :
    (!₂[octSign ε.1 / 4, octSign ε.2.1 / 4, octSign ε.2.2 / 4] : EuclideanSpace ℝ (Fin 3)) ∈
      faceTetrahedron 0 1 ε := by
  have hsq0 := octSign_sq ε.1
  have hsq1 := octSign_sq ε.2.1
  have hsq2 := octSign_sq ε.2.2
  have habs0 : |octSign ε.1 / 4| = 1 / 4 := by cases ε.1 <;> norm_num
  have habs1 : |octSign ε.2.1 / 4| = 1 / 4 := by cases ε.2.1 <;> norm_num
  have habs2 : |octSign ε.2.2 / 4| = 1 / 4 := by cases ε.2.2 <;> norm_num
  simp only [faceTetrahedron_def, PiLp.zero_apply, sub_zero, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : octSign ε.1 * (octSign ε.1 / 4) = (octSign ε.1 * octSign ε.1) / 4 := by ring
    rw [hmul, hsq0]
    norm_num
  · have hmul : octSign ε.2.1 * (octSign ε.2.1 / 4) = (octSign ε.2.1 * octSign ε.2.1) / 4 := by
      ring
    rw [hmul, hsq1]
    norm_num
  · have hmul : octSign ε.2.2 * (octSign ε.2.2 / 4) = (octSign ε.2.2 * octSign ε.2.2) / 4 := by
      ring
    rw [hmul, hsq2]
    norm_num
  · have hsum : octSign ε.1 * (octSign ε.1 / 4) + octSign ε.2.1 * (octSign ε.2.1 / 4) +
        octSign ε.2.2 * (octSign ε.2.2 / 4) =
        (octSign ε.1 * octSign ε.1 + octSign ε.2.1 * octSign ε.2.1 +
          octSign ε.2.2 * octSign ε.2.2) / 4 := by ring
    rw [hsum, hsq0, hsq1, hsq2]
    norm_num
  · rw [habs0, habs1, habs2]
    norm_num
  · rw [habs0, habs1, habs2]
    norm_num
  · rw [habs0, habs1, habs2]
    norm_num

private lemma mem_openFaceTetrahedron_witness (ε : Bool × Bool × Bool) :
    (!₂[octSign ε.1 / 4, octSign ε.2.1 / 4, octSign ε.2.2 / 4] : EuclideanSpace ℝ (Fin 3)) ∈
      openFaceTetrahedron 0 1 ε := by
  have hmem := mem_faceTetrahedron_witness ε
  rw [faceTetrahedron_def, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨h0, h1, h2, hsum, _, _, _⟩
  refine ⟨h0, h1, h2, hsum, ?_, ?_, ?_⟩ <;>
    · simp only [PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      cases ε.1 <;> cases ε.2.1 <;> cases ε.2.2 <;> norm_num

private lemma eq_of_witness_mem_faceTetrahedron {ε₁ ε₂ : Bool × Bool × Bool}
    (h : (!₂[octSign ε₁.1 / 4, octSign ε₁.2.1 / 4, octSign ε₁.2.2 / 4] :
      EuclideanSpace ℝ (Fin 3)) ∈ faceTetrahedron 0 1 ε₂) : ε₁ = ε₂ := by
  rw [faceTetrahedron_def, Set.mem_ofPred_eq] at h
  rcases h with ⟨h0, h1, h2, _, _, _, _⟩
  simp only [PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hp0 : 0 < octSign ε₁.1 * (octSign ε₁.1 / 4) := by
    have hmul : octSign ε₁.1 * (octSign ε₁.1 / 4) = (octSign ε₁.1 * octSign ε₁.1) / 4 := by ring
    rw [hmul, octSign_sq]
    norm_num
  have hp1 : 0 < octSign ε₁.2.1 * (octSign ε₁.2.1 / 4) := by
    have hmul : octSign ε₁.2.1 * (octSign ε₁.2.1 / 4) =
        (octSign ε₁.2.1 * octSign ε₁.2.1) / 4 := by ring
    rw [hmul, octSign_sq]
    norm_num
  have hp2 : 0 < octSign ε₁.2.2 * (octSign ε₁.2.2 / 4) := by
    have hmul : octSign ε₁.2.2 * (octSign ε₁.2.2 / 4) =
        (octSign ε₁.2.2 * octSign ε₁.2.2) / 4 := by ring
    rw [hmul, octSign_sq]
    norm_num
  rcases ε₁ with ⟨a₁, b₁, c₁⟩
  rcases ε₂ with ⟨a₂, b₂, c₂⟩
  dsimp only at hp0 hp1 hp2 h0 h1 h2
  have ea : a₁ = a₂ := octSign_eq_of_mul_pos hp0 h0
  have eb : b₁ = b₂ := octSign_eq_of_mul_pos hp1 h1
  have ec : c₁ = c₂ := octSign_eq_of_mul_pos hp2 h2
  rw [ea, eb, ec]

/-- The eight face tetrahedra `faceTetrahedron 0 1 ε` (`ε : Bool × Bool × Bool`) are pairwise
distinct. -/
theorem faceTetrahedron_zero_one_injective : Function.Injective (faceTetrahedron 0 1) := by
  intro ε₁ ε₂ heq
  have hmem : (!₂[octSign ε₁.1 / 4, octSign ε₁.2.1 / 4, octSign ε₁.2.2 / 4] :
      EuclideanSpace ℝ (Fin 3)) ∈ faceTetrahedron 0 1 ε₂ :=
    heq ▸ mem_faceTetrahedron_witness ε₁
  exact eq_of_witness_mem_faceTetrahedron hmem

/-- The family `faceTetrahedron 0 1` consists of exactly `8` distinct face tetrahedra. -/
theorem ncard_range_faceTetrahedron_zero_one : (Set.range (faceTetrahedron 0 1)).ncard = 8 := by
  rw [Set.ncard_range_of_injective faceTetrahedron_zero_one_injective, Nat.card_eq_fintype_card,
    card_octahedronFaces]

/-- Removing any six open face tetrahedra `openFaceTetrahedron 0 1 ε` fails to yield the union
of the six half-sized octahedra in operation `T`, because at least two of the eight faces remain
untouched. -/
theorem octahedronOp_ne_diff_six_openFaceTetrahedron {S : Finset (Bool × Bool × Bool)}
    (hS : S.card = 6) :
    octahedron 0 1 \ (⋃ ε ∈ S, openFaceTetrahedron 0 1 ε) ≠
      ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
  have hne_univ : S ≠ Finset.univ := by
    intro h
    have hcard : S.card = 8 := by rw [h, Finset.card_univ, card_octahedronFaces]
    omega
  obtain ⟨ε, _, hε⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne_univ)
  let p : EuclideanSpace ℝ (Fin 3) := !₂[octSign ε.1 / 4, octSign ε.2.1 / 4, octSign ε.2.2 / 4]
  have hp_oct : p ∈ octahedron 0 1 := by
    rw [mem_octahedron_iff]
    simp only [p, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have habs0 : |octSign ε.1 / 4| = 1 / 4 := by cases ε.1 <;> norm_num
    have habs1 : |octSign ε.2.1 / 4| = 1 / 4 := by cases ε.2.1 <;> norm_num
    have habs2 : |octSign ε.2.2 / 4| = 1 / 4 := by cases ε.2.2 <;> norm_num
    rw [habs0, habs1, habs2]
    norm_num
  have hp_open : p ∈ openFaceTetrahedron 0 1 ε := mem_openFaceTetrahedron_witness ε
  have hp_not_S : p ∉ ⋃ ε' ∈ S, openFaceTetrahedron 0 1 ε' := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨ε', hε'S, hp_open'⟩
    have hp_face' : p ∈ faceTetrahedron 0 1 ε' := by
      rcases hp_open' with ⟨h0, h1, h2, hsum, lt0, lt1, lt2⟩
      exact ⟨h0, h1, h2, hsum, lt0.le, lt1.le, lt2.le⟩
    rcases eq_of_witness_mem_faceTetrahedron hp_face' with rfl
    exact hε hε'S
  have hp_not_sub : p ∉ ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
    have hop := octahedronOp_eq_iUnion (c := 0) (r := 1) zero_le_one
    have h12 : (1 / 2 : ℝ) = (1 : ℝ) / 2 := rfl
    rw [← h12, ← hop, octahedronOp_def, Set.mem_sdiff, Set.mem_iUnion]
    exact fun ⟨_, hnot⟩ ↦ hnot ⟨ε, hp_open⟩
  intro heq
  exact hp_not_sub (heq ▸ ⟨hp_oct, hp_not_S⟩)

/-- Removing any six closed face tetrahedra `faceTetrahedron 0 1 ε` likewise fails to yield the
union of the six half-sized octahedra in operation `T`. -/
theorem octahedronOp_ne_diff_six_faceTetrahedron {S : Finset (Bool × Bool × Bool)}
    (hS : S.card = 6) :
    octahedron 0 1 \ (⋃ ε ∈ S, faceTetrahedron 0 1 ε) ≠
      ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
  have hne_univ : S ≠ Finset.univ := by
    intro h
    have hcard : S.card = 8 := by rw [h, Finset.card_univ, card_octahedronFaces]
    omega
  obtain ⟨ε, _, hε⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne_univ)
  let p : EuclideanSpace ℝ (Fin 3) := !₂[octSign ε.1 / 4, octSign ε.2.1 / 4, octSign ε.2.2 / 4]
  have hp_oct : p ∈ octahedron 0 1 := by
    rw [mem_octahedron_iff]
    simp only [p, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have habs0 : |octSign ε.1 / 4| = 1 / 4 := by cases ε.1 <;> norm_num
    have habs1 : |octSign ε.2.1 / 4| = 1 / 4 := by cases ε.2.1 <;> norm_num
    have habs2 : |octSign ε.2.2 / 4| = 1 / 4 := by cases ε.2.2 <;> norm_num
    rw [habs0, habs1, habs2]
    norm_num
  have hp_open : p ∈ openFaceTetrahedron 0 1 ε := mem_openFaceTetrahedron_witness ε
  have hp_not_S : p ∉ ⋃ ε' ∈ S, faceTetrahedron 0 1 ε' := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨ε', hε'S, hp_face'⟩
    rcases eq_of_witness_mem_faceTetrahedron hp_face' with rfl
    exact hε hε'S
  have hp_not_sub : p ∉ ⋃ k : Fin 6, octahedron (0 + (1 / 2 : ℝ) • octVertex k) (1 / 2) := by
    have hop := octahedronOp_eq_iUnion (c := 0) (r := 1) zero_le_one
    have h12 : (1 / 2 : ℝ) = (1 : ℝ) / 2 := rfl
    rw [← h12, ← hop, octahedronOp_def, Set.mem_sdiff, Set.mem_iUnion]
    exact fun ⟨_, hnot⟩ ↦ hnot ⟨ε, hp_open⟩
  intro heq
  exact hp_not_sub (heq ▸ ⟨hp_oct, hp_not_S⟩)

/-- The six-map contracting similarity iterated function system generating the Sierpinski
octahedron, with `sierpinskiOctahedronIFS k p = (1 / 2 : ℝ) • (p + octVertex k)`. -/
noncomputable def sierpinskiOctahedronIFS :
    Fin 6 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun k p ↦ (1 / 2 : ℝ) • (p + octVertex k)

/-- Definitional unfolding of `sierpinskiOctahedronIFS`. -/
lemma sierpinskiOctahedronIFS_def (k : Fin 6) (p : EuclideanSpace ℝ (Fin 3)) :
    sierpinskiOctahedronIFS k p = (1 / 2 : ℝ) • (p + octVertex k) := rfl

/-- Evaluation of `sierpinskiOctahedronIFS`. -/
@[simp, grind =]
theorem sierpinskiOctahedronIFS_apply (k : Fin 6) (p : EuclideanSpace ℝ (Fin 3)) :
    sierpinskiOctahedronIFS k p = (1 / 2 : ℝ) • (p + octVertex k) := rfl

/-- Image of `octahedron c r` under branch `k` of `sierpinskiOctahedronIFS`. -/
theorem image_octahedron_sierpinskiOctahedronIFS (k : Fin 6)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    sierpinskiOctahedronIFS k '' octahedron c r =
      octahedron ((1 / 2 : ℝ) • (c + octVertex k)) (r / 2) := by
  ext q
  simp only [Set.mem_image, mem_octahedron_iff, sierpinskiOctahedronIFS_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hd : ∀ d : Fin 3,
        |((1 / 2 : ℝ) • (p + octVertex k)) d - ((1 / 2 : ℝ) • (c + octVertex k)) d| =
          |p d - c d| / 2 := by
      intro d
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have heq : (1 / 2 : ℝ) * (p d + octVertex k d) - (1 / 2 : ℝ) * (c d + octVertex k d) =
          (p d - c d) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hd 0, hd 1, hd 2]
    linarith
  · intro hq
    refine ⟨(2 : ℝ) • q - octVertex k, ?_, ?_⟩
    · have hd : ∀ d : Fin 3,
          |((2 : ℝ) • q - octVertex k) d - c d| =
            2 * |q d - ((1 / 2 : ℝ) • (c + octVertex k)) d| := by
        intro d
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        have heq : 2 * q d - octVertex k d - c d =
            2 * (q d - 1 / 2 * (c d + octVertex k d)) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hd 0, hd 1, hd 2]
      linarith
    · ext d
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      ring

/-- The Sierpinski octahedron `S_n` of order `n`, obtained by iteratively applying operation `T`
`n` times starting from the standard regular octahedron `octahedron 0 1`. -/
noncomputable def sierpinskiOctahedron (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (Dynamics.setHutchinsonOp sierpinskiOctahedronIFS)^[n] (octahedron 0 1)

/-- At order `0`, `sierpinskiOctahedron 0` is `octahedron 0 1`. -/
@[simp, grind =]
theorem sierpinskiOctahedron_zero : sierpinskiOctahedron 0 = octahedron 0 1 := rfl

/-- Inductive step `sierpinskiOctahedron (n + 1) = ⋃ k : Fin 6, sierpinskiOctahedronIFS k '' S_n`.
-/
theorem sierpinskiOctahedron_succ (n : ℕ) :
    sierpinskiOctahedron (n + 1) =
      ⋃ k : Fin 6, sierpinskiOctahedronIFS k '' sierpinskiOctahedron n := by
  rw [sierpinskiOctahedron, Function.iterate_succ_apply', Dynamics.setHutchinsonOp_apply,
    sierpinskiOctahedron]

/-- Every Sierpinski octahedron `sierpinskiOctahedron n` is contained in `octahedron 0 1`. -/
theorem sierpinskiOctahedron_subset_octahedron_zero_one (n : ℕ) :
    sierpinskiOctahedron n ⊆ octahedron 0 1 := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [sierpinskiOctahedron_succ]
    refine iUnion_subset fun k ↦ (image_mono ih).trans ?_
    rw [image_octahedron_sierpinskiOctahedronIFS]
    intro p hp
    rw [mem_octahedron_iff] at hp ⊢
    simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, zero_add] at hp ⊢
    have hk : |octVertex k 0| + |octVertex k 1| + |octVertex k 2| = 1 := by
      fin_cases k <;> simp
    have htri : ∀ d : Fin 3,
        |p d| ≤ |p d - 1 / 2 * octVertex k d| + 1 / 2 * |octVertex k d| := by
      intro d
      have h1 := abs_add_le (p d - 1 / 2 * octVertex k d) (1 / 2 * octVertex k d)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      exact h1
    linarith [htri 0, htri 1, htri 2]

/-- Nested inclusion of Sierpinski octahedra: `m ≤ n` implies
`sierpinskiOctahedron n ⊆ sierpinskiOctahedron m`. -/
theorem sierpinskiOctahedron_antitone : Antitone sierpinskiOctahedron := by
  have hstep : ∀ n : ℕ, sierpinskiOctahedron (n + 1) ⊆ sierpinskiOctahedron n := by
    intro n
    induction n with
    | zero => exact sierpinskiOctahedron_subset_octahedron_zero_one 1
    | succ n ih =>
      calc sierpinskiOctahedron (n + 1 + 1)
          = ⋃ k : Fin 6, sierpinskiOctahedronIFS k '' sierpinskiOctahedron (n + 1) :=
            sierpinskiOctahedron_succ (n + 1)
        _ ⊆ ⋃ k : Fin 6, sierpinskiOctahedronIFS k '' sierpinskiOctahedron n :=
            iUnion_mono fun k ↦ image_mono ih
        _ = sierpinskiOctahedron (n + 1) := (sierpinskiOctahedron_succ n).symm
  exact antitone_nat_of_succ_le hstep

/-- Center of the constituent regular octahedron in `S_n` indexed by the branch word
`w : Fin n → Fin 6`. -/
noncomputable def octahedronWordCenter : {n : ℕ} → (Fin n → Fin 6) → EuclideanSpace ℝ (Fin 3)
  | 0, _ => 0
  | _ + 1, w => (1 / 2 : ℝ) • (octahedronWordCenter (Fin.tail w) + octVertex (w 0))

/-- Evaluation of `octahedronWordCenter` at length `0`. -/
@[simp, grind =]
theorem octahedronWordCenter_zero (w : Fin 0 → Fin 6) : octahedronWordCenter w = 0 := rfl

/-- Recursive step for `octahedronWordCenter` on `Fin (n + 1) → Fin 6`. -/
theorem octahedronWordCenter_succ {n : ℕ} (w : Fin (n + 1) → Fin 6) :
    octahedronWordCenter w = (1 / 2 : ℝ) • (octahedronWordCenter (Fin.tail w) + octVertex (w 0)) :=
  rfl

/-- `sierpinskiOctahedron n` decomposes as the union of `6 ^ n` regular octahedra of half-diagonal
`1 / 2 ^ n` (edge length `Real.sqrt 2 / 2 ^ n`) indexed by `w : Fin n → Fin 6`. -/
theorem sierpinskiOctahedron_eq_biUnion_octahedra (n : ℕ) :
    sierpinskiOctahedron n =
      ⋃ w : Fin n → Fin 6, octahedron (octahedronWordCenter w) (1 / 2 ^ n) := by
  induction n with
  | zero =>
    ext p
    simp only [sierpinskiOctahedron_zero, octahedronWordCenter_zero, pow_zero, div_one,
      Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨default, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ n ih =>
    rw [sierpinskiOctahedron_succ, ih]
    ext p
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨k, q, ⟨w, hq⟩, rfl⟩
      refine ⟨Fin.cons k w, ?_⟩
      have hmem : sierpinskiOctahedronIFS k q ∈
          sierpinskiOctahedronIFS k '' octahedron (octahedronWordCenter w) (1 / 2 ^ n) :=
        ⟨q, hq, rfl⟩
      rw [image_octahedron_sierpinskiOctahedronIFS] at hmem
      have hpow : (1 / 2 ^ n : ℝ) / 2 = 1 / 2 ^ (n + 1) := by rw [pow_succ]; ring
      simpa only [octahedronWordCenter_succ, Fin.cons_zero, Fin.tail_cons, hpow] using hmem
    · rintro ⟨w, hw⟩
      have hpow : (1 / 2 ^ (n + 1) : ℝ) = (1 / 2 ^ n) / 2 := by rw [pow_succ]; ring
      rw [octahedronWordCenter_succ, hpow, ← image_octahedron_sierpinskiOctahedronIFS] at hw
      rcases hw with ⟨q, hq, rfl⟩
      exact ⟨w 0, q, ⟨Fin.tail w, hq⟩, rfl⟩

/-- Appending branch index `k` to the end of `w : Fin n → Fin 6` shifts `octahedronWordCenter w`
by `(1 / 2 ^ (n + 1) : ℝ) • octVertex k`. -/
theorem octahedronWordCenter_snoc {n : ℕ} (w : Fin n → Fin 6) (k : Fin 6) :
    octahedronWordCenter (Fin.snoc w k) =
      octahedronWordCenter w + (1 / 2 ^ (n + 1) : ℝ) • octVertex k := by
  induction n with
  | zero =>
    have hzero : (Fin.snoc w k : Fin 1 → Fin 6) 0 = k := by
      rw [Fin.snoc_zero]
    rw [octahedronWordCenter_succ, hzero, octahedronWordCenter_zero,
      octahedronWordCenter_zero]
    ext d
    simp only [PiLp.smul_apply, zero_add, smul_eq_mul, pow_one]
  | succ n ih =>
    have hhead : (Fin.snoc w k : Fin (n + 2) → Fin 6) 0 = w 0 := by
      rw [← Fin.castSucc_zero]
      exact @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 6) k w 0
    have htail :
        Fin.tail (Fin.snoc w k : Fin (n + 2) → Fin 6) =
          (Fin.snoc (Fin.tail w) k : Fin (n + 1) → Fin 6) := by
      funext i
      rw [Fin.tail_def, Fin.tail_def]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hs1 : (Fin.snoc w k : Fin (n + 2) → Fin 6) (Fin.last n).succ = k := by
          rw [Fin.succ_last]
          exact @Fin.snoc_last (n + 1) (fun _ ↦ Fin 6) k w
        have hs2 : (Fin.snoc (fun x : Fin n ↦ w x.succ) k : Fin (n + 1) → Fin 6)
            (Fin.last n) = k :=
          @Fin.snoc_last n (fun _ ↦ Fin 6) k (fun x : Fin n ↦ w x.succ)
        exact hs1.trans hs2.symm
      · have hs1 : (Fin.snoc w k : Fin (n + 2) → Fin 6) j.castSucc.succ = w j.succ := by
          rw [← Fin.castSucc_succ]
          exact @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 6) k w j.succ
        have hs2 : (Fin.snoc (fun x : Fin n ↦ w x.succ) k : Fin (n + 1) → Fin 6)
            j.castSucc = w j.succ :=
          @Fin.snoc_castSucc n (fun _ ↦ Fin 6) k (fun x : Fin n ↦ w x.succ) j
        exact hs1.trans hs2.symm
    rw [octahedronWordCenter_succ (Fin.snoc w k), hhead, htail, ih (Fin.tail w),
      octahedronWordCenter_succ w]
    ext d
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [pow_succ]
    ring

/-- Applying operation `T` (`octahedronOp`) to each of the `6 ^ n` constituent octahedra of
`sierpinskiOctahedron n` yields `sierpinskiOctahedron (n + 1)`. -/
theorem iUnion_octahedronOp_eq_sierpinskiOctahedron_succ (n : ℕ) :
    (⋃ w : Fin n → Fin 6, octahedronOp (octahedronWordCenter w) (1 / 2 ^ n)) =
      sierpinskiOctahedron (n + 1) := by
  rw [sierpinskiOctahedron_eq_biUnion_octahedra (n + 1)]
  have hop : ∀ w : Fin n → Fin 6,
      octahedronOp (octahedronWordCenter w) (1 / 2 ^ n) =
        ⋃ k : Fin 6, octahedron (octahedronWordCenter (Fin.snoc w k)) (1 / 2 ^ (n + 1)) := by
    intro w
    rw [octahedronOp_eq_iUnion (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n)]
    have hpow : (1 / 2 ^ n : ℝ) / 2 = 1 / 2 ^ (n + 1) := by rw [pow_succ]; ring
    refine iUnion_congr fun k ↦ ?_
    rw [hpow, octahedronWordCenter_snoc]
  simp_rw [hop]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨w, k, hp⟩
    exact ⟨Fin.snoc w k, hp⟩
  · rintro ⟨w, hp⟩
    refine ⟨Fin.init w, w (Fin.last n), ?_⟩
    simpa only [Fin.snoc_init_self] using hp

/-- Every constituent center `octahedronWordCenter w` (`w : Fin n → Fin 6`) satisfies
`|c 0| + |c 1| + |c 2| ≤ 1 - 1 / 2 ^ n < 1`. -/
theorem l1Norm_octahedronWordCenter_le {n : ℕ} (w : Fin n → Fin 6) :
    |octahedronWordCenter w 0| + |octahedronWordCenter w 1| + |octahedronWordCenter w 2| ≤
      1 - 1 / 2 ^ n := by
  induction n with
  | zero =>
    simp [octahedronWordCenter_zero]
  | succ n ih =>
    have ih' := ih (Fin.tail w)
    have hk' : ∀ j : Fin 6, |octVertex j 0| + |octVertex j 1| + |octVertex j 2| = 1 := by
      intro j
      fin_cases j <;> simp
    have hk := hk' (w 0)
    have htri : ∀ d : Fin 3,
        |octahedronWordCenter w d| ≤
          (|octahedronWordCenter (Fin.tail w) d| + |octVertex (w 0) d|) / 2 := by
      intro d
      rw [octahedronWordCenter_succ]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      calc |1 / 2 * (octahedronWordCenter (Fin.tail w) d + octVertex (w 0) d)|
          = 1 / 2 * |octahedronWordCenter (Fin.tail w) d + octVertex (w 0) d| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 1 / 2 * (|octahedronWordCenter (Fin.tail w) d| + |octVertex (w 0) d|) := by
            gcongr; exact abs_add_le _ _
        _ = (|octahedronWordCenter (Fin.tail w) d| + |octVertex (w 0) d|) / 2 := by ring
    have hsum : |octahedronWordCenter w 0| + |octahedronWordCenter w 1| +
        |octahedronWordCenter w 2| ≤ 1 - (1 / 2 ^ n) / 2 := by
      linarith [htri 0, htri 1, htri 2]
    have hpow : (1 / 2 ^ n : ℝ) / 2 = 1 / 2 ^ (n + 1) := by rw [pow_succ]; ring
    linarith

private lemma octahedron_word_center_not_mem_sub_of_ne {k₁ k₂ : Fin 6} (hne : k₁ ≠ k₂)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : |c 0| + |c 1| + |c 2| < 1) :
    (1 / 2 : ℝ) • (c + octVertex k₁) ∉ octahedron (0 + (1 / 2 : ℝ) • octVertex k₂) (1 / 2) := by
  intro hmem
  rw [mem_octahedron_iff] at hmem
  have hcoord : ∀ d : Fin 3,
      |((1 / 2 : ℝ) • (c + octVertex k₁)) d - (0 + (1 / 2 : ℝ) • octVertex k₂) d| =
        (1 / 2 : ℝ) * |c d + (octVertex k₁ d - octVertex k₂ d)| := by
    intro d
    simp only [zero_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    ring_nf
  have htri : ∀ d : Fin 3,
      |octVertex k₁ d - octVertex k₂ d| ≤ |c d + (octVertex k₁ d - octVertex k₂ d)| + |c d| := by
    intro d
    calc |octVertex k₁ d - octVertex k₂ d|
        = |(c d + (octVertex k₁ d - octVertex k₂ d)) - c d| := by ring_nf
      _ ≤ |c d + (octVertex k₁ d - octVertex k₂ d)| + |c d| := abs_sub _ _
  have h0 : ∀ a : Fin 6, octVertex a 0 =
      if a.val = 0 then 1 else if a.val = 1 then -1 else 0 := fun a ↦ by fin_cases a <;> simp
  have h1 : ∀ a : Fin 6, octVertex a 1 =
      if a.val = 2 then 1 else if a.val = 3 then -1 else 0 := fun a ↦ by fin_cases a <;> simp
  have h2 : ∀ a : Fin 6, octVertex a 2 =
      if a.val = 4 then 1 else if a.val = 5 then -1 else 0 := fun a ↦ by fin_cases a <;> simp
  have hdiff : |octVertex k₁ 0 - octVertex k₂ 0| + |octVertex k₁ 1 - octVertex k₂ 1| +
      |octVertex k₁ 2 - octVertex k₂ 2| = 2 := by
    rw [h0 k₁, h0 k₂, h1 k₁, h1 k₂, h2 k₁, h2 k₂]
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | (dsimp only; norm_num)
  rw [hcoord 0, hcoord 1, hcoord 2] at hmem
  linarith [htri 0, htri 1, htri 2]

/-- Distinct branch words `w₁ ≠ w₂` correspond to constituent octahedra whose centers lie outside
the other octahedron: `octahedronWordCenter w₁ ∉ octahedron (octahedronWordCenter w₂) (1 / 2 ^ n)`.
-/
theorem octahedronWordCenter_not_mem_octahedron {n : ℕ} {w₁ w₂ : Fin n → Fin 6} (hne : w₁ ≠ w₂) :
    octahedronWordCenter w₁ ∉ octahedron (octahedronWordCenter w₂) (1 / 2 ^ n) := by
  induction n with
  | zero => exact absurd (Subsingleton.elim w₁ w₂) hne
  | succ n ih =>
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail : Fin.tail w₁ ≠ Fin.tail w₂ := fun h ↦ hne (funext fun i ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · exact congrFun h j)
      have hpow : (1 / 2 ^ (n + 1) : ℝ) = (1 / 2 ^ n) / 2 := by rw [pow_succ]; ring
      rw [octahedronWordCenter_succ w₁, octahedronWordCenter_succ w₂, h0, hpow,
        ← image_octahedron_sierpinskiOctahedronIFS]
      rintro ⟨q, hq, hq_eq⟩
      have hinj : q = octahedronWordCenter (Fin.tail w₁) := by
        ext d
        have hd := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p d) hq_eq
        simp only [sierpinskiOctahedronIFS_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul] at hd
        linarith
      subst hinj
      exact ih htail hq
    · have hlt : |octahedronWordCenter (Fin.tail w₁) 0| +
          |octahedronWordCenter (Fin.tail w₁) 1| +
          |octahedronWordCenter (Fin.tail w₁) 2| < 1 := by
        have hle := l1Norm_octahedronWordCenter_le (Fin.tail w₁)
        have hpos : (0 : ℝ) < 1 / 2 ^ n := by positivity
        linarith
      have hsub1 : octahedron (octahedronWordCenter (Fin.tail w₂)) (1 / 2 ^ n) ⊆
          octahedron 0 1 := by
        refine Subset.trans ?_ (sierpinskiOctahedron_subset_octahedron_zero_one n)
        rw [sierpinskiOctahedron_eq_biUnion_octahedra]
        exact subset_iUnion
          (fun w : Fin n → Fin 6 ↦ octahedron (octahedronWordCenter w) (1 / 2 ^ n)) (Fin.tail w₂)
      have hsub2 : octahedron (octahedronWordCenter w₂) (1 / 2 ^ (n + 1)) ⊆
          octahedron (0 + (1 / 2 : ℝ) • octVertex (w₂ 0)) (1 / 2) := by
        have hpow : (1 / 2 ^ (n + 1) : ℝ) = (1 / 2 ^ n) / 2 := by rw [pow_succ]; ring
        rw [octahedronWordCenter_succ w₂, hpow, ← image_octahedron_sierpinskiOctahedronIFS]
        refine (image_mono hsub1).trans ?_
        rw [image_octahedron_sierpinskiOctahedronIFS]
        simpa only [zero_add] using Subset.rfl
      intro hmem
      exact octahedron_word_center_not_mem_sub_of_ne h0 hlt (hsub2 hmem)

/-- The `6 ^ n` constituent octahedra of `sierpinskiOctahedron n` have pairwise distinct centers. -/
theorem octahedronWordCenter_injective (n : ℕ) :
    Injective (octahedronWordCenter : (Fin n → Fin 6) → EuclideanSpace ℝ (Fin 3)) := by
  intro w₁ w₂ heq
  by_contra hne
  apply octahedronWordCenter_not_mem_octahedron hne
  rw [heq, mem_octahedron_iff]
  simp only [sub_self, abs_zero, add_zero]
  positivity

/-- The real-parameter horizontal cross-section `S_n ∩ {z = 1 - r / 2 ^ n}` of the Sierpinski
octahedron `S_n`. -/
noncomputable def sectionReal (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  sierpinskiOctahedron n ∩ {p | p 2 = 1 - r / 2 ^ n}

/-- Definitional unfolding of `sectionReal`. -/
lemma sectionReal_def (n : ℕ) (r : ℝ) :
    sectionReal n r = sierpinskiOctahedron n ∩ {p | p 2 = 1 - r / 2 ^ n} := rfl

/-- The `m`-th integer horizontal cross-section `H_{n, m} := S_n ∩ {z = 1 - m / 2 ^ n}` of `S_n`.
-/
noncomputable def sectionH (n m : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  sectionReal n (m : ℝ)

/-- Definitional unfolding of `sectionH`. -/
lemma sectionH_def (n m : ℕ) :
    sectionH n m = sierpinskiOctahedron n ∩ {p | p 2 = 1 - (m : ℝ) / 2 ^ n} := rfl

end OctahedronAndIFS

end Papers.arxiv_2602_20182
