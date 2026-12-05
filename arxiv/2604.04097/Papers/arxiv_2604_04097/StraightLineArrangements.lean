module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.PseudolineBijection
public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
import Mathlib.Tactic.FinCases

/-!
# Block-Colored Straight-Line Arrangements and Projective Completion

This module formalizes simple non-parallel block-colored straight-line arrangements in the
Euclidean plane $\mathbb{R}^2$ (`BlockStraightLineArrangement`), their induced rank-3 block
signotopes and crossing-$x$ potential characterization (`plaInducedOrientation_arc_iff_crossX`),
their projective completion to topological line arrangements in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ via `HyperplaneArrangement.cone` and
`Projectivization.orthogonalLine`, and a concrete $2 \times 3$ straight-line witness
(`fig1StraightLineArrangement`), supporting **Theorem 1** of Sandro M. Roch, *Signotopes Induce
Unique Sink
Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 2, lines 114–145:
  `BlockStraightLineArrangement`, `BlockStraightLineArrangement.toBlockColoredArrangement`,
  `BlockStraightLineArrangement.plaInducedOrientation_arc_iff_crossX`,
  `BlockStraightLineArrangement.isTopologicalLineArrangement_projLines`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped LinearAlgebra.Projectivization

/-! ### 1. Block-colored straight-line arrangements in `ℝ²` -/

/-- A simple, pairwise non-parallel block-colored arrangement of `r` red and `b` blue straight
lines in $\mathbb{R}^2$ (`Fin 2 → ℝ`), modeled as affine forms `lines : Fin (r + b) → ...`
evaluated via `HyperplaneArrangement.eval`, ordered counterclockwise by strictly increasing slopes
in a linear frame `frame`, with red lines `0, ..., r - 1` and blue lines `r, ..., r + b - 1`
(Section 2, lines 114–116, 137–145). -/
structure BlockStraightLineArrangement (r b : ℕ) where
  /-- At least one red line. -/
  hr : 1 ≤ r
  /-- At least one blue line. -/
  hb : 1 ≤ b
  /-- The affine line equations `(f_i, c_i)` representing `{x | eval (lines i) x = 0}`. -/
  lines : Fin (r + b) → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ
  /-- Every line has a nonzero linear functional. -/
  nonzero : HyperplaneArrangement.IsNonzeroAffine lines
  /-- Linear coordinate frame ordering the lines counterclockwise by slope. -/
  frame : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)
  /-- Line slopes in the coordinate frame `frame`. -/
  slope : Fin (r + b) → ℝ
  /-- Line intercepts in the coordinate frame `frame`. -/
  intercept : Fin (r + b) → ℝ
  /-- Positive normal scales relating `lines i` to `slope i * x 0 + intercept i - x 1`. -/
  scale : Fin (r + b) → ℝ
  /-- Each scale factor is strictly positive. -/
  scale_pos : ∀ i, 0 < scale i
  /-- Exact evaluation formula for `lines i` in the frame `frame`. -/
  lines_eq : ∀ i x,
    HyperplaneArrangement.eval (lines i) (frame x) =
      scale i * (slope i * x 0 + intercept i - x 1)
  /-- Strictly increasing slopes (counterclockwise ordering, hence pairwise non-parallel). -/
  slope_strictMono : StrictMono slope
  /-- Simplicity: no three lines meet at a common point in $\mathbb{R}^2$. -/
  noThreeConcurrent : ∀ i j k : Fin (r + b), i < j → j < k →
    ¬∃ x : Fin 2 → ℝ,
      HyperplaneArrangement.eval (lines i) x = 0 ∧
      HyperplaneArrangement.eval (lines j) x = 0 ∧
      HyperplaneArrangement.eval (lines k) x = 0

namespace BlockStraightLineArrangement

/-- The $x$-coordinate of the unique intersection of lines `i` and `j` in the slope-ordered
frame (`slope j ≠ slope i` for `i ≠ j`). -/
noncomputable def crossX {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i j : Fin (r + b)) : ℝ :=
  (L.intercept i - L.intercept j) / (L.slope j - L.slope i)

lemma crossX_def {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i j : Fin (r + b)) :
    L.crossX i j = (L.intercept i - L.intercept j) / (L.slope j - L.slope i) := rfl

lemma crossX_comm {r b : ℕ} (L : BlockStraightLineArrangement r b) (i j : Fin (r + b)) :
    L.crossX j i = L.crossX i j := by
  simp only [crossX]
  rw [← neg_sub (L.intercept i) (L.intercept j), ← neg_sub (L.slope j) (L.slope i), neg_div_neg_eq]

/-- Pairwise non-parallelism of distinct lines in `L`. -/
theorem nonParallel {r b : ℕ} (L : BlockStraightLineArrangement r b) {i j : Fin (r + b)}
    (hij : i ≠ j) : ¬∃ a : ℝ, (L.lines i).1 = a • (L.lines j).1 := by
  rintro ⟨a, ha⟩
  have heval (v : Fin 2 → ℝ) :
      (L.lines i).1 (L.frame v) =
        L.scale i * (L.slope i * v 0 - v 1) := by
    have h0 := L.lines_eq i 0
    have hv := L.lines_eq i v
    simp only [HyperplaneArrangement.eval_def, map_zero, Pi.zero_apply, mul_zero, zero_add] at h0 hv
    linarith
  have heval' (v : Fin 2 → ℝ) :
      (L.lines j).1 (L.frame v) =
        L.scale j * (L.slope j * v 0 - v 1) := by
    have h0 := L.lines_eq j 0
    have hv := L.lines_eq j v
    simp only [HyperplaneArrangement.eval_def, map_zero, Pi.zero_apply, mul_zero, zero_add] at h0 hv
    linarith
  have h1 := LinearMap.congr_fun ha (L.frame ![0, 1])
  have h0 := LinearMap.congr_fun ha (L.frame ![1, 0])
  simp only [LinearMap.smul_apply, smul_eq_mul, heval, heval', Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_sub, sub_zero] at h1 h0
  have ha_eq : a = L.scale i / L.scale j := by
    have hsj := (L.scale_pos j).ne'
    field_simp; linarith
  rw [ha_eq] at h0
  have hsi := (L.scale_pos i).ne'
  have hsj := (L.scale_pos j).ne'
  have hsl : L.slope i = L.slope j := by
    field_simp at h0; exact h0
  exact hij (L.slope_strictMono.injective hsl)

/-- The 3-line determinant characterizing the orientation of triple `(i, j, k)`. -/
def tripleDet {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i j k : Fin (r + b)) : ℝ :=
  (L.slope j - L.slope i) * (L.intercept k - L.intercept i) -
    (L.slope k - L.slope i) * (L.intercept j - L.intercept i)

/-- Simplicity guarantees `tripleDet i j k ≠ 0` whenever `i < j < k`. -/
theorem tripleDet_ne_zero {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {i j k : Fin (r + b)} (hij : i < j) (hjk : j < k) : L.tripleDet i j k ≠ 0 := by
  intro hdet
  set X := L.crossX i j
  set Y := L.slope i * X + L.intercept i
  have hmij : L.slope j - L.slope i ≠ 0 := sub_ne_zero.mpr (L.slope_strictMono hij).ne'
  have hXi : L.slope i * X + L.intercept i - Y = 0 := by ring
  have hXj : L.slope j * X + L.intercept j - Y = 0 := by
    dsimp [X, Y, crossX]; field_simp [hmij]; ring
  have hXk : L.slope k * X + L.intercept k - Y = 0 := by
    have hmul : (L.slope j - L.slope i) * (L.slope k * X + L.intercept k - Y) = 0 := by
      have hX : (L.slope j - L.slope i) * X = L.intercept i - L.intercept j := by
        dsimp [X, crossX]; field_simp [hmij]
      have hd : (L.slope j - L.slope i) * (L.intercept k - L.intercept i) =
          (L.slope k - L.slope i) * (L.intercept j - L.intercept i) := sub_eq_zero.mp hdet
      dsimp [Y]
      linear_combination (L.slope k - L.slope i) * hX + hd
    exact (mul_eq_zero.mp hmul).resolve_left hmij
  refine L.noThreeConcurrent i j k hij hjk ⟨L.frame ![X, Y], ?_, ?_, ?_⟩
  · rw [L.lines_eq]; simp [hXi]
  · rw [L.lines_eq]; simp [hXj]
  · rw [L.lines_eq]; simp [hXk]

/-- Grassmann–Plücker determinant identity `(B)` for four slopes/intercepts. -/
private lemma tripleDet_plucker_B {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i j k l : Fin (r + b)) :
    (L.slope j - L.slope i) * L.tripleDet j k l +
      (L.slope l - L.slope j) * L.tripleDet i j k =
      (L.slope k - L.slope j) * L.tripleDet i j l := by
  simp only [tripleDet]; ring

/-- Grassmann–Plücker determinant identity `(D)` for four slopes/intercepts. -/
private lemma tripleDet_plucker_D {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i j k l : Fin (r + b)) :
    (L.slope l - L.slope i) * L.tripleDet j k l +
      (L.slope l - L.slope k) * L.tripleDet i j l =
      (L.slope l - L.slope j) * L.tripleDet i k l := by
  simp only [tripleDet]; ring

/-- The boolean 3-signotope map `chi` on 3-subsets of `{1, ..., r + b}` induced by `L`. -/
noncomputable def chi {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (T : Finset ℕ) : Bool := by
  classical
  exact match sortedList T with
  | [x, y, z] =>
    if h : 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ r + b then
      decide (L.tripleDet ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩ < 0)
    else false
  | _ => false

theorem chi_triple {r b : ℕ} (L : BlockStraightLineArrangement r b) {x y z : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ r + b) :
    L.chi {x, y, z} =
      decide (L.tripleDet ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩ < 0) := by
  classical
  unfold chi
  rw [sortedList_triple hxy hyz]
  have hcond : 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ r + b := ⟨hx, hxy, hyz, hz⟩
  exact dite_eq_left hcond

/-- `L.chi` is a valid 3-signotope on `{1, ..., r + b}`, proved via the two Grassmann–Plücker
determinant identities `tripleDet_plucker_B` and `tripleDet_plucker_D`. -/
theorem isSignotope_chi {r b : ℕ} (L : BlockStraightLineArrangement r b) :
    IsSignotope 3 (Finset.Icc 1 (r + b)) L.chi := by
  apply isSignotope_three_of_forall_quad
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ h₁₂ h₂₃ h₃₄
  rw [Finset.mem_Icc] at ha₁ ha₂ ha₃ ha₄
  rw [L.chi_triple ha₂.1 h₂₃ h₃₄ ha₄.2, L.chi_triple ha₁.1 (h₁₂.trans h₂₃) h₃₄ ha₄.2,
    L.chi_triple ha₁.1 h₁₂ (h₂₃.trans h₃₄) ha₄.2, L.chi_triple ha₁.1 h₁₂ h₂₃ (by omega)]
  set i₁ : Fin (r + b) := ⟨a₁ - 1, by omega⟩
  set i₂ : Fin (r + b) := ⟨a₂ - 1, by omega⟩
  set i₃ : Fin (r + b) := ⟨a₃ - 1, by omega⟩
  set i₄ : Fin (r + b) := ⟨a₄ - 1, by omega⟩
  have hlt₁₂ : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  have hlt₂₃ : i₂ < i₃ := Fin.mk_lt_mk.mpr (by omega)
  have hlt₃₄ : i₃ < i₄ := Fin.mk_lt_mk.mpr (by omega)
  have hm₁₂ : 0 < L.slope i₂ - L.slope i₁ := sub_pos.mpr (L.slope_strictMono hlt₁₂)
  have hm₂₃ : 0 < L.slope i₃ - L.slope i₂ := sub_pos.mpr (L.slope_strictMono hlt₂₃)
  have hm₃₄ : 0 < L.slope i₄ - L.slope i₃ := sub_pos.mpr (L.slope_strictMono hlt₃₄)
  have hm₁₄ : 0 < L.slope i₄ - L.slope i₁ :=
    sub_pos.mpr (L.slope_strictMono (hlt₁₂.trans (hlt₂₃.trans hlt₃₄)))
  have hm₂₄ : 0 < L.slope i₄ - L.slope i₂ :=
    sub_pos.mpr (L.slope_strictMono (hlt₂₃.trans hlt₃₄))
  have hne0 := L.tripleDet_ne_zero hlt₂₃ hlt₃₄
  have hne1 := L.tripleDet_ne_zero (hlt₁₂.trans hlt₂₃) hlt₃₄
  have hne2 := L.tripleDet_ne_zero hlt₁₂ (hlt₂₃.trans hlt₃₄)
  have hne3 := L.tripleDet_ne_zero hlt₁₂ hlt₂₃
  have hB := L.tripleDet_plucker_B i₁ i₂ i₃ i₄
  have hD := L.tripleDet_plucker_D i₁ i₂ i₃ i₄
  have hsplit (x : ℝ) (hx : x ≠ 0) :
      (x < 0 ∧ decide (x < 0) = true) ∨ (0 < x ∧ decide (x < 0) = false) :=
    hx.lt_or_gt.elim (fun h ↦ Or.inl ⟨h, decide_eq_true h⟩)
      (fun h ↦ Or.inr ⟨h, decide_eq_false (not_lt_of_gt h)⟩)
  rcases hsplit _ hne0 with ⟨h0, hd0⟩ | ⟨h0, hd0⟩ <;>
  rcases hsplit _ hne1 with ⟨h1, hd1⟩ | ⟨h1, hd1⟩ <;>
  rcases hsplit _ hne2 with ⟨h2, hd2⟩ | ⟨h2, hd2⟩ <;>
  rcases hsplit _ hne3 with ⟨h3, hd3⟩ | ⟨h3, hd3⟩
  all_goals first
    | (rw [hd0, hd1, hd2, hd3]; decide)
    | exact False.elim (by nlinarith)

/-- The `BlockColoredArrangement r b` induced by a `BlockStraightLineArrangement r b`. -/
noncomputable def toBlockColoredArrangement {r b : ℕ}
    (L : BlockStraightLineArrangement r b) : BlockColoredArrangement r b where
  hr := L.hr
  hb := L.hb
  chi := L.chi
  isSignotope := L.isSignotope_chi

lemma tripleDet_lt_zero_iff_crossX {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {i j k : Fin (r + b)} (hij : i < j) (hjk : j < k) :
    L.tripleDet i j k < 0 ↔ L.crossX i j < L.crossX i k := by
  have hmij : 0 < L.slope j - L.slope i := sub_pos.mpr (L.slope_strictMono hij)
  have hmik : 0 < L.slope k - L.slope i := sub_pos.mpr (L.slope_strictMono (hij.trans hjk))
  have hid : L.crossX i k - L.crossX i j =
      -(L.tripleDet i j k) / ((L.slope k - L.slope i) * (L.slope j - L.slope i)) := by
    simp only [crossX, tripleDet]
    field_simp [hmij.ne', hmik.ne']
    ring
  rw [← sub_pos (b := L.crossX i j), hid, div_pos_iff_of_pos_right (mul_pos hmik hmij)]
  exact neg_pos.symm

lemma tripleDet_gt_zero_iff_crossX {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {i j k : Fin (r + b)} (hij : i < j) (hjk : j < k) :
    0 < L.tripleDet i j k ↔ L.crossX i k < L.crossX i j := by
  have hmij : 0 < L.slope j - L.slope i := sub_pos.mpr (L.slope_strictMono hij)
  have hmik : 0 < L.slope k - L.slope i := sub_pos.mpr (L.slope_strictMono (hij.trans hjk))
  have hid : L.crossX i j - L.crossX i k =
      L.tripleDet i j k / ((L.slope k - L.slope i) * (L.slope j - L.slope i)) := by
    simp only [crossX, tripleDet]
    field_simp [hmij.ne', hmik.ne']
    ring
  rw [← sub_pos (b := L.crossX i k), hid, div_pos_iff_of_pos_right (mul_pos hmik hmij)]

lemma tripleDet_lt_zero_iff_crossX_right {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {i j k : Fin (r + b)} (hij : i < j) (hjk : j < k) :
    L.tripleDet i j k < 0 ↔ L.crossX i k < L.crossX j k := by
  have hmjk : 0 < L.slope k - L.slope j := sub_pos.mpr (L.slope_strictMono hjk)
  have hmik : 0 < L.slope k - L.slope i := sub_pos.mpr (L.slope_strictMono (hij.trans hjk))
  have hid : L.crossX j k - L.crossX i k =
      -(L.tripleDet i j k) / ((L.slope k - L.slope j) * (L.slope k - L.slope i)) := by
    simp only [crossX, tripleDet]
    field_simp [hmjk.ne', hmik.ne']
    ring
  rw [← sub_pos (b := L.crossX i k), hid, div_pos_iff_of_pos_right (mul_pos hmjk hmik)]
  exact neg_pos.symm

lemma tripleDet_gt_zero_iff_crossX_right {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {i j k : Fin (r + b)} (hij : i < j) (hjk : j < k) :
    0 < L.tripleDet i j k ↔ L.crossX j k < L.crossX i k := by
  have hmjk : 0 < L.slope k - L.slope j := sub_pos.mpr (L.slope_strictMono hjk)
  have hmik : 0 < L.slope k - L.slope i := sub_pos.mpr (L.slope_strictMono (hij.trans hjk))
  have hid : L.crossX i k - L.crossX j k =
      L.tripleDet i j k / ((L.slope k - L.slope j) * (L.slope k - L.slope i)) := by
    simp only [crossX, tripleDet]
    field_simp [hmjk.ne', hmik.ne']
    ring
  rw [← sub_pos (b := L.crossX j k), hid, div_pos_iff_of_pos_right (mul_pos hmjk hmik)]

/-- Potential characterization of `plaInducedOrientation` for a straight-line arrangement:
every arc `u → v` on `plaSubgrid` corresponds to strictly decreasing intersection $x$-coordinate
(hence strictly increasing dual LP objective). -/
theorem plaInducedOrientation_arc_iff_crossX {r b : ℕ} (L : BlockStraightLineArrangement r b)
    {u v : Fin 2 → ℕ}
    (hu : u ∈ L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts)
    (hv : v ∈ L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts) :
    L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation.arc u v ↔
      GridAdj u v ∧
        L.crossX ⟨v 1 - 1, by
            have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hv 1); omega⟩
          ⟨v 0 - 1, by
            have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hv 0); omega⟩ <
        L.crossX ⟨u 1 - 1, by
            have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hu 1); omega⟩
          ⟨u 0 - 1, by
            have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hu 0); omega⟩ := by
  set B := L.toBlockColoredArrangement.toBlockSignotope
  have hu0 := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hu 0)
  have hu1 := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hu 1)
  have hv0 := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hv 0)
  have hv1 := Finset.mem_Icc.mp (Subgrid.mem_verts.mp hv 1)
  refine ⟨fun harc ↦ ?_, fun ⟨hadj, hlt⟩ ↦ ?_⟩
  · have hadj := B.plaInducedOrientation.arc_gridAdj harc
    refine ⟨hadj, ?_⟩
    rcases Fin.exists_fin_two.mp hadj with h0 | h1
    · have h1eq : u 1 = v 1 := h0.2 1 (by decide)
      rw [vec2_eq_pair u, vec2_eq_pair v, ← h1eq] at harc
      have hne : u 0 ≠ v 0 := h0.1
      simp only [← h1eq]
      rcases lt_or_gt_of_ne hne with hlt0 | hgt0
      · have hnot : ¬B.plaInducedOrientation.arc ![v 0, u 1] ![u 0, u 1] :=
          fun h ↦ B.plaInducedOrientation.arc_asymm harc h
        rw [plaArc_zero_iff_chi B hlt0] at hnot
        have hchi : L.chi {u 1, u 0, v 0} = false := by
          cases h : L.chi {u 1, u 0, v 0} with
          | false => rfl
          | true => exact False.elim (hnot h)
        rw [L.chi_triple hu1.1 (by omega) hlt0 hv0.2, decide_eq_false_iff_not, not_lt] at hchi
        have hgt := (L.tripleDet_ne_zero (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).lt_or_gt.resolve_left (not_lt.mpr hchi)
        exact (L.tripleDet_gt_zero_iff_crossX (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mp hgt
      · rw [plaArc_zero_iff_chi B hgt0] at harc
        change L.chi {u 1, v 0, u 0} = true at harc
        rw [L.chi_triple hu1.1 (by omega) hgt0 hu0.2, decide_eq_true_eq] at harc
        exact (L.tripleDet_lt_zero_iff_crossX (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mp harc
    · have h0eq : u 0 = v 0 := h1.2 0 (by decide)
      rw [vec2_eq_pair u, vec2_eq_pair v, ← h0eq] at harc
      have hne : u 1 ≠ v 1 := h1.1
      simp only [← h0eq]
      rcases lt_or_gt_of_ne hne with hlt1 | hgt1
      · have hnot : ¬B.plaInducedOrientation.arc ![u 0, v 1] ![u 0, u 1] :=
          fun h ↦ B.plaInducedOrientation.arc_asymm harc h
        rw [plaArc_one_iff_chi B hlt1] at hnot
        have hchi : L.chi {u 1, v 1, u 0} = false := by
          cases h : L.chi {u 1, v 1, u 0} with
          | false => rfl
          | true => exact False.elim (hnot h)
        rw [L.chi_triple hu1.1 hlt1 (by omega) hu0.2, decide_eq_false_iff_not, not_lt] at hchi
        have hgt := (L.tripleDet_ne_zero (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).lt_or_gt.resolve_left (not_lt.mpr hchi)
        exact (L.tripleDet_gt_zero_iff_crossX_right (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mp hgt
      · rw [plaArc_one_iff_chi B hgt1] at harc
        change L.chi {v 1, u 1, u 0} = true at harc
        rw [L.chi_triple hv1.1 hgt1 (by omega) hu0.2, decide_eq_true_eq] at harc
        exact (L.tripleDet_lt_zero_iff_crossX_right (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mp harc
  · rcases Fin.exists_fin_two.mp hadj with h0 | h1
    · have h1eq : u 1 = v 1 := h0.2 1 (by decide)
      rw [vec2_eq_pair u, vec2_eq_pair v, ← h1eq]
      simp only [← h1eq] at hlt
      rcases lt_or_gt_of_ne h0.1 with hlt0 | hgt0
      · rw [← B.plaInducedOrientation.not_arc_iff_arc
          (adjInDim_zero_pair (ne_of_lt hlt0).symm (u 1)).gridAdj,
          plaArc_zero_iff_chi B hlt0]
        change L.chi {u 1, u 0, v 0} ≠ true
        rw [L.chi_triple hu1.1 (by omega) hlt0 hv0.2, ne_eq, decide_eq_true_eq, not_lt]
        exact ((L.tripleDet_gt_zero_iff_crossX (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mpr hlt).le
      · rw [plaArc_zero_iff_chi B hgt0]
        change L.chi {u 1, v 0, u 0} = true
        rw [L.chi_triple hu1.1 (by omega) hgt0 hu0.2, decide_eq_true_eq]
        exact (L.tripleDet_lt_zero_iff_crossX (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mpr hlt
    · have h0eq : u 0 = v 0 := h1.2 0 (by decide)
      rw [vec2_eq_pair u, vec2_eq_pair v, ← h0eq]
      simp only [← h0eq] at hlt
      rcases lt_or_gt_of_ne h1.1 with hlt1 | hgt1
      · rw [← B.plaInducedOrientation.not_arc_iff_arc
          (adjInDim_one_pair (u 0) (ne_of_lt hlt1).symm).gridAdj,
          plaArc_one_iff_chi B hlt1]
        change L.chi {u 1, v 1, u 0} ≠ true
        rw [L.chi_triple hu1.1 hlt1 (by omega) hu0.2, ne_eq, decide_eq_true_eq, not_lt]
        exact ((L.tripleDet_gt_zero_iff_crossX_right (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mpr hlt).le
      · rw [plaArc_one_iff_chi B hgt1]
        change L.chi {v 1, u 1, u 0} = true
        rw [L.chi_triple hv1.1 hgt1 (by omega) hu0.2, decide_eq_true_eq]
        exact (L.tripleDet_lt_zero_iff_crossX_right (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega))).mpr hlt

/-! ### 2. Projective completion via `HyperplaneArrangement.cone` and `orthogonalLine` -/

lemma dualVec_ne_zero {h : ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hh : h.1 ≠ 0) :
    (![h.1 (Pi.single 0 1), h.1 (Pi.single 1 1), -h.2] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  apply hh; refine LinearMap.ext fun v ↦ ?_
  have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp
  have h0 : h.1 (Pi.single 0 1) = 0 := by simpa using congrFun hzero 0
  have h1 : h.1 (Pi.single 1 1) = 0 := by simpa using congrFun hzero 1
  rw [hv, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero]; rfl

/-- Projective dual point in `ℙ ℝ (Fin 3 → ℝ)` representing the projective closure of line `i`
(`HyperplaneArrangement.coneForm (L.lines i)` in homogeneous coordinates `(x₀, x₁, z)`). -/
noncomputable def projDual {r b : ℕ} (L : BlockStraightLineArrangement r b) (i : Fin (r + b)) :
    ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ
    ![(L.lines i).1 (Pi.single 0 1), (L.lines i).1 (Pi.single 1 1), -(L.lines i).2]
    (dualVec_ne_zero ((HyperplaneArrangement.isNonzeroAffine_def _).mp L.nonzero i))

/-- Homogenizing `eval (L.lines i) x = 0` gives exact projective incidence on `orthogonalLine`. -/
theorem mem_orthogonalLine_projDual_iff {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i : Fin (r + b)) (x : Fin 2 → ℝ) :
    Projectivization.mk ℝ (![x 0, x 1, 1] : Fin 3 → ℝ) (by simp) ∈
        Projectivization.orthogonalLine (L.projDual i) ↔
      HyperplaneArrangement.eval (L.lines i) x = 0 := by
  rw [Projectivization.mem_orthogonalLine_iff, projDual, Projectivization.orthogonal_mk]
  have hx : x = x 0 • Pi.single (0 : Fin 2) 1 + x 1 • Pi.single (1 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp
  have hdot :
      (![x 0, x 1, 1] : Fin 3 → ℝ) ⬝ᵥ
          ![(L.lines i).1 (Pi.single 0 1), (L.lines i).1 (Pi.single 1 1), -(L.lines i).2] =
        HyperplaneArrangement.eval (L.lines i) x := by
    rw [HyperplaneArrangement.eval_def]
    conv_rhs => rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [hdot]

/-- Exact match between `coneForm (L.lines i)` under `snocLinearEquiv` and `projDual i`. -/
theorem coneForm_eval_eq_dotProduct {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (i : Fin (r + b)) (p : (Fin 2 → ℝ) × ℝ) :
    HyperplaneArrangement.coneForm (L.lines i) p =
      (HyperplaneArrangement.snocLinearEquiv ℝ 2 p) ⬝ᵥ
        ![(L.lines i).1 (Pi.single 0 1), (L.lines i).1 (Pi.single 1 1), -(L.lines i).2] := by
  have hp : p.1 = p.1 0 • Pi.single (0 : Fin 2) 1 + p.1 1 • Pi.single (1 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp
  rw [HyperplaneArrangement.coneForm_apply, HyperplaneArrangement.snocLinearEquiv_apply]
  conv_lhs => rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [dotProduct, Fin.sum_univ_three, Fin.snoc]
  ring

/-- Projective completion of `L` in `ℙ ℝ (Fin 3 → ℝ)` together with the line at infinity
`z = 0` forms a `TopologicalSpace.IsTopologicalLineArrangement`. -/
theorem isTopologicalLineArrangement_projLines {r b : ℕ} (L : BlockStraightLineArrangement r b) :
    TopologicalSpace.IsTopologicalLineArrangement
        (Projectivization.orthogonalLine '' Set.range L.projDual) ∧
      TopologicalSpace.IsTopologicalLineArrangement
        (Projectivization.orthogonalLine ''
          (insert (Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp))
            (Set.range L.projDual))) :=
  ⟨Projectivization.isTopologicalLineArrangement_image_orthogonalLine _,
   Projectivization.isTopologicalLineArrangement_image_orthogonalLine _⟩

end BlockStraightLineArrangement

/-! ### 3. Concrete $2 \times 3$ non-vacuity straight-line witness -/

/-- Affine line `y = m x + c` represented as `((x ↦ m * x 0 - x 1), -c)` in `Fin 2 → ℝ`. -/
noncomputable def affineLineOfSlope (m c : ℝ) : ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  ({ toFun := fun x ↦ m * x 0 - x 1
     map_add' := fun x y ↦ by simp; ring
     map_smul' := fun a x ↦ by simp; ring }, -c)

theorem affineLineOfSlope_eval (m c : ℝ) (x : Fin 2 → ℝ) :
    HyperplaneArrangement.eval (affineLineOfSlope m c) x = m * x 0 + c - x 1 := by
  simp [affineLineOfSlope]; ring

theorem affineLineOfSlope_ne_zero (m c : ℝ) : (affineLineOfSlope m c).1 ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h ![0, 1]
  simp [affineLineOfSlope] at hv

/-- Concrete $2 \times 3$ simple non-parallel block-colored straight-line arrangement
($r = 3$ red lines, $b = 2$ blue lines). -/
noncomputable def fig1StraightLineArrangement : BlockStraightLineArrangement 3 2 where
  hr := by decide
  hb := by decide
  lines := fun k ↦ affineLineOfSlope (![-2, -1, 0, 1, 2] k) (![0, 1, 3, 0, 2] k)
  nonzero := (HyperplaneArrangement.isNonzeroAffine_def _).mpr fun k ↦
    affineLineOfSlope_ne_zero _ _
  frame := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  slope := ![-2, -1, 0, 1, 2]
  intercept := ![0, 1, 3, 0, 2]
  scale := fun _ ↦ 1
  scale_pos _ := one_pos
  lines_eq i x := by simp [affineLineOfSlope_eval]
  slope_strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  noThreeConcurrent i j k hij hjk := by
    rintro ⟨x, hxi, hxj, hxk⟩
    simp only [affineLineOfSlope_eval] at hxi hxj hxk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) |
        (dsimp at hxi hxj hxk; linarith)

end Papers.arxiv_2604_04097
