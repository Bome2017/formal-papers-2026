/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Hu and Yumo Liu,
   "A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles",
   arXiv:2609.00583 (v1), https://arxiv.org/abs/2609.00583.
   Original paper copyright (c) 2026 Gary Hu and Yumo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Papers.arxiv_2609_00583.TriangularVoronoi

import Mathlib.Order.Prod.Lex.Basic

/-!
# Half-Open Hexagonal Voronoi Tiling of the Complex Plane (`arXiv:2609.00583v1`)

This module constructs the half-open Voronoi cell $V \subset H_0$ obtained by lexicographic
boundary tie-breaking (`arXiv:2609.00583v1`, Section 2, proved under standard Lean axioms) and
proves its coordinate inequalities, interior containment, Borel measurability, and the exact
partition of $\mathbb{C}$ by both unscaled and $(5/6)$-scaled $L$-translates of $V$.

## Main declarations

* `Papers.arxiv_2609_00583.halfOpenVoronoiCell`,
  `Papers.arxiv_2609_00583.halfOpenVoronoiCell_subset_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.mem_halfOpenVoronoiCell_coord_iff`,
  `Papers.arxiv_2609_00583.interior_triangularVoronoiCell_subset_halfOpenVoronoiCell`,
  `Papers.arxiv_2609_00583.measurableSet_halfOpenVoronoiCell`,
  `Papers.arxiv_2609_00583.existsUnique_vadd_halfOpenVoronoiCell`,
  `Papers.arxiv_2609_00583.existsUnique_scaled_vadd_halfOpenVoronoiCell`.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Section 2 (lines 66--73): `Papers.arxiv_2609_00583.halfOpenVoronoiCell`,
    `Papers.arxiv_2609_00583.existsUnique_vadd_halfOpenVoronoiCell`,
    `Papers.arxiv_2609_00583.existsUnique_scaled_vadd_halfOpenVoronoiCell`.
  - Section 3 Remark 1 (line 127):
    `Papers.arxiv_2609_00583.interior_triangularVoronoiCell_subset_halfOpenVoronoiCell`,
    `Papers.arxiv_2609_00583.measurableSet_halfOpenVoronoiCell`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_00583

/-! ### Half-open Voronoi cell $V$ and exact tiling partition -/

/-- The half-open Voronoi cell $V \subset H_0$ obtained by lexicographic tie-breaking on the
boundary. -/
noncomputable def halfOpenVoronoiCell : Set ℂ :=
  {z ∈ triangularVoronoiCell |
    ∀ p q : ℤ, (p < 0 ∨ (p = 0 ∧ q < 0)) →
      dist z 0 < dist z ((p : ℂ) + (q : ℂ) * sixthRoot)}

/-- Definitional unfolding of `halfOpenVoronoiCell`. -/
theorem halfOpenVoronoiCell_def :
    halfOpenVoronoiCell =
      {z ∈ triangularVoronoiCell |
        ∀ p q : ℤ, (p < 0 ∨ (p = 0 ∧ q < 0)) →
          dist z 0 < dist z ((p : ℂ) + (q : ℂ) * sixthRoot)} := rfl

/-- Inclusion $V \subseteq H_0$. -/
theorem halfOpenVoronoiCell_subset_triangularVoronoiCell :
    halfOpenVoronoiCell ⊆ triangularVoronoiCell := fun _ hz ↦ hz.1

/-- Lattice-coordinate characterization of the half-open Voronoi cell $V$. -/
theorem mem_halfOpenVoronoiCell_coord_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * sixthRoot ∈ halfOpenVoronoiCell ↔
      -1 < 2 * x + y ∧ 2 * x + y ≤ 1 ∧ -1 < x + 2 * y ∧ x + 2 * y ≤ 1 ∧
        -1 ≤ y - x ∧ y - x < 1 := by
  constructor
  · rintro ⟨hcell, hstrict⟩
    obtain ⟨h1, h2, h3⟩ := (mem_triangularVoronoiCell_coord_iff x y).mp hcell
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3' := abs_le.mp h3
    have hlt : ∀ p q : ℤ, (p < 0 ∨ (p = 0 ∧ q < 0)) →
        0 < ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) -
          ((p : ℝ) * (2 * x + y) + (q : ℝ) * (x + 2 * y)) := by
      intro p q hpq
      have hdist := hstrict p q hpq
      have hsq : dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 <
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 :=
        pow_lt_pow_left₀ hdist dist_nonneg (by norm_num)
      have hdiff : dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 -
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 =
          ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) -
            ((p : ℝ) * (2 * x + y) + (q : ℝ) * (x + 2 * y)) := by
        simpa using sq_dist_add_mul_sixthRoot x y (p : ℝ) (q : ℝ)
      linarith
    have hm10 := hlt (-1) 0 (Or.inl (by omega))
    have h0m1 := hlt 0 (-1) (Or.inr ⟨rfl, by omega⟩)
    have hm11 := hlt (-1) 1 (Or.inl (by omega))
    norm_num at hm10 h0m1 hm11
    exact ⟨by linarith, h1'.2, by linarith, h2'.2, h3'.1, by linarith⟩
  · rintro ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩
    have h1 : |2 * x + y| ≤ 1 := abs_le.mpr ⟨h1l.le, h1u⟩
    have h2 : |x + 2 * y| ≤ 1 := abs_le.mpr ⟨h2l.le, h2u⟩
    have h3 : |y - x| ≤ 1 := abs_le.mpr ⟨h3l, h3u.le⟩
    refine ⟨(mem_triangularVoronoiCell_coord_iff x y).mpr ⟨h1, h2, h3⟩, fun p q hpq ↦ ?_⟩
    have hlam_ne : (p : ℂ) + (q : ℂ) * sixthRoot ≠ 0 := by
      intro hzero
      have hval : ((p : ℝ), (q : ℝ)) = (0, 0) := by
        apply triangularCoordEquiv.injective
        simpa [triangularCoordEquiv_apply] using hzero
      have hp0 : p = 0 :=
        Int.cast_injective (by simpa using congr_arg Prod.fst hval : (p : ℝ) = ((0 : ℤ) : ℝ))
      have hq0 : q = 0 :=
        Int.cast_injective (by simpa using congr_arg Prod.snd hval : (q : ℝ) = ((0 : ℤ) : ℝ))
      omega
    have hlam_mem : (p : ℂ) + (q : ℂ) * sixthRoot ∈ triangularLattice :=
      mem_triangularLattice_iff.mpr ⟨p, q, rfl⟩
    rcases norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice hlam_mem hlam_ne with
      hunit | hlarge
    · have hdiff_pos : 0 < dist ((x : ℂ) + (y : ℂ) * sixthRoot)
          ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 -
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 := by
        have hdiff := sq_dist_add_mul_sixthRoot x y (p : ℝ) (q : ℝ)
        push_cast at hdiff
        rw [hdiff]
        rcases unit_mem_triangularLattice_coords hunit with
          h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
        · exfalso; omega
        · norm_num; linarith
        · exfalso; omega
        · norm_num; linarith
        · exfalso; omega
        · norm_num; linarith
      have hsq_lt : dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 <
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt
    · exact dist_lt_of_norm_le_and_sqrt_three_le
        (norm_le_inv_sqrt_three_of_coord_le h1 h2 h3) hlarge

/-- The interior of $H_0$ is contained in $V$. -/
theorem interior_triangularVoronoiCell_subset_halfOpenVoronoiCell :
    interior triangularVoronoiCell ⊆ halfOpenVoronoiCell := by
  intro z hz
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hz_eq := triangularCoordEquiv_symm_eq z
  set x := (triangularCoordEquiv.symm z).1
  set y := (triangularCoordEquiv.symm z).2
  have hz_cell : z ∈ triangularVoronoiCell := interior_subset hz
  obtain ⟨h1, h2, h3⟩ := (mem_triangularVoronoiCell_coord_iff x y).mp (hz_eq ▸ hz_cell)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have hz_m1 : z - ((r / 2 : ℝ) : ℂ) ∈ triangularVoronoiCell :=
    interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - ((r / 2 : ℝ) : ℂ) - z = -((r / 2 : ℝ) : ℂ) := by ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith))
  have hz_m2 : z - ((r / 2 : ℝ) : ℂ) * sixthRoot ∈ triangularVoronoiCell :=
    interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - ((r / 2 : ℝ) : ℂ) * sixthRoot - z = -(((r / 2 : ℝ) : ℂ) * sixthRoot) := by
        ring
      rw [hsub, norm_neg, norm_mul, norm_sixthRoot, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith))
  have hnorm_rot : ‖sixthRoot - 1‖ = 1 := by
    have heq : sixthRoot - 1 = sixthRoot ^ 2 := sixthRoot_sq.symm
    rw [heq, norm_pow, norm_sixthRoot, one_pow]
  have hz_p3 : z + ((r / 2 : ℝ) : ℂ) * (sixthRoot - 1) ∈ triangularVoronoiCell :=
    interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z + ((r / 2 : ℝ) : ℂ) * (sixthRoot - 1) - z =
          ((r / 2 : ℝ) : ℂ) * (sixthRoot - 1) := by ring
      rw [hsub, norm_mul, hnorm_rot, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith))
  have hcoord1 : ((x - r / 2 : ℝ) : ℂ) + (y : ℂ) * sixthRoot ∈ triangularVoronoiCell := by
    convert hz_m1 using 1
    rw [← hz_eq]
    push_cast
    ring
  have hcoord2 : (x : ℂ) + ((y - r / 2 : ℝ) : ℂ) * sixthRoot ∈ triangularVoronoiCell := by
    convert hz_m2 using 1
    rw [← hz_eq]
    push_cast
    ring
  have hcoord3 : ((x - r / 2 : ℝ) : ℂ) + ((y + r / 2 : ℝ) : ℂ) * sixthRoot ∈
      triangularVoronoiCell := by
    convert hz_p3 using 1
    rw [← hz_eq]
    push_cast
    ring
  have hc1 := abs_le.mp ((mem_triangularVoronoiCell_coord_iff _ _).mp hcoord1).1
  have hc2 := abs_le.mp ((mem_triangularVoronoiCell_coord_iff _ _).mp hcoord2).2.1
  have hc3 := abs_le.mp ((mem_triangularVoronoiCell_coord_iff _ _).mp hcoord3).2.2
  rw [← hz_eq, mem_halfOpenVoronoiCell_coord_iff]
  exact ⟨by linarith, h1'.2, by linarith, h2'.2, h3'.1, by linarith⟩

private noncomputable def halfOpenCoord1 (z : ℂ) : ℝ :=
  2 * (triangularCoordEquiv.symm z).1 + (triangularCoordEquiv.symm z).2

private noncomputable def halfOpenCoord2 (z : ℂ) : ℝ :=
  (triangularCoordEquiv.symm z).1 + 2 * (triangularCoordEquiv.symm z).2

private noncomputable def halfOpenCoord3 (z : ℂ) : ℝ :=
  (triangularCoordEquiv.symm z).2 - (triangularCoordEquiv.symm z).1

private lemma continuous_coordEquiv_symm :
    Continuous (triangularCoordEquiv.symm : ℂ → ℝ × ℝ) := by
  have heq : (triangularCoordEquiv.symm : ℂ → ℝ × ℝ) =
      fun z ↦ (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3) := rfl
  rw [heq]
  exact (Complex.continuous_re.sub (Complex.continuous_im.div_const _)).prodMk
    ((continuous_const.mul Complex.continuous_im).div_const _)

private lemma continuous_halfOpenCoord1 : Continuous halfOpenCoord1 :=
  (continuous_const.mul (continuous_fst.comp continuous_coordEquiv_symm)).add
    (continuous_snd.comp continuous_coordEquiv_symm)

private lemma continuous_halfOpenCoord2 : Continuous halfOpenCoord2 :=
  (continuous_fst.comp continuous_coordEquiv_symm).add
    (continuous_const.mul (continuous_snd.comp continuous_coordEquiv_symm))

private lemma continuous_halfOpenCoord3 : Continuous halfOpenCoord3 :=
  (continuous_snd.comp continuous_coordEquiv_symm).sub
    (continuous_fst.comp continuous_coordEquiv_symm)

/-- The half-open Voronoi cell $V$ is Borel measurable in $\mathbb{C}$. -/
theorem measurableSet_halfOpenVoronoiCell : MeasurableSet halfOpenVoronoiCell := by
  have heq : halfOpenVoronoiCell =
      {z : ℂ | -1 < halfOpenCoord1 z} ∩ {z : ℂ | halfOpenCoord1 z ≤ 1} ∩
        {z : ℂ | -1 < halfOpenCoord2 z} ∩ {z : ℂ | halfOpenCoord2 z ≤ 1} ∩
        {z : ℂ | -1 ≤ halfOpenCoord3 z} ∩ {z : ℂ | halfOpenCoord3 z < 1} := by
    ext z
    have hz_eq := triangularCoordEquiv_symm_eq z
    nth_rw 1 [← hz_eq]
    rw [mem_halfOpenVoronoiCell_coord_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, halfOpenCoord1, halfOpenCoord2, halfOpenCoord3]
    tauto
  rw [heq]
  exact (((((isOpen_lt continuous_const continuous_halfOpenCoord1).measurableSet.inter
    (isClosed_le continuous_halfOpenCoord1 continuous_const).measurableSet).inter
    (isOpen_lt continuous_const continuous_halfOpenCoord2).measurableSet).inter
    (isClosed_le continuous_halfOpenCoord2 continuous_const).measurableSet).inter
    (isClosed_le continuous_const continuous_halfOpenCoord3).measurableSet).inter
    (isOpen_lt continuous_halfOpenCoord3 continuous_const).measurableSet

private noncomputable def latticePoint (pq : ℤ × ℤ) : ℂ :=
  (pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot

private lemma latticePoint_add (a b : ℤ × ℤ) :
    latticePoint (a.1 + b.1, a.2 + b.2) = latticePoint a + latticePoint b := by
  simp only [latticePoint]
  push_cast
  ring

private lemma finite_dist_latticePoint_le (w : ℂ) :
    {pq : ℤ × ℤ | dist w (latticePoint pq) ≤ dist w 0}.Finite := by
  set R : ℝ := 2 * dist w 0
  have hR : 0 ≤ R := by positivity
  set N : ℤ := ⌈2 * R⌉
  have hsub : {pq : ℤ × ℤ | dist w (latticePoint pq) ≤ dist w 0} ⊆
      ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro pq hpq
    have hdist_le : ‖latticePoint pq‖ ≤ R := by
      have htri : ‖latticePoint pq‖ ≤ ‖latticePoint pq - w‖ + ‖w‖ := by
        simpa using norm_add_le (latticePoint pq - w) w
      have h1 : ‖latticePoint pq - w‖ = dist w (latticePoint pq) := by
        rw [dist_eq_norm, norm_sub_rev]
      have h2 : ‖w‖ = dist w 0 := (dist_zero_right w).symm
      have hmem : dist w (latticePoint pq) ≤ dist w 0 := hpq
      linarith
    have hnorm_sq : ((pq.1 : ℝ) ^ 2 + (pq.1 : ℝ) * (pq.2 : ℝ) + (pq.2 : ℝ) ^ 2) ≤ R ^ 2 := by
      have h := norm_sq_add_mul_sixthRoot (pq.1 : ℝ) (pq.2 : ℝ)
      change ‖latticePoint pq‖ ^ 2 = _ at h
      rw [← h]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
    have h4 : (2 * (pq.1 : ℝ) + (pq.2 : ℝ)) ^ 2 + 3 * (pq.2 : ℝ) ^ 2 ≤ 4 * R ^ 2 := by linarith
    have h4' : ((pq.1 : ℝ) + 2 * (pq.2 : ℝ)) ^ 2 + 3 * (pq.1 : ℝ) ^ 2 ≤ 4 * R ^ 2 := by linarith
    have hp_sq : (pq.1 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [sq_nonneg ((pq.1 : ℝ) + 2 * pq.2)]
    have hq_sq : (pq.2 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [sq_nonneg (2 * (pq.1 : ℝ) + pq.2)]
    have hp_abs : |(pq.1 : ℝ)| ≤ 2 * R := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * R)]
      exact sq_le_sq.mp hp_sq
    have hq_abs : |(pq.2 : ℝ)| ≤ 2 * R := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * R)]
      exact sq_le_sq.mp hq_sq
    have hN : 2 * R ≤ (N : ℝ) := Int.le_ceil (2 * R)
    have hp_bounds := abs_le.mp hp_abs
    have hq_bounds := abs_le.mp hq_abs
    have hp1 : -N ≤ pq.1 := by exact_mod_cast (by linarith [hp_bounds.1, hN] : -(N : ℝ) ≤ pq.1)
    have hp2 : pq.1 ≤ N := by exact_mod_cast (by linarith [hp_bounds.2, hN] : (pq.1 : ℝ) ≤ N)
    have hq1 : -N ≤ pq.2 := by exact_mod_cast (by linarith [hq_bounds.1, hN] : -(N : ℝ) ≤ pq.2)
    have hq2 : pq.2 ≤ N := by exact_mod_cast (by linarith [hq_bounds.2, hN] : (pq.2 : ℝ) ≤ N)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
  exact (Finset.finite_toSet _).subset hsub

private lemma sub_latticePoint_mem_cell_iff (w : ℂ) (pq : ℤ × ℤ) :
    w - latticePoint pq ∈ triangularVoronoiCell ↔
      ∀ pq' : ℤ × ℤ, dist w (latticePoint pq) ≤ dist w (latticePoint pq') := by
  rw [mem_triangularVoronoiCell_iff]
  have hdist1 : dist (w - latticePoint pq) 0 = dist w (latticePoint pq) := by
    rw [dist_zero_right, dist_eq_norm]
  constructor
  · intro hcell pq'
    have hlam : latticePoint (pq'.1 - pq.1, pq'.2 - pq.2) ∈ triangularLattice :=
      mem_triangularLattice_iff.mpr ⟨pq'.1 - pq.1, pq'.2 - pq.2, rfl⟩
    have h := hcell _ hlam
    have hdist2 : dist (w - latticePoint pq) (latticePoint (pq'.1 - pq.1, pq'.2 - pq.2)) =
        dist w (latticePoint pq') := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : w - latticePoint pq - latticePoint (pq'.1 - pq.1, pq'.2 - pq.2) =
          w - latticePoint pq' := by
        simp only [latticePoint]; push_cast; ring
      rw [heq]
    linarith
  · intro hpqM lam hlam
    obtain ⟨r, s, rfl⟩ := mem_triangularLattice_iff.mp hlam
    have h := hpqM (pq.1 + r, pq.2 + s)
    have hdist2 : dist (w - latticePoint pq) ((r : ℂ) + (s : ℂ) * sixthRoot) =
        dist w (latticePoint (pq.1 + r, pq.2 + s)) := by
      rw [dist_eq_norm, dist_eq_norm, latticePoint_add pq (r, s)]
      simp only [latticePoint]; ring_nf
    linarith

private lemma mem_vadd_halfOpenVoronoiCell_iff_min_lex (w : ℂ) (pq : ℤ × ℤ) :
    w ∈ latticePoint pq +ᵥ halfOpenVoronoiCell ↔
      (∀ pq' : ℤ × ℤ, dist w (latticePoint pq) ≤ dist w (latticePoint pq')) ∧
        (∀ pq' : ℤ × ℤ,
          (∀ pq'' : ℤ × ℤ, dist w (latticePoint pq') ≤ dist w (latticePoint pq'')) →
            toLex pq ≤ toLex pq') := by
  have hvadd : w ∈ latticePoint pq +ᵥ halfOpenVoronoiCell ↔
      w - latticePoint pq ∈ halfOpenVoronoiCell := by
    simp only [Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ by simpa [← hzw] using hz,
      fun hw ↦ ⟨w - latticePoint pq, hw, by ring⟩⟩
  rw [hvadd]
  have hdist1 : dist (w - latticePoint pq) 0 = dist w (latticePoint pq) := by
    rw [dist_zero_right, dist_eq_norm]
  constructor
  · rintro ⟨hcell, hstrict⟩
    have hpqM := (sub_latticePoint_mem_cell_iff w pq).mp hcell
    refine ⟨hpqM, fun pq' hpq'M ↦ ?_⟩
    by_contra hnot
    have hlt : toLex pq' < toLex pq := not_le.mp hnot
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    have hrs : pq'.1 - pq.1 < 0 ∨ (pq'.1 - pq.1 = 0 ∧ pq'.2 - pq.2 < 0) := by
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    have hlt_dist := hstrict (pq'.1 - pq.1) (pq'.2 - pq.2) hrs
    have hdist2 : dist (w - latticePoint pq) (((pq'.1 - pq.1 : ℤ) : ℂ) +
        ((pq'.2 - pq.2 : ℤ) : ℂ) * sixthRoot) = dist w (latticePoint pq') := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : w - latticePoint pq - (((pq'.1 - pq.1 : ℤ) : ℂ) +
          ((pq'.2 - pq.2 : ℤ) : ℂ) * sixthRoot) = w - latticePoint pq' := by
        simp only [latticePoint]; push_cast; ring
      rw [heq]
    have hpq'le := hpq'M pq
    linarith
  · rintro ⟨hpqM, hmin⟩
    refine ⟨(sub_latticePoint_mem_cell_iff w pq).mpr hpqM, fun r s hrs ↦ ?_⟩
    let pq' : ℤ × ℤ := (pq.1 + r, pq.2 + s)
    have hlt_lex : toLex pq' < toLex pq := by
      rw [Prod.Lex.toLex_lt_toLex]
      dsimp only [pq']
      rcases hrs with hr | ⟨hr, hs⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    have hnot_M : ¬ (∀ pq'' : ℤ × ℤ, dist w (latticePoint pq') ≤ dist w (latticePoint pq'')) :=
      fun hpq'M ↦ not_le.mpr hlt_lex (hmin pq' hpq'M)
    have hle_dist : dist w (latticePoint pq) ≤ dist w (latticePoint pq') := hpqM pq'
    have hlt_dist : dist w (latticePoint pq) < dist w (latticePoint pq') := by
      rcases eq_or_lt_of_le hle_dist with heq | hlt
      · exfalso; apply hnot_M; intro pq''; rw [← heq]; exact hpqM pq''
      · exact hlt
    have hdist2 : dist (w - latticePoint pq) ((r : ℂ) + (s : ℂ) * sixthRoot) =
        dist w (latticePoint pq') := by
      rw [dist_eq_norm, dist_eq_norm, latticePoint_add pq (r, s)]
      simp only [latticePoint]; ring_nf
    linarith

/-- Exact tiling partition of $\mathbb{C}$ by $L$-translates of the half-open Voronoi cell $V$. -/
theorem existsUnique_vadd_halfOpenVoronoiCell (w : ℂ) :
    ∃! pq : ℤ × ℤ, w ∈ ((pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell := by
  have hlat_zero : latticePoint (0, 0) = 0 := by simp [latticePoint]
  let S : Set (ℤ × ℤ) := {pq : ℤ × ℤ | dist w (latticePoint pq) ≤ dist w 0}
  have h0S : (0, 0) ∈ S := by simp [S, hlat_zero]
  have hSfin : S.Finite := finite_dist_latticePoint_le w
  let sf : Finset (ℤ × ℤ) := hSfin.toFinset
  have hsf_ne : sf.Nonempty := ⟨(0, 0), hSfin.mem_toFinset.mpr h0S⟩
  obtain ⟨pq₀, _, hpq₀_min⟩ := sf.exists_min_image (fun pq ↦ dist w (latticePoint pq)) hsf_ne
  let M : Set (ℤ × ℤ) :=
    {pq : ℤ × ℤ | ∀ pq' : ℤ × ℤ, dist w (latticePoint pq) ≤ dist w (latticePoint pq')}
  have hpq₀_M : pq₀ ∈ M := by
    intro pq'
    by_cases hpq' : pq' ∈ S
    · exact hpq₀_min pq' (hSfin.mem_toFinset.mpr hpq')
    · have hlt : dist w 0 < dist w (latticePoint pq') := not_le.mp hpq'
      have h0 : dist w (latticePoint pq₀) ≤ dist w (latticePoint (0, 0)) :=
        hpq₀_min (0, 0) (hSfin.mem_toFinset.mpr h0S)
      rw [hlat_zero] at h0
      linarith
  have hMsub : M ⊆ S := fun pq hpq ↦ by simpa [S, hlat_zero] using hpq (0, 0)
  have hMfin : M.Finite := hSfin.subset hMsub
  let mlex : Finset (ℤ ×ₗ ℤ) := hMfin.toFinset.image toLex
  have hmlex_ne : mlex.Nonempty :=
    ⟨toLex pq₀, Finset.mem_image_of_mem _ (hMfin.mem_toFinset.mpr hpq₀_M)⟩
  set xmin : ℤ ×ₗ ℤ := mlex.min' hmlex_ne
  set pq_best : ℤ × ℤ := ofLex xmin
  have hbest_M : pq_best ∈ M := by
    obtain ⟨pq1, hpq1_mf, hpq1_eq⟩ := Finset.mem_image.mp (Finset.min'_mem mlex hmlex_ne)
    have hpq_eq : pq_best = pq1 := by
      dsimp only [pq_best, xmin]
      rw [← hpq1_eq, ofLex_toLex]
    rw [hpq_eq]
    exact hMfin.mem_toFinset.mp hpq1_mf
  have hbest_min : ∀ pq' ∈ M, toLex pq_best ≤ toLex pq' := fun pq' hpq'M ↦ by
    simpa [pq_best, toLex_ofLex] using
      Finset.min'_le mlex (toLex pq') (Finset.mem_image_of_mem _ (hMfin.mem_toFinset.mpr hpq'M))
  refine ⟨pq_best, (mem_vadd_halfOpenVoronoiCell_iff_min_lex w pq_best).mpr ⟨hbest_M, hbest_min⟩,
    fun pq hpq ↦ ?_⟩
  obtain ⟨hpqM, hmin⟩ := (mem_vadd_halfOpenVoronoiCell_iff_min_lex w pq).mp hpq
  exact toLex.injective (le_antisymm (hmin pq_best hbest_M) (hbest_min pq hpqM))

/-- Exact tiling partition of $\mathbb{C}$ by $(5/6)$-scaled $L$-translates of $V$. -/
theorem existsUnique_scaled_vadd_halfOpenVoronoiCell (w : ℂ) :
    ∃! pq : ℤ × ℤ,
      w ∈ (5 / 6 : ℝ) • (((pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell) := by
  have h56 : (5 / 6 : ℝ) ≠ 0 := by norm_num
  simpa only [Set.mem_smul_set_iff_inv_smul_mem₀ h56] using
    existsUnique_vadd_halfOpenVoronoiCell ((5 / 6 : ℝ)⁻¹ • w)

end Papers.arxiv_2609_00583
