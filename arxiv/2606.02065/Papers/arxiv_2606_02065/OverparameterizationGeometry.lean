module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Geometric Foundations for Laguerre Overparameterization Rigidity

Regularity and general-position predicates for Laguerre site sets, local finiteness and cell
compactness under regularity, and interior characterization and unique generator bijection under
equal Laguerre diagrams.

## Main declarations
- `IsRegularSiteSet`, `IsGeneralPositionSiteSet`, `injOn_fst_of_nonempty_laguerreCell`
- `nonempty_of_isRegularSiteSet`, `finite_cells_meeting_closedBall_of_isRegularSiteSet`,
  `exists_mem_laguerreCell_of_isRegularSiteSet`, `isBounded_laguerreCell_of_isRegularSiteSet`,
  `isCompact_laguerreCell_of_isRegularSiteSet`, `laguerreCell_eq_biInter_laguerreHalfSpace_finset`
- `isOpen_openLaguerreCell_of_isRegularSiteSet`, `interior_laguerreCell_subset_openLaguerreCell`,
  `openLaguerreCell_eq_interior_of_isRegular`,
  `nonempty_openLaguerreCell_of_isRegular_isGeneralPosition`,
  `nonempty_interior_laguerreCell_of_isRegular_isGeneralPosition`,
  `unique_cell_equiv_of_laguerreDiagram_eq`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3 (`main.tex:210–301`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section RegularityAndGeneralPosition

/-- Regularity conditions on a Laguerre site set `S ⊂ ℝ^d × ℝ` (`main.tex:211–214`):
the spatial projections have convex hull `Set.univ`, and every power sublevel set is finite. -/
def IsRegularSiteSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  convexHull ℝ (Prod.fst '' S) = Set.univ ∧
    ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      {p ∈ S | Metric.laguerreWeightPower y p ≤ t}.Finite

/-- Definitional equality for `IsRegularSiteSet`. -/
lemma isRegularSiteSet_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsRegularSiteSet S = (convexHull ℝ (Prod.fst '' S) = Set.univ ∧
      ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        {p ∈ S | Metric.laguerreWeightPower y p ≤ t}.Finite) := by rfl

/-- Equivalence characterization for `IsRegularSiteSet`. -/
lemma isRegularSiteSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} :
    IsRegularSiteSet S ↔ convexHull ℝ (Prod.fst '' S) = Set.univ ∧
      ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        {p ∈ S | Metric.laguerreWeightPower y p ≤ t}.Finite := by rfl

/-- General-position conditions on a Laguerre site set `S ⊂ ℝ^d × ℝ` (`main.tex:215–219`):
any `(k - 1)`-dimensional affine subspace (`2 ≤ k ≤ d`) contains at most `k` sites' spatial
points, and at most `d + 1` sites lie on any equal-power sphere `{p | ‖p.1 - y‖² + p.2 = t}`. -/
def IsGeneralPositionSiteSet (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  (∀ k ∈ Set.Icc 2 d, ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    Module.finrank ℝ V.direction ≤ k - 1 →
    ∀ T : Finset (EuclideanSpace ℝ (Fin d) × ℝ),
      ↑T ⊆ S → (∀ p ∈ T, p.1 ∈ V) → T.card ≤ k) ∧
  (∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)),
    ↑T ⊆ S → (∀ p ∈ T, Metric.laguerreWeightPower y p = t) → T.card ≤ d + 1)

/-- Definitional equality for `IsGeneralPositionSiteSet`. -/
lemma isGeneralPositionSiteSet_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsGeneralPositionSiteSet d S =
      ((∀ k ∈ Set.Icc 2 d, ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V.direction ≤ k - 1 →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d) × ℝ),
          ↑T ⊆ S → (∀ p ∈ T, p.1 ∈ V) → T.card ≤ k) ∧
      (∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)),
        ↑T ⊆ S → (∀ p ∈ T, Metric.laguerreWeightPower y p = t) → T.card ≤ d + 1)) := by rfl

/-- Equivalence characterization for `IsGeneralPositionSiteSet`. -/
lemma isGeneralPositionSiteSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} :
    IsGeneralPositionSiteSet d S ↔
      ((∀ k ∈ Set.Icc 2 d, ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V.direction ≤ k - 1 →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d) × ℝ),
          ↑T ⊆ S → (∀ p ∈ T, p.1 ∈ V) → T.card ≤ k) ∧
      (∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)),
        ↑T ⊆ S → (∀ p ∈ T, Metric.laguerreWeightPower y p = t) → T.card ≤ d + 1)) := by rfl

/-- If every site in `S` has a nonempty Laguerre cell, distinct sites in `S` have distinct
spatial coordinates (`Prod.fst` is injective on `S`). -/
lemma injOn_fst_of_nonempty_laguerreCell {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hS : ∀ p ∈ S, (Metric.laguerreCell S p).Nonempty) :
    Set.InjOn Prod.fst S := by
  intro p hp q hq hpq
  by_contra hne
  have h2 : p.2 ≠ q.2 := fun h ↦ hne (Prod.ext hpq h)
  rcases lt_or_gt_of_ne h2 with hlt | hlt
  · obtain ⟨y, hy⟩ := hS q hq
    have hle := hy p hp
    simp only [Metric.laguerreWeightPower_apply, hpq] at hle
    linarith
  · obtain ⟨y, hy⟩ := hS p hp
    have hle := hy q hq
    simp only [Metric.laguerreWeightPower_apply, hpq] at hle
    linarith

end RegularityAndGeneralPosition

section StepOneCompactnessAndCovering

/-- Any regular site set is nonempty (since the convex hull of its spatial projections is
`Set.univ`). -/
lemma nonempty_of_isRegularSiteSet {d : ℕ} {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hφ : IsRegularSiteSet φ) : φ.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have h1 : convexHull ℝ (Prod.fst '' φ) = ∅ := by simp [hempty]
  rw [hφ.1] at h1
  exact Set.univ_nonempty.ne_empty h1

private lemma closedBall_subset_convexHull_star {d : ℕ} (R : ℝ) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ convexHull ℝ (V : Set _) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨{(0 : EuclideanSpace ℝ (Fin 0))}, fun y _ ↦ ?_⟩
    have hy0 : y = 0 := Subsingleton.elim _ _
    subst hy0
    exact subset_convexHull ℝ _ (by simp)
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    let scale : ℝ := (d : ℝ) * M
    have hscale_pos : 0 < scale := mul_pos (Nat.cast_pos.mpr hd_pos) hM_pos
    let ePos : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ scale • EuclideanSpace.single i (1 : ℝ)
    let eNeg : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (-scale) • EuclideanSpace.single i (1 : ℝ)
    let V : Finset (EuclideanSpace ℝ (Fin d)) :=
      insert 0 (Finset.univ.image ePos ∪ Finset.univ.image eNeg)
    refine ⟨V, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    let w0 : ℝ := 1 - ∑ i : Fin d, |y i| / scale
    let wPos : Fin d → ℝ := fun i ↦ max (y i) 0 / scale
    let wNeg : Fin d → ℝ := fun i ↦ max (-y i) 0 / scale
    have hcoord_le : ∀ i : Fin d, |y i| ≤ max R 0 := by
      intro i
      have h1 : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hy.trans (le_max_left R 0))
    have hsum_abs_le : ∑ i : Fin d, |y i| / scale ≤ max R 0 / M := by
      have hle : ∑ i : Fin d, |y i| / scale ≤ ∑ _i : Fin d, max R 0 / scale :=
        Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hcoord_le i) hscale_pos.le
      refine hle.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [scale]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      field_simp [hd_ne, hM_pos.ne']
    have hw0_nn : 0 ≤ w0 := by
      dsimp only [w0]
      have hlt : max R 0 / M ≤ 1 := (div_le_one hM_pos).mpr (by dsimp [M]; linarith)
      linarith
    let ι := Unit ⊕ Fin d ⊕ Fin d
    let w : ι → ℝ := Sum.elim (fun _ ↦ w0) (Sum.elim wPos wNeg)
    let z : ι → EuclideanSpace ℝ (Fin d) :=
      Sum.elim (fun _ ↦ 0) (Sum.elim ePos eNeg)
    have hw_nn : ∀ k : ι, 0 ≤ w k := by
      rintro (_ | i | i)
      · exact hw0_nn
      · exact div_nonneg (le_max_right _ _) hscale_pos.le
      · exact div_nonneg (le_max_right _ _) hscale_pos.le
    have hw_sum : ∑ k : ι, w k = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      have heq : ∀ i : Fin d, wPos i + wNeg i = |y i| / scale := by
        intro i
        dsimp only [wPos, wNeg]
        rcases le_total 0 (y i) with hyi | hyi
        · rw [max_eq_left hyi, max_eq_right (neg_nonpos.mpr hyi), abs_of_nonneg hyi]
          ring
        · rw [max_eq_right hyi, max_eq_left (neg_nonneg.mpr hyi), abs_of_nonpos hyi]
          ring
      simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, heq]
      dsimp only [w0]
      ring
    have hz_mem : ∀ k : ι, z k ∈ (V : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro (_ | i | i)
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hz_sum : ∑ k : ι, w k • z k = y := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      simp only [w, z, Sum.elim_inl, Sum.elim_inr, smul_zero, zero_add, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin d, wPos i • ePos i + wNeg i • eNeg i =
          y i • EuclideanSpace.single i (1 : ℝ) := by
        intro i
        dsimp only [wPos, wNeg, ePos, eNeg]
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        have hpos_m : max (y i) 0 / scale * scale = max (y i) 0 :=
          div_mul_cancel₀ _ hscale_pos.ne'
        have hneg_m : max (-y i) 0 / scale * -scale = -max (-y i) 0 := by
          rw [mul_neg, div_mul_cancel₀ _ hscale_pos.ne']
        rw [hpos_m, hneg_m]
        rcases le_total 0 (y i) with hyi | hyi
        · rw [max_eq_left hyi, max_eq_right (neg_nonpos.mpr hyi)]; ring
        · rw [max_eq_right hyi, max_eq_left (neg_nonneg.mpr hyi)]; ring
      simp_rw [hterm]
      have hrepr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hrepr
    exact mem_convexHull_iff_exists_fintype.mpr ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_sum⟩

private lemma convex_comb_laguerreWeightPower {d : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (hw : ∑ i, w i = 1)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ∑ i, w i • v i = y)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ∑ i, w i * Metric.laguerreWeightPower (v i) p =
      Metric.laguerreWeightPower y p + (∑ i, w i * ‖v i‖ ^ 2 - ‖y‖ ^ 2) := by
  have h1 : ∀ i, Metric.laguerreWeightPower (v i) p =
      ‖v i‖ ^ 2 - 2 * ⟪v i, p.1⟫ + ‖p.1‖ ^ 2 + p.2 := by
    intro i
    simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real]
  have h2 : Metric.laguerreWeightPower y p =
      ‖y‖ ^ 2 - 2 * ⟪y, p.1⟫ + ‖p.1‖ ^ 2 + p.2 := by
    simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real]
  simp_rw [h1, h2]
  have hlin : ∑ i, w i * (‖v i‖ ^ 2 - 2 * ⟪v i, p.1⟫ + ‖p.1‖ ^ 2 + p.2) =
      (∑ i, w i * ‖v i‖ ^ 2) - 2 * ⟪∑ i, w i • v i, p.1⟫ +
        (∑ i, w i) * (‖p.1‖ ^ 2 + p.2) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_inner, real_inner_smul_left]
    have hconst : ∑ i, w i * (2 * ⟪v i, p.1⟫) = 2 * ∑ i, w i * ⟪v i, p.1⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hconst]
    ring
  rw [hlin, hy, hw, one_mul]
  ring

/-- Only finitely many sites `p ∈ φ` have Laguerre cells meeting a given closed ball
`closedBall 0 R` when `φ` is regular. -/
theorem finite_cells_meeting_closedBall_of_isRegularSiteSet {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ) (R : ℝ) :
    {p ∈ φ | (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩
      Metric.laguerreCell φ p).Nonempty}.Finite := by
  by_cases hR : 0 ≤ R
  · obtain ⟨q₀, hq₀⟩ := nonempty_of_isRegularSiteSet hφ
    obtain ⟨V, hV_cov⟩ := closedBall_subset_convexHull_star (d := d) R
    have hV_ne : V.Nonempty := by
      have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (V : Set _) :=
        hV_cov (Metric.mem_closedBall_self hR)
      by_contra hVe
      rw [Finset.not_nonempty_iff_eq_empty] at hVe
      simp [hVe] at h0
    let C₀ : ℝ := (R + ‖q₀.1‖) ^ 2 + q₀.2
    let M_V : ℝ := V.sup' hV_ne (fun v ↦ ‖v‖ ^ 2)
    let T : ℝ := C₀ + M_V
    have hsub : {p ∈ φ | (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩
        Metric.laguerreCell φ p).Nonempty} ⊆
        ⋃ v ∈ (V : Set _), {p ∈ φ | Metric.laguerreWeightPower v p ≤ T} := by
      rintro p ⟨hp, y, hyR, hyp⟩
      have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hyR
      have hpow_le : Metric.laguerreWeightPower y p ≤ C₀ := by
        have h1 : Metric.laguerreWeightPower y p ≤ Metric.laguerreWeightPower y q₀ := hyp q₀ hq₀
        have h2 : ‖y - q₀.1‖ ≤ R + ‖q₀.1‖ := (norm_sub_le y q₀.1).trans (by linarith)
        have h3 : ‖y - q₀.1‖ ^ 2 ≤ (R + ‖q₀.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        simp only [Metric.laguerreWeightPower_apply] at h1 ⊢
        dsimp only [C₀]
        linarith
      obtain ⟨ι, _, w, v, hw_nn, hw_sum, hv_mem, hv_sum⟩ :=
        mem_convexHull_iff_exists_fintype.mp (hV_cov hyR)
      have hcomb := convex_comb_laguerreWeightPower w v hw_sum y hv_sum p
      have hV_bd : ∑ i : ι, w i * ‖v i‖ ^ 2 ≤ M_V := by
        calc ∑ i : ι, w i * ‖v i‖ ^ 2
            ≤ ∑ i : ι, w i * M_V := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ ‖x‖ ^ 2) (hv_mem i)) (hw_nn i)
          _ = M_V := by rw [← Finset.sum_mul, hw_sum, one_mul]
      have hsum_le : ∑ i : ι, w i * Metric.laguerreWeightPower (v i) p ≤ T := by
        rw [hcomb]
        have : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        dsimp only [T]
        linarith
      have hex_i : ∃ i : ι, Metric.laguerreWeightPower (v i) p ≤ T := by
        by_contra! hall
        have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
          by_contra! hle0
          have hw0 : ∀ i : ι, w i = 0 := fun i ↦ le_antisymm (hle0 i) (hw_nn i)
          have hsum0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hw0 i
          linarith
        obtain ⟨i₀, hi₀⟩ := hex_pos
        have hstrict : ∑ i : ι, w i * T < ∑ i : ι, w i * Metric.laguerreWeightPower (v i) p :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hall i).le (hw_nn i))
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hall i₀) hi₀⟩
        have hsumT : ∑ i : ι, w i * T = T := by rw [← Finset.sum_mul, hw_sum, one_mul]
        linarith
      obtain ⟨i, hi⟩ := hex_i
      exact mem_biUnion (hv_mem i) ⟨hp, hi⟩
    exact (V.finite_toSet.biUnion fun v _ ↦ hφ.2 v T).subset hsub
  · have hEmpty : {p ∈ φ | (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩
        Metric.laguerreCell φ p).Nonempty} = ∅ := by
      ext p
      simp [Metric.closedBall_eq_empty.mpr (not_le.mp hR)]
    rw [hEmpty]
    exact finite_empty

/-- Under regularity, every point `y ∈ ℝ^d` lies in at least one closed Laguerre cell
`laguerreCell φ p` with `p ∈ φ`. -/
theorem exists_mem_laguerreCell_of_isRegularSiteSet {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ φ, y ∈ Metric.laguerreCell φ p := by
  obtain ⟨p₀, hp₀⟩ := nonempty_of_isRegularSiteSet hφ
  let Sy : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p ∈ φ | Metric.laguerreWeightPower y p ≤ Metric.laguerreWeightPower y p₀}
  have hSy_fin : Sy.Finite := hφ.2 y (Metric.laguerreWeightPower y p₀)
  have hSy_ne : hSy_fin.toFinset.Nonempty := ⟨p₀, hSy_fin.mem_toFinset.mpr ⟨hp₀, le_rfl⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ :=
    hSy_fin.toFinset.exists_min_image (Metric.laguerreWeightPower y) hSy_ne
  have hpφ : p ∈ φ := (hSy_fin.mem_toFinset.mp hp_mem).1
  have hp_le : Metric.laguerreWeightPower y p ≤ Metric.laguerreWeightPower y p₀ :=
    (hSy_fin.mem_toFinset.mp hp_mem).2
  refine ⟨p, hpφ, fun q hq ↦ ?_⟩
  by_cases hqp0 : Metric.laguerreWeightPower y q ≤ Metric.laguerreWeightPower y p₀
  · exact hp_min q (hSy_fin.mem_toFinset.mpr ⟨hq, hqp0⟩)
  · exact hp_le.trans (not_le.mp hqp0).le

/-- Every Laguerre cell of a regular site set is bounded. -/
theorem isBounded_laguerreCell_of_isRegularSiteSet {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    Bornology.IsBounded (Metric.laguerreCell φ p) := by
  have hdir : ∀ u : EuclideanSpace ℝ (Fin d), ∃ B : ℝ, ∀ y ∈ Metric.laguerreCell φ p,
      2 * ⟪y - p.1, u⟫ ≤ B := by
    intro u
    have hu : p.1 + u ∈ convexHull ℝ (Prod.fst '' φ) := hφ.1 ▸ mem_univ _
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_sum⟩ :=
      mem_convexHull_iff_exists_fintype.mp hu
    choose q hqφ hq1 using hz_mem
    refine ⟨∑ i : ι, w i * (‖(q i).1 - p.1‖ ^ 2 + (q i).2 - p.2), fun y hy ↦ ?_⟩
    have hu_eq : ∑ i : ι, w i • ((q i).1 - p.1) = u := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      have hz_eq : ∑ i : ι, w i • (q i).1 = p.1 + u := by
        simpa [hq1] using hz_sum
      rw [hz_eq, add_sub_cancel_left]
    have hinner : 2 * ⟪y - p.1, u⟫ =
        ∑ i : ι, w i * (2 * ⟪y - p.1, (q i).1 - p.1⟫) := by
      conv_lhs => rw [← hu_eq, inner_sum]
      simp_rw [real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
    have hpow := hy (q i) (hqφ i)
    rw [Metric.laguerreWeightPower_apply, Metric.laguerreWeightPower_apply,
      show y - (q i).1 = (y - p.1) - ((q i).1 - p.1) by abel,
      norm_sub_sq_real (y - p.1) ((q i).1 - p.1)] at hpow
    linarith
  choose B hB using hdir
  let M : Fin d → ℝ := fun i ↦
    max (B (EuclideanSpace.single i 1) / 2) (B (-EuclideanSpace.single i 1) / 2)
  refine (Metric.isBounded_iff_subset_closedBall p.1).mpr
    ⟨Real.sqrt (∑ i : Fin d, M i ^ 2), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos := hB (EuclideanSpace.single i 1) y hy
  have hneg := hB (-EuclideanSpace.single i 1) y hy
  have hi1 : ⟪y - p.1, EuclideanSpace.single i (1 : ℝ)⟫ = y i - p.1 i := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.sub_apply]
  have hi2 : ⟪y - p.1, -EuclideanSpace.single i (1 : ℝ)⟫ = -(y i - p.1 i) := by
    rw [inner_neg_right, hi1]
  rw [hi1] at hpos
  rw [hi2] at hneg
  have habs : |y i - p.1 i| ≤ M i := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -(B (-EuclideanSpace.single i 1) / 2) ≤ y i - p.1 i := by linarith
      linarith [le_max_right (B (EuclideanSpace.single i 1) / 2)
        (B (-EuclideanSpace.single i 1) / 2)]
    · have : y i - p.1 i ≤ B (EuclideanSpace.single i 1) / 2 := by linarith
      linarith [le_max_left (B (EuclideanSpace.single i 1) / 2)
        (B (-EuclideanSpace.single i 1) / 2)]
  rw [PiLp.sub_apply, ← sq_abs (y i - p.1 i)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Every Laguerre cell of a regular site set is compact. -/
theorem isCompact_laguerreCell_of_isRegularSiteSet {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    IsCompact (Metric.laguerreCell φ p) := by
  obtain ⟨R, hR⟩ := (isBounded_laguerreCell_of_isRegularSiteSet hφ p).subset_closedBall p.1
  exact IsCompact.of_isClosed_subset (isCompact_closedBall p.1 R)
    (Metric.isClosed_laguerreCell φ p) hR

/-- On the entire ambient space `ℝ^d`, a nonempty Laguerre cell `laguerreCell φ a` of a regular
site set coincides with the finite half-space intersection over all cells meeting a ball
containing `laguerreCell φ a`. -/
lemma laguerreCell_eq_biInter_laguerreHalfSpace_finset {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    {a : EuclideanSpace ℝ (Fin d) × ℝ}
    (hne : (Metric.laguerreCell φ a).Nonempty) {R : ℝ}
    (hR : Metric.laguerreCell φ a ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    let F := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ R
    Metric.laguerreCell φ a = ⋂ q ∈ F.toFinset, Metric.laguerreHalfSpace a q := by
  intro F
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    simp only [mem_iInter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    intro q hq
    exact Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
      (hy q hq.1)
  · intro z hz
    by_contra hz_not
    obtain ⟨u₀, hu₀⟩ := hne
    let A : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | (1 - τ) • u₀ + τ • z ∈ Metric.laguerreCell φ a}
    have hA_closed : IsClosed A := by
      have hcont : Continuous (fun τ : ℝ ↦ (1 - τ) • u₀ + τ • z) := by fun_prop
      exact isClosed_Icc.inter ((Metric.isClosed_laguerreCell φ a).preimage hcont)
    have h0_mem : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using hu₀
    have hA_bdd : BddAbove A := ⟨1, fun _ h ↦ h.1.2⟩
    let τstar : ℝ := sSup A
    have hτ_mem : τstar ∈ A := hA_closed.csSup_mem ⟨0, h0_mem⟩ hA_bdd
    have hτ_lt1 : τstar < 1 := by
      refine lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦ hz_not ?_
      have hz_eq : (1 - τstar) • u₀ + τstar • z = z := by
        rw [h1]; simp
      exact hz_eq ▸ hτ_mem.2
    let zstar : EuclideanSpace ℝ (Fin d) := (1 - τstar) • u₀ + τstar • z
    have hzstar_ball : zstar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := hR hτ_mem.2
    have hcont : Continuous (fun τ : ℝ ↦ (1 - τ) • u₀ + τ • z) := by fun_prop
    have hnhds : ∀ᶠ τ in 𝓝 τstar,
        (1 - τ) • u₀ + τ • z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
      hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hzstar_ball)
    obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    let τ₁ : ℝ := min 1 (τstar + ε / 2)
    have hτ₁_gt : τstar < τ₁ := lt_min hτ_lt1 (by linarith)
    have hτ₁_icc : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ_mem.1.1.trans hτ₁_gt.le, min_le_left _ _⟩
    have hτ₁_ball : (1 - τ₁) • u₀ + τ₁ • z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      apply hε_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : τ₁ ≤ τstar + ε / 2 := min_le_right _ _
      constructor <;> linarith
    have hτ₁_not : (1 - τ₁) • u₀ + τ₁ • z ∉ Metric.laguerreCell φ a := by
      intro hmem
      have hle := le_csSup hA_bdd ⟨hτ₁_icc, hmem⟩
      linarith
    obtain ⟨q₀, hq₀φ, hq₀_cell⟩ :=
      exists_mem_laguerreCell_of_isRegularSiteSet hφ ((1 - τ₁) • u₀ + τ₁ • z)
    have hq₀_F : q₀ ∈ F.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hq₀φ, _, Metric.ball_subset_closedBall hτ₁_ball, hq₀_cell⟩
    have hz_hs : z ∈ Metric.laguerreHalfSpace a q₀ :=
      mem_iInter.mp (mem_iInter.mp hz q₀) hq₀_F
    have hu₀_hs : u₀ ∈ Metric.laguerreHalfSpace a q₀ :=
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        (hu₀ q₀ hq₀φ)
    have hconv := Metric.convex_laguerreHalfSpace a q₀ hu₀_hs hz_hs
      (sub_nonneg.mpr hτ₁_icc.2) hτ₁_icc.1 (by ring)
    exact hτ₁_not (fun r hr ↦
      (Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mpr hconv).trans
        (hq₀_cell r hr))

end StepOneCompactnessAndCovering

section StepTwoInteriorAndBijection

/-- For a regular site set `φ`, every `openLaguerreCell φ p` is open. -/
theorem isOpen_openLaguerreCell_of_isRegularSiteSet {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    IsOpen (Metric.openLaguerreCell φ p) := by
  rw [Metric.isOpen_iff]
  intro y hy
  let R : ℝ := ‖y‖ + 1
  have hF := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ R
  let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF.toFinset
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball y 1 ∩ ⋂ q ∈ F.erase p,
      {z | Metric.laguerreWeightPower z p < Metric.laguerreWeightPower z q}
  have hU_open : IsOpen U := by
    refine Metric.isOpen_ball.inter ?_
    refine (F.erase p).finite_toSet.isOpen_biInter fun q _ ↦ ?_
    exact isOpen_lt
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
  have hyU : y ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [mem_iInter, Finset.mem_erase, mem_ofPred_eq, and_imp]
    intro q hqp hqF
    exact hy q ((hF.mem_toFinset.mp hqF).1) hqp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open y hyU
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  have hzU := hr_sub hz
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z - y‖ < 1 := Metric.mem_ball.mp hzU.1
    have h2 : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
      simpa using norm_add_le (z - y) y
    linarith
  obtain ⟨q₀, hq₀φ, hq₀_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ z
  have hq₀F : q₀ ∈ F := hF.mem_toFinset.mpr ⟨hq₀φ, z, hz_ball, hq₀_cell⟩
  intro q hqφ hqp
  by_cases hq₀p : q₀ = p
  · subst hq₀p
    by_contra! hle
    have hq_cell : z ∈ Metric.laguerreCell φ q :=
      fun s hs ↦ hle.trans (hq₀_cell s hs)
    have hqF : q ∈ F := hF.mem_toFinset.mpr ⟨hqφ, z, hz_ball, hq_cell⟩
    have hlt := mem_iInter₂.mp hzU.2 q (Finset.mem_erase.mpr ⟨hqp, hqF⟩)
    exact (not_le.mpr hlt) hle
  · have hlt := mem_iInter₂.mp hzU.2 q₀ (Finset.mem_erase.mpr ⟨hq₀p, hq₀F⟩)
    exact hlt.trans_le (hq₀_cell q hqφ)

/-- Whenever `S` has distinct spatial projections (`InjOn Prod.fst S`), the topological interior
of `laguerreCell S p` is contained in `openLaguerreCell S p`. -/
lemma interior_laguerreCell_subset_openLaguerreCell {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : p ∈ S) (hInj : Set.InjOn Prod.fst S) :
    interior (Metric.laguerreCell S p) ⊆ Metric.openLaguerreCell S p := by
  intro y hy q hqS hqp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hle : Metric.laguerreWeightPower y p ≤ Metric.laguerreWeightPower y q :=
    interior_subset hy q hqS
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hv_ne : q.1 - p.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hqp (hInj hqS hp h)
  have hv_pos : 0 < ‖q.1 - p.1‖ := norm_pos_iff.mpr hv_ne
  let z : EuclideanSpace ℝ (Fin d) := y + (ε / (2 * ‖q.1 - p.1‖)) • (q.1 - p.1)
  have hz_ball : z ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z - y = (ε / (2 * ‖q.1 - p.1‖)) • (q.1 - p.1) by dsimp [z]; abel]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have heq_n : ε / (2 * ‖q.1 - p.1‖) * ‖q.1 - p.1‖ = ε / 2 := by
      field_simp [hv_pos.ne']
    rw [heq_n]
    exact half_lt_self hε
  have hz_cell : z ∈ Metric.laguerreCell S p := hball hz_ball
  have hz_hs :=
    Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
      (hz_cell q hqS)
  have hy_hs : 2 * ⟪y, q.1 - p.1⟫ = ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2 := by
    have h1 :=
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp heq.le
    have h2 :=
      Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp heq.symm.le
    simp only [Metric.mem_laguerreHalfSpace_iff] at h1 h2
    linarith [show 2 * ⟪y, p.1 - q.1⟫ = -(2 * ⟪y, q.1 - p.1⟫) by
      rw [show p.1 - q.1 = -(q.1 - p.1) by abel, inner_neg_right]; ring]
  simp only [Metric.mem_laguerreHalfSpace_iff] at hz_hs
  have hinner_pos : 0 < 2 * ⟪z - y, q.1 - p.1⟫ := by
    rw [show z - y = (ε / (2 * ‖q.1 - p.1‖)) • (q.1 - p.1) by dsimp [z]; abel,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have heq_v : 2 * (ε / (2 * ‖q.1 - p.1‖) * ‖q.1 - p.1‖ ^ 2) = ε * ‖q.1 - p.1‖ := by
      field_simp [hv_pos.ne']
    rw [heq_v]
    exact mul_pos hε hv_pos
  have hinner_le : 2 * ⟪z - y, q.1 - p.1⟫ ≤ 0 := by
    rw [inner_sub_left]
    linarith
  linarith

/-- For a regular site set `φ` whose cells are all nonempty, `openLaguerreCell φ p` equals the
topological interior of `laguerreCell φ p` for every `p ∈ φ`. -/
theorem openLaguerreCell_eq_interior_of_isRegular {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ : IsRegularSiteSet φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ φ) :
    Metric.openLaguerreCell φ p = interior (Metric.laguerreCell φ p) :=
  Set.Subset.antisymm
    (interior_maximal (Metric.openLaguerreCell_subset_laguerreCell φ p)
      (isOpen_openLaguerreCell_of_isRegularSiteSet hφ p))
    (interior_laguerreCell_subset_openLaguerreCell hp (injOn_fst_of_nonempty_laguerreCell hφ_ne))

private lemma finrank_direction_affineSpan_fst_le {d : ℕ}
    (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (hT : T.Nonempty) :
    Module.finrank ℝ
      (affineSpan ℝ (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))).direction ≤
      T.card - 1 := by
  obtain ⟨q₀, hq₀⟩ := hT
  have hmem : q₀.1 ∈ Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    ⟨q₀, Finset.mem_coe.mpr hq₀, rfl⟩
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hmem]
  have hsub : (fun x ↦ x -ᵥ q₀.1) '' (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))) ⊆
      insert 0 (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    by_cases hqq₀ : q = q₀
    · subst hqq₀; simp
    · right
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hqq₀, hq⟩))
  have hle_span :
      Submodule.span ℝ ((fun x ↦ x -ᵥ q₀.1) ''
        (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)))) ≤
      Submodule.span ℝ (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    calc Submodule.span ℝ ((fun x ↦ x -ᵥ q₀.1) ''
          (Prod.fst '' (T : Set (EuclideanSpace ℝ (Fin d) × ℝ))))
        ≤ Submodule.span ℝ (insert 0 (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
            Set (EuclideanSpace ℝ (Fin d)))) := Submodule.span_mono hsub
      _ = Submodule.span ℝ (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
            Set (EuclideanSpace ℝ (Fin d))) := Submodule.span_insert_zero
  refine (Submodule.finrank_mono hle_span).trans ?_
  calc Module.finrank ℝ ↥(Submodule.span ℝ
        (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
          Set (EuclideanSpace ℝ (Fin d))))
      ≤ (((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1) : Finset _) :
          Set (EuclideanSpace ℝ (Fin d))).toFinset.card := finrank_span_le_card _
    _ = ((T.erase q₀).image (fun q ↦ q.1 -ᵥ q₀.1)).card :=
        congrArg Finset.card (by ext x; simp [and_comm])
    _ ≤ (T.erase q₀).card := Finset.card_image_le
    _ = T.card - 1 := Finset.card_erase_of_mem hq₀

/-- Under regularity and general position, every nonempty closed cell has nonempty open cell. -/
theorem nonempty_openLaguerreCell_of_isRegular_isGeneralPosition {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ φ) :
    (Metric.openLaguerreCell φ p).Nonempty := by
  classical
  obtain ⟨y, hy⟩ := hφ_ne p hp
  let Mset : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q ∈ φ | Metric.laguerreWeightPower y q = Metric.laguerreWeightPower y p}
  have hM_fin : Mset.Finite :=
    (hφ_reg.2 y (Metric.laguerreWeightPower y p)).subset fun q hq ↦ ⟨hq.1, hq.2.le⟩
  let M : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hM_fin.toFinset
  let M' : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := M.erase p
  by_cases hM'e : M' = ∅
  · refine ⟨y, fun q hqφ hqp ↦ ?_⟩
    have hq_not_M' : q ∉ M' := by simp [hM'e]
    have hq_not_M : q ∉ M := fun h ↦ hq_not_M' (Finset.mem_erase.mpr ⟨hqp, h⟩)
    have hne_pow : Metric.laguerreWeightPower y q ≠ Metric.laguerreWeightPower y p :=
      fun heq ↦ hq_not_M (hM_fin.mem_toFinset.mpr ⟨hqφ, heq⟩)
    exact lt_of_le_of_ne (hy q hqφ) hne_pow.symm
  · have hM'_ne : M'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM'e
    let V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      affineSpan ℝ (Prod.fst '' (M' : Set (EuclideanSpace ℝ (Fin d) × ℝ)))
    have hp_not_V : p.1 ∉ V := by
      intro hpV
      have hcard_M : M.card ≤ d + 1 := by
        refine hφ_gp.2 y (Metric.laguerreWeightPower y p) M ?_ ?_
        · intro q hq
          exact (hM_fin.mem_toFinset.mp hq).1
        · intro q hq
          exact (hM_fin.mem_toFinset.mp hq).2
      have hpM : p ∈ M := hM_fin.mem_toFinset.mpr ⟨hp, rfl⟩
      have hcard_er : M'.card = M.card - 1 := Finset.card_erase_of_mem hpM
      have hcard_M' : M'.card ≤ d := by omega
      rcases Nat.lt_or_ge M'.card 2 with hlt2 | hge2
      · have hcard1 : M'.card = 1 := by
          have := hM'_ne.card_pos
          omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
        have hqM' : q ∈ M' := hq_eq ▸ Finset.mem_singleton_self q
        have hqM : q ∈ M := Finset.mem_of_mem_erase hqM'
        have hqp : q ≠ p := Finset.ne_of_mem_erase hqM'
        have hqφ : q ∈ φ := (hM_fin.mem_toFinset.mp hqM).1
        have hV_eq : (V : Set (EuclideanSpace ℝ (Fin d))) = {q.1} := by
          simp [V, hq_eq]
        have hp_mem_coe : p.1 ∈ (V : Set (EuclideanSpace ℝ (Fin d))) := hpV
        rw [hV_eq] at hp_mem_coe
        have hpq1 : p.1 = q.1 := by simpa using hp_mem_coe
        exact hqp (injOn_fst_of_nonempty_laguerreCell hφ_ne hqφ hp hpq1.symm)
      · have hk_icc : M'.card ∈ Set.Icc 2 d := ⟨hge2, hcard_M'⟩
        have hfin_V : Module.finrank ℝ V.direction ≤ M'.card - 1 :=
          finrank_direction_affineSpan_fst_le M' hM'_ne
        have hcard_ins : (insert p M').card ≤ M'.card := by
          refine hφ_gp.1 M'.card hk_icc V hfin_V (insert p M') ?_ ?_
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hqM'
            · exact hp
            · exact (hM_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hqM')).1
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hqM'
            · exact hpV
            · exact mem_affineSpan ℝ ⟨q, Finset.mem_coe.mpr hqM', rfl⟩
        have hp_not_M' : p ∉ M' := Finset.notMem_erase p M
        rw [Finset.card_insert_of_notMem hp_not_M'] at hcard_ins
        omega
    obtain ⟨q₁, hq₁M'⟩ := hM'_ne
    have hq₁V : q₁.1 ∈ V := mem_affineSpan ℝ ⟨q₁, Finset.mem_coe.mpr hq₁M', rfl⟩
    let u : EuclideanSpace ℝ (Fin d) := V.direction.starProjection (p.1 - q₁.1) + q₁.1
    let w : EuclideanSpace ℝ (Fin d) := p.1 - u
    have huV : u ∈ V :=
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hq₁V
    have hw_ne : w ≠ 0 := by
      intro h0
      have hpu : p.1 = u := sub_eq_zero.mp h0
      exact hp_not_V (hpu ▸ huV)
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw_orth : w ∈ V.directionᗮ := by
      rw [show w = (p.1 - q₁.1) - V.direction.starProjection (p.1 - q₁.1) by dsimp [w, u]; abel]
      exact V.direction.sub_starProjection_mem_orthogonal (p.1 - q₁.1)
    have hw_dot : ∀ q ∈ M', ⟪w, p.1 - q.1⟫ = ‖w‖ ^ 2 := by
      intro q hqM'
      have hqV : q.1 ∈ V := mem_affineSpan ℝ ⟨q, Finset.mem_coe.mpr hqM', rfl⟩
      have huq : u - q.1 ∈ V.direction := AffineSubspace.vsub_mem_direction huV hqV
      have h0 : ⟪w, u - q.1⟫ = 0 := by
        rw [real_inner_comm]
        exact hw_orth (u - q.1) huq
      rw [show p.1 - q.1 = w + (u - q.1) by dsimp [w]; abel, inner_add_right, h0, add_zero,
        real_inner_self_eq_norm_sq]
    let R : ℝ := ‖y‖ + 1
    have hF := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ_reg R
    let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF.toFinset
    let bad : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := (F.erase p) \ M'
    have hbad_pos : ∀ q ∈ bad,
        0 < Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y p := by
      intro q hq
      have hqF : q ∈ F.erase p := (Finset.mem_sdiff.mp hq).1
      have hqM' : q ∉ M' := (Finset.mem_sdiff.mp hq).2
      have hqp : q ≠ p := Finset.ne_of_mem_erase hqF
      have hqφ : q ∈ φ := (hF.mem_toFinset.mp (Finset.mem_of_mem_erase hqF)).1
      have hqM : q ∉ M := fun h ↦ hqM' (Finset.mem_erase.mpr ⟨hqp, h⟩)
      have hne_pow : Metric.laguerreWeightPower y q ≠ Metric.laguerreWeightPower y p :=
        fun heq ↦ hqM (hM_fin.mem_toFinset.mpr ⟨hqφ, heq⟩)
      exact sub_pos.mpr (lt_of_le_of_ne (hy q hqφ) hne_pow.symm)
    let t₁ : ℝ := 1 / (2 * (‖w‖ + 1))
    have ht₁_pos : 0 < t₁ := by positivity
    have ht_ex : ∃ t : ℝ, 0 < t ∧ t ≤ t₁ ∧
        ∀ q ∈ bad, 2 * t * |⟪w, p.1 - q.1⟫| <
          Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y p := by
      by_cases hbe : bad = ∅
      · exact ⟨t₁, ht₁_pos, le_rfl, fun q hq ↦ by simp [hbe] at hq⟩
      · have hbe_ne : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbe
        let g : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦
          (Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y p) /
            (2 * (|⟪w, p.1 - q.1⟫| + 1))
        let t₀ : ℝ := min t₁ (bad.inf' hbe_ne g)
        have hinf_pos : 0 < bad.inf' hbe_ne g := by
          obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_inf' hbe_ne g
          rw [hq₀_eq]
          exact div_pos (hbad_pos q₀ hq₀) (by positivity)
        have ht₀_pos : 0 < t₀ := lt_min ht₁_pos hinf_pos
        refine ⟨t₀, ht₀_pos, min_le_left _ _, fun q hq ↦ ?_⟩
        have hle_g : t₀ ≤ g q := (min_le_right _ _).trans (Finset.inf'_le g hq)
        have hden : 0 < 2 * (|⟪w, p.1 - q.1⟫| + 1) := by positivity
        have h1 : t₀ * (2 * (|⟪w, p.1 - q.1⟫| + 1)) ≤
            Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y p :=
          (le_div_iff₀ hden).mp hle_g
        nlinarith [abs_nonneg ⟪w, p.1 - q.1⟫]
    obtain ⟨t, ht_pos, ht_le, ht_bad⟩ := ht_ex
    let z : EuclideanSpace ℝ (Fin d) := y + t • w
    have hz_diff : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
        Metric.laguerreWeightPower z q - Metric.laguerreWeightPower z p =
          (Metric.laguerreWeightPower y q - Metric.laguerreWeightPower y p) +
            2 * t * ⟪w, p.1 - q.1⟫ := by
      intro q
      simp only [z, Metric.laguerreWeightPower_apply]
      rw [show y + t • w - q.1 = (y - q.1) + t • w by abel,
        show y + t • w - p.1 = (y - p.1) + t • w by abel,
        norm_add_sq_real, norm_add_sq_real]
      have hin : ⟪y - q.1, t • w⟫ - ⟪y - p.1, t • w⟫ = t * ⟪w, p.1 - q.1⟫ := by
        rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left,
          real_inner_comm]
        congr 2; abel
      linarith
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnw : t * ‖w‖ ≤ 1 := by
        calc t * ‖w‖ ≤ t₁ * ‖w‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg w)
          _ = ‖w‖ / (2 * (‖w‖ + 1)) := by dsimp [t₁]; ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [norm_nonneg w])
      calc ‖z‖ = ‖y + t • w‖ := rfl
        _ ≤ ‖y‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖y‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ R := by dsimp [R]; linarith
    have hz_F_lt : ∀ q ∈ F.erase p,
        Metric.laguerreWeightPower z p < Metric.laguerreWeightPower z q := by
      intro q hqF
      rw [← sub_pos, hz_diff q]
      by_cases hqM' : q ∈ M'
      · have hqM : q ∈ M := Finset.mem_of_mem_erase hqM'
        have heq_y : Metric.laguerreWeightPower y q = Metric.laguerreWeightPower y p :=
          (hM_fin.mem_toFinset.mp hqM).2
        rw [heq_y, sub_self, zero_add, hw_dot q hqM']
        exact mul_pos (mul_pos two_pos ht_pos) hw_sq_pos
      · have hq_bad : q ∈ bad := Finset.mem_sdiff.mpr ⟨hqF, hqM'⟩
        have hlt := ht_bad q hq_bad
        have hle_abs : -(2 * t * |⟪w, p.1 - q.1⟫|) ≤ 2 * t * ⟪w, p.1 - q.1⟫ := by
          have := neg_abs_le ⟪w, p.1 - q.1⟫
          nlinarith
        linarith
    refine ⟨z, fun q hqφ hqp ↦ ?_⟩
    obtain ⟨q₀, hq₀φ, hq₀_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ_reg z
    have hq₀F : q₀ ∈ F := hF.mem_toFinset.mpr ⟨hq₀φ, z, hz_ball, hq₀_cell⟩
    by_cases hq₀p : q₀ = p
    · subst hq₀p
      by_contra! hle
      have hq_cell : z ∈ Metric.laguerreCell φ q :=
        fun s hs ↦ hle.trans (hq₀_cell s hs)
      have hqF : q ∈ F := hF.mem_toFinset.mpr ⟨hqφ, z, hz_ball, hq_cell⟩
      have hlt := hz_F_lt q (Finset.mem_erase.mpr ⟨hqp, hqF⟩)
      exact (not_le.mpr hlt) hle
    · exact (hz_F_lt q₀ (Finset.mem_erase.mpr ⟨hq₀p, hq₀F⟩)).trans_le (hq₀_cell q hqφ)

/-- Under regularity and general position, every nonempty Laguerre cell has nonempty
topological interior. -/
theorem nonempty_interior_laguerreCell_of_isRegular_isGeneralPosition {d : ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ φ) :
    (interior (Metric.laguerreCell φ p)).Nonempty := by
  rw [← openLaguerreCell_eq_interior_of_isRegular hφ_reg hφ_ne hp]
  exact nonempty_openLaguerreCell_of_isRegular_isGeneralPosition hφ_reg hφ_gp hφ_ne hp

/-- Under regularity, general position, equal diagrams `laguerreDiagram φ = laguerreDiagram ψ`,
and nonemptiness of all cells in `φ` and `ψ`, there is a unique bijection `f : φ ≃ ψ` preserving
cells (`laguerreCell φ p = laguerreCell ψ (f p)`). -/
theorem unique_cell_equiv_of_laguerreDiagram_eq {d : ℕ}
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    (hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty)
    (hdiag : Metric.laguerreDiagram φ = Metric.laguerreDiagram ψ) :
    ∃! f : φ ≃ ψ, ∀ p : φ, Metric.laguerreCell φ p.1 = Metric.laguerreCell ψ (f p).1 := by
  have hψ_inj : Set.InjOn Prod.fst ψ := injOn_fst_of_nonempty_laguerreCell hψ_ne
  have hex_to : ∀ p : φ, ∃! q : ψ, Metric.laguerreCell φ p.1 = Metric.laguerreCell ψ q.1 := by
    intro p
    have hmem : Metric.laguerreCell φ p.1 ∈ Metric.laguerreDiagram ψ :=
      hdiag ▸ ⟨p.1, p.2, rfl, hφ_ne p.1 p.2⟩
    rcases hmem with ⟨q, hqψ, hq_eq, _⟩
    refine ⟨⟨q, hqψ⟩, hq_eq, ?_⟩
    rintro ⟨q', hq'ψ⟩ hq'_eq
    ext1
    obtain ⟨z, hz⟩ := nonempty_interior_laguerreCell_of_isRegular_isGeneralPosition hφ_reg
      hφ_gp hφ_ne p.2
    have hz1 : z ∈ Metric.openLaguerreCell ψ q :=
      interior_laguerreCell_subset_openLaguerreCell hqψ hψ_inj (hq_eq ▸ hz)
    have hz2 : z ∈ Metric.openLaguerreCell ψ q' :=
      interior_laguerreCell_subset_openLaguerreCell hq'ψ hψ_inj (hq'_eq ▸ hz)
    by_contra hne
    exact Set.disjoint_left.mp (Metric.disjoint_openLaguerreCell hqψ hq'ψ (Ne.symm hne)) hz1 hz2
  have hex_from : ∀ q : ψ, ∃! p : φ, Metric.laguerreCell φ p.1 = Metric.laguerreCell ψ q.1 := by
    intro q
    have hmem : Metric.laguerreCell ψ q.1 ∈ Metric.laguerreDiagram φ :=
      hdiag.symm ▸ ⟨q.1, q.2, rfl, hψ_ne q.1 q.2⟩
    rcases hmem with ⟨p, hpφ, hp_eq, _⟩
    refine ⟨⟨p, hpφ⟩, hp_eq.symm, ?_⟩
    rintro ⟨p', hp'φ⟩ hp'_eq
    dsimp only at hp'_eq
    ext1
    obtain ⟨z, hz⟩ := nonempty_openLaguerreCell_of_isRegular_isGeneralPosition hφ_reg
      hφ_gp hφ_ne hpφ
    have hz_int : z ∈ interior (Metric.laguerreCell φ p) := by
      rwa [← openLaguerreCell_eq_interior_of_isRegular hφ_reg hφ_ne hpφ]
    have hz2 : z ∈ Metric.openLaguerreCell φ p' := by
      rw [openLaguerreCell_eq_interior_of_isRegular hφ_reg hφ_ne hp'φ, hp'_eq, hp_eq]
      exact hz_int
    by_contra hne
    exact Set.disjoint_left.mp (Metric.disjoint_openLaguerreCell hpφ hp'φ (Ne.symm hne)) hz hz2
  choose toFun hto_spec using fun p ↦ (hex_to p).exists
  choose invFun hinv_spec using fun q ↦ (hex_from q).exists
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, hto_spec, ?_⟩
  · intro p
    have h1 := hto_spec p
    have h2 := hinv_spec (toFun p)
    exact (hex_from (toFun p)).unique h2 h1
  · intro q
    have h1 := hinv_spec q
    have h2 := hto_spec (invFun q)
    exact (hex_to (invFun q)).unique h2 h1
  · intro g hg
    exact Equiv.ext fun p ↦ (hex_to p).unique (hg p) (hto_spec p)

end StepTwoInteriorAndBijection

end Papers.arxiv_2606_02065
end
