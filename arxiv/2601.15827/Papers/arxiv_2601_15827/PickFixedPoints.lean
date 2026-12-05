module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Pick
public import Papers.arxiv_2601_15827.PickParallelogram
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pick-Type Fixed-Point Criterion for Affine Toral Automorphisms

This module formalizes the Pick-type fixed-point criterion and concrete matrix examples from
Subsection 4.2 ("Fixed-point criterion") of *Reversibility and symmetry of affine toral
automorphisms* (`arXiv:2601.15827v2`), building on the Section 2 recall in `PickTheorem` and the
fundamental-parallelogram geometry in `PickParallelogram`:

- **Pick fixed-point criterion**: when `det(A - I) ≠ 0` and
  `gcd(a - 1, c) + gcd(b, d - 1) ≤ |det(A - I)|` (in particular whenever
  `gcd(a - 1, c) + gcd(b, d - 1) ≤ det(A - I)`), Pick's theorem guarantees an interior lattice
  point in `fundamentalParallelogram A`, yielding a fixed point of `affineTorusMap (mkAff A b)` for
  every `b : Torus2` (alongside the general fixed-point theorem whenever `det(A - I) ≠ 0`).
- **Examples**: the hyperbolic family `exampleMat n = !![-n, 1; 1, 0]` (`2 ≤ n` satisfies the
  Pick criterion with margin `n - 2`), the parabolic shear `shearMat = !![1, 1; 0, 1]`, whose
  affine maps admit fixed points iff `b 1 = 0`, and the identity matrix `1 : GL (Fin 2) ℤ`, whose
  affine maps admit fixed points iff `b = 0`.

## Main declarations

* `Papers.arxiv_2601_15827.exists_interior_latticePoint_of_pick_criterion`,
  `Papers.arxiv_2601_15827.interior_fundamentalParallelogram_eq`,
  `Papers.arxiv_2601_15827.interior_fundamentalParallelogram_subset_halfOpen`,
  `Papers.arxiv_2601_15827.exists_fixedPoint_of_det_sub_one_ne_zero`,
  `Papers.arxiv_2601_15827.exists_fixedPoint_of_pick_criterion`,
  `Papers.arxiv_2601_15827.exists_fixedPoint_of_pick_criterion_det`,
  `Papers.arxiv_2601_15827.exists_fixedPoint_of_pick_criterion_trace_det`
* `Papers.arxiv_2601_15827.exampleMat`, `Papers.arxiv_2601_15827.exampleMat_pick_criterion`,
  `Papers.arxiv_2601_15827.exampleMat_exists_fixedPoint`,
  `Papers.arxiv_2601_15827.exampleMat_sub_one_det_tendsto_atTop`,
  `Papers.arxiv_2601_15827.exampleMat_pick_margin_tendsto_atTop`
* `Papers.arxiv_2601_15827.shear_fixedPoint_iff`,
  `Papers.arxiv_2601_15827.shear_no_fixedPoint_of_snd_ne_zero`,
  `Papers.arxiv_2601_15827.identity_fixedPoint_iff`,
  `Papers.arxiv_2601_15827.identity_no_fixedPoint_of_ne_zero`

## Source correspondence

* `main.tex` (Section 4, Subsection "Fixed-point criterion"):
  - Fixed-point criterion theorem: `exists_interior_latticePoint_of_pick_criterion`,
    `interior_fundamentalParallelogram_eq`, `interior_fundamentalParallelogram_subset_halfOpen`,
    `exists_fixedPoint_of_pick_criterion` (sharp `|det(A - I)|` form),
    `exists_fixedPoint_of_pick_criterion_det` (`det(A - I)` corollary),
    `exists_fixedPoint_of_pick_criterion_trace_det`, and
    `exists_fixedPoint_of_det_sub_one_ne_zero`.
  - Example (`A_n = !![-n, 1; 1, 0]`): `exampleMat`, `exampleMat_det`, `exampleMat_isHyperbolic`,
    `exampleMat_sub_one_det`, `exampleMat_sub_one_det_tendsto_atTop`, `exampleMat_gcd_one`,
    `exampleMat_gcd_two`, `exampleMat_pick_criterion`, `exampleMat_pick_margin`,
    `exampleMat_pick_margin_tendsto_atTop`, `exampleMat_exists_fixedPoint`.
  - Eigenvalue-`1` fixed-point remark: `identity_fixedPoint_iff`,
    `identity_no_fixedPoint_of_ne_zero`, `shear_fixedPoint_iff`,
    `shear_no_fixedPoint_of_snd_ne_zero`.
-/

public section

open Set
open scoped EuclideanGeometry Matrix

namespace Papers.arxiv_2601_15827

/-! ### Pick's Criterion and Fixed Points of Affine Toral Automorphisms -/

/-- Under the Pick criterion `g₁ + g₂ ≤ |det(A - I)|` (with `det(A - I) ≠ 0`), the interior of
the convex hull of `fundamentalParallelogram A` contains at least one integer lattice point. -/
theorem exists_interior_latticePoint_of_pick_criterion {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0)
    (hcrit : Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) ≤
      (A.val - 1).det.natAbs) :
    ∃ p : Fin 2 → ℤ,
      AlgebraicGeometry.intToEuclidean 2 p ∈ interior ((fundamentalParallelogram A).hull ℝ) := by
  have hconv := isStrictlyPosConvex_fundamentalParallelogram hdet
  have hlat := isLatticePolygon_fundamentalParallelogram A
  have hpick := hconv.pick_theorem_interior hlat
  have hvol := measureReal_hull_fundamentalParallelogram A
  have hB := ncard_boundary_latticePoints_fundamentalParallelogram hdet
  rw [hvol, hB, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero] at hpick
  have hcrit_r :
      ((Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) : ℕ) : ℝ) ≤
        ((A.val - 1).det.natAbs : ℝ) := by
    exact_mod_cast hcrit
  push_cast at hpick hcrit_r
  have hI_ge : (1 : ℝ) ≤
      ((Polygon.latticePoints (interior ((fundamentalParallelogram A).hull ℝ))).ncard : ℝ) := by
    linarith
  have hI_nat : 1 ≤
      (Polygon.latticePoints (interior ((fundamentalParallelogram A).hull ℝ))).ncard := by
    exact_mod_cast hI_ge
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hI_nat)
  exact ⟨p, Polygon.mem_latticePoints.mp hp⟩

/-- The interior of the convex hull of `fundamentalParallelogram A` is precisely the image of the
open unit square `(0, 1)^2` under `A.val - 1` when `(A.val - 1).det ≠ 0`. -/
theorem interior_fundamentalParallelogram_eq {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0) :
    interior ((fundamentalParallelogram A).hull ℝ) =
      (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)) ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo 0 1) := by
  have hconv := isStrictlyPosConvex_fundamentalParallelogram hdet
  have harea : (col1 A 0 : ℝ) * (col2 A 1 : ℝ) - (col1 A 1 : ℝ) * (col2 A 0 : ℝ) =
      ((A.val - 1).det : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (intDet2_col1_col2 A)
    simpa [Polygon.intDet2_def] using this
  have hcoord : ∀ x : Fin 2 → ℝ,
      WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x) =
        x 0 • AlgebraicGeometry.intToEuclidean 2 (col1 A) +
          x 1 • AlgebraicGeometry.intToEuclidean 2 (col2 A) := fun x ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨x, _, rfl⟩ :=
      (fundamentalParallelogram_hull_eq A) ▸ (interior_subset hy)
    have hmem := mem_iInter.mp (hconv.interior_hull_eq_iInter_openEdgeHalfPlane ▸ hy)
    have h0 := hmem 0
    have h1 := hmem 1
    have h2 := hmem 2
    have h3 := hmem 3
    simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
      hcoord x] at h0 h1 h2 h3
    have hx_oo : x ∈ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1 := by
      intro i _
      rcases lt_or_gt_of_ne hdet with hneg | hpos
      · have hD : (0 : ℝ) < -((A.val - 1).det : ℝ) := by exact_mod_cast (neg_pos.mpr hneg)
        simp only [finRotate_apply, Fin.reduceAdd, fundamentalParallelogram_zero,
          fundamentalParallelogram_two, fundamentalParallelogram_one_of_nonpos hneg.le,
          fundamentalParallelogram_three_of_nonpos hneg.le,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          map_add, sub_zero] at h0 h1 h2 h3
        ring_nf at h0 h1 h2 h3
        have hx0_pos : 0 < x 0 := by nlinarith
        have hx0_lt : x 0 < 1 := by nlinarith
        have hx1_pos : 0 < x 1 := by nlinarith
        have hx1_lt : x 1 < 1 := by nlinarith
        fin_cases i
        · exact ⟨hx0_pos, hx0_lt⟩
        · exact ⟨hx1_pos, hx1_lt⟩
      · have hD : (0 : ℝ) < ((A.val - 1).det : ℝ) := by exact_mod_cast hpos
        simp only [finRotate_apply, Fin.reduceAdd, fundamentalParallelogram_zero,
          fundamentalParallelogram_two, fundamentalParallelogram_one_of_pos hpos,
          fundamentalParallelogram_three_of_pos hpos,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          map_add, sub_zero] at h0 h1 h2 h3
        ring_nf at h0 h1 h2 h3
        have hx0_pos : 0 < x 0 := by nlinarith
        have hx0_lt : x 0 < 1 := by nlinarith
        have hx1_pos : 0 < x 1 := by nlinarith
        have hx1_lt : x 1 < 1 := by nlinarith
        fin_cases i
        · exact ⟨hx0_pos, hx0_lt⟩
        · exact ⟨hx1_pos, hx1_lt⟩
    exact ⟨x, hx_oo, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x 0 ∧ x 0 < 1 := hx 0 (mem_univ 0)
    have hx1 : 0 < x 1 ∧ x 1 < 1 := hx 1 (mem_univ 1)
    rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
    intro i
    dsimp only
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      hcoord x]
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hD : (0 : ℝ) < -((A.val - 1).det : ℝ) := by exact_mod_cast (neg_pos.mpr hneg)
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
          Fin.reduceAdd, fundamentalParallelogram_zero, fundamentalParallelogram_two,
          fundamentalParallelogram_one_of_nonpos hneg.le,
          fundamentalParallelogram_three_of_nonpos hneg.le,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          map_add, sub_zero] <;>
        ring_nf <;>
        nlinarith
    · have hD : (0 : ℝ) < ((A.val - 1).det : ℝ) := by exact_mod_cast hpos
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
          Fin.reduceAdd, fundamentalParallelogram_zero, fundamentalParallelogram_two,
          fundamentalParallelogram_one_of_pos hpos, fundamentalParallelogram_three_of_pos hpos,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          map_add, sub_zero] <;>
        ring_nf <;>
        nlinarith

/-- The interior of the convex hull of `fundamentalParallelogram A` is contained in the image of
`[0, 1)^2` under `A.val - 1` whenever `(A.val - 1).det ≠ 0`. -/
theorem interior_fundamentalParallelogram_subset_halfOpen {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) :
    interior ((fundamentalParallelogram A).hull ℝ) ⊆
      (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (((A.val - 1).map Int.cast) *ᵥ x)) ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico 0 1) := by
  rw [interior_fundamentalParallelogram_eq hdet]
  exact image_mono (pi_mono fun _ _ ↦ Ioo_subset_Ico_self)

private lemma affineTorusMap_fixedPoint_iff_matAct_sub_one (A : GL (Fin 2) ℤ) (b x : Torus2) :
    affineTorusMap (mkAff A b) x = x ↔ matAct (A.val - 1) x = -b := by
  rw [affineTorusMap_mkAff, matAct_sub_matrix, matAct_one]
  constructor <;> intro h
  · calc matAct A.val x - x = matAct A.val x - (matAct A.val x + b) := by rw [h]
      _ = -b := by abel
  · calc matAct A.val x + b = (matAct A.val x - x) + x + b := by abel
      _ = -b + x + b := by rw [h]
      _ = x := by abel

/-- Whenever `1` is not an eigenvalue of `A` (`(A.val - 1).det ≠ 0`), every affine toral map
`affineTorusMap (mkAff A b)` has a fixed point in `Torus2`. -/
theorem exists_fixedPoint_of_det_sub_one_ne_zero {A : GL (Fin 2) ℤ}
    (hdet : (A.val - 1).det ≠ 0) (b : Torus2) :
    ∃ x : Torus2, affineTorusMap (mkAff A b) x = x := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := (A.val - 1).map Int.cast
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  obtain ⟨y, hy⟩ := toTorus2_surjective (-b)
  refine ⟨toTorus2 (M⁻¹ *ᵥ y), ?_⟩
  rw [affineTorusMap_fixedPoint_iff_matAct_sub_one, matAct_toTorus2, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec, hy]

/-- **Pick Fixed-Point Criterion** (sharp `|det(A - I)|` form): if `(A.val - 1).det ≠ 0` and
`g₁ + g₂ ≤ (A.val - 1).det.natAbs`, then `affineTorusMap (mkAff A b)` has a fixed point for every
`b : Torus2`. -/
theorem exists_fixedPoint_of_pick_criterion {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0)
    (hcrit : Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) ≤
      (A.val - 1).det.natAbs)
    (b : Torus2) :
    ∃ x : Torus2, affineTorusMap (mkAff A b) x = x := by
  obtain ⟨p, hp⟩ := exists_interior_latticePoint_of_pick_criterion hdet hcrit
  obtain ⟨t_p, _, ht_p⟩ := interior_fundamentalParallelogram_subset_halfOpen hdet hp
  set M : Matrix (Fin 2) (Fin 2) ℝ := (A.val - 1).map Int.cast
  have hMt : M *ᵥ t_p = fun i ↦ (p i : ℝ) := by
    ext i
    have hi := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) ht_p
    simpa [M] using hi
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  obtain ⟨y, hy⟩ := toTorus2_surjective (-b)
  refine ⟨toTorus2 (t_p + M⁻¹ *ᵥ y), ?_⟩
  rw [affineTorusMap_fixedPoint_iff_matAct_sub_one, matAct_toTorus2, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec, hMt, map_add,
    toTorus2_int, zero_add, hy]

/-- **Pick Fixed-Point Criterion** (`det(A - I) ≥ g₁ + g₂` specialization): if
`(A.val - 1).det ≠ 0` and `(g₁ + g₂ : ℤ) ≤ (A.val - 1).det`, then `affineTorusMap (mkAff A b)`
has a fixed point for every `b : Torus2`. -/
theorem exists_fixedPoint_of_pick_criterion_det {A : GL (Fin 2) ℤ} (hdet : (A.val - 1).det ≠ 0)
    (hcrit : (Int.gcd (A.val 0 0 - 1) (A.val 1 0) +
      Int.gcd (A.val 0 1) (A.val 1 1 - 1) : ℤ) ≤ (A.val - 1).det)
    (b : Torus2) :
    ∃ x : Torus2, affineTorusMap (mkAff A b) x = x :=
  exists_fixedPoint_of_pick_criterion hdet (by omega) b

/-- Determinant-and-trace formulation of the Pick fixed-point criterion using
`det(A - I) = det(A) - tr(A) + 1`. -/
theorem exists_fixedPoint_of_pick_criterion_trace_det {A : GL (Fin 2) ℤ}
    (hdet : A.val.det - A.val.trace + 1 ≠ 0)
    (hcrit : (Int.gcd (A.val 0 0 - 1) (A.val 1 0) +
      Int.gcd (A.val 0 1) (A.val 1 1 - 1) : ℤ) ≤ A.val.det - A.val.trace + 1)
    (b : Torus2) :
    ∃ x : Torus2, affineTorusMap (mkAff A b) x = x :=
  exists_fixedPoint_of_pick_criterion_det (by rwa [det_sub_one_eq])
    (by rwa [det_sub_one_eq]) b

/-! ### Examples: Hyperbolic Family `A_n` and Parabolic Shear -/

/-- The family of unimodular matrices `A_n = !![-n, 1; 1, 0]` in `GL (Fin 2) ℤ`. -/
@[expose] def exampleMat (n : ℤ) : GL (Fin 2) ℤ where
  val := !![-n, 1; 1, 0]
  inv := !![0, 1; 1, n]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional unfolding of `exampleMat`. -/
theorem exampleMat_def (n : ℤ) :
    (exampleMat n).val = !![-n, 1; 1, 0] :=
  rfl

/-- Underlying matrix entries of `exampleMat n`. -/
@[simp]
theorem exampleMat_val (n : ℤ) : (exampleMat n).val = !![-n, 1; 1, 0] :=
  rfl

/-- `exampleMat n` has determinant `-1`. -/
theorem exampleMat_det (n : ℤ) : (exampleMat n).val.det = -1 := by
  simp [Matrix.det_fin_two]

/-- Every `exampleMat n` is hyperbolic in `GL (Fin 2) ℤ`. -/
theorem exampleMat_isHyperbolic (n : ℤ) : IsHyperbolic (exampleMat n) :=
  (isHyperbolic_iff (exampleMat n)).mpr (Or.inl (exampleMat_det n))

/-- The determinant of `(exampleMat n).val - 1` equals `n`. -/
theorem exampleMat_sub_one_det (n : ℤ) : ((exampleMat n).val - 1).det = n := by
  rw [det_sub_one_eq, exampleMat_det, Matrix.trace_fin_two]
  simp

/-- The first column gcd `g₁` of `(exampleMat n).val - 1` equals `1`. -/
theorem exampleMat_gcd_one (n : ℤ) :
    Int.gcd ((exampleMat n).val 0 0 - 1) ((exampleMat n).val 1 0) = 1 := by
  simp

/-- The second column gcd `g₂` of `(exampleMat n).val - 1` equals `1`. -/
theorem exampleMat_gcd_two (n : ℤ) :
    Int.gcd ((exampleMat n).val 0 1) ((exampleMat n).val 1 1 - 1) = 1 := by
  simp

/-- Exact Pick-criterion margin `det(A_n - I) - g₁ - g₂ = n - 2` for `exampleMat n`. -/
theorem exampleMat_pick_margin (n : ℤ) :
    ((exampleMat n).val - 1).det -
      (Int.gcd ((exampleMat n).val 0 0 - 1) ((exampleMat n).val 1 0) : ℤ) -
      (Int.gcd ((exampleMat n).val 0 1) ((exampleMat n).val 1 1 - 1) : ℤ) = n - 2 := by
  rw [exampleMat_sub_one_det, exampleMat_gcd_one, exampleMat_gcd_two]
  ring

/-- For `2 ≤ n`, `exampleMat n` satisfies the Pick criterion `g₁ + g₂ ≤ det(A_n - I)`. -/
theorem exampleMat_pick_criterion {n : ℤ} (hn : 2 ≤ n) :
    ((exampleMat n).val - 1).det ≠ 0 ∧
      (Int.gcd ((exampleMat n).val 0 0 - 1) ((exampleMat n).val 1 0) +
        Int.gcd ((exampleMat n).val 0 1) ((exampleMat n).val 1 1 - 1) : ℤ) ≤
          ((exampleMat n).val - 1).det := by
  rw [exampleMat_sub_one_det, exampleMat_gcd_one, exampleMat_gcd_two]
  exact ⟨by omega, by omega⟩

/-- For every `n ≥ 2` and every `b : Torus2`, `affineTorusMap (mkAff (exampleMat n) b)` has a
fixed point by the Pick criterion. -/
theorem exampleMat_exists_fixedPoint {n : ℤ} (hn : 2 ≤ n) (b : Torus2) :
    ∃ x : Torus2, affineTorusMap (mkAff (exampleMat n) b) x = x :=
  exists_fixedPoint_of_pick_criterion_det (exampleMat_pick_criterion hn).1
    (exampleMat_pick_criterion hn).2 b

/-- As `n → ∞` in `ℕ`, `det(A_n - I) = n → ∞`. -/
theorem exampleMat_sub_one_det_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ ((exampleMat n).val - 1).det) Filter.atTop Filter.atTop := by
  have hfun : (fun n : ℕ ↦ ((exampleMat n).val - 1).det) = fun n : ℕ ↦ (n : ℤ) :=
    funext fun n ↦ exampleMat_sub_one_det n
  rw [hfun]
  exact tendsto_natCast_atTop_atTop

/-- As `n → ∞` in `ℕ`, the Pick-criterion margin `det(A_n - I) - g₁ - g₂ = n - 2 → ∞`. -/
theorem exampleMat_pick_margin_tendsto_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((exampleMat n).val - 1).det -
          (Int.gcd ((exampleMat n).val 0 0 - 1) ((exampleMat n).val 1 0) : ℤ) -
          (Int.gcd ((exampleMat n).val 0 1) ((exampleMat n).val 1 1 - 1) : ℤ))
      Filter.atTop Filter.atTop := by
  have hfun :
      (fun n : ℕ ↦
        ((exampleMat n).val - 1).det -
          (Int.gcd ((exampleMat n).val 0 0 - 1) ((exampleMat n).val 1 0) : ℤ) -
          (Int.gcd ((exampleMat n).val 0 1) ((exampleMat n).val 1 1 - 1) : ℤ)) =
      fun n : ℕ ↦ (n : ℤ) + (-2) :=
    funext fun n ↦ by rw [exampleMat_pick_margin, sub_eq_add_neg]
  rw [hfun]
  exact (tendsto_natCast_atTop_atTop (R := ℤ)).atTop_add tendsto_const_nhds

/-- The affine shear map `affineTorusMap (mkAff shearMat b)` has a fixed point in `Torus2` if and
only if the second coordinate `b 1` vanishes in `UnitAddCircle`. -/
theorem shear_fixedPoint_iff (b : Torus2) :
    (∃ x : Torus2, affineTorusMap (mkAff shearMat b) x = x) ↔ b 1 = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 := congr_fun hx 1
    simp only [affineTorusMap_mkAff, Pi.add_apply, matAct_apply, shearMat_val, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_zsmul, one_zsmul, zero_add] at h1
    exact add_eq_left.mp h1
  · intro hb1
    refine ⟨fun i ↦ if i = 0 then 0 else -b 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hb1]

/-- For any translation `b : Torus2` with `b 1 ≠ 0`, `affineTorusMap (mkAff shearMat b)` has no
fixed point in `Torus2`. -/
theorem shear_no_fixedPoint_of_snd_ne_zero {b : Torus2} (hb : b 1 ≠ 0) :
    ¬ ∃ x : Torus2, affineTorusMap (mkAff shearMat b) x = x :=
  fun h ↦ hb ((shear_fixedPoint_iff b).mp h)

/-- For `A = 1 : GL (Fin 2) ℤ` (which has `1` as an eigenvalue), `affineTorusMap (mkAff 1 b)`
has a fixed point in `Torus2` if and only if `b = 0`. -/
theorem identity_fixedPoint_iff (b : Torus2) :
    (∃ x : Torus2, affineTorusMap (mkAff 1 b) x = x) ↔ b = 0 := by
  simp [affineTorusMap_mkAff, matAct_one]

/-- For every nonzero translation `b : Torus2`, the affine identity map `affineTorusMap (mkAff 1 b)`
has no fixed point in `Torus2`. -/
theorem identity_no_fixedPoint_of_ne_zero {b : Torus2} (hb : b ≠ 0) :
    ¬ ∃ x : Torus2, affineTorusMap (mkAff 1 b) x = x :=
  fun h ↦ hb ((identity_fixedPoint_iff b).mp h)

end Papers.arxiv_2601_15827
