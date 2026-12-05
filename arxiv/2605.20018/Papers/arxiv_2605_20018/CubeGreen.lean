module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.Preliminary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2 Cube Geometry, Averaging, and Green's Identity

This module formalizes the cube measure properties, dyadic parent-to-children averaging identity,
coordinate Green's identity, and vertical oscillation estimate of Section 2 (`main.tex`, lines
400–501) of Llorente and Nicolau (*The Law of the Iterated Logarithm for smooth functions*,
`arXiv:2605.20018`):

* Cube measurability, compactness, and volumes (`measurableSet_closedCubeRd`,
  `isCompact_closedCubeRd`, `volume_closedCubeRd`, `volume_halfOpenCubeRd`), boundary-null
  integral invariance (`setIntegral_closedCubeRd_eq_halfOpenCubeRd`), and dyadic parent-to-children
  averaging (`cubeAvgT_parent_eq_avg_children`).
* Regularity helpers for `operatorT`, `liftHalfSpace`, and `laplacianHalfSpace`
  (`contDiffOn_liftHalfSpace`, `continuousOn_laplacianHalfSpace`, `continuous_operatorT`,
  `halfSpaceEquiv_zero_one`, `norm_halfSpaceEquiv_fst`).
* Lemma 2.2 (`mainlem`, `main2`): coordinate Green's identity (`cubeAvgT_sub_eq_lateral_sum`) and
  vertical variation estimate (`abs_cubeAvgT_sub_le`) for `cubeAvgT`.
-/

public section

namespace Papers.arxiv_2605_20018

open InnerProductSpace MeasureTheory Set Filter
open scoped InnerProductSpace Laplacian Topology Interval

/-! ### Cube Measure, Boundary-Null Helpers, and Dyadic Averaging -/

/-- The closed axis-aligned cube `closedCubeRd a l` is measurable. -/
theorem measurableSet_closedCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) :
    MeasurableSet (closedCubeRd a l) := by
  have h : closedCubeRd a l =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Icc (a j) (a j + l) := by
    ext x
    simp [mem_closedCubeRd]
  rw [h]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

private lemma measurableSet_halfOpenCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) :
    MeasurableSet (halfOpenCubeRd a l) := by
  have h : halfOpenCubeRd a l =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Ico (a j) (a j + l) := by
    ext x
    simp [mem_halfOpenCubeRd]
  rw [h]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable

/-- The closed axis-aligned cube `closedCubeRd a l` is compact. -/
theorem isCompact_closedCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) :
    IsCompact (closedCubeRd a l) := by
  have h : closedCubeRd a l =
      (WithLp.toLp 2) '' (Set.univ.pi fun j ↦ Icc (a j) (a j + l)) := by
    ext x
    simp only [mem_closedCubeRd, mem_image]
    constructor
    · intro hx
      refine ⟨x.ofLp, ?_, rfl⟩
      rw [Set.mem_pi]
      intro j _
      exact hx j
    · rintro ⟨v, hv, rfl⟩ j
      rw [Set.mem_pi] at hv
      exact hv j (mem_univ j)
  rw [h]
  exact (isCompact_univ_pi fun j ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Volume of a closed axis-aligned cube of sidelength `l ≥ 0` in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_closedCubeRd {d : ℕ} (a : Fin d → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    volume (closedCubeRd a l) = ENNReal.ofReal (l ^ d) := by
  have hpre : closedCubeRd a l =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun j ↦ Icc (a j) (a j + l)) := by
    ext x
    rw [mem_closedCubeRd, mem_preimage, Set.mem_pi]
    simp
  have hmeas : MeasurableSet (Set.univ.pi fun j : Fin d ↦ Icc (a j) (a j + l)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hmeas.nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hl]

/-- Volume of a half-open axis-aligned cube of sidelength `l ≥ 0` in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_halfOpenCubeRd {d : ℕ} (a : Fin d → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    volume (halfOpenCubeRd a l) = ENNReal.ofReal (l ^ d) := by
  have hpre : halfOpenCubeRd a l =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun j ↦ Ico (a j) (a j + l)) := by
    ext x
    rw [mem_halfOpenCubeRd, mem_preimage, Set.mem_pi]
    simp
  have hmeas : MeasurableSet (Set.univ.pi fun j : Fin d ↦ Ico (a j) (a j + l)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hmeas.nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow hl]

private lemma halfOpenCubeRd_ae_eq_closedCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ) :
    halfOpenCubeRd a l =ᵐ[volume] closedCubeRd a l := by
  by_cases hl : 0 ≤ l
  · refine ae_eq_of_subset_of_measure_ge ?_ ?_
      (measurableSet_halfOpenCubeRd a l).nullMeasurableSet
      (by rw [volume_closedCubeRd a hl]; exact ENNReal.ofReal_ne_top)
    · intro x hx
      rw [mem_closedCubeRd]
      rw [mem_halfOpenCubeRd] at hx
      intro j
      exact Ico_subset_Icc_self (hx j)
    · rw [volume_closedCubeRd a hl, volume_halfOpenCubeRd a hl]
  · push Not at hl
    cases d with
    | zero =>
      have heq : halfOpenCubeRd a l = closedCubeRd a l := by
        ext x
        simp [mem_halfOpenCubeRd, mem_closedCubeRd]
      rw [heq]
    | succ n =>
      have h1 : halfOpenCubeRd a l = ∅ := by
        ext x
        simp only [mem_halfOpenCubeRd, mem_empty_iff_false, iff_false, not_forall, mem_Ico,
          not_and, not_lt]
        exact ⟨0, fun h ↦ by linarith⟩
      have h2 : closedCubeRd a l = ∅ := by
        ext x
        simp only [mem_closedCubeRd, mem_empty_iff_false, iff_false, not_forall, mem_Icc,
          not_and, not_le]
        exact ⟨0, fun h ↦ by linarith⟩
      rw [h1, h2]

/-- The set integral of any function over `closedCubeRd a l` equals its integral over
`halfOpenCubeRd a l`. -/
theorem setIntegral_closedCubeRd_eq_halfOpenCubeRd {d : ℕ} (a : Fin d → ℝ) (l : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in closedCubeRd a l, f x = ∫ x in halfOpenCubeRd a l, f x :=
  setIntegral_congr_set (halfOpenCubeRd_ae_eq_closedCubeRd a l).symm

/-- Cube average `cubeAvgT u a l t` expressed via the half-open cube `halfOpenCubeRd a l`. -/
theorem cubeAvgT_eq_halfOpen {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) (l t : ℝ) :
    cubeAvgT u a l t = l⁻¹ ^ d * ∫ x in halfOpenCubeRd a l, operatorT u x t := by
  rw [cubeAvgT_def, setIntegral_closedCubeRd_eq_halfOpenCubeRd]

/-- Dyadic parent-to-children averaging identity for `cubeAvgT` on a cube of sidelength `2 * l`. -/
theorem cubeAvgT_parent_eq_avg_children {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (a : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (t : ℝ)
    (hint : IntegrableOn (fun x ↦ operatorT u x t) (closedCubeRd a (2 * l))) :
    cubeAvgT u a (2 * l) t =
      (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        cubeAvgT u (fun j ↦ a j + (ε j : ℝ) * l) l t := by
  let child : (Fin d → Fin 2) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun ε ↦ halfOpenCubeRd (fun j ↦ a j + (ε j : ℝ) * l) l
  have hsub : ∀ ε : Fin d → Fin 2, child ε ⊆ halfOpenCubeRd a (2 * l) := by
    intro ε x hx
    rw [mem_halfOpenCubeRd] at hx ⊢
    intro j
    have hxj := hx j
    simp only [mem_Ico] at hxj ⊢
    have hε : ε j = 0 ∨ ε j = 1 := by omega
    rcases hε with hε | hε
    · rw [hε] at hxj
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_mul,
        add_zero] at hxj
      exact ⟨hxj.1, by linarith [hxj.2]⟩
    · rw [hε] at hxj
      simp only [Fin.val_one, Nat.cast_one, one_mul] at hxj
      exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  have hunion : (⋃ ε ∈ (Finset.univ : Finset (Fin d → Fin 2)), child ε) =
      halfOpenCubeRd a (2 * l) := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · rintro ⟨ε, hε⟩
      exact hsub ε hε
    · intro hx
      rw [mem_halfOpenCubeRd] at hx
      refine ⟨fun j ↦ if x.ofLp j < a j + l then 0 else 1, ?_⟩
      rw [mem_halfOpenCubeRd]
      intro j
      simp only [mem_Ico]
      by_cases hj : x.ofLp j < a j + l
      · simp only [hj, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
          zero_mul, add_zero]
        exact ⟨(hx j).1, trivial⟩
      · have hj' : a j + l ≤ x.ofLp j := not_lt.mp hj
        simp only [hj, ↓reduceIte, Fin.val_one, Nat.cast_one, one_mul]
        exact ⟨hj', by linarith [(hx j).2]⟩
  have hdisj : ((Finset.univ : Finset (Fin d → Fin 2)) : Set (Fin d → Fin 2)).Pairwise
      (Function.onFun Disjoint child) := by
    intro ε _ ε' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    rw [mem_halfOpenCubeRd] at hx hx'
    have h1 := hx j
    have h2 := hx' j
    simp only [mem_Ico] at h1 h2
    have hε : ε j = 0 ∨ ε j = 1 := by omega
    have hε' : ε' j = 0 ∨ ε' j = 1 := by omega
    rcases hε with hε | hε <;> rcases hε' with hε' | hε'
    · exact hj (hε.trans hε'.symm)
    · rw [hε] at h1; rw [hε'] at h2
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_mul, add_zero] at h1
      simp only [Fin.val_one, Nat.cast_one, one_mul] at h2
      linarith [h1.2, h2.1]
    · rw [hε] at h1; rw [hε'] at h2
      simp only [Fin.val_one, Nat.cast_one, one_mul] at h1
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_mul, add_zero] at h2
      linarith [h1.1, h2.2]
    · exact hj (hε.trans hε'.symm)
  have hint_half : IntegrableOn (fun x ↦ operatorT u x t) (halfOpenCubeRd a (2 * l)) :=
    hint.congr_set_ae (halfOpenCubeRd_ae_eq_closedCubeRd a (2 * l))
  have hint_child : ∀ ε ∈ (Finset.univ : Finset (Fin d → Fin 2)),
      IntegrableOn (fun x ↦ operatorT u x t) (child ε) :=
    fun ε _ ↦ hint_half.mono_set (hsub ε)
  have hsum_int : ∫ x in halfOpenCubeRd a (2 * l), operatorT u x t =
      ∑ ε : Fin d → Fin 2, ∫ x in child ε, operatorT u x t := by
    rw [← hunion]
    exact integral_biUnion_finset Finset.univ (fun ε _ ↦ measurableSet_halfOpenCubeRd _ _)
      hdisj hint_child
  simp_rw [cubeAvgT_eq_halfOpen]
  rw [hsum_int, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hpow : (2 * l)⁻¹ ^ d = (2 ^ d : ℝ)⁻¹ * l⁻¹ ^ d := by
    rw [mul_inv, mul_pow, inv_pow, mul_comm]
  rw [hpow, mul_assoc]

/-! ### Coordinate Partial Derivatives, Lateral Faces, and Green's Identity (Lemma 2.2) -/

/-- Coordinate partial derivative $\partial_{x_j} u(x, y)$ in direction $e_j$. -/
noncomputable def partialX {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  fderiv ℝ u (x, y) (EuclideanSpace.single j 1, 0)

theorem partialX_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    partialX u j x y = fderiv ℝ u (x, y) (EuclideanSpace.single j 1, 0) := by
  rfl

/-- Point on the $j$-th lateral face $x_j = c$ with remaining coordinates $x'$. -/
noncomputable def lateralFacePoint {d : ℕ} (j : Fin d) (c : ℝ)
    (x' : {i : Fin d // i ≠ j} → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if h : i = j then c else x' ⟨i, h⟩

theorem lateralFacePoint_def {d : ℕ} (j : Fin d) (c : ℝ)
    (x' : {i : Fin d // i ≠ j} → ℝ) :
    lateralFacePoint j c x' = WithLp.toLp 2 fun i ↦ if h : i = j then c else x' ⟨i, h⟩ := by
  rfl

/-- $(d-1)$-dimensional cube of remaining coordinates on the $j$-th lateral face. -/
def lateralFaceCube {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (j : Fin d) :
    Set ({i : Fin d // i ≠ j} → ℝ) :=
  {x' | ∀ i, x' i ∈ Icc (a i.1) (a i.1 + l)}

@[simp]
theorem mem_lateralFaceCube {d : ℕ} {a : Fin d → ℝ} {l : ℝ} {j : Fin d}
    {x' : {i : Fin d // i ≠ j} → ℝ} :
    x' ∈ lateralFaceCube a l j ↔ ∀ i, x' i ∈ Icc (a i.1) (a i.1 + l) := by
  exact Iff.rfl

private lemma measurableSet_lateralFaceCube {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (j : Fin d) :
    MeasurableSet (lateralFaceCube a l j) := by
  have h : lateralFaceCube a l j =
      Set.univ.pi fun i : {i : Fin d // i ≠ j} ↦ Icc (a i.1) (a i.1 + l) := by
    ext x'
    rw [mem_lateralFaceCube, Set.mem_pi]
    simp
  rw [h]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma isCompact_lateralFaceCube {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (j : Fin d) :
    IsCompact (lateralFaceCube a l j) := by
  have h : lateralFaceCube a l j =
      Set.univ.pi fun i : {i : Fin d // i ≠ j} ↦ Icc (a i.1) (a i.1 + l) := by
    ext x'
    rw [mem_lateralFaceCube, Set.mem_pi]
    simp
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def partialXX {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2) (x, y)
    (EuclideanSpace.single j 1, 0)

private noncomputable def partialYY {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialY u p.1 p.2) (x, y) (0, 1)

/-- Lifting a $C^n$ function on `UpperHalfSpaceRd d` via `halfSpaceEquiv d` yields a $C^n$
function on `halfSpaceEquiv d '' UpperHalfSpaceRd d`. -/
theorem contDiffOn_liftHalfSpace {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ n u (UpperHalfSpaceRd d)) :
    ContDiffOn ℝ n (liftHalfSpace u) (halfSpaceEquiv d '' UpperHalfSpaceRd d) := by
  have hmap : MapsTo (halfSpaceEquiv d).symm
      (halfSpaceEquiv d '' UpperHalfSpaceRd d) (UpperHalfSpaceRd d) := by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp
  have hcomp : liftHalfSpace u = u ∘ (halfSpaceEquiv d).symm := liftHalfSpace_def u
  rw [hcomp]
  exact hu.comp (halfSpaceEquiv d).symm.contDiff.contDiffOn hmap

/-- The spatial-vertical Laplacian `laplacianHalfSpace u` is continuous on `UpperHalfSpaceRd d`
when `u` is $C^2$. -/
theorem continuousOn_laplacianHalfSpace {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ laplacianHalfSpace u p.1 p.2)
      (UpperHalfSpaceRd d) := by
  simp_rw [laplacianHalfSpace_def]
  have he_open : IsOpen (halfSpaceEquiv d '' UpperHalfSpaceRd d) :=
    (halfSpaceEquiv d).toHomeomorph.isOpenMap _ (isOpen_upperHalfSpaceRd d)
  have hΔ : ContinuousOn (Δ (liftHalfSpace u)) (halfSpaceEquiv d '' UpperHalfSpaceRd d) :=
    (contDiffOn_liftHalfSpace hu).continuousOn_laplacian he_open
  exact hΔ.comp (halfSpaceEquiv d).continuous.continuousOn (mapsTo_image _ _)

private lemma contDiffOn_directionalFDeriv {d : ℕ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (v : EuclideanSpace ℝ (Fin d) × ℝ) :
    ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ u p v)
      (UpperHalfSpaceRd d) := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ u) (UpperHalfSpaceRd d) :=
    hu.fderiv_of_isOpen (isOpen_upperHalfSpaceRd d) (by norm_num)
  have happ : ContDiff ℝ 1 (ContinuousLinearMap.apply ℝ ℝ v :
      (EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.of_le le_top
  exact happ.contDiffOn.comp hf1 (mapsTo_univ _ _)

private lemma continuousOn_partialXX {d : ℕ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (j : Fin d) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialXX u j p.1 p.2)
      (UpperHalfSpaceRd d) := by
  have hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2)
      (UpperHalfSpaceRd d) := by
    simp_rw [partialX_def]
    exact contDiffOn_directionalFDeriv hu (EuclideanSpace.single j 1, 0)
  have hdg : ContDiffOn ℝ 0
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2))
      (UpperHalfSpaceRd d) :=
    hg.fderiv_of_isOpen (isOpen_upperHalfSpaceRd d) le_rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hdg.continuousOn)

private lemma continuousOn_partialYY {d : ℕ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialYY u p.1 p.2)
      (UpperHalfSpaceRd d) := by
  have hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialY u p.1 p.2)
      (UpperHalfSpaceRd d) := by
    simp_rw [partialY_def]
    exact contDiffOn_directionalFDeriv hu (0, 1)
  have hdg : ContDiffOn ℝ 0
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialY u p.1 p.2))
      (UpperHalfSpaceRd d) :=
    hg.fderiv_of_isOpen (isOpen_upperHalfSpaceRd d) le_rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ
    ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).continuous.comp_continuousOn hdg.continuousOn)

private lemma halfSpaceEquiv_single {d : ℕ} (j : Fin d) :
    halfSpaceEquiv d (EuclideanSpace.single j 1, 0) =
      EuclideanSpace.single (Fin.castSucc j) 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [halfSpaceEquiv_apply_last, EuclideanSpace.single]
  · intro k
    rw [halfSpaceEquiv_apply_castSucc]
    simp [EuclideanSpace.single]

/-- Image of the vertical unit vector `(0, 1)` under `halfSpaceEquiv d`. -/
theorem halfSpaceEquiv_zero_one {d : ℕ} :
    halfSpaceEquiv d (0, 1) = EuclideanSpace.single (Fin.last d) 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [halfSpaceEquiv_apply_last, EuclideanSpace.single]
  · intro k
    rw [halfSpaceEquiv_apply_castSucc]
    simp [EuclideanSpace.single]

private lemma second_directional_liftHalfSpace {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d))
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ UpperHalfSpaceRd d)
    (v : EuclideanSpace ℝ (Fin d) × ℝ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (liftHalfSpace u) w (halfSpaceEquiv d v))
        (halfSpaceEquiv d p) (halfSpaceEquiv d v) =
      fderiv ℝ (fun q ↦ fderiv ℝ u q v) p v := by
  let e := halfSpaceEquiv d
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have he_open : IsOpen (e '' UpperHalfSpaceRd d) :=
    e.toHomeomorph.isOpenMap _ hopen
  have hev : (fun w ↦ fderiv ℝ (liftHalfSpace u) w (e v)) =ᶠ[𝓝 (e p)]
      (fun w ↦ fderiv ℝ u (e.symm w) v) := by
    filter_upwards [he_open.mem_nhds (mem_image_of_mem e hp)] with w hw
    rcases hw with ⟨q, hq, rfl⟩
    have hdiff_q : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (liftHalfSpace u)
        ((fderiv ℝ u q).comp (e.symm : _ →L[ℝ] _)) (e q) := by
      have h1 : DifferentiableAt ℝ u (e.symm (e q)) := by simpa using hdiff_q
      simpa [liftHalfSpace_def, Function.comp_def] using
        h1.hasFDerivAt.comp (e q) e.symm.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simp [e]
  rw [hev.fderiv_eq]
  have hg_diff : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q v) p :=
    ((contDiffOn_directionalFDeriv hu v).contDiffAt (hopen.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hcomp2 : HasFDerivAt (fun w ↦ fderiv ℝ u (e.symm w) v)
      ((fderiv ℝ (fun q ↦ fderiv ℝ u q v) p).comp (e.symm : _ →L[ℝ] _)) (e p) := by
    have h1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q v) (e.symm (e p)) := by
      simpa using hg_diff
    simpa [Function.comp_def] using h1.hasFDerivAt.comp (e p) e.symm.hasFDerivAt
  rw [hcomp2.fderiv, ContinuousLinearMap.comp_apply]
  simp [e]

private lemma laplacianHalfSpace_eq_sum_partialXX_add_partialYY {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d))
    {x : EuclideanSpace ℝ (Fin d)} {y : ℝ} (hy : 0 < y) :
    laplacianHalfSpace u x y = (∑ j : Fin d, partialXX u j x y) + partialYY u x y := by
  let e := halfSpaceEquiv d
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hp : (x, y) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr hy
  have he_open : IsOpen (e '' UpperHalfSpaceRd d) :=
    e.toHomeomorph.isOpenMap _ (isOpen_upperHalfSpaceRd d)
  have hlift_fderiv : DifferentiableAt ℝ (fderiv ℝ (liftHalfSpace u)) (e (x, y)) := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) :=
      (contDiffOn_liftHalfSpace hu).fderiv_of_isOpen he_open (by norm_num)
    exact (hf1.contDiffAt (he_open.mem_nhds (mem_image_of_mem e hp))).differentiableAt one_ne_zero
  rw [laplacianHalfSpace_def, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hlift_fderiv,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b (Fin.castSucc j) = e (EuclideanSpace.single j 1, 0) := by
      simp [b, EuclideanSpace.basisFun_apply, halfSpaceEquiv_single, e]
    rw [hbj]
    simpa [partialXX, partialX_def] using
      second_directional_liftHalfSpace hu hp (EuclideanSpace.single j 1, 0)
  · have hblast : b (Fin.last d) = e (0, 1) := by
      simp [b, EuclideanSpace.basisFun_apply, halfSpaceEquiv_zero_one, e]
    rw [hblast]
    simpa [partialYY, partialY_def] using second_directional_liftHalfSpace hu hp (0, 1)

private lemma operatorT_sub_eq_sum_integral_partialXX {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d))
    (x : EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    operatorT u x t - operatorT u x s =
      ∑ j : Fin d, ∫ y in s..t, y * partialXX u j x y := by
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hΔ_cont : ContinuousOn (fun h : ℝ ↦ h * laplacianHalfSpace u x h) (Icc s 1) := by
    have hmap : MapsTo (fun h : ℝ ↦ (x, h)) (Icc s 1) (UpperHalfSpaceRd d) := fun h hh ↦
      (mem_upperHalfSpaceRd).mpr (hs.trans_le hh.1)
    have hΔ := (continuousOn_laplacianHalfSpace hu).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap
    exact continuousOn_id.mul hΔ
  have hint_st : IntervalIntegrable (fun h ↦ h * laplacianHalfSpace u x h) volume s t := by
    refine (hΔ_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hst]
    exact fun h hh ↦ ⟨hh.1, hh.2.trans ht1⟩
  have hint_t1 : IntervalIntegrable (fun h ↦ h * laplacianHalfSpace u x h) volume t 1 := by
    refine (hΔ_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht1]
    exact fun h hh ↦ ⟨hst.trans hh.1, hh.2⟩
  have hsplit_int : (∫ h in s..1, h * laplacianHalfSpace u x h) -
      (∫ h in t..1, h * laplacianHalfSpace u x h) =
      ∫ y in s..t, y * laplacianHalfSpace u x y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_st hint_t1]
    ring
  have hF_deriv : ∀ y ∈ uIcc s t,
      HasDerivAt (fun r : ℝ ↦ r * partialY u x r - u (x, r)) (y * partialYY u x y) y := by
    intro y hy
    rw [uIcc_of_le hst] at hy
    have hy0 : 0 < y := hs.trans_le hy.1
    have hp : (x, y) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr hy0
    have hline : HasDerivAt (fun r : ℝ ↦ (x, r))
        ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hu_diff : DifferentiableAt ℝ u (x, y) :=
      (hu.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hdu : HasDerivAt (fun r : ℝ ↦ u (x, r)) (partialY u x y) y := by
      rw [partialY_def]
      exact hu_diff.hasFDerivAt.comp_hasDerivAt y hline
    have hpy_diff : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialY u q.1 q.2) (x, y) := by
      simp_rw [partialY_def]
      exact ((contDiffOn_directionalFDeriv hu (0, 1)).contDiffAt
        (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hdpy : HasDerivAt (fun r : ℝ ↦ partialY u x r) (partialYY u x y) y := by
      rw [partialYY]
      exact hpy_diff.hasFDerivAt.comp_hasDerivAt y hline
    have hmul := ((hasDerivAt_id y).mul hdpy).sub hdu
    exact hmul.congr_deriv (by dsimp [id]; ring)
  have hint_yy : IntervalIntegrable (fun y ↦ y * partialYY u x y) volume s t := by
    have hmap : MapsTo (fun y : ℝ ↦ (x, y)) (uIcc s t) (UpperHalfSpaceRd d) := by
      rw [uIcc_of_le hst]
      exact fun y hy ↦ (mem_upperHalfSpaceRd).mpr (hs.trans_le hy.1)
    exact (continuousOn_id.mul ((continuousOn_partialYY hu).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap)).intervalIntegrable
  have hftc_yy : ∫ y in s..t, y * partialYY u x y =
      (t * partialY u x t - u (x, t)) - (s * partialY u x s - u (x, s)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_yy
  have hint_xx : ∀ j : Fin d, IntervalIntegrable (fun y ↦ y * partialXX u j x y) volume s t := by
    intro j
    have hmap : MapsTo (fun y : ℝ ↦ (x, y)) (uIcc s t) (UpperHalfSpaceRd d) := by
      rw [uIcc_of_le hst]
      exact fun y hy ↦ (mem_upperHalfSpaceRd).mpr (hs.trans_le hy.1)
    exact (continuousOn_id.mul ((continuousOn_partialXX hu j).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap)).intervalIntegrable
  have hΔ_eq : ∫ y in s..t, y * laplacianHalfSpace u x y =
      (∑ j : Fin d, ∫ y in s..t, y * partialXX u j x y) + ∫ y in s..t, y * partialYY u x y := by
    have hcongr : ∫ y in s..t, y * laplacianHalfSpace u x y =
        ∫ y in s..t, ((∑ j : Fin d, y * partialXX u j x y) + y * partialYY u x y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hst] at hy
      rw [laplacianHalfSpace_eq_sum_partialXX_add_partialYY hu (hs.trans_le hy.1),
        mul_add, Finset.mul_sum]
    have hint_sum : IntervalIntegrable (fun y ↦ ∑ j : Fin d, y * partialXX u j x y)
        volume s t := by
      rw [show (fun y ↦ ∑ j : Fin d, y * partialXX u j x y) =
          ∑ j : Fin d, fun y ↦ y * partialXX u j x y by ext y; simp]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_xx j
    rw [hcongr, intervalIntegral.integral_add hint_sum hint_yy,
      intervalIntegral.integral_finsetSum fun j _ ↦ hint_xx j]
  simp only [operatorT_def]
  linarith

/-- For $u \in C^2(\mathbb{R}^{d+1}_+)$ and $t \in (0, 1]$, the slice $x \mapsto T(x, t)$ is
continuous on $\mathbb{R}^d$. -/
theorem continuous_operatorT {d : ℕ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ operatorT u x t) := by
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hcont_u : Continuous (fun x ↦ u (x, t)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hu.continuousOn.continuousAt
      (hopen.mem_nhds ((mem_upperHalfSpaceRd).mpr ht0))).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hcont_py : Continuous (fun x ↦ t * partialY u x t) := by
    refine continuous_const.mul ?_
    simp_rw [partialY_def]
    rw [continuous_iff_continuousAt]
    intro x
    exact ((contDiffOn_directionalFDeriv hu (0, 1)).continuousOn.continuousAt
      (hopen.mem_nhds ((mem_upperHalfSpaceRd).mpr ht0))).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hcont_int : Continuous (fun x ↦ ∫ h in t..1, h * laplacianHalfSpace u x h) := by
    have hcongr : (fun x ↦ ∫ h in t..1, h * laplacianHalfSpace u x h) =
        fun x ↦ ∫ h in Icc t 1, h * laplacianHalfSpace u x h := by
      ext x
      rw [intervalIntegral.integral_of_le ht1]
      exact setIntegral_congr_set Ioc_ae_eq_Icc
    rw [hcongr, continuous_iff_continuousAt]
    intro x₀
    have hsub : (Metric.closedBall x₀ 1 ×ˢ Icc t 1) ⊆ UpperHalfSpaceRd d := by
      rintro ⟨x, h⟩ ⟨_, hh⟩
      exact (mem_upperHalfSpaceRd).mpr (ht0.trans_le hh.1)
    have hf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.2 * laplacianHalfSpace u p.1 p.2) (Metric.closedBall x₀ 1 ×ˢ Icc t 1) :=
      (continuousOn_snd.mul (continuousOn_laplacianHalfSpace hu)).mono hsub
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).bddAbove_image
      hf_cont.norm
    refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_
      (integrableOn_const isCompact_Icc.measure_ne_top) ?_
    · filter_upwards with x
      have hcont_x : ContinuousOn (fun h : ℝ ↦ h * laplacianHalfSpace u x h) (Icc t 1) := by
        refine continuousOn_id.mul ((continuousOn_laplacianHalfSpace hu).comp
          (continuous_const.prodMk continuous_id).continuousOn ?_)
        intro h hh
        exact (mem_upperHalfSpaceRd).mpr (ht0.trans_le hh.1)
      exact hcont_x.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with h hh
      exact hM (mem_image_of_mem _ (mk_mem_prod hx hh))
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with h hh
      have hcont_h : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          h * laplacianHalfSpace u x h) := by
        refine continuous_const.mul ?_
        rw [continuous_iff_continuousAt]
        intro x
        exact ((continuousOn_laplacianHalfSpace hu).continuousAt
          (hopen.mem_nhds ((mem_upperHalfSpaceRd).mpr (ht0.trans_le hh.1)))).comp
          (continuous_id.prodMk continuous_const).continuousAt
      exact hcont_h.continuousAt
  simp_rw [operatorT_def]
  exact (hcont_u.sub hcont_py).sub hcont_int

private lemma setIntegral_prod_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ z in s ×ˢ t, f z ∂(μ.prod ν) = ∫ y in t, ∫ x in s, f (x, y) ∂μ ∂ν := by
  have hswap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  have hemb : MeasurableEmbedding (Prod.swap : β × α → α × β) :=
    MeasurableEquiv.prodComm.symm.measurableEmbedding
  have hpre : (Prod.swap ⁻¹' (s ×ˢ t) : Set (β × α)) = t ×ˢ s := by
    ext ⟨y, x⟩
    simp [and_comm]
  rw [← hswap.setIntegral_preimage_emb hemb f (s ×ˢ t), hpre]
  have hf' : IntegrableOn (fun z : β × α ↦ f (Prod.swap z)) (t ×ˢ s) (ν.prod μ) :=
    hf.swap
  exact MeasureTheory.setIntegral_prod (fun z : β × α ↦ f (Prod.swap z)) hf'

private lemma continuous_lateralFacePoint {d : ℕ} (j : Fin d) :
    Continuous (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦ lateralFacePoint j q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = j
  · subst hi
    simp only [↓reduceDIte]
    exact continuous_fst
  · simp only [hi, ↓reduceDIte]
    exact (continuous_apply (⟨i, hi⟩ : {k : Fin d // k ≠ j})).comp continuous_snd

private lemma lateralFacePoint_mem_closedCubeRd {d : ℕ} {a : Fin d → ℝ} {l : ℝ} {j : Fin d}
    {r : ℝ} (hr : r ∈ Icc (a j) (a j + l))
    {x' : {i : Fin d // i ≠ j} → ℝ} (hx' : x' ∈ lateralFaceCube a l j) :
    lateralFacePoint j r x' ∈ closedCubeRd a l := by
  rw [mem_closedCubeRd]
  intro i
  rw [lateralFacePoint_def]
  by_cases hi : i = j
  · subst hi
    simpa using hr
  · simpa [hi] using hx' ⟨i, hi⟩

private lemma integral_closedCubeRd_eq_lateralFaceCube {d : ℕ} (a : Fin d → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (j : Fin d) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContinuousOn h (closedCubeRd a l)) :
    ∫ x in closedCubeRd a l, h x =
      ∫ x' in lateralFaceCube a l j, ∫ r in (a j)..(a j + l), h (lateralFacePoint j r x') := by
  let e₀ := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he₀ : MeasurePreserving e₀ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre₀ : closedCubeRd a l = e₀ ⁻¹' (Set.univ.pi fun i ↦ Icc (a i) (a i + l)) := by
    ext x
    rw [mem_closedCubeRd, mem_preimage, Set.mem_pi]
    simp [e₀]
  rw [hpre₀]
  change ∫ x in e₀ ⁻¹' (Set.univ.pi fun i ↦ Icc (a i) (a i + l)),
      h (WithLp.toLp 2 (e₀ x)) = _
  rw [he₀.setIntegral_preimage_emb e₀.measurableEmbedding (fun v ↦ h (WithLp.toLp 2 v)) _]
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i ↦ i = j)
  have he₁ : MeasurePreserving e₁ volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i ↦ i = j)
  let S₁ : Set ({i : Fin d // i = j} → ℝ) :=
    Set.univ.pi fun i ↦ Icc (a i.1) (a i.1 + l)
  let S₂ : Set ({i : Fin d // i ≠ j} → ℝ) := lateralFaceCube a l j
  have hpre₁ : (Set.univ.pi fun i ↦ Icc (a i) (a i + l)) = e₁ ⁻¹' (S₁ ×ˢ S₂) := by
    ext v
    simp only [Set.mem_pi, mem_univ, forall_true_left, mem_preimage, mem_prod, S₁, S₂,
      mem_lateralFaceCube, e₁, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    constructor
    · intro hv
      exact ⟨fun i ↦ hv i.1, fun i ↦ hv i.1⟩
    · rintro ⟨hv1, hv2⟩ i
      by_cases hi : i = j
      · exact hv1 ⟨i, hi⟩
      · exact hv2 ⟨i, hi⟩
  rw [hpre₁]
  rw [show (fun v : Fin d → ℝ ↦ h (WithLp.toLp 2 v)) =
      fun v ↦ h (WithLp.toLp 2 (e₁.symm (e₁ v))) from
    funext fun v ↦ by rw [e₁.symm_apply_apply] ]
  rw [he₁.setIntegral_preimage_emb e₁.measurableEmbedding
    (fun v ↦ h (WithLp.toLp 2 (e₁.symm v))) _]
  let _ : Unique {i : Fin d // i = j} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
  let e₂ := (MeasurableEquiv.funUnique {i : Fin d // i = j} ℝ).prodCongr
    (MeasurableEquiv.refl ({i : Fin d // i ≠ j} → ℝ))
  have he₂ : MeasurePreserving e₂ volume volume :=
    (volume_preserving_funUnique {i : Fin d // i = j} ℝ).prod (MeasurePreserving.id volume)
  have hpre₂ : S₁ ×ˢ S₂ = e₂ ⁻¹' (Icc (a j) (a j + l) ×ˢ S₂) := by
    ext ⟨f, g⟩
    change (f ∈ S₁ ∧ g ∈ S₂) ↔ (f default ∈ Icc (a j) (a j + l) ∧ g ∈ S₂)
    simp only [S₁, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro ⟨hf, hg⟩
      exact ⟨hf default, hg⟩
    · intro ⟨hf, hg⟩
      refine ⟨fun i ↦ ?_, hg⟩
      rw [Unique.eq_default i]
      exact hf
  rw [hpre₂]
  rw [show (fun y : ({i : Fin d // i = j} → ℝ) × ({i : Fin d // i ≠ j} → ℝ) ↦
      h (WithLp.toLp 2 (e₁.symm y))) =
      fun p ↦ h (WithLp.toLp 2 (e₁.symm (e₂.symm (e₂ p)))) from
    funext fun p ↦ by rw [e₂.symm_apply_apply] ]
  rw [he₂.setIntegral_preimage_emb e₂.measurableEmbedding
    (fun q ↦ h (WithLp.toLp 2 (e₁.symm (e₂.symm q)))) _]
  have hcongr_pt : (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
      h (WithLp.toLp 2 (e₁.symm (e₂.symm q)))) =
      fun q ↦ h (lateralFacePoint j q.1 q.2) := by
    ext ⟨r, x'⟩
    congr 2
  rw [hcongr_pt]
  have hint_prod : IntegrableOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
      h (lateralFacePoint j q.1 q.2)) (Icc (a j) (a j + l) ×ˢ S₂) := by
    have hcpct : IsCompact (Icc (a j) (a j + l) ×ˢ S₂) :=
      isCompact_Icc.prod (isCompact_lateralFaceCube a l j)
    refine ContinuousOn.integrableOn_compact hcpct ?_
    exact hh.comp (continuous_lateralFacePoint j).continuousOn fun q hq ↦
      lateralFacePoint_mem_closedCubeRd hq.1 hq.2
  have hint_prod' : IntegrableOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
      h (lateralFacePoint j q.1 q.2)) (Icc (a j) (a j + l) ×ˢ S₂) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hint_prod
  rw [Measure.volume_eq_prod, setIntegral_prod_symm _ hint_prod']
  refine setIntegral_congr_fun (measurableSet_lateralFaceCube a l j) fun x' _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma hasDerivAt_partialX_lateralFacePoint {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d))
    (j : Fin d) (x' : {i : Fin d // i ≠ j} → ℝ) {y : ℝ} (hy : 0 < y) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ partialX u j (lateralFacePoint j s x') y)
      (partialXX u j (lateralFacePoint j r x') y) r := by
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hp : (lateralFacePoint j r x', y) ∈ UpperHalfSpaceRd d :=
    (mem_upperHalfSpaceRd).mpr hy
  have hg_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2)
      (lateralFacePoint j r x', y) := by
    simp_rw [partialX_def]
    exact ((contDiffOn_directionalFDeriv hu (EuclideanSpace.single j 1, 0)).contDiffAt
      (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hline_eq : (fun s : ℝ ↦ (lateralFacePoint j s x', y)) =
      fun s : ℝ ↦ (lateralFacePoint j 0 x', y) +
        s • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) := by
    funext s
    ext1
    · ext i
      simp only [lateralFacePoint_def, Prod.fst_add, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    · simp
  have hline : HasDerivAt (fun s : ℝ ↦ (lateralFacePoint j s x', y))
      (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) r := by
    rw [hline_eq]
    simpa using ((hasDerivAt_id r).smul_const
      (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))).const_add (lateralFacePoint j 0 x', y)
  rw [partialXX]
  exact hg_diff.hasFDerivAt.comp_hasDerivAt r hline

/-- **Lemma 2.2 (`mainlem`, Green's identity `(2.3)`)**: for `u ∈ C²(ℝ^{d+1}_+)`,
`0 < l ≤ 1`, and `0 < s ≤ t ≤ l`, the difference `cubeAvgT u a l t - cubeAvgT u a l s` equals
`l⁻¹ ^ d` times the sum over `j : Fin d` of the lateral face integrals of `y * ∂_{x_j} u`. -/
theorem cubeAvgT_sub_eq_lateral_sum {d : ℕ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (a : Fin d → ℝ)
    {l s t : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hs : 0 < s) (hst : s ≤ t) (htl : t ≤ l) :
    cubeAvgT u a l t - cubeAvgT u a l s =
      l⁻¹ ^ d * ∑ j : Fin d,
        ((∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j + l) x') y) -
          ∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j) x') y) := by
  have ht1 : t ≤ 1 := htl.trans hl1
  have ht0 : 0 < t := hs.trans_le hst
  have hs1 : s ≤ 1 := hst.trans ht1
  have hint_t : IntegrableOn (fun x ↦ operatorT u x t) (closedCubeRd a l) :=
    (continuous_operatorT hu ht0 ht1).continuousOn.integrableOn_compact
      (isCompact_closedCubeRd a l)
  have hint_s : IntegrableOn (fun x ↦ operatorT u x s) (closedCubeRd a l) :=
    (continuous_operatorT hu hs hs1).continuousOn.integrableOn_compact
      (isCompact_closedCubeRd a l)
  rw [cubeAvgT_def, cubeAvgT_def, ← mul_sub, ← integral_sub hint_t hint_s]
  have hcongr_x : ∫ x in closedCubeRd a l, (operatorT u x t - operatorT u x s) =
      ∫ x in closedCubeRd a l, ∑ j : Fin d, ∫ y in s..t, y * partialXX u j x y := by
    refine setIntegral_congr_fun (measurableSet_closedCubeRd a l) fun x _ ↦ ?_
    exact operatorT_sub_eq_sum_integral_partialXX hu x hs hst ht1
  rw [hcongr_x]
  have hint_term : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x ↦ ∫ y in s..t, y * partialXX u j x y) (closedCubeRd a l) := by
    intro j _
    have hsub : (closedCubeRd a l ×ˢ Icc s t) ⊆ UpperHalfSpaceRd d := by
      rintro ⟨x, y⟩ ⟨_, hy⟩
      exact (mem_upperHalfSpaceRd).mpr (hs.trans_le hy.1)
    have hcont_xy : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.2 * partialXX u j p.1 p.2) (closedCubeRd a l ×ˢ Icc s t) :=
      (continuousOn_snd.mul (continuousOn_partialXX hu j)).mono hsub
    have hint_xy : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.2 * partialXX u j p.1 p.2) (closedCubeRd a l ×ˢ Icc s t) :=
      hcont_xy.integrableOn_compact ((isCompact_closedCubeRd a l).prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_xy
    have hint_ioc : IntegrableOn (fun x ↦ ∫ y in Icc s t, y * partialXX u j x y)
        (closedCubeRd a l) := hint_xy.integral_prod_left
    refine hint_ioc.congr_fun (fun x _ ↦ ?_) (measurableSet_closedCubeRd a l)
    rw [intervalIntegral.integral_of_le hst]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  rw [integral_finsetSum Finset.univ hint_term]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (closedCubeRd a l ×ˢ Icc s t) ⊆ UpperHalfSpaceRd d := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    exact (mem_upperHalfSpaceRd).mpr (hs.trans_le hy.1)
  have hcont_xy : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      p.2 * partialXX u j p.1 p.2) (closedCubeRd a l ×ˢ Icc s t) :=
    (continuousOn_snd.mul (continuousOn_partialXX hu j)).mono hsub
  have hint_xy : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      p.2 * partialXX u j p.1 p.2) (closedCubeRd a l ×ˢ Icc s t) :=
    hcont_xy.integrableOn_compact ((isCompact_closedCubeRd a l).prod isCompact_Icc)
  have hint_xy' : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      p.2 * partialXX u j p.1 p.2) (closedCubeRd a l ×ˢ Icc s t) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hint_xy
  have hswap1 : ∫ x in closedCubeRd a l, ∫ y in s..t, y * partialXX u j x y =
      ∫ y in Icc s t, ∫ x in closedCubeRd a l, y * partialXX u j x y := by
    have h1 : (fun x ↦ ∫ y in s..t, y * partialXX u j x y) =
        fun x ↦ ∫ y in Icc s t, y * partialXX u j x y := by
      ext x
      rw [intervalIntegral.integral_of_le hst]
      exact setIntegral_congr_set Ioc_ae_eq_Icc
    rw [h1, ← MeasureTheory.setIntegral_prod _ hint_xy', setIntegral_prod_symm _ hint_xy']
  rw [hswap1]
  have hcongr_y : ∫ y in Icc s t, ∫ x in closedCubeRd a l, y * partialXX u j x y =
      ∫ y in Icc s t,
        ((∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j + l) x') y) -
          ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j) x') y) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy0 : 0 < y := hs.trans_le hy.1
    have hcont_x : ContinuousOn (fun x ↦ y * partialXX u j x y) (closedCubeRd a l) := by
      refine continuousOn_const.mul ((continuousOn_partialXX hu j).comp
        (continuous_id.prodMk continuous_const).continuousOn ?_)
      intro x _
      exact (mem_upperHalfSpaceRd).mpr hy0
    rw [integral_closedCubeRd_eq_lateralFaceCube a hl.le j hcont_x]
    have hftc_x' : ∀ x' ∈ lateralFaceCube a l j,
        ∫ r in (a j)..(a j + l), y * partialXX u j (lateralFacePoint j r x') y =
          y * partialX u j (lateralFacePoint j (a j + l) x') y -
            y * partialX u j (lateralFacePoint j (a j) x') y := by
      intro x' _
      have hderiv : ∀ r ∈ uIcc (a j) (a j + l),
          HasDerivAt (fun q : ℝ ↦ y * partialX u j (lateralFacePoint j q x') y)
            (y * partialXX u j (lateralFacePoint j r x') y) r :=
        fun r _ ↦ (hasDerivAt_partialX_lateralFacePoint hu j x' hy0 r).const_mul y
      have hint_r : IntervalIntegrable
          (fun r ↦ y * partialXX u j (lateralFacePoint j r x') y) volume (a j) (a j + l) := by
        have hcont_r : Continuous (fun r : ℝ ↦
            y * partialXX u j (lateralFacePoint j r x') y) := by
          have hcont_line : Continuous (fun s : ℝ ↦ (lateralFacePoint j s x', y)) :=
            ((continuous_lateralFacePoint j).comp
              (continuous_id.prodMk continuous_const)).prodMk continuous_const
          exact continuous_const.mul ((continuousOn_partialXX hu j).comp_continuous hcont_line
            fun _ ↦ (mem_upperHalfSpaceRd).mpr hy0)
        exact hcont_r.intervalIntegrable _ _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r
    have hcongr_face : ∫ x' in lateralFaceCube a l j,
          ∫ r in (a j)..(a j + l), y * partialXX u j (lateralFacePoint j r x') y =
        ∫ x' in lateralFaceCube a l j,
          (y * partialX u j (lateralFacePoint j (a j + l) x') y -
            y * partialX u j (lateralFacePoint j (a j) x') y) :=
      setIntegral_congr_fun (measurableSet_lateralFaceCube a l j) hftc_x'
    rw [hcongr_face]
    have hcont_face : ∀ c : ℝ, IntegrableOn
        (fun x' ↦ y * partialX u j (lateralFacePoint j c x') y) (lateralFaceCube a l j) := by
      intro c
      refine ContinuousOn.integrableOn_compact (isCompact_lateralFaceCube a l j) ?_
      refine continuousOn_const.mul ?_
      have hcont_px : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2)
          (UpperHalfSpaceRd d) := by
        simp_rw [partialX_def]
        exact (contDiffOn_directionalFDeriv hu (EuclideanSpace.single j 1, 0)).continuousOn
      exact hcont_px.comp
        ((continuous_lateralFacePoint j).comp (continuous_const.prodMk continuous_id) |>.prodMk
          continuous_const).continuousOn
        fun x' _ ↦ (mem_upperHalfSpaceRd).mpr hy0
    exact integral_sub (hcont_face (a j + l)) (hcont_face (a j))
  rw [hcongr_y]
  have hint_face_y : ∀ c : ℝ, IntegrableOn
      (fun y ↦ ∫ x' in lateralFaceCube a l j, y * partialX u j (lateralFacePoint j c x') y)
      (Icc s t) := by
    intro c
    have hmap_y : MapsTo (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
        (lateralFacePoint j c q.2, q.1))
        (Icc s t ×ˢ lateralFaceCube a l j) (UpperHalfSpaceRd d) := fun q hq ↦
      (mem_upperHalfSpaceRd).mpr (hs.trans_le hq.1.1)
    have hcont_px : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2)
        (UpperHalfSpaceRd d) := by
      simp_rw [partialX_def]
      exact (contDiffOn_directionalFDeriv hu (EuclideanSpace.single j 1, 0)).continuousOn
    have hcont_prod : ContinuousOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
        q.1 * partialX u j (lateralFacePoint j c q.2) q.1) (Icc s t ×ˢ lateralFaceCube a l j) :=
      continuousOn_fst.mul (hcont_px.comp
        (((continuous_lateralFacePoint j).comp (continuous_const.prodMk continuous_snd)).prodMk
          continuous_fst).continuousOn hmap_y)
    have hint_prod : IntegrableOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
        q.1 * partialX u j (lateralFacePoint j c q.2) q.1) (Icc s t ×ˢ lateralFaceCube a l j) :=
      hcont_prod.integrableOn_compact
        (isCompact_Icc.prod (isCompact_lateralFaceCube a l j))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
    exact hint_prod.integral_prod_left
  rw [integral_sub (hint_face_y (a j + l)) (hint_face_y (a j))]
  simp_rw [intervalIntegral.integral_of_le hst]
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Equality of Euclidean norms of `halfSpaceEquiv d (dx, 0)` and `dx`. -/
theorem norm_halfSpaceEquiv_fst {d : ℕ} (dx : EuclideanSpace ℝ (Fin d)) :
    ‖halfSpaceEquiv d (dx, (0 : ℝ))‖ = ‖dx‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [halfSpaceEquiv_apply_castSucc, halfSpaceEquiv_apply_last, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

private lemma abs_partialX_le_div_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : InBClass ψ u) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |partialX u j x y| ≤ ψ y / y := by
  obtain ⟨h1, hB_all⟩ := (inBClass_iff ψ u).mp hu
  have hy0 : 0 < y := hy.1
  have hB := hB_all x hy
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hmem : (x, y) ∈ UpperHalfSpaceRd d := (mem_upperHalfSpaceRd).mpr hy0
  have hdiff_u : DifferentiableAt ℝ u (x, y) :=
    (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (liftHalfSpace u)
      ((fderiv ℝ u (x, y)).comp ((halfSpaceEquiv d).symm :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
      (halfSpaceEquiv d (x, y)) := by
    have hdiff_u' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (x, y))) := by
      simpa using hdiff_u
    simpa [liftHalfSpace_def, Function.comp_def] using
      hdiff_u'.hasFDerivAt.comp (halfSpaceEquiv d (x, y)) (halfSpaceEquiv d).symm.hasFDerivAt
  let v : EuclideanSpace ℝ (Fin (d + 1)) := halfSpaceEquiv d (EuclideanSpace.single j 1, 0)
  have hv_norm : ‖v‖ = 1 := by
    rw [show v = halfSpaceEquiv d (EuclideanSpace.single j 1, (0 : ℝ)) from rfl,
      norm_halfSpaceEquiv_fst]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hval : fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y)) v = partialX u j x y := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialX_def]
    simp [v]
  have hle_grad : |partialX u j x y| ≤ gradNormHalfSpace u x y := by
    rw [← hval, ← Real.norm_eq_abs, gradNormHalfSpace_def]
    simpa [hv_norm] using
      (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))).le_opNorm v
  rw [le_div_iff₀ hy0, mul_comm]
  exact (mul_le_mul_of_nonneg_left hle_grad hy0.le).trans hB

private lemma volume_lateralFaceCube {d : ℕ} (a : Fin d → ℝ) {l : ℝ} (hl : 0 ≤ l) (j : Fin d) :
    (volume (lateralFaceCube a l j)).toReal = l ^ (d - 1) := by
  have hpre : lateralFaceCube a l j =
      Set.univ.pi fun i : {i : Fin d // i ≠ j} ↦ Icc (a i.1) (a i.1 + l) := by
    ext x'
    rw [mem_lateralFaceCube, Set.mem_pi]
    simp
  rw [hpre, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hl,
    ENNReal.toReal_ofReal (pow_nonneg hl _)]
  congr 1
  simp

/-- **Lemma 2.2 (`main2`, `(2.4)`)**: vertical oscillation estimate
`|cubeAvgT u a l t - cubeAvgT u a l s| ≤ (2 * d / l) * ∫ y in s..t, ψ y`. -/
theorem abs_cubeAvgT_sub_le {d : ℕ} {ψ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (a : Fin d → ℝ) {l s t : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hs : 0 < s) (hst : s ≤ t) (htl : t ≤ l)
    (hψ_int : IntervalIntegrable ψ volume s t) :
    |cubeAvgT u a l t - cubeAvgT u a l s| ≤ (2 * (d : ℝ) / l) * ∫ y in s..t, ψ y := by
  rw [cubeAvgT_sub_eq_lateral_sum hu2 a hl hl1 hs hst htl]
  have hd_zero_or_pos : d = 0 ∨ 0 < d := Nat.eq_zero_or_pos d
  rcases hd_zero_or_pos with rfl | hd_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, abs_zero, CharP.cast_eq_zero,
      zero_div, zero_mul, le_refl]
  · have hface_bound : ∀ (j : Fin d) (c : ℝ),
        |∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j c x') y| ≤
          l ^ (d - 1) * ∫ y in s..t, ψ y := by
      intro j c
      have hmap_y : MapsTo (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
          (lateralFacePoint j c q.2, q.1))
          (Icc s t ×ˢ lateralFaceCube a l j) (UpperHalfSpaceRd d) := fun q hq ↦
        (mem_upperHalfSpaceRd).mpr (hs.trans_le hq.1.1)
      have hcont_px : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ partialX u j p.1 p.2)
          (UpperHalfSpaceRd d) := by
        simp_rw [partialX_def]
        exact (contDiffOn_directionalFDeriv hu2 (EuclideanSpace.single j 1, 0)).continuousOn
      have hcont_prod : ContinuousOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
          q.1 * partialX u j (lateralFacePoint j c q.2) q.1) (Icc s t ×ˢ lateralFaceCube a l j) :=
        continuousOn_fst.mul (hcont_px.comp
          (((continuous_lateralFacePoint j).comp (continuous_const.prodMk continuous_snd)).prodMk
            continuous_fst).continuousOn hmap_y)
      have hint_prod : IntegrableOn (fun q : ℝ × ({i : Fin d // i ≠ j} → ℝ) ↦
          q.1 * partialX u j (lateralFacePoint j c q.2) q.1) (Icc s t ×ˢ lateralFaceCube a l j) :=
        hcont_prod.integrableOn_compact
          (isCompact_Icc.prod (isCompact_lateralFaceCube a l j))
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
      have hint_y : IntervalIntegrable (fun y ↦ ∫ x' in lateralFaceCube a l j,
          y * partialX u j (lateralFacePoint j c x') y) volume s t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
        exact MeasureTheory.IntegrableOn.mono_set hint_prod.integral_prod_left Ioc_subset_Icc_self
      have hpt_y : ∀ y ∈ Icc s t,
          |∫ x' in lateralFaceCube a l j, y * partialX u j (lateralFacePoint j c x') y| ≤
            l ^ (d - 1) * ψ y := by
        intro y hy
        have hy0 : 0 < y := hs.trans_le hy.1
        have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, hy.2.trans (htl.trans hl1)⟩
        have h1 : |∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j c x') y| ≤
            ∫ x' in lateralFaceCube a l j,
              |y * partialX u j (lateralFacePoint j c x') y| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x' ↦ y * partialX u j (lateralFacePoint j c x') y)
        have hint_x' : IntegrableOn
            (fun x' ↦ |y * partialX u j (lateralFacePoint j c x') y|)
            (lateralFaceCube a l j) := by
          have hcont_line : Continuous (fun x' : {i : Fin d // i ≠ j} → ℝ ↦
              (lateralFacePoint j c x', y)) :=
            ((continuous_lateralFacePoint j).comp
              (continuous_const.prodMk continuous_id)).prodMk continuous_const
          have hint_x'_0 : IntegrableOn (fun x' ↦ y * partialX u j (lateralFacePoint j c x') y)
              (lateralFaceCube a l j) :=
            (continuous_const.mul (hcont_px.comp_continuous hcont_line
              fun _ ↦ (mem_upperHalfSpaceRd).mpr hy0)).continuousOn.integrableOn_compact
              (isCompact_lateralFaceCube a l j)
          have hint_x'_1 : IntegrableOn
              (fun x' ↦ ‖y * partialX u j (lateralFacePoint j c x') y‖)
              (lateralFaceCube a l j) := hint_x'_0.norm
          simpa only [Real.norm_eq_abs] using hint_x'_1
        have h2 : ∫ x' in lateralFaceCube a l j,
            |y * partialX u j (lateralFacePoint j c x') y| ≤
            ∫ _x' in lateralFaceCube a l j, ψ y := by
          refine setIntegral_mono_on hint_x'
            (integrableOn_const (isCompact_lateralFaceCube a l j).measure_ne_top)
            (measurableSet_lateralFaceCube a l j) fun x' _ ↦ ?_
          rw [abs_mul, abs_of_pos hy0]
          have hle := abs_partialX_le_div_of_inBClass huB j (lateralFacePoint j c x') hy_mem
          calc
            y * |partialX u j (lateralFacePoint j c x') y|
                ≤ y * (ψ y / y) := mul_le_mul_of_nonneg_left hle hy0.le
            _ = ψ y := mul_div_cancel₀ _ hy0.ne'
        have h3 : ∫ _x' in lateralFaceCube a l j, ψ y = l ^ (d - 1) * ψ y := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_lateralFaceCube a hl.le j]
        exact h1.trans (h2.trans_eq h3)
      calc
        |∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j c x') y|
            ≤ ∫ y in s..t, |∫ x' in lateralFaceCube a l j,
                y * partialX u j (lateralFacePoint j c x') y| := by
              simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
                (f := fun y ↦ ∫ x' in lateralFaceCube a l j,
                  y * partialX u j (lateralFacePoint j c x') y) (μ := volume) hst
        _ ≤ ∫ y in s..t, l ^ (d - 1) * ψ y := by
              refine intervalIntegral.integral_mono_on hst hint_y.abs (hψ_int.const_mul _) ?_
              intro y hy
              exact hpt_y y hy
        _ = l ^ (d - 1) * ∫ y in s..t, ψ y := intervalIntegral.integral_const_mul _ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_abs : |∑ j : Fin d,
        ((∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j + l) x') y) -
          ∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j) x') y)| ≤
        ∑ _j : Fin d, (2 * l ^ (d - 1) * ∫ y in s..t, ψ y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have h1 := hface_bound j (a j + l)
      have h2 := hface_bound j (a j)
      calc
        |(∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j + l) x') y) -
          ∫ y in s..t, ∫ x' in lateralFaceCube a l j,
            y * partialX u j (lateralFacePoint j (a j) x') y|
            ≤ |∫ y in s..t, ∫ x' in lateralFaceCube a l j,
                y * partialX u j (lateralFacePoint j (a j + l) x') y| +
              |∫ y in s..t, ∫ x' in lateralFaceCube a l j,
                y * partialX u j (lateralFacePoint j (a j) x') y| := abs_sub _ _
        _ ≤ (l ^ (d - 1) * ∫ y in s..t, ψ y) + (l ^ (d - 1) * ∫ y in s..t, ψ y) :=
              add_le_add h1 h2
        _ = 2 * l ^ (d - 1) * ∫ y in s..t, ψ y := by ring
    have hpow : l⁻¹ ^ d * ((d : ℝ) * (2 * l ^ (d - 1))) = 2 * (d : ℝ) / l := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      calc
        l⁻¹ ^ d * ((d : ℝ) * (2 * l ^ (d - 1)))
            = 2 * (d : ℝ) * l⁻¹ * (l⁻¹ ^ (d - 1) * l ^ (d - 1)) := by
              rw [show l⁻¹ ^ d = l⁻¹ ^ (d - 1) * l⁻¹ by rw [← pow_succ, ← hd_eq] ]
              ring
        _ = 2 * (d : ℝ) * l⁻¹ * ((l⁻¹ * l) ^ (d - 1)) := by rw [← mul_pow]
        _ = 2 * (d : ℝ) / l := by
              rw [inv_mul_cancel₀ hl.ne', one_pow, mul_one, div_eq_mul_inv]
    calc
      l⁻¹ ^ d * |∑ j : Fin d, _|
          ≤ l⁻¹ ^ d * ∑ _j : Fin d, (2 * l ^ (d - 1) * ∫ y in s..t, ψ y) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (l⁻¹ ^ d * ((d : ℝ) * (2 * l ^ (d - 1)))) * ∫ y in s..t, ψ y := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ = (2 * (d : ℝ) / l) * ∫ y in s..t, ψ y := by rw [hpow]

end Papers.arxiv_2605_20018
