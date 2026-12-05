module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16802.BoundaryGeometry
public import Papers.arxiv_2605_16802.SegmentSeparation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Benchmark Mean-Convex Domain Examples and Non-Vacuity Witnesses

This module constructs explicit non-degenerate Euclidean domains verifying the joint consistency
and non-vacuity of `HasC2Boundary`, `IsMeanConvex`, `IsConnected`, `¬ Bornology.IsBounded`, and
`¬ IsPreconnected (frontier X)`, as well as sharpness of the hypotheses in `thm:Main` of
`arXiv:2605.16802`:
* `slabDomain n a b`: the unbounded connected slab `{x | a < x 0 ∧ x 0 < b}` in `ℝⁿ` (`n ≥ 2`),
  whose boundary has two parallel hyperplane components (`S_a` and `S_b`) on which
  `meanCurvature = 0`, realizing every hypothesis of `inf_meanCurvature_eq_zero`.
* `ballDomain c r`: the open Euclidean ball `Metric.ball c r` in `ℝⁿ`, verifying exact positive
  mean curvature `meanCurvature (ballDomain c r) x = ((n : ℝ) - 1) / r` on `Metric.sphere c r`
  (`n ≥ 1`, `0 < r`), certifying outward normal orientation and sphere curvature normalization.
* `disconnectedMeanConvexWitness`: the disconnected unbounded `C^2` mean-convex domain
  `Metric.ball 0 1 ∪ slabDomain 3 2 3` in `ℝ³`, whose boundary component `Metric.sphere 0 1` has
  constant mean curvature `2`, showing that connectedness of `X` is essential in `thm:Main`.
* `curvedSlabDomain4`: the genuinely curved, non-flat unbounded connected mean-convex domain
  `{x : ℝ⁴ | 0 < x 0 ∧ x 0 < 1 + (√(1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))⁻¹}` in `ℝ⁴`, whose upper
  boundary component `curvedUpperBoundary4` has strictly positive mean curvature everywhere.

## Main declarations

* `Papers.arxiv_2605_16802.slabDomain`: open Euclidean slab `{x : Euc[n] | a < x 0 ∧ x 0 < b}`.
* `Papers.arxiv_2605_16802.slabDomain_hasC2Boundary`,
  `Papers.arxiv_2605_16802.slabDomain_isMeanConvex`,
  `Papers.arxiv_2605_16802.slabDomain_isConnected`,
  `Papers.arxiv_2605_16802.slabDomain_unbounded`,
  `Papers.arxiv_2605_16802.slabDomain_frontier_not_isPreconnected`,
  `Papers.arxiv_2605_16802.slabDomain_left_component`:
  verification that `slabDomain` (`n ≥ 2`, `a < b`) satisfies every hypothesis of the main theorem.
* `Papers.arxiv_2605_16802.ballDomain_meanCurvature`:
  benchmark calculation `meanCurvature (ballDomain c r) x = ((n : ℝ) - 1) / r` on `sphere c r`.
* `Papers.arxiv_2605_16802.disconnectedMeanConvexWitness_sharpness`:
  disconnected unbounded `C^2` mean-convex domain in `ℝ³` with a boundary component of positive
  infimal mean curvature `2`.
* `Papers.arxiv_2605_16802.curvedSlabDomain4`,
  `Papers.arxiv_2605_16802.curvedUpperBoundary4`,
  `Papers.arxiv_2605_16802.curvedSlabDomain4_meanCurvature_pos`,
  `Papers.arxiv_2605_16802.curvedSlabDomain4_isMeanConvex`:
  genuinely curved unbounded mean-convex domain in `ℝ⁴` with disconnected boundary and strictly
  positive mean curvature on its upper boundary component.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 0 (Euclidean slab and higher-dimensional curved slab examples, outward unit normal
  orientation, and mean-curvature normalization `H = (n - 1)/r` on spheres).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Filter Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Part 1: Euclidean Slab Domain `{x | a < x 0 ∧ x 0 < b}` (`n ≥ 2`) -/

/-- Open Euclidean slab `slabDomain n a b = {x : EuclideanSpace ℝ (Fin n) | a < x 0 ∧ x 0 < b}`
(for `n ≥ 1`). -/
def slabDomain (n : ℕ) [NeZero n] (a b : ℝ) : Set Euc[n] :=
  {x : Euc[n] | a < x 0 ∧ x 0 < b}

/-- Unfolding lemma for `slabDomain`. -/
lemma slabDomain_def (n : ℕ) [NeZero n] (a b : ℝ) :
    slabDomain n a b = {x : Euc[n] | a < x 0 ∧ x 0 < b} := by rfl

/-- Membership characterization for `slabDomain`. -/
@[simp, grind =]
lemma mem_slabDomain_iff {n : ℕ} [NeZero n] {a b : ℝ} {x : Euc[n]} :
    x ∈ slabDomain n a b ↔ a < x 0 ∧ x 0 < b := by rfl

private lemma norm_single_one {n : ℕ} (i : Fin n) : ‖e[i]‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma single_one_zero {n : ℕ} [NeZero n] : (e[(0 : Fin n)] : Euc[n]) 0 = 1 := by
  simp

private lemma inner_single_one_left {n : ℕ} (i : Fin n) (v : Euc[n]) :
    ⟪e[i], v⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma coordProj_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun x : Euc[n] ↦ x i) :=
  (EuclideanSpace.proj i).continuous

private lemma coordProj_hasFDerivAt {n : ℕ} (i : Fin n) (x : Euc[n]) :
    HasFDerivAt (fun y : Euc[n] ↦ y i) (EuclideanSpace.proj i : Euc[n] →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Euc[n] →L[ℝ] ℝ).hasFDerivAt

/-- `slabDomain n a b` is open in `ℝⁿ`. -/
theorem slabDomain_isOpen {n : ℕ} [NeZero n] (a b : ℝ) : IsOpen (slabDomain n a b) :=
  (isOpen_Ioo (a := a) (b := b)).preimage (coordProj_continuous 0)

/-- Frontier of `slabDomain n a b` when `a < b`: the two parallel hyperplanes
`{x | x 0 = a} ∪ {x | x 0 = b}`. -/
theorem frontier_slabDomain {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    frontier (slabDomain n a b) = {x : Euc[n] | x 0 = a} ∪ {x : Euc[n] | x 0 = b} := by
  have hcl : closure (slabDomain n a b) = {x : Euc[n] | a ≤ x 0 ∧ x 0 ≤ b} := by
    apply Subset.antisymm
    · exact closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
        (isClosed_Icc.preimage (coordProj_continuous 0))
    · intro x hx
      refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
      rcases Metric.mem_nhds_iff.mp hV with ⟨δ, hδ, hδV⟩
      let dir : ℝ := if x 0 ≤ (a + b) / 2 then 1 else -1
      let t : ℝ := min ((b - a) / 4) (δ / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
      let y : Euc[n] := x + (dir * t) • e[0]
      have hyV : y ∈ V := hδV (by
        rw [mem_ball, dist_eq_norm]
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
        by_cases hle : x 0 ≤ (a + b) / 2
        · simp only [dir, hle, ↓reduceIte, one_mul, abs_of_pos ht_pos]
          linarith [min_le_right ((b - a) / 4) (δ / 2)]
        · simp only [dir, hle, ↓reduceIte, neg_one_mul, abs_neg, abs_of_pos ht_pos]
          linarith [min_le_right ((b - a) / 4) (δ / 2)])
      have hy0 : y 0 = x 0 + dir * t := by
        simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hy_mem : y ∈ slabDomain n a b := by
        have ht_le : t ≤ (b - a) / 4 := min_le_left _ _
        have hmem_x : a ≤ x 0 ∧ x 0 ≤ b := hx
        rw [mem_slabDomain_iff]
        by_cases hle : x 0 ≤ (a + b) / 2
        · simp only [dir, hle, ↓reduceIte, one_mul] at hy0
          have hxm : x 0 ≤ (a + b) / 2 := hle
          exact ⟨by linarith [hmem_x.1], by linarith⟩
        · simp only [dir, hle, ↓reduceIte, neg_one_mul] at hy0
          have hgt : (a + b) / 2 < x 0 := lt_of_not_ge hle
          exact ⟨by linarith, by linarith [hmem_x.2]⟩
      exact ⟨y, hyV, hy_mem⟩
  rw [frontier, hcl, (slabDomain_isOpen a b).interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_slabDomain_iff, mem_union]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hnot⟩
    by_cases h1 : x 0 = a
    · exact Or.inl h1
    · by_cases h2 : x 0 = b
      · exact Or.inr h2
      · exact absurd ⟨lt_of_le_of_ne hax (Ne.symm h1), lt_of_le_of_ne hxb h2⟩ hnot
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hab.le⟩, fun h ↦ h.1.ne' rfl⟩
    · exact ⟨⟨hab.le, le_rfl⟩, fun h ↦ h.2.ne rfl⟩

private lemma slab_left_defining {n : ℕ} [NeZero n] {a b : ℝ} {x : Euc[n]}
    (hx : x 0 < (a + b) / 2) :
    IsLocalC2Defining (slabDomain n a b) {y : Euc[n] | y 0 < (a + b) / 2} (fun y ↦ a - y 0) x := by
  let U : Set Euc[n] := {y | y 0 < (a + b) / 2}
  let φ : Euc[n] → ℝ := fun y ↦ a - y 0
  have hU : IsOpen U := isOpen_Iio.preimage (coordProj_continuous 0)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff).of_le le_top
  have hgrad : ∀ y, gradient φ y = -e[0] := fun y ↦ by
    have hfd : HasFDerivAt φ (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ)) y :=
      ((hasFDerivAt_const a y).sub (coordProj_hasFDerivAt 0 y)).congr_fderiv (by ext w; simp)
    have heq : (InnerProductSpace.toDual ℝ Euc[n]).symm (-EuclideanSpace.proj 0) = -e[0] := by
      rw [map_neg]; congr 1
      apply (InnerProductSpace.toDual ℝ Euc[n]).injective; ext v
      simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      exact (inner_single_one_left 0 v).symm
    rw [hfd.hasGradientAt.gradient, heq]
  have hne0 : (-e[0] : Euc[n]) ≠ 0 := by
    intro h0
    have h1 := norm_single_one (0 : Fin n)
    rw [neg_eq_zero.mp h0, norm_zero] at h1
    norm_num at h1
  refine isLocalC2Defining_of_lt (slabDomain_isOpen a b) hU hx hφ_cd.contDiffOn
    (fun y hyU ↦ ?_) (fun y _ _ ↦ by rw [hgrad y]; exact hne0) (by rw [hgrad x]; exact hne0)
  have hyU' : y 0 < (a + b) / 2 := hyU
  rw [mem_slabDomain_iff]
  change (a < y 0 ∧ y 0 < b) ↔ a - y 0 < 0
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma slab_right_defining {n : ℕ} [NeZero n] {a b : ℝ} {x : Euc[n]}
    (hx : (a + b) / 2 < x 0) :
    IsLocalC2Defining (slabDomain n a b) {y : Euc[n] | (a + b) / 2 < y 0} (fun y ↦ y 0 - b) x := by
  let U : Set Euc[n] := {y | (a + b) / 2 < y 0}
  let φ : Euc[n] → ℝ := fun y ↦ y 0 - b
  have hU : IsOpen U := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.sub contDiff_const).of_le le_top
  have hgrad : ∀ y, gradient φ y = e[0] := fun y ↦ by
    have hfd : HasFDerivAt φ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ) y :=
      ((coordProj_hasFDerivAt 0 y).sub (hasFDerivAt_const b y)).congr_fderiv (by ext w; simp)
    have heq : (InnerProductSpace.toDual ℝ Euc[n]).symm (EuclideanSpace.proj 0) = e[0] := by
      apply (InnerProductSpace.toDual ℝ Euc[n]).injective; ext v
      simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      exact (inner_single_one_left 0 v).symm
    rw [hfd.hasGradientAt.gradient, heq]
  have hne0 : (e[0] : Euc[n]) ≠ 0 := by
    intro h0
    have h1 := norm_single_one (0 : Fin n)
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine isLocalC2Defining_of_lt (slabDomain_isOpen a b) hU hx hφ_cd.contDiffOn
    (fun y hyU ↦ ?_) (fun y _ _ ↦ by rw [hgrad y]; exact hne0) (by rw [hgrad x]; exact hne0)
  have hyU' : (a + b) / 2 < y 0 := hyU
  rw [mem_slabDomain_iff]
  change (a < y 0 ∧ y 0 < b) ↔ y 0 - b < 0
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- `slabDomain n a b` has `C^2` smooth boundary for `a < b`. -/
theorem slabDomain_hasC2Boundary {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    HasC2Boundary (slabDomain n a b) := by
  rw [hasC2Boundary_iff]
  refine ⟨slabDomain_isOpen a b, fun x hx ↦ ?_⟩
  rw [frontier_slabDomain hab] at hx
  rcases hx with hxa | hxb
  · have hxa' : x 0 = a := hxa
    exact ⟨_, _, slab_left_defining (by linarith)⟩
  · have hxb' : x 0 = b := hxb
    exact ⟨_, _, slab_right_defining (by linarith)⟩

/-- Exact mean curvature of `slabDomain n a b`: `meanCurvature (slabDomain n a b) x = 0`
everywhere on `ℝⁿ`. -/
theorem slabDomain_meanCurvature_eq_zero {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) (x : Euc[n]) :
    meanCurvature (slabDomain n a b) x = 0 := by
  by_cases hx : x ∈ frontier (slabDomain n a b)
  · have hx' := hx
    rw [frontier_slabDomain hab] at hx'
    rcases hx' with hxa | hxb
    · have hxa' : x 0 = a := hxa
      have hdef := slab_left_defining (n := n) (a := a) (b := b) (x := x) (by linarith)
      let b0 := stdOrthonormalBasis ℝ (tangentSpace (slabDomain n a b) x)
      rw [meanCurvature_eq_sum_orthonormalBasis hx b0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [secondFundForm_eq_hessian_defining hx hdef (b0 i).2 (b0 i).2]
      have hfd2 : fderiv ℝ (fderiv ℝ (fun y : Euc[n] ↦ a - y 0)) x = 0 := by
        have hfd1 : fderiv ℝ (fun y : Euc[n] ↦ a - y 0) =
            fun _ ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ) := by
          ext y v
          have h : HasFDerivAt (fun z : Euc[n] ↦ a - z 0)
              (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ)) y := by
            have hsub := (hasFDerivAt_const a y).sub (coordProj_hasFDerivAt 0 y)
            refine hsub.congr_fderiv ?_
            ext w; simp
          rw [h.fderiv]
        rw [hfd1]
        exact (hasFDerivAt_const _ x).fderiv
      simp [hfd2]
    · have hxb' : x 0 = b := hxb
      have hdef := slab_right_defining (n := n) (a := a) (b := b) (x := x) (by linarith)
      let b0 := stdOrthonormalBasis ℝ (tangentSpace (slabDomain n a b) x)
      rw [meanCurvature_eq_sum_orthonormalBasis hx b0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [secondFundForm_eq_hessian_defining hx hdef (b0 i).2 (b0 i).2]
      have hfd2 : fderiv ℝ (fderiv ℝ (fun y : Euc[n] ↦ y 0 - b)) x = 0 := by
        have hfd1 : fderiv ℝ (fun y : Euc[n] ↦ y 0 - b) =
            fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ) := by
          ext y v
          have h : HasFDerivAt (fun z : Euc[n] ↦ z 0 - b)
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : Euc[n] →L[ℝ] ℝ) y := by
            have hsub := (coordProj_hasFDerivAt 0 y).sub (hasFDerivAt_const b y)
            refine hsub.congr_fderiv ?_
            ext w; simp
          rw [h.fderiv]
        rw [hfd1]
        exact (hasFDerivAt_const _ x).fderiv
      simp [hfd2]
  · exact meanCurvature_of_notMem_frontier hx

/-- `slabDomain n a b` is mean convex (`IsMeanConvex`) whenever `a < b`. -/
theorem slabDomain_isMeanConvex {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    IsMeanConvex (slabDomain n a b) := by
  rw [isMeanConvex_iff]
  intro x _
  rw [slabDomain_meanCurvature_eq_zero hab x]

/-- `slabDomain n a b` is connected (in fact convex) for `a < b`. -/
theorem slabDomain_isConnected {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    IsConnected (slabDomain n a b) := by
  have hconv : Convex ℝ (slabDomain n a b) := by
    intro x hx y hy c d hc hd hcd
    rw [mem_slabDomain_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx1 : a < x 0 := hx.1
    have hx2 : x 0 < b := hx.2
    have hy1 : a < y 0 := hy.1
    have hy2 : y 0 < b := hy.2
    have h1 : a < c * x 0 + d * y 0 := by
      have ha : c * a + d * a = a := by calc c * a + d * a = (c + d) * a := by ring
        _ = a := by rw [hcd, one_mul]
      have hca : c * a ≤ c * x 0 := mul_le_mul_of_nonneg_left hx1.le hc
      have hda : d * a ≤ d * y 0 := mul_le_mul_of_nonneg_left hy1.le hd
      have hlt : c * a + d * a < c * x 0 + d * y 0 := by
        by_cases hc0 : c = 0
        · have hd1 : d = 1 := by linarith
          subst hc0; subst hd1; linarith
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          linarith [mul_lt_mul_of_pos_left hx1 hcpos]
      linarith
    have h2 : c * x 0 + d * y 0 < b := by
      have hb : c * b + d * b = b := by calc c * b + d * b = (c + d) * b := by ring
        _ = b := by rw [hcd, one_mul]
      have hcb : c * x 0 ≤ c * b := mul_le_mul_of_nonneg_left hx2.le hc
      have hdb : d * y 0 ≤ d * b := mul_le_mul_of_nonneg_left hy2.le hd
      have hlt : c * x 0 + d * y 0 < c * b + d * b := by
        by_cases hc0 : c = 0
        · have hd1 : d = 1 := by linarith
          subst hc0; subst hd1; linarith
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          linarith [mul_lt_mul_of_pos_left hx2 hcpos]
      linarith
    exact ⟨h1, h2⟩
  refine hconv.isConnected ⟨((a + b) / 2) • e[0], ?_⟩
  rw [mem_slabDomain_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, single_one_zero, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- `slabDomain n a b` is unbounded when `2 ≤ n` and `a < b`. -/
theorem slabDomain_unbounded {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a b : ℝ} (hab : a < b) :
    ¬ Bornology.IsBounded (slabDomain n a b) := by
  intro hbd
  rcases hbd.subset_closedBall 0 with ⟨R, hR⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : (i1 : Fin n) ≠ 0 := by simp [Fin.ext_iff, i1]
  let x : Euc[n] := ((a + b) / 2) • e[0] + (|R| + 1) • e[i1]
  have hx_mem : x ∈ slabDomain n a b := by
    rw [mem_slabDomain_iff]
    have hx0 : x 0 = (a + b) / 2 := by
      simp [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi10.symm]
    rw [hx0]
    exact ⟨by linarith, by linarith⟩
  have hx_ball := hR hx_mem
  rw [mem_closedBall, dist_zero_right] at hx_ball
  have hnorm : |R| + 1 ≤ ‖x‖ := by
    have hcoord : |x i1| ≤ ‖x‖ := PiLp.norm_apply_le x i1
    have hxi1 : x i1 = |R| + 1 := by
      simp [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi10]
    rw [hxi1, abs_of_pos (by positivity)] at hcoord
    exact hcoord
  linarith [le_abs_self R]

/-- The boundary `frontier (slabDomain n a b)` is disconnected for `a < b`. -/
theorem slabDomain_frontier_not_isPreconnected {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    ¬ IsPreconnected (frontier (slabDomain n a b)) := by
  intro hpc
  let U : Set Euc[n] := {x | x 0 < (a + b) / 2}
  let V : Set Euc[n] := {x | (a + b) / 2 < x 0}
  have hU : IsOpen U := isOpen_Iio.preimage (coordProj_continuous 0)
  have hV : IsOpen V := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hsub : frontier (slabDomain n a b) ⊆ U ∪ V := fun x hx ↦ by
    rw [frontier_slabDomain hab] at hx
    rcases hx with hxa | hxb
    · have hxa' : x 0 = a := hxa
      exact Or.inl (show x 0 < (a + b) / 2 by linarith)
    · have hxb' : x 0 = b := hxb
      exact Or.inr (show (a + b) / 2 < x 0 by linarith)
  have hneU : (frontier (slabDomain n a b) ∩ U).Nonempty :=
    ⟨a • e[0], by rw [frontier_slabDomain hab]; exact Or.inl (by simp),
      show (a • e[0]) 0 < (a + b) / 2 by simp; linarith⟩
  have hneV : (frontier (slabDomain n a b) ∩ V).Nonempty :=
    ⟨b • e[0], by rw [frontier_slabDomain hab]; exact Or.inr (by simp),
      show (a + b) / 2 < (b • e[0]) 0 by simp; linarith⟩
  rcases hpc U V hU hV hsub hneU hneV with ⟨x, _, hxU, hxV⟩
  have hx1 : x 0 < (a + b) / 2 := hxU
  have hx2 : (a + b) / 2 < x 0 := hxV
  linarith

/-- For `n ≥ 1` and `a < b`, the hyperplane `S_a = {x : Euc[n] | x 0 = a}` is a connected
boundary component of `slabDomain n a b`. -/
theorem slabDomain_left_component {n : ℕ} [NeZero n] {a b : ℝ} (hab : a < b) :
    IsBoundaryComponent (slabDomain n a b) {x : Euc[n] | x 0 = a} := by
  rw [isBoundaryComponent_iff]
  have hfr : a • e[(0 : Fin n)] ∈ frontier (slabDomain n a b) := by
    rw [frontier_slabDomain hab]; exact Or.inl (by simp)
  refine ⟨a • e[0], hfr, ?_⟩
  have hconv : Convex ℝ {x : Euc[n] | x 0 = a} := by
    intro x hx y hy c d _ _ hcd
    have hx' : x 0 = a := hx
    have hy' : y 0 = a := hy
    change (c • x + d • y) 0 = a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx', hy']
    calc c * a + d * a = (c + d) * a := by ring
      _ = a := by rw [hcd, one_mul]
  have hconn : IsConnected {x : Euc[n] | x 0 = a} :=
    hconv.isConnected ⟨a • e[0], by simp⟩
  have hsub_fr : {x : Euc[n] | x 0 = a} ⊆ frontier (slabDomain n a b) := fun x hx ↦ by
    rw [frontier_slabDomain hab]; exact Or.inl hx
  apply Subset.antisymm
  · exact hconn.isPreconnected.subset_connectedComponentIn (by simp) hsub_fr
  · let U : Set Euc[n] := {z | z 0 < (a + b) / 2}
    let V : Set Euc[n] := {z | (a + b) / 2 < z 0}
    have hU : IsOpen U := isOpen_Iio.preimage (coordProj_continuous 0)
    have hV : IsOpen V := isOpen_Ioi.preimage (coordProj_continuous 0)
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]; intro z hzU hzV
      have hz1 : z 0 < (a + b) / 2 := hzU
      have hz2 : (a + b) / 2 < z 0 := hzV
      linarith
    have hsub_UV : connectedComponentIn (frontier (slabDomain n a b)) (a • e[0]) ⊆ U ∪ V :=
      fun z hz ↦ by
        have hzfr := connectedComponentIn_subset (frontier (slabDomain n a b)) _ hz
        rw [frontier_slabDomain hab] at hzfr
        rcases hzfr with hza | hzb
        · have hza' : z 0 = a := hza
          exact Or.inl (show z 0 < (a + b) / 2 by linarith)
        · have hzb' : z 0 = b := hzb
          exact Or.inr (show (a + b) / 2 < z 0 by linarith)
    have hneU : (connectedComponentIn (frontier (slabDomain n a b)) (a • e[0]) ∩ U).Nonempty :=
      ⟨a • e[0], mem_connectedComponentIn hfr,
        show (a • e[0]) 0 < (a + b) / 2 by simp; linarith⟩
    have hTU : connectedComponentIn (frontier (slabDomain n a b)) (a • e[0]) ⊆ U :=
      (isConnected_connectedComponentIn_iff.mpr hfr).isPreconnected.subset_left_of_subset_union
        hU hV hdisj hsub_UV hneU
    intro y hy
    have hyfr := connectedComponentIn_subset (frontier (slabDomain n a b)) _ hy
    rw [frontier_slabDomain hab] at hyfr
    rcases hyfr with hya | hyb
    · exact hya
    · have hyb' : y 0 = b := hyb
      have hyU : y 0 < (a + b) / 2 := hTU hy
      linarith

/-! ### Part 2: Euclidean Ball Curvature Benchmark `H = (n - 1) / r` -/

/-- Open Euclidean ball `ballDomain c r = Metric.ball c r`. -/
noncomputable def ballDomain {n : ℕ} (c : Euc[n]) (r : ℝ) : Set Euc[n] :=
  Metric.ball c r

/-- Unfolding lemma for `ballDomain`. -/
lemma ballDomain_def {n : ℕ} (c : Euc[n]) (r : ℝ) :
    ballDomain c r = Metric.ball c r := by rfl

/-- Membership characterization for `ballDomain`. -/
@[simp, grind =]
lemma mem_ballDomain_iff {n : ℕ} {c : Euc[n]} {r : ℝ} {x : Euc[n]} :
    x ∈ ballDomain c r ↔ dist x c < r := by
  exact Metric.mem_ball

/-- Frontier of `ballDomain c r` in `ℝⁿ` (`r > 0`) is `Metric.sphere c r`. -/
theorem frontier_ballDomain {n : ℕ} (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    frontier (ballDomain c r) = Metric.sphere c r :=
  frontier_ball c hr.ne'

private lemma gradient_norm_sub_sq_sub {n : ℕ} (c : Euc[n]) (r : ℝ) (x : Euc[n]) :
    gradient (fun y : Euc[n] ↦ ‖y - c‖ ^ 2 - r ^ 2) x = (2 : ℝ) • (x - c) := by
  have hfd : HasFDerivAt (fun y : Euc[n] ↦ ‖y - c‖ ^ 2 - r ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq.sub_const (r ^ 2)
    refine h1.congr_fderiv ?_
    ext v; simp [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
  have heq : (InnerProductSpace.toDual ℝ Euc[n]).symm ((2 : ℝ) • innerSL ℝ (x - c)) =
      (2 : ℝ) • (x - c) := by
    apply (InnerProductSpace.toDual ℝ Euc[n]).injective; ext v
    simp only [LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, innerSL_apply_apply]
  rw [hfd.hasGradientAt.gradient, heq]

private lemma ball_defining {n : ℕ} (c : Euc[n]) {r : ℝ} (hr : 0 < r) {x : Euc[n]}
    (hx : x ≠ c) :
    IsLocalC2Defining (ballDomain c r) {y : Euc[n] | y ≠ c} (fun y ↦ ‖y - c‖ ^ 2 - r ^ 2) x := by
  let U : Set Euc[n] := {y | y ≠ c}
  let φ : Euc[n] → ℝ := fun y ↦ ‖y - c‖ ^ 2 - r ^ 2
  have hU : IsOpen U := isOpen_compl_singleton
  have hφ_cd : ContDiff ℝ 2 φ :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).of_le le_top
  refine isLocalC2Defining_of_lt Metric.isOpen_ball hU hx hφ_cd.contDiffOn
    (fun y _ ↦ ?_)
    (fun y hyU _ ↦ by
      rw [gradient_norm_sub_sq_sub c r y]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hyU))
    (by
      rw [gradient_norm_sub_sq_sub c r x]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))
  rw [mem_ballDomain_iff, dist_eq_norm]
  change ‖y - c‖ < r ↔ ‖y - c‖ ^ 2 - r ^ 2 < 0
  have hnn : 0 ≤ ‖y - c‖ := norm_nonneg _
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- `ballDomain c r` has `C^2` smooth boundary for `0 < r`. -/
theorem ballDomain_hasC2Boundary {n : ℕ} (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    HasC2Boundary (ballDomain c r) := by
  rw [hasC2Boundary_iff]
  refine ⟨Metric.isOpen_ball, fun x hx ↦ ?_⟩
  have hx_fr : x ∈ Metric.sphere c r := frontier_ball_subset_sphere hx
  have hx_ne : x ≠ c := by
    intro h; subst h; rw [mem_sphere, dist_self] at hx_fr; linarith
  exact ⟨_, _, ball_defining c hr hx_ne⟩

/-- Exact outward unit normal of `ballDomain c r` at `x ∈ frontier (ballDomain c r)`:
`outwardUnitNormal (ballDomain c r) x = r⁻¹ • (x - c)`. -/
theorem ballDomain_outwardUnitNormal {n : ℕ} (c : Euc[n]) {r : ℝ} (hr : 0 < r)
    {x : Euc[n]} (hx : x ∈ frontier (ballDomain c r)) :
    outwardUnitNormal (ballDomain c r) x = r⁻¹ • (x - c) := by
  have hx_fr : x ∈ Metric.sphere c r := frontier_ball_subset_sphere hx
  have hnorm : ‖x - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_fr
  have hx_ne : x ≠ c := by intro h; subst h; simp at hnorm; linarith
  have hdef := ball_defining c hr hx_ne
  rw [outwardUnitNormal_eq_unitGrad hx hdef, gradient_norm_sub_sq_sub c r x, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hnorm, smul_smul]
  congr 1
  field_simp [hr.ne']

/-- Exact mean curvature benchmark on `ballDomain c r`: for any `n ≥ 1`, `r > 0`, and
`x ∈ frontier (ballDomain c r)`, `meanCurvature (ballDomain c r) x = ((n : ℝ) - 1) / r`. -/
theorem ballDomain_meanCurvature {n : ℕ} (hn : 1 ≤ n) (c : Euc[n]) {r : ℝ} (hr : 0 < r)
    {x : Euc[n]} (hx : x ∈ frontier (ballDomain c r)) :
    meanCurvature (ballDomain c r) x = ((n : ℝ) - 1) / r := by
  have hx_fr : x ∈ Metric.sphere c r := frontier_ball_subset_sphere hx
  have hnorm : ‖x - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_fr
  have hx_ne : x ≠ c := by intro h; subst h; simp at hnorm; linarith
  have hdef := ball_defining c hr hx_ne
  have hfd2 : ∀ u v : Euc[n],
      fderiv ℝ (fderiv ℝ (fun y : Euc[n] ↦ ‖y - c‖ ^ 2 - r ^ 2)) x u v = 2 * ⟪u, v⟫_ℝ :=
    fun u v ↦ by
      have hfd_eq : fderiv ℝ (fun y : Euc[n] ↦ ‖y - c‖ ^ 2 - r ^ 2) =
          fun y ↦ (2 : ℝ) • innerSL ℝ (y - c) := funext fun y ↦ by
        have h1 : HasFDerivAt (fun z : Euc[n] ↦ ‖z - c‖ ^ 2 - r ^ 2)
            ((2 : ℝ) • innerSL ℝ (y - c)) y := by
          have h0 := ((hasFDerivAt_id y).sub_const c).norm_sq.sub_const (r ^ 2)
          refine h0.congr_fderiv ?_
          ext w; simp [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
        exact h1.fderiv
      have hfd_d : HasFDerivAt (fun y ↦ (2 : ℝ) • innerSL ℝ (y - c))
          ((2 : ℝ) • (innerSL ℝ).comp (ContinuousLinearMap.id ℝ Euc[n])) x := by
        have hsub : HasFDerivAt (fun y : Euc[n] ↦ y - c) (ContinuousLinearMap.id ℝ Euc[n]) x :=
          (hasFDerivAt_id x).sub_const c
        exact ((innerSL ℝ (E := Euc[n])).hasFDerivAt.comp x hsub).const_smul (2 : ℝ)
      rw [hfd_eq, hfd_d.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply]
  have hX : HasC2Boundary (ballDomain c r) := ballDomain_hasC2Boundary c hr
  let b := stdOrthonormalBasis ℝ (tangentSpace (ballDomain c r) x)
  rw [meanCurvature_eq_sum_orthonormalBasis hx b]
  have hterm : ∀ i : Fin (Module.finrank ℝ (tangentSpace (ballDomain c r) x)),
      secondFundForm (ballDomain c r) x (b i) (b i) = r⁻¹ := fun i ↦ by
    rw [secondFundForm_eq_hessian_defining hx hdef (b i).2 (b i).2,
      gradient_norm_sub_sq_sub c r x, hfd2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hnorm, real_inner_self_eq_norm_sq,
      show ‖(b i : Euc[n])‖ = 1 from b.orthonormal.1 i, one_pow, mul_one]
    field_simp [hr.ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_tangentSpace hX hx hn, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

/-! ### Part 3: Sharpness Witness for Connectedness (`¬ IsConnected X`) -/

/-- Disconnected unbounded `C^2` mean-convex domain `ballDomain 0 1 ∪ slabDomain 3 2 3` in `ℝ³`,
whose boundary component `Metric.sphere 0 1` has constant mean curvature `2 > 0`. -/
noncomputable def disconnectedMeanConvexWitness : Set Euc[3] :=
  ballDomain 0 1 ∪ slabDomain 3 2 3

/-- Unfolding lemma for `disconnectedMeanConvexWitness`. -/
lemma disconnectedMeanConvexWitness_def :
    disconnectedMeanConvexWitness = ballDomain 0 1 ∪ slabDomain 3 2 3 := by rfl

/-- Membership characterization for `disconnectedMeanConvexWitness`. -/
@[simp, grind =]
lemma mem_disconnectedMeanConvexWitness_iff {x : Euc[3]} :
    x ∈ disconnectedMeanConvexWitness ↔ x ∈ Metric.ball 0 1 ∨ (2 < x 0 ∧ x 0 < 3) := by rfl

private lemma frontier_union_of_separated_open {E : Type*} [TopologicalSpace E]
    {X₁ X₂ W₁ W₂ : Set E} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hdisj : Disjoint W₁ W₂)
    (h1 : closure X₁ ⊆ W₁) (h2 : closure X₂ ⊆ W₂) :
    frontier (X₁ ∪ X₂) = frontier X₁ ∪ frontier X₂ := by
  have hcl : closure (X₁ ∪ X₂) = closure X₁ ∪ closure X₂ := closure_union
  have hint : interior (X₁ ∪ X₂) = interior X₁ ∪ interior X₂ := by
    apply Subset.antisymm
    · intro x hx
      have hxcl : x ∈ closure X₁ ∨ x ∈ closure X₂ := by
        rw [← mem_union, ← hcl]; exact interior_subset_closure hx
      rcases hxcl with hx1 | hx2
      · refine Or.inl (mem_interior.mpr ⟨interior (X₁ ∪ X₂) ∩ W₁, fun y hy ↦ ?_,
          isOpen_interior.inter hW₁, ⟨hx, h1 hx1⟩⟩)
        rcases interior_subset hy.1 with hy1 | hy2
        · exact hy1
        · exact absurd (h2 (subset_closure hy2)) (Disjoint.notMem_of_mem_left hdisj hy.2)
      · refine Or.inr (mem_interior.mpr ⟨interior (X₁ ∪ X₂) ∩ W₂, fun y hy ↦ ?_,
          isOpen_interior.inter hW₂, ⟨hx, h2 hx2⟩⟩)
        rcases interior_subset hy.1 with hy1 | hy2
        · exact absurd (h1 (subset_closure hy1)) (Disjoint.notMem_of_mem_right hdisj hy.2)
        · exact hy2
    · rintro x (hx | hx)
      · exact interior_mono subset_union_left hx
      · exact interior_mono subset_union_right hx
  ext x
  simp only [frontier, hcl, hint, Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨(hx1 | hx2), hnot⟩
    · exact Or.inl ⟨hx1, fun hi ↦ hnot (Or.inl hi)⟩
    · exact Or.inr ⟨hx2, fun hi ↦ hnot (Or.inr hi)⟩
  · rintro (⟨hx1, hni1⟩ | ⟨hx2, hni2⟩)
    · refine ⟨Or.inl hx1, fun hi ↦ ?_⟩
      rcases hi with hi1 | hi2
      · exact hni1 hi1
      · exact absurd (h2 (interior_subset_closure hi2)) (Disjoint.notMem_of_mem_left hdisj (h1 hx1))
    · refine ⟨Or.inr hx2, fun hi ↦ ?_⟩
      rcases hi with hi1 | hi2
      · exact absurd (h1 (interior_subset_closure hi1))
          (Disjoint.notMem_of_mem_right hdisj (h2 hx2))
      · exact hni2 hi2

private lemma isLocalC2Defining_congr_open {n : ℕ} {X₁ X₂ W U : Set Euc[n]} {φ : Euc[n] → ℝ}
    {x : Euc[n]} (hW : IsOpen W) (hxW : x ∈ W)
    (hXeq : ∀ y ∈ W, y ∈ X₁ ↔ y ∈ X₂) (hfreq : ∀ y ∈ W, y ∈ frontier X₁ ↔ y ∈ frontier X₂)
    (hdef : IsLocalC2Defining X₁ U φ x) :
    IsLocalC2Defining X₂ (U ∩ W) φ x := by
  rw [isLocalC2Defining_iff] at hdef ⊢
  rcases hdef with ⟨hU, hxU, hφcd, hφX, hφfr, hgx⟩
  refine ⟨hU.inter hW, ⟨hxU, hxW⟩, hφcd.mono inter_subset_left,
    fun y hy ↦ (hXeq y hy.2).symm.trans (hφX y hy.1),
    fun y hy ↦ (hfreq y hy.2).symm.trans (hφfr y hy.1), hgx⟩

private lemma secondFundForm_congr_open {n : ℕ} {X₁ X₂ W : Set Euc[n]} {x u v : Euc[n]}
    (hx₁ : x ∈ frontier X₁) (hx₂ : x ∈ frontier X₂)
    (hW : IsOpen W) (hxW : x ∈ W)
    (hXeq : ∀ y ∈ W, y ∈ X₁ ↔ y ∈ X₂) (hfreq : ∀ y ∈ W, y ∈ frontier X₁ ↔ y ∈ frontier X₂)
    (hex₁ : ∃ U φ, IsLocalC2Defining X₁ U φ x) (hu : u ∈ tangentSpace X₁ x)
    (hv : v ∈ tangentSpace X₁ x) :
    secondFundForm X₂ x u v = secondFundForm X₁ x u v ∧
      outwardUnitNormal X₂ x = outwardUnitNormal X₁ x := by
  rcases hex₁ with ⟨U, φ, hdef₁⟩
  have hdef₂ := isLocalC2Defining_congr_open hW hxW hXeq hfreq hdef₁
  have hν : outwardUnitNormal X₂ x = outwardUnitNormal X₁ x := by
    rw [outwardUnitNormal_eq_unitGrad hx₂ hdef₂, outwardUnitNormal_eq_unitGrad hx₁ hdef₁]
  have hu₂ : u ∈ tangentSpace X₂ x := by
    rwa [mem_tangentSpace_iff, hν, ← mem_tangentSpace_iff]
  have hv₂ : v ∈ tangentSpace X₂ x := by
    rwa [mem_tangentSpace_iff, hν, ← mem_tangentSpace_iff]
  rw [secondFundForm_eq_hessian_defining hx₂ hdef₂ hu₂ hv₂,
    secondFundForm_eq_hessian_defining hx₁ hdef₁ hu hv]
  exact ⟨rfl, hν⟩

private lemma meanCurvature_congr_open {n : ℕ} {X₁ X₂ W : Set Euc[n]} {x : Euc[n]}
    (hx₁ : x ∈ frontier X₁) (hx₂ : x ∈ frontier X₂)
    (hW : IsOpen W) (hxW : x ∈ W)
    (hXeq : ∀ y ∈ W, y ∈ X₁ ↔ y ∈ X₂) (hfreq : ∀ y ∈ W, y ∈ frontier X₁ ↔ y ∈ frontier X₂)
    (hex₁ : ∃ U φ, IsLocalC2Defining X₁ U φ x) :
    meanCurvature X₂ x = meanCurvature X₁ x := by
  rcases hex₁ with ⟨U, φ, hdef₁⟩
  have hdef₂ := isLocalC2Defining_congr_open hW hxW hXeq hfreq hdef₁
  have hν : outwardUnitNormal X₂ x = outwardUnitNormal X₁ x := by
    rw [outwardUnitNormal_eq_unitGrad hx₂ hdef₂, outwardUnitNormal_eq_unitGrad hx₁ hdef₁]
  have hT : tangentSpace X₂ x = tangentSpace X₁ x := by
    ext v; simp [mem_tangentSpace_iff, hν]
  let b₁ := stdOrthonormalBasis ℝ (tangentSpace X₁ x)
  let b₂ : OrthonormalBasis (Fin (Module.finrank ℝ (tangentSpace X₁ x))) ℝ (tangentSpace X₂ x) :=
    b₁.map (LinearIsometryEquiv.ofEq _ _ hT.symm)
  rw [meanCurvature_eq_sum_orthonormalBasis hx₂ b₂, meanCurvature_eq_sum_orthonormalBasis hx₁ b₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb₂ : (b₂ i : Euc[n]) = (b₁ i : Euc[n]) := rfl
  rw [hb₂]
  exact (secondFundForm_congr_open hx₁ hx₂ hW hxW hXeq hfreq ⟨U, φ, hdef₁⟩
    (b₁ i).2 (b₁ i).2).1

/-- Sharpness witness showing that connectedness of the domain is essential:
`disconnectedMeanConvexWitness` has `C^2` boundary, is mean convex, unbounded, and has disconnected
frontier, yet on its connected boundary component `Metric.sphere 0 1` every point has mean curvature
`2 > 0` (so `sInf = 2 ≠ 0`). -/
theorem disconnectedMeanConvexWitness_sharpness :
    HasC2Boundary disconnectedMeanConvexWitness ∧
    IsMeanConvex disconnectedMeanConvexWitness ∧
    ¬ Bornology.IsBounded disconnectedMeanConvexWitness ∧
    ¬ IsPreconnected (frontier disconnectedMeanConvexWitness) ∧
    IsBoundaryComponent disconnectedMeanConvexWitness (Metric.sphere 0 1) ∧
    ∀ x ∈ Metric.sphere (0 : Euc[3]) 1,
      meanCurvature disconnectedMeanConvexWitness x = 2 := by
  let X₁ : Set Euc[3] := ballDomain 0 1
  let X₂ : Set Euc[3] := slabDomain 3 2 3
  let W₁ : Set Euc[3] := {y | y 0 < 3 / 2}
  let W₂ : Set Euc[3] := {y | 3 / 2 < y 0}
  have hW₁ : IsOpen W₁ := isOpen_Iio.preimage (coordProj_continuous 0)
  have hW₂ : IsOpen W₂ := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hX₁W₁ : closure X₁ ⊆ W₁ := fun x hx ↦ by
    have hx' : ‖x‖ ≤ 1 := by
      simpa [X₁, mem_closedBall, dist_zero_right] using (closure_ball_subset_closedBall hx)
    have h0 : x 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hx')
    change x 0 < 3 / 2; linarith
  have hX₂W₂ : closure X₂ ⊆ W₂ := fun x hx ↦ by
    have hcl : closure X₂ ⊆ {y : Euc[3] | 2 ≤ y 0 ∧ y 0 ≤ 3} :=
      closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩)
        (isClosed_Icc.preimage (coordProj_continuous 0))
    change 3 / 2 < x 0; linarith [(hcl hx).1]
  have hdisjW : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 : y 0 < 3 / 2 := hy1
    have h2 : 3 / 2 < y 0 := hy2
    linarith
  have hfr_eq : frontier disconnectedMeanConvexWitness = frontier X₁ ∪ frontier X₂ :=
    frontier_union_of_separated_open hW₁ hW₂ hdisjW hX₁W₁ hX₂W₂
  have hfr1 : frontier X₁ = Metric.sphere (0 : Euc[3]) 1 := frontier_ball 0 one_ne_zero
  have hXeq₁ : ∀ y ∈ W₁, y ∈ X₁ ↔ y ∈ disconnectedMeanConvexWitness := fun y hy ↦
    ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h2 ↦
      absurd (hX₂W₂ (subset_closure h2)) (Disjoint.notMem_of_mem_left hdisjW hy)⟩
  have hXeq₂ : ∀ y ∈ W₂, y ∈ X₂ ↔ y ∈ disconnectedMeanConvexWitness := fun y hy ↦
    ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦
      absurd (hX₁W₁ (subset_closure h1)) (Disjoint.notMem_of_mem_right hdisjW hy)) id⟩
  have hfreq₁ : ∀ y ∈ W₁, y ∈ frontier X₁ ↔ y ∈ frontier disconnectedMeanConvexWitness :=
    fun y hy ↦ by
      rw [hfr_eq]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h2 ↦
        absurd (hX₂W₂ (frontier_subset_closure h2)) (Disjoint.notMem_of_mem_left hdisjW hy)⟩
  have hfreq₂ : ∀ y ∈ W₂, y ∈ frontier X₂ ↔ y ∈ frontier disconnectedMeanConvexWitness :=
    fun y hy ↦ by
      rw [hfr_eq]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦
        absurd (hX₁W₁ (frontier_subset_closure h1)) (Disjoint.notMem_of_mem_right hdisjW hy)) id⟩
  have hX₁_c2 : HasC2Boundary X₁ := ballDomain_hasC2Boundary 0 zero_lt_one
  have hX₂_c2 : HasC2Boundary X₂ := slabDomain_hasC2Boundary (by norm_num : (2 : ℝ) < 3)
  have hX₁_c2' := (hasC2Boundary_iff.mp hX₁_c2).2
  have hX₂_c2' := (hasC2Boundary_iff.mp hX₂_c2).2
  have hopen : IsOpen disconnectedMeanConvexWitness :=
    Metric.isOpen_ball.union (slabDomain_isOpen 2 3)
  have hc2 : HasC2Boundary disconnectedMeanConvexWitness := by
    rw [hasC2Boundary_iff]
    refine ⟨hopen, fun x hx ↦ ?_⟩
    rw [hfr_eq] at hx
    rcases hx with hx1 | hx2
    · rcases hX₁_c2' x hx1 with ⟨U, φ, hdef⟩
      exact ⟨U ∩ W₁, φ, isLocalC2Defining_congr_open hW₁ (hX₁W₁ (frontier_subset_closure hx1))
        hXeq₁ hfreq₁ hdef⟩
    · rcases hX₂_c2' x hx2 with ⟨U, φ, hdef⟩
      exact ⟨U ∩ W₂, φ, isLocalC2Defining_congr_open hW₂ (hX₂W₂ (frontier_subset_closure hx2))
        hXeq₂ hfreq₂ hdef⟩
  have hcurv1 : ∀ x ∈ Metric.sphere (0 : Euc[3]) 1,
      meanCurvature disconnectedMeanConvexWitness x = 2 := fun x hx ↦ by
    have hx1 : x ∈ frontier X₁ := hfr1 ▸ hx
    have hx_all : x ∈ frontier disconnectedMeanConvexWitness := by rw [hfr_eq]; exact Or.inl hx1
    rw [meanCurvature_congr_open hx1 hx_all hW₁ (hX₁W₁ (frontier_subset_closure hx1))
      hXeq₁ hfreq₁ (hX₁_c2' x hx1),
      ballDomain_meanCurvature (by omega : 1 ≤ 3) 0 zero_lt_one hx1]
    norm_num
  have hmc : IsMeanConvex disconnectedMeanConvexWitness := by
    rw [isMeanConvex_iff]
    intro x hx
    rw [hfr_eq] at hx
    rcases hx with hx1 | hx2
    · have h := hcurv1 x (hfr1 ▸ hx1)
      linarith
    · have hx_all : x ∈ frontier disconnectedMeanConvexWitness := by rw [hfr_eq]; exact Or.inr hx2
      rw [meanCurvature_congr_open hx2 hx_all hW₂ (hX₂W₂ (frontier_subset_closure hx2))
        hXeq₂ hfreq₂ (hX₂_c2' x hx2), slabDomain_meanCurvature_eq_zero (by norm_num) x]
  have hunb : ¬ Bornology.IsBounded disconnectedMeanConvexWitness := fun hbd ↦
    slabDomain_unbounded (by omega : 2 ≤ 3) (by norm_num : (2 : ℝ) < 3)
      (hbd.subset subset_union_right)
  have hdisc : ¬ IsPreconnected (frontier disconnectedMeanConvexWitness) := by
    intro hpc
    have hsub : frontier disconnectedMeanConvexWitness ⊆ W₁ ∪ W₂ := fun x hx ↦ by
      rw [hfr_eq] at hx
      rcases hx with hx1 | hx2
      · exact Or.inl (hX₁W₁ (frontier_subset_closure hx1))
      · exact Or.inr (hX₂W₂ (frontier_subset_closure hx2))
    have hne1 : (frontier disconnectedMeanConvexWitness ∩ W₁).Nonempty := by
      refine ⟨e[0], ?_, show (e[0] : Euc[3]) 0 < 3 / 2 by simp; norm_num⟩
      rw [hfr_eq, hfr1]
      exact Or.inl (by simp)
    have hne2 : (frontier disconnectedMeanConvexWitness ∩ W₂).Nonempty := by
      refine ⟨(2 : ℝ) • e[0], ?_,
        show 3 / 2 < ((2 : ℝ) • e[0] : Euc[3]) 0 by simp; norm_num⟩
      rw [hfr_eq, frontier_slabDomain (by norm_num : (2 : ℝ) < 3)]
      exact Or.inr (Or.inl (by simp))
    rcases hpc W₁ W₂ hW₁ hW₂ hsub hne1 hne2 with ⟨x, _, hx1, hx2⟩
    exact Disjoint.notMem_of_mem_left hdisjW hx1 hx2
  have hcomp : IsBoundaryComponent disconnectedMeanConvexWitness (Metric.sphere 0 1) := by
    rw [isBoundaryComponent_iff]
    have hfr_e0 : e[(0 : Fin 3)] ∈ frontier disconnectedMeanConvexWitness := by
      rw [hfr_eq, hfr1]; exact Or.inl (by simp)
    refine ⟨e[0], hfr_e0, ?_⟩
    have hpcS : IsPreconnected (Metric.sphere (0 : Euc[3]) 1) :=
      isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0 1
    apply Subset.antisymm
    · exact hpcS.subset_connectedComponentIn (by simp)
        (fun x hx ↦ by rw [hfr_eq, hfr1]; exact Or.inl hx)
    · have hTU : connectedComponentIn (frontier disconnectedMeanConvexWitness) e[0] ⊆ W₁ :=
        (isConnected_connectedComponentIn_iff.mpr hfr_e0).isPreconnected.subset_left_of_subset_union
          hW₁ hW₂ hdisjW
          (fun z hz ↦ by
            have hzfr := connectedComponentIn_subset (frontier disconnectedMeanConvexWitness) _ hz
            rw [hfr_eq] at hzfr
            rcases hzfr with hz1 | hz2
            · exact Or.inl (hX₁W₁ (frontier_subset_closure hz1))
            · exact Or.inr (hX₂W₂ (frontier_subset_closure hz2)))
          ⟨e[0], mem_connectedComponentIn hfr_e0,
            show (e[0] : Euc[3]) 0 < 3 / 2 by simp; norm_num⟩
      intro y hy
      have hyfr := connectedComponentIn_subset (frontier disconnectedMeanConvexWitness) _ hy
      rw [hfr_eq, hfr1] at hyfr
      rcases hyfr with hy1 | hy2
      · exact hy1
      · exact absurd (hX₂W₂ (frontier_subset_closure hy2))
          (Disjoint.notMem_of_mem_left hdisjW (hTU hy))
  exact ⟨hc2, hmc, hunb, hdisc, hcomp, hcurv1⟩

/-! ### Part 4: Non-Flat Unbounded Mean-Convex Domain in `ℝ⁴` with Disconnected Boundary -/

/-- Smooth radially decaying upper height profile
`1 + (√(1 + x₁² + x₂² + x₃²))⁻¹` on `ℝ⁴`. -/
noncomputable def curvedUpperHeight (x : Euc[4]) : ℝ :=
  1 + (√(1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))⁻¹

/-- Unfolding lemma for `curvedUpperHeight`. -/
lemma curvedUpperHeight_def (x : Euc[4]) :
    curvedUpperHeight x = 1 + (√(1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))⁻¹ := by rfl

/-- Non-flat unbounded mean-convex domain
`{x : ℝ⁴ | 0 < x₀ ∧ x₀ < curvedUpperHeight x}` in `ℝ⁴` with disconnected boundary and
strictly positive mean curvature along its upper boundary component. -/
noncomputable def curvedSlabDomain4 : Set Euc[4] :=
  {x : Euc[4] | 0 < x 0 ∧ x 0 < curvedUpperHeight x}

/-- Unfolding lemma for `curvedSlabDomain4`. -/
lemma curvedSlabDomain4_def :
    curvedSlabDomain4 = {x : Euc[4] | 0 < x 0 ∧ x 0 < curvedUpperHeight x} := by rfl

/-- Membership characterization for `curvedSlabDomain4`. -/
@[simp, grind =]
lemma mem_curvedSlabDomain4_iff {x : Euc[4]} :
    x ∈ curvedSlabDomain4 ↔ 0 < x 0 ∧ x 0 < curvedUpperHeight x := by rfl

/-- Upper boundary hypersurface `{x : ℝ⁴ | x₀ = curvedUpperHeight x}` of `curvedSlabDomain4`. -/
noncomputable def curvedUpperBoundary4 : Set Euc[4] :=
  {x : Euc[4] | x 0 = curvedUpperHeight x}

/-- Unfolding lemma for `curvedUpperBoundary4`. -/
lemma curvedUpperBoundary4_def :
    curvedUpperBoundary4 = {x : Euc[4] | x 0 = curvedUpperHeight x} := by rfl

/-- Membership characterization for `curvedUpperBoundary4`. -/
@[simp, grind =]
lemma mem_curvedUpperBoundary4_iff {x : Euc[4]} :
    x ∈ curvedUpperBoundary4 ↔ x 0 = curvedUpperHeight x := by rfl

private noncomputable def vec4 (c₀ c₁ c₂ c₃ : ℝ) : Euc[4] :=
  c₀ • e[0] + c₁ • e[1] + c₂ • e[2] + c₃ • e[3]
private lemma vec4_apply_zero (c₀ c₁ c₂ c₃ : ℝ) : (vec4 c₀ c₁ c₂ c₃) 0 = c₀ := by
  simp [vec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
private lemma vec4_apply_one (c₀ c₁ c₂ c₃ : ℝ) : (vec4 c₀ c₁ c₂ c₃) 1 = c₁ := by
  simp [vec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
private lemma vec4_apply_two (c₀ c₁ c₂ c₃ : ℝ) : (vec4 c₀ c₁ c₂ c₃) 2 = c₂ := by
  simp [vec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
private lemma vec4_apply_three (c₀ c₁ c₂ c₃ : ℝ) : (vec4 c₀ c₁ c₂ c₃) 3 = c₃ := by
  simp [vec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
private lemma inner_vec4_left (c₀ c₁ c₂ c₃ : ℝ) (v : Euc[4]) :
    ⟪vec4 c₀ c₁ c₂ c₃, v⟫_ℝ = c₀ * v 0 + c₁ * v 1 + c₂ * v 2 + c₃ * v 3 := by
  dsimp [vec4]; simp only [inner_add_left, real_inner_smul_left, inner_single_one_left]

private lemma norm_sq_vec4 (c₀ c₁ c₂ c₃ : ℝ) :
    ‖vec4 c₀ c₁ c₂ c₃‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec4_left, vec4_apply_zero, vec4_apply_one,
    vec4_apply_two, vec4_apply_three]; ring

private lemma ext_euc4 {u v : Euc[4]} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega

private def rSq4 (x : Euc[4]) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
private def sAux4 (x : Euc[4]) : ℝ := 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
private def qAux4 (x : Euc[4]) : ℝ := sAux4 x ^ 3 + rSq4 x

private lemma rSq4_nonneg (x : Euc[4]) : 0 ≤ rSq4 x := by dsimp [rSq4]; positivity

private lemma one_le_sAux4 (x : Euc[4]) : 1 ≤ sAux4 x := by
  dsimp [sAux4]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma sAux4_pos (x : Euc[4]) : 0 < sAux4 x :=
  lt_of_lt_of_le zero_lt_one (one_le_sAux4 x)

private lemma qAux4_pos (x : Euc[4]) : 0 < qAux4 x := by
  have hs : 1 ≤ sAux4 x ^ 3 := one_le_pow₀ (one_le_sAux4 x)
  have hr : 0 ≤ rSq4 x := rSq4_nonneg x
  dsimp [qAux4]; linarith

private lemma one_lt_curvedUpperHeight (x : Euc[4]) : 1 < curvedUpperHeight x := by
  have hpos : 0 < (√(sAux4 x))⁻¹ := inv_pos.mpr (Real.sqrt_pos_of_pos (sAux4_pos x))
  change 1 < 1 + (√(sAux4 x))⁻¹; linarith

private lemma curvedUpperHeight_add_smul_e0 (x : Euc[4]) (t : ℝ) :
    curvedUpperHeight (x + t • e[0]) = curvedUpperHeight x := by
  simp [curvedUpperHeight, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma curvedUpperHeight_smul_e0 (t : ℝ) : curvedUpperHeight (t • e[0]) = 2 := by
  simp [curvedUpperHeight, PiLp.smul_apply, smul_eq_mul]; norm_num

private lemma contDiff_sAux4 : ContDiff ℝ ∞ sAux4 :=
  (((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))

private lemma contDiff_qAux4 : ContDiff ℝ ∞ qAux4 :=
  (contDiff_sAux4.pow 3).add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))

private lemma contDiff_curvedUpperHeight : ContDiff ℝ ∞ curvedUpperHeight :=
  contDiff_const.add ((contDiff_sAux4.sqrt fun x ↦ (sAux4_pos x).ne').inv fun x ↦
    (Real.sqrt_pos_of_pos (sAux4_pos x)).ne')

private noncomputable def curvedUpperGrad (x : Euc[4]) : Euc[4] :=
  vec4 1 (((√(sAux4 x)) ^ 3)⁻¹ * x 1) (((√(sAux4 x)) ^ 3)⁻¹ * x 2) (((√(sAux4 x)) ^ 3)⁻¹ * x 3)

private lemma curvedUpperGrad_ne_zero (x : Euc[4]) : curvedUpperGrad x ≠ 0 := fun h0 ↦ by
  have h1 : (curvedUpperGrad x) 0 = 1 := vec4_apply_zero _ _ _ _
  rw [h0] at h1; simp at h1

private lemma hasFDerivAt_sAux4 (x : Euc[4]) :
    HasFDerivAt sAux4
      ((2 * x 1) • (EuclideanSpace.proj 1 : Euc[4] →L[ℝ] ℝ) +
        (2 * x 2) • (EuclideanSpace.proj 2 : Euc[4] →L[ℝ] ℝ) +
        (2 * x 3) • (EuclideanSpace.proj 3 : Euc[4] →L[ℝ] ℝ)) x := by
  refine (((((hasFDerivAt_const (1 : ℝ) x).add ((coordProj_hasFDerivAt (1 : Fin 4) x).pow 2)).add
    ((coordProj_hasFDerivAt (2 : Fin 4) x).pow 2)).add
    ((coordProj_hasFDerivAt (3 : Fin 4) x).pow 2))).congr_fderiv ?_
  ext v; simp [smul_apply, smul_eq_mul]

private lemma hasFDerivAt_curvedUpperPhi (x : Euc[4]) :
    HasFDerivAt (fun y : Euc[4] ↦ y 0 - curvedUpperHeight y)
      (InnerProductSpace.toDual ℝ Euc[4] (curvedUpperGrad x)) x := by
  have hσ : 0 < √(sAux4 x) := Real.sqrt_pos_of_pos (sAux4_pos x)
  have hsqrt := (hasFDerivAt_sAux4 x).sqrt (sAux4_pos x).ne'
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hσ.ne').comp x hsqrt
  have hphi := (coordProj_hasFDerivAt (0 : Fin 4) x).sub ((hasFDerivAt_const (1 : ℝ) x).add hinv)
  refine hphi.congr_fderiv ?_
  ext v
  simp [curvedUpperGrad, inner_vec4_left, smul_eq_mul]
  field_simp [hσ.ne']
  ring

private lemma gradient_curvedUpperPhi (x : Euc[4]) :
    gradient (fun y : Euc[4] ↦ y 0 - curvedUpperHeight y) x = curvedUpperGrad x := by
  rw [(hasFDerivAt_curvedUpperPhi x).hasGradientAt.gradient,
    LinearIsometryEquiv.symm_apply_apply]

/-- `curvedSlabDomain4` is open in `ℝ⁴`. -/
theorem curvedSlabDomain4_isOpen : IsOpen curvedSlabDomain4 :=
  (isOpen_Ioi.preimage (coordProj_continuous 0)).inter
    (isOpen_lt (coordProj_continuous 0) contDiff_curvedUpperHeight.continuous)

/-- Frontier of `curvedSlabDomain4`: the union `{x | x 0 = 0} ∪ curvedUpperBoundary4`. -/
theorem frontier_curvedSlabDomain4 :
    frontier curvedSlabDomain4 = {x : Euc[4] | x 0 = 0} ∪ curvedUpperBoundary4 := by
  have hcl : closure curvedSlabDomain4 =
      {x : Euc[4] | 0 ≤ x 0 ∧ x 0 ≤ curvedUpperHeight x} := by
    apply Subset.antisymm
    · exact closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
        ((isClosed_Ici.preimage (coordProj_continuous 0)).inter
          (isClosed_le (coordProj_continuous 0) contDiff_curvedUpperHeight.continuous))
    · intro x hx
      refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
      rcases Metric.mem_nhds_iff.mp hV with ⟨δ, hδ, hδV⟩
      let h : ℝ := curvedUpperHeight x
      have hh : 1 < h := one_lt_curvedUpperHeight x
      let dir : ℝ := if x 0 ≤ h / 2 then 1 else -1
      let t : ℝ := min (h / 4) (δ / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
      let y : Euc[4] := x + (dir * t) • e[0]
      have hyV : y ∈ V := hδV (by
        rw [mem_ball, dist_eq_norm]
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
        by_cases hle : x 0 ≤ h / 2
        · simp only [dir, hle, ↓reduceIte, one_mul, abs_of_pos ht_pos]
          linarith [min_le_right (h / 4) (δ / 2)]
        · simp only [dir, hle, ↓reduceIte, neg_one_mul, abs_neg, abs_of_pos ht_pos]
          linarith [min_le_right (h / 4) (δ / 2)])
      have hy0 : y 0 = x 0 + dir * t := by
        simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hyh : curvedUpperHeight y = h := curvedUpperHeight_add_smul_e0 x (dir * t)
      have hy_mem : y ∈ curvedSlabDomain4 := by
        have ht_le : t ≤ h / 4 := min_le_left _ _
        have hx0 : 0 ≤ x 0 ∧ x 0 ≤ h := hx
        rw [mem_curvedSlabDomain4_iff, hyh, hy0]
        by_cases hle : x 0 ≤ h / 2
        · simp only [dir, hle, ↓reduceIte, one_mul]
          exact ⟨by linarith [hx0.1], by linarith⟩
        · simp only [dir, hle, ↓reduceIte, neg_one_mul]
          have hgt : h / 2 < x 0 := lt_of_not_ge hle
          exact ⟨by linarith, by linarith [hx0.2]⟩
      exact ⟨y, hyV, hy_mem⟩
  rw [frontier, hcl, curvedSlabDomain4_isOpen.interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_curvedSlabDomain4_iff,
    mem_union, mem_curvedUpperBoundary4_iff]
  have hh : 0 < curvedUpperHeight x := lt_trans zero_lt_one (one_lt_curvedUpperHeight x)
  constructor
  · rintro ⟨⟨hx0, hxh⟩, hnot⟩
    by_cases h1 : x 0 = 0
    · exact Or.inl h1
    · by_cases h2 : x 0 = curvedUpperHeight x
      · exact Or.inr h2
      · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm h1), lt_of_le_of_ne hxh h2⟩ hnot
  · rintro (h0 | hh_eq)
    · exact ⟨⟨h0.ge, h0.trans_le hh.le⟩, fun h ↦ h.1.ne' h0⟩
    · exact ⟨⟨hh.le.trans hh_eq.symm.le, hh_eq.le⟩, fun h ↦ h.2.ne hh_eq⟩

private lemma curved_lower_congr :
    IsOpen {y : Euc[4] | y 0 < 1 / 2} ∧
      (∀ y : Euc[4], y 0 < 1 / 2 → (y ∈ slabDomain 4 0 1 ↔ y ∈ curvedSlabDomain4)) ∧
      (∀ y : Euc[4], y 0 < 1 / 2 →
        (y ∈ frontier (slabDomain 4 0 1) ↔ y ∈ frontier curvedSlabDomain4)) := by
  refine ⟨isOpen_Iio.preimage (coordProj_continuous 0), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy' : y 0 < 1 / 2 := hy
    have hh : 1 < curvedUpperHeight y := one_lt_curvedUpperHeight y
    rw [mem_slabDomain_iff, mem_curvedSlabDomain4_iff]
    exact ⟨fun h ↦ ⟨h.1, by linarith⟩, fun h ↦ ⟨h.1, by linarith⟩⟩
  · have hy' : y 0 < 1 / 2 := hy
    have hh : 1 < curvedUpperHeight y := one_lt_curvedUpperHeight y
    rw [frontier_slabDomain zero_lt_one, frontier_curvedSlabDomain4]
    simp only [mem_union, Set.mem_ofPred_eq, mem_curvedUpperBoundary4_iff]
    exact ⟨fun h ↦ h.elim Or.inl (fun h1 ↦ by linarith),
      fun h ↦ h.elim Or.inl (fun h2 ↦ by linarith)⟩

private lemma curved_upper_defining {x : Euc[4]} (hx : 1 / 2 < x 0) :
    IsLocalC2Defining curvedSlabDomain4 {y : Euc[4] | 1 / 2 < y 0}
      (fun y ↦ y 0 - curvedUpperHeight y) x := by
  let U : Set Euc[4] := {y | 1 / 2 < y 0}
  let φ : Euc[4] → ℝ := fun y ↦ y 0 - curvedUpperHeight y
  have hU : IsOpen U := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_curvedUpperHeight).of_le
      (by simp)
  refine isLocalC2Defining_of_lt curvedSlabDomain4_isOpen hU hx hφ_cd.contDiffOn
    (fun y hyU ↦ ?_)
    (fun y _ _ ↦ by rw [gradient_curvedUpperPhi y]; exact curvedUpperGrad_ne_zero y)
    (by rw [gradient_curvedUpperPhi x]; exact curvedUpperGrad_ne_zero x)
  have hyU' : 1 / 2 < y 0 := hyU
  rw [mem_curvedSlabDomain4_iff]
  change (0 < y 0 ∧ y 0 < curvedUpperHeight y) ↔ y 0 - curvedUpperHeight y < 0
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- `curvedSlabDomain4` has `C^2` smooth boundary. -/
theorem curvedSlabDomain4_hasC2Boundary : HasC2Boundary curvedSlabDomain4 := by
  rw [hasC2Boundary_iff]
  rcases curved_lower_congr with ⟨hW, hXeq, hfreq⟩
  refine ⟨curvedSlabDomain4_isOpen, fun x hx ↦ ?_⟩
  rw [frontier_curvedSlabDomain4] at hx
  rcases hx with hx0 | hxh
  · have hx0' : x 0 = 0 := hx0
    exact ⟨_, _, isLocalC2Defining_congr_open hW (show x 0 < 1 / 2 by linarith) hXeq hfreq
      (slab_left_defining (a := 0) (b := 1) (by linarith))⟩
  · have hxh' : x 0 = curvedUpperHeight x := hxh
    have hh : 1 < curvedUpperHeight x := one_lt_curvedUpperHeight x
    exact ⟨_, _, curved_upper_defining (by linarith)⟩

/-- `curvedSlabDomain4` is connected in `ℝ⁴`. -/
theorem curvedSlabDomain4_isConnected : IsConnected curvedSlabDomain4 := by
  let Ψ : ℝ × Euc[4] → Euc[4] :=
    fun p ↦ (p.1 * curvedUpperHeight p.2) • e[0] + (p.2 - (p.2 0) • e[0])
  have hΨ_cont : Continuous Ψ :=
    ((continuous_fst.mul (contDiff_curvedUpperHeight.continuous.comp continuous_snd)).smul
      continuous_const).add
      (continuous_snd.sub (((coordProj_continuous 0).comp continuous_snd).smul continuous_const))
  have himg : Ψ '' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Euc[4])) = curvedSlabDomain4 := by
    ext z; constructor
    · rintro ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩
      have hh_eq : curvedUpperHeight (Ψ (t, y)) = curvedUpperHeight y := by
        have hrew : Ψ (t, y) = y + (t * curvedUpperHeight y - y 0) • e[0] := by dsimp [Ψ]; module
        rw [hrew, curvedUpperHeight_add_smul_e0]
      have hz0 : (Ψ (t, y)) 0 = t * curvedUpperHeight y := by
        simp [Ψ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hy_pos : 0 < curvedUpperHeight y := lt_trans zero_lt_one (one_lt_curvedUpperHeight y)
      rw [mem_curvedSlabDomain4_iff, hh_eq, hz0]
      exact ⟨mul_pos ht0 hy_pos, mul_lt_of_lt_one_left hy_pos ht1⟩
    · intro hz
      rw [mem_curvedSlabDomain4_iff] at hz
      have hh_pos : 0 < curvedUpperHeight z := lt_trans zero_lt_one (one_lt_curvedUpperHeight z)
      refine ⟨(z 0 / curvedUpperHeight z, z),
        ⟨⟨div_pos hz.1 hh_pos, (div_lt_one hh_pos).mpr hz.2⟩, mem_univ z⟩, ?_⟩
      dsimp [Ψ]; rw [div_mul_cancel₀ _ hh_pos.ne', add_sub_cancel]
  rw [← himg]
  exact ((isConnected_Ioo zero_lt_one).prod isConnected_univ).image Ψ hΨ_cont.continuousOn

/-- `curvedSlabDomain4` is unbounded in `ℝ⁴`. -/
theorem curvedSlabDomain4_unbounded : ¬ Bornology.IsBounded curvedSlabDomain4 := by
  intro hbd
  rcases hbd.subset_closedBall 0 with ⟨R, hR⟩
  let x : Euc[4] := (1 / 2 : ℝ) • e[(0 : Fin 4)] + (|R| + 1) • e[(1 : Fin 4)]
  have hx_mem : x ∈ curvedSlabDomain4 := by
    rw [mem_curvedSlabDomain4_iff]
    have hx0 : x 0 = 1 / 2 := by simp [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hh : 1 < curvedUpperHeight x := one_lt_curvedUpperHeight x
    rw [hx0]; exact ⟨by norm_num, by linarith⟩
  have hx_ball := hR hx_mem
  rw [mem_closedBall, dist_zero_right] at hx_ball
  have hcoord : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
  have hx1 : x 1 = |R| + 1 := by simp [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hx1, abs_of_pos (by positivity)] at hcoord
  linarith [le_abs_self R]

/-- The boundary `frontier curvedSlabDomain4` is disconnected. -/
theorem curvedSlabDomain4_frontier_not_isPreconnected :
    ¬ IsPreconnected (frontier curvedSlabDomain4) := by
  intro hpc
  let U : Set Euc[4] := {x | x 0 < 1 / 2}
  let V : Set Euc[4] := {x | 1 / 2 < x 0}
  have hU : IsOpen U := isOpen_Iio.preimage (coordProj_continuous 0)
  have hV : IsOpen V := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hsub : frontier curvedSlabDomain4 ⊆ U ∪ V := fun x hx ↦ by
    rw [frontier_curvedSlabDomain4] at hx
    rcases hx with hx0 | hxh
    · have hx0' : x 0 = 0 := hx0
      exact Or.inl (show x 0 < 1 / 2 by linarith)
    · have hxh' : x 0 = curvedUpperHeight x := hxh
      have hh : 1 < curvedUpperHeight x := one_lt_curvedUpperHeight x
      exact Or.inr (show 1 / 2 < x 0 by linarith)
  have hneU : (frontier curvedSlabDomain4 ∩ U).Nonempty :=
    ⟨0, by rw [frontier_curvedSlabDomain4]; exact Or.inl (by simp),
      show (0 : Euc[4]) 0 < 1 / 2 by simp⟩
  have hp₀_fr : (2 : ℝ) • e[(0 : Fin 4)] ∈ frontier curvedSlabDomain4 := by
    rw [frontier_curvedSlabDomain4]
    refine Or.inr ?_
    rw [mem_curvedUpperBoundary4_iff, curvedUpperHeight_smul_e0]; simp
  have hneV : (frontier curvedSlabDomain4 ∩ V).Nonempty :=
    ⟨(2 : ℝ) • e[0], hp₀_fr, show 1 / 2 < ((2 : ℝ) • e[(0 : Fin 4)]) 0 by simp; norm_num⟩
  rcases hpc U V hU hV hsub hneU hneV with ⟨x, _, hxU, hxV⟩
  have hx1 : x 0 < 1 / 2 := hxU
  have hx2 : 1 / 2 < x 0 := hxV
  linarith

/-- `curvedUpperBoundary4` is a connected component of `frontier curvedSlabDomain4`. -/
theorem curvedUpperBoundary4_isBoundaryComponent :
    IsBoundaryComponent curvedSlabDomain4 curvedUpperBoundary4 := by
  rw [isBoundaryComponent_iff]
  let p₀ : Euc[4] := (2 : ℝ) • e[(0 : Fin 4)]
  have hp₀_up : p₀ ∈ curvedUpperBoundary4 := by
    rw [mem_curvedUpperBoundary4_iff, curvedUpperHeight_smul_e0]; simp [p₀]
  have hp₀_fr : p₀ ∈ frontier curvedSlabDomain4 := by
    rw [frontier_curvedSlabDomain4]; exact Or.inr hp₀_up
  refine ⟨p₀, hp₀_fr, ?_⟩
  let Φ : Euc[4] → Euc[4] := fun y ↦ (curvedUpperHeight y) • e[0] + (y - (y 0) • e[0])
  have hΦ_cont : Continuous Φ :=
    (contDiff_curvedUpperHeight.continuous.smul continuous_const).add
      (continuous_id.sub ((coordProj_continuous 0).smul continuous_const))
  have hΦ_img : Φ '' (univ : Set Euc[4]) = curvedUpperBoundary4 := by
    ext z; constructor
    · rintro ⟨y, -, rfl⟩
      rw [mem_curvedUpperBoundary4_iff]
      have hrew : Φ y = y + (curvedUpperHeight y - y 0) • e[0] := by dsimp [Φ]; module
      rw [hrew, curvedUpperHeight_add_smul_e0]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · intro hz
      rw [mem_curvedUpperBoundary4_iff] at hz
      refine ⟨z, mem_univ z, ?_⟩; dsimp [Φ]; rw [← hz, add_sub_cancel]
  have hconn : IsConnected curvedUpperBoundary4 := by
    rw [← hΦ_img]; exact isConnected_univ.image Φ hΦ_cont.continuousOn
  have hsub_fr : curvedUpperBoundary4 ⊆ frontier curvedSlabDomain4 := fun x hx ↦ by
    rw [frontier_curvedSlabDomain4]; exact Or.inr hx
  apply Subset.antisymm
  · exact hconn.isPreconnected.subset_connectedComponentIn hp₀_up hsub_fr
  · let V : Set Euc[4] := {z | 1 / 2 < z 0}
    let U : Set Euc[4] := {z | z 0 < 1 / 2}
    have hV : IsOpen V := isOpen_Ioi.preimage (coordProj_continuous 0)
    have hU : IsOpen U := isOpen_Iio.preimage (coordProj_continuous 0)
    have hdisj : Disjoint V U := by
      rw [Set.disjoint_left]; intro z hzV hzU
      have hz1 : 1 / 2 < z 0 := hzV
      have hz2 : z 0 < 1 / 2 := hzU
      linarith
    have hsub_VU : connectedComponentIn (frontier curvedSlabDomain4) p₀ ⊆ V ∪ U := fun z hz ↦ by
      have hzfr := connectedComponentIn_subset (frontier curvedSlabDomain4) _ hz
      rw [frontier_curvedSlabDomain4] at hzfr
      rcases hzfr with hz0 | hzh
      · have hz0' : z 0 = 0 := hz0
        exact Or.inr (show z 0 < 1 / 2 by linarith)
      · have hzh' : z 0 = curvedUpperHeight z := hzh
        have hh : 1 < curvedUpperHeight z := one_lt_curvedUpperHeight z
        exact Or.inl (show 1 / 2 < z 0 by linarith)
    have hneV : (connectedComponentIn (frontier curvedSlabDomain4) p₀ ∩ V).Nonempty :=
      ⟨p₀, mem_connectedComponentIn hp₀_fr, show 1 / 2 < p₀ 0 by simp [p₀]; norm_num⟩
    have hTV : connectedComponentIn (frontier curvedSlabDomain4) p₀ ⊆ V :=
      (isConnected_connectedComponentIn_iff.mpr hp₀_fr).isPreconnected.subset_left_of_subset_union
        hV hU hdisj hsub_VU hneV
    intro y hy
    have hyfr := connectedComponentIn_subset (frontier curvedSlabDomain4) _ hy
    rw [frontier_curvedSlabDomain4] at hyfr
    rcases hyfr with hy0 | hyh
    · have hy0' : y 0 = 0 := hy0
      have hyV : 1 / 2 < y 0 := hTV hy
      linarith
    · exact hyh

private noncomputable def curvedUpperNormalExt (x : Euc[4]) : Euc[4] :=
  vec4 ((√(sAux4 x)) ^ 3 / √(qAux4 x)) ((√(qAux4 x))⁻¹ * x 1)
    ((√(qAux4 x))⁻¹ * x 2) ((√(qAux4 x))⁻¹ * x 3)

private lemma norm_curvedUpperGrad (x : Euc[4]) :
    ‖curvedUpperGrad x‖ = √(qAux4 x) / (√(sAux4 x)) ^ 3 := by
  let σ := √(sAux4 x)
  let q := √(qAux4 x)
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (sAux4_pos x)
  have hq : 0 < q := Real.sqrt_pos_of_pos (qAux4_pos x)
  have hσ2 : σ ^ 2 = sAux4 x := Real.sq_sqrt (sAux4_pos x).le
  have hq2 : q ^ 2 = qAux4 x := Real.sq_sqrt (qAux4_pos x).le
  have hsq1 : ‖curvedUpperGrad x‖ ^ 2 = qAux4 x / (sAux4 x) ^ 3 := by
    rw [curvedUpperGrad, norm_sq_vec4]
    change 1 ^ 2 + ((σ ^ 3)⁻¹ * x 1) ^ 2 + ((σ ^ 3)⁻¹ * x 2) ^ 2 + ((σ ^ 3)⁻¹ * x 3) ^ 2 =
      ((sAux4 x) ^ 3 + rSq4 x) / (sAux4 x) ^ 3
    have hσ6 : σ ^ 6 = (sAux4 x) ^ 3 := by calc σ ^ 6 = (σ ^ 2) ^ 3 := by ring
      _ = (sAux4 x) ^ 3 := by rw [hσ2]
    dsimp [rSq4]; field_simp [hσ.ne', (sAux4_pos x).ne']; rw [hσ6]; ring
  have hsq2 : (q / σ ^ 3) ^ 2 = qAux4 x / (sAux4 x) ^ 3 := by
    calc (q / σ ^ 3) ^ 2 = q ^ 2 / (σ ^ 2) ^ 3 := by ring
      _ = qAux4 x / (sAux4 x) ^ 3 := by rw [hq2, hσ2]
  nlinarith [div_pos hq (pow_pos hσ 3), norm_nonneg (curvedUpperGrad x), hsq1, hsq2]

private lemma unitGrad_curvedUpperPhi_eq (x : Euc[4]) :
    ‖gradient (fun y : Euc[4] ↦ y 0 - curvedUpperHeight y) x‖⁻¹ •
      gradient (fun y : Euc[4] ↦ y 0 - curvedUpperHeight y) x = curvedUpperNormalExt x := by
  rw [gradient_curvedUpperPhi, norm_curvedUpperGrad]
  have hσ : 0 < √(sAux4 x) := Real.sqrt_pos_of_pos (sAux4_pos x)
  have hq : 0 < √(qAux4 x) := Real.sqrt_pos_of_pos (qAux4_pos x)
  apply ext_euc4 <;>
    simp only [PiLp.smul_apply, smul_eq_mul, curvedUpperGrad, curvedUpperNormalExt,
      vec4_apply_zero, vec4_apply_one, vec4_apply_two, vec4_apply_three] <;>
    field_simp [hσ.ne', hq.ne']

private lemma norm_curvedUpperNormalExt (x : Euc[4]) : ‖curvedUpperNormalExt x‖ = 1 := by
  rw [← unitGrad_curvedUpperPhi_eq, gradient_curvedUpperPhi]
  have hp : 0 < ‖curvedUpperGrad x‖ := norm_pos_iff.mpr (curvedUpperGrad_ne_zero x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma contDiff_curvedUpperNormalExt : ContDiff ℝ ∞ curvedUpperNormalExt := by
  have sm (f : Euc[4] → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
      ContDiff ℝ ∞ (fun x ↦ f x • (e[i] : Euc[4])) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e[i] : Euc[4])).contDiff.comp hf
  have hsqrt_s : ContDiff ℝ ∞ (fun x : Euc[4] ↦ √(sAux4 x)) :=
    contDiff_sAux4.sqrt fun x ↦ (sAux4_pos x).ne'
  have hsqrt_q : ContDiff ℝ ∞ (fun x : Euc[4] ↦ √(qAux4 x)) :=
    contDiff_qAux4.sqrt fun x ↦ (qAux4_pos x).ne'
  have hinv_q : ContDiff ℝ ∞ (fun x : Euc[4] ↦ (√(qAux4 x))⁻¹) :=
    hsqrt_q.inv fun x ↦ (Real.sqrt_pos_of_pos (qAux4_pos x)).ne'
  have hc0 := (hsqrt_s.pow 3).div hsqrt_q fun x ↦ (Real.sqrt_pos_of_pos (qAux4_pos x)).ne'
  have hc1 := hinv_q.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hc2 := hinv_q.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hc3 := hinv_q.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact (((sm _ hc0 0).add (sm _ hc1 1)).add (sm _ hc2 2)).add (sm _ hc3 3)

private lemma inner_fderiv_curvedUpperNormalExt_self (x v : Euc[4]) :
    ⟪fderiv ℝ curvedUpperNormalExt x v, curvedUpperNormalExt x⟫_ℝ = 0 := by
  have hdiff : DifferentiableAt ℝ curvedUpperNormalExt x :=
    contDiff_curvedUpperNormalExt.differentiable (by simp) x
  have h1 := hdiff.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y ↦ ‖curvedUpperNormalExt y‖ ^ 2) (0 : Euc[4] →L[ℝ] ℝ) x := by
    simp_rw [norm_curvedUpperNormalExt, one_pow]; exact hasFDerivAt_const (1 : ℝ) x
  have heq := ContinuousLinearMap.ext_iff.mp (h1.unique h2) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, zero_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at heq
  rw [real_inner_comm]; linarith

private lemma inner_fderiv_single_eq_deriv {n : ℕ} {F : Euc[n] → Euc[n]} {x : Euc[n]}
    {i : Fin n} {d : ℝ} (hF : DifferentiableAt ℝ F x)
    (hd : HasDerivAt (fun t : ℝ ↦ F (x + t • e[i]) i) d 0) :
    ⟪fderiv ℝ F x e[i], e[i]⟫_ℝ = d := by
  let γ : ℝ → Euc[n] := fun t ↦ x + t • e[i]
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ e[i] 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add x).congr_deriv (by simp)
  have hproj : HasFDerivAt (fun y : Euc[n] ↦ F y i)
      ((EuclideanSpace.proj i : Euc[n] →L[ℝ] ℝ).comp (fderiv ℝ F x)) (γ 0) := by
    rw [hγ0]; exact (EuclideanSpace.proj i : Euc[n] →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • e[i]) i)
      (((EuclideanSpace.proj i : Euc[n] →L[ℝ] ℝ).comp (fderiv ℝ F x)) e[i]) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hproj hγ
  rw [real_inner_comm, inner_single_one_left]
  exact hcomp.unique hd

private lemma partial_curvedUpperNormalExt_zero (x : Euc[4]) :
    ⟪fderiv ℝ curvedUpperNormalExt x e[0], e[0]⟫_ℝ = 0 := by
  refine inner_fderiv_single_eq_deriv
    (contDiff_curvedUpperNormalExt.differentiable (by simp) x) ?_
  have heq : (fun t : ℝ ↦ curvedUpperNormalExt (x + t • e[0]) 0) =
      fun _ ↦ (√(sAux4 x)) ^ 3 / √(qAux4 x) := by
    ext t
    have hs : sAux4 (x + t • e[0]) = sAux4 x := by
      simp [sAux4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hq : qAux4 (x + t • e[0]) = qAux4 x := by
      simp [qAux4, rSq4, hs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [curvedUpperNormalExt, vec4_apply_zero, hs, hq]
  rw [heq]; exact hasDerivAt_const 0 _

private lemma partial_curvedUpperNormalExt_pos_idx (x : Euc[4]) {j : Fin 4}
    (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    ⟪fderiv ℝ curvedUpperNormalExt x e[j], e[j]⟫_ℝ =
      (qAux4 x - (3 * sAux4 x ^ 2 + 1) * x j ^ 2) / (qAux4 x * √(qAux4 x)) := by
  refine inner_fderiv_single_eq_deriv
    (contDiff_curvedUpperNormalExt.differentiable (by simp) x) ?_
  have hr_eq : ∀ t : ℝ, rSq4 (x + t • e[j]) = rSq4 x + 2 * x j * t + t ^ 2 := fun t ↦ by
    rcases hj with rfl | rfl | rfl <;>
      simp [rSq4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hs_eq : ∀ t : ℝ, sAux4 (x + t • e[j]) = 1 + rSq4 (x + t • e[j]) := fun t ↦ by
    dsimp [sAux4, rSq4]; ring
  have hcoord : ∀ t : ℝ, curvedUpperNormalExt (x + t • e[j]) j =
      (√(qAux4 (x + t • e[j])))⁻¹ * (x j + t) := fun t ↦ by
    rcases hj with rfl | rfl | rfl <;>
      simp [curvedUpperNormalExt, vec4_apply_one, vec4_apply_two, vec4_apply_three,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hr_d : HasDerivAt (fun t : ℝ ↦ rSq4 (x + t • e[j])) (2 * x j) 0 := by
    simp_rw [hr_eq]
    exact (((hasDerivAt_const (0 : ℝ) (rSq4 x)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x j))).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).congr_deriv (by simp)
  have hs_d : HasDerivAt (fun t : ℝ ↦ sAux4 (x + t • e[j])) (2 * x j) 0 := by
    simp_rw [hs_eq]
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hr_d).congr_deriv (by ring)
  have hs0 : sAux4 (x + (0 : ℝ) • e[j]) = sAux4 x := by simp
  have hq0 : qAux4 (x + (0 : ℝ) • e[j]) = qAux4 x := by simp
  have hq_d : HasDerivAt (fun t : ℝ ↦ qAux4 (x + t • e[j]))
      (2 * (3 * sAux4 x ^ 2 + 1) * x j) 0 := by
    change HasDerivAt (fun t : ℝ ↦ sAux4 (x + t • e[j]) ^ 3 + rSq4 (x + t • e[j])) _ 0
    exact ((hs_d.pow 3).add hr_d).congr_deriv (by rw [hs0]; ring)
  have hq_pos : 0 < qAux4 x := qAux4_pos x
  have hsqrt_pos : 0 < √(qAux4 x) := Real.sqrt_pos_of_pos hq_pos
  have hsqrt_d : HasDerivAt (fun t : ℝ ↦ √(qAux4 (x + t • e[j])))
      ((3 * sAux4 x ^ 2 + 1) * x j / √(qAux4 x)) 0 := by
    refine (hq_d.sqrt (by rw [hq0]; exact hq_pos.ne')).congr_deriv ?_
    rw [hq0]; field_simp [hsqrt_pos.ne']
  have hinv_d : HasDerivAt (fun t : ℝ ↦ (√(qAux4 (x + t • e[j])))⁻¹)
      (-((3 * sAux4 x ^ 2 + 1) * x j / (qAux4 x * √(qAux4 x)))) 0 := by
    refine (hsqrt_d.inv (by rw [hq0]; exact hsqrt_pos.ne')).congr_deriv ?_
    rw [hq0]
    have hsq : (√(qAux4 x)) ^ 2 = qAux4 x := Real.sq_sqrt hq_pos.le
    field_simp [hq_pos.ne', hsqrt_pos.ne']
    rw [hsq]
  have hlin_d : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (x j)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  simp_rw [hcoord]
  refine (hinv_d.mul hlin_d).congr_deriv ?_
  rw [hq0]; field_simp [hq_pos.ne', hsqrt_pos.ne']; ring

private lemma curvedSlabDomain4_meanCurvature_lower {x : Euc[4]} (hx0 : x 0 = 0) :
    meanCurvature curvedSlabDomain4 x = 0 := by
  rcases curved_lower_congr with ⟨hW, hXeq, hfreq⟩
  have hx1 : x ∈ frontier (slabDomain 4 0 1) := by
    rw [frontier_slabDomain zero_lt_one]; exact Or.inl hx0
  have hx2 : x ∈ frontier curvedSlabDomain4 := by
    rw [frontier_curvedSlabDomain4]; exact Or.inl hx0
  rw [meanCurvature_congr_open hx1 hx2 hW (show x 0 < 1 / 2 by linarith) hXeq hfreq
    ⟨_, _, slab_left_defining (a := 0) (b := 1) (by linarith)⟩,
    slabDomain_meanCurvature_eq_zero zero_lt_one x]

private lemma curvedSlabDomain4_meanCurvature_upper {x : Euc[4]} (hx : x ∈ curvedUpperBoundary4) :
    meanCurvature curvedSlabDomain4 x =
      (3 * sAux4 x ^ 2 + 2 * rSq4 x) / (qAux4 x * √(qAux4 x)) := by
  have hxfr : x ∈ frontier curvedSlabDomain4 := by
    rw [frontier_curvedSlabDomain4]; exact Or.inr hx
  let W : Set Euc[4] := {y | 1 / 2 < y 0}
  have hW : IsOpen W := isOpen_Ioi.preimage (coordProj_continuous 0)
  have hxW : x ∈ W := by
    have hxh : x 0 = curvedUpperHeight x := hx
    have hh : 1 < curvedUpperHeight x := one_lt_curvedUpperHeight x
    change 1 / 2 < x 0; linarith
  have hcd : ContDiffOn ℝ 1 curvedUpperNormalExt W :=
    (contDiff_curvedUpperNormalExt.of_le (by simp)).contDiffOn
  have hag : ∀ y ∈ W ∩ frontier curvedSlabDomain4,
      curvedUpperNormalExt y = outwardUnitNormal curvedSlabDomain4 y := fun y ⟨hyW, hyfr⟩ ↦ by
    rw [outwardUnitNormal_eq_unitGrad hyfr (curved_upper_defining hyW), unitGrad_curvedUpperPhi_eq]
  rw [meanCurvature_eq_tangentialDiv_ext curvedSlabDomain4_hasC2Boundary hxfr hW hxW hcd hag,
    ← hag x ⟨hxW, hxfr⟩, inner_fderiv_curvedUpperNormalExt_self, sub_zero,
    Fin.sum_univ_four, partial_curvedUpperNormalExt_zero,
    partial_curvedUpperNormalExt_pos_idx x (Or.inl rfl),
    partial_curvedUpperNormalExt_pos_idx x (Or.inr (Or.inl rfl)),
    partial_curvedUpperNormalExt_pos_idx x (Or.inr (Or.inr rfl))]
  have hq_pos : 0 < qAux4 x := qAux4_pos x
  have hsqrt_pos : 0 < √(qAux4 x) := Real.sqrt_pos_of_pos hq_pos
  field_simp [hq_pos.ne', hsqrt_pos.ne']
  dsimp [qAux4, sAux4, rSq4]; ring

/-- Every point `x` on the upper boundary component `curvedUpperBoundary4` of `curvedSlabDomain4`
has strictly positive mean curvature `0 < meanCurvature curvedSlabDomain4 x`. -/
theorem curvedSlabDomain4_meanCurvature_pos :
    ∀ x ∈ curvedUpperBoundary4, 0 < meanCurvature curvedSlabDomain4 x := by
  intro x hx
  rw [curvedSlabDomain4_meanCurvature_upper hx]
  have hs : 1 ≤ sAux4 x := one_le_sAux4 x
  have hr : 0 ≤ rSq4 x := rSq4_nonneg x
  have hq : 0 < qAux4 x := qAux4_pos x
  exact div_pos (by nlinarith) (mul_pos hq (Real.sqrt_pos_of_pos hq))

/-- `curvedSlabDomain4` is mean convex (`IsMeanConvex curvedSlabDomain4`). -/
theorem curvedSlabDomain4_isMeanConvex : IsMeanConvex curvedSlabDomain4 := by
  rw [isMeanConvex_iff]
  intro x hx
  rw [frontier_curvedSlabDomain4] at hx
  rcases hx with hx0 | hxh
  · rw [curvedSlabDomain4_meanCurvature_lower hx0]
  · exact (curvedSlabDomain4_meanCurvature_pos x hxh).le

end Papers.arxiv_2605_16802
