module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.HilbertErosion
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Macbeath Ellipsoids via John's Theorem and Expansion-Containment

This module constructs the canonical maximum-volume inscribed ellipsoid (Macbeath ellipsoid)
`E^λ_K(x)` of a Macbeath region `M^1_K(x)` for `x ∈ int(K)` using `TauCeti`'s John ellipsoid
theorem (`TauCeti.exists_isMaxVolumeEllipsoid`), proves its uniqueness and exact bridge to
`Matrix.ellipsoid` from `CslibFrontier`, and establishes:
- Corollary 2.1 (`macbeath_ellipsoid_to_hilbert`, `macbeath-to-hilbert.cor`),
- Lemma 3.1 (`expansion_containment`, `exp-con.lem`),
- Corollary 3.1 (`expansion_containment_ellipsoid`, `exp-con-ellipse.lem`),
together with a parametric `κ`-approximate ellipsoid version reused by the constructive
real-RAM rounding algorithm in Section 4.

## Main definitions

* `Papers.arxiv_2607_28885.macbeathEllipsoid`
* `Papers.arxiv_2607_28885.macbeathPackingEllipsoid`
* `Papers.arxiv_2607_28885.macbeathCoveringEllipsoid`

## Main results

* `Papers.arxiv_2607_28885.macbeathEllipsoid_subset_macbeathRegion`
* `Papers.arxiv_2607_28885.macbeathRegion_subset_macbeathEllipsoid_sqrt`
* `Papers.arxiv_2607_28885.macbeathEllipsoid_isMaxVolume`
* `Papers.arxiv_2607_28885.macbeathEllipsoid_unique_maxVolume`
* `Papers.arxiv_2607_28885.macbeath_ellipsoid_to_hilbert`
* `Papers.arxiv_2607_28885.expansion_containment`
* `Papers.arxiv_2607_28885.expansion_containment_ellipsoid`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise Matrix MatrixOrder

/-! ### Helper Volume & Determinant Lemmas -/

private theorem volume_translate_image {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume ((fun v => x + v) '' s) = volume s := by
  have hpre : (fun v => x + v) '' s = (fun v => -x + v) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · intro hy; exact ⟨-x + y, hy, by abel_nf⟩
  rw [hpre, MeasureTheory.measure_preimage_add]

private theorem linearEquiv_det_mul_symm {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
      LinearMap.det (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
  rw [← LinearMap.det_comp]
  have : (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
      (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by
    ext u; simp
  rw [this, LinearMap.det_id]

private theorem linearEquiv_det_ne_zero {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (linearEquiv_det_mul_symm L)

private theorem linearEquiv_symm_det {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹ :=
  eq_inv_of_mul_eq_one_right (linearEquiv_det_mul_symm L)

/-! ### Minkowski Norm and John Ellipsoid for Centrally Symmetric Convex Bodies -/

/-- Internal bundle of a compact centrally symmetric convex body with `0` in its interior. -/
private structure SymConvexBody (d : ℕ) where
  carrier : Set (EuclideanSpace ℝ (Fin d))
  isCompact : IsCompact carrier
  convex : Convex ℝ carrier
  symm : ∀ v ∈ carrier, -v ∈ carrier
  zero_mem_interior : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior carrier

namespace SymConvexBody

private theorem zero_mem {d : ℕ} (B : SymConvexBody d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ B.carrier :=
  interior_subset B.zero_mem_interior

private theorem nhds_zero {d : ℕ} (B : SymConvexBody d) :
    B.carrier ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
  mem_interior_iff_mem_nhds.1 B.zero_mem_interior

private theorem absorbent {d : ℕ} (B : SymConvexBody d) : Absorbent ℝ B.carrier :=
  absorbent_nhds_zero (nhds_zero B)

private theorem balanced {d : ℕ} (B : SymConvexBody d) : Balanced ℝ B.carrier := by
  rintro r hr _ ⟨x, hx, rfl⟩
  rw [Real.norm_eq_abs] at hr
  have h1 : 0 ≤ (1 + r) / 2 := by linarith [neg_le_of_abs_le hr]
  have h2 : 0 ≤ (1 - r) / 2 := by linarith [le_of_abs_le hr]
  have hsum : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  have hcomb : ((1 + r) / 2) • x + ((1 - r) / 2) • (-x) = r • x := by module
  dsimp only
  rw [← hcomb]
  exact B.convex hx (B.symm x hx) h1 h2 hsum

private theorem isVonNBounded {d : ℕ} (B : SymConvexBody d) :
    Bornology.IsVonNBounded ℝ B.carrier :=
  B.isCompact.isVonNBounded ℝ

private theorem gauge_le_one_iff {d : ℕ} (B : SymConvexBody d)
    (v : EuclideanSpace ℝ (Fin d)) :
    gauge B.carrier v ≤ 1 ↔ v ∈ B.carrier := by
  rw [gauge_le_one_iff_mem_closure B.convex (nhds_zero B), B.isCompact.isClosed.closure_eq]

end SymConvexBody

/-- Type synonym of `EuclideanSpace ℝ (Fin d)` equipped with the Minkowski gauge norm of `B`. -/
private structure GaugePoint {d : ℕ} (B : SymConvexBody d) where
  val : EuclideanSpace ℝ (Fin d)

namespace GaugePoint

private theorem eq_of_val_eq {d : ℕ} {B : SymConvexBody d} {x y : GaugePoint B}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private local instance instAddCommGroupGaugePoint {d : ℕ} {B : SymConvexBody d} :
    AddCommGroup (GaugePoint B) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := eq_of_val_eq (add_assoc a.val b.val c.val)
  zero_add a := eq_of_val_eq (zero_add a.val)
  add_zero a := eq_of_val_eq (add_zero a.val)
  neg_add_cancel a := eq_of_val_eq (neg_add_cancel a.val)
  add_comm a b := eq_of_val_eq (add_comm a.val b.val)
  sub_eq_add_neg a b := eq_of_val_eq (sub_eq_add_neg a.val b.val)
  nsmul_zero a := eq_of_val_eq (zero_nsmul a.val)
  nsmul_succ n a := eq_of_val_eq (succ_nsmul a.val n)
  zsmul_zero' a := eq_of_val_eq (zero_zsmul a.val)
  zsmul_succ' n a := eq_of_val_eq (by change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
                                      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := eq_of_val_eq (by change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
                                     rw [negSucc_zsmul]; norm_cast)

private local instance instModuleRealGaugePoint {d : ℕ} {B : SymConvexBody d} :
    Module ℝ (GaugePoint B) where
  smul r x := ⟨r • x.val⟩
  one_smul x := eq_of_val_eq (one_smul ℝ x.val)
  mul_smul r s x := eq_of_val_eq (mul_smul r s x.val)
  smul_zero r := eq_of_val_eq (smul_zero r)
  smul_add r x y := eq_of_val_eq (smul_add r x.val y.val)
  add_smul r s x := eq_of_val_eq (add_smul r s x.val)
  zero_smul x := eq_of_val_eq (zero_smul ℝ x.val)

private noncomputable local instance instNormGaugePoint {d : ℕ} {B : SymConvexBody d} :
    Norm (GaugePoint B) where
  norm x := gauge B.carrier x.val

private theorem gaugeCore {d : ℕ} (B : SymConvexBody d) : NormedSpace.Core ℝ (GaugePoint B) where
  norm_nonneg x := gauge_nonneg x.val
  norm_smul c x := gauge_smul (SymConvexBody.balanced B) c x.val
  norm_triangle x y := gauge_add_le B.convex (SymConvexBody.absorbent B) x.val y.val
  norm_eq_zero_iff x := by
    change gauge B.carrier x.val = 0 ↔ x = ⟨0⟩
    rw [gauge_eq_zero (SymConvexBody.absorbent B) (SymConvexBody.isVonNBounded B)]
    exact ⟨fun h => eq_of_val_eq h, fun h => congrArg GaugePoint.val h⟩

private noncomputable local instance instNormedAddCommGroupGaugePoint {d : ℕ}
    {B : SymConvexBody d} : NormedAddCommGroup (GaugePoint B) :=
  NormedAddCommGroup.ofCore (gaugeCore B)

private noncomputable local instance instNormedSpaceRealGaugePoint {d : ℕ}
    {B : SymConvexBody d} : NormedSpace ℝ (GaugePoint B) :=
  NormedSpace.ofCore (gaugeCore B)

private def toEucLinearEquiv {d : ℕ} (B : SymConvexBody d) :
    GaugePoint B ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x.val
  invFun v := ⟨v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteDimensional {d : ℕ} (B : SymConvexBody d) :
    FiniteDimensional ℝ (GaugePoint B) :=
  LinearEquiv.finiteDimensional (toEucLinearEquiv B).symm

private theorem finrank_eq {d : ℕ} (B : SymConvexBody d) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ (GaugePoint B) :=
  (toEucLinearEquiv B).symm.finrank_eq

/-- John's theorem transferred to `EuclideanSpace ℝ (Fin d)` via `TauCeti.JohnEllipsoid`:
there exists a continuous linear equivalence `L` whose image of the unit Euclidean ball is a
maximum-volume inscribed ellipsoid of `B.carrier` with `B.carrier ⊆ √d • L(B(0, 1))`. -/
private theorem exists_john_equiv {d : ℕ} (B : SymConvexBody d) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      L '' Metric.closedBall 0 1 ⊆ B.carrier ∧
      B.carrier ⊆ (Real.sqrt d) • (L '' Metric.closedBall 0 1) ∧
      (∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        A '' Metric.closedBall 0 1 ⊆ B.carrier →
        |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
          |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|) := by
  have : FiniteDimensional ℝ (GaugePoint B) := finiteDimensional B
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin d)) (F := GaugePoint B) (finrank_eq B)
  let e : GaugePoint B ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (toEucLinearEquiv B).toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := T.trans e
  have hL_apply : ∀ u, L u = (T u).val := fun _ => rfl
  have hL_symm : ∀ v, L.symm v = T.symm ⟨v⟩ := fun _ => rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [hL_apply, ← SymConvexBody.gauge_le_one_iff B]
    change ‖T u‖ ≤ 1
    calc ‖T u‖ ≤ ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugePoint B)‖ * ‖u‖ :=
          (T : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugePoint B).le_opNorm u
      _ ≤ 1 * 1 := mul_le_mul hT.norm_le_one hu (norm_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  · intro v hv
    have hv_norm : ‖(⟨v⟩ : GaugePoint B)‖ ≤ 1 := by
      change gauge B.carrier v ≤ 1
      exact (SymConvexBody.gauge_le_one_iff B v).2 hv
    have hinv : ‖L.symm v‖ ≤ Real.sqrt d := by
      rw [hL_symm]
      have h1 := hT.norm_symm_le_sqrt_finrank
      rw [finrank_euclideanSpace_fin] at h1
      calc ‖T.symm ⟨v⟩‖ ≤ ‖(T.symm : GaugePoint B →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(⟨v⟩ : GaugePoint B)‖ :=
            (T.symm : GaugePoint B →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm ⟨v⟩
        _ ≤ Real.sqrt d * 1 := mul_le_mul h1 hv_norm (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt d := mul_one _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      exact ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩, by simp⟩
    · have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
      refine ⟨(Real.sqrt d)⁻¹ • v, ⟨(Real.sqrt d)⁻¹ • L.symm v, ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hsd.le)]
        exact (inv_mul_le_one₀ hsd).2 hinv
      · rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      · dsimp; rw [smul_smul, mul_inv_cancel₀ hsd.ne', one_smul]
  · intro A hA
    let S : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugePoint B :=
      (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugePoint B).comp A
    have hS : ‖S‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      rw [one_mul]
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hmem : A (‖u‖⁻¹ • u) ∈ B.carrier := by
        apply hA
        refine ⟨‖u‖⁻¹ • u, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hg : gauge B.carrier (A (‖u‖⁻¹ • u)) ≤ 1 :=
        (SymConvexBody.gauge_le_one_iff B _).2 hmem
      have hSu : ‖S u‖ = ‖u‖ * gauge B.carrier (A (‖u‖⁻¹ • u)) := by
        change gauge B.carrier (A u) = ‖u‖ * gauge B.carrier (A (‖u‖⁻¹ • u))
        rw [map_smul, gauge_smul (SymConvexBody.balanced B),
          Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hu_pos.ne', one_mul]
      rw [hSu]
      calc ‖u‖ * gauge B.carrier (A (‖u‖⁻¹ • u)) ≤ ‖u‖ * 1 := by gcongr
        _ = ‖u‖ := mul_one _
    have hdet := hT.norm_det_le_one S hS
    have hcomp : ((T.symm : GaugePoint B →L[ℝ] EuclideanSpace ℝ (Fin d)).comp S :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
          (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
      ext u; rfl
    change ‖LinearMap.det ((T.symm : GaugePoint B →L[ℝ] EuclideanSpace ℝ (Fin d)).comp S :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ 1 at hdet
    rw [hcomp, LinearMap.det_comp, Real.norm_eq_abs, abs_mul, linearEquiv_symm_det L,
      abs_inv] at hdet
    exact (inv_mul_le_one₀ (abs_pos.2 (linearEquiv_det_ne_zero L))).1 hdet

end GaugePoint

/-! ### Matrix Representation and Uniqueness of the Maximum-Volume Inscribed Ellipsoid -/

/-- Convert a linear map on `EuclideanSpace ℝ (Fin d)` to its standard-basis matrix. -/
private noncomputable def eucToMatrix {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
    (L.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap))

private theorem eucToMatrix_mulVec {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    (eucToMatrix L).mulVec (WithLp.ofLp u) = WithLp.ofLp (L u) := by
  unfold eucToMatrix
  set f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
      (L.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap)
  have h : (LinearMap.toMatrix' f).mulVec (WithLp.ofLp u) = f (WithLp.ofLp u) := by
    change Matrix.toLin' (LinearMap.toMatrix' f) (WithLp.ofLp u) = f (WithLp.ofLp u)
    rw [Matrix.toLin'_toMatrix']
  exact h

private theorem eucToMatrix_det {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (eucToMatrix L).det = LinearMap.det L := by
  unfold eucToMatrix
  rw [LinearMap.det_toMatrix']
  exact LinearMap.det_conj L (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))

private theorem eucToMatrix_comp {d : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    eucToMatrix (L₁.comp L₂) = eucToMatrix L₁ * eucToMatrix L₂ := by
  unfold eucToMatrix
  rw [← LinearMap.toMatrix'_mul]
  congr 1

private theorem eucToMatrix_one {d : ℕ} :
    eucToMatrix (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
  unfold eucToMatrix
  have : ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
      ((LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap)) = LinearMap.id := by
    ext u; simp
  rw [this, LinearMap.toMatrix'_id]

private theorem image_closedBall_eq_matrixEllipsoid {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    let M := eucToMatrix (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (fun u => c + L u) '' Metric.closedBall 0 1 =
      WithLp.toLp 2 '' Matrix.ellipsoid (M * Mᵀ) (WithLp.ofLp c) := by
  intro M
  have hMinv : M⁻¹ = eucToMatrix (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← eucToMatrix_comp]
    have : (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by
      ext u; simp
    rw [this, eucToMatrix_one]
  have hMMT_inv : (M * Mᵀ)⁻¹ = M⁻¹ᵀ * M⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨WithLp.ofLp (c + L u), ?_, rfl⟩
    rw [Matrix.mem_ellipsoid, hMMT_inv]
    have hdiff : WithLp.ofLp (c + L u) - WithLp.ofLp c = WithLp.ofLp (L u) := by
      ext i; simp
    rw [hdiff, ← Matrix.mulVec_mulVec, hMinv, eucToMatrix_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, eucToMatrix_mulVec]
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  · rintro ⟨w, hw, rfl⟩
    rw [Matrix.mem_ellipsoid, hMMT_inv] at hw
    set u : EuclideanSpace ℝ (Fin d) := L.symm (WithLp.toLp 2 w - c)
    refine ⟨u, ?_, by simp [u]⟩
    have hdiff : w - WithLp.ofLp c = WithLp.ofLp (WithLp.toLp 2 w - c) := by
      ext i; simp
    rw [hdiff, ← Matrix.mulVec_mulVec, hMinv, eucToMatrix_mulVec] at hw
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, eucToMatrix_mulVec] at hw
    have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [u, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hw
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg u]

private theorem posDef_eucToMatrix_mul_transpose {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let M := eucToMatrix (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (M * Mᵀ).PosDef := by
  intro M
  have hMdet : M.det ≠ 0 := by
    rw [eucToMatrix_det]; exact linearEquiv_det_ne_zero L
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose], ?_⟩
  intro x hx
  have hTx : Mᵀ.mulVec x ≠ 0 := by
    intro h0
    have hdetT : IsUnit Mᵀ.det := isUnit_iff_ne_zero.2 (by rwa [Matrix.det_transpose])
    have hx0 : x = 0 := by
      calc x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Mᵀ⁻¹ * Mᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdetT]
        _ = Mᵀ⁻¹ *ᵥ (Mᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hx hx0
  have hval : star x ⬝ᵥ (M * Mᵀ).mulVec x = (Mᵀ.mulVec x) ⬝ᵥ (Mᵀ.mulVec x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hval]
  have hne : ∃ i, (Mᵀ.mulVec x) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hTx (funext hall)
  rcases hne with ⟨i0, hi0⟩
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i0, Finset.mem_univ i0, mul_self_pos.2 hi0⟩

/-- Uniqueness of the maximum-volume origin-centered ellipsoid in a convex set `S`:
any two invertible linear maps `L₁, L₂` sending `B(0, 1)` into `S` and maximizing `|det|` have
the exact same image ellipsoid `L₁(B(0, 1)) = L₂(B(0, 1))`. -/
private theorem eq_image_closedBall_of_max_det {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ S)
    {L₁ L₂ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hsub₁ : L₁ '' Metric.closedBall 0 1 ⊆ S)
    (hsub₂ : L₂ '' Metric.closedBall 0 1 ⊆ S)
    (hmax₁ : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      A '' Metric.closedBall 0 1 ⊆ S →
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
        |LinearMap.det (L₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|)
    (hmax₂ : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      A '' Metric.closedBall 0 1 ⊆ S →
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
        |LinearMap.det (L₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|) :
    L₁ '' Metric.closedBall 0 1 = L₂ '' Metric.closedBall 0 1 := by
  let U : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := L₂.trans L₁.symm
  let M : Matrix (Fin d) (Fin d) ℝ := eucToMatrix (U : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  let A : Matrix (Fin d) (Fin d) ℝ := M * Mᵀ
  have hA_pd : A.PosDef := posDef_eucToMatrix_mul_transpose U
  have hdet_eq :
      |LinearMap.det (L₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| =
        |LinearMap.det (L₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| :=
    le_antisymm (hmax₂ L₁ hsub₁) (hmax₁ L₂ hsub₂)
  have hL₁_det : LinearMap.det (L₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) ≠ 0 :=
    linearEquiv_det_ne_zero L₁
  have hU_det : |M.det| = 1 := by
    rw [eucToMatrix_det]
    have hcomp : (U : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (L₁.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
          (L₂ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext u; rfl
    rw [hcomp, LinearMap.det_comp, abs_mul, linearEquiv_symm_det L₁, abs_inv, ← hdet_eq,
      inv_mul_cancel₀ (abs_pos.2 hL₁_det).ne']
  have hA_det : A.det = 1 := by
    dsimp [A]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs, hU_det, one_pow]
  set B : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hB_nn : 0 ≤ B := CFC.sqrt_nonneg A
  have hB_herm : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hB_nn).isHermitian
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg
  have hB_det : B.det = 1 := by
    have h1 := hA_pd.posSemidef.det_sqrt
    simpa [B, hA_det] using h1
  have hB_pd : B.PosDef := by
    have hpsd := Matrix.nonneg_iff_posSemidef.mp hB_nn
    rw [Matrix.PosSemidef.posDef_iff_det_ne_zero hpsd, hB_det]
    exact one_ne_zero
  let Blin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' B).comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)).toContinuousLinearMap
  have hB_mat : eucToMatrix (Blin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = B := by
    unfold eucToMatrix
    have : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
        ((Blin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).comp
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap) = Matrix.toLin' B := by
      ext u; rfl
    rw [this, LinearMap.toMatrix'_toLin']
  have hB_img : Blin '' Metric.closedBall 0 1 = U '' Metric.closedBall 0 1 := by
    have hBu : IsUnit B.det := by rw [hB_det]; exact isUnit_one
    let BequivLin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := Blin
        invFun := fun y => WithLp.toLp 2 (B⁻¹ *ᵥ WithLp.ofLp y)
        map_add' := Blin.map_add
        map_smul' := Blin.map_smul
        left_inv := fun u => by
          apply WithLp.ofLp_injective 2
          change B⁻¹ *ᵥ (B *ᵥ WithLp.ofLp u) = WithLp.ofLp u
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mulVec]
        right_inv := fun u => by
          apply WithLp.ofLp_injective 2
          change B *ᵥ (B⁻¹ *ᵥ WithLp.ofLp u) = WithLp.ofLp u
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec] }
    let Bequiv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      BequivLin.toContinuousLinearEquiv
    have h1 := image_closedBall_eq_matrixEllipsoid Bequiv 0
    have h2 := image_closedBall_eq_matrixEllipsoid U 0
    simp only [zero_add] at h1 h2
    have hB_eq : (Bequiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (Blin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext u; rfl
    have hBT : Bᵀ = B := hB_herm.isSymm.eq
    have hBBT : eucToMatrix (Bequiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) *
        (eucToMatrix (Bequiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _))ᵀ = A := by
      rw [hB_eq, hB_mat, hBT, hBB]
    change Bequiv '' Metric.closedBall 0 1 = U '' Metric.closedBall 0 1
    rw [h1, h2, hBBT]
  let Mid : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + Blin))
  let Lmid : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp Mid
  have hLmid_sub : Lmid '' Metric.closedBall 0 1 ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : L₁ u ∈ S := hsub₁ ⟨u, hu, rfl⟩
    have h2 : L₁ (Blin u) ∈ S := by
      have hBU : Blin u ∈ U '' Metric.closedBall 0 1 := hB_img ▸ ⟨u, hu, rfl⟩
      rcases hBU with ⟨w, hw, hwu⟩
      have : L₁ (Blin u) = L₂ w := by rw [← hwu]; simp [U]
      rw [this]; exact hsub₂ ⟨w, hw, rfl⟩
    have heq : Lmid u = (1 / 2 : ℝ) • L₁ u + (1 / 2 : ℝ) • L₁ (Blin u) := by
      simp [Lmid, Mid]
    rw [heq]
    exact hconv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_det_le : |LinearMap.det (Mid : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| ≤ 1 := by
    have h := hmax₁ Lmid hLmid_sub
    have hcomp : (Lmid : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (L₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
          (Mid : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext u; rfl
    rw [hcomp, LinearMap.det_comp, abs_mul] at h
    exact le_of_mul_le_mul_left (by simpa using h) (abs_pos.2 hL₁_det)
  let μ : Fin d → ℝ := hB_herm.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := hB_pd.eigenvalues_pos
  have hMid_mat : eucToMatrix (Mid : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) =
      (1 / 2 : ℝ) • (1 + B) := by
    unfold eucToMatrix
    have : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
        ((Mid : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).comp
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap) =
        Matrix.toLin' ((1 / 2 : ℝ) • (1 + B)) := by
      ext u i
      simp [Mid, Blin, Pi.single_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  have hspec := hB_herm.spectral_theorem
  let Q : Matrix (Fin d) (Fin d) ℝ := (hB_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQQ : Q * star Q = 1 := Unitary.coe_mul_star_self hB_herm.eigenvectorUnitary
  have hB_diag : B = Q * Matrix.diagonal μ * star Q := by
    simpa [Q, μ, Unitary.conjStarAlgAut_apply] using hspec
  have hMid_diag : (1 / 2 : ℝ) • (1 + B) =
      Q * Matrix.diagonal (fun i => (1 + μ i) / 2) * star Q := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Q * (1 : Matrix (Fin d) (Fin d) ℝ) * star Q := by
      rw [Matrix.mul_one, hQQ]
    have hdiag : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.diagonal μ) =
        Matrix.diagonal (fun i => (1 + μ i) / 2) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]; ring
      · simp [Matrix.diagonal, hij]
    calc (1 / 2 : ℝ) • (1 + B)
        = (1 / 2 : ℝ) • (Q * 1 * star Q + Q * Matrix.diagonal μ * star Q) := by
            rw [hB_diag, ← h1]
      _ = (1 / 2 : ℝ) • (Q * (1 + Matrix.diagonal μ) * star Q) := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = Q * ((1 / 2 : ℝ) • (1 + Matrix.diagonal μ)) * star Q := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = Q * Matrix.diagonal (fun i => (1 + μ i) / 2) * star Q := by rw [hdiag]
  have hdet_Q : Q.det * (star Q).det = 1 := by
    rw [← Matrix.det_mul, hQQ, Matrix.det_one]
  have hprod_μ : ∏ i : Fin d, μ i = 1 := by
    have := congrArg Matrix.det hB_diag
    rw [hB_det, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_Q, one_mul,
      Matrix.det_diagonal] at this
    exact this.symm
  have hdet_mid_eq : ((1 / 2 : ℝ) • (1 + B)).det = ∏ i : Fin d, (1 + μ i) / 2 := by
    rw [hMid_diag, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_Q, one_mul,
      Matrix.det_diagonal]
  have hprod_le : ∏ i : Fin d, (1 + μ i) / 2 ≤ 1 := by
    have hnn : 0 ≤ ∏ i : Fin d, (1 + μ i) / 2 :=
      Finset.prod_nonneg fun i _ => by linarith [hμ_pos i]
    rw [← eucToMatrix_det, hMid_mat, hdet_mid_eq, abs_of_nonneg hnn] at hmid_det_le
    exact hmid_det_le
  have hprod_sqrt : ∏ i : Fin d, Real.sqrt (μ i) = 1 := by
    have hsq : (∏ i : Fin d, Real.sqrt (μ i)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      calc ∏ i : Fin d, Real.sqrt (μ i) ^ 2 = ∏ i : Fin d, μ i :=
            Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hμ_pos i).le
        _ = 1 := hprod_μ
    have hnn : 0 ≤ ∏ i : Fin d, Real.sqrt (μ i) :=
      Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    nlinarith
  have hμ_eq_one : ∀ i : Fin d, μ i = 1 := by
    intro i
    have hle_each : ∀ j : Fin d, Real.sqrt (μ j) ≤ (1 + μ j) / 2 := fun j => by
      nlinarith [sq_nonneg (Real.sqrt (μ j) - 1), Real.sq_sqrt (hμ_pos j).le]
    have hprod_ge : 1 ≤ ∏ j : Fin d, (1 + μ j) / 2 :=
      calc (1 : ℝ) = ∏ j : Fin d, Real.sqrt (μ j) := hprod_sqrt.symm
        _ ≤ ∏ j : Fin d, (1 + μ j) / 2 :=
          Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hle_each j)
    have hprod_eq : ∏ j : Fin d, Real.sqrt (μ j) = ∏ j : Fin d, (1 + μ j) / 2 := by
      rw [hprod_sqrt]; exact le_antisymm hprod_ge hprod_le
    have heq_i : Real.sqrt (μ i) = (1 + μ i) / 2 := by
      by_contra hne
      have hlt_i : Real.sqrt (μ i) < (1 + μ i) / 2 := lt_of_le_of_ne (hle_each i) hne
      have hlt_prod : ∏ j : Fin d, Real.sqrt (μ j) < ∏ j : Fin d, (1 + μ j) / 2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase i, Real.sqrt (μ j) :=
          Finset.prod_pos fun j _ => Real.sqrt_pos.2 (hμ_pos j)
        have hle_rest : ∏ j ∈ Finset.univ.erase i, Real.sqrt (μ j) ≤
            ∏ j ∈ Finset.univ.erase i, (1 + μ j) / 2 :=
          Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hle_each j)
        nlinarith [Real.sqrt_nonneg (μ i)]
      exact hlt_prod.ne hprod_eq
    have hsq1 : (Real.sqrt (μ i) - 1) ^ 2 = 0 := by
      nlinarith [Real.sq_sqrt (hμ_pos i).le]
    have hsqrt1 : Real.sqrt (μ i) = 1 := by nlinarith
    have := Real.sq_sqrt (hμ_pos i).le
    rw [hsqrt1] at this; linarith
  have hB_one : B = 1 := by
    rw [hB_diag]
    have : Matrix.diagonal μ = 1 := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply, hμ_eq_one]
    rw [this, Matrix.mul_one, hQQ]
  have hA_one : A = 1 := by rw [← hBB, hB_one, Matrix.mul_one]
  have hU_img : U '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    have h1 := image_closedBall_eq_matrixEllipsoid U 0
    simp only [zero_add] at h1
    change U '' Metric.closedBall 0 1 = _ at h1
    rw [h1]
    change WithLp.toLp 2 '' Matrix.ellipsoid A 0 = Metric.closedBall 0 1
    rw [hA_one, Matrix.ellipsoid_one_zero]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨WithLp.ofLp y, hy, rfl⟩
  calc L₁ '' Metric.closedBall 0 1
      = L₁ '' (U '' Metric.closedBall 0 1) := by rw [hU_img]
    _ = (L₁ ∘ U) '' Metric.closedBall 0 1 := (Set.image_comp _ _ _).symm
    _ = L₂ '' Metric.closedBall 0 1 := by
        congr 1; ext u; simp [U]

/-! ### Canonical Macbeath Ellipsoid Definition and Core Properties -/

/-- Helper constructing the `SymConvexBody` `(K - x) ∩ (x - K)` for `x ∈ int(K)`. -/
private def macbeathSymBody {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) : SymConvexBody d where
  carrier := { v | x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) }
  isCompact := by
    have heq : { v | x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) } =
        ((fun k => k - x) '' (K : Set _)) ∩ ((fun k => x - k) '' (K : Set _)) := by
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x + v, h1, by simp⟩, ⟨x - v, h2, by simp⟩⟩
      · rintro ⟨⟨k1, hk1, h1⟩, ⟨k2, hk2, h2⟩⟩
        dsimp at h1 h2
        exact ⟨by have : x + v = k1 := by rw [← h1]; abel
                  rwa [this],
               by have : x - v = k2 := by rw [← h2]; abel
                  rwa [this]⟩
    rw [heq]
    exact (K.isCompact.image (continuous_id.sub continuous_const)).inter_right
      (K.isCompact.image (continuous_const.sub continuous_id)).isClosed
  convex := by
    rintro v₁ ⟨h1a, h1b⟩ v₂ ⟨h2a, h2b⟩ a b ha hb hab
    constructor
    · have : x + (a • v₁ + b • v₂) = a • (x + v₁) + b • (x + v₂) := by
        calc x + (a • v₁ + b • v₂) = (a + b) • x + (a • v₁ + b • v₂) := by rw [hab, one_smul]
          _ = a • (x + v₁) + b • (x + v₂) := by module
      rw [this]; exact K.convex h1a h2a ha hb hab
    · have : x - (a • v₁ + b • v₂) = a • (x - v₁) + b • (x - v₂) := by
        calc x - (a • v₁ + b • v₂) = (a + b) • x - (a • v₁ + b • v₂) := by rw [hab, one_smul]
          _ = a • (x - v₁) + b • (x - v₂) := by module
      rw [this]; exact K.convex h1b h2b ha hb hab
  symm v hv := ⟨by simpa [sub_eq_add_neg] using hv.2, by simpa using hv.1⟩
  zero_mem_interior := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    refine mem_interior.2 ⟨Metric.ball 0 r, ?_, isOpen_ball, Metric.mem_ball_self hr⟩
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    constructor
    · apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
    · apply hball; rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv

/-- Choice of John linear equivalence for `M^1_K(x) - x` when `x ∈ int(K)`. -/
private noncomputable def macbeathJohnMap {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Classical.choose (GaugePoint.exists_john_equiv (macbeathSymBody K hx))

private theorem macbeathJohnMap_spec {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) :
    let L := macbeathJohnMap K hx
    let S := (macbeathSymBody K hx).carrier
    L '' Metric.closedBall 0 1 ⊆ S ∧
    S ⊆ (Real.sqrt d) • (L '' Metric.closedBall 0 1) ∧
    (∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      A '' Metric.closedBall 0 1 ⊆ S →
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|) :=
  Classical.choose_spec (GaugePoint.exists_john_equiv (macbeathSymBody K hx))

/-- The `λ`-scaled Macbeath ellipsoid `E^λ_K(x)` centered at `x`: for `x ∈ int(K)`, the
`λ`-scaling about `x` of the unique maximum-volume inscribed ellipsoid of `M^1_K(x)` (equivalently
the maximum-volume ellipsoid centered at `x` inside `K`). -/
noncomputable def macbeathEllipsoid {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if hx : x ∈ interior (K : Set _) then
    (fun u => x + lam • (macbeathJohnMap K hx u)) '' Metric.closedBall 0 1
  else
    macbeathRegion K lam x

/-- The packing Macbeath ellipsoid `E''(x) = E^{λ_p}(x)` (`λ_p = 1/(8√d)`). -/
noncomputable abbrev macbeathPackingEllipsoid {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  macbeathEllipsoid K (lambdaP d) x

/-- The covering Macbeath ellipsoid `E'(x) = E^{λ_c}(x)` (`λ_c = 1/2`). -/
noncomputable abbrev macbeathCoveringEllipsoid {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  macbeathEllipsoid K lambdaC x

private theorem macbeathEllipsoid_of_mem_interior {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (K : Set _)) (lam : ℝ) :
    macbeathEllipsoid K lam x =
      (fun u => x + lam • (macbeathJohnMap K hx u)) '' Metric.closedBall 0 1 := by
  classical
  unfold macbeathEllipsoid
  exact dite_eq_left_of_eq_true (eq_true hx)

/-- Existence of the John linear equivalence `L` realizing `E^λ_K(x) = x + λ L(B(0, 1))`
and sandwiching the centered Macbeath region `M^1_K(x) - x` within factor `√d`. -/
theorem exists_macbeath_john_equiv {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ lam : ℝ, macbeathEllipsoid K lam x =
        (fun u => x + lam • L u) '' Metric.closedBall 0 1) ∧
      L '' Metric.closedBall 0 1 ⊆ { v | x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) } ∧
      { v | x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) } ⊆
        (Real.sqrt d) • (L '' Metric.closedBall 0 1) :=
  ⟨macbeathJohnMap K hx, fun lam => macbeathEllipsoid_of_mem_interior hx lam,
    (macbeathJohnMap_spec K hx).1, (macbeathJohnMap_spec K hx).2.1⟩

theorem center_mem_macbeathEllipsoid {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (lam : ℝ) :
    x ∈ macbeathEllipsoid K lam x := by
  classical
  unfold macbeathEllipsoid
  split_ifs with h
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  · exact center_mem_macbeathRegion hx lam

theorem macbeathEllipsoid_subset_macbeathRegion {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    macbeathEllipsoid K lam x ⊆ macbeathRegion K lam x := by
  classical
  unfold macbeathEllipsoid
  split_ifs with hx
  · rintro _ ⟨u, hu, rfl⟩
    have hsub := (macbeathJohnMap_spec K hx).1
    have hmem : macbeathJohnMap K hx u ∈ (macbeathSymBody K hx).carrier :=
      hsub ⟨u, hu, rfl⟩
    exact mem_macbeathRegion_iff.2 ⟨macbeathJohnMap K hx u, hmem.1, hmem.2, rfl⟩
  · exact Subset.rfl

theorem macbeathRegion_subset_macbeathEllipsoid_sqrt {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) :
    macbeathRegion K lam x ⊆ macbeathEllipsoid K (lam * Real.sqrt d) x := by
  rintro y hy
  rcases mem_macbeathRegion_iff.1 hy with ⟨v, h1, h2, rfl⟩
  rw [macbeathEllipsoid_of_mem_interior hx]
  have hcov := (macbeathJohnMap_spec K hx).2.1
  have hv : v ∈ (Real.sqrt d) • (macbeathJohnMap K hx '' Metric.closedBall 0 1) :=
    hcov ⟨h1, h2⟩
  rcases hv with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨u, hu, ?_⟩
  simp [smul_smul]

theorem macbeathEllipsoid_mono {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) :
    macbeathEllipsoid K lam₁ x ⊆ macbeathEllipsoid K lam₂ x := by
  classical
  unfold macbeathEllipsoid
  split_ifs with hint
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le (h0.trans hle) with h2zero | h2pos
    · have h1zero : lam₁ = 0 := le_antisymm (hle.trans h2zero.symm.le) h0
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [h1zero]⟩
    · refine ⟨(lam₁ / lam₂) • u, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0 h2pos.le)]
        calc (lam₁ / lam₂) * ‖u‖ ≤ 1 * 1 :=
              mul_le_mul ((div_le_one h2pos).2 hle) hu (norm_nonneg u) zero_le_one
          _ = 1 := one_mul 1
      · dsimp only
        rw [map_smul, smul_smul, mul_div_cancel₀ _ h2pos.ne']
  · exact macbeathRegion_mono h0 hle hx

theorem convex_macbeathEllipsoid {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (macbeathEllipsoid K lam x) := by
  classical
  unfold macbeathEllipsoid
  split_ifs with hx
  · have hlin : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      convex_closedBall 0 1
    let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun u => x + lam • (macbeathJohnMap K hx u)
        linear := lam • (macbeathJohnMap K hx : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
        map_vadd' := fun p v => by simp [vadd_eq_add, map_add, smul_add]; abel }
    exact hlin.affine_image f
  · exact convex_macbeathRegion K lam x

theorem isCompact_macbeathEllipsoid {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (macbeathEllipsoid K lam x) := by
  classical
  unfold macbeathEllipsoid
  split_ifs with hx
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
      (continuous_const.add (continuous_const_smul lam |>.comp (macbeathJohnMap K hx).continuous))
  · exact isCompact_macbeathRegion K lam x

/-- Any origin-centered ellipsoid `x + A(B(0, 1))` lies in `K` iff it lies in `M^1_K(x)`. -/
theorem ellipsoid_subset_iff_subset_macbeathRegion {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (fun u => x + A u) '' Metric.closedBall 0 1 ⊆ (K : Set _) ↔
      (fun u => x + A u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K 1 x := by
  constructor
  · rintro hsub _ ⟨u, hu, rfl⟩
    have hmem1 : x + A u ∈ (K : Set _) := hsub ⟨u, hu, rfl⟩
    refine mem_macbeathRegion_iff.2 ⟨A u, hmem1, ?_, by simp⟩
    have hneg : -u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hmem : x + A (-u) ∈ (K : Set _) := hsub ⟨-u, hneg, rfl⟩
    simpa [map_neg, sub_eq_add_neg] using hmem
  · intro hsub _ hy
    rcases mem_macbeathRegion_iff.1 (hsub hy) with ⟨v, h1, _, rfl⟩
    simpa using h1

private theorem volume_affine_image_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    volume ((fun u => x + f u) '' Metric.closedBall 0 1) =
      ENNReal.ofReal |LinearMap.det f| *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have himg : (fun u => x + f u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (f '' Metric.closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨f u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [himg, volume_translate_image,
    Measure.addHaar_image_linearMap volume f (Metric.closedBall 0 1)]

/-- **Volume maximality**: for `x ∈ int(K)`, `E^1_K(x)` maximizes Lebesgue volume among all
ellipsoids centered at `x` contained in `K` (equivalently in `M^1_K(x)`). -/
theorem macbeathEllipsoid_isMaxVolume {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : (fun u => x + A u) '' Metric.closedBall 0 1 ⊆ (K : Set _)) :
    volume ((fun u => x + A u) '' Metric.closedBall 0 1) ≤ volume (macbeathEllipsoid K 1 x) := by
  have hA' : A '' Metric.closedBall 0 1 ⊆ (macbeathSymBody K hx).carrier := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : x + A u ∈ (K : Set _) := hA ⟨u, hu, rfl⟩
    have hneg : -u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have h2 : x - A u ∈ (K : Set _) := by
      have hm : x + A (-u) ∈ (K : Set _) := hA ⟨-u, hneg, rfl⟩
      simpa [map_neg, sub_eq_add_neg] using hm
    exact ⟨h1, h2⟩
  have hdet := (macbeathJohnMap_spec K hx).2.2 A hA'
  rw [macbeathEllipsoid_of_mem_interior hx]
  have h1 : (fun u => x + (1 : ℝ) • macbeathJohnMap K hx u) =
      fun u => x + (macbeathJohnMap K hx : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) u := by
    ext u; simp
  rw [h1]
  have hAeq : (fun u => x + A u) =
      fun u => x + (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) u := rfl
  rw [hAeq, volume_affine_image_closedBall x (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _),
    volume_affine_image_closedBall x (macbeathJohnMap K hx : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)]
  gcongr

/-- **Uniqueness of the Macbeath ellipsoid**: any invertible ellipsoid centered at `x ∈ int(K)`
contained in `K` that achieves maximal volume equals `E^1_K(x)`. -/
theorem macbeathEllipsoid_unique_maxVolume {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hL : (fun u => x + L u) '' Metric.closedBall 0 1 ⊆ (K : Set _))
    (hmax : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (fun u => x + A u) '' Metric.closedBall 0 1 ⊆ (K : Set _) →
      volume ((fun u => x + A u) '' Metric.closedBall 0 1) ≤
        volume ((fun u => x + L u) '' Metric.closedBall 0 1)) :
    (fun u => x + L u) '' Metric.closedBall 0 1 = macbeathEllipsoid K 1 x := by
  have hS_sub (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      A '' Metric.closedBall 0 1 ⊆ (macbeathSymBody K hx).carrier ↔
        (fun u => x + A u) '' Metric.closedBall 0 1 ⊆ (K : Set _) := by
    constructor
    · rintro h _ ⟨u, hu, rfl⟩; exact (h ⟨u, hu, rfl⟩).1
    · rintro h _ ⟨u, hu, rfl⟩
      have hneg : -u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hm : x + A (-u) ∈ (K : Set _) := h ⟨-u, hneg, rfl⟩
      exact ⟨h ⟨u, hu, rfl⟩, by simpa [map_neg, sub_eq_add_neg] using hm⟩
  have hmax_det : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      A '' Metric.closedBall 0 1 ⊆ (macbeathSymBody K hx).carrier →
      |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| ≤
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| := by
    intro A hA
    have hvol := hmax A ((hS_sub A).1 hA)
    have hAeq : (fun u => x + A u) = fun u => x + (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) u := rfl
    have hLeq : (fun u => x + L u) = fun u => x + (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) u := rfl
    rw [hAeq, hLeq, volume_affine_image_closedBall, volume_affine_image_closedBall] at hvol
    have hball_pos : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    have hball_top : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    have hof : ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| ≤
        ENNReal.ofReal |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| :=
      (ENNReal.mul_le_mul_iff_left hball_pos hball_top).1 hvol
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hof
  have heq_origin := eq_image_closedBall_of_max_det (macbeathSymBody K hx).convex
    ((hS_sub (L : EuclideanSpace ℝ (Fin d) →L[ℝ] _)).2 hL)
    (macbeathJohnMap_spec K hx).1
    hmax_det
    (macbeathJohnMap_spec K hx).2.2
  rw [macbeathEllipsoid_of_mem_interior hx]
  have h1 : (fun u => x + L u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (L '' Metric.closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨L u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have h2 : (fun u => x + (1 : ℝ) • macbeathJohnMap K hx u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (macbeathJohnMap K hx '' Metric.closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨macbeathJohnMap K hx u, ⟨u, hu, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by simp⟩
  rw [h1, h2, heq_origin]

/-- Bridge to `CslibFrontier`: for `x ∈ int(K)` and `λ > 0`, `E^λ_K(x)` is a positive-definite
`Matrix.ellipsoid` centered at `x`. -/
theorem exists_posDef_matrixEllipsoid_macbeathEllipsoid {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (K : Set _)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef ∧
      macbeathEllipsoid K lam x = WithLp.toLp 2 '' Matrix.ellipsoid A (WithLp.ofLp x) := by
  let scaleEquiv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) lam hlam.ne').toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (macbeathJohnMap K hx).trans scaleEquiv
  let M : Matrix (Fin d) (Fin d) ℝ := eucToMatrix (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  refine ⟨M * Mᵀ, posDef_eucToMatrix_mul_transpose L, ?_⟩
  have h := image_closedBall_eq_matrixEllipsoid L x
  rw [macbeathEllipsoid_of_mem_interior hx]
  simpa [L, scaleEquiv, M] using h

/-- Volume scaling for Macbeath ellipsoids:
`vol(E^λ_K(x)) = λ^d · vol(E^1_K(x))` for `λ ≥ 0` and `x ∈ int(K)`. -/
theorem volume_macbeathEllipsoid_scale {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) {lam : ℝ} (hlam : 0 ≤ lam) :
    volume (macbeathEllipsoid K lam x) =
      ENNReal.ofReal (lam ^ d) * volume (macbeathEllipsoid K 1 x) := by
  rw [macbeathEllipsoid_of_mem_interior hx, macbeathEllipsoid_of_mem_interior hx]
  have h1 : (fun u => x + lam • macbeathJohnMap K hx u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (lam • (macbeathJohnMap K hx '' Metric.closedBall 0 1)) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨lam • macbeathJohnMap K hx u, ⟨macbeathJohnMap K hx u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
  have h2 : (fun u => x + (1 : ℝ) • macbeathJohnMap K hx u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (macbeathJohnMap K hx '' Metric.closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨macbeathJohnMap K hx u, ⟨u, hu, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by simp⟩
  rw [h1, h2, volume_translate_image, volume_translate_image,
    Measure.addHaar_smul_of_nonneg volume hlam, finrank_euclideanSpace_fin]

theorem volume_macbeathEllipsoid_pos {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) {lam : ℝ} (hlam : 0 < lam) :
    0 < volume (macbeathEllipsoid K lam x) := by
  rw [volume_macbeathEllipsoid_scale hx hlam.le]
  have h1 : volume (macbeathEllipsoid K 1 x) =
      ENNReal.ofReal |LinearMap.det (macbeathJohnMap K hx :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [macbeathEllipsoid_of_mem_interior hx]
    have heq : (fun u => x + (1 : ℝ) • macbeathJohnMap K hx u) =
        fun u => x + (macbeathJohnMap K hx : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) u := by
      ext u; simp
    rw [heq, volume_affine_image_closedBall]
  rw [h1]
  have hdet : LinearMap.det (macbeathJohnMap K hx : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) ≠ 0 :=
    linearEquiv_det_ne_zero (macbeathJohnMap K hx)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (pow_pos hlam d)).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (abs_pos.2 hdet)).ne'
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne').ne'

theorem volume_macbeathEllipsoid_lt_top {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    volume (macbeathEllipsoid K lam x) < ⊤ :=
  (isCompact_macbeathEllipsoid K lam x).measure_lt_top

/-- **Corollary 2.1 (`macbeath-to-hilbert.cor`)**: For any convex body `K ⊆ ℝᵈ`, any `x ∈ int(K)`,
and any `0 ≤ λ < 1`,
`B_K(x, (1/2) ln (1 + λ/√d)) ⊆ E^λ_K(x) ⊆ B_K(x, (1/2) ln ((1 + λ)/(1 - λ)))`. -/
theorem macbeath_ellipsoid_to_hilbert {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    hilbertBall K x ((1 / 2) * Real.log (1 + lam / Real.sqrt d)) ⊆ macbeathEllipsoid K lam x ∧
      macbeathEllipsoid K lam x ⊆
        hilbertBall K x ((1 / 2) * Real.log ((1 + lam) / (1 - lam))) := by
  constructor
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · intro y _
      have hyx : y = x := Subsingleton.elim y x
      subst hyx
      exact center_mem_macbeathEllipsoid (interior_subset hx) lam
    · have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hsd_pos : 0 < Real.sqrt d := lt_of_lt_of_le zero_lt_one hsd_ge1
      have hratio0 : 0 ≤ lam / Real.sqrt d := div_nonneg hlam0 hsd_pos.le
      have hratio1 : lam / Real.sqrt d < 1 :=
        (div_le_self hlam0 hsd_ge1).trans_lt hlam1
      have h1 := (macbeath_to_hilbert hx hratio0 hratio1).1
      have h2 := macbeathRegion_subset_macbeathEllipsoid_sqrt (lam / Real.sqrt d) hx
      rw [div_mul_cancel₀ _ hsd_pos.ne'] at h2
      exact h1.trans h2
  · exact (macbeathEllipsoid_subset_macbeathRegion lam x).trans
      (macbeath_to_hilbert hx hlam0 hlam1).2

/-! ### Section 3.1: Expansion-Containment -/

/-- Helper 1 for Lemma 3.1: negative side `x - (βλ)⁻¹ • (v - x) ∈ K`. -/
private theorem expansion_containment_neg_side {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam α : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hα : 0 ≤ α)
    {x y k1 k2 k3 uv : EuclideanSpace ℝ (Fin d)}
    (hk1 : k1 ∈ (K : Set _)) (hk2 : k2 ∈ (K : Set _)) (hk3 : k3 ∈ (K : Set _))
    (hk3_eq : k3 = y - uv)
    (hy_eq1 : y = ((1 + lam) / (1 - lam)) • x - (lam / (1 - lam)) • (k1 + k2)) :
    let β := (2 + α * (1 + lam)) / (1 - lam)
    x - (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) ∈ (K : Set _) := by
  intro β
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  have hden : 0 < 2 + α * (1 + lam) := by nlinarith
  have hβ_pos : 0 < β := div_pos hden h1mlam
  have hβlam_pos : 0 < β * lam := mul_pos hβ_pos hlam0
  set w1 : ℝ := (1 + α * lam) / (2 + α * (1 + lam))
  set w3 : ℝ := α * (1 - lam) / (2 + α * (1 + lam))
  have hw1 : 0 ≤ w1 := div_nonneg (by nlinarith) hden.le
  have hw3 : 0 ≤ w3 := div_nonneg (mul_nonneg hα h1mlam.le) hden.le
  have hw_sum : 2 * w1 + w3 = 1 := by
    dsimp [w1, w3]; field_simp [hden.ne']; ring
  have hcomb_mem : w1 • k1 + w1 • k2 + w3 • k3 ∈ (K : Set _) := by
    have h12 : (1 / 2 : ℝ) • k1 + (1 / 2 : ℝ) • k2 ∈ (K : Set _) :=
      K.convex hk1 hk2 (by norm_num) (by norm_num) (by norm_num)
    have hmem := K.convex h12 hk3 (by linarith) hw3 hw_sum
    have heq : (2 * w1) • ((1 / 2 : ℝ) • k1 + (1 / 2 : ℝ) • k2) + w3 • k3 =
        w1 • k1 + w1 • k2 + w3 • k3 := by module
    rwa [heq] at hmem
  have hv_eq : y + (α * lam) • uv =
      (1 + β * lam) • x - (β * lam) • (w1 • k1 + w1 • k2 + w3 • k3) := by
    have hstep : y + (α * lam) • uv = (1 + α * lam) • y - (α * lam) • k3 := by
      rw [hk3_eq]; module
    rw [hstep, hy_eq1]
    have hc1 : (1 + α * lam) * ((1 + lam) / (1 - lam)) = 1 + β * lam := by
      dsimp [β]; field_simp [h1mlam.ne']; ring
    have hc2 : (1 + α * lam) * (lam / (1 - lam)) = (β * lam) * w1 := by
      dsimp [β, w1]; field_simp [h1mlam.ne', hden.ne']
    have hc3 : α * lam = (β * lam) * w3 := by
      dsimp [β, w3]; field_simp [h1mlam.ne', hden.ne']
    rw [smul_sub, smul_smul, smul_smul, hc1, hc2, hc3]
    module
  have htarget : x - (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) =
      w1 • k1 + w1 • k2 + w3 • k3 := by
    rw [hv_eq]
    have hdiff : (1 + β * lam) • x - (β * lam) • (w1 • k1 + w1 • k2 + w3 • k3) - x =
        (β * lam) • (x - (w1 • k1 + w1 • k2 + w3 • k3)) := by module
    rw [hdiff, smul_smul, inv_mul_cancel₀ hβlam_pos.ne', one_smul]
    abel
  rw [htarget]
  exact hcomb_mem

/-- Helper 2 for Lemma 3.1: positive side when `α * lam ≤ 1`. -/
private theorem expansion_containment_pos_le {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam α : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hα : 0 ≤ α) (hαl : α * lam ≤ 1)
    {x y k1' k2' k3' uv : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (K : Set _)) (hk1' : k1' ∈ (K : Set _)) (hk2' : k2' ∈ (K : Set _))
    (hk3' : k3' ∈ (K : Set _)) (hk3'_eq : k3' = y + uv)
    (hy_eq2 : y = ((1 - lam) / (1 + lam)) • x + (lam / (1 + lam)) • (k1' + k2')) :
    let β := (2 + α * (1 + lam)) / (1 - lam)
    x + (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) ∈ (K : Set _) := by
  intro β
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  have h1plam : 0 < 1 + lam := by linarith
  have hden : 0 < 2 + α * (1 + lam) := by nlinarith
  have hβ_pos : 0 < β := div_pos hden h1mlam
  have hβlam_pos : 0 < β * lam := mul_pos hβ_pos hlam0
  have h1m : 0 ≤ 1 - α * lam := sub_nonneg.2 hαl
  set g1 : ℝ := (1 - α * lam) * (lam / (1 + lam)) / (β * lam)
  set g3 : ℝ := (α * lam) / (β * lam)
  set gx : ℝ := 1 - 2 * g1 - g3
  have hg1 : 0 ≤ g1 := div_nonneg (mul_nonneg h1m (div_nonneg hlam0.le h1plam.le)) hβlam_pos.le
  have hg3 : 0 ≤ g3 := div_nonneg (mul_nonneg hα hlam0.le) hβlam_pos.le
  have hgx : 0 ≤ gx := by
    have hsum_le : 2 * g1 + g3 ≤ 1 := by
      have heq : 2 * g1 + g3 =
          (2 * (1 - α * lam) * (1 - lam) + α * (1 - lam) * (1 + lam)) /
            ((2 + α * (1 + lam)) * (1 + lam)) := by
        dsimp [g1, g3, β]
        field_simp [h1mlam.ne', h1plam.ne', hlam0.ne', hden.ne']
      rw [heq, div_le_one (by nlinarith)]
      nlinarith
    dsimp [gx]; linarith
  have hcomb_mem : g1 • k1' + g1 • k2' + g3 • k3' + gx • x ∈ (K : Set _) := by
    have h12 : (1 / 2 : ℝ) • k1' + (1 / 2 : ℝ) • k2' ∈ (K : Set _) :=
      K.convex hk1' hk2' (by norm_num) (by norm_num) (by norm_num)
    have hsum_a : 0 ≤ 2 * g1 + g3 := by linarith
    rcases eq_or_lt_of_le hsum_a with ha0 | ha_pos
    · have hg1_0 : g1 = 0 := by linarith
      have hg3_0 : g3 = 0 := by linarith
      have hgx_1 : gx = 1 := by dsimp [gx]; linarith
      simpa [hg1_0, hg3_0, hgx_1] using hx
    · have h123 : ((2 * g1) / (2 * g1 + g3)) • ((1 / 2 : ℝ) • k1' + (1 / 2 : ℝ) • k2') +
          (g3 / (2 * g1 + g3)) • k3' ∈ (K : Set _) :=
        K.convex h12 hk3' (div_nonneg (by linarith) ha_pos.le) (div_nonneg hg3 ha_pos.le)
          (by field_simp [ha_pos.ne'])
      have hfull := K.convex h123 hx ha_pos.le hgx (by dsimp [gx]; ring)
      have heq : (2 * g1 + g3) • (((2 * g1) / (2 * g1 + g3)) •
          ((1 / 2 : ℝ) • k1' + (1 / 2 : ℝ) • k2') + (g3 / (2 * g1 + g3)) • k3') + gx • x =
          g1 • k1' + g1 • k2' + g3 • k3' + gx • x := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ha_pos.ne',
          mul_div_cancel₀ _ ha_pos.ne']
        module
      rwa [heq] at hfull
  have hv_eq : y + (α * lam) • uv =
      (1 - β * lam) • x + (β * lam) • (g1 • k1' + g1 • k2' + g3 • k3' + gx • x) := by
    have hstep : y + (α * lam) • uv = (1 - α * lam) • y + (α * lam) • k3' := by
      rw [hk3'_eq]; module
    rw [hstep, hy_eq2]
    have hc1 : (β * lam) * g1 = (1 - α * lam) * (lam / (1 + lam)) :=
      mul_div_cancel₀ _ hβlam_pos.ne'
    have hc3 : (β * lam) * g3 = α * lam := mul_div_cancel₀ _ hβlam_pos.ne'
    have hcx : (1 - β * lam) + (β * lam) * gx = (1 - α * lam) * ((1 - lam) / (1 + lam)) := by
      have : (β * lam) * gx = (β * lam) - 2 * ((β * lam) * g1) - (β * lam) * g3 := by
        dsimp [gx]; ring
      rw [this, hc1, hc3]
      field_simp [h1plam.ne']; ring
    rw [smul_add, smul_smul, smul_smul, ← hcx, ← hc1, ← hc3]
    module
  have htarget : x + (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) =
      g1 • k1' + g1 • k2' + g3 • k3' + gx • x := by
    rw [hv_eq]
    have hdiff : (1 - β * lam) • x + (β * lam) • (g1 • k1' + g1 • k2' + g3 • k3' + gx • x) - x =
        (β * lam) • ((g1 • k1' + g1 • k2' + g3 • k3' + gx • x) - x) := by module
    rw [hdiff, smul_smul, inv_mul_cancel₀ hβlam_pos.ne', one_smul]
    abel
  rw [htarget]
  exact hcomb_mem

/-- Helper 3 for Lemma 3.1: positive side when `1 < α * lam`. -/
private theorem expansion_containment_pos_gt {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam α : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hα : 0 ≤ α) (hαl : 1 < α * lam)
    {x y k1 k2 k3' uv : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (K : Set _)) (hk1 : k1 ∈ (K : Set _)) (hk2 : k2 ∈ (K : Set _))
    (hk3' : k3' ∈ (K : Set _)) (hk3'_eq : k3' = y + uv)
    (hy_eq1 : y = ((1 + lam) / (1 - lam)) • x - (lam / (1 - lam)) • (k1 + k2)) :
    let β := (2 + α * (1 + lam)) / (1 - lam)
    x + (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) ∈ (K : Set _) := by
  intro β
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  have hden : 0 < 2 + α * (1 + lam) := by nlinarith
  have hβ_pos : 0 < β := div_pos hden h1mlam
  have hβlam_pos : 0 < β * lam := mul_pos hβ_pos hlam0
  have hαm1 : 0 < α * lam - 1 := sub_pos.2 hαl
  set g1 : ℝ := (α * lam - 1) * (lam / (1 - lam)) / (β * lam)
  set g3 : ℝ := (α * lam) / (β * lam)
  set gx : ℝ := 1 - 2 * g1 - g3
  have hg1 : 0 ≤ g1 := div_nonneg (mul_nonneg hαm1.le (div_nonneg hlam0.le h1mlam.le)) hβlam_pos.le
  have hg3 : 0 ≤ g3 := div_nonneg (mul_nonneg hα hlam0.le) hβlam_pos.le
  have hgx : 0 ≤ gx := by
    have heq : gx = 4 / (2 + α * (1 + lam)) := by
      dsimp [gx, g1, g3, β]
      field_simp [h1mlam.ne', hlam0.ne', hden.ne']
      ring
    rw [heq]
    exact div_nonneg (by norm_num) hden.le
  have hcomb_mem : g1 • k1 + g1 • k2 + g3 • k3' + gx • x ∈ (K : Set _) := by
    have h12 : (1 / 2 : ℝ) • k1 + (1 / 2 : ℝ) • k2 ∈ (K : Set _) :=
      K.convex hk1 hk2 (by norm_num) (by norm_num) (by norm_num)
    have ha_pos : 0 < 2 * g1 + g3 := by
      have hg3_pos : 0 < g3 := div_pos (by linarith) hβlam_pos
      linarith
    have h123 : ((2 * g1) / (2 * g1 + g3)) • ((1 / 2 : ℝ) • k1 + (1 / 2 : ℝ) • k2) +
        (g3 / (2 * g1 + g3)) • k3' ∈ (K : Set _) :=
      K.convex h12 hk3' (div_nonneg (by linarith) ha_pos.le) (div_nonneg hg3 ha_pos.le)
        (by field_simp [ha_pos.ne'])
    have hfull := K.convex h123 hx ha_pos.le hgx (by dsimp [gx]; ring)
    have heq : (2 * g1 + g3) • (((2 * g1) / (2 * g1 + g3)) •
        ((1 / 2 : ℝ) • k1 + (1 / 2 : ℝ) • k2) + (g3 / (2 * g1 + g3)) • k3') + gx • x =
        g1 • k1 + g1 • k2 + g3 • k3' + gx • x := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ha_pos.ne',
        mul_div_cancel₀ _ ha_pos.ne']
      module
    rwa [heq] at hfull
  have hv_eq : y + (α * lam) • uv =
      (1 - β * lam) • x + (β * lam) • (g1 • k1 + g1 • k2 + g3 • k3' + gx • x) := by
    have hstep : y + (α * lam) • uv = (-(α * lam - 1)) • y + (α * lam) • k3' := by
      rw [hk3'_eq]; module
    rw [hstep, hy_eq1]
    have hc1 : (β * lam) * g1 = (α * lam - 1) * (lam / (1 - lam)) :=
      mul_div_cancel₀ _ hβlam_pos.ne'
    have hc3 : (β * lam) * g3 = α * lam := mul_div_cancel₀ _ hβlam_pos.ne'
    have hcx : (1 - β * lam) + (β * lam) * gx = -(α * lam - 1) * ((1 + lam) / (1 - lam)) := by
      have : (β * lam) * gx = (β * lam) - 2 * ((β * lam) * g1) - (β * lam) * g3 := by
        dsimp [gx]; ring
      rw [this, hc1, hc3]
      field_simp [h1mlam.ne']; ring
    rw [smul_sub, smul_smul, smul_smul]
    have hc1' : -(α * lam - 1) * (lam / (1 - lam)) = -((β * lam) * g1) := by linarith
    rw [← hcx, hc1', ← hc3]
    module
  have htarget : x + (β * lam)⁻¹ • ((y + (α * lam) • uv) - x) =
      g1 • k1 + g1 • k2 + g3 • k3' + gx • x := by
    rw [hv_eq]
    have hdiff : (1 - β * lam) • x + (β * lam) • (g1 • k1 + g1 • k2 + g3 • k3' + gx • x) - x =
        (β * lam) • ((g1 • k1 + g1 • k2 + g3 • k3' + gx • x) - x) := by module
    rw [hdiff, smul_smul, inv_mul_cancel₀ hβlam_pos.ne', one_smul]
    abel
  rw [htarget]
  exact hcomb_mem

/-- **Lemma 3.1 (`exp-con.lem`, Expansion-Containment for Macbeath Regions)**:
Let `K ⊆ ℝᵈ` be a convex body and `0 < λ < 1`. If `x ∈ K` and `y ∈ ℝᵈ` satisfy
`(M^λ_K(x) ∩ M^λ_K(y)).Nonempty` (which automatically implies `y ∈ K`), then for any `α ≥ 0` and
`β = (2 + α (1 + λ)) / (1 - λ)`, we have `M^{αλ}_K(y) ⊆ M^{βλ}_K(x)`. -/
theorem expansion_containment {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _))
    (hinter : (macbeathRegion K lam x ∩ macbeathRegion K lam y).Nonempty)
    {α : ℝ} (hα : 0 ≤ α) :
    let β := (2 + α * (1 + lam)) / (1 - lam)
    macbeathRegion K (α * lam) y ⊆ macbeathRegion K (β * lam) x := by
  intro β v hv
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  have h1plam : 0 < 1 + lam := by linarith
  have hβlam_pos : 0 < β * lam := mul_pos (div_pos (by nlinarith) h1mlam) hlam0
  rcases hinter with ⟨z, hzx, hzy⟩
  rcases mem_macbeathRegion_iff.1 hzx with ⟨ux, hux1, hux2, hzx_eq⟩
  rcases mem_macbeathRegion_iff.1 hzy with ⟨uy, huy1, huy2, hzy_eq⟩
  set k1 : EuclideanSpace ℝ (Fin d) := y + uy
  set k2 : EuclideanSpace ℝ (Fin d) := x - ux
  set k1' : EuclideanSpace ℝ (Fin d) := x + ux
  set k2' : EuclideanSpace ℝ (Fin d) := y - uy
  have hy_eq1 : y = ((1 + lam) / (1 - lam)) • x - (lam / (1 - lam)) • (k1 + k2) := by
    have hzx2 : z = (1 + lam) • x - lam • k2 := by rw [hzx_eq]; module
    have hzy1 : z = (1 - lam) • y + lam • k1 := by rw [hzy_eq]; module
    have heq : (1 - lam) • y = (1 + lam) • x - lam • (k1 + k2) := by
      have : (1 - lam) • y + lam • k1 = (1 + lam) • x - lam • k2 := hzy1.symm.trans hzx2
      calc (1 - lam) • y = ((1 - lam) • y + lam • k1) - lam • k1 := by abel
        _ = ((1 + lam) • x - lam • k2) - lam • k1 := by rw [this]
        _ = (1 + lam) • x - lam • (k1 + k2) := by module
    have := congrArg (fun w => (1 - lam)⁻¹ • w) heq
    rw [smul_smul, inv_mul_cancel₀ h1mlam.ne', one_smul] at this
    rw [this, smul_sub, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]
  have hy_eq2 : y = ((1 - lam) / (1 + lam)) • x + (lam / (1 + lam)) • (k1' + k2') := by
    have hzx1 : z = (1 - lam) • x + lam • k1' := by rw [hzx_eq]; module
    have hzy2 : z = (1 + lam) • y - lam • k2' := by rw [hzy_eq]; module
    have heq : (1 + lam) • y = (1 - lam) • x + lam • (k1' + k2') := by
      have : (1 + lam) • y - lam • k2' = (1 - lam) • x + lam • k1' := hzy2.symm.trans hzx1
      calc (1 + lam) • y = ((1 + lam) • y - lam • k2') + lam • k2' := by abel
        _ = ((1 - lam) • x + lam • k1') + lam • k2' := by rw [this]
        _ = (1 - lam) • x + lam • (k1' + k2') := by module
    have := congrArg (fun w => (1 + lam)⁻¹ • w) heq
    rw [smul_smul, inv_mul_cancel₀ h1plam.ne', one_smul] at this
    rw [this, smul_add, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]
  rcases mem_macbeathRegion_iff.1 hv with ⟨uv, huv1, huv2, rfl⟩
  rw [mem_macbeathRegion_of_pos hβlam_pos]
  refine ⟨?_, expansion_containment_neg_side hlam0 hlam1 hα huy1 hux2 huv2 rfl hy_eq1⟩
  by_cases hαl : α * lam ≤ 1
  · exact expansion_containment_pos_le hlam0 hlam1 hα hαl hx hux1 huy2 huv1 rfl hy_eq2
  · push Not at hαl
    exact expansion_containment_pos_gt hlam0 hlam1 hα hαl hx huy1 hux2 huv1 rfl hy_eq1

/-- **Corollary 3.1 (`exp-con-ellipse.lem`, Expansion-Containment for Macbeath Ellipsoids)**:
Let `K ⊆ ℝᵈ` be a convex body and `0 < λ < 1`. If `x ∈ int(K)` and `y ∈ ℝᵈ` satisfy
`(E^λ_K(x) ∩ E^λ_K(y)).Nonempty`, then for any `α ≥ 0` and
`β = ((2 + α (1 + λ)) / (1 - λ)) * √d`, we have `E^{αλ}_K(y) ⊆ E^{βλ}_K(x)`. -/
theorem expansion_containment_ellipsoid {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hinter : (macbeathEllipsoid K lam x ∩ macbeathEllipsoid K lam y).Nonempty)
    {α : ℝ} (hα : 0 ≤ α) :
    let β := ((2 + α * (1 + lam)) / (1 - lam)) * Real.sqrt d
    macbeathEllipsoid K (α * lam) y ⊆ macbeathEllipsoid K (β * lam) x := by
  intro β
  have hinterM : (macbeathRegion K lam x ∩ macbeathRegion K lam y).Nonempty :=
    hinter.mono (Set.inter_subset_inter (macbeathEllipsoid_subset_macbeathRegion lam x)
      (macbeathEllipsoid_subset_macbeathRegion lam y))
  set β₀ : ℝ := (2 + α * (1 + lam)) / (1 - lam)
  have h1 : macbeathEllipsoid K (α * lam) y ⊆ macbeathRegion K (α * lam) y :=
    macbeathEllipsoid_subset_macbeathRegion (α * lam) y
  have h2 : macbeathRegion K (α * lam) y ⊆ macbeathRegion K (β₀ * lam) x :=
    expansion_containment hlam0 hlam1 (interior_subset hx) hinterM hα
  have h3 : macbeathRegion K (β₀ * lam) x ⊆ macbeathEllipsoid K ((β₀ * lam) * Real.sqrt d) x :=
    macbeathRegion_subset_macbeathEllipsoid_sqrt (β₀ * lam) hx
  have hmul : (β₀ * lam) * Real.sqrt d = β * lam := by dsimp [β, β₀]; ring
  rw [hmul] at h3
  exact (h1.trans h2).trans h3

/-- Parametric expansion-containment for any `κ`-approximate family of Macbeath ellipsoids
(used for the constructively computed `2√d`-rounding ellipsoids in Section 4). -/
theorem expansion_containment_approx_ellipsoid {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hE_sub : ∀ r z, 0 ≤ r → E r z ⊆ macbeathRegion K r z)
    (hE_sup : ∀ r z, 0 ≤ r → z ∈ interior (K : Set _) →
      macbeathRegion K r z ⊆ E (r * κ) z)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hinter : (E lam x ∩ E lam y).Nonempty)
    {α : ℝ} (hα : 0 ≤ α) :
    let β := ((2 + α * (1 + lam)) / (1 - lam)) * κ
    E (α * lam) y ⊆ E (β * lam) x := by
  intro β
  have hinterM : (macbeathRegion K lam x ∩ macbeathRegion K lam y).Nonempty :=
    hinter.mono (Set.inter_subset_inter (hE_sub lam x hlam0.le) (hE_sub lam y hlam0.le))
  set β₀ : ℝ := (2 + α * (1 + lam)) / (1 - lam)
  have hβ₀_nn : 0 ≤ β₀ * lam := by
    have : 0 < 1 - lam := sub_pos.2 hlam1
    positivity
  have h1 : E (α * lam) y ⊆ macbeathRegion K (α * lam) y :=
    hE_sub (α * lam) y (mul_nonneg hα hlam0.le)
  have h2 : macbeathRegion K (α * lam) y ⊆ macbeathRegion K (β₀ * lam) x :=
    expansion_containment hlam0 hlam1 (interior_subset hx) hinterM hα
  have h3 : macbeathRegion K (β₀ * lam) x ⊆ E ((β₀ * lam) * κ) x :=
    hE_sup (β₀ * lam) x hβ₀_nn hx
  have hmul : (β₀ * lam) * κ = β * lam := by dsimp [β, β₀]; ring
  rw [hmul] at h3
  exact (h1.trans h2).trans h3

end Papers.arxiv_2607_28885
