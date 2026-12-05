module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.CompModel

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Deterministic Convex Integer Feasibility (Lemmas 21–23 and Theorem 4)

This module formalizes Appendix A of Woo and Shin (*Exact Algorithms for Minimum Steiner Point
Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Lemma 21 (`lemthindimensionreduction`, `thinDimReductionProg`)**: affine-span extraction via
  exact quadratic optimization + rational rounding + Euclidean SVP on `Bᵀ ℤ^r`, certifying
  full-dimensionality, infeasibility, or a unique integral hyperplane slice in `r^{O(r)} A`.
* **Lemma 22 (`lemrationalnormalization`, `rationalNormProg`)**: rational Lenstra-type
  normalization `S(x) = G x + g` (`G ∈ GL_r(ℚ)`) with `B₂(c, 1/(4 r^r)) ⊆ S(C) ⊆ B₂(c, 3√r)` in
  `O(r)` convex optimization calls and `r^{O(1)}` further operations.
* **Lemma 23 (`lemminimumwidth`, `minWidthProg`)**: computes a primitive integer direction `a`
  attaining `latticeWidth C` and its width interval `[ℓ, u]` in `r^{O(r)} A`.
* **Theorem 4 (`thmconvexintegerfeas`, `convexIntFeasProg`)**: deterministic narrow/wide
  homothety Lenstra recursion deciding `C ∩ ℤ^r ≠ ∅` and returning a witness in `r^{O(r)} A`
  (and `n^{O(n)}` when `r = O(n)` and `A = n^{O(n)}`, `thmconvexintegerfeas_nn`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open Cslib (FreeM)
open scoped Matrix

/-! ## Lemma 21 (`lemthindimensionreduction`): Thin Dimension Reduction -/

/-- Outcome certificate of Lemma 21 (`lemthindimensionreduction`, `main.tex:683–693`). -/
inductive ThinReductionCert (r : ℕ) where
  /-- `C` is full dimensional (`(interior C).Nonempty`). -/
  | fullDim : ThinReductionCert r
  /-- `C ∩ ℤ^r = ∅`. -/
  | emptyInt : ThinReductionCert r
  /-- Every integer point in `C` lies on the primitive integral hyperplane `aᵀ z = s`. -/
  | slice (a : Fin r → ℤ) (s : ℤ) : ThinReductionCert r

/-- Deterministic algorithm of Lemma 21 (`lemthindimensionreduction`, `main.tex:695–727`). -/
noncomputable def thinDimReductionProg {r : ℕ} (hr : 1 ≤ r) (C : Set (Fin r → ℝ))
    (hcomp : IsCompact C) (Rout : ℝ) (costA : ℕ) : FreeM CompOp (ThinReductionCert r) := by
  classical
  exact do
    let res0 ← FreeM.lift (CompOp.convexMinPoly C hcomp 0 (by simp) costA)
    match res0 with
    | none => pure .emptyInt
    | some (_, x₀) =>
      let spanRes ← spanExtractLoop C hcomp x₀ costA 0 (Nat.zero_le r) (emptyOrthoFrame r)
      match spanRes with
      | .full _ => pure .fullDim
      | .proper k hk u =>
        if hu : IsOrthonormalVecs u then
          let _ ← FreeM.lift (CompOp.unitStep (r ^ 3 + 10))
          let Q := Classical.choose (exists_orthogonal_completion hk.le hu)
          let R : ℝ := (2 * Nat.ceil Rout + 1 : ℕ)
          let L : ℝ := 4 * R
          let ε : ℝ := (16 * (r : ℝ) * L)⁻¹ ^ r
          let N : ℕ := Nat.ceil (4 * (r : ℝ) * R / ε) + 1
          let Qt : Matrix (Fin r) (Fin r) ℝ := roundMatrix N Q
          let diagB : Matrix (Fin r) (Fin r) ℝ :=
            Matrix.diagonal fun j : Fin r ↦ if j.val < k then L else ε
          let B : Matrix (Fin r) (Fin r) ℝ := Qt⁻¹ᵀ * diagB
          let _ ← FreeM.lift (CompOp.unitStep (r ^ 3 + 10))
          if hBT : IsUnit Bᵀ.det then
            let a ← generalNormSVPProg hr Bᵀ hBT (euclidUnitBallBody r) 1
            let resMin ← FreeM.lift (CompOp.convexMinPoly C hcomp
              (linearPoly (fun i ↦ (a i : ℝ)))
              ((totalDegree_linearPoly_le _).trans (by norm_num)) costA)
            let resMax ← FreeM.lift (CompOp.convexMinPoly C hcomp
              (linearPoly (fun i ↦ -(a i : ℝ)))
              ((totalDegree_linearPoly_le _).trans (by norm_num)) costA)
            match resMin, resMax with
            | some (ℓ, _), some (negU, _) =>
              let s : ℤ := Int.ceil ℓ
              if (s : ℝ) ≤ -negU then pure (.slice a s) else pure .emptyInt
            | _, _ => pure .emptyInt
          else pure .emptyInt
        else pure .emptyInt

/-- **Lemma 21 (`lemthindimensionreduction`, `main.tex:683–727`)**: Correctness and `r^{O(r)} A`
cost of `thinDimReductionProg`. -/
theorem lemthindimensionreduction {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hconv : Convex ℝ C) {a₀ : Fin r → ℝ} {Rout : ℝ}
    (hball : C ⊆ euclidBall a₀ Rout) (costA cBPR cDV : ℕ) :
    (match (thinDimReductionProg hr C hcomp Rout costA).eval compInterp with
      | .fullDim => (interior C).Nonempty
      | .emptyInt => ∀ z : Fin r → ℤ, (fun i ↦ (z i : ℝ)) ∉ C
      | .slice a s =>
          IsPrimitive a ∧
          ∀ z : Fin r → ℤ, (fun i ↦ (z i : ℝ)) ∈ C → (∑ i, a i * z i) = s) ∧
    (thinDimReductionProg hr C hcomp Rout costA).cost compInterp (compWeight cBPR cDV) ≤
      2 ^ (cDV * r + 1) * 2 + (r + 3) * costA + 6 * r ^ 3 + 10 * r + 20 := by
  classical
  unfold thinDimReductionProg
  simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind, FreeM.cost_lift,
    compWeight_convexMinPoly]
  have hres0_spec := compInterp_convexMinPoly_spec C hcomp 0 (by simp) costA
  cases hres0 : compInterp (CompOp.convexMinPoly C hcomp 0 (by simp) costA) with
  | none =>
    rw [hres0] at hres0_spec
    simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
    refine ⟨fun z hz ↦ by rw [hres0_spec] at hz; exact Set.notMem_empty _ hz, ?_⟩
    have h1 : costA ≤ (r + 3) * costA := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | some p0 =>
    rcases p0 with ⟨_, x₀⟩
    dsimp only
    simp only [FreeM.eval_bind, FreeM.cost_bind]
    rw [hres0] at hres0_spec
    have hx₀ : x₀ ∈ C := hres0_spec.1
    have hspan := spanExtractLoop_spec C hcomp hx₀ costA cBPR cDV 0 (Nat.zero_le r)
      (emptyOrthoFrame r) (emptyOrthoFrame_valid C x₀)
    rw [Nat.sub_zero] at hspan
    cases hsr : (spanExtractLoop C hcomp x₀ costA 0 (Nat.zero_le r) (emptyOrthoFrame r)).eval
        compInterp with
    | full F =>
      rw [hsr] at hspan
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      have hv := OrthoFrame.valid_iff.mp hspan.1
      refine ⟨full_dim_of_orthonormal_residuals hr hconv hx₀ hv.1 hv.2.2.2.1
        (fun i ↦ by rw [hv.2.2.2.2.1 i]; exact hv.2.2.1 i), ?_⟩
      have hcost := hspan.2
      have h1 : r * (costA + 4 * r ^ 2 + 10) = r * costA + 4 * r ^ 3 + 10 * r := by ring
      have h2 : costA + r * costA ≤ (r + 3) * costA := by
        have : costA + r * costA = (r + 1) * costA := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    | proper k hk u =>
      rw [hsr] at hspan
      obtain ⟨hu, hproj⟩ := hspan.1
      dsimp only
      simp only [hu, ↓reduceDIte, FreeM.eval_bind, FreeM.cost_bind,
        FreeM.cost_lift, compWeight_unitStep]
      let Q := Classical.choose (exists_orthogonal_completion hk.le hu)
      have hQ : Qᵀ * Q = 1 := (Classical.choose_spec (exists_orthogonal_completion hk.le hu)).1
      have hQcols : ∀ j : Fin k, ∀ i : Fin r, Q i ⟨j.val, by omega⟩ = u j i :=
        (Classical.choose_spec (exists_orthogonal_completion hk.le hu)).2
      have hvanish : ∀ x ∈ C, ∀ j : Fin r, k ≤ j.val → (Qᵀ.mulVec (x - x₀)) j = 0 := by
        intro x hx j hj
        have hres := hproj x hx
        have hdecomp : ∀ m, x m - x₀ m =
            ∑ l : Fin k, (∑ p : Fin r, u l p * (x p - x₀ p)) * u l m := fun m ↦ by
          have hm := congrFun hres m
          rw [projResidual_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hm
          exact hm
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
        have hrew : ∑ m : Fin r, Q m j * (x m - x₀ m) =
            ∑ m : Fin r, Q m j * ∑ l : Fin k,
              (∑ p : Fin r, u l p * (x p - x₀ p)) * u l m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hdecomp m]
        rw [hrew]
        have hexp : ∀ m, Q m j * ∑ l : Fin k, (∑ p : Fin r, u l p * (x p - x₀ p)) * u l m =
            ∑ l : Fin k, (∑ p : Fin r, u l p * (x p - x₀ p)) * (Q m j * u l m) := fun m ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [hexp]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← Finset.mul_sum]
        have hne : j ≠ ⟨l.val, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h1 := congrFun (congrFun hQ j) ⟨l.val, by omega⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne,
          ↓reduceIte] at h1
        have h2 : ∑ m : Fin r, Q m j * u l m = ∑ m : Fin r, Q m j * Q m ⟨l.val, by omega⟩ :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hQcols l m]
        rw [h2, h1, mul_zero]
      have hgeom := thin_dimension_reduction_geom hr hk hcomp hball hx₀ Q hQ hvanish
      set R : ℝ := ((2 * Nat.ceil Rout + 1 : ℕ) : ℝ)
      set L : ℝ := 4 * R
      set ε : ℝ := (16 * (r : ℝ) * L)⁻¹ ^ r
      set N : ℕ := Nat.ceil (4 * (r : ℝ) * R / ε) + 1
      set Qt : Matrix (Fin r) (Fin r) ℝ := roundMatrix N Q
      set diagB : Matrix (Fin r) (Fin r) ℝ :=
        Matrix.diagonal fun j : Fin r ↦ if j.val < k then L else ε
      set B : Matrix (Fin r) (Fin r) ℝ := Qt⁻¹ᵀ * diagB
      obtain ⟨_, hB_unit, _, ⟨aMink, haMink_prim, haMink_bd⟩, hwidth_of_bd⟩ := hgeom
      have hBT : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hB_unit
      simp only [hBT, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind,
        FreeM.cost_lift, compWeight_convexMinPoly]
      have hsvp := thmgeneralnormsvp hr Bᵀ hBT (euclidUnitBallBody r) 1 cBPR cDV
      set a := (generalNormSVPProg hr Bᵀ hBT (euclidUnitBallBody r) 1).eval compInterp
      have ha_ne : a ≠ 0 := hsvp.1
      have ha_min : ∀ w : Fin r → ℤ, w ≠ 0 →
          euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) ≤
            euclidNorm (Bᵀ.mulVec (fun i ↦ (w i : ℝ))) := fun w hw ↦ by
        have h := hsvp.2.1 w hw
        rwa [minkowskiGauge_euclidUnitBall_eq, minkowskiGauge_euclidUnitBall_eq] at h
      have ha_prim : IsPrimitive a := primitive_of_min_euclid hBT ha_ne ha_min
      have haMink_ne : aMink ≠ 0 := haMink_prim.ne_zero
      have ha_bd : 4 * euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) ≤ 1 := by
        linarith [ha_min aMink haMink_ne, haMink_bd]
      have ha_width : dirWidth C a ≤ 1 / 2 := hwidth_of_bd a ha_bd
      have hmin_spec := compInterp_convexMinPoly_spec C hcomp (linearPoly (fun i ↦ (a i : ℝ)))
        ((totalDegree_linearPoly_le _).trans (by norm_num)) costA
      have hmax_spec := compInterp_convexMinPoly_spec C hcomp (linearPoly (fun i ↦ -(a i : ℝ)))
        ((totalDegree_linearPoly_le _).trans (by norm_num)) costA
      cases hmin : compInterp (CompOp.convexMinPoly C hcomp (linearPoly (fun i ↦ (a i : ℝ)))
          ((totalDegree_linearPoly_le _).trans (by norm_num)) costA) with
      | none =>
        rw [hmin] at hmin_spec
        exact absurd hx₀ (by rw [hmin_spec]; exact Set.notMem_empty _)
      | some pMin =>
        cases hmax : compInterp (CompOp.convexMinPoly C hcomp (linearPoly (fun i ↦ -(a i : ℝ)))
            ((totalDegree_linearPoly_le _).trans (by norm_num)) costA) with
        | none =>
          rw [hmax] at hmax_spec
          exact absurd hx₀ (by rw [hmax_spec]; exact Set.notMem_empty _)
        | some pMax =>
          rcases pMin with ⟨ℓ, xMin⟩
          rcases pMax with ⟨negU, xMax⟩
          rw [hmin] at hmin_spec; rw [hmax] at hmax_spec
          have hℓ_le : ∀ x ∈ C, ℓ ≤ ∑ i, (a i : ℝ) * x i := fun x hx ↦ by
            have := hmin_spec.2.2 x hx; rwa [eval_linearPoly] at this
          have hu_ge : ∀ x ∈ C, ∑ i, (a i : ℝ) * x i ≤ -negU := fun x hx ↦ by
            have h1 := hmax_spec.2.2 x hx
            rw [eval_linearPoly] at h1
            have h2 : ∑ i, -(a i : ℝ) * x i = -(∑ i, (a i : ℝ) * x i) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            linarith
          have hℓ_att : ∑ i, (a i : ℝ) * xMin i = ℓ := by
            rw [hmin_spec.2.1, eval_linearPoly]
          have hu_att : ∑ i, (a i : ℝ) * xMax i = -negU := by
            have h1 := hmax_spec.2.1
            rw [eval_linearPoly] at h1
            have h2 : ∑ i, -(a i : ℝ) * xMax i = -(∑ i, (a i : ℝ) * xMax i) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            linarith
          have hgap : -negU - ℓ ≤ 1 / 2 := by
            obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax, hweq⟩ :=
              exists_dirWidth_extrema hcomp ⟨x₀, hx₀⟩ a
            have h1 : ℓ = ∑ i, (a i : ℝ) * yMin i :=
              le_antisymm (hℓ_le yMin hyMin) (by rw [← hℓ_att]; exact hymin xMin hmin_spec.1)
            have h2 : -negU = ∑ i, (a i : ℝ) * yMax i :=
              le_antisymm (by rw [← hu_att]; exact hymax xMax hmax_spec.1) (hu_ge yMax hyMax)
            linarith
          set s : ℤ := Int.ceil ℓ
          have hcost_bd :
              costA + ((spanExtractLoop C hcomp x₀ costA 0 (Nat.zero_le r)
                (emptyOrthoFrame r)).cost compInterp (compWeight cBPR cDV) +
                ((r ^ 3 + 10) + ((r ^ 3 + 10) +
                  ((generalNormSVPProg hr Bᵀ hBT (euclidUnitBallBody r) 1).cost compInterp
                    (compWeight cBPR cDV) + (costA + (costA + 0)))))) ≤
                2 ^ (cDV * r + 1) * 2 + (r + 3) * costA + 6 * r ^ 3 + 10 * r + 20 := by
            have hc1 := hspan.2
            have hc2 := hsvp.2.2
            have h1 : r * (costA + 4 * r ^ 2 + 10) = r * costA + 4 * r ^ 3 + 10 * r := by ring
            have h2 : costA + r * costA + costA + costA = (r + 3) * costA := by ring
            omega
          dsimp only
          split_ifs with hle
          · simp only [FreeM.eval_pure, FreeM.cost_pure]
            refine ⟨⟨ha_prim, fun z hz ↦ ?_⟩, hcost_bd⟩
            have hdot_cast : ((∑ i, a i * z i : ℤ) : ℝ) = ∑ i, (a i : ℝ) * (z i : ℝ) := by
              push_cast; rfl
            have hlo : ℓ ≤ ((∑ i, a i * z i : ℤ) : ℝ) := by
              rw [hdot_cast]; exact hℓ_le _ hz
            have hhi : ((∑ i, a i * z i : ℤ) : ℝ) ≤ -negU := by
              rw [hdot_cast]; exact hu_ge _ hz
            have hs_le : s ≤ ∑ i, a i * z i := Int.ceil_le.mpr hlo
            have hs_lt : (∑ i, a i * z i : ℝ) < (s : ℝ) + 1 := by
              have hcl : ℓ ≤ (s : ℝ) := Int.le_ceil ℓ
              have : ((∑ i, a i * z i : ℤ) : ℝ) < (s : ℝ) + 1 := by linarith
              simpa using this
            have hs_ltZ : ∑ i, a i * z i < s + 1 := by exact_mod_cast hs_lt
            omega
          · simp only [FreeM.eval_pure, FreeM.cost_pure]
            refine ⟨fun z hz ↦ ?_, hcost_bd⟩
            have hdot_cast : ((∑ i, a i * z i : ℤ) : ℝ) = ∑ i, (a i : ℝ) * (z i : ℝ) := by
              push_cast; rfl
            have hlo : ℓ ≤ ((∑ i, a i * z i : ℤ) : ℝ) := by
              rw [hdot_cast]; exact hℓ_le _ hz
            have hhi : ((∑ i, a i * z i : ℤ) : ℝ) ≤ -negU := by
              rw [hdot_cast]; exact hu_ge _ hz
            have hs_le : s ≤ ∑ i, a i * z i := Int.ceil_le.mpr hlo
            have hs_leR : (s : ℝ) ≤ ((∑ i, a i * z i : ℤ) : ℝ) := by exact_mod_cast hs_le
            exact hle (hs_leR.trans hhi)

/-! ## Lemma 22 (`lemrationalnormalization`): Rational Lenstra-Type Normalization -/

/-- Deterministic algorithm of Lemma 22 (`lemrationalnormalization`, `main.tex:731–769`). -/
noncomputable def rationalNormProg {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
    (a₀ : Fin r → ℝ) (Rout : ℝ) (costA : ℕ) :
    FreeM CompOp (Option (Matrix (Fin r) (Fin r) ℚ × (Fin r → ℝ) × (Fin r → ℝ))) := do
  let res0 ← FreeM.lift (CompOp.convexMinPoly C hcomp 0 (by simp) costA)
  match res0 with
  | none => pure none
  | some (_, x₀) =>
    let spanRes ← spanExtractLoop C hcomp x₀ costA 0 (Nat.zero_le r) (emptyOrthoFrame r)
    match spanRes with
    | .proper _ _ _ => pure none
    | .full F =>
      let _ ← FreeM.lift (CompOp.unitStep (r ^ 3 + 10))
      let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i m ↦ F.vecs i m / F.heights i
      let T : (Fin r → ℝ) → (Fin r → ℝ) := fun y ↦ A.mulVec (y - x₀)
      let V : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ T (F.pts j) i
      let c : Fin r → ℝ := V.mulVec (fun _ ↦ 1 / ((r : ℝ) + Real.sqrt (r : ℝ)))
      let ε : ℝ := 1 / (8 * (r : ℝ) ^ r)
      let N : ℕ := Nat.ceil ((r : ℝ) * (Rout + 1) / ε) + 1
      let G : Matrix (Fin r) (Fin r) ℚ := roundMatrixRat N A
      let GR : Matrix (Fin r) (Fin r) ℝ := G.map Rat.cast
      let g : Fin r → ℝ := T a₀ - GR.mulVec a₀
      pure (some (G, g, c))

/-- **Lemma 22 (`lemrationalnormalization`, `main.tex:731–769`)**: Correctness and
`O(r) A + r^{O(1)}` cost of `rationalNormProg`. -/
theorem lemrationalnormalization {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    {a₀ : Fin r → ℝ} {Rout : ℝ} (hRout : 0 ≤ Rout) (hball : C ⊆ euclidBall a₀ Rout)
    (costA cBPR cDV : ℕ) :
    (∃ G g c, (rationalNormProg C hcomp a₀ Rout costA).eval compInterp = some (G, g, c) ∧
      let GR : Matrix (Fin r) (Fin r) ℝ := G.map Rat.cast
      let S : (Fin r → ℝ) → (Fin r → ℝ) := fun y ↦ GR.mulVec y + g
      IsUnit GR.det ∧
        euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ S '' C ∧
        S '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ))) ∧
    (rationalNormProg C hcomp a₀ Rout costA).cost compInterp (compWeight cBPR cDV) ≤
      (r + 1) * costA + 5 * r ^ 3 + 10 * r + 10 := by
  unfold rationalNormProg
  simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind, FreeM.cost_lift,
    compWeight_convexMinPoly]
  have hres0_spec := compInterp_convexMinPoly_spec C hcomp 0 (by simp) costA
  have hC_ne : C.Nonempty := ⟨hint.some, interior_subset hint.some_mem⟩
  cases hres0 : compInterp (CompOp.convexMinPoly C hcomp 0 (by simp) costA) with
  | none =>
    rw [hres0] at hres0_spec
    exact absurd hC_ne (by rw [hres0_spec]; exact Set.not_nonempty_empty)
  | some p0 =>
    rcases p0 with ⟨_, x₀⟩
    dsimp only
    simp only [FreeM.eval_bind, FreeM.cost_bind]
    rw [hres0] at hres0_spec
    have hx₀ : x₀ ∈ C := hres0_spec.1
    have hspan := spanExtractLoop_spec C hcomp hx₀ costA cBPR cDV 0 (Nat.zero_le r)
      (emptyOrthoFrame r) (emptyOrthoFrame_valid C x₀)
    rw [Nat.sub_zero] at hspan
    cases hsr : (spanExtractLoop C hcomp x₀ costA 0 (Nat.zero_le r) (emptyOrthoFrame r)).eval
        compInterp with
    | proper k hk u =>
      rw [hsr] at hspan
      exact False.elim (not_proper_span_of_interior_nonempty hk hint hspan.1.1 hspan.1.2)
    | full F =>
      rw [hsr] at hspan
      dsimp only
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.cost_bind,
        FreeM.cost_lift, FreeM.cost_pure, compWeight_unitStep, add_zero]
      have hv := OrthoFrame.valid_iff.mp hspan.1
      have hgeom := rational_normalization_geom hr hcomp hconv hRout hball hx₀
        F.pts hv.1 F.vecs F.heights hv.2.2.1
        hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1
      refine ⟨⟨_, _, _, rfl, hgeom⟩, ?_⟩
      have hcost := hspan.2
      have hsq : r * (4 * r ^ 2) = 4 * r ^ 3 := by ring
      nlinarith

/-! ## Lemma 23 (`lemminimumwidth`): Minimum Lattice-Width Direction via General-Norm SVP -/

/-- Deterministic algorithm of Lemma 23 (`lemminimumwidth`, `main.tex:773–789`), returning a
primitive minimum-width direction `a`, its width interval `[ℓ, u]`, and a minimizer `xMin ∈ C`. -/
noncomputable def minWidthProg {r : ℕ} (hr : 1 ≤ r) (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
    (a₀ : Fin r → ℝ) (Rout : ℝ) (costA : ℕ) :
    FreeM CompOp ((Fin r → ℤ) × ℝ × ℝ × (Fin r → ℝ)) := by
  classical
  exact do
    let normRes ← rationalNormProg C hcomp a₀ Rout costA
    match normRes with
    | none => pure (0, 0, 0, a₀)
    | some (G, g, c) =>
      let GR : Matrix (Fin r) (Fin r) ℝ := G.map Rat.cast
      if hnorm : IsUnit GR.det ∧
          euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ (fun y ↦ GR.mulVec y + g) '' C ∧
          (fun y ↦ GR.mulVec y + g) '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ)) then
        let _ ← FreeM.lift (CompOp.unitStep (r ^ 3 + 10))
        let K := polarDiffBody hr GR g c hnorm.2.1 hnorm.2.2
        have hM : IsUnit GR⁻¹ᵀ.det := by
          rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact isUnit_iff_ne_zero.mpr (inv_ne_zero (isUnit_iff_ne_zero.mp hnorm.1))
        let a ← generalNormSVPProg hr GR⁻¹ᵀ hM K (2 * costA + 2 * r)
        let resMin ← FreeM.lift (CompOp.convexMinPoly C hcomp
          (linearPoly (fun i ↦ (a i : ℝ)))
          ((totalDegree_linearPoly_le _).trans (by norm_num)) costA)
        let resMax ← FreeM.lift (CompOp.convexMinPoly C hcomp
          (linearPoly (fun i ↦ -(a i : ℝ)))
          ((totalDegree_linearPoly_le _).trans (by norm_num)) costA)
        match resMin, resMax with
        | some (ℓ, xMin), some (negU, _) => pure (a, ℓ, -negU, xMin)
        | _, _ => pure (a, 0, 0, a₀)
      else pure (0, 0, 0, a₀)

/-- **Lemma 23 (`lemminimumwidth`, `main.tex:773–789`)**: Correctness and `r^{O(r)} A` cost of
`minWidthProg`. -/
theorem lemminimumwidth {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    {a₀ : Fin r → ℝ} {Rout : ℝ} (hRout : 0 ≤ Rout) (hball : C ⊆ euclidBall a₀ Rout)
    (costA cBPR cDV : ℕ) :
    let res := (minWidthProg hr C hcomp a₀ Rout costA).eval compInterp
    let a := res.1
    let ℓ := res.2.1
    let u := res.2.2.1
    let xMin := res.2.2.2
    (IsPrimitive a ∧ dirWidth C a = latticeWidth C ∧
      xMin ∈ C ∧ ∑ i, (a i : ℝ) * xMin i = ℓ ∧
      (∀ x ∈ C, ℓ ≤ ∑ i, (a i : ℝ) * x i) ∧
      (∀ x ∈ C, ∑ i, (a i : ℝ) * x i ≤ u) ∧
      u - ℓ = dirWidth C a) ∧
    (minWidthProg hr C hcomp a₀ Rout costA).cost compInterp (compWeight cBPR cDV) ≤
      2 ^ (cDV * r + 1) * (2 * costA + 2 * r + 1) + (r + 3) * costA +
        6 * r ^ 3 + 10 * r + 20 := by
  classical
  have hnorm_res := lemrationalnormalization hr hcomp hconv hint hRout hball costA cBPR cDV
  obtain ⟨⟨G, g, c, heval_norm, hGR_unit, hIn, hOut⟩, hcost_norm⟩ := hnorm_res
  unfold minWidthProg
  dsimp only
  simp only [FreeM.eval_bind, FreeM.cost_bind, heval_norm]
  let GR : Matrix (Fin r) (Fin r) ℝ := G.map Rat.cast
  have hnorm : IsUnit (G.map (Rat.cast : ℚ → ℝ)).det ∧
      euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆
        (fun y ↦ (G.map (Rat.cast : ℚ → ℝ)).mulVec y + g) '' C ∧
      (fun y ↦ (G.map (Rat.cast : ℚ → ℝ)).mulVec y + g) '' C ⊆
        euclidBall c (3 * Real.sqrt (r : ℝ)) :=
    ⟨hGR_unit, hIn, hOut⟩
  simp only [hnorm, and_self, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind,
    FreeM.cost_lift, compWeight_unitStep, compWeight_convexMinPoly]
  let K := polarDiffBody hr GR g c hIn hOut
  have hM : IsUnit GR⁻¹ᵀ.det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (isUnit_iff_ne_zero.mp hGR_unit))
  have hsvp := thmgeneralnormsvp hr GR⁻¹ᵀ hM K (2 * costA + 2 * r) cBPR cDV
  set a := (generalNormSVPProg hr GR⁻¹ᵀ hM K (2 * costA + 2 * r)).eval compInterp
  have ha_ne : a ≠ 0 := hsvp.1
  have ha_min : ∀ w : Fin r → ℤ, w ≠ 0 → dirWidth C a ≤ dirWidth C w := fun w hw ↦ by
    have h := hsvp.2.1 w hw
    rwa [minkowskiGauge_polarDiffBody_eq_dirWidth hr hcomp GR hGR_unit g c hIn hOut a,
      minkowskiGauge_polarDiffBody_eq_dirWidth hr hcomp GR hGR_unit g c hIn hOut w] at h
  have ha_prim : IsPrimitive a := primitive_of_min_dirWidth hcomp hint ha_ne ha_min
  have hC_ne : C.Nonempty := ⟨hint.some, interior_subset hint.some_mem⟩
  have ha_lw : dirWidth C a = latticeWidth C := by
    refine le_antisymm ?_ (latticeWidth_le_dirWidth hcomp hC_ne ha_ne)
    obtain ⟨w, hw_prim, hw_lw⟩ := exists_primitive_attaining_latticeWidth hr hcomp hint
    have hw_ne : w ≠ 0 := hw_prim.ne_zero
    rw [← hw_lw]
    exact ha_min w hw_ne
  have hmin_spec := compInterp_convexMinPoly_spec C hcomp (linearPoly (fun i ↦ (a i : ℝ)))
    ((totalDegree_linearPoly_le _).trans (by norm_num)) costA
  have hmax_spec := compInterp_convexMinPoly_spec C hcomp (linearPoly (fun i ↦ -(a i : ℝ)))
    ((totalDegree_linearPoly_le _).trans (by norm_num)) costA
  cases hmin : compInterp (CompOp.convexMinPoly C hcomp (linearPoly (fun i ↦ (a i : ℝ)))
      ((totalDegree_linearPoly_le _).trans (by norm_num)) costA) with
  | none =>
    rw [hmin] at hmin_spec
    exact absurd hC_ne (by rw [hmin_spec]; exact Set.not_nonempty_empty)
  | some pMin =>
    cases hmax : compInterp (CompOp.convexMinPoly C hcomp (linearPoly (fun i ↦ -(a i : ℝ)))
        ((totalDegree_linearPoly_le _).trans (by norm_num)) costA) with
    | none =>
      rw [hmax] at hmax_spec
      exact absurd hC_ne (by rw [hmax_spec]; exact Set.not_nonempty_empty)
    | some pMax =>
      rcases pMin with ⟨ℓ, xMin⟩
      rcases pMax with ⟨negU, xMax⟩
      rw [hmin] at hmin_spec; rw [hmax] at hmax_spec
      dsimp only
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      have hℓ_le : ∀ x ∈ C, ℓ ≤ ∑ i, (a i : ℝ) * x i := fun x hx ↦ by
        have := hmin_spec.2.2 x hx; rwa [eval_linearPoly] at this
      have hu_ge : ∀ x ∈ C, ∑ i, (a i : ℝ) * x i ≤ -negU := fun x hx ↦ by
        have h1 := hmax_spec.2.2 x hx
        rw [eval_linearPoly] at h1
        have h2 : ∑ i, -(a i : ℝ) * x i = -(∑ i, (a i : ℝ) * x i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hℓ_att : ∑ i, (a i : ℝ) * xMin i = ℓ := by
        rw [hmin_spec.2.1, eval_linearPoly]
      have hu_att : ∑ i, (a i : ℝ) * xMax i = -negU := by
        have h1 := hmax_spec.2.1
        rw [eval_linearPoly] at h1
        have h2 : ∑ i, -(a i : ℝ) * xMax i = -(∑ i, (a i : ℝ) * xMax i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hgap : -negU - ℓ = dirWidth C a := by
        obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax, hweq⟩ :=
          exists_dirWidth_extrema hcomp hC_ne a
        have h1 : ℓ = ∑ i, (a i : ℝ) * yMin i :=
          le_antisymm (hℓ_le yMin hyMin) (by rw [← hℓ_att]; exact hymin xMin hmin_spec.1)
        have h2 : -negU = ∑ i, (a i : ℝ) * yMax i :=
          le_antisymm (by rw [← hu_att]; exact hymax xMax hmax_spec.1) (hu_ge yMax hyMax)
        linarith
      refine ⟨⟨ha_prim, ha_lw, hmin_spec.1, hℓ_att, hℓ_le, hu_ge, hgap⟩, ?_⟩
      have hc2 := hsvp.2.2
      dsimp only [K, GR] at hc2
      have h1 : (r + 1) * costA + 2 * costA = (r + 3) * costA := by ring
      omega

/-! ## Theorem 4 (`thmconvexintegerfeas`): Deterministic Convex Integer Feasibility -/

private theorem isCompact_euclidBall_zero {r : ℕ} (R : ℝ) :
    IsCompact (euclidBall (0 : Fin r → ℝ) R) := by
  have hcl : IsClosed (euclidBall (0 : Fin r → ℝ) R) := by
    have hset : euclidBall (0 : Fin r → ℝ) R = {x | euclidNorm (x - 0) ≤ R} :=
      Set.ext fun _ ↦ mem_euclidBall_iff
    rw [hset]
    have hnorm : Continuous (fun x : Fin r → ℝ ↦ euclidNorm (x - 0)) := by
      simp_rw [sub_zero]; exact continuous_euclidNorm
    exact isClosed_le hnorm continuous_const
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin r ↦ Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hcl fun x hx i _ ↦ ?_
  rw [mem_euclidBall_iff, sub_zero] at hx
  have hcoord : |x i| ≤ euclidNorm x := by
    have hsq : |x i| ^ 2 ≤ (euclidNorm x) ^ 2 := by
      rw [sq_abs, euclidNorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (x i), euclidNorm_nonneg x]
  rw [Set.mem_Icc, ← abs_le]
  exact hcoord.trans hx

private theorem unimodularSlice_props {r : ℕ} {C : Set (Fin (r + 1) → ℝ)} (hcomp : IsCompact C)
    (hconv : Convex ℝ C) {a₀ : Fin (r + 1) → ℝ} {Rout : ℝ} (hRout : 0 ≤ Rout)
    (hball : C ⊆ euclidBall a₀ Rout) {W Winv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ}
    (hW2 : Winv * W = 1) (s : ℤ) :
    let D : Set (Fin r → ℝ) := {t | unimodularSliceMap W s t ∈ C}
    let R' : ℝ := frobNorm (unimodularSliceLeftInv Winv) *
      (Rout + euclidNorm a₀ + euclidNorm (unimodularSliceOffset W s))
    IsCompact D ∧ Convex ℝ D ∧ 0 ≤ R' ∧ D ⊆ euclidBall 0 R' := by
  intro D R'
  have hR'_nn : 0 ≤ R' := mul_nonneg (frobNorm_nonneg _)
    (by linarith [euclidNorm_nonneg a₀, euclidNorm_nonneg (unimodularSliceOffset W s)])
  have hcont : Continuous (unimodularSliceMap W s) := by
    have heq : unimodularSliceMap W s =
        fun t ↦ (unimodularSliceMatrix W).mulVec t + unimodularSliceOffset W s :=
      funext (unimodularSliceMap_eq_affine W s)
    rw [heq]
    exact continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      have hsum : ∀ S : Finset (Fin r),
          Continuous (fun t : Fin r → ℝ ↦ ∑ j ∈ S, unimodularSliceMatrix W i j * t j) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a S ha ih =>
          have h1 : Continuous (fun t : Fin r → ℝ ↦
              unimodularSliceMatrix W i a * t a + ∑ j ∈ S, unimodularSliceMatrix W i j * t j) :=
            (continuous_const.mul (continuous_apply a)).add ih
          simpa [Finset.sum_insert ha] using h1
      exact (hsum Finset.univ).add continuous_const
  have hD_cl : IsClosed D := hcomp.isClosed.preimage hcont
  have hD_ball : D ⊆ euclidBall 0 R' := by
    intro t ht
    rw [mem_euclidBall_iff, sub_zero]
    have hmem : (unimodularSliceMatrix W).mulVec t + unimodularSliceOffset W s ∈ C := by
      rwa [← unimodularSliceMap_eq_affine W s t]
    have hbd : euclidNorm ((unimodularSliceMatrix W).mulVec t +
        unimodularSliceOffset W s - a₀) ≤ Rout := mem_euclidBall_iff.mp (hball hmem)
    have hAw : euclidNorm ((unimodularSliceMatrix W).mulVec t) ≤
        Rout + euclidNorm a₀ + euclidNorm (unimodularSliceOffset W s) := by
      have hdecomp : (unimodularSliceMatrix W).mulVec t =
          ((unimodularSliceMatrix W).mulVec t + unimodularSliceOffset W s - a₀) +
            (a₀ + -(unimodularSliceOffset W s)) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      rw [hdecomp]
      calc euclidNorm _ ≤ euclidNorm ((unimodularSliceMatrix W).mulVec t +
              unimodularSliceOffset W s - a₀) + euclidNorm (a₀ + -(unimodularSliceOffset W s)) :=
            euclidNorm_add_le _ _
        _ ≤ Rout + (euclidNorm a₀ + euclidNorm (-(unimodularSliceOffset W s))) :=
            add_le_add hbd (euclidNorm_add_le _ _)
        _ = Rout + euclidNorm a₀ + euclidNorm (unimodularSliceOffset W s) := by
            rw [euclidNorm_neg]; ring
    have ht_eq : t = (unimodularSliceLeftInv Winv).mulVec ((unimodularSliceMatrix W).mulVec t) := by
      rw [Matrix.mulVec_mulVec, unimodularSliceLeftInv_mul hW2, Matrix.one_mulVec]
    conv_lhs => rw [ht_eq]
    calc euclidNorm ((unimodularSliceLeftInv Winv).mulVec ((unimodularSliceMatrix W).mulVec t))
        ≤ frobNorm (unimodularSliceLeftInv Winv) *
            euclidNorm ((unimodularSliceMatrix W).mulVec t) := euclidNorm_mulVec_le_frobNorm _ _
      _ ≤ R' := mul_le_mul_of_nonneg_left hAw (frobNorm_nonneg _)
  have hD_comp : IsCompact D := (isCompact_euclidBall_zero R').of_isClosed_subset hD_cl hD_ball
  have hD_conv : Convex ℝ D := by
    intro t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hsum
    change unimodularSliceMap W s (c₁ • t₁ + c₂ • t₂) ∈ C
    have hlin : unimodularSliceMap W s (c₁ • t₁ + c₂ • t₂) =
        c₁ • unimodularSliceMap W s t₁ + c₂ • unimodularSliceMap W s t₂ := by
      rw [unimodularSliceMap_eq_affine, unimodularSliceMap_eq_affine, unimodularSliceMap_eq_affine]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : unimodularSliceOffset W s i = (c₁ + c₂) * unimodularSliceOffset W s i := by
        rw [hsum, one_mul]
      linarith
    rw [hlin]
    exact hconv ht₁ ht₂ hc₁ hc₂ hsum
  exact ⟨hD_comp, hD_conv, hR'_nn, hD_ball⟩

private theorem homothety_props {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty) {a₀ xMin : Fin r → ℝ} {Rout : ℝ}
    (hball : C ⊆ euclidBall a₀ Rout) (hxMin : xMin ∈ C) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let C₀ : Set (Fin r → ℝ) := (fun x ↦ (1 - α) • xMin + α • x) '' C
    C₀ ⊆ C ∧ IsCompact C₀ ∧ Convex ℝ C₀ ∧ (interior C₀).Nonempty ∧ C₀ ⊆ euclidBall a₀ Rout := by
  intro C₀
  have hsub : C₀ ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    exact hconv hxMin hx (by linarith) hα0.le (by ring)
  have hcont : Continuous (fun x : Fin r → ℝ ↦ (1 - α) • xMin + α • x) :=
    continuous_const.add (continuous_id.const_smul α)
  have hC₀_comp : IsCompact C₀ := hcomp.image hcont
  have hC₀_conv : Convex ℝ C₀ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨c₁ • x₁ + c₂ • x₂, hconv hx₁ hx₂ hc₁ hc₂ hsum, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : (1 - α) * xMin i = (c₁ + c₂) * ((1 - α) * xMin i) := by rw [hsum, one_mul]
    linarith
  have hC₀_int : (interior C₀).Nonempty := by
    obtain ⟨z, hz⟩ := hint
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let z₀ : Fin r → ℝ := (1 - α) • xMin + α • z
    refine ⟨z₀, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hα0 hδ_pos))⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let x : Fin r → ℝ := z + α⁻¹ • (y - z₀)
    have hx_mem : x ∈ C := interior_subset (hδ_ball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsubx : x - z = α⁻¹ • (y - z₀) := by dsimp only [x]; ext i; simp
      rw [hsubx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα0)]
      exact (inv_mul_lt_iff₀ hα0).mpr hy))
    refine ⟨x, hx_mem, ?_⟩
    ext i
    simp only [x, z₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα0.ne']
    ring
  exact ⟨hsub, hC₀_comp, hC₀_conv, hC₀_int, hsub.trans hball⟩

/-- Helper loop testing a list of integer hyperplane shifts `s`, lifting any returned `t ∈ ℤ^r`
back via `W.mulVec (Fin.snoc t s)`. -/
private noncomputable def sliceSearchLoop {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)
    (solveSlice : ℤ → FreeM CompOp (Option (Fin r → ℤ))) :
    List ℤ → FreeM CompOp (Option (Fin (r + 1) → ℤ))
  | [] => pure none
  | s :: rest => do
    let res ← solveSlice s
    match res with
    | some t => pure (some (W.mulVec (Fin.snoc t s)))
    | none => sliceSearchLoop W solveSlice rest

private theorem sliceSearchLoop_spec {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)
    (solveSlice : ℤ → FreeM CompOp (Option (Fin r → ℤ))) (C₀ : Set (Fin (r + 1) → ℝ))
    (cBPR cDV stepBound : ℕ)
    (hsolve : ∀ s : ℤ,
      (match (solveSlice s).eval compInterp with
        | none => ∀ t : Fin r → ℤ, unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∉ C₀
        | some t => unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∈ C₀) ∧
      (solveSlice s).cost compInterp (compWeight cBPR cDV) ≤ stepBound) :
    ∀ shifts : List ℤ,
      (match (sliceSearchLoop W solveSlice shifts).eval compInterp with
        | none =>
            ∀ s ∈ shifts, ∀ t : Fin r → ℤ, unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∉ C₀
        | some z =>
            ∃ s ∈ shifts, ∃ t : Fin r → ℤ,
              z = W.mulVec (Fin.snoc t s) ∧ unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∈ C₀) ∧
      (sliceSearchLoop W solveSlice shifts).cost compInterp (compWeight cBPR cDV) ≤
        shifts.length * stepBound
  | [] => by
    simp [sliceSearchLoop]
  | s :: rest => by
    have ih := sliceSearchLoop_spec W solveSlice C₀ cBPR cDV stepBound hsolve rest
    have hs := hsolve s
    simp only [sliceSearchLoop, FreeM.eval_bind, FreeM.cost_bind, List.length_cons]
    cases hres : (solveSlice s).eval compInterp with
    | some t =>
      rw [hres] at hs
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      refine ⟨⟨s, List.mem_cons_self, t, rfl, hs.1⟩, ?_⟩
      have h1 : 1 * stepBound ≤ (rest.length + 1) * stepBound :=
        Nat.mul_le_mul_right stepBound (Nat.succ_le_succ (Nat.zero_le _))
      linarith [hs.2]
    | none =>
      rw [hres] at hs
      refine ⟨?_, ?_⟩
      · cases hrest : (sliceSearchLoop W solveSlice rest).eval compInterp with
        | none =>
          rw [hrest] at ih
          intro s' hs' t
          rcases List.mem_cons.mp hs' with rfl | hs_rest
          · exact hs.1 t
          · exact ih.1 s' hs_rest t
        | some z =>
          rw [hrest] at ih
          rcases ih.1 with ⟨s', hs', t, hz, hmem⟩
          exact ⟨s', List.mem_cons_of_mem s hs', t, hz, hmem⟩
      · have : (rest.length + 1) * stepBound = stepBound + rest.length * stepBound := by ring
        linarith [hs.2, ih.2]

/-- Deterministic convex integer feasibility algorithm of **Theorem 4**
(`thmconvexintegerfeas`, `main.tex:158–164, 793–864`). -/
noncomputable def convexIntFeasProg :
    ∀ (r : ℕ) (C : Set (Fin r → ℝ)), IsCompact C → Convex ℝ C →
      (a₀ : Fin r → ℝ) → (Rout : ℝ) → 0 ≤ Rout → C ⊆ euclidBall a₀ Rout →
      ℕ → FreeM CompOp (Option (Fin r → ℤ))
  | 0, C, hcomp, _, _, _, _, _, costA => do
    let res ← FreeM.lift (CompOp.convexMinPoly C hcomp 0 (by simp) costA)
    match res with
    | none => pure none
    | some _ => pure (some Fin.elim0)
  | r + 1, C, hcomp, hconv, a₀, Rout, hRout, hball, costA => by
    classical
    exact do
      let empRes ← FreeM.lift (CompOp.convexMinPoly C hcomp 0 (by simp) costA)
      match empRes with
      | none => pure none
      | some _ =>
        let thinRes ← thinDimReductionProg (Nat.succ_pos r) C hcomp Rout costA
        match thinRes with
        | .emptyInt => pure none
        | .slice a s =>
          let _ ← FreeM.lift (CompOp.unitStep ((r + 1) ^ 3 + 10))
          if ha : IsPrimitive a then
            let W := unimodularCompletion a
            let Winv := unimodularCompletionInv a
            have hWspec := unimodularCompletion_spec a ha
            have hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
            let recRes ← convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C}
              hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA
            match recRes with
            | none => pure none
            | some t => pure (some (W.mulVec (Fin.snoc t s)))
          else pure none
        | .fullDim =>
          if hint : (interior C).Nonempty then
            let wRes ← minWidthProg (Nat.succ_pos r) C hcomp a₀ Rout costA
            let a := wRes.1
            let ℓ := wRes.2.1
            let u := wRes.2.2.1
            let xMin := wRes.2.2.2
            let _ ← FreeM.lift (CompOp.unitStep ((r + 1) ^ 3 + 10))
            if hcond : IsPrimitive a ∧ xMin ∈ C then
              let W := unimodularCompletion a
              let Winv := unimodularCompletionInv a
              have hWspec := unimodularCompletion_spec a hcond.1
              let φ : ℝ := flatnessBound (r + 1)
              let w : ℝ := u - ℓ
              let sMin : ℤ := Int.ceil ℓ
              let shifts : List ℤ :=
                (List.range (8 * (r + 1) ^ 3 + 2)).map (fun j : ℕ ↦ sMin + (j : ℤ))
              if hwide : φ + 1 < w then
                let α : ℝ := (φ + 1) / w
                have hφ_pos : 0 < φ := flatnessBound_pos (Nat.succ_pos r)
                have hα0 : 0 < α := div_pos (by linarith) (by linarith)
                have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr hwide.le
                let C₀ : Set (Fin (r + 1) → ℝ) := (fun x ↦ (1 - α) • xMin + α • x) '' C
                have hC₀ := homothety_props hcomp hconv hint hball hcond.2 hα0 hα1
                sliceSearchLoop W (fun s ↦
                  let hD := unimodularSlice_props hC₀.2.1 hC₀.2.2.1 hRout hC₀.2.2.2.2 hWspec.2.1 s
                  convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C₀}
                    hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA) shifts
              else
                sliceSearchLoop W (fun s ↦
                  let hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
                  convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C}
                    hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA) shifts
            else pure none
          else pure none

/-- Explicit `r^{O(r)} A` recursion budget bound for Theorem 4. -/
def convexIntFeasBound (cDV r costA : ℕ) : ℕ :=
  (16 * 2 ^ cDV * (r + 1) ^ 3) ^ (r + 1) * (costA + 1)

private theorem convexIntFeasBound_step (cDV r costA : ℕ) :
    let m := r + 1
    costA + (2 ^ (cDV * m + 1) * 2 + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
      (2 ^ (cDV * m + 1) * (2 * costA + 2 * m + 1) + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
      (m ^ 3 + 10) + (8 * m ^ 3 + 2) * convexIntFeasBound cDV r costA ≤
      convexIntFeasBound cDV m costA := by
  intro m
  set C₀ : ℕ := 16 * 2 ^ cDV
  have hC₀_ge : 16 ≤ C₀ := by
    have : 1 ≤ 2 ^ cDV := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hm_ge : 1 ≤ m := Nat.succ_pos r
  have hm1_ge : 2 ≤ m + 1 := by omega
  have hcube_ge : 8 ≤ (m + 1) ^ 3 := by
    have : 2 ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left hm1_ge 3
    omega
  -- Monotonicity of base from `m` to `m + 1`.
  have hrec_mono : convexIntFeasBound cDV r costA ≤ (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) := by
    unfold convexIntFeasBound
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ m)
    exact Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) 3)
  have hbranch_le : 8 * m ^ 3 + 2 ≤ 10 * (m + 1) ^ 3 := by
    have : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith
  have hpart_rec : (8 * m ^ 3 + 2) * convexIntFeasBound cDV r costA ≤
      10 * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) := by
    calc (8 * m ^ 3 + 2) * convexIntFeasBound cDV r costA
        ≤ (10 * (m + 1) ^ 3) * ((C₀ * (m + 1) ^ 3) ^ m * (costA + 1)) :=
          Nat.mul_le_mul hbranch_le hrec_mono
      _ = 10 * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) := by ring
  -- Bound local work by `6 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1)`.
  have hpow_cDV : 2 ^ (cDV * m) ≤ (2 ^ cDV) ^ m := by rw [Nat.pow_mul]
  have hpow_base : (2 ^ cDV) ^ m * (m + 1) ^ m ≤ (C₀ * (m + 1) ^ 3) ^ m := by
    rw [← Nat.mul_pow]
    refine Nat.pow_le_pow_left ?_ m
    have h1 : 2 ^ cDV ≤ C₀ := by dsimp only [C₀]; omega
    have h2 : m + 1 ≤ (m + 1) ^ 3 := by
      have : (m + 1) ^ 1 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    exact Nat.mul_le_mul h1 h2
  have hpow_m_ge : 1 ≤ (m + 1) ^ m := Nat.one_le_pow _ _ (by omega)
  have h2cm : 2 ^ (cDV * m) ≤ (C₀ * (m + 1) ^ 3) ^ m := by
    calc 2 ^ (cDV * m) ≤ (2 ^ cDV) ^ m := hpow_cDV
      _ = (2 ^ cDV) ^ m * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ cDV) ^ m * (m + 1) ^ m := Nat.mul_le_mul_left _ hpow_m_ge
      _ ≤ (C₀ * (m + 1) ^ 3) ^ m := hpow_base
  have hC₀_pow : 16 * (m + 1) ^ 3 ≤ (C₀ * (m + 1) ^ 3) ^ m := by
    calc 16 * (m + 1) ^ 3 ≤ C₀ * (m + 1) ^ 3 := Nat.mul_le_mul_right _ hC₀_ge
      _ = (C₀ * (m + 1) ^ 3) ^ 1 := (pow_one _).symm
      _ ≤ (C₀ * (m + 1) ^ 3) ^ m := Nat.pow_le_pow_right (by nlinarith) hm_ge
  have h2dv_ge : 1 ≤ 2 ^ cDV := Nat.one_le_pow _ _ (by norm_num)
  have hlocal_simple :
      costA + (2 ^ (cDV * m + 1) * 2 + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
        (2 ^ (cDV * m + 1) * (2 * costA + 2 * m + 1) + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
        (m ^ 3 + 10) ≤
        (4 * 2 ^ (cDV * m) * (2 * m + 3) + 15 * (m + 1) ^ 3 + 60) * (costA + 1) := by
    have hpow1 : 2 ^ (cDV * m + 1) = 2 * 2 ^ (cDV * m) := by rw [pow_succ, mul_comm]
    rw [hpow1]
    have h1 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : m ≤ (m + 1) ^ 3 := by nlinarith
    have hexp_part :
        2 * 2 ^ (cDV * m) * 2 + 2 * 2 ^ (cDV * m) * (2 * costA + 2 * m + 1) ≤
          4 * 2 ^ (cDV * m) * (2 * m + 3) * (costA + 1) := by
      have hfac : 2 * costA + 2 * m + 3 ≤ 2 * (2 * m + 3) * (costA + 1) := by nlinarith
      calc 2 * 2 ^ (cDV * m) * 2 + 2 * 2 ^ (cDV * m) * (2 * costA + 2 * m + 1)
          = 2 * 2 ^ (cDV * m) * (2 * costA + 2 * m + 3) := by ring
        _ ≤ 2 * 2 ^ (cDV * m) * (2 * (2 * m + 3) * (costA + 1)) :=
            Nat.mul_le_mul_left _ hfac
        _ = 4 * 2 ^ (cDV * m) * (2 * m + 3) * (costA + 1) := by ring
    have hpoly_part :
        costA + ((m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
          ((m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) + (m ^ 3 + 10) ≤
          (15 * (m + 1) ^ 3 + 60) * (costA + 1) := by
      have hA : costA + (m + 3) * costA + (m + 3) * costA ≤ (2 * m + 7) * costA := by
        nlinarith
      have hB : 2 * m + 7 ≤ 15 * (m + 1) ^ 3 + 60 := by nlinarith
      have hC : 6 * m ^ 3 + 10 * m + 20 + (6 * m ^ 3 + 10 * m + 20) + (m ^ 3 + 10) ≤
          15 * (m + 1) ^ 3 + 60 := by nlinarith
      have hAC : (2 * m + 7) * costA ≤ (15 * (m + 1) ^ 3 + 60) * costA :=
        Nat.mul_le_mul_right costA hB
      nlinarith
    have hdist :
        (4 * 2 ^ (cDV * m) * (2 * m + 3) + 15 * (m + 1) ^ 3 + 60) * (costA + 1) =
          4 * 2 ^ (cDV * m) * (2 * m + 3) * (costA + 1) +
            (15 * (m + 1) ^ 3 + 60) * (costA + 1) := by ring
    linarith
  have hcoeff_le :
      4 * 2 ^ (cDV * m) * (2 * m + 3) + 15 * (m + 1) ^ 3 + 60 ≤
        6 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m := by
    have hA : 4 * 2 ^ (cDV * m) * (2 * m + 3) ≤
        4 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m := by
      have h2m3 : 2 * m + 3 ≤ (m + 1) ^ 3 := by nlinarith
      calc 4 * 2 ^ (cDV * m) * (2 * m + 3)
          ≤ 4 * (C₀ * (m + 1) ^ 3) ^ m * (m + 1) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2cm) h2m3
        _ = 4 * 1 * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m := by ring
        _ ≤ 4 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2dv_ge))
    have hB : 15 * (m + 1) ^ 3 + 60 ≤ 2 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m := by
      have hB1 : 15 * (m + 1) ^ 3 + 60 ≤ 23 * (m + 1) ^ 3 := by nlinarith
      have hB2 : 23 * (m + 1) ^ 3 ≤ 2 * 1 * (m + 1) ^ 3 * (16 * (m + 1) ^ 3) := by nlinarith
      calc 15 * (m + 1) ^ 3 + 60
          ≤ 2 * 1 * (m + 1) ^ 3 * (16 * (m + 1) ^ 3) := hB1.trans hB2
        _ ≤ 2 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2dv_ge)) hC₀_pow
    linarith
  have hpart_local :
      costA + (2 ^ (cDV * m + 1) * 2 + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
        (2 ^ (cDV * m + 1) * (2 * costA + 2 * m + 1) + (m + 3) * costA + 6 * m ^ 3 + 10 * m + 20) +
        (m ^ 3 + 10) ≤
        6 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) :=
    hlocal_simple.trans (Nat.mul_le_mul_right _ hcoeff_le)
  have htotal_rhs :
      10 * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) +
        6 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) ≤
        convexIntFeasBound cDV m costA := by
    have h10 : 10 ≤ 10 * 2 ^ cDV := by nlinarith
    have hsum : 10 * (m + 1) ^ 3 + 6 * 2 ^ cDV * (m + 1) ^ 3 ≤ C₀ * (m + 1) ^ 3 := by
      dsimp only [C₀]; nlinarith
    calc 10 * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) +
          6 * 2 ^ cDV * (m + 1) ^ 3 * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1)
        = (10 * (m + 1) ^ 3 + 6 * 2 ^ cDV * (m + 1) ^ 3) *
            (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) := by ring
      _ ≤ (C₀ * (m + 1) ^ 3) * (C₀ * (m + 1) ^ 3) ^ m * (costA + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum)
      _ = (C₀ * (m + 1) ^ 3) ^ (m + 1) * (costA + 1) := by rw [pow_succ'] ; ring
      _ = convexIntFeasBound cDV m costA := rfl
  linarith

/-- **Theorem 4 (`thmconvexintegerfeas`, `main.tex:158–164, 793–864`)**: Deterministic convex
integer feasibility decides `C ∩ ℤ^r ≠ ∅` and returns an integer witness in `r^{O(r)} A`
operations (`convexIntFeasBound cDV r costA`). -/
theorem thmconvexintegerfeas :
    ∀ (r : ℕ) (C : Set (Fin r → ℝ)) (hcomp : IsCompact C) (hconv : Convex ℝ C)
      (a₀ : Fin r → ℝ) (Rout : ℝ) (hRout : 0 ≤ Rout) (hball : C ⊆ euclidBall a₀ Rout)
      (costA cBPR cDV : ℕ),
      (match (convexIntFeasProg r C hcomp hconv a₀ Rout hRout hball costA).eval compInterp with
        | none => ∀ z : Fin r → ℤ, (fun i ↦ (z i : ℝ)) ∉ C
        | some z => (fun i ↦ (z i : ℝ)) ∈ C) ∧
      (convexIntFeasProg r C hcomp hconv a₀ Rout hRout hball costA).cost compInterp
          (compWeight cBPR cDV) ≤
        convexIntFeasBound cDV r costA
  | 0, C, hcomp, _, _, _, _, _, costA, cBPR, cDV => by
    simp only [convexIntFeasProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind,
      FreeM.cost_lift, compWeight_convexMinPoly]
    have hspec := compInterp_convexMinPoly_spec C hcomp 0 (by simp) costA
    have hbound : costA ≤ convexIntFeasBound cDV 0 costA := by
      unfold convexIntFeasBound
      simp only [zero_add, one_pow, mul_one, pow_one]
      have : 1 ≤ 16 * 2 ^ cDV := by
        have := Nat.one_le_pow cDV 2 (by norm_num); omega
      nlinarith
    cases hres : compInterp (CompOp.convexMinPoly C hcomp 0 (by simp) costA) with
    | none =>
      rw [hres] at hspec
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      exact ⟨fun z hz ↦ by rw [hspec] at hz; exact Set.notMem_empty _ hz, hbound⟩
    | some p =>
      rcases p with ⟨_, x⟩
      rw [hres] at hspec
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      refine ⟨?_, hbound⟩
      have heq : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℤ) : ℝ)) = x := funext fun i ↦ Fin.elim0 i
      rw [heq]; exact hspec.1
  | r + 1, C, hcomp, hconv, a₀, Rout, hRout, hball, costA, cBPR, cDV => by
    classical
    have hstep_bd := convexIntFeasBound_step cDV r costA
    dsimp only at hstep_bd
    simp only [convexIntFeasProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind,
      FreeM.cost_lift, compWeight_convexMinPoly]
    have hemp_spec := compInterp_convexMinPoly_spec C hcomp 0 (by simp) costA
    cases hemp : compInterp (CompOp.convexMinPoly C hcomp 0 (by simp) costA) with
    | none =>
      rw [hemp] at hemp_spec
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      exact ⟨fun z hz ↦ by rw [hemp_spec] at hz; exact Set.notMem_empty _ hz, by omega⟩
    | some p0 =>
      rw [hemp] at hemp_spec
      dsimp only
      simp only [FreeM.eval_bind, FreeM.cost_bind]
      have hthin := lemthindimensionreduction (r := r + 1) (Nat.succ_pos r) hcomp hconv hball
        costA cBPR cDV
      cases htr : (thinDimReductionProg (r := r + 1) (Nat.succ_pos r) C hcomp Rout costA).eval
          compInterp with
      | emptyInt =>
        rw [htr] at hthin
        have htc := hthin.2
        dsimp only
        simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
        exact ⟨hthin.1, by omega⟩
      | slice a s =>
        rw [htr] at hthin
        obtain ⟨⟨ha_prim, hslice_all⟩, hthin_cost⟩ := hthin
        dsimp only
        simp only [ha_prim, ↓reduceDIte, FreeM.eval_bind, FreeM.cost_bind,
          FreeM.cost_lift, compWeight_unitStep]
        let W := unimodularCompletion a
        have hWspec := unimodularCompletion_spec a ha_prim
        have hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
        have hrec := thmconvexintegerfeas r {t | unimodularSliceMap W s t ∈ C}
          hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA cBPR cDV
        have hbij := unimodularSliceMap_int_bijection hWspec.1 hWspec.2.2 s
        have hrec_le : convexIntFeasBound cDV r costA ≤
            (8 * (r + 1) ^ 3 + 2) * convexIntFeasBound cDV r costA :=
          Nat.le_mul_of_pos_left _ (by omega)
        cases hrr : (convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C}
            hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA).eval compInterp with
        | none =>
          rw [hrr] at hrec
          simp only [FreeM.eval_pure, FreeM.cost_pure]
          refine ⟨fun z hz ↦ ?_, ?_⟩
          · obtain ⟨t, ht⟩ := hbij.2 z (hslice_all z hz)
            have hmem : unimodularSliceMap W s (fun j ↦ (t j : ℝ)) ∈ C := by
              rw [← (hbij.1 t).1, ht]; exact hz
            exact hrec.1 t hmem
          · calc _ ≤ costA + ((2 ^ (cDV * (r + 1) + 1) * 2 + (r + 1 + 3) * costA +
                    6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                  (((r + 1) ^ 3 + 10) + (convexIntFeasBound cDV r costA + 0))) :=
                Nat.add_le_add_left (Nat.add_le_add hthin_cost
                  (Nat.add_le_add_left (Nat.add_le_add_right hrec.2 0) _)) costA
              _ ≤ convexIntFeasBound cDV (r + 1) costA := by omega
        | some t =>
          rw [hrr] at hrec
          simp only [FreeM.eval_pure, FreeM.cost_pure]
          refine ⟨?_, ?_⟩
          · rw [(hbij.1 t).1]
            exact hrec.1
          · calc _ ≤ costA + ((2 ^ (cDV * (r + 1) + 1) * 2 + (r + 1 + 3) * costA +
                    6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                  (((r + 1) ^ 3 + 10) + (convexIntFeasBound cDV r costA + 0))) :=
                Nat.add_le_add_left (Nat.add_le_add hthin_cost
                  (Nat.add_le_add_left (Nat.add_le_add_right hrec.2 0) _)) costA
              _ ≤ convexIntFeasBound cDV (r + 1) costA := by omega
      | fullDim =>
        rw [htr] at hthin
        obtain ⟨hint, hthin_cost⟩ := hthin
        dsimp only
        simp only [hint, ↓reduceDIte, FreeM.eval_bind, FreeM.cost_bind,
          FreeM.cost_lift, compWeight_unitStep]
        have hmw := lemminimumwidth (r := r + 1) (Nat.succ_pos r) hcomp hconv hint hRout hball
          costA cBPR cDV
        let wRes := (minWidthProg (r := r + 1) (Nat.succ_pos r) C hcomp a₀ Rout costA).eval
          compInterp
        let a := wRes.1
        let ℓ := wRes.2.1
        let u := wRes.2.2.1
        let xMin := wRes.2.2.2
        obtain ⟨⟨ha_prim, ha_lw, hxMin_mem, hxMin_dot, hℓ_le, hu_ge, hgap⟩, hmw_cost⟩ := hmw
        have hcond : IsPrimitive wRes.1 ∧ wRes.2.2.2 ∈ C := ⟨ha_prim, hxMin_mem⟩
        dsimp only [wRes] at hcond
        simp only [hcond, and_self, ↓reduceDIte]
        let W := unimodularCompletion a
        have hWspec := unimodularCompletion_spec a ha_prim
        have hbij := unimodularSliceMap_int_bijection hWspec.1 hWspec.2.2
        let φ : ℝ := flatnessBound (r + 1)
        let w : ℝ := u - ℓ
        let sMin : ℤ := Int.ceil ℓ
        let shifts : List ℤ :=
          (List.range (8 * (r + 1) ^ 3 + 2)).map (fun j : ℕ ↦ sMin + (j : ℤ))
        have hshifts_len : shifts.length = 8 * (r + 1) ^ 3 + 2 := by
          simp [shifts]
        have hφ_eq : φ = 8 * ((r + 1 : ℕ) : ℝ) ^ 3 := flatnessBound_eq (r + 1)
        have hmem_shifts : ∀ s : ℤ, ℓ ≤ (s : ℝ) → (s : ℝ) ≤ ℓ + (φ + 1) → s ∈ shifts := by
          intro s hs_lo hs_hi
          have hs_ge : sMin ≤ s := Int.ceil_le.mpr hs_lo
          have hcl : ℓ ≤ (sMin : ℝ) := Int.le_ceil ℓ
          have hdiff_lt : (s : ℝ) - (sMin : ℝ) < φ + 2 := by linarith
          have hφ_cast : φ + 2 = ((8 * (r + 1) ^ 3 + 2 : ℕ) : ℝ) := by
            rw [hφ_eq]; push_cast; ring
          rw [hφ_cast] at hdiff_lt
          have hdiff_int : s - sMin < ((8 * (r + 1) ^ 3 + 2 : ℕ) : ℤ) := by
            exact_mod_cast hdiff_lt
          have hj_lt : (s - sMin).toNat < 8 * (r + 1) ^ 3 + 2 := by omega
          refine List.mem_map.mpr ⟨(s - sMin).toNat, List.mem_range.mpr hj_lt, ?_⟩
          omega
        by_cases hwide : φ + 1 < w
        · have hwide' : flatnessBound (r + 1) + 1 < wRes.2.2.1 - wRes.2.1 := hwide
          dsimp only [wRes] at hwide'
          simp only [hwide', ↓reduceDIte]
          let α : ℝ := (φ + 1) / w
          have hφ_pos : 0 < φ := flatnessBound_pos (Nat.succ_pos r)
          have hα0 : 0 < α := div_pos (by linarith) (by linarith)
          have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr hwide.le
          let C₀ : Set (Fin (r + 1) → ℝ) := (fun x ↦ (1 - α) • xMin + α • x) '' C
          have hC₀ := homothety_props hcomp hconv hint hball hxMin_mem hα0 hα1
          have hloop := sliceSearchLoop_spec W (fun s ↦
              let hD := unimodularSlice_props hC₀.2.1 hC₀.2.2.1 hRout hC₀.2.2.2.2 hWspec.2.1 s
              convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C₀}
                hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA)
            C₀ cBPR cDV (convexIntFeasBound cDV r costA)
            (fun s ↦ by
              let hD := unimodularSlice_props hC₀.2.1 hC₀.2.2.1 hRout hC₀.2.2.2.2 hWspec.2.1 s
              exact thmconvexintegerfeas r {t | unimodularSliceMap W s t ∈ C₀}
                hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA cBPR cDV)
            shifts
          rw [hshifts_len] at hloop
          refine ⟨?_, ?_⟩
          · cases hres_loop : (sliceSearchLoop W (fun s ↦
                let hD := unimodularSlice_props hC₀.2.1 hC₀.2.2.1 hRout hC₀.2.2.2.2 hWspec.2.1 s
                convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C₀}
                  hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA) shifts).eval compInterp with
            | some z =>
              rw [hres_loop] at hloop
              rcases hloop.1 with ⟨s, _, t, rfl, hmem⟩
              dsimp only
              rw [(hbij s).1 t |>.1]
              exact hC₀.1 hmem
            | none =>
              rw [hres_loop] at hloop
              -- Contradiction with Flatness Theorem: `latticeWidth C₀ = φ + 1 > φ`.
              have hlw_C₀ : latticeWidth C₀ = φ + 1 := by
                have hC_ne : C.Nonempty := ⟨xMin, hxMin_mem⟩
                rw [latticeWidth_homothety (Nat.succ_pos r) hcomp hC_ne xMin hα0, ← ha_lw, ← hgap]
                change ((φ + 1) / w) * w = φ + 1
                exact div_mul_cancel₀ _ (by linarith)
              obtain ⟨z₀, hz₀_int⟩ := exists_int_mem_interior_of_flatnessBound_lt (Nat.succ_pos r)
                hC₀.2.1 hC₀.2.2.1 hC₀.2.2.2.1 (by rw [hlw_C₀]; linarith)
              have hz₀_C₀ : (fun i ↦ (z₀ i : ℝ)) ∈ C₀ := interior_subset hz₀_int
              rcases hz₀_C₀ with ⟨x, hx, hxz⟩
              set s₀ : ℤ := ∑ i, a i * z₀ i
              have hs₀_eq : (s₀ : ℝ) = (1 - α) * ℓ + α * ∑ i, (a i : ℝ) * x i := by
                have hcast : (s₀ : ℝ) = ∑ i, (a i : ℝ) * (z₀ i : ℝ) := by
                  dsimp only [s₀]; push_cast; rfl
                have hzi : ∀ i, (z₀ i : ℝ) = ((1 - α) • xMin + α • x) i :=
                  fun i ↦ (congrFun hxz i).symm
                have hdot0 : ∑ i, (a i : ℝ) * xMin i = ℓ := hxMin_dot
                rw [hcast, ← hdot0]
                simp_rw [hzi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have hexp : ∀ i, (a i : ℝ) * ((1 - α) * xMin i + α * x i) =
                    (1 - α) * ((a i : ℝ) * xMin i) + α * ((a i : ℝ) * x i) := fun i ↦ by ring
                simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hs₀_lo : ℓ ≤ (s₀ : ℝ) := by
                have := hℓ_le x hx; nlinarith
              have hs₀_hi : (s₀ : ℝ) ≤ ℓ + (φ + 1) := by
                have hx_le := hu_ge x hx
                have hαw : α * w = φ + 1 := div_mul_cancel₀ _ (by linarith)
                nlinarith
              have hs₀_mem : s₀ ∈ shifts := hmem_shifts s₀ hs₀_lo hs₀_hi
              obtain ⟨t, ht⟩ := (hbij s₀).2 z₀ rfl
              have hmem_t : unimodularSliceMap W s₀ (fun j ↦ (t j : ℝ)) ∈ C₀ := by
                rw [← ((hbij s₀).1 t).1, ht]
                exact ⟨x, hx, hxz⟩
              exact False.elim (hloop.1 s₀ hs₀_mem t hmem_t)
          · calc _ ≤ costA + ((2 ^ (cDV * (r + 1) + 1) * 2 + (r + 1 + 3) * costA +
                    6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                  ((2 ^ (cDV * (r + 1) + 1) * (2 * costA + 2 * (r + 1) + 1) +
                      (r + 1 + 3) * costA + 6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                    (((r + 1) ^ 3 + 10) +
                      (8 * (r + 1) ^ 3 + 2) * convexIntFeasBound cDV r costA))) :=
                Nat.add_le_add_left (Nat.add_le_add hthin_cost
                  (Nat.add_le_add hmw_cost (Nat.add_le_add_left hloop.2 _))) costA
              _ ≤ convexIntFeasBound cDV (r + 1) costA := by omega
        · have hwide' : ¬(flatnessBound (r + 1) + 1 < wRes.2.2.1 - wRes.2.1) := hwide
          dsimp only [wRes] at hwide'
          simp only [hwide', ↓reduceDIte]
          have hloop := sliceSearchLoop_spec W (fun s ↦
              let hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
              convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C}
                hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA)
            C cBPR cDV (convexIntFeasBound cDV r costA)
            (fun s ↦ by
              let hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
              exact thmconvexintegerfeas r {t | unimodularSliceMap W s t ∈ C}
                hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA cBPR cDV)
            shifts
          rw [hshifts_len] at hloop
          refine ⟨?_, ?_⟩
          · cases hres_loop : (sliceSearchLoop W (fun s ↦
                let hD := unimodularSlice_props hcomp hconv hRout hball hWspec.2.1 s
                convexIntFeasProg r {t | unimodularSliceMap W s t ∈ C}
                  hD.1 hD.2.1 0 _ hD.2.2.1 hD.2.2.2 costA) shifts).eval compInterp with
            | some z =>
              rw [hres_loop] at hloop
              rcases hloop.1 with ⟨s, _, t, rfl, hmem⟩
              dsimp only
              rw [(hbij s).1 t |>.1]
              exact hmem
            | none =>
              rw [hres_loop] at hloop
              intro z hz
              set s₀ : ℤ := ∑ i, a i * z i
              have hcast : (s₀ : ℝ) = ∑ i, (a i : ℝ) * (z i : ℝ) := by
                dsimp only [s₀]; push_cast; rfl
              have hs₀_lo : ℓ ≤ (s₀ : ℝ) := by rw [hcast]; exact hℓ_le _ hz
              have hs₀_hi : (s₀ : ℝ) ≤ ℓ + (φ + 1) := by
                have hu_z : (s₀ : ℝ) ≤ u := by rw [hcast]; exact hu_ge _ hz
                have hw_le : w ≤ φ + 1 := le_of_not_gt hwide
                linarith
              have hs₀_mem : s₀ ∈ shifts := hmem_shifts s₀ hs₀_lo hs₀_hi
              obtain ⟨t, ht⟩ := (hbij s₀).2 z rfl
              have hmem_t : unimodularSliceMap W s₀ (fun j ↦ (t j : ℝ)) ∈ C := by
                rw [← ((hbij s₀).1 t).1, ht]; exact hz
              exact hloop.1 s₀ hs₀_mem t hmem_t
          · calc _ ≤ costA + ((2 ^ (cDV * (r + 1) + 1) * 2 + (r + 1 + 3) * costA +
                    6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                  ((2 ^ (cDV * (r + 1) + 1) * (2 * costA + 2 * (r + 1) + 1) +
                      (r + 1 + 3) * costA + 6 * (r + 1) ^ 3 + 10 * (r + 1) + 20) +
                    (((r + 1) ^ 3 + 10) +
                      (8 * (r + 1) ^ 3 + 2) * convexIntFeasBound cDV r costA))) :=
                Nat.add_le_add_left (Nat.add_le_add hthin_cost
                  (Nat.add_le_add hmw_cost (Nat.add_le_add_left hloop.2 _))) costA
              _ ≤ convexIntFeasBound cDV (r + 1) costA := by omega

/-- Corollary of **Theorem 4 (`main.tex:162–164`)**: when `r = O(n)` (`r ≤ cR * n`) and
`costA ≤ (n + 2) ^ (cA * (n + 1))`, the operation count of `convexIntFeasProg` is `n^{O(n)}`. -/
theorem thmconvexintegerfeas_nn (cDV cR cA : ℕ) :
    ∃ C : ℕ, ∀ (n r costA : ℕ), r ≤ cR * n → costA ≤ (n + 2) ^ (cA * (n + 1)) →
      convexIntFeasBound cDV r costA ≤ (n + 2) ^ (C * (n + 1)) := by
  let K : ℕ := cDV + 4 + 3 * (cR + 1)
  refine ⟨K * (cR + 1) + cA + 1, fun n r costA hr hcostA ↦ ?_⟩
  unfold convexIntFeasBound
  have hn2 : 2 ≤ n + 2 := by omega
  have hbase : 16 * 2 ^ cDV * (r + 1) ^ 3 ≤ (n + 2) ^ K := by
    have h1 : 16 * 2 ^ cDV ≤ (n + 2) ^ (cDV + 4) := by
      have h16 : 16 * 2 ^ cDV = 2 ^ (cDV + 4) := by
        rw [pow_add]; norm_num; ring
      rw [h16]
      exact Nat.pow_le_pow_left hn2 _
    have h2 : r + 1 ≤ (n + 2) ^ (cR + 1) := by
      have hle : r + 1 ≤ (cR + 1) * (n + 2) := by nlinarith
      have hpow : (cR + 1) * (n + 2) ≤ 2 ^ cR * (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      have h2n : 2 ^ cR * (n + 2) ≤ (n + 2) ^ cR * (n + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn2 cR)
      calc r + 1 ≤ (n + 2) ^ cR * (n + 2) := hle.trans (hpow.trans h2n)
        _ = (n + 2) ^ (cR + 1) := (pow_succ (n + 2) cR).symm
    have h3 : (r + 1) ^ 3 ≤ (n + 2) ^ (3 * (cR + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left h2 3
    calc 16 * 2 ^ cDV * (r + 1) ^ 3
        ≤ (n + 2) ^ (cDV + 4) * (n + 2) ^ (3 * (cR + 1)) := Nat.mul_le_mul h1 h3
      _ = (n + 2) ^ K := by rw [← pow_add]
  have hexp_le : r + 1 ≤ (cR + 1) * (n + 1) := by nlinarith
  have hpart1 : (16 * 2 ^ cDV * (r + 1) ^ 3) ^ (r + 1) ≤
      (n + 2) ^ (K * (cR + 1) * (n + 1)) := by
    calc (16 * 2 ^ cDV * (r + 1) ^ 3) ^ (r + 1)
        ≤ ((n + 2) ^ K) ^ (r + 1) := Nat.pow_le_pow_left hbase _
      _ = (n + 2) ^ (K * (r + 1)) := (pow_mul _ _ _).symm
      _ ≤ (n + 2) ^ (K * ((cR + 1) * (n + 1))) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hexp_le)
      _ = (n + 2) ^ (K * (cR + 1) * (n + 1)) := by rw [mul_assoc]
  have hpart2 : costA + 1 ≤ (n + 2) ^ ((cA + 1) * (n + 1)) := by
    have hge1 : 1 ≤ (n + 2) ^ (cA * (n + 1)) := Nat.one_le_pow _ _ (by omega)
    have h2 : costA + 1 ≤ 2 * (n + 2) ^ (cA * (n + 1)) := by omega
    have h2n : 2 ≤ (n + 2) ^ (n + 1) := by
      calc 2 ≤ n + 2 := hn2
        _ = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
    calc costA + 1 ≤ (n + 2) ^ (n + 1) * (n + 2) ^ (cA * (n + 1)) :=
          h2.trans (Nat.mul_le_mul_right _ h2n)
      _ = (n + 2) ^ (n + 1 + cA * (n + 1)) := (pow_add _ _ _).symm
      _ = (n + 2) ^ ((cA + 1) * (n + 1)) := by congr 1; ring
  calc (16 * 2 ^ cDV * (r + 1) ^ 3) ^ (r + 1) * (costA + 1)
      ≤ (n + 2) ^ (K * (cR + 1) * (n + 1)) * (n + 2) ^ ((cA + 1) * (n + 1)) :=
        Nat.mul_le_mul hpart1 hpart2
    _ = (n + 2) ^ (K * (cR + 1) * (n + 1) + (cA + 1) * (n + 1)) := (pow_add _ _ _).symm
    _ = (n + 2) ^ ((K * (cR + 1) + cA + 1) * (n + 1)) := by congr 1; ring

end Papers.arxiv_2608_00795
