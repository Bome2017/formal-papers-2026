module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics", arXiv:2603.16488 (v1),
   https://arxiv.org/abs/2603.16488v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16488.Exterior4D
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 4D Closed Loops, Polygonal Stress Loops, and Rigid-Body Transport

Formalizes the 4D loop bivector area representation for stress resultants and generalized
infinitesimal displacements, 3D bar equilibrium and rigid-body kinematic transport, 4D shear
transport invariance, and the beam force and Legendre-hybrid triangular stress loops from Allan
McRobie's *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics*
(`arXiv:2603.16488v1`).

## Main declarations

- `ClosedLoop4D`, `loopBivectorArea`, `loopBivectorArea_translate`, `loopBivectorArea_mapLinear`,
  `extCoordEquiv_loopBivectorArea_pair`: closed $C^1$ loops in $\mathbb{R}^4$, oriented bivector
  area $\frac{1}{2}\int_a^b \gamma(t)\wedge\gamma'(t)\,dt$, translation invariance, linear
  pushforward, and coordinate projections.
- `PolygonalLoop4D`, `polyBivectorArea`, `polyBivectorArea_translate`, `polyBivectorArea_mapLinear`:
  closed polygonal loops in $\mathbb{R}^4$, discrete oriented bivector area, translation
  invariance, and linear pushforward.
- `exists_closedLoop4D_stressBivector`, `exists_closedLoop4D_dispBivector`,
  `exists_polygonalLoop4D_stressBivector`: realization of arbitrary 4D stress and displacement
  bivectors by smooth closed loops and 7-vertex polygonal loops.
- `cross3`, `IsBarEquilibrium`, `totalMomentAboutOrigin`, `isBarEquilibrium_iff_totalMoment_eq`,
  `IsRigidBodyKinematics`, `rigidBodyRefVelocity`, `isRigidBodyKinematics_iff_refVelocity_eq`:
  3D cross product, moment transport, and rigid-body velocity transport.
- `shearMap4D`, `exteriorMap_shearMap4D_stressBivector`, `exteriorMap_shearMap4D_dispBivector`,
  `loopBivectorArea_map_shearMap4D`, `virtualWork4D_transport_invariant`: 4D shear representation
  of lever-arm transport and invariance of 4D Virtual Work under bar equilibrium and rigid-body
  kinematic transport.
- `legendreHybridMap`, `exteriorMap_legendreHybridMap_stressBivector`, `beamForceLoop`,
  `polyBivectorArea_beamForceLoop`, `beamLocalStressLoop`, `polyBivectorArea_beamLocalStressLoop`,
  `beamTriangularStressLoop`, `polyBivectorArea_beamTriangularStressLoop`,
  `beamTriangularStressLoop_moment_eq_flag`: Legendre-hybrid stress-space transformation,
  triangular beam force diagram, evolving local stress loop along a beam, and Figure 7 shorthand.

## Source correspondence

- Section 1, Equations (1)–(2) (`IsBarEquilibrium`, `IsRigidBodyKinematics`, `shearMap4D`,
  `exteriorMap_shearMap4D_stressBivector`, `exteriorMap_shearMap4D_dispBivector`): transport of
  moments and infinitesimal displacements along a bar $\mathbf{X}$.
- Section 1.2, Figures 3–4 (`ClosedLoop4D`, `loopBivectorArea`, `PolygonalLoop4D`,
  `polyBivectorArea`, `exists_closedLoop4D_stressBivector`, `exists_closedLoop4D_dispBivector`,
  `exists_polygonalLoop4D_stressBivector`): 4D loop representation of stress and displacement
  bivectors.
- Section 2.2.1, Figures 6–7 (`legendreHybridMap`, `beamForceLoop`, `beamLocalStressLoop`,
  `beamTriangularStressLoop`, `beamTriangularStressLoop_moment_eq_flag`): dual stress-space
  triangular force loop, Legendre-hybrid local moment loop with $u = 2$, and flag shorthand.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2603_16488

/-! ### Private basis and exterior-algebra helpers -/

private theorem b4_apply (i j : Fin 4) : b4 i j = if j = i then 1 else 0 := by
  rw [b4_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem sum_smul_b4 (v : E4) : ∑ i : Fin 4, v i • b4 i = v := by
  ext j
  simp [b4_apply]

private theorem extBasis_of_strictMono {n : ℕ} (s : Finset (Fin 4)) (hs : s.card = n)
    (f : Fin n → Fin 4) (hmem : ∀ k, f k ∈ s) (hmono : StrictMono f) :
    extBasis s = ExteriorAlgebra.ιMulti ℝ n (fun k ↦ b4 (f k)) := by
  rw [extBasis_def, ExteriorAlgebra.basis_apply_ofCard b4.toBasis hs]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hord : ⇑((Set.powersetCard.ofCard hs).val.orderEmbOfFin
      (Set.powersetCard.ofCard hs).prop) = f := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro k
      simpa using hmem k
    · exact hmono
  change ExteriorAlgebra.ιMulti ℝ n (b4.toBasis ∘
    ⇑((Set.powersetCard.ofCard hs).val.orderEmbOfFin (Set.powersetCard.ofCard hs).prop)) = _
  rw [hord]
  rfl

private theorem extBasis_pair {i j : Fin 4} (hij : i < j) :
    extBasis {i, j} = e4 i * e4 j := by
  rw [extBasis_of_strictMono {i, j} (Finset.card_pair hij.ne) ![i, j]
    (fun k ↦ by fin_cases k <;> simp)
    (Fin.strictMono_iff_lt_succ.2 (fun k ↦ by fin_cases k; exact hij))]
  simp [ExteriorAlgebra.ιMulti_apply, e4_def, Matrix.vecTail]

private theorem iota_mul_iota_eq_basis (v w : E4) :
    ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w =
      (v 0 * w 1 - v 1 * w 0) • extBasis {0, 1} +
      (v 0 * w 2 - v 2 * w 0) • extBasis {0, 2} +
      (v 0 * w 3 - v 3 * w 0) • extBasis {0, 3} +
      (v 1 * w 2 - v 2 * w 1) • extBasis {1, 2} +
      (v 1 * w 3 - v 3 * w 1) • extBasis {1, 3} +
      (v 2 * w 3 - v 3 * w 2) • extBasis {2, 3} := by
  have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 4, v i • e4 i := by
    conv_lhs => rw [← sum_smul_b4 v]
    simp [map_sum, map_smul, e4_def]
  have hw : ExteriorAlgebra.ι ℝ w = ∑ j : Fin 4, w j • e4 j := by
    conv_lhs => rw [← sum_smul_b4 w]
    simp [map_sum, map_smul, e4_def]
  rw [hv, hw, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  rw [e4_mul_self 0, e4_mul_self 1, e4_mul_self 2, e4_mul_self 3]
  rw [e4_mul_comm 1 0, e4_mul_comm 2 0, e4_mul_comm 3 0,
    e4_mul_comm 2 1, e4_mul_comm 3 1, e4_mul_comm 3 2]
  rw [← extBasis_pair (by decide : (0 : Fin 4) < 1),
    ← extBasis_pair (by decide : (0 : Fin 4) < 2),
    ← extBasis_pair (by decide : (0 : Fin 4) < 3),
    ← extBasis_pair (by decide : (1 : Fin 4) < 2),
    ← extBasis_pair (by decide : (1 : Fin 4) < 3),
    ← extBasis_pair (by decide : (2 : Fin 4) < 3)]
  simp only [smul_zero, add_zero, zero_add, smul_neg]
  module

private theorem extCoordEquiv_bivector_pair (c01 c02 c03 c12 c13 c23 : ℝ) {i j : Fin 4}
    (hij : i < j) :
    extCoordEquiv
      (c01 • extBasis {0, 1} + c02 • extBasis {0, 2} + c03 • extBasis {0, 3} +
       c12 • extBasis {1, 2} + c13 • extBasis {1, 3} + c23 • extBasis {2, 3}) {i, j} =
      if i = 0 then (if j = 1 then c01 else if j = 2 then c02 else c03)
      else if i = 1 then (if j = 2 then c12 else c13)
      else c23 := by
  have hne0102 : ({0, 1} : Finset (Fin 4)) ≠ {0, 2} := by decide
  have hne0103 : ({0, 1} : Finset (Fin 4)) ≠ {0, 3} := by decide
  have hne0112 : ({0, 1} : Finset (Fin 4)) ≠ {1, 2} := by decide
  have hne0113 : ({0, 1} : Finset (Fin 4)) ≠ {1, 3} := by decide
  have hne0123 : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hne0203 : ({0, 2} : Finset (Fin 4)) ≠ {0, 3} := by decide
  have hne0212 : ({0, 2} : Finset (Fin 4)) ≠ {1, 2} := by decide
  have hne0213 : ({0, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
  have hne0223 : ({0, 2} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hne0312 : ({0, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
  have hne0313 : ({0, 3} : Finset (Fin 4)) ≠ {1, 3} := by decide
  have hne0323 : ({0, 3} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hne1213 : ({1, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
  have hne1223 : ({1, 2} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hne1323 : ({1, 3} : Finset (Fin 4)) ≠ {2, 3} := by decide
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | simp [hne0102, hne0103, hne0112, hne0113, hne0123, hne0203, hne0212, hne0213, hne0223,
        hne0312, hne0313, hne0323, hne1213, hne1223, hne1323, hne0102.symm, hne0103.symm,
        hne0112.symm, hne0113.symm, hne0123.symm, hne0203.symm, hne0212.symm, hne0213.symm,
        hne0223.symm, hne0312.symm, hne0313.symm, hne0323.symm, hne1213.symm, hne1223.symm,
        hne1323.symm]

private theorem stressBivector_eq_basis (F M : E3) :
    stressBivector F M =
      M 0 • extBasis {0, 1} + M 1 • extBasis {0, 2} + M 2 • extBasis {0, 3} +
      F 2 • extBasis {1, 2} + (-F 1) • extBasis {1, 3} + F 0 • extBasis {2, 3} := by
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [hs0, hs1, hs2, e4_mul_comm 3 1]
  rw [← extBasis_pair (by decide : (0 : Fin 4) < 1),
    ← extBasis_pair (by decide : (0 : Fin 4) < 2),
    ← extBasis_pair (by decide : (0 : Fin 4) < 3),
    ← extBasis_pair (by decide : (1 : Fin 4) < 2),
    ← extBasis_pair (by decide : (1 : Fin 4) < 3),
    ← extBasis_pair (by decide : (2 : Fin 4) < 3)]
  simp only [smul_neg, neg_smul]
  module

/-! ### 1. 4D Closed Loops & Oriented Bivector Area -/

/-- Closed continuously differentiable loop in 4D Euclidean space. -/
@[ext]
structure ClosedLoop4D where
  /-- Left endpoint of the parameter interval. -/
  a : ℝ
  /-- Right endpoint of the parameter interval. -/
  b : ℝ
  /-- Ordering of the interval endpoints. -/
  hab : a ≤ b
  /-- Parametrization curve in 4D space. -/
  γ : ℝ → E4
  /-- Derivative curve along the interval. -/
  γ' : ℝ → E4
  /-- Differentiability of `γ` with derivative `γ'` on `[a, b]`. -/
  hasDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t
  /-- Continuity of `γ'` on `[a, b]`. -/
  contDeriv : ContinuousOn γ' (Set.Icc a b)
  /-- Closure condition at the interval endpoints. -/
  closed : γ b = γ a

/-- Translate a 4D closed loop by a constant vector `c`. -/
def ClosedLoop4D.translate (L : ClosedLoop4D) (c : E4) : ClosedLoop4D where
  a := L.a
  b := L.b
  hab := L.hab
  γ := fun t ↦ L.γ t + c
  γ' := L.γ'
  hasDeriv := fun t ht ↦ (L.hasDeriv t ht).add_const c
  contDeriv := L.contDeriv
  closed := by simp [L.closed]

@[simp]
theorem ClosedLoop4D.translate_a (L : ClosedLoop4D) (c : E4) :
    (L.translate c).a = L.a :=
  rfl

@[simp]
theorem ClosedLoop4D.translate_b (L : ClosedLoop4D) (c : E4) :
    (L.translate c).b = L.b :=
  rfl

@[simp]
theorem ClosedLoop4D.translate_γ (L : ClosedLoop4D) (c : E4) (t : ℝ) :
    (L.translate c).γ t = L.γ t + c :=
  rfl

@[simp]
theorem ClosedLoop4D.translate_γ' (L : ClosedLoop4D) (c : E4) (t : ℝ) :
    (L.translate c).γ' t = L.γ' t :=
  rfl

/-- Image of a 4D closed loop under an `ℝ`-linear endomorphism `T` of `E4`. -/
def ClosedLoop4D.mapLinear (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) : ClosedLoop4D where
  a := L.a
  b := L.b
  hab := L.hab
  γ := fun t ↦ T (L.γ t)
  γ' := fun t ↦ T (L.γ' t)
  hasDeriv := fun t ht ↦
    (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt t (L.hasDeriv t ht)
  contDeriv :=
    (LinearMap.toContinuousLinearMap T).continuous.comp_continuousOn L.contDeriv
  closed := by simp [L.closed]

@[simp]
theorem ClosedLoop4D.mapLinear_a (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) :
    (L.mapLinear T).a = L.a :=
  rfl

@[simp]
theorem ClosedLoop4D.mapLinear_b (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) :
    (L.mapLinear T).b = L.b :=
  rfl

@[simp]
theorem ClosedLoop4D.mapLinear_γ (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) (t : ℝ) :
    (L.mapLinear T).γ t = T (L.γ t) :=
  rfl

@[simp]
theorem ClosedLoop4D.mapLinear_γ' (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) (t : ℝ) :
    (L.mapLinear T).γ' t = T (L.γ' t) :=
  rfl

/-- Oriented bivector area of a 4D closed loop. -/
noncomputable def loopBivectorArea (L : ClosedLoop4D) : Ext4 :=
  (1 / 2 : ℝ) • extIntegral L.a L.b
    (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t))

theorem loopBivectorArea_def (L : ClosedLoop4D) :
    loopBivectorArea L =
      (1 / 2 : ℝ) • extIntegral L.a L.b
        (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t)) :=
  rfl

private theorem closedLoop4D_intervalIntegrable (L : ClosedLoop4D) :
    IntervalIntegrable
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t)))
      volume L.a L.b := by
  have hγ : ContinuousOn L.γ (Set.Icc L.a L.b) :=
    fun t ht ↦ (L.hasDeriv t ht).continuousAt.continuousWithinAt
  have hcoord : ∀ i : Fin 4, ContinuousOn (fun t ↦ L.γ t i) (Set.Icc L.a L.b) :=
    fun i ↦ (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp_continuousOn hγ
  have hcoord' : ∀ i : Fin 4, ContinuousOn (fun t ↦ L.γ' t i) (Set.Icc L.a L.b) :=
    fun i ↦ (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp_continuousOn L.contDeriv
  have hfun :
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t))) =
      fun t ↦
        (L.γ t 0 * L.γ' t 1 - L.γ t 1 * L.γ' t 0) • extCoordEquiv (extBasis {0, 1}) +
        (L.γ t 0 * L.γ' t 2 - L.γ t 2 * L.γ' t 0) • extCoordEquiv (extBasis {0, 2}) +
        (L.γ t 0 * L.γ' t 3 - L.γ t 3 * L.γ' t 0) • extCoordEquiv (extBasis {0, 3}) +
        (L.γ t 1 * L.γ' t 2 - L.γ t 2 * L.γ' t 1) • extCoordEquiv (extBasis {1, 2}) +
        (L.γ t 1 * L.γ' t 3 - L.γ t 3 * L.γ' t 1) • extCoordEquiv (extBasis {1, 3}) +
        (L.γ t 2 * L.γ' t 3 - L.γ t 3 * L.γ' t 2) • extCoordEquiv (extBasis {2, 3}) := by
    ext t s
    simp [Function.comp_apply, iota_mul_iota_eq_basis]
  rw [hfun]
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le L.hab]
  refine ((((((((hcoord 0).mul (hcoord' 1)).sub ((hcoord 1).mul (hcoord' 0))).smul
    continuousOn_const).add
    ((((hcoord 0).mul (hcoord' 2)).sub ((hcoord 2).mul (hcoord' 0))).smul
      continuousOn_const)).add
    ((((hcoord 0).mul (hcoord' 3)).sub ((hcoord 3).mul (hcoord' 0))).smul
      continuousOn_const)).add
    ((((hcoord 1).mul (hcoord' 2)).sub ((hcoord 2).mul (hcoord' 1))).smul
      continuousOn_const)).add
    ((((hcoord 1).mul (hcoord' 3)).sub ((hcoord 3).mul (hcoord' 1))).smul
      continuousOn_const)).add
    ((((hcoord 2).mul (hcoord' 3)).sub ((hcoord 3).mul (hcoord' 2))).smul
      continuousOn_const)

private theorem extIntegral_closedLoop4D_deriv (L : ClosedLoop4D) :
    extIntegral L.a L.b (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ' t)) = 0 := by
  let T : E4 →L[ℝ] (Finset (Fin 4) → ℝ) :=
    LinearMap.toContinuousLinearMap
      (extCoordEquiv.toLinearMap.comp (ExteriorAlgebra.ι ℝ : E4 →ₗ[ℝ] Ext4))
  have hderiv : ∀ t ∈ Set.uIcc L.a L.b, ∀ s : Finset (Fin 4),
      HasDerivAt (fun x ↦ extCoordEquiv (ExteriorAlgebra.ι ℝ (L.γ x)) s)
        (extCoordEquiv (ExteriorAlgebra.ι ℝ (L.γ' t)) s) t := by
    intro t ht s
    rw [Set.uIcc_of_le L.hab] at ht
    let projS : (Finset (Fin 4) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun f ↦ f s
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_apply s }
    exact (projS.comp T).hasFDerivAt.comp_hasDerivAt t (L.hasDeriv t ht)
  have hcont : ContinuousOn (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ' t)))
      (Set.uIcc L.a L.b) := by
    rw [Set.uIcc_of_le L.hab]
    exact T.continuous.comp_continuousOn L.contDeriv
  rw [extIntegral_eq_sub_of_hasDerivAt hderiv hcont, L.closed, sub_self]

/-- Shifting a 4D closed loop by a constant vector preserves its oriented bivector area. -/
theorem loopBivectorArea_translate (L : ClosedLoop4D) (c : E4) :
    loopBivectorArea (L.translate c) = loopBivectorArea L := by
  rw [loopBivectorArea_def, loopBivectorArea_def, ClosedLoop4D.translate_a,
    ClosedLoop4D.translate_b]
  refine congrArg ((1 / 2 : ℝ) • ·) ?_
  have hint_eq :
      extIntegral L.a L.b (fun t ↦ ExteriorAlgebra.ι ℝ ((L.translate c).γ t) *
        ExteriorAlgebra.ι ℝ ((L.translate c).γ' t)) =
      extIntegral L.a L.b (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t) +
        ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ (L.γ' t)) :=
    extIntegral_congr fun t _ ↦ by
      rw [ClosedLoop4D.translate_γ, ClosedLoop4D.translate_γ', map_add, add_mul]
  rw [hint_eq]
  have hf : IntervalIntegrable
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t)))
      volume L.a L.b :=
    closedLoop4D_intervalIntegrable L
  let S : E4 →L[ℝ] (Finset (Fin 4) → ℝ) :=
    LinearMap.toContinuousLinearMap
      (extCoordEquiv.toLinearMap.comp (ExteriorAlgebra.ι ℝ : E4 →ₗ[ℝ] Ext4))
  have hγ' : IntervalIntegrable
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ' t))) volume L.a L.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le L.hab]
    exact S.continuous.comp_continuousOn L.contDeriv
  let S_mul : E4 →L[ℝ] (Finset (Fin 4) → ℝ) :=
    LinearMap.toContinuousLinearMap
      (extCoordEquiv.toLinearMap.comp
        ((LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ c)).comp (ExteriorAlgebra.ι ℝ : E4 →ₗ[ℝ] Ext4)))
  have hg : IntervalIntegrable
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ (L.γ' t)))
      volume L.a L.b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le L.hab]
    exact S_mul.continuous.comp_continuousOn L.contDeriv
  rw [extIntegral_add hf hg, extIntegral_const_mul (ExteriorAlgebra.ι ℝ c) hγ',
    extIntegral_closedLoop4D_deriv L, mul_zero, add_zero]

/-- Coordinate projection of `loopBivectorArea L` onto the `{i, j}` plane for `i < j`. -/
theorem extCoordEquiv_loopBivectorArea_pair (L : ClosedLoop4D) {i j : Fin 4} (hij : i < j) :
    extCoordEquiv (loopBivectorArea L) {i, j} =
      (1 / 2 : ℝ) * ∫ t in L.a..L.b, (L.γ t i * L.γ' t j - L.γ t j * L.γ' t i) := by
  rw [loopBivectorArea_def, map_smul, Pi.smul_apply, smul_eq_mul, extCoordEquiv_extIntegral]
  congr 1
  let projPair : (Finset (Fin 4) → ℝ) →L[ℝ] ℝ :=
    { toFun := fun f ↦ f {i, j}
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply {i, j} }
  have hint := closedLoop4D_intervalIntegrable L
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm projPair hint
  change projPair (∫ x in L.a..L.b, (extCoordEquiv ∘
    (fun t ↦ ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t))) x) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change extCoordEquiv (ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t)) {i, j} = _
  rw [iota_mul_iota_eq_basis, extCoordEquiv_bivector_pair _ _ _ _ _ _ hij]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | rfl

/-- Closed polygonal loop with `n` vertices in 4D Euclidean space. -/
@[ext]
structure PolygonalLoop4D (n : ℕ) [NeZero n] where
  /-- Sequence of `n` vertices indexed by `Fin n`. -/
  vertices : Fin n → E4

/-- Translate all vertices of a polygonal loop by `c`. -/
def PolygonalLoop4D.translate {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) (c : E4) :
    PolygonalLoop4D n where
  vertices k := P.vertices k + c

@[simp]
theorem PolygonalLoop4D.translate_vertices {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) (c : E4)
    (k : Fin n) :
    (P.translate c).vertices k = P.vertices k + c :=
  rfl

/-- Image of a polygonal loop under an `ℝ`-linear endomorphism `T` of `E4`. -/
def PolygonalLoop4D.mapLinear {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) (T : E4 →ₗ[ℝ] E4) :
    PolygonalLoop4D n where
  vertices k := T (P.vertices k)

@[simp]
theorem PolygonalLoop4D.mapLinear_vertices {n : ℕ} [NeZero n] (P : PolygonalLoop4D n)
    (T : E4 →ₗ[ℝ] E4) (k : Fin n) :
    (P.mapLinear T).vertices k = T (P.vertices k) :=
  rfl

/-- Oriented bivector area of a closed polygonal loop in 4D. -/
noncomputable def polyBivectorArea {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) : Ext4 :=
  (1 / 2 : ℝ) • ∑ k : Fin n,
    ExteriorAlgebra.ι ℝ (P.vertices k) * ExteriorAlgebra.ι ℝ (P.vertices (k + 1))

theorem polyBivectorArea_def {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) :
    polyBivectorArea P =
      (1 / 2 : ℝ) • ∑ k : Fin n,
        ExteriorAlgebra.ι ℝ (P.vertices k) * ExteriorAlgebra.ι ℝ (P.vertices (k + 1)) :=
  rfl

/-- Shifting a polygonal loop by a constant vector preserves its oriented bivector area. -/
theorem polyBivectorArea_translate {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) (c : E4) :
    polyBivectorArea (P.translate c) = polyBivectorArea P := by
  rw [polyBivectorArea_def, polyBivectorArea_def]
  congr 1
  have hterm : ∀ k : Fin n,
      ExteriorAlgebra.ι ℝ (P.vertices k + c) * ExteriorAlgebra.ι ℝ (P.vertices (k + 1) + c) =
        ExteriorAlgebra.ι ℝ (P.vertices k) * ExteriorAlgebra.ι ℝ (P.vertices (k + 1)) +
        (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ (P.vertices (k + 1)) -
         ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ (P.vertices k)) := by
    intro k
    rw [map_add, map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero c, add_zero]
    have hswap : ExteriorAlgebra.ι ℝ (P.vertices k) * ExteriorAlgebra.ι ℝ c =
        -(ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ (P.vertices k)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [hswap]
    abel
  simp_rw [PolygonalLoop4D.translate_vertices, hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift : ∑ k : Fin n, ExteriorAlgebra.ι ℝ (P.vertices (k + 1)) =
      ∑ k : Fin n, ExteriorAlgebra.ι ℝ (P.vertices k) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n))
      (fun k : Fin n ↦ ExteriorAlgebra.ι ℝ (P.vertices k))
  rw [hshift, sub_self]
  simp

/-- Oriented bivector area of a polygonal loop commutes with linear maps on `E4`. -/
theorem polyBivectorArea_mapLinear {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) (T : E4 →ₗ[ℝ] E4) :
    polyBivectorArea (P.mapLinear T) = ExteriorAlgebra.map T (polyBivectorArea P) := by
  simp only [polyBivectorArea_def, PolygonalLoop4D.mapLinear_vertices, map_smul, map_sum,
    map_mul, ExteriorAlgebra.map_apply_ι]

private theorem polyBivectorArea_eq_basis {n : ℕ} [NeZero n] (P : PolygonalLoop4D n) :
    polyBivectorArea P =
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 0 * P.vertices (k + 1) 1 - P.vertices k 1 * P.vertices (k + 1) 0)) •
          extBasis {0, 1} +
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 0 * P.vertices (k + 1) 2 - P.vertices k 2 * P.vertices (k + 1) 0)) •
          extBasis {0, 2} +
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 0 * P.vertices (k + 1) 3 - P.vertices k 3 * P.vertices (k + 1) 0)) •
          extBasis {0, 3} +
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 1 * P.vertices (k + 1) 2 - P.vertices k 2 * P.vertices (k + 1) 1)) •
          extBasis {1, 2} +
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 1 * P.vertices (k + 1) 3 - P.vertices k 3 * P.vertices (k + 1) 1)) •
          extBasis {1, 3} +
      ((1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k 2 * P.vertices (k + 1) 3 - P.vertices k 3 * P.vertices (k + 1) 2)) •
          extBasis {2, 3} := by
  rw [polyBivectorArea_def]
  simp_rw [iota_mul_iota_eq_basis, Finset.sum_add_distrib, ← Finset.sum_smul, smul_add, smul_smul]

/-- Coordinate projection of `polyBivectorArea P` onto the `{i, j}` plane for `i < j`. -/
theorem extCoordEquiv_polyBivectorArea_pair {n : ℕ} [NeZero n] (P : PolygonalLoop4D n)
    {i j : Fin 4} (hij : i < j) :
    extCoordEquiv (polyBivectorArea P) {i, j} =
      (1 / 2 : ℝ) * ∑ k : Fin n,
        (P.vertices k i * P.vertices (k + 1) j - P.vertices k j * P.vertices (k + 1) i) := by
  rw [polyBivectorArea_eq_basis, extCoordEquiv_bivector_pair _ _ _ _ _ _ hij]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | rfl

/-! ### Trigonometric Fourier loops and universal realization -/

private theorem sin_nat_mul_two_pi (n : ℕ) :
    Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  have h : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [h, Real.sin_nat_mul_pi]

private theorem cos_nat_mul_two_pi (n : ℕ) :
    Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  have h : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [h, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]

private theorem integral_cos_nat_mul_two_pi (n : ℕ) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
    intro t _
    have hmul : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    have hsin : HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t hmul
    convert hsin.div_const (n : ℝ) using 1
    field_simp
  have hint : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
      (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sin_nat_mul_two_pi]

private theorem integral_sin_nat_mul_two_pi (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x ↦ -Real.cos ((n : ℝ) * x) / (n : ℝ)) (Real.sin ((n : ℝ) * t)) t := by
      intro t _
      have hmul : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have hcos : HasDerivAt (fun x ↦ -Real.cos ((n : ℝ) * x))
          (-(-Real.sin ((n : ℝ) * t)) * (n : ℝ)) t :=
        (Real.hasDerivAt_cos ((n : ℝ) * t)).neg.comp t hmul
      convert hcos.div_const (n : ℝ) using 1
      field_simp
    have hint : IntervalIntegrable (fun t ↦ Real.sin ((n : ℝ) * t)) volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
        (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, cos_nat_mul_two_pi n]
    simp

private theorem integral_cos_mul_cos_two_pi {p q : ℕ} (hpq : p ≠ q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t) = 0 := by
  wlog hlt : p < q
  · have hqp : q < p := lt_of_le_of_ne (not_lt.mp hlt) hpq.symm
    simpa [mul_comm] using this hpq.symm hqp
  have hsub : q - p ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hadd : q + p ≠ 0 := by omega
  have hfun : (fun t : ℝ ↦ Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((q + p : ℕ) : ℝ) * t) + Real.cos (((q - p : ℕ) : ℝ) * t)) := by
    ext t
    have hcast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hlt.le
    push_cast
    rw [hcast, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun t ↦ Real.cos (((q + p : ℕ) : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ Real.cos (((q - p : ℕ) : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_cos_nat_mul_two_pi (q + p) hadd,
    integral_cos_nat_mul_two_pi (q - p) hsub, add_zero, mul_zero]

private theorem integral_sin_mul_sin_two_pi {p q : ℕ} (hpq : p ≠ q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t) = 0 := by
  wlog hlt : p < q
  · have hqp : q < p := lt_of_le_of_ne (not_lt.mp hlt) hpq.symm
    simpa [mul_comm] using this hpq.symm hqp
  have hsub : q - p ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hadd : q + p ≠ 0 := by omega
  have hfun : (fun t : ℝ ↦ Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((q - p : ℕ) : ℝ) * t) - Real.cos (((q + p : ℕ) : ℝ) * t)) := by
    ext t
    have hcast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hlt.le
    push_cast
    rw [hcast, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun t ↦ Real.cos (((q - p : ℕ) : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ Real.cos (((q + p : ℕ) : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, integral_cos_nat_mul_two_pi (q - p) hsub,
    integral_cos_nat_mul_two_pi (q + p) hadd, sub_zero, mul_zero]

private theorem integral_cos_mul_sin_two_pi (p q : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t) = 0 := by
  rcases le_total p q with hpq | hqp
  · have hfun : (fun t : ℝ ↦ Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) *
          (Real.sin (((q + p : ℕ) : ℝ) * t) + Real.sin (((q - p : ℕ) : ℝ) * t)) := by
      ext t
      have hcast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq
      push_cast
      rw [hcast, add_mul, sub_mul, Real.sin_add, Real.sin_sub]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun t ↦ Real.sin (((q + p : ℕ) : ℝ) * t)) volume 0
        (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ Real.sin (((q - p : ℕ) : ℝ) * t)) volume 0
        (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, integral_sin_nat_mul_two_pi (q + p),
      integral_sin_nat_mul_two_pi (q - p), add_zero, mul_zero]
  · have hfun : (fun t : ℝ ↦ Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) *
          (Real.sin (((p + q : ℕ) : ℝ) * t) - Real.sin (((p - q : ℕ) : ℝ) * t)) := by
      ext t
      have hcast : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp
      push_cast
      rw [hcast, add_mul, sub_mul, Real.sin_add, Real.sin_sub]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun t ↦ Real.sin (((p + q : ℕ) : ℝ) * t)) volume 0
        (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ Real.sin (((p - q : ℕ) : ℝ) * t)) volume 0
        (2 * Real.pi) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, integral_sin_nat_mul_two_pi (p + q),
      integral_sin_nat_mul_two_pi (p - q), sub_zero, mul_zero]

private theorem iota_trig_pair_diag (p : ℕ) (a b : E4) (t : ℝ) :
    ExteriorAlgebra.ι ℝ (Real.cos ((p : ℝ) * t) • a + Real.sin ((p : ℝ) * t) • b) *
      ExteriorAlgebra.ι ℝ
        ((-(p : ℝ) * Real.sin ((p : ℝ) * t)) • a + ((p : ℝ) * Real.cos ((p : ℝ) * t)) • b) =
      (p : ℝ) • (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ExteriorAlgebra.ι_sq_zero]
  have hba : ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a =
      -(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  rw [hba]
  simp only [smul_zero, add_zero, zero_add, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  linear_combination (p : ℝ) * Real.cos_sq_add_sin_sq ((p : ℝ) * t)

private theorem intervalIntegrable_extCoordEquiv_add {a b : ℝ} {f g : ℝ → Ext4}
    (hf : IntervalIntegrable (extCoordEquiv ∘ f) volume a b)
    (hg : IntervalIntegrable (extCoordEquiv ∘ g) volume a b) :
    IntervalIntegrable (extCoordEquiv ∘ (fun t ↦ f t + g t)) volume a b := by
  have h : (extCoordEquiv ∘ (fun t ↦ f t + g t)) =
      fun t ↦ (extCoordEquiv ∘ f) t + (extCoordEquiv ∘ g) t := by
    ext t
    simp
  rw [h]
  exact hf.add hg

private theorem intervalIntegrable_extCoordEquiv_smul_const {a b : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (c : Ext4) :
    IntervalIntegrable (extCoordEquiv ∘ (fun t ↦ g t • c)) volume a b := by
  have h : (extCoordEquiv ∘ (fun t ↦ g t • c)) = fun t ↦ g t • extCoordEquiv c := by
    ext t
    simp
  rw [h]
  refine Continuous.intervalIntegrable ?_ a b
  exact hg.smul continuous_const

private theorem extIntegral_trig_pair_off_diag {p q : ℕ} (hpq : p ≠ q) (a₁ b₁ a₂ b₂ : E4) :
    extIntegral 0 (2 * Real.pi)
      (fun t ↦
        ExteriorAlgebra.ι ℝ (Real.cos ((p : ℝ) * t) • a₁ + Real.sin ((p : ℝ) * t) • b₁) *
          ExteriorAlgebra.ι ℝ
            ((-(q : ℝ) * Real.sin ((q : ℝ) * t)) • a₂ +
              ((q : ℝ) * Real.cos ((q : ℝ) * t)) • b₂)) = 0 := by
  have hcongr :
      extIntegral 0 (2 * Real.pi)
        (fun t ↦
          ExteriorAlgebra.ι ℝ (Real.cos ((p : ℝ) * t) • a₁ + Real.sin ((p : ℝ) * t) • b₁) *
            ExteriorAlgebra.ι ℝ
              ((-(q : ℝ) * Real.sin ((q : ℝ) * t)) • a₂ +
                ((q : ℝ) * Real.cos ((q : ℝ) * t)) • b₂)) =
      extIntegral 0 (2 * Real.pi)
        (fun t : ℝ ↦
          (-(q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ a₂) +
          ((q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₂) +
          (-(q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ b₁ * ExteriorAlgebra.ι ℝ a₂) +
          ((q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ b₁ * ExteriorAlgebra.ι ℝ b₂)) := by
    refine extIntegral_congr fun t _ ↦ ?_
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)) <;>
      (congr 1; ring)
  rw [hcongr]
  have hc1 : Continuous
      (fun t : ℝ ↦ -(q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous
      (fun t : ℝ ↦ (q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hc3 : Continuous
      (fun t : ℝ ↦ -(q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hc4 : Continuous
      (fun t : ℝ ↦ (q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hi1 := intervalIntegrable_extCoordEquiv_smul_const (a := 0) (b := 2 * Real.pi) hc1
    (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ a₂)
  have hi2 := intervalIntegrable_extCoordEquiv_smul_const (a := 0) (b := 2 * Real.pi) hc2
    (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₂)
  have hi3 := intervalIntegrable_extCoordEquiv_smul_const (a := 0) (b := 2 * Real.pi) hc3
    (ExteriorAlgebra.ι ℝ b₁ * ExteriorAlgebra.ι ℝ a₂)
  have hi4 := intervalIntegrable_extCoordEquiv_smul_const (a := 0) (b := 2 * Real.pi) hc4
    (ExteriorAlgebra.ι ℝ b₁ * ExteriorAlgebra.ι ℝ b₂)
  have hi12 := intervalIntegrable_extCoordEquiv_add hi1 hi2
  have hi123 := intervalIntegrable_extCoordEquiv_add hi12 hi3
  rw [extIntegral_add hi123 hi4, extIntegral_add hi12 hi3, extIntegral_add hi1 hi2]
  rw [extIntegral_smul_const, extIntegral_smul_const, extIntegral_smul_const,
    extIntegral_smul_const]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_cos_mul_sin_two_pi p q, integral_cos_mul_cos_two_pi hpq,
    integral_sin_mul_sin_two_pi hpq]
  have hqp_sin : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((p : ℝ) * t) * Real.cos ((q : ℝ) * t) = 0 := by
    simpa [mul_comm] using integral_cos_mul_sin_two_pi q p
  rw [hqp_sin]
  simp

private noncomputable def trigLoop3 (a₁ b₁ a₂ b₂ a₃ b₃ : E4) : ClosedLoop4D where
  a := 0
  b := 2 * Real.pi
  hab := Real.two_pi_pos.le
  γ := fun t ↦
    Real.cos ((1 : ℕ) * t) • a₁ + Real.sin ((1 : ℕ) * t) • b₁ +
    (Real.cos ((2 : ℕ) * t) • a₂ + Real.sin ((2 : ℕ) * t) • b₂) +
    (Real.cos ((3 : ℕ) * t) • a₃ + Real.sin ((3 : ℕ) * t) • b₃)
  γ' := fun t ↦
    ((-(1 : ℕ) * Real.sin ((1 : ℕ) * t)) • a₁ + ((1 : ℕ) * Real.cos ((1 : ℕ) * t)) • b₁) +
    ((-(2 : ℕ) * Real.sin ((2 : ℕ) * t)) • a₂ + ((2 : ℕ) * Real.cos ((2 : ℕ) * t)) • b₂) +
    ((-(3 : ℕ) * Real.sin ((3 : ℕ) * t)) • a₃ + ((3 : ℕ) * Real.cos ((3 : ℕ) * t)) • b₃)
  hasDeriv := fun t _ ↦ by
    have hmode : ∀ (k : ℕ) (u v : E4),
        HasDerivAt (fun x ↦ Real.cos ((k : ℝ) * x) • u + Real.sin ((k : ℝ) * x) • v)
          ((-(k : ℝ) * Real.sin ((k : ℝ) * t)) • u + ((k : ℝ) * Real.cos ((k : ℝ) * t)) • v) t := by
      intro k u v
      have hm : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hc : HasDerivAt (fun x ↦ Real.cos ((k : ℝ) * x))
          (-(k : ℝ) * Real.sin ((k : ℝ) * t)) t :=
        ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hm).congr_deriv (by ring)
      have hs : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x))
          ((k : ℝ) * Real.cos ((k : ℝ) * t)) t :=
        ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hm).congr_deriv (by ring)
      exact (hc.smul_const u).add (hs.smul_const v)
    exact ((hmode 1 a₁ b₁).add (hmode 2 a₂ b₂)).add (hmode 3 a₃ b₃)
  contDeriv := by
    have hcontMode : ∀ (k : ℕ) (u v : E4),
        Continuous (fun t : ℝ ↦
          (-(k : ℝ) * Real.sin ((k : ℝ) * t)) • u + ((k : ℝ) * Real.cos ((k : ℝ) * t)) • v) := by
      intro k u v
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).smul continuous_const).add
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).smul continuous_const)
    exact (((hcontMode 1 a₁ b₁).add (hcontMode 2 a₂ b₂)).add
      (hcontMode 3 a₃ b₃)).continuousOn
  closed := by
    have hc1 : Real.cos (((1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := cos_nat_mul_two_pi 1
    have hs1 : Real.sin (((1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := sin_nat_mul_two_pi 1
    have hc2 : Real.cos (((2 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := cos_nat_mul_two_pi 2
    have hs2 : Real.sin (((2 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := sin_nat_mul_two_pi 2
    have hc3 : Real.cos (((3 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := cos_nat_mul_two_pi 3
    have hs3 : Real.sin (((3 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := sin_nat_mul_two_pi 3
    rw [hc1, hs1, hc2, hs2, hc3, hs3]
    simp

private theorem loopBivectorArea_trig3 (a₁ b₁ a₂ b₂ a₃ b₃ : E4) :
    loopBivectorArea (trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃) =
      Real.pi • (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₁) +
      (2 * Real.pi) • (ExteriorAlgebra.ι ℝ a₂ * ExteriorAlgebra.ι ℝ b₂) +
      (3 * Real.pi) • (ExteriorAlgebra.ι ℝ a₃ * ExteriorAlgebra.ι ℝ b₃) := by
  rw [loopBivectorArea_def]
  let A : ℕ → E4 := fun k ↦ if k = 1 then a₁ else if k = 2 then a₂ else a₃
  let B : ℕ → E4 := fun k ↦ if k = 1 then b₁ else if k = 2 then b₂ else b₃
  let u : ℕ → ℝ → E4 := fun k t ↦
    Real.cos ((k : ℝ) * t) • A k + Real.sin ((k : ℝ) * t) • B k
  let u' : ℕ → ℝ → E4 := fun k t ↦
    (-(k : ℝ) * Real.sin ((k : ℝ) * t)) • A k + ((k : ℝ) * Real.cos ((k : ℝ) * t)) • B k
  have hint_pair : ∀ p q, IntervalIntegrable
      (extCoordEquiv ∘ (fun t ↦ ExteriorAlgebra.ι ℝ (u p t) * ExteriorAlgebra.ι ℝ (u' q t)))
      volume 0 (2 * Real.pi) := by
    intro p q
    have hfun :
        (fun t ↦ ExteriorAlgebra.ι ℝ (u p t) * ExteriorAlgebra.ι ℝ (u' q t)) =
        fun t ↦
          ((-(q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ (A p) * ExteriorAlgebra.ι ℝ (A q)) +
           (-(q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ (B p) * ExteriorAlgebra.ι ℝ (A q))) +
          (((q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ (A p) * ExteriorAlgebra.ι ℝ (B q)) +
           ((q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) •
            (ExteriorAlgebra.ι ℝ (B p) * ExteriorAlgebra.ι ℝ (B q))) := by
      funext t
      simp only [u, u', map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_add, smul_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
        (congr 1; ring)
    rw [hfun]
    have hc1 : Continuous
        (fun t : ℝ ↦ -(q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) :=
      continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hc2 : Continuous
        (fun t : ℝ ↦ -(q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.sin ((q : ℝ) * t))) :=
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hc3 : Continuous
        (fun t : ℝ ↦ (q : ℝ) * (Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) :=
      continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hc4 : Continuous
        (fun t : ℝ ↦ (q : ℝ) * (Real.sin ((p : ℝ) * t) * Real.cos ((q : ℝ) * t))) :=
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact intervalIntegrable_extCoordEquiv_add
      (intervalIntegrable_extCoordEquiv_add
        (intervalIntegrable_extCoordEquiv_smul_const hc1 _)
        (intervalIntegrable_extCoordEquiv_smul_const hc2 _))
      (intervalIntegrable_extCoordEquiv_add
        (intervalIntegrable_extCoordEquiv_smul_const hc3 _)
        (intervalIntegrable_extCoordEquiv_smul_const hc4 _))
  have hsplit :
      extIntegral 0 (2 * Real.pi)
        (fun t ↦ ExteriorAlgebra.ι ℝ ((trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃).γ t) *
          ExteriorAlgebra.ι ℝ ((trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃).γ' t)) =
      extIntegral 0 (2 * Real.pi)
        (fun t ↦
          (ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 1 t) +
           ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 2 t) +
           ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 3 t)) +
          (ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 2 t) +
           ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 3 t) +
           ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 1 t) +
           ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 3 t) +
           ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 1 t) +
           ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 2 t))) := by
    refine extIntegral_congr fun t _ ↦ ?_
    have hγ : (trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃).γ t = u 1 t + u 2 t + u 3 t := by
      simp [trigLoop3, u, A, B]
    have hγ' : (trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃).γ' t = u' 1 t + u' 2 t + u' 3 t := by
      simp [trigLoop3, u', A, B]
    rw [hγ, hγ']
    simp only [map_add, add_mul, mul_add]
    abel
  change (1 / 2 : ℝ) • extIntegral 0 (2 * Real.pi) _ = _
  rw [hsplit]
  have hd12 := intervalIntegrable_extCoordEquiv_add (hint_pair 1 1) (hint_pair 2 2)
  have hdiag_int := intervalIntegrable_extCoordEquiv_add hd12 (hint_pair 3 3)
  have ho1 := intervalIntegrable_extCoordEquiv_add (hint_pair 1 2) (hint_pair 1 3)
  have ho2 := intervalIntegrable_extCoordEquiv_add ho1 (hint_pair 2 1)
  have ho3 := intervalIntegrable_extCoordEquiv_add ho2 (hint_pair 2 3)
  have ho4 := intervalIntegrable_extCoordEquiv_add ho3 (hint_pair 3 1)
  have hoff_int := intervalIntegrable_extCoordEquiv_add ho4 (hint_pair 3 2)
  rw [extIntegral_add hdiag_int hoff_int, extIntegral_add hd12 (hint_pair 3 3),
    extIntegral_add (hint_pair 1 1) (hint_pair 2 2)]
  rw [extIntegral_add ho4 (hint_pair 3 2), extIntegral_add ho3 (hint_pair 3 1),
    extIntegral_add ho2 (hint_pair 2 3), extIntegral_add ho1 (hint_pair 2 1),
    extIntegral_add (hint_pair 1 2) (hint_pair 1 3)]
  have hoff12 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 2 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (1 : ℕ) ≠ 2) a₁ b₁ a₂ b₂
  have hoff13 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 3 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (1 : ℕ) ≠ 3) a₁ b₁ a₃ b₃
  have hoff21 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 1 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (2 : ℕ) ≠ 1) a₂ b₂ a₁ b₁
  have hoff23 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 3 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (2 : ℕ) ≠ 3) a₂ b₂ a₃ b₃
  have hoff31 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 1 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (3 : ℕ) ≠ 1) a₃ b₃ a₁ b₁
  have hoff32 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 2 t)) = 0 := by
    simpa [u, u', A, B] using extIntegral_trig_pair_off_diag (by decide : (3 : ℕ) ≠ 2) a₃ b₃ a₂ b₂
  have hd1 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 1 t)) =
      (2 * Real.pi) • ((1 : ℝ) • (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₁)) := by
    have hpt : extIntegral 0 (2 * Real.pi)
        (fun t ↦ ExteriorAlgebra.ι ℝ (u 1 t) * ExteriorAlgebra.ι ℝ (u' 1 t)) =
        extIntegral 0 (2 * Real.pi)
          (fun _ ↦ ((1 : ℕ) : ℝ) • (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₁)) :=
      extIntegral_congr fun t _ ↦ by
        simpa [u, u', A, B] using iota_trig_pair_diag 1 a₁ b₁ t
    rw [hpt, extIntegral_const, sub_zero]
    simp
  have hd2 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 2 t)) =
      (2 * Real.pi) • ((2 : ℝ) • (ExteriorAlgebra.ι ℝ a₂ * ExteriorAlgebra.ι ℝ b₂)) := by
    have hpt : extIntegral 0 (2 * Real.pi)
        (fun t ↦ ExteriorAlgebra.ι ℝ (u 2 t) * ExteriorAlgebra.ι ℝ (u' 2 t)) =
        extIntegral 0 (2 * Real.pi)
          (fun _ ↦ ((2 : ℕ) : ℝ) • (ExteriorAlgebra.ι ℝ a₂ * ExteriorAlgebra.ι ℝ b₂)) :=
      extIntegral_congr fun t _ ↦ by
        simpa [u, u', A, B] using iota_trig_pair_diag 2 a₂ b₂ t
    rw [hpt, extIntegral_const, sub_zero]
    simp
  have hd3 : extIntegral 0 (2 * Real.pi)
      (fun t ↦ ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 3 t)) =
      (2 * Real.pi) • ((3 : ℝ) • (ExteriorAlgebra.ι ℝ a₃ * ExteriorAlgebra.ι ℝ b₃)) := by
    have hpt : extIntegral 0 (2 * Real.pi)
        (fun t ↦ ExteriorAlgebra.ι ℝ (u 3 t) * ExteriorAlgebra.ι ℝ (u' 3 t)) =
        extIntegral 0 (2 * Real.pi)
          (fun _ ↦ ((3 : ℕ) : ℝ) • (ExteriorAlgebra.ι ℝ a₃ * ExteriorAlgebra.ι ℝ b₃)) :=
      extIntegral_congr fun t _ ↦ by
        simpa [u, u', A, B] using iota_trig_pair_diag 3 a₃ b₃ t
    rw [hpt, extIntegral_const, sub_zero]
    simp
  rw [hoff12, hoff13, hoff21, hoff23, hoff31, hoff32, hd1, hd2, hd3]
  simp only [add_zero, smul_add, smul_smul]
  have hk1 : (1 / 2 : ℝ) * (2 * Real.pi * 1) = Real.pi := by ring
  have hk2 : (1 / 2 : ℝ) * (2 * Real.pi * 2) = 2 * Real.pi := by ring
  have hk3 : (1 / 2 : ℝ) * (2 * Real.pi * 3) = 3 * Real.pi := by ring
  rw [hk1, hk2, hk3]

/-- Every 4D stress resultant bivector `stressBivector F M` is realized as the oriented bivector
area of a smooth closed loop in 4D. -/
theorem exists_closedLoop4D_stressBivector (F M : E3) :
    ∃ L : ClosedLoop4D, loopBivectorArea L = stressBivector F M := by
  let a₁ : E4 := (1 / Real.pi) • b4 0
  let b₁ : E4 := spatialEmbed M
  let a₂ : E4 := (1 / (2 * Real.pi)) • b4 1
  let b₂ : E4 := F 2 • b4 2 - F 1 • b4 3
  let a₃ : E4 := (1 / (3 * Real.pi)) • b4 2
  let b₃ : E4 := F 0 • b4 3
  refine ⟨trigLoop3 a₁ b₁ a₂ b₂ a₃ b₃, ?_⟩
  rw [loopBivectorArea_trig3]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht1 : Real.pi • (ExteriorAlgebra.ι ℝ a₁ * ExteriorAlgebra.ι ℝ b₁) = flagBivector M := by
    simp only [a₁, b₁, map_smul, smul_mul_assoc, smul_smul, ← e4_def, ← flagBivector_def]
    rw [mul_one_div_cancel hpi, one_smul]
  have ht2 : (2 * Real.pi) • (ExteriorAlgebra.ι ℝ a₂ * ExteriorAlgebra.ι ℝ b₂) =
      F 2 • (e4 1 * e4 2) + F 1 • (e4 3 * e4 1) := by
    simp only [a₂, b₂, map_sub, map_smul, smul_mul_assoc, mul_sub, mul_smul_comm, smul_smul,
      ← e4_def]
    rw [smul_sub, smul_smul, smul_smul, e4_mul_comm 1 3, smul_neg, sub_neg_eq_add]
    congr 2 <;> field_simp
  have ht3 : (3 * Real.pi) • (ExteriorAlgebra.ι ℝ a₃ * ExteriorAlgebra.ι ℝ b₃) =
      F 0 • (e4 2 * e4 3) := by
    simp only [a₃, b₃, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← e4_def]
    congr 1
    field_simp
  rw [ht1, ht2, ht3, stressBivector_def, spatialBivector_def]
  abel

/-- Every generalized infinitesimal displacement bivector `dispBivector θ u` is realized as the
oriented bivector area of a smooth closed loop in 4D. -/
theorem exists_closedLoop4D_dispBivector (θ u : E3) :
    ∃ L : ClosedLoop4D, loopBivectorArea L = dispBivector θ u := by
  simpa [dispBivector_def, stressBivector_def] using exists_closedLoop4D_stressBivector θ u

/-- Every 4D stress resultant bivector `stressBivector F M` is realized as the oriented bivector
area of a 7-vertex polygonal loop in 4D. -/
theorem exists_polygonalLoop4D_stressBivector (F M : E3) :
    ∃ P : PolygonalLoop4D 7, polyBivectorArea P = stressBivector F M := by
  let v : Fin 7 → E4 := ![
    0,
    (2 : ℝ) • b4 0,
    M 0 • b4 1 + M 1 • b4 2 + M 2 • b4 3,
    (2 : ℝ) • b4 1,
    (F 2 + M 1) • b4 2 + (M 2 - F 1) • b4 3,
    (2 : ℝ) • b4 2,
    (F 0 - F 1 + M 2) • b4 3
  ]
  refine ⟨⟨v⟩, ?_⟩
  rw [polyBivectorArea_eq_basis, stressBivector_eq_basis]
  have h01 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 0 * v (k + 1) 1 - v k 1 * v (k + 1) 0) = M 0 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
  have h02 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 0 * v (k + 1) 2 - v k 2 * v (k + 1) 0) = M 1 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
  have h03 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 0 * v (k + 1) 3 - v k 3 * v (k + 1) 0) = M 2 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
  have h12 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 1 * v (k + 1) 2 - v k 2 * v (k + 1) 1) = F 2 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
    ring
  have h13 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 1 * v (k + 1) 3 - v k 3 * v (k + 1) 1) = -F 1 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
    ring
  have h23 : (1 / 2 : ℝ) * ∑ k : Fin 7,
      (v k 2 * v (k + 1) 3 - v k 3 * v (k + 1) 2) = F 0 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, v, b4_apply]
    ring
  rw [h01, h02, h03, h12, h13, h23]

/-- Every generalized infinitesimal displacement bivector `dispBivector θ u` is realized as the
oriented bivector area of a 7-vertex polygonal loop in 4D. -/
theorem exists_polygonalLoop4D_dispBivector (θ u : E3) :
    ∃ P : PolygonalLoop4D 7, polyBivectorArea P = dispBivector θ u := by
  simpa [dispBivector_def, stressBivector_def] using exists_polygonalLoop4D_stressBivector θ u

/-! ### 2. 3D Cross Product, Bar Equilibrium, Rigid-Body Kinematics, and 4D Shear Map -/

/-- Standard 3D Euclidean vector cross product on `E3`. -/
noncomputable def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem cross3_def (u v : E3) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) :=
  rfl

@[simp]
theorem cross3_apply (u v : E3) (i : Fin 3) :
    cross3 u v i = (u.ofLp ⨯₃ v.ofLp) i :=
  rfl

@[simp]
theorem cross3_self (u : E3) :
    cross3 u u = 0 := by
  ext i
  simp

/-- Anticommutativity of the 3D cross product `cross3`. -/
theorem cross3_anticomm (u v : E3) :
    cross3 u v = -cross3 v u := by
  ext i
  simp only [PiLp.neg_apply, cross3_apply, cross_apply]
  fin_cases i <;> simp [mul_comm]

/-- Left additivity of the 3D cross product `cross3`. -/
theorem cross3_add_left (u₁ u₂ v : E3) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i
  simp only [PiLp.add_apply, cross3_apply, cross_apply]
  fin_cases i <;> simp <;> ring

/-- Right additivity of the 3D cross product `cross3`. -/
theorem cross3_add_right (u v₁ v₂ : E3) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i
  simp only [PiLp.add_apply, cross3_apply, cross_apply]
  fin_cases i <;> simp <;> ring

/-- Left compatibility of the 3D cross product `cross3` with subtraction. -/
theorem cross3_sub_left (u₁ u₂ v : E3) :
    cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by
  ext i
  simp only [PiLp.sub_apply, cross3_apply, cross_apply]
  fin_cases i <;> simp <;> ring

/-- Right compatibility of the 3D cross product `cross3` with subtraction. -/
theorem cross3_sub_right (u v₁ v₂ : E3) :
    cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by
  ext i
  simp only [PiLp.sub_apply, cross3_apply, cross_apply]
  fin_cases i <;> simp <;> ring

/-- Cyclic invariance of the 3D scalar triple product `⟪u, cross3 v w⟫_ℝ = ⟪cross3 u v, w⟫_ℝ`. -/
theorem inner_cross3_comm (u v w : E3) :
    ⟪u, cross3 v w⟫_ℝ = ⟪cross3 u v, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross3_apply, cross_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Bar moment equilibrium relation `M₂ = M₁ + X × F` across lever arm `X`. -/
def IsBarEquilibrium (F M₁ M₂ X : E3) : Prop :=
  M₂ = M₁ + cross3 X F

theorem isBarEquilibrium_def (F M₁ M₂ X : E3) :
    IsBarEquilibrium F M₁ M₂ X ↔ M₂ = M₁ + cross3 X F :=
  Iff.rfl

/-- Total moment `M + x × F` about the origin for a force `F` and local moment `M` at `x`. -/
noncomputable def totalMomentAboutOrigin (x F M : E3) : E3 :=
  M + cross3 x F

theorem totalMomentAboutOrigin_def (x F M : E3) :
    totalMomentAboutOrigin x F M = M + cross3 x F :=
  rfl

/-- Bar equilibrium across `X = x₁ - x₂` holds iff the total moment about the origin is equal
at `x₁` and `x₂`. -/
theorem isBarEquilibrium_iff_totalMoment_eq (F M₁ M₂ x₁ x₂ : E3) :
    IsBarEquilibrium F M₁ M₂ (x₁ - x₂) ↔
      totalMomentAboutOrigin x₂ F M₂ = totalMomentAboutOrigin x₁ F M₁ := by
  rw [isBarEquilibrium_def, totalMomentAboutOrigin_def, totalMomentAboutOrigin_def,
    cross3_sub_left]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have h' := congrArg (fun v ↦ v - cross3 x₂ F) h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'

/-- Rigid-body infinitesimal displacement relation `u₂ = u₁ + X × θ` across `X`. -/
def IsRigidBodyKinematics (θ u₁ u₂ X : E3) : Prop :=
  u₂ = u₁ + cross3 X θ

theorem isRigidBodyKinematics_def (θ u₁ u₂ X : E3) :
    IsRigidBodyKinematics θ u₁ u₂ X ↔ u₂ = u₁ + cross3 X θ :=
  Iff.rfl

/-- Reference infinitesimal displacement `u - θ × x` at the origin for rotation `θ` and
displacement `u` at `x`. -/
noncomputable def rigidBodyRefVelocity (x θ u : E3) : E3 :=
  u - cross3 θ x

theorem rigidBodyRefVelocity_def (x θ u : E3) :
    rigidBodyRefVelocity x θ u = u - cross3 θ x :=
  rfl

/-- Rewrites the reference velocity `u - θ × x` at the origin as `u + x × θ`. -/
theorem rigidBodyRefVelocity_eq_add (x θ u : E3) :
    rigidBodyRefVelocity x θ u = u + cross3 x θ := by
  rw [rigidBodyRefVelocity_def, cross3_anticomm θ x, sub_neg_eq_add]

/-- Rigid-body kinematics across `X = x₁ - x₂` holds iff the reference velocity at the origin
is equal at `x₁` and `x₂`. -/
theorem isRigidBodyKinematics_iff_refVelocity_eq (θ u₁ u₂ x₁ x₂ : E3) :
    IsRigidBodyKinematics θ u₁ u₂ (x₁ - x₂) ↔
      rigidBodyRefVelocity x₂ θ u₂ = rigidBodyRefVelocity x₁ θ u₁ := by
  rw [isRigidBodyKinematics_def, rigidBodyRefVelocity_eq_add, rigidBodyRefVelocity_eq_add,
    cross3_sub_left]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have h' := congrArg (fun v ↦ v - cross3 x₂ θ) h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'

/-- 4D shear linear map induced by a spatial lever arm `X : E3`. -/
noncomputable def shearMap4D (X : E3) : E4 →ₗ[ℝ] E4 where
  toFun v := v - (∑ i : Fin 3, X i * v i.succ) • b4 0
  map_add' u v := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
    abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ i : Fin 3, X i * (r * v i.succ) = r * ∑ i : Fin 3, X i * v i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, smul_sub, smul_smul]

theorem shearMap4D_def (X : E3) (v : E4) :
    shearMap4D X v = v - (∑ i : Fin 3, X i * v i.succ) • b4 0 :=
  rfl

@[simp]
theorem shearMap4D_b4_zero (X : E3) :
    shearMap4D X (b4 0) = b4 0 := by
  rw [shearMap4D_def]
  have hzero : ∑ i : Fin 3, X i * (b4 0) i.succ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [b4_apply, Fin.succ_ne_zero]
  rw [hzero, zero_smul, sub_zero]

@[simp]
theorem shearMap4D_b4_succ (X : E3) (i : Fin 3) :
    shearMap4D X (b4 i.succ) = b4 i.succ - X i • b4 0 := by
  rw [shearMap4D_def]
  have hsum : ∑ j : Fin 3, X j * (b4 i.succ) j.succ = X i := by
    simp [b4_apply]
  rw [hsum]

private theorem shearMap4D_b4_one (X : E3) :
    shearMap4D X (b4 1) = b4 1 - X 0 • b4 0 :=
  shearMap4D_b4_succ X 0

private theorem shearMap4D_b4_two (X : E3) :
    shearMap4D X (b4 2) = b4 2 - X 1 • b4 0 :=
  shearMap4D_b4_succ X 1

private theorem shearMap4D_b4_three (X : E3) :
    shearMap4D X (b4 3) = b4 3 - X 2 • b4 0 :=
  shearMap4D_b4_succ X 2

/-- Exterior algebra pushforward of a stress resultant bivector under `shearMap4D X` transports
the moment `M₁` to `M₁ + cross3 X F`. -/
theorem exteriorMap_shearMap4D_stressBivector (X F M₁ : E3) :
    ExteriorAlgebra.map (shearMap4D X) (stressBivector F M₁) =
      stressBivector F (M₁ + cross3 X F) := by
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [hs0, hs1, hs2]
  simp only [e4_def, map_add, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
  rw [shearMap4D_b4_zero, shearMap4D_b4_one, shearMap4D_b4_two, shearMap4D_b4_three]
  simp only [map_sub, map_smul, ← e4_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    e4_mul_self]
  rw [e4_mul_comm 2 0, e4_mul_comm 3 0, e4_mul_comm 1 0]
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  rw [hs0, hs1, hs2]
  simp only [PiLp.add_apply, cross3_apply, cross_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_smul, sub_smul, smul_zero,
    sub_zero, smul_neg]
  module

/-- Exterior algebra pushforward of a generalized displacement bivector under `shearMap4D X`
transports the translation `u₁` to `u₁ + cross3 X θ`. -/
theorem exteriorMap_shearMap4D_dispBivector (X θ u₁ : E3) :
    ExteriorAlgebra.map (shearMap4D X) (dispBivector θ u₁) =
      dispBivector θ (u₁ + cross3 X θ) := by
  simpa [dispBivector_def, stressBivector_def] using
    exteriorMap_shearMap4D_stressBivector X θ u₁

/-- Oriented bivector area commutes with linear maps on `E4`. -/
theorem loopBivectorArea_mapLinear (L : ClosedLoop4D) (T : E4 →ₗ[ℝ] E4) :
    loopBivectorArea (L.mapLinear T) = ExteriorAlgebra.map T (loopBivectorArea L) := by
  rw [loopBivectorArea_def, loopBivectorArea_def, map_smul, ClosedLoop4D.mapLinear_a,
    ClosedLoop4D.mapLinear_b]
  refine congrArg ((1 / 2 : ℝ) • ·) ?_
  have hint := closedLoop4D_intervalIntegrable L
  have hcomm := extIntegral_linear_comp (ExteriorAlgebra.map T).toLinearMap hint
  have hcongr :
      extIntegral L.a L.b (fun t ↦ ExteriorAlgebra.ι ℝ ((L.mapLinear T).γ t) *
        ExteriorAlgebra.ι ℝ ((L.mapLinear T).γ' t)) =
      extIntegral L.a L.b (fun t ↦ (ExteriorAlgebra.map T).toLinearMap
        (ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t))) :=
    extIntegral_congr fun t _ ↦ by
      rw [ClosedLoop4D.mapLinear_γ, ClosedLoop4D.mapLinear_γ']
      change ExteriorAlgebra.ι ℝ (T (L.γ t)) * ExteriorAlgebra.ι ℝ (T (L.γ' t)) =
        ExteriorAlgebra.map T (ExteriorAlgebra.ι ℝ (L.γ t) * ExteriorAlgebra.ι ℝ (L.γ' t))
      rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  rw [hcongr, hcomm]
  rfl

/-- Oriented bivector area of a 4D loop transformed by `shearMap4D X` equals the exterior-algebra
pushforward under `shearMap4D X`. -/
theorem loopBivectorArea_map_shearMap4D (L : ClosedLoop4D) (X : E3) :
    loopBivectorArea (L.mapLinear (shearMap4D X)) =
      ExteriorAlgebra.map (shearMap4D X) (loopBivectorArea L) :=
  loopBivectorArea_mapLinear L (shearMap4D X)

/-- 4D Virtual Work is invariant under simultaneous bar moment transport and rigid-body
infinitesimal displacement transport. -/
theorem virtualWork4D_transport_invariant {F M₁ M₂ θ u₁ u₂ X : E3}
    (hEq : IsBarEquilibrium F M₁ M₂ X) (hKin : IsRigidBodyKinematics θ u₁ u₂ X) :
    stressBivector F M₂ * dispBivector θ u₂ = stressBivector F M₁ * dispBivector θ u₁ := by
  rw [isBarEquilibrium_def] at hEq
  rw [isRigidBodyKinematics_def] at hKin
  rw [hEq, hKin, virtualWork4D_eq, virtualWork4D_eq]
  congr 1
  rw [inner_add_right, inner_add_left, inner_cross3_comm F X θ, cross3_anticomm F X,
    inner_neg_left]
  ring

/-! ### 3. Triangular stress loop along a beam (Section 2.2.1, Figures 6–7) -/

/-- Legendre-hybrid linear map sending `(ϕ, ξ, η, ζ)` to `(F, ξ, η, ζ)` where
`F = -ϕ + x ξ + y η + z ζ` at spatial position `X = (x, y, z)`. -/
noncomputable def legendreHybridMap (X : E3) : E4 →ₗ[ℝ] E4 where
  toFun v := v - (2 * v 0 - ∑ i : Fin 3, X i * v i.succ) • b4 0
  map_add' u v := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    have h : 2 * u 0 + 2 * v 0 - ((∑ i : Fin 3, X i * u i.succ) + ∑ i : Fin 3, X i * v i.succ) =
        (2 * u 0 - ∑ i : Fin 3, X i * u i.succ) + (2 * v 0 - ∑ i : Fin 3, X i * v i.succ) := by
      ring
    rw [h, add_smul]
    abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ i : Fin 3, X i * (r * v i.succ) = r * ∑ i : Fin 3, X i * v i.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h : 2 * (r * v 0) - ∑ i : Fin 3, X i * (r * v i.succ) =
        r * (2 * v 0 - ∑ i : Fin 3, X i * v i.succ) := by
      rw [hsum]
      ring
    rw [h, smul_sub, smul_smul]

theorem legendreHybridMap_def (X : E3) (v : E4) :
    legendreHybridMap X v = v - (2 * v 0 - ∑ i : Fin 3, X i * v i.succ) • b4 0 :=
  rfl

@[simp]
theorem legendreHybridMap_b4_zero (X : E3) :
    legendreHybridMap X (b4 0) = -(b4 0) := by
  rw [legendreHybridMap_def]
  have hzero : ∑ i : Fin 3, X i * (b4 0) i.succ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [b4_apply, Fin.succ_ne_zero]
  rw [hzero, sub_zero, b4_apply]
  simp [two_smul]

@[simp]
theorem legendreHybridMap_b4_succ (X : E3) (i : Fin 3) :
    legendreHybridMap X (b4 i.succ) = b4 i.succ + X i • b4 0 := by
  rw [legendreHybridMap_def]
  have hsum : ∑ j : Fin 3, X j * (b4 i.succ) j.succ = X i := by simp [b4_apply]
  have h0 : (b4 i.succ) 0 = 0 := by simp [b4_apply, (Fin.succ_ne_zero i).symm]
  rw [hsum, h0]
  simp [sub_eq_add_neg]

/-- Exterior algebra pushforward of a stress resultant bivector under `legendreHybridMap X`
negates the moment `M` and transports it by `-cross3 X F`. -/
theorem exteriorMap_legendreHybridMap_stressBivector (X F M : E3) :
    ExteriorAlgebra.map (legendreHybridMap X) (stressBivector F M) =
      stressBivector F (-M - cross3 X F) := by
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [hs0, hs1, hs2]
  simp only [e4_def, map_add, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
  rw [legendreHybridMap_b4_zero, ← hs0, ← hs1, ← hs2, legendreHybridMap_b4_succ,
    legendreHybridMap_b4_succ, legendreHybridMap_b4_succ, hs0, hs1, hs2]
  simp only [map_neg, map_add, map_smul, ← e4_def, neg_mul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, e4_mul_self]
  rw [e4_mul_comm 2 0, e4_mul_comm 3 0, e4_mul_comm 1 0]
  rw [stressBivector_def, spatialBivector_def, flagBivector_eq_sum, Fin.sum_univ_three]
  rw [hs0, hs1, hs2]
  simp only [PiLp.sub_apply, PiLp.neg_apply, cross3_apply, cross_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_smul, neg_smul,
    smul_zero, add_zero, smul_neg]
  module

/-- Dual stress-space triangular force loop `(ϕ, ξ, η, ζ)` for a beam with initial moment `M₀`,
shear `S₀`, and force scale `u`: `I = (M₀, 0, 0, 0)`, `II = (0, S₀, 0, 0)`,
`III = (M₀, 0, 0, u)`. -/
noncomputable def beamForceLoop (M₀ S₀ u : ℝ) : PolygonalLoop4D 3 where
  vertices := ![M₀ • b4 0, S₀ • b4 1, M₀ • b4 0 + u • b4 3]

theorem beamForceLoop_def (M₀ S₀ u : ℝ) :
    beamForceLoop M₀ S₀ u = ⟨![M₀ • b4 0, S₀ • b4 1, M₀ • b4 0 + u • b4 3]⟩ :=
  rfl

/-- The oriented bivector area of `beamForceLoop M₀ S₀ u` equals
`(u / 2) • stressBivector (-(S₀ • b3 1)) (-(M₀ • b3 2))`. -/
theorem polyBivectorArea_beamForceLoop (M₀ S₀ u : ℝ) :
    polyBivectorArea (beamForceLoop M₀ S₀ u) =
      (u / 2) • stressBivector (-(S₀ • b3 1)) (-(M₀ • b3 2)) := by
  rw [polyBivectorArea_eq_basis, stressBivector_eq_basis]
  simp only [beamForceLoop_def, Fin.sum_univ_three, b3_def, b4_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  module

/-- Local stress loop in hybrid `(F, ξ, η, ζ)` space along a beam at axial position `x`. -/
noncomputable def beamLocalStressLoop (M₀ S₀ u x : ℝ) : PolygonalLoop4D 3 :=
  (beamForceLoop M₀ S₀ u).mapLinear (legendreHybridMap (x • b3 0))

theorem beamLocalStressLoop_def (M₀ S₀ u x : ℝ) :
    beamLocalStressLoop M₀ S₀ u x =
      (beamForceLoop M₀ S₀ u).mapLinear (legendreHybridMap (x • b3 0)) :=
  rfl

/-- Explicit vertices of `beamLocalStressLoop M₀ S₀ u x`:
`I = (-M₀, 0, 0, 0)`, `II = (S₀ x, S₀, 0, 0)`, `III = (-M₀, 0, 0, u)`. -/
theorem beamLocalStressLoop_vertices (M₀ S₀ u x : ℝ) :
    (beamLocalStressLoop M₀ S₀ u x).vertices =
      ![(-M₀) • b4 0, (S₀ * x) • b4 0 + S₀ • b4 1, (-M₀) • b4 0 + u • b4 3] := by
  have h1 : legendreHybridMap (x • b3 0) (b4 1) = b4 1 + x • b4 0 := by
    simpa [b3_def] using legendreHybridMap_b4_succ (x • b3 0) 0
  have h3 : legendreHybridMap (x • b3 0) (b4 3) = b4 3 := by
    simpa [b3_def] using legendreHybridMap_b4_succ (x • b3 0) 2
  funext k; fin_cases k
  · simp [beamLocalStressLoop_def, beamForceLoop_def, neg_smul]
  · simp [beamLocalStressLoop_def, beamForceLoop_def, h1, smul_add, smul_smul, add_comm]
  · simp [beamLocalStressLoop_def, beamForceLoop_def, h3, neg_smul]

/-- The oriented bivector area of `beamLocalStressLoop M₀ S₀ u x` equals
`(u / 2) • stressBivector (-(S₀ • b3 1)) ((M₀ + S₀ * x) • b3 2)`. -/
theorem polyBivectorArea_beamLocalStressLoop (M₀ S₀ u x : ℝ) :
    polyBivectorArea (beamLocalStressLoop M₀ S₀ u x) =
      (u / 2) • stressBivector (-(S₀ • b3 1)) ((M₀ + S₀ * x) • b3 2) := by
  rw [beamLocalStressLoop_def, polyBivectorArea_mapLinear, polyBivectorArea_beamForceLoop,
    map_smul, exteriorMap_legendreHybridMap_stressBivector]
  congr 2; ext i
  fin_cases i <;> simp [cross3_apply, cross_apply, b3_def]
  ring

/-- Triangular stress loop along a beam at coordinate `x` with initial moment `M₀`, shear `S₀`,
and force scale `u = 2` units. -/
noncomputable def beamTriangularStressLoop (M₀ S₀ x : ℝ) : PolygonalLoop4D 3 :=
  beamLocalStressLoop M₀ S₀ 2 x

theorem beamTriangularStressLoop_def (M₀ S₀ x : ℝ) :
    beamTriangularStressLoop M₀ S₀ x = beamLocalStressLoop M₀ S₀ 2 x :=
  rfl

/-- With `u = 2`, the oriented bivector area of `beamTriangularStressLoop M₀ S₀ x` equals
`stressBivector (-(S₀ • b3 1)) ((M₀ + S₀ * x) • b3 2)`. -/
theorem polyBivectorArea_beamTriangularStressLoop (M₀ S₀ x : ℝ) :
    polyBivectorArea (beamTriangularStressLoop M₀ S₀ x) =
      stressBivector (-(S₀ • b3 1)) ((M₀ + S₀ * x) • b3 2) := by
  rw [beamTriangularStressLoop_def, polyBivectorArea_beamLocalStressLoop]
  norm_num

/-- The `{0, 3}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` equals
`M₀ + S₀ * x`. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair03 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {0, 3} = M₀ + S₀ * x := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- The `{1, 3}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` equals `S₀`,
representing the constant shear force `-S₀ e₃ e₁`. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair13 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {1, 3} = S₀ := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- The `{0, 1}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` vanishes. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair01 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {0, 1} = 0 := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- The `{0, 2}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` vanishes. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair02 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {0, 2} = 0 := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- The `{1, 2}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` vanishes. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair12 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {1, 2} = 0 := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- The `{2, 3}` bivector area coordinate of `beamTriangularStressLoop M₀ S₀ x` vanishes. -/
@[simp]
theorem extCoordEquiv_beamTriangularStressLoop_pair23 (M₀ S₀ x : ℝ) :
    extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {2, 3} = 0 := by
  simp [polyBivectorArea_beamTriangularStressLoop, b3_def]

/-- Figure 7 shorthand equivalence: the `e4 0 * e4 3` bending-moment component of
`beamTriangularStressLoop M₀ S₀ x` equals the flag bivector `e4 0 * ι ((M₀ + S₀ * x) • b4 3)`. -/
theorem beamTriangularStressLoop_moment_eq_flag (M₀ S₀ x : ℝ) :
    (extCoordEquiv (polyBivectorArea (beamTriangularStressLoop M₀ S₀ x)) {0, 3}) • (e4 0 * e4 3) =
      e4 0 * ExteriorAlgebra.ι ℝ ((M₀ + S₀ * x) • b4 3) := by
  simp [e4_def]

end Papers.arxiv_2603_16488
