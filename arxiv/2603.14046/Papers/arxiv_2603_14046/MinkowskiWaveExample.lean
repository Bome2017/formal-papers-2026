module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Minkowski Spacetime Infrastructure and Example 3 (Shear-Free 3+2-Function Family)

This module formalizes Minkowski spacetime coordinate calculus helpers and Example 3 of Govind
Menon and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1` (lines 496--525):

* Minkowski spacetime `minkowskiOpen`, `minkowskiMetric`, `minkowskiOrientation` with coordinates
  $(t, x, y, z) = (p^0, p^1, p^2, p^3)$ and signature $(-, +, +, +)$.
* **Example 3** (`ex3L`, `ex3S`, `ex3Alpha`, `ex3N`, `ex3SHat`, `ex3AlphaHat`, `ex3FieldForm`):
  $l = \partial_t + \partial_z$ is affinely geodesic and shear-free, admits a 3-variable family
  $\Theta_3(x, y, z - t)$ of rotated null field sheet foliations, and supports the 3+2-function
  null force-free family $F = (-dt + dz) \wedge (A\,dx + B\,dy)$ with $B = B_3(x, y, z - t)$ and
  $A = \int_0^y \partial_x B_3(x, \eta, z - t)\,d\eta + \tilde{A}(x, z - t)$.
-/

public section

open Bundle Filter Lorentzian MeasureTheory Module Set TauCeti TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Interval Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

local notation "ℝ4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### 1. Minkowski Spacetime and Coordinate Calculus Helpers -/

section MinkowskiInfra

/-- Ambient Minkowski spacetime $\mathbb{R}^{1,3}$ with coordinates $(t, x, y, z)$. -/
def minkowskiOpen : Opens ℝ4 := ⊤

/-- Diagonal Minkowski metric matrix $\mathrm{diag}(-1, 1, 1, 1)$ in signature $(-, +, +, +)$. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Definition lemma for `minkowskiMatrix`. -/
theorem minkowskiMatrix_def : minkowskiMatrix = Matrix.diagonal ![-1, 1, 1, 1] := by rfl

/-- Component evaluation of `minkowskiMatrix`. -/
@[simp]
theorem minkowskiMatrix_apply (i j : Fin 4) :
    minkowskiMatrix i j = (Matrix.diagonal ![-1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rfl

/-- Smooth Minkowski metric on any open subset $U \subseteq \mathbb{R}^{1,3}$. -/
def minkowskiMetricOn (U : Opens ℝ4) : ContMDiffNondegenerateMetric (I := I4) (M := U) :=
  mkCoordMetric U (fun _ ↦ minkowskiMatrix) (fun _ _ ↦ contDiffOn_const)
    (fun _ _ ↦ Matrix.isSymm_diagonal ![-1, 1, 1, 1])
    (fun _ _ ↦ by rw [minkowskiMatrix, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num)

/-- Smooth Minkowski metric on all of $\mathbb{R}^{1,3}$. -/
def minkowskiMetric : ContMDiffNondegenerateMetric (I := I4) (M := minkowskiOpen) :=
  minkowskiMetricOn minkowskiOpen

/-- Definition lemma for `minkowskiMetric`. -/
theorem minkowskiMetric_def : minkowskiMetric = minkowskiMetricOn minkowskiOpen := by rfl

/-- Canonical coordinate orientation on an open subset of $\mathbb{R}^{1,3}$. -/
def minkowskiOrientationOn (U : Opens ℝ4) : Orientation I4 U (Fin 4) :=
  coordOrientation U

/-- Canonical coordinate orientation on Minkowski spacetime. -/
def minkowskiOrientation : Orientation I4 minkowskiOpen (Fin 4) :=
  minkowskiOrientationOn minkowskiOpen

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
private def vec4 (t x y z : ℝ) : ℝ4 := WithLp.toLp 2 ![t, x, y, z]

private theorem vec2_eq_smul (a b : ℝ) :
    vec2 a b = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [vec2]

private theorem vec3_eq_smul (a b c : ℝ) :
    vec3 a b c = a • EuclideanSpace.single 0 (1 : ℝ) +
      b • EuclideanSpace.single 1 (1 : ℝ) + c • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [vec3]

/-- Pointwise coordinate evaluation of `minkowskiMetricOn U`. -/
theorem minkowskiMetricOn_apply (U : Opens ℝ4) (p : U) (v w : TangentSpace I4 p) :
    minkowskiMetricOn U p v w =
      -(tangentCoordEquiv U p v 0 * tangentCoordEquiv U p w 0) +
        tangentCoordEquiv U p v 1 * tangentCoordEquiv U p w 1 +
        tangentCoordEquiv U p v 2 * tangentCoordEquiv U p w 2 +
        tangentCoordEquiv U p v 3 * tangentCoordEquiv U p w 3 := by
  unfold minkowskiMetricOn
  erw [mkCoordMetric_apply]
  simp [minkowskiMatrix, Fin.sum_univ_four]

/-- Pointwise coordinate evaluation of `minkowskiMetric`. -/
theorem minkowskiMetric_apply (p : minkowskiOpen) (v w : TangentSpace I4 p) :
    minkowskiMetric p v w =
      -(tangentCoordEquiv minkowskiOpen p v 0 * tangentCoordEquiv minkowskiOpen p w 0) +
        tangentCoordEquiv minkowskiOpen p v 1 * tangentCoordEquiv minkowskiOpen p w 1 +
        tangentCoordEquiv minkowskiOpen p v 2 * tangentCoordEquiv minkowskiOpen p w 2 +
        tangentCoordEquiv minkowskiOpen p v 3 * tangentCoordEquiv minkowskiOpen p w 3 :=
  minkowskiMetricOn_apply minkowskiOpen p v w

/-- Directional derivative along the $i$-th coordinate ray equals the Fréchet derivative at 0. -/
theorem hasDerivAt_coord_add {F : ℝ4 → ℝ} {p : ℝ4} (hF : DifferentiableAt ℝ F p)
    (i : Fin 4) :
    HasDerivAt (fun τ : ℝ ↦ F (p + τ • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ F p (EuclideanSpace.single i (1 : ℝ))) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ p + τ • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p
  have hp0 : p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = p := by simp
  have hF' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [hp0]; exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hline

/-- Coordinate-vector pairing with the Minkowski Levi-Civita connection $\nabla_Y X$. -/
theorem g_leviCivita_minkowski_coordVec (U : Opens ℝ4)
    (X Y : Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯)
    {p : U} {X₀ Y₀ : ℝ4 → ℝ4}
    (hX₀ : ∀ q : U, tangentCoordEquiv U q (X q) = X₀ q.1)
    (hY₀ : ∀ q : U, tangentCoordEquiv U q (Y q) = Y₀ q.1)
    (hXdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ X₀ y j) p.1)
    (hYdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ Y₀ y j) p.1) (k : Fin 4) :
    (minkowskiMetricOn U) p ((minkowskiMetricOn U).leviCivitaConnection Y p (X p))
        (coordVec U k p) =
      minkowskiMatrix k k * ∑ i : Fin 4, X₀ p.1 i *
        fderiv ℝ (fun y ↦ Y₀ y k) p.1 (EuclideanSpace.single i (1 : ℝ)) := by
  let g := minkowskiMetricOn U
  let dX : Fin 4 → Fin 4 → ℝ := fun j i ↦
    fderiv ℝ (fun y ↦ X₀ y j) p.1 (EuclideanSpace.single i (1 : ℝ))
  let dY : Fin 4 → Fin 4 → ℝ := fun j i ↦
    fderiv ℝ (fun y ↦ Y₀ y j) p.1 (EuclideanSpace.single i (1 : ℝ))
  have hdX := fun j i ↦ hasDerivAt_coord_add (hXdiff j) i
  have hdY := fun j i ↦ hasDerivAt_coord_add (hYdiff j) i
  have hkos := two_apply_leviCivitaConnection_eq U g X Y (coordVec U k) p
  have hg_Y : ∀ q : U, g q (Y q) (coordVec U k q) = minkowskiMatrix k k * Y₀ q.1 k := fun q ↦ by
    rw [minkowskiMetricOn_apply, hY₀ q]; fin_cases k <;> simp [coordVec_apply, minkowskiMatrix]
  have hg_X : ∀ q : U, g q (X q) (coordVec U k q) = minkowskiMatrix k k * X₀ q.1 k := fun q ↦ by
    rw [minkowskiMetricOn_apply, hX₀ q]; fin_cases k <;> simp [coordVec_apply, minkowskiMatrix]
  have hg_XY : ∀ q : U,
      g q (X q) (Y q) = ∑ i : Fin 4, minkowskiMatrix i i * X₀ q.1 i * Y₀ q.1 i := fun q ↦ by
    rw [minkowskiMetricOn_apply, hX₀ q, hY₀ q]; simp [minkowskiMatrix, Fin.sum_univ_four]
  have h1 : mvfderiv I4 (fun q ↦ g q (Y q) (coordVec U k q)) p (X p) =
      minkowskiMatrix k k * ∑ i : Fin 4, X₀ p.1 i * dY k i := by
    rw [show (fun q ↦ g q (Y q) (coordVec U k q)) = fun q ↦ minkowskiMatrix k k * Y₀ q.1 k from
        funext hg_Y, mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) ((hYdiff k).const_mul _)
        (fun i ↦ (hdY k i).const_mul _), hX₀ p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [dY]; ring
  have h2 : mvfderiv I4 (fun q ↦ g q (X q) (coordVec U k q)) p (Y p) =
      minkowskiMatrix k k * ∑ i : Fin 4, Y₀ p.1 i * dX k i := by
    rw [show (fun q ↦ g q (X q) (coordVec U k q)) = fun q ↦ minkowskiMatrix k k * X₀ q.1 k from
        funext hg_X, mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) ((hXdiff k).const_mul _)
        (fun i ↦ (hdX k i).const_mul _), hY₀ p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [dX]; ring
  have h3 : mvfderiv I4 (fun q ↦ g q (X q) (Y q)) p (coordVec U k p) =
      ∑ i : Fin 4, minkowskiMatrix i i * (dX i k * Y₀ p.1 i + X₀ p.1 i * dY i k) := by
    have hdiff_XY : DifferentiableAt ℝ
        (fun q : ℝ4 ↦ ∑ i : Fin 4, minkowskiMatrix i i * X₀ q i * Y₀ q i) p.1 :=
      DifferentiableAt.fun_sum fun i _ ↦ ((hXdiff i).const_mul (minkowskiMatrix i i)).fun_mul
        (hYdiff i)
    have hsum : ∀ m : Fin 4, HasDerivAt
        (fun τ : ℝ ↦ ∑ i : Fin 4, minkowskiMatrix i i *
          X₀ (p.1 + τ • EuclideanSpace.single m (1 : ℝ)) i *
          Y₀ (p.1 + τ • EuclideanSpace.single m (1 : ℝ)) i)
        (∑ i : Fin 4, minkowskiMatrix i i * (dX i m * Y₀ p.1 i + X₀ p.1 i * dY i m)) 0 :=
      fun m ↦ HasDerivAt.fun_sum fun i _ ↦
        ((((hdX i m).const_mul (minkowskiMatrix i i)).mul (hdY i m)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [zero_smul, add_zero, dX, dY]; ring)
    rw [show (fun q ↦ g q (X q) (Y q)) =
        fun q ↦ ∑ i : Fin 4, minkowskiMatrix i i * X₀ q.1 i * Y₀ q.1 i from funext hg_XY,
      mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) hdiff_XY hsum]
    simp [coordVec_apply]
  have hbr_Yk : ∀ i : Fin 4,
      tangentCoordEquiv U p (mlieBracket I4 Y (coordVec U k) p) i = -dY i k := fun i ↦ by
    rw [mlieBracket_coord_component U Y (coordVec U k) hY₀
      (fun q ↦ coordVec_eq_single U k q) hYdiff (fun _ ↦ differentiableAt_const _) hdY
      (fun _ _ ↦ hasDerivAt_const _ _) i]; simp [dY]
  have hbr_Xk : ∀ i : Fin 4,
      tangentCoordEquiv U p (mlieBracket I4 X (coordVec U k) p) i = -dX i k := fun i ↦ by
    rw [mlieBracket_coord_component U X (coordVec U k) hX₀
      (fun q ↦ coordVec_eq_single U k q) hXdiff (fun _ ↦ differentiableAt_const _) hdX
      (fun _ _ ↦ hasDerivAt_const _ _) i]; simp [dX]
  have h4 : g p (X p) (mlieBracket I4 Y (coordVec U k) p) =
      ∑ i : Fin 4, minkowskiMatrix i i * X₀ p.1 i * (-dY i k) := by
    rw [minkowskiMetricOn_apply, hX₀ p, hbr_Yk 0, hbr_Yk 1, hbr_Yk 2, hbr_Yk 3]
    simp [minkowskiMatrix, Fin.sum_univ_four]; ring
  have h5 : g p (Y p) (mlieBracket I4 X (coordVec U k) p) =
      ∑ i : Fin 4, minkowskiMatrix i i * Y₀ p.1 i * (-dX i k) := by
    rw [minkowskiMetricOn_apply, hY₀ p, hbr_Xk 0, hbr_Xk 1, hbr_Xk 2, hbr_Xk 3]
    simp [minkowskiMatrix, Fin.sum_univ_four]; ring
  have h6 : g p (coordVec U k p) (mlieBracket I4 X Y p) =
      minkowskiMatrix k k * ∑ i : Fin 4, (X₀ p.1 i * dY k i - Y₀ p.1 i * dX k i) := by
    rw [minkowskiMetricOn_apply]
    have hbr := mlieBracket_coord_component U X Y hX₀ hY₀ hXdiff hYdiff hdX hdY
    fin_cases k <;>
      simp [coordVec_apply, minkowskiMatrix, hbr, dX, dY, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4, h5, h6] at hkos
  change 2 * g p (g.leviCivitaConnection Y p (X p)) (coordVec U k p) = _ at hkos
  dsimp only [g] at hkos
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_add, mul_assoc,
    Fin.sum_univ_four] at hkos ⊢
  fin_cases k <;> simp [minkowskiMatrix] at hkos ⊢ <;> linarith

/-- Minkowski pairing $g(\nabla_X Y, Z)$ via coordinate directional derivatives. -/
theorem g_leviCivita_minkowski (U : Opens ℝ4)
    (X Y Z : Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯)
    {p : U} {X₀ Y₀ : ℝ4 → ℝ4}
    (hX₀ : ∀ q : U, tangentCoordEquiv U q (X q) = X₀ q.1)
    (hY₀ : ∀ q : U, tangentCoordEquiv U q (Y q) = Y₀ q.1)
    (hXdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ X₀ y j) p.1)
    (hYdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ Y₀ y j) p.1) :
    (minkowskiMetricOn U) p ((minkowskiMetricOn U).leviCivitaConnection Y p (X p)) (Z p) =
      ∑ k : Fin 4, minkowskiMatrix k k * (∑ i : Fin 4, X₀ p.1 i *
        fderiv ℝ (fun y ↦ Y₀ y k) p.1 (EuclideanSpace.single i (1 : ℝ))) *
        tangentCoordEquiv U p (Z p) k := by
  have hZ : Z p = ∑ k : Fin 4, tangentCoordEquiv U p (Z p) k • coordVec U k p := by
    apply (tangentCoordEquiv U p).injective; ext j
    simp [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, coordVec_apply]
  conv_lhs => rw [hZ]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [g_leviCivita_minkowski_coordVec U X Y hX₀ hY₀ hXdiff hYdiff k]; ring

/-- Vanishing of $g(\nabla_X Y, Z)$ when $Y$ has constant Minkowski coordinate components. -/
theorem g_leviCivita_minkowski_const_right (U : Opens ℝ4)
    (X Y Z : Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯)
    {p : U} {X₀ : ℝ4 → ℝ4} {c : ℝ4}
    (hX₀ : ∀ q : U, tangentCoordEquiv U q (X q) = X₀ q.1)
    (hY₀ : ∀ q : U, tangentCoordEquiv U q (Y q) = c)
    (hXdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ X₀ y j) p.1) :
    (minkowskiMetricOn U) p ((minkowskiMetricOn U).leviCivitaConnection Y p (X p)) (Z p) = 0 := by
  rw [g_leviCivita_minkowski U X Y Z hX₀ hY₀ hXdiff (fun _ ↦ differentiableAt_const _)]
  simp

/-- Coordinate exterior derivative formula for a smooth 2-form evaluated on
$(\partial_i, \partial_j, \partial_k)$. -/
theorem mextDeriv_apply_coordVec (U : Opens ℝ4) (F : SmoothForm I4 U ℝ 2) (p : U)
    (i j k : Fin 4) {Fjk Fik Fij : ℝ4 → ℝ}
    (hjk : ∀ q : U, F.1 q ![coordVec U j q, coordVec U k q] = Fjk q.1)
    (hik : ∀ q : U, F.1 q ![coordVec U i q, coordVec U k q] = Fik q.1)
    (hij : ∀ q : U, F.1 q ![coordVec U i q, coordVec U j q] = Fij q.1)
    (hd_jk : DifferentiableAt ℝ Fjk p.1) (hd_ik : DifferentiableAt ℝ Fik p.1)
    (hd_ij : DifferentiableAt ℝ Fij p.1) :
    mextDeriv F.1 p ![coordVec U i p, coordVec U j p, coordVec U k p] =
      fderiv ℝ Fjk p.1 (EuclideanSpace.single i (1 : ℝ)) -
        fderiv ℝ Fik p.1 (EuclideanSpace.single j (1 : ℝ)) +
        fderiv ℝ Fij p.1 (EuclideanSpace.single k (1 : ℝ)) := by
  let _ : IsManifold I4 2 U := IsManifold.of_le (n := ∞) (by simp)
  have h := SmoothForm.mextDeriv_apply_two (φ := F)
    (U := coordVec U i) (V := coordVec U j) (W := coordVec U k) (x := p)
    ((coordVec U i).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    ((coordVec U j).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    ((coordVec U k).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  rw [mlieBracket_coordVec, mlieBracket_coordVec, mlieBracket_coordVec] at h
  have hz : ∀ u : TangentSpace I4 p, F.1 p ![0, u] = 0 := fun u ↦ by
    rw [show (![0, u] : Fin 2 → TangentSpace I4 p) = Function.update ![u, u] 0 0 from
      funext fun r ↦ by fin_cases r <;> rfl]
    exact (F.1 p).map_update_zero ![u, u] 0
  rw [hz, hz, hz] at h
  have hi := mvfderiv_coord_eq_sum_partial U hjk hd_jk
    (fun m ↦ hasDerivAt_coord_add hd_jk m) (coordVec U i p)
  have hj := mvfderiv_coord_eq_sum_partial U hik hd_ik
    (fun m ↦ hasDerivAt_coord_add hd_ik m) (coordVec U j p)
  have hk := mvfderiv_coord_eq_sum_partial U hij hd_ij
    (fun m ↦ hasDerivAt_coord_add hd_ij m) (coordVec U k p)
  simp only [coordVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hi hj hk
  linarith

/-- Vanishing of `mextDeriv F.1 p` from the four strictly increasing coordinate triples. -/
theorem mextDeriv_eq_zero_of_coordVec_sorted (U : Opens ℝ4)
    (F : SmoothForm I4 U ℝ 2) (p : U)
    (h012 : mextDeriv F.1 p ![coordVec U 0 p, coordVec U 1 p, coordVec U 2 p] = 0)
    (h013 : mextDeriv F.1 p ![coordVec U 0 p, coordVec U 1 p, coordVec U 3 p] = 0)
    (h023 : mextDeriv F.1 p ![coordVec U 0 p, coordVec U 2 p, coordVec U 3 p] = 0)
    (h123 : mextDeriv F.1 p ![coordVec U 1 p, coordVec U 2 p, coordVec U 3 p] = 0) :
    mextDeriv F.1 p = 0 := by
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I4 p) :=
    (PiLp.basisFun 2 ℝ (Fin 4)).map (tangentCoordEquiv U p).symm.toLinearEquiv
  have hb : ∀ i : Fin 4, b i = coordVec U i p := fun i ↦ by
    apply (tangentCoordEquiv U p).injective
    simp only [b, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      tangentCoordEquiv_apply_symm, coordVec_eq_single]
    ext j; simp [PiLp.basisFun_apply]
  refine continuousAlternatingMap_eq_of_apply_basis b (mextDeriv F.1 p) 0 fun f ↦ ?_
  have hsw01 : ∀ x y z, mextDeriv F.1 p ![b y, b x, b z] = -mextDeriv F.1 p ![b x, b y, b z] :=
    fun x y z ↦ by
      have hs := (mextDeriv F.1 p).map_swap ![b x, b y, b z] (by decide : (0 : Fin 3) ≠ 1)
      rw [show (![b x, b y, b z] ∘ Equiv.swap (0 : Fin 3) 1 : Fin 3 → _) = ![b y, b x, b z] from
        funext fun r ↦ by fin_cases r <;> rfl] at hs; exact hs
  have hsw12 : ∀ x y z, mextDeriv F.1 p ![b x, b z, b y] = -mextDeriv F.1 p ![b x, b y, b z] :=
    fun x y z ↦ by
      have hs := (mextDeriv F.1 p).map_swap ![b x, b y, b z] (by decide : (1 : Fin 3) ≠ 2)
      rw [show (![b x, b y, b z] ∘ Equiv.swap (1 : Fin 3) 2 : Fin 3 → _) = ![b x, b z, b y] from
        funext fun r ↦ by fin_cases r <;> rfl] at hs; exact hs
  have htriple : ∀ i j k : Fin 4, mextDeriv F.1 p ![b i, b j, b k] = 0 := fun i j k ↦ by
    by_cases hij : i = j
    · subst hij; exact (mextDeriv F.1 p).map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 1)
    by_cases hik : i = k
    · subst hik; exact (mextDeriv F.1 p).map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 2)
    by_cases hjk : j = k
    · subst hjk; exact (mextDeriv F.1 p).map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 3) ≠ 2)
    have ht : ∀ {x y z : Fin 4}, x < y → y < z →
        mextDeriv F.1 p ![b x, b y, b z] = 0 := fun {x y z} hxy hyz ↦ by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> try exact absurd (hxy.trans hyz) (by decide)
      all_goals try exact absurd hxy (by decide)
      all_goals try exact absurd hyz (by decide)
      · exact (hb 0 ▸ hb 1 ▸ hb 2 ▸ h012)
      · exact (hb 0 ▸ hb 1 ▸ hb 3 ▸ h013)
      · exact (hb 0 ▸ hb 2 ▸ hb 3 ▸ h023)
      · exact (hb 1 ▸ hb 2 ▸ hb 3 ▸ h123)
    rcases lt_or_gt_of_ne hij with h_ij | h_ji
    · rcases lt_or_gt_of_ne hjk with h_jk | h_kj
      · exact ht h_ij h_jk
      · rcases lt_or_gt_of_ne hik with h_ik | h_ki
        · rw [← neg_neg (mextDeriv F.1 p ![b i, b j, b k]), ← hsw12, ht h_ik h_kj, neg_zero]
        · rw [← neg_neg (mextDeriv F.1 p ![b i, b j, b k]), ← hsw12, hsw01,
            ht h_ki h_ij, neg_zero, neg_zero]
    · rcases lt_or_gt_of_ne hik with h_ik | h_ki
      · rw [← neg_neg (mextDeriv F.1 p ![b i, b j, b k]), ← hsw01, ht h_ji h_ik, neg_zero]
      · rcases lt_or_gt_of_ne hjk with h_jk | h_kj
        · rw [← neg_neg (mextDeriv F.1 p ![b i, b j, b k]), ← hsw01, hsw12,
            ht h_jk h_ki, neg_zero, neg_zero]
        · have h0 : mextDeriv F.1 p ![b i, b j, b k] = -(mextDeriv F.1 p ![b k, b j, b i]) := by
            rw [hsw01, hsw12, hsw01, neg_neg]
          rw [h0, ht h_kj h_ji, neg_zero]
  rw [show b ∘ f = ![b (f 0), b (f 1), b (f 2)] from funext fun r ↦ by fin_cases r <;> rfl,
    htriple (f 0) (f 1) (f 2)]; rfl

end MinkowskiInfra

/-! ### 2. Example 3: Constant Null Congruence and Explicit 3+2-Function FFE Family -/

section Example3

/-- Null geodesic vector field $l = \partial_t + \partial_z$ on Minkowski spacetime. -/
def ex3L : Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField minkowskiOpen ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
    (fun i ↦ by fin_cases i <;> exact contDiffOn_const)

/-- Spacelike vector field $s = \partial_y$ orthogonal to $l$ on Minkowski spacetime. -/
def ex3S : Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  coordVec minkowskiOpen 2

/-- Spacelike vector field $\alpha = \partial_x$ orthogonal to $l$ on Minkowski spacetime. -/
def ex3Alpha : Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  coordVec minkowskiOpen 1

/-- Auxiliary null vector field $n = \frac{1}{2}(\partial_t - \partial_z)$ completing the tetrad.
-/
def ex3N : Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField minkowskiOpen ![fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ -(1 / 2)]
    (fun i ↦ by fin_cases i <;> exact contDiffOn_const)

private theorem ex3L_coord (p : minkowskiOpen) :
    tangentCoordEquiv minkowskiOpen p (ex3L p) = vec4 1 0 0 1 := by
  ext j; fin_cases j <;> simp [ex3L, vec4]

private theorem ex3S_coord (p : minkowskiOpen) :
    tangentCoordEquiv minkowskiOpen p (ex3S p) = vec4 0 0 1 0 := by
  ext j; fin_cases j <;> simp [ex3S, vec4]

private theorem ex3Alpha_coord (p : minkowskiOpen) :
    tangentCoordEquiv minkowskiOpen p (ex3Alpha p) = vec4 0 1 0 0 := by
  ext j; fin_cases j <;> simp [ex3Alpha, vec4]

/-- The frame $(s, l, \alpha, n)$ of Example 3 is a smooth null tetrad on Minkowski spacetime. -/
theorem ex3_isNullTetrad : IsNullTetrad minkowskiMetric ex3S ex3L ex3Alpha ex3N := by
  rw [isNullTetrad_iff]; intro p
  simp only [minkowskiMetric, minkowskiMetricOn_apply, ex3S, ex3L, ex3Alpha, ex3N,
    coordVec_apply, mkCoordVecField_apply]
  norm_num

/-- The vector field $l = \partial_t + \partial_z$ is an affinely parameterized null geodesic
field on Minkowski spacetime. -/
theorem ex3_isNullGeodesicField : IsNullGeodesicField minkowskiMetric ex3L := by
  rw [isNullGeodesicField_iff]; intro p
  refine ⟨((isNullTetrad_iff _ _ _ _ _).mp ex3_isNullTetrad p).2.2.2.1, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun v : ℝ4 ↦ v 0) (congrArg (tangentCoordEquiv minkowskiOpen p) h0)
    rw [ex3L_coord, map_zero] at h; simp [vec4] at h
  · refine leviCivitaConnection_self_eq_zero_of_coordVec minkowskiOpen minkowskiMetric ex3L p
      fun k ↦ ?_
    have h0 := g_leviCivita_minkowski_const_right minkowskiOpen ex3L ex3L
      (coordVec minkowskiOpen k) (p := p) ex3L_coord ex3L_coord (fun _ ↦ differentiableAt_const _)
    change 2 * minkowskiMetric p (minkowskiMetric.leviCivitaConnection ex3L p (ex3L p))
      (coordVec minkowskiOpen k p) = 0
    rw [minkowskiMetric_def, h0, mul_zero]

/-- The triple $(l, s, \alpha)$ admits uniform equipartition of null mean curvature. -/
theorem ex3_admitsUniformEquipartition :
    AdmitsUniformEquipartition minkowskiMetric ex3L ex3S ex3Alpha := by
  rw [admitsUniformEquipartition_iff, admitsEquipartition_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;> rw [minkowskiMetric_def]
  · rw [g_leviCivita_minkowski_const_right minkowskiOpen ex3S ex3L ex3S (p := p)
        ex3S_coord ex3L_coord (fun _ ↦ differentiableAt_const _),
      g_leviCivita_minkowski_const_right minkowskiOpen ex3Alpha ex3L ex3Alpha (p := p)
        ex3Alpha_coord ex3L_coord (fun _ ↦ differentiableAt_const _)]
  · rw [g_leviCivita_minkowski_const_right minkowskiOpen ex3S ex3L ex3Alpha (p := p)
        ex3S_coord ex3L_coord (fun _ ↦ differentiableAt_const _),
      g_leviCivita_minkowski_const_right minkowskiOpen ex3Alpha ex3L ex3S (p := p)
        ex3Alpha_coord ex3L_coord (fun _ ↦ differentiableAt_const _), add_zero]

/-- The null congruence $l = \partial_t + \partial_z$ is shear-free on Minkowski spacetime. -/
theorem ex3_isShearFree : IsShearFree minkowskiMetric ex3L ex3S ex3Alpha :=
  (admitsUniformEquipartition_iff_isShearFree minkowskiMetric ex3_isNullTetrad).mp
    ex3_admitsUniformEquipartition

/-- Three-variable rotation angle $\Theta(t, x, y, z) = \Theta_3(x, y, z - t)$. -/
def ex3Theta (Θ₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (p : minkowskiOpen) : ℝ :=
  Θ₃ (WithLp.toLp 2 ![p.1 1, p.1 2, p.1 3 - p.1 0])

private def ex3WaveCoord (p : ℝ4) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 1) (p 2) (p 3 - p 0)

private theorem contDiff_ex3WaveCoord : ContDiff ℝ ∞ ex3WaveCoord := by
  have heq : ex3WaveCoord = fun p ↦
      (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ) p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ) p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ) p -
          (EuclideanSpace.proj 0 : ℝ4 →L[ℝ] ℝ) p) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext fun p ↦ vec3_eq_smul (p 1) (p 2) (p 3 - p 0)
  rw [heq]; fun_prop

private theorem fderiv_wave3_t_add_z {F₃ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF₃ : ContDiff ℝ ∞ F₃) (p : ℝ4) :
    fderiv ℝ (fun q : ℝ4 ↦ F₃ (ex3WaveCoord q)) p (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun q : ℝ4 ↦ F₃ (ex3WaveCoord q)) p (EuclideanSpace.single 3 (1 : ℝ)) = 0 := by
  have hF : DifferentiableAt ℝ (fun q : ℝ4 ↦ F₃ (ex3WaveCoord q)) p :=
    (hF₃.comp contDiff_ex3WaveCoord).differentiable (by simp) p
  have hF3 : DifferentiableAt ℝ F₃ (ex3WaveCoord p) := hF₃.differentiable (by simp) _
  have ht : HasDerivAt (fun τ : ℝ ↦ F₃ (ex3WaveCoord (p + τ • EuclideanSpace.single 0 (1 : ℝ))))
      (-fderiv ℝ F₃ (ex3WaveCoord p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
    let c₀ : EuclideanSpace ℝ (Fin 3) :=
      p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        p 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have hl : HasDerivAt (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 0 (1 : ℝ)))
        ((-1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      have heq : (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 0 (1 : ℝ))) = fun τ : ℝ ↦
          ((p 3 - p 0 - τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) + c₀ := by
        funext τ; ext j; fin_cases j <;> simp [c₀, ex3WaveCoord, vec3]; ring
      rw [heq]
      have hd : HasDerivAt (fun τ : ℝ ↦ p 3 - p 0 - τ) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (p 3 - p 0)).sub (hasDerivAt_id (0 : ℝ))
      simpa using (hd.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).add_const c₀
    have hp0 : ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) = ex3WaveCoord p := by
      simp
    have hF3' : HasFDerivAt F₃ (fderiv ℝ F₃ (ex3WaveCoord p))
        (ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))) := by
      rw [hp0]; exact hF3.hasFDerivAt
    exact (hF3'.comp_hasDerivAt 0 hl).congr_deriv (by simp)
  have hz : HasDerivAt (fun τ : ℝ ↦ F₃ (ex3WaveCoord (p + τ • EuclideanSpace.single 3 (1 : ℝ))))
      (fderiv ℝ F₃ (ex3WaveCoord p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
    let c₀ : EuclideanSpace ℝ (Fin 3) :=
      p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        p 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have hl : HasDerivAt (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 3 (1 : ℝ)))
        ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      have heq : (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 3 (1 : ℝ))) = fun τ : ℝ ↦
          ((p 3 - p 0 + τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) + c₀ := by
        funext τ; ext j; fin_cases j <;> simp [c₀, ex3WaveCoord, vec3]; ring
      rw [heq]
      have hd : HasDerivAt (fun τ : ℝ ↦ p 3 - p 0 + τ) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (p 3 - p 0)).add (hasDerivAt_id (0 : ℝ))
      simpa using (hd.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).add_const c₀
    have hp0 : ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 3 (1 : ℝ)) = ex3WaveCoord p := by
      simp
    have hF3' : HasFDerivAt F₃ (fderiv ℝ F₃ (ex3WaveCoord p))
        (ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 3 (1 : ℝ))) := by
      rw [hp0]; exact hF3.hasFDerivAt
    exact (hF3'.comp_hasDerivAt 0 hl).congr_deriv (by simp)
  rw [(hasDerivAt_coord_add hF 0).unique ht, (hasDerivAt_coord_add hF 3).unique hz]; ring

/-- Smoothness of `ex3Theta` for any smooth 3-variable function $\Theta_3$. -/
theorem ex3Theta_contMDiff {Θ₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΘ₃ : ContDiff ℝ ∞ Θ₃) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (ex3Theta Θ₃) :=
  (hΘ₃.comp contDiff_ex3WaveCoord).contMDiff.comp contMDiff_subtype_val

/-- Rotated spacelike vector field $\hat{s} = \cos\Theta\,\partial_x + \sin\Theta\,\partial_y$. -/
def ex3SHat (Θ₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ₃ : ContDiff ℝ ∞ Θ₃) :
    Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  rotatedS ex3Alpha ex3S (ex3Theta Θ₃) (ex3Theta_contMDiff hΘ₃)

/-- Rotated spacelike vector field
$\hat{\alpha} = -\sin\Theta\,\partial_x + \cos\Theta\,\partial_y$. -/
def ex3AlphaHat (Θ₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ₃ : ContDiff ℝ ∞ Θ₃) :
    Cₛ^∞⟮I4; ℝ4, fun p : minkowskiOpen ↦ TangentSpace I4 p⟯ :=
  rotatedAlpha ex3Alpha ex3S (ex3Theta Θ₃) (ex3Theta_contMDiff hΘ₃)

/-- For every smooth 3-variable angle function $\Theta_3(x, y, z - t)$, the rotated tetrad
$(\hat{s}, l, \hat{\alpha}, n)$ generates a null field sheet foliation on Minkowski spacetime. -/
theorem ex3_rotated_isNullFieldSheetFoliation (Θ₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hΘ₃ : ContDiff ℝ ∞ Θ₃) :
    IsNullFieldSheetFoliation minkowskiMetric
      (fun p ↦ Submodule.span ℝ {ex3L p, ex3SHat Θ₃ hΘ₃ p})
      (ex3SHat Θ₃ hΘ₃) ex3L (ex3AlphaHat Θ₃ hΘ₃) ex3N := by
  have hbase : IsNullTetrad minkowskiMetric ex3Alpha ex3L ex3S ex3N :=
    (isNullTetrad_iff _ _ _ _ _).mpr fun p ↦ by
      obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ :=
        (isNullTetrad_iff _ _ _ _ _).mp ex3_isNullTetrad p
      exact ⟨hαα, hss, hnl, hll, hnn, (minkowskiMetric.apply_comm p _ _).trans hlα,
        (minkowskiMetric.apply_comm p _ _).trans hsα, hαn,
        (minkowskiMetric.apply_comm p _ _).trans hsl, hsn⟩
  have htet := isNullTetrad_rotatedFrame minkowskiMetric hbase
    (ex3Theta Θ₃) (ex3Theta_contMDiff hΘ₃)
  have hunif := admitsUniformEquipartition_of_same_null minkowskiMetric finrank_euclideanSpace_fin
    ex3_isNullTetrad htet ex3_isNullGeodesicField ex3_admitsUniformEquipartition
  refine (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mpr
    ⟨(isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr
      ⟨htet, ex3_isNullGeodesicField, fun _ ↦ rfl, ?_⟩,
      ((admitsUniformEquipartition_iff _ _ _ _).mp hunif).1⟩
  change IsInvolutiveDistribution I4 fun p ↦
    Submodule.span ℝ {ex3L p, rotatedS ex3Alpha ex3S (ex3Theta Θ₃) (ex3Theta_contMDiff hΘ₃) p}
  rw [isInvolutiveDistribution_of_isNullTetrad_iff minkowskiMetric htet fun _ ↦ rfl]
  intro p
  let Θ₀ : ℝ4 → ℝ := fun q ↦ Θ₃ (ex3WaveCoord q)
  have hΘ₀_diff : DifferentiableAt ℝ Θ₀ p.1 :=
    (hΘ₃.comp contDiff_ex3WaveCoord).differentiable (by simp) p.1
  let S₀ : ℝ4 → ℝ4 := fun q ↦ vec4 0 (Real.cos (Θ₀ q)) (Real.sin (Θ₀ q)) 0
  have hS₀ : ∀ q : minkowskiOpen,
      tangentCoordEquiv minkowskiOpen q (ex3SHat Θ₃ hΘ₃ q) = S₀ q.1 := fun q ↦ by
    ext j
    simp only [ex3SHat, rotatedS_apply, map_add, map_smul, ex3Alpha_coord, ex3S_coord,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S₀]
    fin_cases j <;> simp [vec4, ex3Theta, Θ₀, ex3WaveCoord, vec3]
  have hS_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ S₀ y j) p.1 := fun j ↦ by
    fin_cases j <;> simp only [S₀, vec4]
    · exact differentiableAt_const _
    · exact (Real.differentiable_cos _).comp p.1 hΘ₀_diff
    · exact (Real.differentiable_sin _).comp p.1 hΘ₀_diff
    · exact differentiableAt_const _
  have hS_t0 : ∀ j, fderiv ℝ (fun y ↦ S₀ y j) p.1 (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun y ↦ S₀ y j) p.1 (EuclideanSpace.single 3 (1 : ℝ)) = 0 := fun j ↦ by
    have hsum := fderiv_wave3_t_add_z hΘ₃ p.1
    have hcos_d : ∀ i : Fin 4,
        fderiv ℝ (fun y ↦ S₀ y 1) p.1 (EuclideanSpace.single i (1 : ℝ)) =
          -Real.sin (Θ₀ p.1) * fderiv ℝ Θ₀ p.1 (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      have hc := (Real.hasDerivAt_cos (Θ₀ (p.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))).comp
        (0 : ℝ) (hasDerivAt_coord_add hΘ₀_diff i)
      simp only [zero_smul, add_zero] at hc
      exact (hasDerivAt_coord_add (hS_diff 1) i).unique (hc.congr_deriv (by ring))
    have hsin_d : ∀ i : Fin 4,
        fderiv ℝ (fun y ↦ S₀ y 2) p.1 (EuclideanSpace.single i (1 : ℝ)) =
          Real.cos (Θ₀ p.1) * fderiv ℝ Θ₀ p.1 (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      have hs := (Real.hasDerivAt_sin (Θ₀ (p.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))).comp
        (0 : ℝ) (hasDerivAt_coord_add hΘ₀_diff i)
      simp only [zero_smul, add_zero] at hs
      exact (hasDerivAt_coord_add (hS_diff 2) i).unique (hs.congr_deriv (by ring))
    fin_cases j
    · simp [S₀, vec4]
    · change fderiv ℝ (fun y ↦ S₀ y 1) p.1 _ + fderiv ℝ (fun y ↦ S₀ y 1) p.1 _ = 0
      rw [hcos_d 0, hcos_d 3]; linear_combination -Real.sin (Θ₀ p.1) * hsum
    · change fderiv ℝ (fun y ↦ S₀ y 2) p.1 _ + fderiv ℝ (fun y ↦ S₀ y 2) p.1 _ = 0
      rw [hsin_d 0, hsin_d 3]; linear_combination Real.cos (Θ₀ p.1) * hsum
    · simp [S₀, vec4]
  have hbr0 : mlieBracket I4 ex3L (ex3SHat Θ₃ hΘ₃) p = 0 := by
    apply (tangentCoordEquiv minkowskiOpen p).injective; ext j
    rw [mlieBracket_coord_component minkowskiOpen ex3L (ex3SHat Θ₃ hΘ₃) ex3L_coord hS₀
      (fun _ ↦ differentiableAt_const _) hS_diff (fun _ _ ↦ hasDerivAt_const _ _)
      (fun a i ↦ hasDerivAt_coord_add (hS_diff a) i) j]
    simp only [Fin.sum_univ_four, vec4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, one_mul, zero_mul, map_zero, WithLp.ofLp_zero,
      Pi.zero_apply]
    simpa [ex3L_coord, vec4] using hS_t0 j
  change mlieBracket I4 ex3L (ex3SHat Θ₃ hΘ₃) p ∈ Submodule.span ℝ {ex3L p, ex3SHat Θ₃ hΘ₃ p}
  rw [hbr0]; exact Submodule.zero_mem _

/-- Three-variable magnetic-sector amplitude $B(t, x, y, z) = B_3(x, y, z - t)$ of Example 3. -/
def ex3B (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (p : minkowskiOpen) : ℝ :=
  B₃ (WithLp.toLp 2 ![p.1 1, p.1 2, p.1 3 - p.1 0])

/-- Explicit potential amplitude
$A(t, x, y, z) = \int_0^y \partial_x B_3(x, \eta, z - t)\,d\eta + \tilde{A}(x, z - t)$ of
Example 3. -/
def ex3A (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : minkowskiOpen) : ℝ :=
  (∫ η in (0 : ℝ)..p.1 2,
      fderiv ℝ B₃ (WithLp.toLp 2 ![p.1 1, η, p.1 3 - p.1 0]) (EuclideanSpace.single 0 (1 : ℝ))) +
    Atilde (WithLp.toLp 2 ![p.1 1, p.1 3 - p.1 0])

private def ex3AFun (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ η in (0 : ℝ)..q 1, fderiv ℝ B₃ (vec3 (q 0) η (q 2)) (EuclideanSpace.single 0 (1 : ℝ))) +
    Atilde (vec2 (q 0) (q 2))

private theorem contDiff_ex3AFun {B₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hB₃ : ContDiff ℝ ∞ B₃)
    {Atilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hAt : ContDiff ℝ ∞ Atilde) :
    ContDiff ℝ ∞ (ex3AFun B₃ Atilde) := by
  have hdB : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ B₃ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
    ((ContDiff.fderiv_right hB₃ (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const).of_le (by simp)
  let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun q s ↦
    fderiv ℝ B₃ (vec3 (q 0) (q 1 * s) (q 2)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K.uncurry := by
    have harg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        vec3 (p.1 0) (p.1 1 * p.2) (p.1 2)) =
        fun p ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 * p.2) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext p; ext j; fin_cases j <;> simp [vec3]
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      fderiv ℝ B₃ (vec3 (p.1 0) (p.1 1 * p.2) (p.1 2))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    rw [show (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fderiv ℝ B₃ (vec3 (p.1 0) (p.1 1 * p.2) (p.1 2))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
        (fun x ↦ fderiv ℝ B₃ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ∘
          fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ vec3 (p.1 0) (p.1 1 * p.2) (p.1 2) from rfl,
      harg]
    exact hdB.comp (by fun_prop)
  have hInt : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 3) ↦
      ∫ s in Set.Ioc (0 : ℝ) 1, K q s) :=
    ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp) hK_cd
  have hAt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Atilde (vec2 (q 0) (q 2))) := by
    have harg : (fun q : EuclideanSpace ℝ (Fin 3) ↦ vec2 (q 0) (q 2)) = fun q ↦
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext q; ext j; fin_cases j <;> simp [vec2]
    rw [show (fun q : EuclideanSpace ℝ (Fin 3) ↦ Atilde (vec2 (q 0) (q 2))) =
        Atilde ∘ fun q : EuclideanSpace ℝ (Fin 3) ↦ vec2 (q 0) (q 2) from rfl, harg]
    exact (hAt.of_le (by simp)).comp (by fun_prop)
  have hEq : ex3AFun B₃ Atilde = fun q ↦
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q *
        (∫ s in Set.Ioc (0 : ℝ) 1, K q s) + Atilde (vec2 (q 0) (q 2)) := by
    funext q
    simp only [ex3AFun, EuclideanSpace.coe_proj]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hch := intervalIntegral.smul_integral_comp_mul_left
      (fun η ↦ fderiv ℝ B₃ (vec3 (q 0) η (q 2)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (q 1)
      (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, mul_one] at hch
    exact hch.symm
  rw [hEq]
  exact ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.mul hInt).add hAt_cd

/-- Smoothness of `ex3B` for any smooth 3-variable function $B_3$. -/
theorem ex3B_contMDiff {B₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hB₃ : ContDiff ℝ ∞ B₃) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (ex3B B₃) :=
  (hB₃.comp contDiff_ex3WaveCoord).contMDiff.comp contMDiff_subtype_val

/-- Smoothness of `ex3A` for any smooth 3-variable $B_3$ and smooth 2-variable $\tilde{A}$. -/
theorem ex3A_contMDiff {B₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hB₃ : ContDiff ℝ ∞ B₃)
    {Atilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hAt : ContDiff ℝ ∞ Atilde) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (ex3A B₃ Atilde) := by
  have heq : ex3A B₃ Atilde = fun p : minkowskiOpen ↦ ex3AFun B₃ Atilde (ex3WaveCoord p.1) :=
    funext fun p ↦ by simp [ex3A, ex3AFun, ex3WaveCoord, vec3, vec2]
  rw [heq]
  exact ((contDiff_ex3AFun hB₃ hAt).comp contDiff_ex3WaveCoord).contMDiff.comp
    contMDiff_subtype_val

private theorem rough_funSMulₗ {k : ℕ} (g : C^∞⟮I4, minkowskiOpen; ℝ⟯)
    (φ : SmoothForm I4 minkowskiOpen ℝ k) (x : minkowskiOpen) :
    (SmoothForm.funSMulₗ g φ).1 x = g x • φ.1 x :=
  congrFun (SmoothForm.coe_funSMulₗ g φ) x

/-- The explicit smooth 2-form $F = (-dt + dz) \wedge (A\,dx + B\,dy)$ of Example 3. -/
def ex3FieldForm (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ) (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) :
    SmoothForm I4 minkowskiOpen ℝ 2 :=
  SmoothForm.funSMulₗ ⟨ex3A B₃ Atilde, ex3A_contMDiff hB₃ hAt⟩
      (SmoothForm.wedge (flatForm minkowskiMetric ex3L) (flatForm minkowskiMetric ex3Alpha)) +
    SmoothForm.funSMulₗ ⟨ex3B B₃, ex3B_contMDiff hB₃⟩
      (SmoothForm.wedge (flatForm minkowskiMetric ex3L) (flatForm minkowskiMetric ex3S))

/-- Pointwise coordinate evaluation of `ex3FieldForm` on any pair of tangent vectors. -/
theorem ex3FieldForm_apply (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde)
    (p : minkowskiOpen) (v w : TangentSpace I4 p) :
    (ex3FieldForm B₃ Atilde hB₃ hAt).1 p ![v, w] =
      (-tangentCoordEquiv minkowskiOpen p v 0 + tangentCoordEquiv minkowskiOpen p v 3) *
        (ex3A B₃ Atilde p * tangentCoordEquiv minkowskiOpen p w 1 +
          ex3B B₃ p * tangentCoordEquiv minkowskiOpen p w 2) -
      (-tangentCoordEquiv minkowskiOpen p w 0 + tangentCoordEquiv minkowskiOpen p w 3) *
        (ex3A B₃ Atilde p * tangentCoordEquiv minkowskiOpen p v 1 +
          ex3B B₃ p * tangentCoordEquiv minkowskiOpen p v 2) := by
  dsimp only [ex3FieldForm]
  erw [SmoothForm.add_toRoughForm]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  erw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one, flatForm_apply,
    minkowskiMetric, minkowskiMetricOn_apply, ex3L, ex3Alpha, ex3S, mkCoordVecField_apply,
    coordVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  norm_num; ring

private theorem ex3_d_B_and_A (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) (p : ℝ4) :
    fderiv ℝ (fun q ↦ B₃ (ex3WaveCoord q)) p (EuclideanSpace.single 1 (1 : ℝ)) =
      fderiv ℝ B₃ (ex3WaveCoord p) (EuclideanSpace.single 0 (1 : ℝ)) ∧
    fderiv ℝ (fun q ↦ ex3AFun B₃ Atilde (ex3WaveCoord q)) p (EuclideanSpace.single 2 (1 : ℝ)) =
      fderiv ℝ B₃ (ex3WaveCoord p) (EuclideanSpace.single 0 (1 : ℝ)) := by
  have hBdiff : DifferentiableAt ℝ B₃ (ex3WaveCoord p) := hB₃.differentiable (by simp) _
  have hB₀diff := (hB₃.comp contDiff_ex3WaveCoord).differentiable (by simp) p
  have hA₀diff :=
    ((contDiff_ex3AFun hB₃ hAt).comp contDiff_ex3WaveCoord).differentiable (by simp) p
  have hBx : HasDerivAt (fun τ : ℝ ↦ B₃ (ex3WaveCoord (p + τ • EuclideanSpace.single 1 (1 : ℝ))))
      (fderiv ℝ B₃ (ex3WaveCoord p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    let c₁ : EuclideanSpace ℝ (Fin 3) :=
      p 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (p 3 - p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have hl : HasDerivAt (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 1 (1 : ℝ)))
        ((1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      have heq : (fun τ : ℝ ↦ ex3WaveCoord (p + τ • EuclideanSpace.single 1 (1 : ℝ))) = fun τ : ℝ ↦
          ((p 1 + τ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) + c₁ := by
        funext τ; ext j; fin_cases j <;> simp [c₁, ex3WaveCoord, vec3]
      rw [heq]
      have hd : HasDerivAt (fun τ : ℝ ↦ p 1 + τ) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id (0 : ℝ))
      simpa using (hd.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const c₁
    have hp0 : ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) = ex3WaveCoord p := by
      simp
    have hBdiff' : HasFDerivAt B₃ (fderiv ℝ B₃ (ex3WaveCoord p))
        (ex3WaveCoord (p + (0 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))) := by
      rw [hp0]; exact hBdiff.hasFDerivAt
    exact (hBdiff'.comp_hasDerivAt 0 hl).congr_deriv (by simp)
  have hAy : HasDerivAt
      (fun τ : ℝ ↦ ex3AFun B₃ Atilde (ex3WaveCoord (p + τ • EuclideanSpace.single 2 (1 : ℝ))))
      (fderiv ℝ B₃ (ex3WaveCoord p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    let g_y : ℝ → ℝ := fun η ↦
      fderiv ℝ B₃ (vec3 (p 1) η (p 3 - p 0)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hcont : Continuous g_y := by
      have hB' : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ B₃ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
        (ContDiff.fderiv_right hB₃ (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
          (contDiff_const (c := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      have hl : ContDiff ℝ ∞ (fun η : ℝ ↦ vec3 (p 1) η (p 3 - p 0)) := by
        have heq : (fun η : ℝ ↦ vec3 (p 1) η (p 3 - p 0)) = fun η : ℝ ↦
            p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              η • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              (p 3 - p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
          funext η; ext j; fin_cases j <;> simp [vec3]
        rw [heq]
        exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add contDiff_const
      exact (hB'.comp hl).continuous
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (0 : ℝ) (p 2)) (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt
    have hlin : HasDerivAt (fun τ : ℝ ↦ p 2 + τ) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (p 2)
    have hint' :
        HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, g_y x) (g_y (p 2 + 0)) (p 2 + 0) := by
      simpa only [add_zero] using hint
    have hftc : HasDerivAt (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..p 2 + τ, g_y x) (g_y (p 2)) 0 := by
      simpa only [Function.comp_def, mul_one, add_zero] using hint'.comp (0 : ℝ) hlin
    have heq : (fun τ : ℝ ↦
        ex3AFun B₃ Atilde (ex3WaveCoord (p + τ • EuclideanSpace.single 2 (1 : ℝ)))) =
        fun τ : ℝ ↦ (∫ η in (0 : ℝ)..p 2 + τ, g_y η) + Atilde (vec2 (p 1) (p 3 - p 0)) := by
      funext τ; simp [ex3AFun, ex3WaveCoord, g_y, vec3, vec2]
    rw [heq]
    simpa [g_y, ex3WaveCoord, vec3] using hftc.add_const (Atilde (vec2 (p 1) (p 3 - p 0)))
  exact ⟨(hasDerivAt_coord_add hB₀diff 1).unique hBx, (hasDerivAt_coord_add hA₀diff 2).unique hAy⟩

/-- The explicit 2-form `ex3FieldForm` is closed ($dF = 0$). -/
theorem ex3FieldForm_isClosed (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) :
    (ex3FieldForm B₃ Atilde hB₃ hAt).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro p
  let F := ex3FieldForm B₃ Atilde hB₃ hAt
  let B₀ : ℝ4 → ℝ := fun q ↦ B₃ (ex3WaveCoord q)
  let A₀ : ℝ4 → ℝ := fun q ↦ ex3AFun B₃ Atilde (ex3WaveCoord q)
  have hBd := (hB₃.comp contDiff_ex3WaveCoord).differentiable (by simp) p.1
  have hAd := ((contDiff_ex3AFun hB₃ hAt).comp contDiff_ex3WaveCoord).differentiable (by simp) p.1
  have hF01 : ∀ q, F.1 q ![coordVec minkowskiOpen 0 q, coordVec minkowskiOpen 1 q] =
      (-A₀) q.1 := fun q ↦ by
    rw [ex3FieldForm_apply]; simp [A₀, ex3AFun, ex3WaveCoord, vec3, vec2, ex3A]
  have hF02 : ∀ q, F.1 q ![coordVec minkowskiOpen 0 q, coordVec minkowskiOpen 2 q] =
      (-B₀) q.1 := fun q ↦ by
    rw [ex3FieldForm_apply]; simp [B₀, ex3WaveCoord, ex3B, vec3]
  have hF03 : ∀ q, F.1 q ![coordVec minkowskiOpen 0 q, coordVec minkowskiOpen 3 q] =
      (fun _ : ℝ4 ↦ (0 : ℝ)) q.1 := fun q ↦ by rw [ex3FieldForm_apply]; simp
  have hF12 : ∀ q, F.1 q ![coordVec minkowskiOpen 1 q, coordVec minkowskiOpen 2 q] =
      (fun _ : ℝ4 ↦ (0 : ℝ)) q.1 := fun q ↦ by rw [ex3FieldForm_apply]; simp
  have hF13 : ∀ q, F.1 q ![coordVec minkowskiOpen 1 q, coordVec minkowskiOpen 3 q] =
      (-A₀) q.1 := fun q ↦ by
    rw [ex3FieldForm_apply]; simp [A₀, ex3AFun, ex3WaveCoord, vec3, vec2, ex3A]
  have hF23 : ∀ q, F.1 q ![coordVec minkowskiOpen 2 q, coordVec minkowskiOpen 3 q] =
      (-B₀) q.1 := fun q ↦ by
    rw [ex3FieldForm_apply]; simp [B₀, ex3WaveCoord, ex3B, vec3]
  obtain ⟨hdBx, hdAy⟩ := ex3_d_B_and_A B₃ Atilde hB₃ hAt p.1
  have hdBtz := fderiv_wave3_t_add_z hB₃ p.1
  have hdAtz := fderiv_wave3_t_add_z (contDiff_ex3AFun hB₃ hAt) p.1
  have hzero_d : ∀ i : Fin 4,
      fderiv ℝ (fun _ : ℝ4 ↦ (0 : ℝ)) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦ by
    rw [show (fun _ : ℝ4 ↦ (0 : ℝ)) = Function.const ℝ4 (0 : ℝ) from rfl, fderiv_const]; rfl
  refine mextDeriv_eq_zero_of_coordVec_sorted minkowskiOpen F p ?_ ?_ ?_ ?_
  · rw [mextDeriv_apply_coordVec minkowskiOpen F p 0 1 2 hF12 hF02 hF01
      (differentiableAt_const _) hBd.neg hAd.neg, hzero_d 0]
    simp only [fderiv_neg, neg_apply]
    dsimp only [B₀, A₀] at hdBx hdAy ⊢; linarith
  · rw [mextDeriv_apply_coordVec minkowskiOpen F p 0 1 3 hF13 hF03 hF01
      hAd.neg (differentiableAt_const _) hAd.neg, hzero_d 1]
    simp only [fderiv_neg, neg_apply]
    dsimp only [A₀] at hdAtz ⊢; linarith
  · rw [mextDeriv_apply_coordVec minkowskiOpen F p 0 2 3 hF23 hF03 hF02
      hBd.neg (differentiableAt_const _) hBd.neg, hzero_d 2]
    simp only [fderiv_neg, neg_apply]
    dsimp only [B₀] at hdBtz ⊢; linarith
  · rw [mextDeriv_apply_coordVec minkowskiOpen F p 1 2 3 hF23 hF13 hF12
      hBd.neg hAd.neg (differentiableAt_const _), hzero_d 3]
    simp only [fderiv_neg, neg_apply]
    dsimp only [B₀, A₀] at hdBx hdAy ⊢; linarith

/-- The explicit 2-form `ex3FieldForm` is everywhere algebraically null. -/
theorem ex3FieldForm_isNull (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) (p : minkowskiOpen) :
    IsNullEMFieldAt minkowskiMetric (ex3FieldForm B₃ Atilde hB₃ hAt) p := by
  let W : Cₛ^∞⟮I4; ℝ4, fun q : minkowskiOpen ↦ TangentSpace I4 q⟯ :=
    mkCoordVecField minkowskiOpen
      ![fun _ ↦ 0, fun q ↦ -ex3AFun B₃ Atilde (ex3WaveCoord q),
        fun q ↦ -B₃ (ex3WaveCoord q), fun _ ↦ 0]
      (fun i ↦ by
        fin_cases i
        · exact contDiffOn_const
        · exact ((contDiff_ex3AFun hB₃ hAt).comp contDiff_ex3WaveCoord).neg.contDiffOn
        · exact (hB₃.comp contDiff_ex3WaveCoord).neg.contDiffOn
        · exact contDiffOn_const)
  refine isNullEMFieldAt_of_smul_wedge_flat minkowskiMetric W ex3L
    (ex3FieldForm B₃ Atilde hB₃ hAt) (fun _ ↦ 1) (fun q ↦ ?_)
    ((isNullTetrad_iff _ _ _ _ _).mp ex3_isNullTetrad p).2.2.2.1 ?_
  · ext w; have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw, one_smul, SmoothForm.wedge_apply_one_one, flatForm_apply, flatForm_apply,
      ex3FieldForm_apply]
    simp [minkowskiMetric_def, minkowskiMetricOn_apply, W, ex3L, ex3A, ex3AFun, ex3B,
      ex3WaveCoord, vec3, vec2]; ring
  · rw [minkowskiMetric_def, minkowskiMetricOn_apply]
    simp [W, ex3L]

/-- The Maxwell current vector $j^\sharp$ of `ex3FieldForm` is aligned everywhere with
$l = \partial_t + \partial_z$. -/
theorem ex3FieldForm_current_mem_span (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) (p : minkowskiOpen) :
    emCurrentVec minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin
        (ex3FieldForm B₃ Atilde hB₃ hAt) p ∈
      Submodule.span ℝ {ex3L p} := by
  let F := ex3FieldForm B₃ Atilde hB₃ hAt
  let ψ₁ : minkowskiOpen → ℝ := fun q ↦ -ex3A B₃ Atilde q
  let ψ₂ : minkowskiOpen → ℝ := fun q ↦ -ex3B B₃ q
  let ψ₁_sm : C^∞⟮I4, minkowskiOpen; ℝ⟯ := ⟨ψ₁, (ex3A_contMDiff hB₃ hAt).neg⟩
  let ψ₂_sm : C^∞⟮I4, minkowskiOpen; ℝ⟯ := ⟨ψ₂, (ex3B_contMDiff hB₃).neg⟩
  let F₁ := SmoothForm.funSMulₗ ψ₁_sm
    (SmoothForm.wedge (flatForm minkowskiMetric ex3Alpha) (flatForm minkowskiMetric ex3L))
  let F₂ := SmoothForm.funSMulₗ ψ₂_sm
    (SmoothForm.wedge (flatForm minkowskiMetric ex3S) (flatForm minkowskiMetric ex3L))
  have hF_eq : F = F₁ + F₂ := by
    apply Subtype.ext; funext q; ext w
    have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw]
    change F.1 q ![w 0, w 1] = F₁.1 q ![w 0, w 1] + F₂.1 q ![w 0, w 1]
    dsimp only [F, F₁, F₂]
    rw [ex3FieldForm_apply, rough_funSMulₗ, rough_funSMulₗ]
    simp only [ψ₁_sm, ψ₂_sm, ψ₁, ψ₂, ContinuousAlternatingMap.smul_apply,
      SmoothForm.wedge_apply_one_one, flatForm_apply, minkowskiMetric, minkowskiMetricOn_apply,
      ex3L, ex3Alpha, ex3S, mkCoordVecField_apply, coordVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num; ring
  have hj := emCurrentForm_wedge_flat_tetrad_two minkowskiMetric minkowskiOrientation
    finrank_euclideanSpace_fin ex3_isNullTetrad ex3_isNullGeodesicField ψ₁ ψ₂
    (ex3A_contMDiff hB₃ hAt).neg (ex3B_contMDiff hB₃).neg F₁ F₂ F
    (fun q ↦ rough_funSMulₗ _ _ q) (fun q ↦ rough_funSMulₗ _ _ q) hF_eq p
  have hl_wave : ∀ {F₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₃ : ContDiff ℝ ∞ F₃)
      {ψ : minkowskiOpen → ℝ} (hψ : ∀ q, ψ q = -F₃ (ex3WaveCoord q.1)),
      mvfderiv I4 ψ p (ex3L p) = 0 := by
    intro F₃ hF₃ ψ hψ
    have hG0 := (hF₃.comp contDiff_ex3WaveCoord).differentiable (by simp) p.1
    have hGd : DifferentiableAt ℝ (fun x ↦ -F₃ (ex3WaveCoord x)) p.1 := hG0.neg
    rw [mvfderiv_coord_eq_sum_partial minkowskiOpen hψ hGd (fun i ↦ hasDerivAt_coord_add hGd i)
      (ex3L p), ex3L_coord]
    simp only [Fin.sum_univ_four, vec4]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    have htz := fderiv_wave3_t_add_z hF₃ p.1
    linarith
  have hl_ψ1 := hl_wave (F₃ := ex3AFun B₃ Atilde) (ψ := ψ₁) (contDiff_ex3AFun hB₃ hAt)
    (fun q ↦ by simp [ψ₁, ex3A, ex3AFun, ex3WaveCoord, vec3, vec2])
  have hl_ψ2 := hl_wave (F₃ := B₃) (ψ := ψ₂) hB₃
    (fun q ↦ by simp [ψ₂, ex3B, ex3WaveCoord, vec3])
  have hcl : ∀ (X Y Z : Cₛ^∞⟮I4; ℝ4, fun q : minkowskiOpen ↦ TangentSpace I4 q⟯)
      {c₁ c₂ : ℝ4}, (∀ q, tangentCoordEquiv minkowskiOpen q (X q) = c₁) →
      (∀ q, tangentCoordEquiv minkowskiOpen q (Y q) = c₂) →
      minkowskiMetric p (minkowskiMetric.leviCivitaConnection Y p (X p)) (Z p) = 0 :=
    fun X Y Z _ _ hX hY ↦ g_leviCivita_minkowski_const_right minkowskiOpen X Y Z hX hY
      (fun _ ↦ differentiableAt_const _)
  have hjl : minkowskiMetric p
      (emCurrentVec minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin F p)
      (ex3L p) = 0 := by rw [g_emCurrentVec_eq, hj.1]
  have hjα : minkowskiMetric p
      (emCurrentVec minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin F p)
      (ex3Alpha p) = 0 := by
    rw [g_emCurrentVec_eq, hj.2.1, hl_ψ1,
      hcl ex3S ex3L ex3S ex3S_coord ex3L_coord, hcl ex3L ex3Alpha ex3S ex3L_coord ex3Alpha_coord,
      hcl ex3S ex3L ex3Alpha ex3S_coord ex3L_coord]; ring
  have hjs : minkowskiMetric p
      (emCurrentVec minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin F p)
      (ex3S p) = 0 := by
    rw [g_emCurrentVec_eq, hj.2.2, hl_ψ2,
      hcl ex3Alpha ex3L ex3Alpha ex3Alpha_coord ex3L_coord,
      hcl ex3L ex3S ex3Alpha ex3L_coord ex3S_coord,
      hcl ex3Alpha ex3L ex3S ex3Alpha_coord ex3L_coord]; ring
  have hexp := tetrad_expand minkowskiMetric finrank_euclideanSpace_fin ex3_isNullTetrad p
    (emCurrentVec minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin F p)
  simp only [hjs, hjα, hjl, zero_smul, add_zero, sub_zero, zero_sub, ← neg_smul] at hexp
  rw [hexp]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The explicit 2-form `ex3FieldForm` is force-free on Minkowski spacetime. -/
theorem ex3FieldForm_isForceFree (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde) :
    IsForceFreeEMField minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin
      (ex3FieldForm B₃ Atilde hB₃ hAt) := by
  rw [isForceFreeEMField_iff]; intro p; rw [isForceFreeEMFieldAt_iff]; intro v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (ex3FieldForm_current_mem_span B₃ Atilde hB₃ hAt p)
  rw [← hc, ex3FieldForm_apply]; simp [ex3L_coord, vec4]

/-- Whenever the Example 3 wave amplitude $A$ or $B$ does not simultaneously vanish (e.g. $B_3 = 0$
and $\tilde{A} \ne 0$), `ex3FieldForm` is a concrete `IsNullForceFreeSolution`. -/
theorem ex3FieldForm_isNullForceFreeSolution_of_ne_zero (B₃ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Atilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB₃ : ContDiff ℝ ∞ B₃) (hAt : ContDiff ℝ ∞ Atilde)
    (hne : ∀ p : minkowskiOpen, ex3A B₃ Atilde p ≠ 0 ∨ ex3B B₃ p ≠ 0) :
    IsNullForceFreeSolution minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin
      (ex3FieldForm B₃ Atilde hB₃ hAt) := by
  refine (isNullForceFreeSolution_iff _ _ _ _).mpr
    ⟨ex3FieldForm_isClosed B₃ Atilde hB₃ hAt,
     ex3FieldForm_isNull B₃ Atilde hB₃ hAt,
     ex3FieldForm_isForceFree B₃ Atilde hB₃ hAt, fun p ↦ ?_⟩
  let F := ex3FieldForm B₃ Atilde hB₃ hAt
  let a := ex3A B₃ Atilde p
  let b := ex3B B₃ p
  let U : TangentSpace I4 p := (tangentCoordEquiv minkowskiOpen p).symm (vec4 0 a b 0)
  let V : TangentSpace I4 p := (tangentCoordEquiv minkowskiOpen p).symm (vec4 0 (-b) a 0)
  have hL0 : tangentCoordEquiv minkowskiOpen p (ex3L p) 0 = 1 := by simp [ex3L_coord, vec4]
  have hL1 : tangentCoordEquiv minkowskiOpen p (ex3L p) 1 = 0 := by simp [ex3L_coord, vec4]
  have hL2 : tangentCoordEquiv minkowskiOpen p (ex3L p) 2 = 0 := by simp [ex3L_coord, vec4]
  have hL3 : tangentCoordEquiv minkowskiOpen p (ex3L p) 3 = 1 := by simp [ex3L_coord, vec4]
  have hU_coord : tangentCoordEquiv minkowskiOpen p U = vec4 0 a b 0 :=
    (tangentCoordEquiv minkowskiOpen p).apply_symm_apply _
  have hU0 : tangentCoordEquiv minkowskiOpen p U 0 = 0 := by rw [hU_coord]; rfl
  have hU1 : tangentCoordEquiv minkowskiOpen p U 1 = a := by rw [hU_coord]; rfl
  have hU2 : tangentCoordEquiv minkowskiOpen p U 2 = b := by rw [hU_coord]; rfl
  have hU3 : tangentCoordEquiv minkowskiOpen p U 3 = 0 := by rw [hU_coord]; rfl
  have hV_coord : tangentCoordEquiv minkowskiOpen p V = vec4 0 (-b) a 0 :=
    (tangentCoordEquiv minkowskiOpen p).apply_symm_apply _
  have hV0 : tangentCoordEquiv minkowskiOpen p V 0 = 0 := by rw [hV_coord]; rfl
  have hV1 : tangentCoordEquiv minkowskiOpen p V 1 = -b := by rw [hV_coord]; rfl
  have hV2 : tangentCoordEquiv minkowskiOpen p V 2 = a := by rw [hV_coord]; rfl
  have hV3 : tangentCoordEquiv minkowskiOpen p V 3 = 0 := by rw [hV_coord]; rfl
  have hL : ∀ w, F.1 p ![ex3L p, w] = 0 := fun w ↦ by
    rw [ex3FieldForm_apply, hL0, hL1, hL2, hL3]; ring
  have hV : ∀ w, F.1 p ![V, w] = 0 := fun w ↦ by
    rw [ex3FieldForm_apply, hV0, hV1, hV2, hV3]; dsimp only [a, b]; ring
  have hker : LinearMap.ker (F.bilinFormAt p) = Submodule.span ℝ {ex3L p, V} := by
    ext w
    rw [← fieldKernelSubmodule_def, mem_fieldKernelSubmodule_iff]
    constructor
    · intro hw
      have h0 : F.1 p ![w, coordVec minkowskiOpen 0 p] = 0 := hw (coordVec minkowskiOpen 0 p)
      have hU : F.1 p ![w, U] = 0 := hw U
      rw [ex3FieldForm_apply, coordVec_apply, coordVec_apply, coordVec_apply, coordVec_apply] at h0
      rw [ex3FieldForm_apply, hU0, hU1, hU2, hU3] at hU
      have h0' : tangentCoordEquiv minkowskiOpen p w 1 * a +
          tangentCoordEquiv minkowskiOpen p w 2 * b = 0 := by
        change (-tangentCoordEquiv minkowskiOpen p w 0 +
          tangentCoordEquiv minkowskiOpen p w 3) * (a * 0 + b * 0) -
          (-1 + 0) * (a * tangentCoordEquiv minkowskiOpen p w 1 +
            b * tangentCoordEquiv minkowskiOpen p w 2) = 0 at h0
        linarith
      have hnab : a ^ 2 + b ^ 2 ≠ 0 := by rcases hne p with ha | hb <;> positivity
      have hwtz : tangentCoordEquiv minkowskiOpen p w 0 =
          tangentCoordEquiv minkowskiOpen p w 3 := by
        have hmul : (-tangentCoordEquiv minkowskiOpen p w 0 +
            tangentCoordEquiv minkowskiOpen p w 3) * (a ^ 2 + b ^ 2) = 0 := by
          change (-tangentCoordEquiv minkowskiOpen p w 0 +
            tangentCoordEquiv minkowskiOpen p w 3) * (a * a + b * b) -
            (-0 + 0) * (a * tangentCoordEquiv minkowskiOpen p w 1 +
              b * tangentCoordEquiv minkowskiOpen p w 2) = 0 at hU
          linear_combination hU
        linarith [(mul_eq_zero.mp hmul).resolve_right hnab]
      let c₂ : ℝ := (-b * tangentCoordEquiv minkowskiOpen p w 1 +
          a * tangentCoordEquiv minkowskiOpen p w 2) / (a ^ 2 + b ^ 2)
      refine Submodule.mem_span_pair.mpr ⟨tangentCoordEquiv minkowskiOpen p w 0, c₂, ?_⟩
      apply (tangentCoordEquiv minkowskiOpen p).injective; ext j; fin_cases j
      · change tangentCoordEquiv minkowskiOpen p (tangentCoordEquiv minkowskiOpen p w 0 •
            ex3L p + c₂ • V) 0 = tangentCoordEquiv minkowskiOpen p w 0
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL0, hV0]
        ring
      · change tangentCoordEquiv minkowskiOpen p (tangentCoordEquiv minkowskiOpen p w 0 •
            ex3L p + c₂ • V) 1 = tangentCoordEquiv minkowskiOpen p w 1
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL1, hV1]
        dsimp only [c₂]; field_simp [hnab]; linear_combination -a * h0'
      · change tangentCoordEquiv minkowskiOpen p (tangentCoordEquiv minkowskiOpen p w 0 •
            ex3L p + c₂ • V) 2 = tangentCoordEquiv minkowskiOpen p w 2
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL2, hV2]
        dsimp only [c₂]; field_simp [hnab]; linear_combination -b * h0'
      · change tangentCoordEquiv minkowskiOpen p (tangentCoordEquiv minkowskiOpen p w 0 •
            ex3L p + c₂ • V) 3 = tangentCoordEquiv minkowskiOpen p w 3
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL3, hV3,
          hwtz]
        ring
    · intro hw u
      obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
      have hbil : F.1 p ![c₁ • ex3L p + c₂ • V, u] =
          c₁ * F.1 p ![ex3L p, u] + c₂ * F.1 p ![V, u] := by
        have hb := F.bilinFormAt_apply p (c₁ • ex3L p + c₂ • V) u
        rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hb
        simpa [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using hb.symm
      rw [hbil, hL u, hV u, mul_zero, mul_zero, add_zero]
  have hli : LinearIndependent ℝ ![ex3L p, V] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc0 := congrArg (fun v ↦ tangentCoordEquiv minkowskiOpen p v 0) hc
    have hc1 := congrArg (fun v ↦ tangentCoordEquiv minkowskiOpen p v 1) hc
    have hc2 := congrArg (fun v ↦ tangentCoordEquiv minkowskiOpen p v 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hL0, hL1, hL2,
      hV0, hV1, hV2] at hc0 hc1 hc2
    have hnab : a ^ 2 + b ^ 2 ≠ 0 := by rcases hne p with ha | hb <;> positivity
    have hc0' : c 0 = 0 := by linarith
    have hc1' : c 1 * (a ^ 2 + b ^ 2) = 0 := by linear_combination (-b) * hc1 + a * hc2
    exact Fin.forall_fin_two.mpr ⟨hc0', (mul_eq_zero.mp hc1').resolve_right hnab⟩
  have hr : Set.range ![ex3L p, V] = {ex3L p, V} := by
    ext w; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change Module.finrank ℝ (LinearMap.ker (F.bilinFormAt p)) = 2
  rw [hker, ← hr, finrank_span_eq_card hli, Fintype.card_fin]

/-- Concrete unit plane-wave `IsNullForceFreeSolution` instance of Example 3 with $B_3 = 0$ and
$\tilde{A} \equiv 1$ ($F = (-dt + dz) \wedge dx$). -/
theorem ex3FieldForm_isNullForceFreeSolution :
    IsNullForceFreeSolution minkowskiMetric minkowskiOrientation finrank_euclideanSpace_fin
      (ex3FieldForm (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const) :=
  ex3FieldForm_isNullForceFreeSolution_of_ne_zero _ _ contDiff_const contDiff_const fun p ↦
    Or.inl (by simp [ex3A])

end Example3

end Papers.arxiv_2603_14046
end
