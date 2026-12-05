module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Momentum-Space Kinematics on $\lambda$-Minkowski Space

This module formalizes the four-dimensional Minkowski momentum-space kinematics, twisted
momentum addition, Feynman propagator, cylindrical momentum coordinates, braided phase factors,
and axial four-point conservation laws for $\phi^3$-theory on $\lambda$-Minkowski space
(`arXiv:2604.28114v1`), using standard Lean axioms.

## Main declarations

* `Minkowski4`, `minkMetricOp`, `minkInner`, `minkInnerBL`, `minkSq`: four-dimensional Minkowski
  spacetime/momentum carrier `EuclideanSpace ℝ (Fin 4)` (`0 ↦ t/E`, `1 ↦ x/k_x`, `2 ↦ y/k_y`,
  `3 ↦ z/k_z`), metric reflection operator, bilinear inner product, and norm squared.
* `feynmanProp`: momentum-space Feynman propagator `(k^2 - m^2 - i ε)⁻¹` with `0 < ε`.
* `lambdaRotMatrix`, `lambdaRot`, `starAdd`, `starAdd_list`: angular twist rotation $\Lambda(p_z)$
  and the associative noncommutative star-addition $k +_\star p$ on `Minkowski4`, together with
  cyclicity of deformed momentum conservation, list-reversal negation, and a noncommutativity
  witness for `minkSq (starAdd lam (-p₁) (-p₂))`.
* `CylMomentum`, `CylMomentum.toCart`, `CylMomentum.minkSq`, `CylMomentum.negFlip`,
  `cylFeynmanProp`, `twistPhase`, `braidPhase3`: cylindrical momentum carrier and braided phases.
* `axialMomentum`, `axialRotNeg`, `transverseDet`, `starAdd_four_neg_axial_eq_zero_iff`,
  `axialRot_transverse_norm_sq`, `axialRot_determinant_and_orientation`: axial four-point
  kinematics and opposite transverse orientations of the two channel permutations.
-/

public section

noncomputable section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2604_28114

/-! ### 1. Minkowski inner product, metric reflection, and Feynman propagator -/

/-- Four-dimensional Minkowski spacetime / momentum space `(t/E, x/k_x, y/k_y, z/k_z)`. -/
abbrev Minkowski4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Spatial-reflection linear isometry `(v₀, v₁, v₂, v₃) ↦ (v₀, -v₁, -v₂, -v₃)` converting
the Euclidean inner product on `Minkowski4` into the `(+, -, -, -)` Minkowski inner product. -/
def minkMetricOp : Minkowski4 ≃ₗᵢ[ℝ] Minkowski4 where
  toFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2, -v 3]
  invFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2, -v 3]
  map_add' u v := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change (v 0) ^ 2 + (-v 1) ^ 2 + (-v 2) ^ 2 + (-v 3) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
    ring

/-- Unfolding identity for `minkMetricOp`. -/
theorem minkMetricOp_def (v : Minkowski4) :
    minkMetricOp v = WithLp.toLp 2 ![v 0, -v 1, -v 2, -v 3] := by rfl

@[simp, grind =] theorem minkMetricOp_apply_zero (v : Minkowski4) :
    minkMetricOp v 0 = v 0 := by rfl

@[simp, grind =] theorem minkMetricOp_apply_one (v : Minkowski4) :
    minkMetricOp v 1 = -v 1 := by rfl

@[simp, grind =] theorem minkMetricOp_apply_two (v : Minkowski4) :
    minkMetricOp v 2 = -v 2 := by rfl

@[simp, grind =] theorem minkMetricOp_apply_three (v : Minkowski4) :
    minkMetricOp v 3 = -v 3 := by rfl

@[simp] theorem minkMetricOp_symm : minkMetricOp.symm = minkMetricOp := by rfl

@[simp] theorem minkMetricOp_self (v : Minkowski4) : minkMetricOp (minkMetricOp v) = v := by
  ext i; fin_cases i <;> simp

theorem norm_minkMetricOp (v : Minkowski4) : ‖minkMetricOp v‖ = ‖v‖ :=
  minkMetricOp.norm_map v

/-- The metric reflection `minkMetricOp` has temperate growth. -/
theorem hasTemperateGrowth_minkMetricOp : Function.HasTemperateGrowth minkMetricOp :=
  minkMetricOp.toContinuousLinearEquiv.hasTemperateGrowth

/-- Minkowski bilinear inner product `k₀ x₀ - k₁ x₁ - k₂ x₂ - k₃ x₃` of signature `(+, -, -, -)`. -/
def minkInner (k x : Minkowski4) : ℝ :=
  k 0 * x 0 - k 1 * x 1 - k 2 * x 2 - k 3 * x 3

/-- Unfolding identity for `minkInner`. -/
theorem minkInner_def (k x : Minkowski4) :
    minkInner k x = k 0 * x 0 - k 1 * x 1 - k 2 * x 2 - k 3 * x 3 := by rfl

/-- Bridge between `minkInner` and the Euclidean inner product via `minkMetricOp`. -/
theorem minkInner_eq_inner_minkMetricOp (k x : Minkowski4) :
    minkInner k x = ⟪k, minkMetricOp x⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, minkMetricOp_apply_zero, minkMetricOp_apply_one,
    minkMetricOp_apply_two, minkMetricOp_apply_three, minkInner_def]
  ring

/-- Symmetry of the Minkowski inner product. -/
theorem minkInner_symm (k x : Minkowski4) : minkInner k x = minkInner x k := by
  simp only [minkInner_def]; ring

theorem minkInner_add_left (k₁ k₂ x : Minkowski4) :
    minkInner (k₁ + k₂) x = minkInner k₁ x + minkInner k₂ x := by
  simp only [minkInner_def, PiLp.add_apply]; ring

theorem minkInner_add_right (k x₁ x₂ : Minkowski4) :
    minkInner k (x₁ + x₂) = minkInner k x₁ + minkInner k x₂ := by
  simp only [minkInner_def, PiLp.add_apply]; ring

theorem minkInner_smul_left (c : ℝ) (k x : Minkowski4) :
    minkInner (c • k) x = c * minkInner k x := by
  simp only [minkInner_def, PiLp.smul_apply, smul_eq_mul]; ring

theorem minkInner_smul_right (c : ℝ) (k x : Minkowski4) :
    minkInner k (c • x) = c * minkInner k x := by
  simp only [minkInner_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem minkInner_neg_left (k x : Minkowski4) : minkInner (-k) x = -minkInner k x := by
  simp only [minkInner_def, PiLp.neg_apply]; ring

@[simp] theorem minkInner_neg_right (k x : Minkowski4) : minkInner k (-x) = -minkInner k x := by
  simp only [minkInner_def, PiLp.neg_apply]; ring

@[simp] theorem minkInner_zero_left (x : Minkowski4) : minkInner 0 x = 0 := by
  simp only [minkInner_def, PiLp.zero_apply]; ring

@[simp] theorem minkInner_zero_right (k : Minkowski4) : minkInner k 0 = 0 := by
  simp only [minkInner_def, PiLp.zero_apply]; ring

/-- Minkowski inner product packaged as a continuous bilinear map on `Minkowski4`. -/
def minkInnerBL : Minkowski4 →L[ℝ] Minkowski4 →L[ℝ] ℝ :=
  ((innerSL ℝ).flip.comp (minkMetricOp : Minkowski4 →L[ℝ] Minkowski4)).flip

@[simp] theorem minkInnerBL_apply (k x : Minkowski4) : minkInnerBL k x = minkInner k x := by
  change ⟪k, minkMetricOp x⟫_ℝ = minkInner k x
  exact (minkInner_eq_inner_minkMetricOp k x).symm

/-- Continuity of `minkInner` as a function on `Minkowski4 × Minkowski4`. -/
theorem continuous_minkInner :
    Continuous (fun p : Minkowski4 × Minkowski4 ↦ minkInner p.1 p.2) := by
  have h : (fun p : Minkowski4 × Minkowski4 ↦ minkInner p.1 p.2) =
      Function.uncurry fun x y ↦ minkInnerBL x y := by
    ext ⟨x, y⟩
    exact (minkInnerBL_apply x y).symm
  rw [h]
  exact minkInnerBL.continuous₂

/-- For fixed `x`, `k ↦ minkInner k x` has temperate growth. -/
theorem hasTemperateGrowth_minkInner_left (x : Minkowski4) :
    Function.HasTemperateGrowth (fun k ↦ minkInner k x) := by
  simpa only [minkInner_eq_inner_minkMetricOp] using Function.hasTemperateGrowth_inner_left _

/-- For fixed `k`, `x ↦ minkInner k x` has temperate growth. -/
theorem hasTemperateGrowth_minkInner_right (k : Minkowski4) :
    Function.HasTemperateGrowth (fun x ↦ minkInner k x) := by
  have h : (fun x ↦ minkInner k x) = (fun x ↦ ⟪k, x⟫_ℝ) ∘ minkMetricOp := by
    ext x; exact minkInner_eq_inner_minkMetricOp k x
  rw [h]
  convert (Function.hasTemperateGrowth_inner_right k).comp hasTemperateGrowth_minkMetricOp

/-- Minkowski norm squared `k₀² - k₁² - k₂² - k₃²`. -/
def minkSq (k : Minkowski4) : ℝ := minkInner k k

/-- Unfolding identity for `minkSq`. -/
theorem minkSq_def (k : Minkowski4) :
    minkSq k = k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2 := by
  change minkInner k k = _
  simp only [minkInner_def]; ring

theorem minkSq_eq_minkInner (k : Minkowski4) : minkSq k = minkInner k k := by rfl

@[simp] theorem minkSq_neg (k : Minkowski4) : minkSq (-k) = minkSq k := by
  simp only [minkSq_def, PiLp.neg_apply, neg_sq]

@[simp] theorem minkSq_zero : minkSq 0 = 0 := by
  simp only [minkSq_def, PiLp.zero_apply]; ring

theorem minkSq_smul (c : ℝ) (k : Minkowski4) : minkSq (c • k) = c ^ 2 * minkSq k := by
  simp only [minkSq_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Continuity of `minkSq`. -/
theorem continuous_minkSq : Continuous minkSq :=
  continuous_minkInner.comp (continuous_id.prodMk continuous_id)

/-- The Minkowski norm squared has temperate growth. -/
theorem hasTemperateGrowth_minkSq : Function.HasTemperateGrowth minkSq := by
  have h : minkSq = fun x ↦ minkInnerBL x x := by
    ext x; exact (minkInnerBL_apply x x).symm
  rw [h]
  exact minkInnerBL.bilinear_hasTemperateGrowth .id' .id'

/-- Momentum-space Feynman propagator `(k² - m² - i ε)⁻¹` with `0 < ε`. -/
def feynmanProp (m eps : ℝ) (_heps : 0 < eps) (k : Minkowski4) : ℂ :=
  ((minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ))⁻¹

/-- Unfolding identity for `feynmanProp`. -/
theorem feynmanProp_def (m eps : ℝ) (heps : 0 < eps) (k : Minkowski4) :
    feynmanProp m eps heps k = ((minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ))⁻¹ := by
  rfl

/-- The denominator `k² - m² - i ε` of the Feynman propagator never vanishes when `0 < ε`. -/
theorem feynmanProp_denom_ne_zero (m eps : ℝ) (heps : 0 < eps) (k : Minkowski4) :
    (minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_self, zero_sub, Complex.zero_im,
    ← Complex.ofReal_pow] at him
  linarith

@[simp] theorem feynmanProp_neg (m eps : ℝ) (heps : 0 < eps) (k : Minkowski4) :
    feynmanProp m eps heps (-k) = feynmanProp m eps heps k := by
  simp only [feynmanProp_def, minkSq_neg]

/-- Continuity of the Feynman propagator for `0 < ε`. -/
theorem continuous_feynmanProp (m eps : ℝ) (heps : 0 < eps) :
    Continuous (feynmanProp m eps heps) := by
  refine Continuous.inv₀ ?_ (feynmanProp_denom_ne_zero m eps heps)
  exact ((Complex.continuous_ofReal.comp continuous_minkSq).sub continuous_const).sub
    continuous_const

/-! ### 2. Twist rotation matrix $\Lambda(p_z)$ and deformed addition $+_\star$ -/

/-- Twist rotation matrix $\Lambda(p_z)$ acting by rotation through angle $\lambda p_z / 2$ in the
$(k_x, k_y)$-plane while fixing $(E, k_z)$. -/
def lambdaRotMatrix (lam pz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, Real.cos (lam / 2 * pz), Real.sin (lam / 2 * pz), 0],
    ![0, -Real.sin (lam / 2 * pz), Real.cos (lam / 2 * pz), 0],
    ![0, 0, 0, 1]]

/-- Unfolding identity for `lambdaRotMatrix`. -/
theorem lambdaRotMatrix_def (lam pz : ℝ) :
    lambdaRotMatrix lam pz =
      ![![1, 0, 0, 0],
        ![0, Real.cos (lam / 2 * pz), Real.sin (lam / 2 * pz), 0],
        ![0, -Real.sin (lam / 2 * pz), Real.cos (lam / 2 * pz), 0],
        ![0, 0, 0, 1]] := by rfl

/-- Twist rotation $\Lambda(p_z)$ packaged as a linear isometry equivalence on `Minkowski4`. -/
def lambdaRot (lam pz : ℝ) : Minkowski4 ≃ₗᵢ[ℝ] Minkowski4 where
  toFun v := WithLp.toLp 2
    ![v 0,
      Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2,
      -Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2,
      v 3]
  invFun v := WithLp.toLp 2
    ![v 0,
      Real.cos (lam / 2 * (-pz)) * v 1 + Real.sin (lam / 2 * (-pz)) * v 2,
      -Real.sin (lam / 2 * (-pz)) * v 1 + Real.cos (lam / 2 * (-pz)) * v 2,
      v 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.isValue, neg_mul, Matrix.cons_val_zero, mul_neg, Real.cos_neg,
        Matrix.cons_val_one, Real.sin_neg, Matrix.cons_val, neg_neg, Fin.mk_one]
      calc Real.cos (lam / 2 * pz) *
            (Real.cos (lam / 2 * pz) * v.ofLp 1 + Real.sin (lam / 2 * pz) * v.ofLp 2) -
            Real.sin (lam / 2 * pz) *
              (-(Real.sin (lam / 2 * pz) * v.ofLp 1) + Real.cos (lam / 2 * pz) * v.ofLp 2)
          = (Real.cos (lam / 2 * pz) ^ 2 + Real.sin (lam / 2 * pz) ^ 2) * v.ofLp 1 := by ring
        _ = v.ofLp 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Fin.isValue, neg_mul, Matrix.cons_val_zero, mul_neg, Real.cos_neg,
        Matrix.cons_val_one, Real.sin_neg, Matrix.cons_val, neg_neg, Fin.reduceFinMk]
      calc Real.sin (lam / 2 * pz) *
            (Real.cos (lam / 2 * pz) * v.ofLp 1 + Real.sin (lam / 2 * pz) * v.ofLp 2) +
            Real.cos (lam / 2 * pz) *
              (-(Real.sin (lam / 2 * pz) * v.ofLp 1) + Real.cos (lam / 2 * pz) * v.ofLp 2)
          = (Real.cos (lam / 2 * pz) ^ 2 + Real.sin (lam / 2 * pz) ^ 2) * v.ofLp 2 := by ring
        _ = v.ofLp 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp
  right_inv v := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.isValue, mul_neg, Real.cos_neg, Real.sin_neg, neg_mul, neg_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one]
      calc Real.cos (lam / 2 * pz) *
            (Real.cos (lam / 2 * pz) * v.ofLp 1 - Real.sin (lam / 2 * pz) * v.ofLp 2) +
            Real.sin (lam / 2 * pz) *
              (Real.sin (lam / 2 * pz) * v.ofLp 1 + Real.cos (lam / 2 * pz) * v.ofLp 2)
          = (Real.cos (lam / 2 * pz) ^ 2 + Real.sin (lam / 2 * pz) ^ 2) * v.ofLp 1 := by ring
        _ = v.ofLp 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Fin.isValue, mul_neg, Real.cos_neg, Real.sin_neg, neg_mul, neg_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
      calc -(Real.sin (lam / 2 * pz) *
            (Real.cos (lam / 2 * pz) * v.ofLp 1 - Real.sin (lam / 2 * pz) * v.ofLp 2)) +
            Real.cos (lam / 2 * pz) *
              (Real.sin (lam / 2 * pz) * v.ofLp 1 + Real.cos (lam / 2 * pz) * v.ofLp 2)
          = (Real.cos (lam / 2 * pz) ^ 2 + Real.sin (lam / 2 * pz) ^ 2) * v.ofLp 2 := by ring
        _ = v.ofLp 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change (v 0) ^ 2 + (Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2) ^ 2 +
        (-Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2) ^ 2 + (v 3) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
    nlinarith [Real.sin_sq_add_cos_sq (lam / 2 * pz)]

/-- Unfolding identity for `lambdaRot`. -/
theorem lambdaRot_def (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v = WithLp.toLp 2
      ![v 0,
        Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2,
        -Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2,
        v 3] := by rfl

@[simp, grind =] theorem lambdaRot_apply_zero (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v 0 = v 0 := by rfl

@[simp, grind =] theorem lambdaRot_apply_one (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v 1 =
      Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2 := by rfl

@[simp, grind =] theorem lambdaRot_apply_two (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v 2 =
      -Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2 := by rfl

@[simp, grind =] theorem lambdaRot_apply_three (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v 3 = v 3 := by rfl

/-- Bridge between `lambdaRot` and multiplication by `lambdaRotMatrix`. -/
theorem lambdaRot_eq_toLp_mulVec (lam pz : ℝ) (v : Minkowski4) :
    lambdaRot lam pz v = WithLp.toLp 2 (Matrix.mulVec (lambdaRotMatrix lam pz) v.ofLp) := by
  ext i
  fin_cases i <;>
    simp [lambdaRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp] theorem lambdaRot_zero (lam : ℝ) :
    lambdaRot lam 0 = LinearIsometryEquiv.refl ℝ Minkowski4 := by
  ext v i; fin_cases i <;> simp

@[simp] theorem lambdaRot_zero_param (pz : ℝ) :
    lambdaRot 0 pz = LinearIsometryEquiv.refl ℝ Minkowski4 := by
  ext v i; fin_cases i <;> simp

/-- Composition law `Λ(a + b) = Λ(a) ∘ Λ(b)` (in `trans` order, `Λ(a)` commutes with `Λ(b)`). -/
theorem lambdaRot_add (lam a b : ℝ) :
    lambdaRot lam (a + b) = (lambdaRot lam a).trans (lambdaRot lam b) := by
  ext v i
  fin_cases i
  · simp
  · simp [mul_add, Real.cos_add, Real.sin_add]; ring
  · simp [mul_add, Real.cos_add, Real.sin_add]; ring
  · simp

@[simp] theorem lambdaRot_apply_lambdaRot (lam a b : ℝ) (v : Minkowski4) :
    lambdaRot lam a (lambdaRot lam b v) = lambdaRot lam (a + b) v := by
  have h := congrArg (fun e : Minkowski4 ≃ₗᵢ[ℝ] Minkowski4 ↦ e v) (lambdaRot_add lam b a)
  simpa only [LinearIsometryEquiv.trans_apply, add_comm] using h.symm

@[simp] theorem lambdaRot_symm (lam pz : ℝ) :
    (lambdaRot lam pz).symm = lambdaRot lam (-pz) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [LinearIsometryEquiv.symm_apply_eq, lambdaRot_apply_lambdaRot, add_neg_cancel, lambdaRot_zero]
  rfl

theorem norm_lambdaRot (lam pz : ℝ) (v : Minkowski4) :
    ‖lambdaRot lam pz v‖ = ‖v‖ :=
  (lambdaRot lam pz).norm_map v

/-- The twist rotation `lambdaRot` preserves the Minkowski inner product. -/
@[simp] theorem minkInner_lambdaRot (lam pz : ℝ) (u v : Minkowski4) :
    minkInner (lambdaRot lam pz u) (lambdaRot lam pz v) = minkInner u v := by
  simp only [minkInner_def, lambdaRot_apply_zero, lambdaRot_apply_one, lambdaRot_apply_two,
    lambdaRot_apply_three]
  have h1 : (Real.cos (lam / 2 * pz) * u 1 + Real.sin (lam / 2 * pz) * u 2) *
        (Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2) +
      (-Real.sin (lam / 2 * pz) * u 1 + Real.cos (lam / 2 * pz) * u 2) *
        (-Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2) =
      (Real.cos (lam / 2 * pz) ^ 2 + Real.sin (lam / 2 * pz) ^ 2) * (u 1 * v 1 + u 2 * v 2) := by
    ring
  rw [show u 0 * v 0 -
      (Real.cos (lam / 2 * pz) * u 1 + Real.sin (lam / 2 * pz) * u 2) *
        (Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2) -
      (-Real.sin (lam / 2 * pz) * u 1 + Real.cos (lam / 2 * pz) * u 2) *
        (-Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2) -
      u 3 * v 3 =
      u 0 * v 0 -
        ((Real.cos (lam / 2 * pz) * u 1 + Real.sin (lam / 2 * pz) * u 2) *
          (Real.cos (lam / 2 * pz) * v 1 + Real.sin (lam / 2 * pz) * v 2) +
        (-Real.sin (lam / 2 * pz) * u 1 + Real.cos (lam / 2 * pz) * u 2) *
          (-Real.sin (lam / 2 * pz) * v 1 + Real.cos (lam / 2 * pz) * v 2)) -
        u 3 * v 3 by ring,
    h1, Real.cos_sq_add_sin_sq]
  ring

@[simp] theorem minkSq_lambdaRot (lam pz : ℝ) (v : Minkowski4) :
    minkSq (lambdaRot lam pz v) = minkSq v :=
  minkInner_lambdaRot lam pz v v

/-- Noncommutative star-addition `k +_⋆ p = Λ(p_z) k + Λ(-k_z) p` on `Minkowski4`. -/
def starAdd (lam : ℝ) (k p : Minkowski4) : Minkowski4 :=
  lambdaRot lam (p 3) k + lambdaRot lam (-k 3) p

/-- Unfolding identity for `starAdd`. -/
theorem starAdd_def (lam : ℝ) (k p : Minkowski4) :
    starAdd lam k p = lambdaRot lam (p 3) k + lambdaRot lam (-k 3) p := by rfl

@[simp, grind =] theorem starAdd_apply_zero (lam : ℝ) (k p : Minkowski4) :
    starAdd lam k p 0 = k 0 + p 0 := by rfl

@[simp, grind =] theorem starAdd_apply_three (lam : ℝ) (k p : Minkowski4) :
    starAdd lam k p 3 = k 3 + p 3 := by rfl

/-- Explicit three-momentum star-sum formula
`Λ(p_z + q_z) k + Λ(-k_z + q_z) p + Λ(-k_z - p_z) q`. -/
theorem starAdd_three_eq (lam : ℝ) (k p q : Minkowski4) :
    starAdd lam (starAdd lam k p) q =
      lambdaRot lam (p 3 + q 3) k + lambdaRot lam (-k 3 + q 3) p +
        lambdaRot lam (-k 3 - p 3) q := by
  rw [starAdd_def, starAdd_apply_three, starAdd_def, map_add,
    lambdaRot_apply_lambdaRot, lambdaRot_apply_lambdaRot]
  rw [show q 3 + p 3 = p 3 + q 3 by ring, show q 3 + -k 3 = -k 3 + q 3 by ring,
    show -(k 3 + p 3) = -k 3 - p 3 by ring]

/-- Associativity of the noncommutative momentum star-addition. -/
theorem starAdd_assoc (lam : ℝ) (k p q : Minkowski4) :
    starAdd lam (starAdd lam k p) q = starAdd lam k (starAdd lam p q) := by
  rw [starAdd_three_eq]
  conv_rhs =>
    rw [starAdd_def, starAdd_apply_three, starAdd_def, map_add,
      lambdaRot_apply_lambdaRot, lambdaRot_apply_lambdaRot]
  rw [show -k 3 + -p 3 = -k 3 - p 3 by ring, add_assoc]

@[simp] theorem starAdd_zero (lam : ℝ) (k : Minkowski4) : starAdd lam k 0 = k := by
  simp only [starAdd_def, PiLp.zero_apply, lambdaRot_zero, LinearIsometryEquiv.coe_refl, id_eq,
    map_zero, add_zero]

@[simp] theorem zero_starAdd (lam : ℝ) (k : Minkowski4) : starAdd lam 0 k = k := by
  simp only [starAdd_def, PiLp.zero_apply, neg_zero, lambdaRot_zero,
    LinearIsometryEquiv.coe_refl, id_eq, map_zero, zero_add]

@[simp] theorem starAdd_zero_param (k p : Minkowski4) : starAdd 0 k p = k + p := by
  simp only [starAdd_def, lambdaRot_zero_param, LinearIsometryEquiv.coe_refl, id_eq]

/-- Order-reversing negation law `-(k +_⋆ p) = (-p) +_⋆ (-k)`. -/
theorem neg_starAdd_rev (lam : ℝ) (k p : Minkowski4) :
    -(starAdd lam k p) = starAdd lam (-p) (-k) := by
  simp only [starAdd_def, PiLp.neg_apply, neg_neg, neg_add, map_neg]
  exact add_comm _ _

/-- Iterated left-associated star-addition of a list of momenta. -/
def starAdd_list (lam : ℝ) (ks : List Minkowski4) : Minkowski4 :=
  ks.foldl (starAdd lam) 0

/-- Unfolding identity for `starAdd_list`. -/
theorem starAdd_list_def (lam : ℝ) (ks : List Minkowski4) :
    starAdd_list lam ks = ks.foldl (starAdd lam) 0 := by rfl

private lemma foldl_starAdd_eq (lam : ℝ) (x : Minkowski4) (ks : List Minkowski4) :
    ks.foldl (starAdd lam) x = starAdd lam x (ks.foldl (starAdd lam) 0) := by
  induction ks generalizing x with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, zero_starAdd]
    rw [ih (starAdd lam x k), ih k, starAdd_assoc]

@[simp] theorem starAdd_list_nil (lam : ℝ) : starAdd_list lam [] = 0 := by rfl

@[simp] theorem starAdd_list_cons (lam : ℝ) (k : Minkowski4) (ks : List Minkowski4) :
    starAdd_list lam (k :: ks) = starAdd lam k (starAdd_list lam ks) := by
  simp only [starAdd_list_def, List.foldl_cons, zero_starAdd]
  exact foldl_starAdd_eq lam k ks

theorem starAdd_list_singleton (lam : ℝ) (k : Minkowski4) :
    starAdd_list lam [k] = k := by
  simp

/-- Concatenation law for `starAdd_list`. -/
theorem starAdd_list_append (lam : ℝ) (ks₁ ks₂ : List Minkowski4) :
    starAdd_list lam (ks₁ ++ ks₂) = starAdd lam (starAdd_list lam ks₁) (starAdd_list lam ks₂) := by
  induction ks₁ with
  | nil => simp
  | cons k ks₁ ih => simp [ih, starAdd_assoc]

/-- Negation reverses the order of factors in `starAdd_list`. -/
theorem neg_starAdd_list_reverse (lam : ℝ) (ks : List Minkowski4) :
    -(starAdd_list lam ks) = starAdd_list lam (ks.reverse.map Neg.neg) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp [List.reverse_cons, starAdd_list_append, neg_starAdd_rev, ih]

/-- Two-momentum conservation equivalence `k +_⋆ p = 0 ↔ k + p = 0`. -/
theorem starAdd_eq_zero_iff (lam : ℝ) (k p : Minkowski4) :
    starAdd lam k p = 0 ↔ k + p = 0 := by
  constructor
  · intro h
    have hz : k 3 + p 3 = 0 := by simpa using congrArg (fun v : Minkowski4 ↦ v 3) h
    have hpz : p 3 = -k 3 := eq_neg_of_add_eq_zero_right hz
    rw [starAdd_def, hpz, ← map_add, LinearIsometryEquiv.map_eq_zero_iff] at h
    exact h
  · intro h
    have hz : k 3 + p 3 = 0 := by simpa using congrArg (fun v : Minkowski4 ↦ v 3) h
    have hpz : p 3 = -k 3 := eq_neg_of_add_eq_zero_right hz
    rw [starAdd_def, hpz, ← map_add, h, map_zero]

/-- Cyclicity of three-momentum star-addition conservation. -/
theorem starAdd_three_cyclic_zero_iff (lam : ℝ) (k₁ k₂ k₃ : Minkowski4) :
    (starAdd lam (starAdd lam k₁ k₂) k₃ = 0 ↔ starAdd lam (starAdd lam k₂ k₃) k₁ = 0) ∧
      (starAdd lam (starAdd lam k₁ k₂) k₃ = 0 ↔ k₁ + starAdd lam k₂ k₃ = 0) ∧
      (starAdd lam (starAdd lam k₁ k₂) k₃ = 0 ↔ k₃ = -(starAdd lam k₁ k₂)) := by
  have h1 : starAdd lam (starAdd lam k₁ k₂) k₃ = 0 ↔ k₁ + starAdd lam k₂ k₃ = 0 := by
    rw [starAdd_assoc, starAdd_eq_zero_iff]
  have h2 : starAdd lam (starAdd lam k₂ k₃) k₁ = 0 ↔ k₁ + starAdd lam k₂ k₃ = 0 := by
    rw [starAdd_eq_zero_iff, add_comm]
  have h3 : starAdd lam (starAdd lam k₁ k₂) k₃ = 0 ↔ k₃ = -(starAdd lam k₁ k₂) := by
    rw [starAdd_eq_zero_iff, add_eq_zero_iff_eq_neg']
  exact ⟨h1.trans h2.symm, h1, h3⟩

/-- Triangle inequality bound `‖k +_⋆ p‖ ≤ ‖k‖ + ‖p‖`. -/
theorem norm_starAdd_le (lam : ℝ) (k p : Minkowski4) :
    ‖starAdd lam k p‖ ≤ ‖k‖ + ‖p‖ := by
  simpa only [starAdd_def, norm_lambdaRot] using
    norm_add_le (lambdaRot lam (p 3) k) (lambdaRot lam (-k 3) p)

/-- Witness that `minkSq ((-p₁) +_⋆ (-p₂))` can differ from `minkSq ((-p₂) +_⋆ (-p₁))`. -/
theorem minkSq_starAdd_noncomm_witness :
    ∃ (lam : ℝ) (p₁ p₂ : Minkowski4),
      minkSq (starAdd lam (-p₁) (-p₂)) ≠ minkSq (starAdd lam (-p₂) (-p₁)) := by
  refine ⟨Real.pi, WithLp.toLp 2 ![0, 1, 0, 1], WithLp.toLp 2 ![0, 0, 1, 0], ?_⟩
  simp [minkSq_def, starAdd_def, Real.cos_neg, Real.sin_neg, mul_neg]

/-! ### 3. Cylindrical momentum carrier and braided phases -/

/-- Cylindrical momentum coordinates `(E, α, l, kz)`. -/
@[ext]
structure CylMomentum where
  /-- Energy component `E`. -/
  E : ℝ
  /-- Radial transverse momentum magnitude `α`. -/
  α : ℝ
  /-- Axial angular momentum eigenvalue `l ∈ ℤ`. -/
  l : ℤ
  /-- Longitudinal momentum `k_z`. -/
  kz : ℝ

namespace CylMomentum

/-- Cartesian embedding `(E, α cos ϑ, α sin ϑ, kz)` of cylindrical momentum into `Minkowski4`. -/
def toCart (k : CylMomentum) (ϑ : ℝ) : Minkowski4 :=
  WithLp.toLp 2 ![k.E, k.α * Real.cos ϑ, k.α * Real.sin ϑ, k.kz]

/-- Unfolding identity for `CylMomentum.toCart`. -/
theorem toCart_def (k : CylMomentum) (ϑ : ℝ) :
    k.toCart ϑ = WithLp.toLp 2 ![k.E, k.α * Real.cos ϑ, k.α * Real.sin ϑ, k.kz] := by rfl

@[simp, grind =] theorem toCart_apply_zero (k : CylMomentum) (ϑ : ℝ) :
    k.toCart ϑ 0 = k.E := by rfl

@[simp, grind =] theorem toCart_apply_one (k : CylMomentum) (ϑ : ℝ) :
    k.toCart ϑ 1 = k.α * Real.cos ϑ := by rfl

@[simp, grind =] theorem toCart_apply_two (k : CylMomentum) (ϑ : ℝ) :
    k.toCart ϑ 2 = k.α * Real.sin ϑ := by rfl

@[simp, grind =] theorem toCart_apply_three (k : CylMomentum) (ϑ : ℝ) :
    k.toCart ϑ 3 = k.kz := by rfl

/-- Minkowski norm squared `E² - α² - kz²` in cylindrical momentum coordinates. -/
def minkSq (k : CylMomentum) : ℝ := k.E ^ 2 - k.α ^ 2 - k.kz ^ 2

/-- Unfolding identity for `CylMomentum.minkSq`. -/
theorem minkSq_def (k : CylMomentum) : k.minkSq = k.E ^ 2 - k.α ^ 2 - k.kz ^ 2 := by rfl

/-- Dual cylindrical momentum `(-E, α, -l, -kz)` indexing antifield harmonics. -/
def negFlip (k : CylMomentum) : CylMomentum := ⟨-k.E, k.α, -k.l, -k.kz⟩

/-- Unfolding identity for `CylMomentum.negFlip`. -/
theorem negFlip_def (k : CylMomentum) : k.negFlip = ⟨-k.E, k.α, -k.l, -k.kz⟩ := by rfl

@[simp, grind =] theorem negFlip_E (k : CylMomentum) : k.negFlip.E = -k.E := by rfl

@[simp, grind =] theorem negFlip_α (k : CylMomentum) : k.negFlip.α = k.α := by rfl

@[simp, grind =] theorem negFlip_l (k : CylMomentum) : k.negFlip.l = -k.l := by rfl

@[simp, grind =] theorem negFlip_kz (k : CylMomentum) : k.negFlip.kz = -k.kz := by rfl

@[simp] theorem negFlip_negFlip (k : CylMomentum) : k.negFlip.negFlip = k := by
  ext <;> simp

@[simp] theorem minkSq_negFlip (k : CylMomentum) : k.negFlip.minkSq = k.minkSq := by
  simp only [minkSq_def, negFlip_E, negFlip_α, negFlip_kz, neg_sq]

/-- Shifting the azimuth by `π` and applying `negFlip` negates the Cartesian vector. -/
theorem toCart_negFlip_add_pi (k : CylMomentum) (ϑ : ℝ) :
    k.negFlip.toCart (ϑ + Real.pi) = -(k.toCart ϑ) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

end CylMomentum

/-- `minkSq` of a cylindrical momentum's Cartesian embedding equals `k.minkSq`. -/
@[simp] theorem minkSq_toCart (k : CylMomentum) (ϑ : ℝ) :
    minkSq (k.toCart ϑ) = k.minkSq := by
  simp only [minkSq_def, CylMomentum.toCart_apply_zero, CylMomentum.toCart_apply_one,
    CylMomentum.toCart_apply_two, CylMomentum.toCart_apply_three, CylMomentum.minkSq_def]
  have htrig : (k.α * Real.cos ϑ) ^ 2 + (k.α * Real.sin ϑ) ^ 2 = k.α ^ 2 := by
    calc (k.α * Real.cos ϑ) ^ 2 + (k.α * Real.sin ϑ) ^ 2
        = k.α ^ 2 * (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) := by ring
      _ = k.α ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  linarith

/-- Cylindrical Feynman propagator `(E² - α² - kz² - m² - i ε)⁻¹`. -/
def cylFeynmanProp (m eps : ℝ) (_heps : 0 < eps) (k : CylMomentum) : ℂ :=
  ((k.minkSq : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ))⁻¹

/-- Unfolding identity for `cylFeynmanProp`. -/
theorem cylFeynmanProp_def (m eps : ℝ) (heps : 0 < eps) (k : CylMomentum) :
    cylFeynmanProp m eps heps k =
      ((k.minkSq : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ))⁻¹ := by rfl

/-- The cylindrical Feynman propagator matches `feynmanProp` along `CylMomentum.toCart`. -/
theorem cylFeynmanProp_eq_feynmanProp_toCart (m eps : ℝ) (heps : 0 < eps)
    (k : CylMomentum) (ϑ : ℝ) :
    cylFeynmanProp m eps heps k = feynmanProp m eps heps (k.toCart ϑ) := by
  simp only [cylFeynmanProp_def, feynmanProp_def, minkSq_toCart]

@[simp] theorem cylFeynmanProp_negFlip (m eps : ℝ) (heps : 0 < eps) (k : CylMomentum) :
    cylFeynmanProp m eps heps k.negFlip = cylFeynmanProp m eps heps k := by
  simp only [cylFeynmanProp_def, CylMomentum.minkSq_negFlip]

/-- Pairwise braided twist phase `λ (k_z p_l - p_z k_l)`. -/
def twistPhase (lam : ℝ) (k p : CylMomentum) : ℝ :=
  lam * (k.kz * p.l - p.kz * k.l)

/-- Unfolding identity for `twistPhase`. -/
theorem twistPhase_def (lam : ℝ) (k p : CylMomentum) :
    twistPhase lam k p = lam * (k.kz * p.l - p.kz * k.l) := by rfl

theorem twistPhase_symm_neg (lam : ℝ) (k p : CylMomentum) :
    twistPhase lam p k = -twistPhase lam k p := by
  simp only [twistPhase_def]; ring

@[simp] theorem twistPhase_self (lam : ℝ) (k : CylMomentum) : twistPhase lam k k = 0 := by
  simp only [twistPhase_def]; ring

@[simp] theorem twistPhase_negFlip (lam : ℝ) (k p : CylMomentum) :
    twistPhase lam k.negFlip p.negFlip = twistPhase lam k p := by
  simp only [twistPhase_def, CylMomentum.negFlip_kz, CylMomentum.negFlip_l, Int.cast_neg]; ring

/-- Three-point braided vertex phase `(λ / 2) ∑_{a < b} (k_{az} l_b - k_{bz} l_a)`. -/
def braidPhase3 (lam : ℝ) (k₁ k₂ k₃ : CylMomentum) : ℝ :=
  lam / 2 * ((k₁.kz * k₂.l - k₂.kz * k₁.l) + (k₁.kz * k₃.l - k₃.kz * k₁.l) +
    (k₂.kz * k₃.l - k₃.kz * k₂.l))

/-- Unfolding identity for `braidPhase3`. -/
theorem braidPhase3_def (lam : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    braidPhase3 lam k₁ k₂ k₃ = lam / 2 * ((k₁.kz * k₂.l - k₂.kz * k₁.l) +
      (k₁.kz * k₃.l - k₃.kz * k₁.l) + (k₂.kz * k₃.l - k₃.kz * k₂.l)) := by rfl

/-- When `k₁.kz + k₂.kz + k₃.kz = 0` and `k₁.l + k₂.l + k₃.l = 0`, two pairs cancel and the
three-point braided phase reduces to `(λ / 2) (k₁.kz k₂.l - k₂.kz k₁.l)`. -/
theorem braidPhase3_eq_of_sum_zero (lam : ℝ) {k₁ k₂ k₃ : CylMomentum}
    (hkz : k₁.kz + k₂.kz + k₃.kz = 0) (hl : k₁.l + k₂.l + k₃.l = 0) :
    braidPhase3 lam k₁ k₂ k₃ = lam / 2 * (k₁.kz * k₂.l - k₂.kz * k₁.l) := by
  have hlR : (k₁.l : ℝ) + k₂.l + k₃.l = 0 := by exact_mod_cast hl
  have hkz3 : k₃.kz = -(k₁.kz + k₂.kz) := by linarith
  have hl3 : (k₃.l : ℝ) = -((k₁.l : ℝ) + k₂.l) := by linarith
  simp only [braidPhase3_def, hkz3, hl3]
  ring

/-- Reversing and dualizing the three arguments negates `braidPhase3`. -/
@[simp] theorem braidPhase3_rev_negFlip (lam : ℝ) (p₁ p₂ p₃ : CylMomentum) :
    braidPhase3 lam p₃.negFlip p₂.negFlip p₁.negFlip = -braidPhase3 lam p₁ p₂ p₃ := by
  simp only [braidPhase3_def, CylMomentum.negFlip_kz, CylMomentum.negFlip_l, Int.cast_neg]
  ring

/-- Braided symmetry of `braidPhase3` under swapping the first two legs. -/
theorem braidPhase3_swap_left (lam : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    braidPhase3 lam k₁ k₂ k₃ = twistPhase lam k₁ k₂ + braidPhase3 lam k₂ k₁ k₃ := by
  simp only [braidPhase3_def, twistPhase_def]; ring

/-- Braided symmetry of `braidPhase3` under swapping the last two legs. -/
theorem braidPhase3_swap_right (lam : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    braidPhase3 lam k₁ k₂ k₃ = twistPhase lam k₂ k₃ + braidPhase3 lam k₁ k₃ k₂ := by
  simp only [braidPhase3_def, twistPhase_def]; ring

/-- Cyclic invariance of `braidPhase3` under `kz` and `l` conservation. -/
theorem braidPhase3_cyclic_of_sum_zero (lam : ℝ) {k₁ k₂ k₃ : CylMomentum}
    (hkz : k₁.kz + k₂.kz + k₃.kz = 0) (hl : k₁.l + k₂.l + k₃.l = 0) :
    braidPhase3 lam k₁ k₂ k₃ = braidPhase3 lam k₂ k₃ k₁ := by
  have h1 := braidPhase3_eq_of_sum_zero lam hkz hl
  have hkz' : k₂.kz + k₃.kz + k₁.kz = 0 := by linarith
  have hl' : k₂.l + k₃.l + k₁.l = 0 := by omega
  have h2 := braidPhase3_eq_of_sum_zero lam hkz' hl'
  have hlR : (k₁.l : ℝ) + k₂.l + k₃.l = 0 := by exact_mod_cast hl
  have hkz3 : k₃.kz = -(k₁.kz + k₂.kz) := by linarith
  have hl3 : (k₃.l : ℝ) = -((k₁.l : ℝ) + k₂.l) := by linarith
  rw [h1, h2, hkz3, hl3]
  ring

/-! ### 4. Axial four-point conservation and transverse orientation -/

/-- Purely axial momentum `(E, 0, 0, pz)` with vanishing transverse component. -/
def axialMomentum (E pz : ℝ) : Minkowski4 := WithLp.toLp 2 ![E, 0, 0, pz]

/-- Unfolding identity for `axialMomentum`. -/
theorem axialMomentum_def (E pz : ℝ) :
    axialMomentum E pz = WithLp.toLp 2 ![E, 0, 0, pz] := by rfl

@[simp, grind =] theorem axialMomentum_apply_zero (E pz : ℝ) :
    axialMomentum E pz 0 = E := by rfl

@[simp, grind =] theorem axialMomentum_apply_one (E pz : ℝ) :
    axialMomentum E pz 1 = 0 := by rfl

@[simp, grind =] theorem axialMomentum_apply_two (E pz : ℝ) :
    axialMomentum E pz 2 = 0 := by rfl

@[simp, grind =] theorem axialMomentum_apply_three (E pz : ℝ) :
    axialMomentum E pz 3 = pz := by rfl

@[simp] theorem lambdaRot_axialMomentum (lam a E pz : ℝ) :
    lambdaRot lam a (axialMomentum E pz) = axialMomentum E pz := by
  ext i; fin_cases i <;> simp

@[simp] theorem neg_axialMomentum (E pz : ℝ) :
    -(axialMomentum E pz) = axialMomentum (-E) (-pz) := by
  ext i; fin_cases i <;> simp

@[simp] theorem axialMomentum_add (E₁ pz₁ E₂ pz₂ : ℝ) :
    axialMomentum E₁ pz₁ + axialMomentum E₂ pz₂ = axialMomentum (E₁ + E₂) (pz₁ + pz₂) := by
  ext i; fin_cases i <;> simp

/-- Rotated conservation image of `p₃` for two axial incoming momenta with sum `(E12, pz12)`. -/
def axialRotNeg (lam E12 pz12 : ℝ) (p₃ : Minkowski4) : Minkowski4 :=
  WithLp.toLp 2
    ![-(E12 + p₃ 0),
      -(p₃ 1 * Real.cos (lam / 2 * pz12) - p₃ 2 * Real.sin (lam / 2 * pz12)),
      -(p₃ 1 * Real.sin (lam / 2 * pz12) + p₃ 2 * Real.cos (lam / 2 * pz12)),
      -(pz12 + p₃ 3)]

/-- Unfolding identity for `axialRotNeg`. -/
theorem axialRotNeg_def (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    axialRotNeg lam E12 pz12 p₃ = WithLp.toLp 2
      ![-(E12 + p₃ 0),
        -(p₃ 1 * Real.cos (lam / 2 * pz12) - p₃ 2 * Real.sin (lam / 2 * pz12)),
        -(p₃ 1 * Real.sin (lam / 2 * pz12) + p₃ 2 * Real.cos (lam / 2 * pz12)),
        -(pz12 + p₃ 3)] := by rfl

@[simp, grind =] theorem axialRotNeg_apply_zero (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    axialRotNeg lam E12 pz12 p₃ 0 = -(E12 + p₃ 0) := by rfl

@[simp, grind =] theorem axialRotNeg_apply_one (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    axialRotNeg lam E12 pz12 p₃ 1 =
      -(p₃ 1 * Real.cos (lam / 2 * pz12) - p₃ 2 * Real.sin (lam / 2 * pz12)) := by rfl

@[simp, grind =] theorem axialRotNeg_apply_two (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    axialRotNeg lam E12 pz12 p₃ 2 =
      -(p₃ 1 * Real.sin (lam / 2 * pz12) + p₃ 2 * Real.cos (lam / 2 * pz12)) := by rfl

@[simp, grind =] theorem axialRotNeg_apply_three (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    axialRotNeg lam E12 pz12 p₃ 3 = -(pz12 + p₃ 3) := by rfl

/-- Vector equivalence for four-momentum star-conservation when `p₁` and `p₂` are axial. -/
theorem starAdd_four_neg_axial_eq_zero_iff_eq_axialRotNeg (lam E₁ p₁z E₂ p₂z : ℝ)
    (p₃ p₄ : Minkowski4) :
    starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 ↔
      p₄ = axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₃ := by
  have h12 : starAdd lam (-axialMomentum E₂ p₂z) (-axialMomentum E₁ p₁z) =
      axialMomentum (-(E₁ + E₂)) (-(p₁z + p₂z)) := by
    simp only [neg_axialMomentum, starAdd_def, axialMomentum_apply_three, lambdaRot_axialMomentum,
      axialMomentum_add]
    congr 1 <;> ring
  rw [starAdd_assoc, starAdd_assoc, h12, starAdd_eq_zero_iff, neg_add_eq_zero]
  have hrhs : starAdd lam (-p₃) (axialMomentum (-(E₁ + E₂)) (-(p₁z + p₂z))) =
      axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₃ := by
    ext i
    match i with
    | 0 => simp [starAdd_def]
    | 1 =>
      simp only [starAdd_def, PiLp.add_apply, PiLp.neg_apply, axialMomentum_apply_three,
        axialMomentum_apply_one, axialMomentum_apply_two, lambdaRot_apply_one,
        axialRotNeg_apply_one]
      rw [show lam / 2 * -(p₁z + p₂z) = -(lam / 2 * (p₁z + p₂z)) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    | 2 =>
      simp only [starAdd_def, PiLp.add_apply, PiLp.neg_apply, axialMomentum_apply_three,
        axialMomentum_apply_one, axialMomentum_apply_two, lambdaRot_apply_two,
        axialRotNeg_apply_two]
      rw [show lam / 2 * -(p₁z + p₂z) = -(lam / 2 * (p₁z + p₂z)) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    | 3 => simp [starAdd_def]
  rw [hrhs, eq_comm]

/-- Componentwise four-momentum star-conservation law when `p₁` and `p₂` are purely axial. -/
theorem starAdd_four_neg_axial_eq_zero_iff (lam E₁ p₁z E₂ p₂z : ℝ) (p₃ p₄ : Minkowski4) :
    starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 ↔
      p₄ 0 = -(E₁ + E₂ + p₃ 0) ∧ p₄ 3 = -(p₁z + p₂z + p₃ 3) ∧
      p₄ 1 = -(p₃ 1 * Real.cos (lam / 2 * (p₁z + p₂z)) -
        p₃ 2 * Real.sin (lam / 2 * (p₁z + p₂z))) ∧
      p₄ 2 = -(p₃ 1 * Real.sin (lam / 2 * (p₁z + p₂z)) +
        p₃ 2 * Real.cos (lam / 2 * (p₁z + p₂z))) := by
  rw [starAdd_four_neg_axial_eq_zero_iff_eq_axialRotNeg, PiLp.ext_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 3, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨h0, h3, h1, h2⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- Transverse radial momentum magnitude is preserved by `axialRotNeg` (`α₃ = α₄`). -/
theorem axialRot_transverse_norm_sq (lam E12 pz12 : ℝ) (p₃ : Minkowski4) :
    (axialRotNeg lam E12 pz12 p₃) 1 ^ 2 + (axialRotNeg lam E12 pz12 p₃) 2 ^ 2 =
      p₃ 1 ^ 2 + p₃ 2 ^ 2 := by
  simp only [axialRotNeg_apply_one, axialRotNeg_apply_two, neg_sq]
  nlinarith [Real.sin_sq_add_cos_sq (lam / 2 * pz12)]

/-- Transverse determinant `p₁ q₂ - p₂ q₁` measuring orientation of `(p, q)` in the `(x, y)`-plane
relative to the axial direction. -/
def transverseDet (p q : Minkowski4) : ℝ := p 1 * q 2 - p 2 * q 1

/-- Unfolding identity for `transverseDet`. -/
theorem transverseDet_def (p q : Minkowski4) :
    transverseDet p q = p 1 * q 2 - p 2 * q 1 := by rfl

theorem transverseDet_swap (p q : Minkowski4) :
    transverseDet p q = -transverseDet q p := by
  simp only [transverseDet_def]; ring

/-- Opposite transverse orientations of the two channel permutations differing by `p₃ ↔ p₄`. -/
theorem axialRot_determinant_and_orientation (lam E₁ p₁z E₂ p₂z : ℝ)
    {p₃ p₄ p₄' : Minkowski4}
    (h₁ : starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
      (-axialMomentum E₁ p₁z) = 0)
    (h₂ : starAdd lam (starAdd lam (starAdd lam (-p₃) (-p₄')) (-axialMomentum E₂ p₂z))
      (-axialMomentum E₁ p₁z) = 0) :
    transverseDet p₃ p₄ = -(p₃ 1 ^ 2 + p₃ 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z)) ∧
    transverseDet p₃ p₄' = (p₃ 1 ^ 2 + p₃ 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z)) ∧
    transverseDet p₃ p₄' = -transverseDet p₃ p₄ ∧
    (Real.sin (lam / 2 * (p₁z + p₂z)) ≠ 0 → (p₃ 1 ≠ 0 ∨ p₃ 2 ≠ 0) →
      transverseDet p₃ p₄ * transverseDet p₃ p₄' < 0) := by
  obtain ⟨_, _, h41, h42⟩ := (starAdd_four_neg_axial_eq_zero_iff lam E₁ p₁z E₂ p₂z p₃ p₄).mp h₁
  have hp3eq := (starAdd_four_neg_axial_eq_zero_iff_eq_axialRotNeg lam E₁ p₁z E₂ p₂z p₄' p₃).mp h₂
  have hdet1 : transverseDet p₃ p₄ =
      -(p₃ 1 ^ 2 + p₃ 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z)) := by
    simp only [transverseDet_def, h41, h42]; ring
  have hdet2 : transverseDet p₃ p₄' =
      (p₃ 1 ^ 2 + p₃ 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z)) := by
    have h4'1 : transverseDet p₄' p₃ =
        -(p₄' 1 ^ 2 + p₄' 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z)) := by
      have hcmp := (starAdd_four_neg_axial_eq_zero_iff lam E₁ p₁z E₂ p₂z p₄' p₃).mp h₂
      simp only [transverseDet_def, hcmp.2.2.1, hcmp.2.2.2]; ring
    have hnorm : p₃ 1 ^ 2 + p₃ 2 ^ 2 = p₄' 1 ^ 2 + p₄' 2 ^ 2 := by
      rw [hp3eq]
      exact axialRot_transverse_norm_sq lam (E₁ + E₂) (p₁z + p₂z) p₄'
    rw [transverseDet_swap, h4'1, hnorm]
    ring
  refine ⟨hdet1, hdet2, by linarith, fun hsin hnz ↦ ?_⟩
  have hpos : 0 < p₃ 1 ^ 2 + p₃ 2 ^ 2 := by
    rcases hnz with h | h <;> positivity
  have hprod : transverseDet p₃ p₄ * transverseDet p₃ p₄' =
      -((p₃ 1 ^ 2 + p₃ 2 ^ 2) * Real.sin (lam / 2 * (p₁z + p₂z))) ^ 2 := by
    rw [hdet1, hdet2]; ring
  rw [hprod]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero hpos.ne' hsin))

end Papers.arxiv_2604_28114

end
