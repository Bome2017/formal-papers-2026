module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Papers.arxiv_2601_00729.LinearMethods

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Kernel Functions, Gram Matrices, and Double Centering (`arXiv:2601.00729`, Section 6.1)

Formalization of the kernel machinery for Multidimensional Kernel-Based Methods in Section 6
(`\label{sec:MKBM}`, `\eqref{ker:gaussian}`, `\eqref{ker:rbf}`) of Mohamed El Guide, Alaa El Ichi,
Khalide Jbilou, Lothar Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization Framework for
Multidimensionality Reduction* (`arXiv:2601.00729v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of `PaperLib.Analysis.ReproducingKernel.ProductKernel`
(`RKHS`):

1. **Euclidean slice flattening**: `sliceToEuclidean`, `tFrobInner_eq_inner_sliceToEuclidean`,
   `tFrobNormSq_eq_norm_sq_sliceToEuclidean`, `tFrobNormSq_sub_eq_norm_sub_sq_sliceToEuclidean`.
2. **Feature kernels and `RKHS.gramMatrix`**: `featureKernel`, `gramMatrix`,
   `isPsdKernel_featureKernel`, `gramMatrix_isSymm`, `gramMatrix_posSemidef`.
3. **RBF and Gaussian tensor kernels**: `rbfKernel`, `gaussianKernel` (guarded for `0 < c` /
   `σ ≠ 0`), `rbfKernel_eq_exp`, `gaussianKernel_eq_exp`, `isPsdKernel_rbfKernel`,
   `isStrictPdKernel_rbfKernel`, `isPsdKernel_gaussianKernel`, `isStrictPdKernel_gaussianKernel`,
   `posSemidef_gramMatrix_rbfKernel`, `posDef_gramMatrix_rbfKernel`,
   `posSemidef_gramMatrix_gaussianKernel`, `posDef_gramMatrix_gaussianKernel`, and Moore–Aronszajn
   Hilbert realizations `exists_hilbert_realization_rbfKernel` and
   `exists_hilbert_realization_gaussianKernel` into `RKHS.OfKernel`.
4. **Double centering**: `centeringMatrix`, `centeredGramMatrix`, `centeringMatrix_isSymm`,
   `centeringMatrix_mulVec_one`, `centeringMatrix_mul_self`, `PosSemidef.centeredGramMatrix`, and
   `centeredGramMatrix_gramMatrix_eq`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Euclidean Flattening of Lateral Slices -/

/-- Linear isomorphism flattening a lateral tensor slice `Fin p → Matrix (Fin m) (Fin 1) ℝ` into
`EuclideanSpace ℝ (Fin p × Fin m × Fin 1)`, identifying `tFrobInner` with the Euclidean inner
product. -/
noncomputable def sliceToEuclidean (m p : ℕ) :
    (Fin p → Matrix (Fin m) (Fin 1) ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin m × Fin 1) where
  toFun x := WithLp.toLp 2 fun idx : Fin p × Fin m × Fin 1 ↦ x idx.1 idx.2.1 idx.2.2
  invFun v k := Matrix.of fun i c ↦ v.ofLp (k, i, c)
  left_inv x := by ext k i c; rfl
  right_inv v := by ext ⟨k, i, c⟩; rfl
  map_add' x y := by ext ⟨k, i, c⟩; rfl
  map_smul' r x := by ext ⟨k, i, c⟩; rfl

theorem sliceToEuclidean_apply (m p : ℕ) (x : Fin p → Matrix (Fin m) (Fin 1) ℝ)
    (idx : Fin p × Fin m × Fin 1) :
    (sliceToEuclidean m p x).ofLp idx = x idx.1 idx.2.1 idx.2.2 := by
  rfl

/-- `tFrobInner x y` coincides with `inner ℝ (sliceToEuclidean m p x) (sliceToEuclidean m p y)`. -/
theorem tFrobInner_eq_inner_sliceToEuclidean {m p : ℕ}
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    tFrobInner x y = inner ℝ (sliceToEuclidean m p x) (sliceToEuclidean m p y) := by
  rw [tFrobInner_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [sliceToEuclidean_apply, star_trivial, mul_comm]

/-- `tFrobNormSq x` equals `‖sliceToEuclidean m p x‖ ^ 2`. -/
theorem tFrobNormSq_eq_norm_sq_sliceToEuclidean {m p : ℕ}
    (x : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    tFrobNormSq x = ‖sliceToEuclidean m p x‖ ^ 2 := by
  rw [tFrobNormSq_def, tFrobInner_eq_inner_sliceToEuclidean, real_inner_self_eq_norm_sq]

/-- `tFrobNormSq (x - y)` equals `‖sliceToEuclidean m p x - sliceToEuclidean m p y‖ ^ 2`. -/
theorem tFrobNormSq_sub_eq_norm_sub_sq_sliceToEuclidean {m p : ℕ}
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    tFrobNormSq (x - y) = ‖sliceToEuclidean m p x - sliceToEuclidean m p y‖ ^ 2 := by
  rw [← map_sub (sliceToEuclidean m p) x y, tFrobNormSq_eq_norm_sq_sliceToEuclidean]

/-! ### 2. Feature Kernels and `RKHS.gramMatrix` (`\label{sec:MKBM}`) -/

/-- The real Hilbert-space feature kernel `K(x, y) = ⟪Φ x, Φ y⟫_ℝ` induced by a feature map
`Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H` (`\label{sec:MKBM}`). -/
noncomputable def featureKernel {m p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) : ℝ :=
  inner ℝ (Φ x) (Φ y)

theorem featureKernel_def {m p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    featureKernel Φ x y = inner ℝ (Φ x) (Φ y) := by
  rfl

@[simp, grind =]
theorem featureKernel_apply {m p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    featureKernel Φ x y = inner ℝ (Φ x) (Φ y) := by
  rfl

/-- The `n × n` kernel Gram matrix `K_{lq} = featureKernel Φ (tLateralSlice X l)
(tLateralSlice X q)` built via `RKHS.gramMatrix` (`\label{sec:MKBM}`). -/
noncomputable def gramMatrix {m n p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  RKHS.gramMatrix (featureKernel Φ) (tLateralSlice X)

theorem gramMatrix_def {m n p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    gramMatrix Φ X = RKHS.gramMatrix (featureKernel Φ) (tLateralSlice X) := by
  rfl

@[simp, grind =]
theorem gramMatrix_apply {m n p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) (l q : Fin n) :
    gramMatrix Φ X l q = featureKernel Φ (tLateralSlice X l) (tLateralSlice X q) := by
  rw [gramMatrix_def, RKHS.gramMatrix_apply]

/-- Every feature kernel `featureKernel Φ` is positive semidefinite in the sense of
`RKHS.IsPsdKernel`. -/
theorem isPsdKernel_featureKernel {m p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H) :
    RKHS.IsPsdKernel (featureKernel Φ) := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun x y ↦ ?_, fun T z ↦ ?_⟩
  · simp only [featureKernel_apply]
    exact real_inner_comm (Φ y) (Φ x)
  have hsymm : (RKHS.gramMatrix (featureKernel Φ) z).IsSymm := by
    ext i j
    simp only [transpose_apply, RKHS.gramMatrix_apply, featureKernel_apply]
    exact real_inner_comm (Φ (z i)) (Φ (z j))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm.isHermitian_of_real ?_
  intro v
  simp only [star_trivial]
  have hquad : v ⬝ᵥ (RKHS.gramMatrix (featureKernel Φ) z *ᵥ v) =
      ‖∑ l : Fin T, v l • Φ (z l)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, mulVec, RKHS.gramMatrix_apply, featureKernel_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hquad]
  exact sq_nonneg _

/-- The kernel Gram matrix `gramMatrix Φ X` is symmetric (`\label{sec:MKBM}`). -/
theorem gramMatrix_isSymm {m n p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    (gramMatrix Φ X).IsSymm := by
  ext l q
  simp only [transpose_apply, gramMatrix_apply, featureKernel_apply]
  exact real_inner_comm (Φ (tLateralSlice X l)) (Φ (tLateralSlice X q))

/-- The kernel Gram matrix `gramMatrix Φ X` is positive semidefinite (`\label{sec:MKBM}`). -/
theorem gramMatrix_posSemidef {m n p : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    (gramMatrix Φ X).PosSemidef :=
  (isPsdKernel_featureKernel Φ).posSemidef_gramMatrix (tLateralSlice X)

/-! ### 3. RBF and Gaussian Kernels and `RKHS.OfKernel` Realization -/

/-- Radial basis function (RBF) kernel `exp (-tFrobNormSq (x - y) / c)` on
`Fin p → Matrix (Fin m) (Fin 1) ℝ`, guarded to `0` when `c ≤ 0` (`\eqref{ker:rbf}`). -/
noncomputable def rbfKernel {m p : ℕ} (c : ℝ)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) : ℝ :=
  if 0 < c then
    RKHS.gaussianKernel (Real.sqrt c) (sliceToEuclidean m p x) (sliceToEuclidean m p y)
  else 0

theorem rbfKernel_def {m p : ℕ} (c : ℝ) (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    rbfKernel c x y =
      if 0 < c then
        RKHS.gaussianKernel (Real.sqrt c) (sliceToEuclidean m p x) (sliceToEuclidean m p y)
      else 0 := by
  rfl

/-- When `0 < c`, `rbfKernel c x y = Real.exp (-(tFrobNormSq (x - y) / c))` (`\eqref{ker:rbf}`). -/
theorem rbfKernel_eq_exp {m p : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    rbfKernel c x y = Real.exp (-(tFrobNormSq (x - y) / c)) := by
  simp only [rbfKernel_def, hc, ↓reduceIte, RKHS.gaussianKernel_def,
    ← tFrobNormSq_sub_eq_norm_sub_sq_sliceToEuclidean, Real.sq_sqrt hc.le]
  congr 1
  ring

/-- Gaussian kernel `exp (-tFrobNormSq (x - y) / (2 * σ ^ 2))` on
`Fin p → Matrix (Fin m) (Fin 1) ℝ` (`\eqref{ker:gaussian}`), guarded via `rbfKernel`. -/
noncomputable def gaussianKernel {m p : ℕ} (σ : ℝ)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) : ℝ :=
  rbfKernel (2 * σ ^ 2) x y

theorem gaussianKernel_def {m p : ℕ} (σ : ℝ) (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    gaussianKernel σ x y = rbfKernel (2 * σ ^ 2) x y := by
  rfl

/-- The Gaussian kernel with bandwidth `σ` coincides with `rbfKernel (2 * σ ^ 2)`
(`\eqref{ker:gaussian}`, `\eqref{ker:rbf}`). -/
theorem gaussianKernel_eq_rbfKernel {m p : ℕ} (σ : ℝ)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    gaussianKernel σ x y = rbfKernel (2 * σ ^ 2) x y := by
  rfl

/-- When `σ ≠ 0`, `gaussianKernel σ x y = Real.exp (-(tFrobNormSq (x - y) / (2 * σ ^ 2)))`
(`\eqref{ker:gaussian}`). -/
theorem gaussianKernel_eq_exp {m p : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    gaussianKernel σ x y = Real.exp (-(tFrobNormSq (x - y) / (2 * σ ^ 2))) :=
  rbfKernel_eq_exp (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)) x y

/-- Diagonal entries of `rbfKernel c` equal `1` whenever `0 < c` (`\eqref{ker:rbf}`). -/
theorem rbfKernel_self {m p : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    rbfKernel c x x = 1 := by
  simp only [rbfKernel_def, hc, ↓reduceIte, RKHS.gaussianKernel_self]

/-- Diagonal entries of `gaussianKernel σ` equal `1` whenever `σ ≠ 0` (`\eqref{ker:gaussian}`). -/
theorem gaussianKernel_self {m p : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    gaussianKernel σ x x = 1 :=
  rbfKernel_self (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)) x

/-- When `0 < c`, `rbfKernel c` is strictly positive everywhere (`\eqref{ker:rbf}`). -/
theorem rbfKernel_pos {m p : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    0 < rbfKernel c x y := by
  rw [rbfKernel_eq_exp hc]
  exact Real.exp_pos _

/-- When `0 < c`, `rbfKernel c` is bounded above by `1` (`\eqref{ker:rbf}`). -/
theorem rbfKernel_le_one {m p : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    rbfKernel c x y ≤ 1 := by
  simp only [rbfKernel_def, hc, ↓reduceIte]
  exact RKHS.gaussianKernel_le_one _ _ _

/-- When `σ ≠ 0`, `gaussianKernel σ` is bounded above by `1` (`\eqref{ker:gaussian}`). -/
theorem gaussianKernel_le_one {m p : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x y : Fin p → Matrix (Fin m) (Fin 1) ℝ) :
    gaussianKernel σ x y ≤ 1 :=
  rbfKernel_le_one (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)) x y

/-- For every `c : ℝ`, `rbfKernel c` is a positive-semidefinite kernel (`RKHS.IsPsdKernel`). -/
theorem isPsdKernel_rbfKernel {m p : ℕ} (c : ℝ) :
    RKHS.IsPsdKernel (rbfKernel (m := m) (p := p) c) := by
  rw [RKHS.isPsdKernel_iff]
  by_cases hc : 0 < c
  · have hpsd :=
      RKHS.isPsdKernel_gaussianKernel
        (E := EuclideanSpace ℝ (Fin p × Fin m × Fin 1)) (Real.sqrt c)
    refine ⟨fun x y ↦ ?_, fun T z ↦ ?_⟩
    · simp only [rbfKernel_def, hc, ↓reduceIte]
      exact hpsd.symm _ _
    · have hgram :
          RKHS.gramMatrix (rbfKernel c) z =
            RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt c))
              (fun i ↦ sliceToEuclidean m p (z i)) := by
        ext i j
        simp only [RKHS.gramMatrix_apply, rbfKernel_def, hc, ↓reduceIte]
      rw [hgram]
      exact hpsd.posSemidef_gramMatrix _
  · refine ⟨fun x y ↦ by simp [rbfKernel_def, hc], fun T z ↦ ?_⟩
    have hzero : RKHS.gramMatrix (rbfKernel c) z = 0 := by
      ext i j
      simp [RKHS.gramMatrix_apply, rbfKernel_def, hc]
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- For every `0 < c`, `rbfKernel c` is strictly positive definite (`RKHS.IsStrictPdKernel`). -/
theorem isStrictPdKernel_rbfKernel {m p : ℕ} {c : ℝ} (hc : 0 < c) :
    RKHS.IsStrictPdKernel (rbfKernel (m := m) (p := p) c) := by
  have hpd :=
    RKHS.isStrictPdKernel_gaussianKernel
      (E := EuclideanSpace ℝ (Fin p × Fin m × Fin 1)) (Real.sqrt_pos.mpr hc)
  rw [RKHS.isStrictPdKernel_iff]
  refine ⟨fun x y ↦ (isPsdKernel_rbfKernel c).symm x y, fun T z hz ↦ ?_⟩
  have hgram :
      RKHS.gramMatrix (rbfKernel c) z =
        RKHS.gramMatrix (RKHS.gaussianKernel (Real.sqrt c))
          (fun i ↦ sliceToEuclidean m p (z i)) := by
    ext i j
    simp only [RKHS.gramMatrix_apply, rbfKernel_def, hc, ↓reduceIte]
  rw [hgram]
  exact hpd.posDef_gramMatrix ((sliceToEuclidean m p).injective.comp hz)

/-- For every `σ : ℝ`, `gaussianKernel σ` is a positive-semidefinite kernel. -/
theorem isPsdKernel_gaussianKernel {m p : ℕ} (σ : ℝ) :
    RKHS.IsPsdKernel (gaussianKernel (m := m) (p := p) σ) :=
  isPsdKernel_rbfKernel (2 * σ ^ 2)

/-- For every `σ ≠ 0`, `gaussianKernel σ` is strictly positive definite. -/
theorem isStrictPdKernel_gaussianKernel {m p : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    RKHS.IsStrictPdKernel (gaussianKernel (m := m) (p := p) σ) :=
  isStrictPdKernel_rbfKernel (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ))

/-- The RBF kernel Gram matrix on lateral slices of `X` is positive semidefinite. -/
theorem posSemidef_gramMatrix_rbfKernel {m n p : ℕ} (c : ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    (RKHS.gramMatrix (rbfKernel c) (tLateralSlice X)).PosSemidef :=
  (isPsdKernel_rbfKernel c).posSemidef_gramMatrix (tLateralSlice X)

/-- When `0 < c` and `X` has distinct lateral slices, the RBF kernel Gram matrix is positive
definite. -/
theorem posDef_gramMatrix_rbfKernel {m n p : ℕ} {c : ℝ} (hc : 0 < c)
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ} (hX : Function.Injective (tLateralSlice X)) :
    (RKHS.gramMatrix (rbfKernel c) (tLateralSlice X)).PosDef :=
  (isStrictPdKernel_rbfKernel hc).posDef_gramMatrix hX

/-- The Gaussian kernel Gram matrix on lateral slices of `X` is positive semidefinite. -/
theorem posSemidef_gramMatrix_gaussianKernel {m n p : ℕ} (σ : ℝ)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    (RKHS.gramMatrix (gaussianKernel σ) (tLateralSlice X)).PosSemidef :=
  (isPsdKernel_gaussianKernel σ).posSemidef_gramMatrix (tLateralSlice X)

/-- When `σ ≠ 0` and `X` has distinct lateral slices, the Gaussian kernel Gram matrix is positive
definite. -/
theorem posDef_gramMatrix_gaussianKernel {m n p : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {X : Fin p → Matrix (Fin m) (Fin n) ℝ} (hX : Function.Injective (tLateralSlice X)) :
    (RKHS.gramMatrix (gaussianKernel σ) (tLateralSlice X)).PosDef :=
  (isStrictPdKernel_gaussianKernel hσ).posDef_gramMatrix hX

/-- **Hilbert-space (Moore–Aronszajn RKHS) realization of `rbfKernel c`**: there exists a real
inner product space `H := RKHS.OfKernel (RKHS.toOpKernel (rbfKernel c))` and a feature map `Φ`
with `featureKernel Φ x y = rbfKernel c x y` everywhere. -/
theorem exists_hilbert_realization_rbfKernel (m p : ℕ) (c : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H),
      ∀ x y, featureKernel Φ x y = rbfKernel c x y := by
  have : Fact (RKHS.toOpKernel (rbfKernel (m := m) (p := p) c)).PosSemidef :=
    ⟨(isPsdKernel_rbfKernel c).posSemidef_toOpKernel⟩
  refine ⟨RKHS.OfKernel (RKHS.toOpKernel (rbfKernel c)), inferInstance, inferInstance,
    fun x ↦ RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel (rbfKernel c))) x 1, fun x y ↦ ?_⟩
  rw [featureKernel_apply, RKHS.inner_kerFun_one_kerFun_one, (isPsdKernel_rbfKernel c).symm y x]

/-- **Hilbert-space (Moore–Aronszajn RKHS) realization of `gaussianKernel σ`**. -/
theorem exists_hilbert_realization_gaussianKernel (m p : ℕ) (σ : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H),
      ∀ x y, featureKernel Φ x y = gaussianKernel σ x y :=
  exists_hilbert_realization_rbfKernel m p (2 * σ ^ 2)

/-! ### 4. Double Centering of Kernel Gram Matrices (`\label{sec:MKBM}`) -/

/-- The `n × n` double-centering matrix `H = I_n - (1 / n) 𝟏 𝟏ᵀ` (`\label{sec:MKBM}`). -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1

theorem centeringMatrix_def (n : ℕ) :
    centeringMatrix n = 1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- The doubly centered Gram matrix `Ḡ = H G H` (`\label{sec:MKBM}`). -/
noncomputable def centeredGramMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * G * centeringMatrix n

theorem centeredGramMatrix_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    centeredGramMatrix G = centeringMatrix n * G * centeringMatrix n := by
  rfl

@[simp, grind =]
theorem centeredGramMatrix_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centeredGramMatrix G i j = (centeringMatrix n * G * centeringMatrix n) i j := by
  rfl

/-- The double-centering matrix `centeringMatrix n` is symmetric (`\label{sec:MKBM}`). -/
theorem centeringMatrix_isSymm (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j
  simp only [transpose_apply, centeringMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- For `n ≠ 0`, `centeringMatrix n` annihilates the all-ones vector `𝟏` (`\label{sec:MKBM}`). -/
theorem centeringMatrix_mulVec_one (n : ℕ) [NeZero n] :
    centeringMatrix n *ᵥ (fun _ ↦ 1) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i
  simp only [mulVec, dotProduct, centeringMatrix_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  rw [mul_inv_cancel₀ hn, sub_self]

/-- For `n ≠ 0`, the double-centering matrix `centeringMatrix n` is idempotent: `H * H = H`
(`\label{sec:MKBM}`). -/
theorem centeringMatrix_mul_self (n : ℕ) [NeZero n] :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i j
  simp only [Matrix.mul_apply, centeringMatrix_apply]
  have hterm (k : Fin n) :
      ((if i = k then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹) =
      (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
        (n : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0) -
        (if i = k then (1 : ℝ) else 0) * (n : ℝ)⁻¹ +
        (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- Double centering preserves positive semidefiniteness of a Gram matrix (`\label{sec:MKBM}`). -/
theorem PosSemidef.centeredGramMatrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) :
    (Papers.arxiv_2601_00729.centeredGramMatrix G).PosSemidef := by
  have hH : (centeringMatrix n)ᵀ = centeringMatrix n := centeringMatrix_isSymm n
  have hsymm : (Papers.arxiv_2601_00729.centeredGramMatrix G).IsSymm := by
    rw [IsSymm, centeredGramMatrix_def, transpose_mul, transpose_mul, hH, hG.isHermitian.isSymm,
      Matrix.mul_assoc]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm.isHermitian_of_real ?_
  intro v
  simp only [star_trivial, centeredGramMatrix_def, ← mulVec_mulVec]
  have hquad : v ⬝ᵥ (centeringMatrix n *ᵥ (G *ᵥ (centeringMatrix n *ᵥ v))) =
      (centeringMatrix n *ᵥ v) ⬝ᵥ (G *ᵥ (centeringMatrix n *ᵥ v)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH]
  rw [hquad]
  have hv := (posSemidef_iff_dotProduct_mulVec.mp hG).2 (centeringMatrix n *ᵥ v)
  simpa only [star_trivial] using hv

/-- Centered Gram identity (`\label{sec:MKBM}`): `centeredGramMatrix (gramMatrix Φ X)` is the
Gram matrix of the feature-centered vectors
`Φ (tLateralSlice X l) - (n : ℝ)⁻¹ • ∑ r, Φ (tLateralSlice X r)`. -/
theorem centeredGramMatrix_gramMatrix_eq {m n p : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : (Fin p → Matrix (Fin m) (Fin 1) ℝ) → H) (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (l q : Fin n) :
    centeredGramMatrix (gramMatrix Φ X) l q =
      inner ℝ
        (Φ (tLateralSlice X l) - (n : ℝ)⁻¹ • ∑ r : Fin n, Φ (tLateralSlice X r))
        (Φ (tLateralSlice X q) - (n : ℝ)⁻¹ • ∑ s : Fin n, Φ (tLateralSlice X s)) := by
  let μ : H := (n : ℝ)⁻¹ • ∑ r : Fin n, Φ (tLateralSlice X r)
  have hL (s : Fin n) :
      (centeringMatrix n * gramMatrix Φ X) l s =
        inner ℝ (Φ (tLateralSlice X l) - μ) (Φ (tLateralSlice X s)) := by
    simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, gramMatrix_apply, featureKernel_apply]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
  have hC :
      centeredGramMatrix (gramMatrix Φ X) l q =
        ∑ s : Fin n, inner ℝ (Φ (tLateralSlice X l) - μ) (Φ (tLateralSlice X s)) *
          ((if s = q then 1 else 0) - (n : ℝ)⁻¹) := by
    rw [centeredGramMatrix_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hL s, centeringMatrix_apply]
  rw [hC]
  have hR :
      ∑ s : Fin n, inner ℝ (Φ (tLateralSlice X l) - μ) (Φ (tLateralSlice X s)) *
          ((if s = q then 1 else 0) - (n : ℝ)⁻¹) =
        inner ℝ (Φ (tLateralSlice X l) - μ) (Φ (tLateralSlice X q)) -
          (n : ℝ)⁻¹ * ∑ s : Fin n, inner ℝ (Φ (tLateralSlice X l) - μ) (Φ (tLateralSlice X s)) := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hR, inner_sub_right, inner_smul_right, inner_sum]

end Papers.arxiv_2601_00729
